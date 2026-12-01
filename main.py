"""starve.io client in a single file: only Python + `requests`.

    python wss_requests.py [--bots N] [seconds]      (default 10 bots; no seconds: until Ctrl+C)

Fetches the tokens, builds the wss URL, connects with `requests` (the WebSocket handshake is a plain HTTP/1.1
GET; after 101 the TLS socket is taken over and RFC 6455 frames are handled by hand), sends the first message,
then keeps printing every frame sent and received (binary frames decrypted).

What is inside (everything ported from the game's js/ejpSVPkUJ.js and checked against the original JS):
  * JS number semantics for code ported from the bundle
  * JS ports generated from the bundle (token chain mixer, hello field converters, send cipher)
  * game.wasm (embedded) translated to Python at startup -- no wasm runtime needed
  * wss query token:   token2 response -> payload decrypt -> function_01153 -> function_00041 -> wasm _55 -> hex
  * first message:     hello fields from token?id=0, token2/b52b..., accounts.js
  * frames:            client -> server cipher function_00852, server -> client decoder function_00232
"""
import base64
import hashlib
import json
import math
import os
import random
import re
import select
import socket
import ssl
import struct
import sys
import threading
import time
import zlib
from types import SimpleNamespace

import requests
from requests.adapters import HTTPAdapter


# =============================================================================================================
# JS number semantics (every JS number is a Python float; bitwise ops go through ToInt32/ToUint32)
# =============================================================================================================

class _Undefined:
    __slots__ = ()

    def __repr__(self):
        return "undefined"

    def __bool__(self):
        return False


UNDEF = _Undefined()


class JSObj:
    """A plain `{}` the obfuscator creates only to store never-read properties on. NaN as a number."""
    __slots__ = ()

    def __float__(self):
        return NAN


NAN = float("nan")
INF = float("inf")
_2_32 = 1 << 32


def tonum(x):
    if x is UNDEF:
        return NAN
    if x is True:
        return 1.0
    if x is False:
        return 0.0
    return float(x)


def toint32(x):
    x = tonum(x)
    if x != x or x in (INF, -INF):
        return 0
    n = int(x) & 0xFFFFFFFF  # int() truncates toward zero, like ToInt32
    return n - _2_32 if n & 0x80000000 else n


def touint32(x):
    x = tonum(x)
    if x != x or x in (INF, -INF):
        return 0
    return int(x) & 0xFFFFFFFF


def truthy(x):
    if x is UNDEF or x is None:
        return False
    if isinstance(x, bool):
        return x
    if isinstance(x, float) or isinstance(x, int):
        return x == x and x != 0
    return True


def add(a, b): return tonum(a) + tonum(b)
def sub(a, b): return tonum(a) - tonum(b)
def mul(a, b): return tonum(a) * tonum(b)


def div(a, b):
    a, b = tonum(a), tonum(b)
    if b == 0.0:
        if a != a or a == 0.0:
            return NAN
        return math.copysign(INF, a) * math.copysign(1.0, b)
    return a / b


def mod(a, b):
    a, b = tonum(a), tonum(b)
    if b == 0.0 or a != a or b != b or a in (INF, -INF):
        return NAN
    if b in (INF, -INF):
        return a
    return math.fmod(a, b)


def neg(a): return -tonum(a)
def shl(a, b): return float(toint32((toint32(a) << (touint32(b) & 31)) & 0xFFFFFFFF))
def sar(a, b): return float(toint32(a) >> (touint32(b) & 31))
def shr(a, b): return float(touint32(a) >> (touint32(b) & 31))
def band(a, b): return float(toint32(a) & toint32(b))
def bor(a, b): return float(toint32(a) | toint32(b))
def bxor(a, b): return float(toint32(a) ^ toint32(b))
def bnot(a): return float(~toint32(a))
def imul(a, b): return float(toint32((toint32(a) * toint32(b)) & 0xFFFFFFFF))


def seq(a, b):
    if a is UNDEF or b is UNDEF:
        return a is b
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    return tonum(a) == tonum(b)


def leq(a, b):
    if a is UNDEF or b is UNDEF:
        return a is b
    return tonum(a) == tonum(b)


def lt(a, b): return tonum(a) < tonum(b)
def le(a, b): return tonum(a) <= tonum(b)
def math_floor(a): a = tonum(a); return a if a != a or a in (INF, -INF) else float(math.floor(a))
def math_trunc(a): a = tonum(a); return a if a != a or a in (INF, -INF) else float(math.trunc(a))
def math_abs(a): return abs(tonum(a))
def math_max(*a): return max(map(tonum, a)) if a else -INF
def math_min(*a): return min(map(tonum, a)) if a else INF
def math_round(a): a = tonum(a); return a if a != a or a in (INF, -INF) else float(math.floor(a + 0.5))


class BytesBacking:
    """Plain host memory for a typed array that does not live in WASM memory."""

    def __init__(self, size):
        self.buf = bytearray(size)

    def read(self, off, n):
        return bytes(self.buf[off:off + n])

    def write(self, off, data):
        self.buf[off:off + len(data)] = data


_FMT = {"u8": ("<B", 1), "i8": ("<b", 1), "u16": ("<H", 2), "i16": ("<h", 2),
        "u32": ("<I", 4), "i32": ("<i", 4), "f32": ("<f", 4), "f64": ("<d", 8)}


class TypedArray:
    """A JS typed array view: `kind` over `length` elements at byte `offset` of `backing`."""

    def __init__(self, kind, length, backing=None, offset=0):
        self.kind, self.length, self.offset = kind, int(length), int(offset)
        self.fmt, self.size = _FMT[kind]
        self.backing = backing if backing is not None else BytesBacking(self.length * self.size)

    def __len__(self):
        return self.length

    def _index(self, i):
        i = tonum(i)
        if i != i or i < 0 or i >= self.length or i != int(i):
            return None
        return int(i)

    def get(self, i):
        k = self._index(i)
        if k is None:
            return UNDEF
        return float(struct.unpack(self.fmt, self.backing.read(self.offset + k * self.size, self.size))[0])

    def set(self, i, v):
        k = self._index(i)
        if k is None:
            return  # out-of-range stores are silently ignored in JS
        if self.kind in ("f32", "f64"):
            data = struct.pack(self.fmt, tonum(v))
        else:
            n = touint32(v) & ((1 << (8 * self.size)) - 1)
            data = n.to_bytes(self.size, "little")
        self.backing.write(self.offset + k * self.size, data)

    def tolist(self):
        return [self.get(i) for i in range(self.length)]


def ld(o, i):
    if isinstance(o, TypedArray):
        return o.get(i)
    if isinstance(o, list):
        x = tonum(i)
        if x == x and 0 <= x < len(o) and x == int(x):
            return o[int(x)]
        return UNDEF
    raise TypeError("ld on %r" % type(o))


def st(o, i, v):
    if isinstance(o, TypedArray):
        o.set(i, v)
        return
    if isinstance(o, list):
        k = int(tonum(i))
        while len(o) <= k:
            o.append(UNDEF)
        o[k] = v
        return
    raise TypeError("st on %r" % type(o))


# =============================================================================================================
# JS functions ported from ejpSVPkUJ.js (machine-generated; `R` is the game.wasm Runtime they share)
#   function_00041           token chain mixer           (prop_07617)
#   function_00044/167/465   hello field converters
#   function_00852           client -> server frame cipher
#   CIPHER_KEY, SBOX, PAYLOAD_SHA256: runtime constants of the bundle
# =============================================================================================================

R = None

# ---- runtime constants

# variable_16434: key table function_01102 copies into WASM memory for the _55 cipher (87 bytes)
CIPHER_KEY = [
    155, 188, 43, 210, 90, 80, 209, 169, 184, 157, 71, 140, 173, 14, 164, 117, 98, 153, 35, 17, 201, 9, 23, 122,
    112, 115, 212, 27, 128, 129, 119, 66, 109, 160, 88, 133, 70, 26, 127, 151, 85, 120, 24, 34, 49, 51, 68, 172,
    18, 230, 180, 251, 158, 123, 9, 213, 15, 215, 217, 101, 215, 192, 179, 95, 206, 50, 25, 168, 93, 196, 182, 119,
    87, 162, 183, 97, 146, 122, 10, 187, 58, 229, 210, 223, 198, 219, 76,
]

# variable_18420: byte S-box of function_01170 (a permutation of 0..255)
SBOX = [
    4, 209, 8, 34, 85, 252, 175, 142, 23, 223, 204, 138, 169, 40, 147, 103, 248, 93, 96, 16, 158, 29, 242, 17,
    237, 139, 199, 47, 167, 250, 101, 157, 211, 131, 148, 12, 220, 219, 98, 215, 185, 39, 210, 118, 236, 218, 68, 121,
    15, 14, 207, 190, 234, 179, 203, 163, 176, 70, 146, 186, 87, 44, 115, 6, 216, 159, 241, 84, 128, 134, 193, 170,
    180, 173, 41, 124, 30, 0, 28, 174, 95, 191, 32, 33, 64, 31, 77, 109, 135, 71, 13, 221, 91, 36, 24, 60,
    108, 145, 48, 144, 136, 129, 183, 213, 51, 66, 112, 88, 110, 78, 224, 239, 235, 150, 162, 208, 166, 155, 42, 49,
    79, 226, 43, 214, 61, 195, 245, 141, 137, 182, 9, 230, 130, 90, 198, 125, 114, 75, 206, 197, 1, 196, 123, 19,
    140, 225, 233, 240, 168, 57, 164, 55, 107, 99, 229, 35, 52, 7, 111, 65, 132, 255, 72, 127, 152, 181, 2, 69,
    27, 104, 117, 184, 5, 202, 21, 122, 200, 58, 67, 86, 178, 232, 62, 238, 81, 227, 100, 76, 143, 38, 246, 11,
    92, 45, 106, 154, 94, 177, 22, 56, 53, 228, 161, 149, 172, 50, 59, 212, 217, 105, 37, 25, 133, 63, 189, 119,
    20, 120, 231, 89, 73, 192, 201, 151, 116, 244, 187, 254, 10, 74, 26, 18, 3, 165, 188, 102, 249, 247, 222, 83,
    97, 171, 54, 82, 153, 243, 205, 160, 113, 126, 80, 46, 194, 251, 253, 156,
]

# sha256 of the kanji part of the token2 67e6… response (the server-sent JS that payload_decrypt ports)
PAYLOAD_SHA256 = "9f84ff4d3b8ebc66e072a3c0cdcfe92380d44d5da15ca3425143a9084eadbf2a"


# ---- function_00852 (send cipher)

C_variable_00365 = [40.0, 93.0, 71.0, 146.0, 30.0]
C_variable_06605 = [239.0, 248.0, 228.0, 223.0, 226.0, 114.0, 107.0]
C_variable_02890 = [205.0, 175.0, 132.0, 48.0, 17.0, 25.0, 70.0]
C_variable_03603 = [54.0, 21.0, 181.0, 207.0, 50.0, 15.0, 108.0, 114.0, 26.0, 87.0]
C_variable_04792 = [243.0, 42.0, 181.0, 219.0, 101.0, 163.0, 186.0, 127.0, 225.0, 9.0, 156.0, 202.0, 135.0, 205.0, 66.0, 142.0]
C_variable_02989 = [180.0, 212.0, 88.0, 62.0, 250.0]
C_variable_05161 = [153.0, 206.0, 205.0, 208.0, 247.0, 235.0]
C_variable_02987 = [226.0, 11.0, 236.0, 1.0, 236.0, 144.0, 64.0, 114.0, 73.0, 152.0]
C_variable_05544 = [52.0, 94.0, 185.0, 37.0, 189.0, 41.0, 226.0, 225.0, 208.0, 213.0]
C_variable_06240 = [16.0, 136.0, 58.0, 218.0, 34.0, 81.0, 230.0, 43.0, 134.0, 236.0, 18.0, 72.0]
C_variable_01632 = [101.0, 93.0, 238.0, 166.0, 89.0, 58.0, 99.0, 76.0, 206.0, 221.0, 199.0]
C_variable_04871 = [31.0, 89.0, 62.0, 185.0, 182.0, 247.0, 57.0, 58.0, 44.0, 8.0, 116.0]


# ---- function_00852 (ejpSVPkUJ.js:95695) ----
def function_00852(variable_21534=UNDEF, variable_21535=UNDEF, *_extra):  # JS ignores extra args
    variable_21536 = UNDEF
    _t0 = sar(variable_21535, 8.0)
    _t1 = bxor(_t0, variable_21535)
    _t2 = band(_t1, 255.0)
    variable_21536 = _t2
    _t3 = sar(variable_21536, 2.0)
    _t4 = sar(variable_21536, 3.0)
    _t5 = bxor(_t3, _t4)
    _t6 = band(_t5, 1.0)
    _t7 = seq(0.0, _t6)
    if truthy(_t7):
        _t8 = function_00082(variable_21534, variable_21535)
    else:
        _t9 = function_00149(variable_21534, variable_21535)
    return UNDEF


# ---- function_00082 (ejpSVPkUJ.js:5539) ----
def function_00082(variable_08406=UNDEF, variable_08407=UNDEF, *_extra):  # JS ignores extra args
    variable_08408 = UNDEF
    _t0 = band(variable_08407, 255.0)
    _t1 = sar(variable_08407, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_08408 = _t3
    _t4 = sar(variable_08408, 0.0)
    _t5 = band(_t4, 1.0)
    _t6 = sar(variable_08408, 1.0)
    _t7 = band(_t6, 1.0)
    _t8 = shl(_t7, 1.0)
    _t9 = bor(_t5, _t8)
    _t10 = 3.0
    if seq(_t9, 0.0):
        _t10 = 0.0
    elif seq(_t9, 1.0):
        _t10 = 1.0
    elif seq(_t9, 2.0):
        _t10 = 2.0
    while True:
        if _t10 <= 0.0:
            _t11 = function_00034(variable_08406, variable_08407)
            break
        if _t10 <= 1.0:
            _t12 = function_00210(variable_08406, variable_08407)
            break
        if _t10 <= 2.0:
            _t13 = function_00856(variable_08406, variable_08407)
            break
        if _t10 <= 3.0:
            _t14 = function_00752(variable_08406, variable_08407)
        break
    return UNDEF


# ---- function_00149 (ejpSVPkUJ.js:12202) ----
def function_00149(variable_10690=UNDEF, variable_10691=UNDEF, *_extra):  # JS ignores extra args
    variable_10692 = UNDEF
    _t0 = sar(variable_10691, 8.0)
    _t1 = bxor(_t0, variable_10691)
    _t2 = band(_t1, 255.0)
    variable_10692 = _t2
    _t3 = mul(167.0, variable_10692)
    _t4 = add(_t3, 152.0)
    _t5 = band(_t4, 255.0)
    _t6 = lt(_t5, 65.0)
    if truthy(_t6):
        _t8 = function_00831(variable_10690, variable_10691)
        _t7 = _t8
    else:
        _t9 = function_00779(variable_10690, variable_10691)
        _t7 = _t9
    return UNDEF


# ---- function_00034 (ejpSVPkUJ.js:4563) ----
def function_00034(variable_07769=UNDEF, variable_07770=UNDEF, *_extra):  # JS ignores extra args
    variable_07771 = UNDEF
    _t0 = sar(variable_07770, 8.0)
    _t1 = bxor(_t0, variable_07770)
    _t2 = band(_t1, 255.0)
    variable_07771 = _t2
    _t3 = sar(variable_07771, 3.0)
    _t4 = band(_t3, 1.0)
    _t5 = seq(_t4, 1.0)
    if truthy(_t5):
        _t7 = function_00838(variable_07769, variable_07770)
        _t6 = _t7
    else:
        _t8 = function_00131(variable_07769, variable_07770)
        _t6 = _t8
    return UNDEF


# ---- function_00210 (ejpSVPkUJ.js:25100) ----
def function_00210(variable_11956=UNDEF, variable_11957=UNDEF, *_extra):  # JS ignores extra args
    variable_11958 = UNDEF
    _t0 = band(variable_11957, 255.0)
    _t1 = sar(variable_11957, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_11958 = _t3
    _t4 = sar(variable_11958, 6.0)
    _t5 = band(_t4, 1.0)
    _t6 = seq(_t5, 0.0)
    if truthy(_t6):
        _t8 = function_00853(variable_11956, variable_11957)
        _t7 = _t8
    else:
        _t9 = function_00838(variable_11956, variable_11957)
        _t7 = _t9
    return UNDEF


# ---- function_00856 (ejpSVPkUJ.js:96089) ----
def function_00856(variable_21605=UNDEF, variable_21606=UNDEF, *_extra):  # JS ignores extra args
    variable_21607 = UNDEF
    variable_21608 = UNDEF
    _t0 = sar(variable_21606, 8.0)
    _t1 = bxor(variable_21606, _t0)
    _t2 = band(_t1, 255.0)
    variable_21607 = _t2
    _t3 = sar(variable_21607, 2.0)
    _t4 = band(_t3, 1.0)
    _t5 = sar(variable_21607, 3.0)
    _t6 = band(_t5, 1.0)
    _t7 = shl(_t6, 1.0)
    _t8 = bor(_t4, _t7)
    variable_21608 = _t8
    _t9 = seq(0.0, variable_21608)
    if truthy(_t9):
        _t10 = function_00206(variable_21605, variable_21606)
    else:
        _t11 = seq(1.0, variable_21608)
        if truthy(_t11):
            _t12 = function_00838(variable_21605, variable_21606)
        else:
            _t13 = seq(variable_21608, 2.0)
            if truthy(_t13):
                _t14 = function_00224(variable_21605, variable_21606)
            else:
                _t15 = function_00836(variable_21605, variable_21606)
    return UNDEF


# ---- function_00752 (ejpSVPkUJ.js:74457) ----
def function_00752(variable_16814=UNDEF, variable_16815=UNDEF, *_extra):  # JS ignores extra args
    variable_16816 = UNDEF
    _t0 = sar(variable_16815, 8.0)
    _t1 = bxor(_t0, variable_16815)
    _t2 = band(_t1, 255.0)
    variable_16816 = _t2
    _t3 = mul(57.0, variable_16816)
    _t4 = add(_t3, 241.0)
    _t5 = band(_t4, 255.0)
    _t6 = lt(_t5, 180.0)
    if truthy(_t6):
        _t7 = function_00211(variable_16814, variable_16815)
    else:
        _t8 = function_00206(variable_16814, variable_16815)
    return UNDEF


# ---- function_00831 (ejpSVPkUJ.js:88400) ----
def function_00831(variable_20668=UNDEF, variable_20669=UNDEF, *_extra):  # JS ignores extra args
    variable_20670 = UNDEF
    _t0 = band(variable_20669, 255.0)
    _t1 = sar(variable_20669, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_20670 = _t3
    _t4 = sar(variable_20670, 3.0)
    _t5 = sar(variable_20670, 0.0)
    _t6 = bxor(_t4, _t5)
    _t7 = sar(variable_20670, 2.0)
    _t8 = bxor(_t6, _t7)
    _t9 = band(_t8, 1.0)
    _t10 = seq(0.0, _t9)
    if truthy(_t10):
        _t12 = function_00828(variable_20668, variable_20669)
        _t11 = _t12
    else:
        _t13 = function_00212(variable_20668, variable_20669)
        _t11 = _t13
    return UNDEF


# ---- function_00779 (ejpSVPkUJ.js:81583) ----
def function_00779(variable_18050=UNDEF, variable_18051=UNDEF, *_extra):  # JS ignores extra args
    variable_18052 = UNDEF
    _t0 = function_00106(variable_18050, variable_18051)
    variable_18052 = 0.0
    while True:
        _t1 = float(len(variable_18050))
        _t2 = lt(variable_18052, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_18052
        _t4 = ld(variable_18050, variable_18052)
        _t5 = add(variable_18051, variable_18052)
        _t6 = float(len(C_variable_00365))
        _t7 = mod(_t5, _t6)
        _t8 = ld(C_variable_00365, _t7)
        _t9 = bxor(_t4, _t8)
        _t10 = _t9
        st(variable_18050, _t3, _t10)
        _t11 = tonum(variable_18052)
        variable_18052 = add(_t11, 1.0)
    return UNDEF


# ---- function_00838 (ejpSVPkUJ.js:90303) ----
def function_00838(variable_21068=UNDEF, variable_21069=UNDEF, *_extra):  # JS ignores extra args
    variable_21070 = UNDEF
    variable_21071 = UNDEF
    _t0 = function_00540(variable_21068, variable_21069)
    variable_21070 = 0.0
    while True:
        _t1 = float(len(variable_21068))
        _t2 = lt(variable_21070, _t1)
        if not truthy(_t2):
            break
        _t3 = add(variable_21069, variable_21070)
        _t4 = float(len(C_variable_06605))
        _t5 = mod(_t3, _t4)
        variable_21071 = _t5
        _t6 = variable_21070
        _t7 = ld(variable_21068, variable_21070)
        _t8 = ld(C_variable_06605, variable_21071)
        _t9 = add(variable_21069, variable_21070)
        _t10 = sar(_t9, 1.0)
        _t11 = band(_t10, 255.0)
        _t12 = add(_t8, _t11)
        _t13 = band(_t12, 255.0)
        _t14 = bxor(_t7, _t13)
        _t15 = _t14
        st(variable_21068, _t6, _t15)
        _t16 = tonum(variable_21070)
        variable_21070 = add(_t16, 1.0)
    _t17 = function_00161(variable_21068, variable_21069)
    return UNDEF


# ---- function_00131 (ejpSVPkUJ.js:9252) ----
def function_00131(variable_09692=UNDEF, variable_09693=UNDEF, *_extra):  # JS ignores extra args
    variable_09694 = UNDEF
    variable_09694 = 0.0
    while True:
        _t0 = float(len(variable_09692))
        _t1 = lt(variable_09694, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_09694
        _t3 = ld(variable_09692, variable_09694)
        _t4 = shl(_t3, 6.0)
        _t5 = ld(variable_09692, variable_09694)
        _t6 = sub(8.0, 6.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_09692, _t2, _t10)
        _t11 = tonum(variable_09694)
        variable_09694 = add(_t11, 1.0)
    _t12 = function_00111(variable_09692, variable_09693)
    return UNDEF


# ---- function_00853 (ejpSVPkUJ.js:95942) ----
def function_00853(variable_21537=UNDEF, variable_21538=UNDEF, *_extra):  # JS ignores extra args
    variable_21539 = UNDEF
    _t0 = function_00116(variable_21537, variable_21538)
    variable_21539 = 0.0
    while True:
        _t1 = float(len(variable_21537))
        _t2 = lt(variable_21539, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_21539
        _t4 = ld(variable_21537, variable_21539)
        _t5 = add(variable_21538, variable_21539)
        _t6 = mul(7.0, _t5)
        _t7 = add(_t6, 19.0)
        _t8 = band(_t7, 255.0)
        _t9 = bxor(_t4, _t8)
        _t10 = _t9
        st(variable_21537, _t3, _t10)
        _t11 = tonum(variable_21539)
        variable_21539 = add(_t11, 1.0)
    _t12 = function_00032(variable_21537, variable_21538)
    return UNDEF


# ---- function_00206 (ejpSVPkUJ.js:23959) ----
def function_00206(variable_11943=UNDEF, variable_11944=UNDEF, *_extra):  # JS ignores extra args
    variable_11945 = UNDEF
    variable_11946 = UNDEF
    _t0 = function_00030(variable_11943, variable_11944)
    variable_11945 = 0.0
    while True:
        _t1 = float(len(variable_11943))
        _t2 = lt(variable_11945, _t1)
        if not truthy(_t2):
            break
        _t3 = add(variable_11944, variable_11945)
        _t4 = float(len(C_variable_02890))
        _t5 = mod(_t3, _t4)
        variable_11946 = _t5
        _t6 = variable_11945
        _t7 = ld(variable_11943, variable_11945)
        _t8 = ld(C_variable_02890, variable_11946)
        _t9 = add(variable_11944, variable_11945)
        _t10 = sar(_t9, 6.0)
        _t11 = band(_t10, 255.0)
        _t12 = add(_t8, _t11)
        _t13 = band(_t12, 255.0)
        _t14 = bxor(_t7, _t13)
        _t15 = _t14
        st(variable_11943, _t6, _t15)
        _t16 = tonum(variable_11945)
        variable_11945 = add(_t16, 1.0)
    return UNDEF


# ---- function_00224 (ejpSVPkUJ.js:26120) ----
def function_00224(variable_12273=UNDEF, variable_12274=UNDEF, *_extra):  # JS ignores extra args
    variable_12275 = UNDEF
    _t0 = band(variable_12274, 255.0)
    _t1 = sar(variable_12274, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_12275 = _t3
    _t4 = sar(variable_12275, 0.0)
    _t5 = band(_t4, 1.0)
    _t6 = seq(_t5, 1.0)
    if truthy(_t6):
        _t8 = function_00853(variable_12273, variable_12274)
        _t7 = _t8
    else:
        _t9 = function_00031(variable_12273, variable_12274)
        _t7 = _t9
    return UNDEF


# ---- function_00836 (ejpSVPkUJ.js:89968) ----
def function_00836(variable_20996=UNDEF, variable_20997=UNDEF, *_extra):  # JS ignores extra args
    variable_20998 = UNDEF
    variable_20999 = UNDEF
    _t0 = band(variable_20997, 255.0)
    _t1 = sar(variable_20997, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_20998 = _t3
    _t4 = sar(variable_20998, 6.0)
    _t5 = band(_t4, 1.0)
    _t6 = sar(variable_20998, 7.0)
    _t7 = band(_t6, 1.0)
    _t8 = shl(_t7, 1.0)
    _t9 = bor(_t5, _t8)
    variable_20999 = _t9
    _t10 = seq(0.0, variable_20999)
    if truthy(_t10):
        _t11 = function_00212(variable_20996, variable_20997)
    else:
        _t12 = seq(1.0, variable_20999)
        if truthy(_t12):
            _t13 = function_00036(variable_20996, variable_20997)
        else:
            _t14 = seq(variable_20999, 2.0)
            if truthy(_t14):
                _t16 = function_00083(variable_20996, variable_20997)
                _t15 = _t16
            else:
                _t17 = function_00779(variable_20996, variable_20997)
                _t15 = _t17
    return UNDEF


# ---- function_00211 (ejpSVPkUJ.js:25105) ----
def function_00211(variable_11959=UNDEF, variable_11960=UNDEF, *_extra):  # JS ignores extra args
    variable_11961 = UNDEF
    _t0 = band(variable_11960, 255.0)
    _t1 = sar(variable_11960, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_11961 = _t3
    _t4 = sar(variable_11961, 7.0)
    _t5 = band(_t4, 1.0)
    _t6 = sar(variable_11961, 0.0)
    _t7 = band(_t6, 1.0)
    _t8 = shl(_t7, 1.0)
    _t9 = bor(_t5, _t8)
    _t10 = 3.0
    if seq(_t9, 0.0):
        _t10 = 0.0
    elif seq(_t9, 1.0):
        _t10 = 1.0
    elif seq(_t9, 2.0):
        _t10 = 2.0
    while True:
        if _t10 <= 0.0:
            _t11 = function_00779(variable_11959, variable_11960)
            break
        if _t10 <= 1.0:
            _t12 = function_00212(variable_11959, variable_11960)
            break
        if _t10 <= 2.0:
            _t13 = function_00131(variable_11959, variable_11960)
            break
        if _t10 <= 3.0:
            _t14 = function_00086(variable_11959, variable_11960)
        break
    return UNDEF


# ---- function_00828 (ejpSVPkUJ.js:88323) ----
def function_00828(variable_20610=UNDEF, variable_20611=UNDEF, *_extra):  # JS ignores extra args
    variable_20612 = UNDEF
    _t0 = function_00832(variable_20610, variable_20611)
    variable_20612 = 0.0
    while True:
        _t1 = float(len(variable_20610))
        _t2 = lt(variable_20612, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_20612
        _t4 = ld(variable_20610, variable_20612)
        _t5 = add(variable_20611, variable_20612)
        _t6 = float(len(C_variable_03603))
        _t7 = mod(_t5, _t6)
        _t8 = ld(C_variable_03603, _t7)
        _t9 = bxor(_t4, _t8)
        _t10 = _t9
        st(variable_20610, _t3, _t10)
        _t11 = tonum(variable_20612)
        variable_20612 = add(_t11, 1.0)
    _t12 = function_00234(variable_20610, variable_20611)
    return UNDEF


# ---- function_00212 (ejpSVPkUJ.js:25122) ----
def function_00212(variable_11962=UNDEF, variable_11963=UNDEF, *_extra):  # JS ignores extra args
    variable_11964 = UNDEF
    _t0 = function_00171(variable_11962, variable_11963)
    variable_11964 = 0.0
    while True:
        _t1 = float(len(variable_11962))
        _t2 = lt(variable_11964, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_11964
        _t4 = ld(variable_11962, variable_11964)
        _t5 = add(variable_11963, variable_11964)
        _t6 = float(len(C_variable_04792))
        _t7 = mod(_t5, _t6)
        _t8 = ld(C_variable_04792, _t7)
        _t9 = bxor(_t4, _t8)
        _t10 = _t9
        st(variable_11962, _t3, _t10)
        _t11 = tonum(variable_11964)
        variable_11964 = add(_t11, 1.0)
    _t12 = function_00747(variable_11962, variable_11963)
    return UNDEF


# ---- function_00106 (ejpSVPkUJ.js:8238) ----
def function_00106(variable_09370=UNDEF, variable_09371=UNDEF, *_extra):  # JS ignores extra args
    variable_09372 = UNDEF
    _t0 = function_00226(variable_09370, variable_09371)
    variable_09372 = 0.0
    while True:
        _t1 = float(len(variable_09370))
        _t2 = lt(variable_09372, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_09372
        _t4 = ld(variable_09370, variable_09372)
        _t5 = add(variable_09371, variable_09372)
        _t6 = float(len(C_variable_02989))
        _t7 = mod(_t5, _t6)
        _t8 = ld(C_variable_02989, _t7)
        _t9 = bxor(_t4, _t8)
        _t10 = _t9
        st(variable_09370, _t3, _t10)
        _t11 = tonum(variable_09372)
        variable_09372 = add(_t11, 1.0)
    _t12 = function_00705(variable_09370, variable_09371)
    return UNDEF


# ---- function_00540 (ejpSVPkUJ.js:65822) ----
def function_00540(variable_14754=UNDEF, variable_14755=UNDEF, *_extra):  # JS ignores extra args
    variable_14756 = UNDEF
    variable_14757 = UNDEF
    variable_14756 = 0.0
    while True:
        _t0 = float(len(variable_14754))
        _t1 = lt(variable_14756, _t0)
        if not truthy(_t1):
            break
        _t2 = add(variable_14755, variable_14756)
        _t3 = float(len(C_variable_05161))
        _t4 = mod(_t2, _t3)
        variable_14757 = _t4
        _t5 = variable_14756
        _t6 = ld(variable_14754, variable_14756)
        _t7 = ld(C_variable_05161, variable_14757)
        _t8 = add(variable_14755, variable_14756)
        _t9 = sar(_t8, 3.0)
        _t10 = band(_t9, 255.0)
        _t11 = add(_t7, _t10)
        _t12 = band(_t11, 255.0)
        _t13 = bxor(_t6, _t12)
        _t14 = _t13
        st(variable_14754, _t5, _t14)
        _t15 = tonum(variable_14756)
        variable_14756 = add(_t15, 1.0)
    return UNDEF


# ---- function_00161 (ejpSVPkUJ.js:12617) ----
def function_00161(variable_10934=UNDEF, variable_10935=UNDEF, *_extra):  # JS ignores extra args
    variable_10936 = UNDEF
    variable_10937 = UNDEF
    variable_10936 = 0.0
    while True:
        _t0 = float(len(variable_10934))
        _t1 = lt(variable_10936, _t0)
        if not truthy(_t1):
            break
        _t2 = add(variable_10935, variable_10936)
        _t3 = float(len(C_variable_02987))
        _t4 = mod(_t2, _t3)
        variable_10937 = _t4
        _t5 = variable_10936
        _t6 = ld(variable_10934, variable_10936)
        _t7 = ld(C_variable_02987, variable_10937)
        _t8 = add(variable_10935, variable_10936)
        _t9 = sar(_t8, 1.0)
        _t10 = band(_t9, 255.0)
        _t11 = add(_t7, _t10)
        _t12 = band(_t11, 255.0)
        _t13 = bxor(_t6, _t12)
        _t14 = _t13
        st(variable_10934, _t5, _t14)
        _t15 = tonum(variable_10936)
        variable_10936 = add(_t15, 1.0)
    _t16 = function_00112(variable_10934, variable_10935)
    return UNDEF


# ---- function_00111 (ejpSVPkUJ.js:8524) ----
def function_00111(variable_09384=UNDEF, variable_09385=UNDEF, *_extra):  # JS ignores extra args
    variable_09386 = UNDEF
    variable_09386 = 0.0
    while True:
        _t0 = float(len(variable_09384))
        _t1 = lt(variable_09386, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_09386
        _t3 = ld(variable_09384, variable_09386)
        _t4 = add(variable_09385, variable_09386)
        _t5 = mul(7.0, _t4)
        _t6 = add(_t5, 26.0)
        _t7 = band(_t6, 255.0)
        _t8 = bxor(_t3, _t7)
        _t9 = _t8
        st(variable_09384, _t2, _t9)
        _t10 = tonum(variable_09386)
        variable_09386 = add(_t10, 1.0)
    _t11 = function_00840(variable_09384, variable_09385)
    return UNDEF


# ---- function_00116 (ejpSVPkUJ.js:8755) ----
def function_00116(variable_09498=UNDEF, variable_09499=UNDEF, *_extra):  # JS ignores extra args
    variable_09500 = UNDEF
    variable_09500 = 0.0
    while True:
        _t0 = float(len(variable_09498))
        _t1 = lt(variable_09500, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_09500
        _t3 = ld(variable_09498, variable_09500)
        _t4 = shl(_t3, 6.0)
        _t5 = ld(variable_09498, variable_09500)
        _t6 = sub(8.0, 6.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_09498, _t2, _t10)
        _t11 = tonum(variable_09500)
        variable_09500 = add(_t11, 1.0)
    return UNDEF


# ---- function_00032 (ejpSVPkUJ.js:4406) ----
def function_00032(variable_07765=UNDEF, variable_07766=UNDEF, *_extra):  # JS ignores extra args
    variable_07767 = UNDEF
    _t0 = function_00221(variable_07765, variable_07766)
    variable_07767 = 0.0
    while True:
        _t1 = float(len(variable_07765))
        _t2 = lt(variable_07767, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_07767
        _t4 = ld(variable_07765, variable_07767)
        _t5 = shl(_t4, 4.0)
        _t6 = ld(variable_07765, variable_07767)
        _t7 = sub(8.0, 4.0)
        _t8 = sar(_t6, _t7)
        _t9 = bor(_t5, _t8)
        _t10 = band(_t9, 255.0)
        _t11 = _t10
        st(variable_07765, _t3, _t11)
        _t12 = tonum(variable_07767)
        variable_07767 = add(_t12, 1.0)
    return UNDEF


# ---- function_00030 (ejpSVPkUJ.js:3930) ----
def function_00030(variable_07576=UNDEF, variable_07577=UNDEF, *_extra):  # JS ignores extra args
    variable_07578 = UNDEF
    variable_07579 = UNDEF
    _t0 = function_00738(variable_07576, variable_07577)
    variable_07578 = 0.0
    while True:
        _t1 = float(len(variable_07576))
        _t2 = lt(variable_07578, _t1)
        if not truthy(_t2):
            break
        _t3 = add(variable_07577, variable_07578)
        _t4 = float(len(C_variable_05544))
        _t5 = mod(_t3, _t4)
        variable_07579 = _t5
        _t6 = variable_07578
        _t7 = ld(variable_07576, variable_07578)
        _t8 = ld(C_variable_05544, variable_07579)
        _t9 = add(variable_07577, variable_07578)
        _t10 = sar(_t9, 6.0)
        _t11 = band(_t10, 255.0)
        _t12 = add(_t8, _t11)
        _t13 = band(_t12, 255.0)
        _t14 = bxor(_t7, _t13)
        _t15 = _t14
        st(variable_07576, _t6, _t15)
        _t16 = tonum(variable_07578)
        variable_07578 = add(_t16, 1.0)
    _t17 = function_00231(variable_07576, variable_07577)
    return UNDEF


# ---- function_00031 (ejpSVPkUJ.js:3939) ----
def function_00031(variable_07580=UNDEF, variable_07581=UNDEF, *_extra):  # JS ignores extra args
    variable_07582 = UNDEF
    _t0 = sar(variable_07581, 8.0)
    _t1 = bxor(_t0, variable_07581)
    _t2 = band(_t1, 255.0)
    variable_07582 = _t2
    _t3 = mul(53.0, variable_07582)
    _t4 = add(_t3, 194.0)
    _t5 = band(_t4, 255.0)
    _t6 = lt(_t5, 69.0)
    if truthy(_t6):
        _t8 = function_00779(variable_07580, variable_07581)
        _t7 = _t8
    else:
        _t9 = function_00206(variable_07580, variable_07581)
        _t7 = _t9
    return UNDEF


# ---- function_00036 (ejpSVPkUJ.js:4673) ----
def function_00036(variable_07791=UNDEF, variable_07792=UNDEF, *_extra):  # JS ignores extra args
    variable_07793 = UNDEF
    _t0 = sar(variable_07792, 8.0)
    _t1 = bxor(variable_07792, _t0)
    _t2 = band(_t1, 255.0)
    variable_07793 = _t2
    _t3 = sar(variable_07793, 7.0)
    _t4 = band(_t3, 1.0)
    _t5 = seq(_t4, 1.0)
    if truthy(_t5):
        _t7 = function_00206(variable_07791, variable_07792)
        _t6 = _t7
    else:
        _t8 = function_00853(variable_07791, variable_07792)
        _t6 = _t8
    return UNDEF


# ---- function_00083 (ejpSVPkUJ.js:5556) ----
def function_00083(variable_08409=UNDEF, variable_08410=UNDEF, *_extra):  # JS ignores extra args
    variable_08411 = UNDEF
    _t0 = band(variable_08410, 255.0)
    _t1 = sar(variable_08410, 8.0)
    _t2 = band(_t1, 255.0)
    _t3 = bxor(_t0, _t2)
    variable_08411 = _t3
    _t4 = band(variable_08411, 8.0)
    _t5 = seq(_t4, 0.0)
    if truthy(_t5):
        _t7 = function_00779(variable_08409, variable_08410)
        _t6 = _t7
    else:
        _t8 = function_00828(variable_08409, variable_08410)
        _t6 = _t8
    return UNDEF


# ---- function_00086 (ejpSVPkUJ.js:6143) ----
def function_00086(variable_08689=UNDEF, variable_08690=UNDEF, *_extra):  # JS ignores extra args
    variable_08691 = UNDEF
    _t0 = sar(variable_08690, 8.0)
    _t1 = bxor(variable_08690, _t0)
    _t2 = band(_t1, 255.0)
    variable_08691 = _t2
    _t3 = band(variable_08691, 64.0)
    _t4 = seq(0.0, _t3)
    if truthy(_t4):
        _t6 = function_00844(variable_08689, variable_08690)
        _t5 = _t6
    else:
        _t7 = function_00844(variable_08689, variable_08690)
        _t5 = _t7
    return UNDEF


# ---- function_00832 (ejpSVPkUJ.js:88405) ----
def function_00832(variable_20671=UNDEF, variable_20672=UNDEF, *_extra):  # JS ignores extra args
    variable_20673 = UNDEF
    variable_20674 = UNDEF
    variable_20673 = 0.0
    while True:
        _t0 = float(len(variable_20671))
        _t1 = lt(variable_20673, _t0)
        if not truthy(_t1):
            break
        _t2 = add(variable_20672, variable_20673)
        _t3 = float(len(C_variable_06240))
        _t4 = mod(_t2, _t3)
        variable_20674 = _t4
        _t5 = variable_20673
        _t6 = ld(variable_20671, variable_20673)
        _t7 = ld(C_variable_06240, variable_20674)
        _t8 = add(variable_20672, variable_20673)
        _t9 = sar(_t8, 3.0)
        _t10 = band(_t9, 255.0)
        _t11 = add(_t7, _t10)
        _t12 = band(_t11, 255.0)
        _t13 = bxor(_t6, _t12)
        _t14 = _t13
        st(variable_20671, _t5, _t14)
        _t15 = tonum(variable_20673)
        variable_20673 = add(_t15, 1.0)
    return UNDEF


# ---- function_00234 (ejpSVPkUJ.js:30980) ----
def function_00234(variable_12407=UNDEF, variable_12408=UNDEF, *_extra):  # JS ignores extra args
    variable_12409 = UNDEF
    _t0 = function_00837(variable_12407, variable_12408)
    variable_12409 = 0.0
    while True:
        _t1 = float(len(variable_12407))
        _t2 = lt(variable_12409, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_12409
        _t4 = ld(variable_12407, variable_12409)
        _t5 = add(variable_12408, variable_12409)
        _t6 = mul(8.0, _t5)
        _t7 = add(_t6, 34.0)
        _t8 = add(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_12407, _t3, _t10)
        _t11 = tonum(variable_12409)
        variable_12409 = add(_t11, 1.0)
    return UNDEF


# ---- function_00171 (ejpSVPkUJ.js:12986) ----
def function_00171(variable_11154=UNDEF, variable_11155=UNDEF, *_extra):  # JS ignores extra args
    variable_11156 = UNDEF
    variable_11156 = 0.0
    while True:
        _t0 = float(len(variable_11154))
        _t1 = lt(variable_11156, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_11156
        _t3 = ld(variable_11154, variable_11156)
        _t4 = shl(_t3, 2.0)
        _t5 = ld(variable_11154, variable_11156)
        _t6 = sub(8.0, 2.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_11154, _t2, _t10)
        _t11 = tonum(variable_11156)
        variable_11156 = add(_t11, 1.0)
    return UNDEF


# ---- function_00747 (ejpSVPkUJ.js:74352) ----
def function_00747(variable_16772=UNDEF, variable_16773=UNDEF, *_extra):  # JS ignores extra args
    variable_16774 = UNDEF
    variable_16774 = 0.0
    while True:
        _t0 = float(len(variable_16772))
        _t1 = lt(variable_16774, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_16774
        _t3 = ld(variable_16772, variable_16774)
        _t4 = shl(_t3, 3.0)
        _t5 = ld(variable_16772, variable_16774)
        _t6 = sub(8.0, 3.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_16772, _t2, _t10)
        _t11 = tonum(variable_16774)
        variable_16774 = add(_t11, 1.0)
    _t12 = function_00839(variable_16772, variable_16773)
    return UNDEF


# ---- function_00226 (ejpSVPkUJ.js:26220) ----
def function_00226(variable_12277=UNDEF, variable_12278=UNDEF, *_extra):  # JS ignores extra args
    variable_12279 = UNDEF
    variable_12279 = 0.0
    while True:
        _t0 = float(len(variable_12277))
        _t1 = lt(variable_12279, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_12279
        _t3 = ld(variable_12277, variable_12279)
        _t4 = add(variable_12278, variable_12279)
        _t5 = mul(_t4, 3.0)
        _t6 = add(_t5, 112.0)
        _t7 = add(_t3, _t6)
        _t8 = band(_t7, 255.0)
        _t9 = _t8
        st(variable_12277, _t2, _t9)
        _t10 = tonum(variable_12279)
        variable_12279 = add(_t10, 1.0)
    return UNDEF


# ---- function_00705 (ejpSVPkUJ.js:71890) ----
def function_00705(variable_15959=UNDEF, variable_15960=UNDEF, *_extra):  # JS ignores extra args
    variable_15961 = UNDEF
    variable_15962 = UNDEF
    variable_15961 = 0.0
    while True:
        _t0 = float(len(variable_15959))
        _t1 = lt(variable_15961, _t0)
        if not truthy(_t1):
            break
        _t2 = add(variable_15960, variable_15961)
        _t3 = float(len(C_variable_01632))
        _t4 = mod(_t2, _t3)
        variable_15962 = _t4
        _t5 = variable_15961
        _t6 = ld(variable_15959, variable_15961)
        _t7 = ld(C_variable_01632, variable_15962)
        _t8 = add(variable_15960, variable_15961)
        _t9 = sar(_t8, 7.0)
        _t10 = band(_t9, 255.0)
        _t11 = add(_t7, _t10)
        _t12 = band(_t11, 255.0)
        _t13 = bxor(_t6, _t12)
        _t14 = _t13
        st(variable_15959, _t5, _t14)
        _t15 = tonum(variable_15961)
        variable_15961 = add(_t15, 1.0)
    return UNDEF


# ---- function_00112 (ejpSVPkUJ.js:8530) ----
def function_00112(variable_09387=UNDEF, variable_09388=UNDEF, *_extra):  # JS ignores extra args
    variable_09389 = UNDEF
    variable_09389 = 0.0
    while True:
        _t0 = float(len(variable_09387))
        _t1 = lt(variable_09389, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_09389
        _t3 = ld(variable_09387, variable_09389)
        _t4 = shl(_t3, 2.0)
        _t5 = ld(variable_09387, variable_09389)
        _t6 = sub(8.0, 2.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_09387, _t2, _t10)
        _t11 = tonum(variable_09389)
        variable_09389 = add(_t11, 1.0)
    return UNDEF


# ---- function_00840 (ejpSVPkUJ.js:90316) ----
def function_00840(variable_21075=UNDEF, variable_21076=UNDEF, *_extra):  # JS ignores extra args
    variable_21077 = UNDEF
    _t0 = function_00151(variable_21075, variable_21076)
    variable_21077 = 0.0
    while True:
        _t1 = float(len(variable_21075))
        _t2 = lt(variable_21077, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_21077
        _t4 = ld(variable_21075, variable_21077)
        _t5 = add(variable_21076, variable_21077)
        _t6 = mul(_t5, 7.0)
        _t7 = add(_t6, 66.0)
        _t8 = add(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_21075, _t3, _t10)
        _t11 = tonum(variable_21077)
        variable_21077 = add(_t11, 1.0)
    return UNDEF


# ---- function_00221 (ejpSVPkUJ.js:25549) ----
def function_00221(variable_12167=UNDEF, variable_12168=UNDEF, *_extra):  # JS ignores extra args
    variable_12169 = UNDEF
    variable_12169 = 0.0
    while True:
        _t0 = float(len(variable_12167))
        _t1 = lt(variable_12169, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_12169
        _t3 = ld(variable_12167, variable_12169)
        _t4 = add(variable_12168, variable_12169)
        _t5 = mul(12.0, _t4)
        _t6 = add(_t5, 49.0)
        _t7 = add(_t3, _t6)
        _t8 = band(_t7, 255.0)
        _t9 = _t8
        st(variable_12167, _t2, _t9)
        _t10 = tonum(variable_12169)
        variable_12169 = add(_t10, 1.0)
    return UNDEF


# ---- function_00738 (ejpSVPkUJ.js:74080) ----
def function_00738(variable_16667=UNDEF, variable_16668=UNDEF, *_extra):  # JS ignores extra args
    variable_16669 = UNDEF
    variable_16669 = 0.0
    while True:
        _t0 = float(len(variable_16667))
        _t1 = lt(variable_16669, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_16669
        _t3 = ld(variable_16667, variable_16669)
        _t4 = add(variable_16668, variable_16669)
        _t5 = mul(6.0, _t4)
        _t6 = add(_t5, 57.0)
        _t7 = add(_t3, _t6)
        _t8 = band(_t7, 255.0)
        _t9 = _t8
        st(variable_16667, _t2, _t9)
        _t10 = tonum(variable_16669)
        variable_16669 = add(_t10, 1.0)
    return UNDEF


# ---- function_00231 (ejpSVPkUJ.js:30957) ----
def function_00231(variable_12394=UNDEF, variable_12395=UNDEF, *_extra):  # JS ignores extra args
    variable_12396 = UNDEF
    variable_12396 = 0.0
    while True:
        _t0 = float(len(variable_12394))
        _t1 = lt(variable_12396, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_12396
        _t3 = ld(variable_12394, variable_12396)
        _t4 = shl(_t3, 7.0)
        _t5 = ld(variable_12394, variable_12396)
        _t6 = sub(8.0, 7.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_12394, _t2, _t10)
        _t11 = tonum(variable_12396)
        variable_12396 = add(_t11, 1.0)
    return UNDEF


# ---- function_00844 (ejpSVPkUJ.js:95312) ----
def function_00844(variable_21465=UNDEF, variable_21466=UNDEF, *_extra):  # JS ignores extra args
    variable_21467 = UNDEF
    _t0 = function_00851(variable_21465, variable_21466)
    variable_21467 = 0.0
    while True:
        _t1 = float(len(variable_21465))
        _t2 = lt(variable_21467, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_21467
        _t4 = ld(variable_21465, variable_21467)
        _t5 = shl(_t4, 7.0)
        _t6 = ld(variable_21465, variable_21467)
        _t7 = sub(8.0, 7.0)
        _t8 = sar(_t6, _t7)
        _t9 = bor(_t5, _t8)
        _t10 = band(_t9, 255.0)
        _t11 = _t10
        st(variable_21465, _t3, _t11)
        _t12 = tonum(variable_21467)
        variable_21467 = add(_t12, 1.0)
    _t13 = function_00150(variable_21465, variable_21466)
    return UNDEF


# ---- function_00837 (ejpSVPkUJ.js:89974) ----
def function_00837(variable_21000=UNDEF, variable_21001=UNDEF, *_extra):  # JS ignores extra args
    variable_21002 = UNDEF
    variable_21002 = 0.0
    while True:
        _t0 = float(len(variable_21000))
        _t1 = lt(variable_21002, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_21002
        _t3 = ld(variable_21000, variable_21002)
        _t4 = shl(_t3, 6.0)
        _t5 = ld(variable_21000, variable_21002)
        _t6 = sub(8.0, 6.0)
        _t7 = sar(_t5, _t6)
        _t8 = bor(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_21000, _t2, _t10)
        _t11 = tonum(variable_21002)
        variable_21002 = add(_t11, 1.0)
    return UNDEF


# ---- function_00839 (ejpSVPkUJ.js:90312) ----
def function_00839(variable_21072=UNDEF, variable_21073=UNDEF, *_extra):  # JS ignores extra args
    variable_21074 = UNDEF
    variable_21074 = 0.0
    while True:
        _t0 = float(len(variable_21072))
        _t1 = lt(variable_21074, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_21074
        _t3 = ld(variable_21072, variable_21074)
        _t4 = add(variable_21073, variable_21074)
        _t5 = mul(9.0, _t4)
        _t6 = add(_t5, 82.0)
        _t7 = add(_t3, _t6)
        _t8 = band(_t7, 255.0)
        _t9 = _t8
        st(variable_21072, _t2, _t9)
        _t10 = tonum(variable_21074)
        variable_21074 = add(_t10, 1.0)
    return UNDEF


# ---- function_00151 (ejpSVPkUJ.js:12212) ----
def function_00151(variable_10696=UNDEF, variable_10697=UNDEF, *_extra):  # JS ignores extra args
    variable_10698 = UNDEF
    variable_10698 = 0.0
    while True:
        _t0 = float(len(variable_10696))
        _t1 = lt(variable_10698, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_10698
        _t3 = ld(variable_10696, variable_10698)
        _t4 = add(variable_10697, variable_10698)
        _t5 = float(len(C_variable_04871))
        _t6 = mod(_t4, _t5)
        _t7 = ld(C_variable_04871, _t6)
        _t8 = bxor(_t3, _t7)
        _t9 = _t8
        st(variable_10696, _t2, _t9)
        _t10 = tonum(variable_10698)
        variable_10698 = add(_t10, 1.0)
    return UNDEF


# ---- function_00851 (ejpSVPkUJ.js:95691) ----
def function_00851(variable_21531=UNDEF, variable_21532=UNDEF, *_extra):  # JS ignores extra args
    variable_21533 = UNDEF
    variable_21533 = 0.0
    while True:
        _t0 = float(len(variable_21531))
        _t1 = lt(variable_21533, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_21533
        _t3 = ld(variable_21531, variable_21533)
        _t4 = add(variable_21532, variable_21533)
        _t5 = mul(13.0, _t4)
        _t6 = add(_t5, 10.0)
        _t7 = add(_t3, _t6)
        _t8 = band(_t7, 255.0)
        _t9 = _t8
        st(variable_21531, _t2, _t9)
        _t10 = tonum(variable_21533)
        variable_21533 = add(_t10, 1.0)
    return UNDEF


# ---- function_00150 (ejpSVPkUJ.js:12207) ----
def function_00150(variable_10693=UNDEF, variable_10694=UNDEF, *_extra):  # JS ignores extra args
    variable_10695 = UNDEF
    _t0 = function_00246(variable_10693, variable_10694)
    variable_10695 = 0.0
    while True:
        _t1 = float(len(variable_10693))
        _t2 = lt(variable_10695, _t1)
        if not truthy(_t2):
            break
        _t3 = variable_10695
        _t4 = ld(variable_10693, variable_10695)
        _t5 = add(variable_10694, variable_10695)
        _t6 = mul(_t5, 4.0)
        _t7 = add(_t6, 123.0)
        _t8 = add(_t4, _t7)
        _t9 = band(_t8, 255.0)
        _t10 = _t9
        st(variable_10693, _t3, _t10)
        _t11 = tonum(variable_10695)
        variable_10695 = add(_t11, 1.0)
    return UNDEF


# ---- function_00246 (ejpSVPkUJ.js:31553) ----
def function_00246(variable_12839=UNDEF, variable_12840=UNDEF, *_extra):  # JS ignores extra args
    variable_12841 = UNDEF
    variable_12841 = 0.0
    while True:
        _t0 = float(len(variable_12839))
        _t1 = lt(variable_12841, _t0)
        if not truthy(_t1):
            break
        _t2 = variable_12841
        _t3 = ld(variable_12839, variable_12841)
        _t4 = add(variable_12840, variable_12841)
        _t5 = mul(6.0, _t4)
        _t6 = add(_t5, 120.0)
        _t7 = band(_t6, 255.0)
        _t8 = bxor(_t3, _t7)
        _t9 = _t8
        st(variable_12839, _t2, _t9)
        _t10 = tonum(variable_12841)
        variable_12841 = add(_t10, 1.0)
    return UNDEF


# ---- function_00041 (token mixer)

C_variable_04089 = [78.0, 4.0, 3.0, 4.0, 359436989.0, 168.0, 5.0, 1.0, 0.0, 3909022071.0, 222.0, 4.0, 1.0, 0.0, 3589354480.0, 135.0, 4.0, 4.0, 4.0, 1420765252.0, 222.0, 4.0, 2.0, 3.0, 16745159.0, 248.0, 1.0, 0.0, 1.0, 262664401.0, 168.0, 3.0, 5.0, 4.0, 2372630691.0, 168.0, 1.0, 4.0, 0.0, 84808851.0, 168.0, 1.0, 2.0, 3.0, 973305621.0, 41.0, 1.0, 3.0, 4.0, 3400601923.0, 41.0, 0.0, 1.0, 4.0, 842156936.0, 186.0, 2.0, 0.0, 2.0, 2153776688.0, 186.0, 3.0, 4.0, 3.0, 936611325.0, 186.0, 5.0, 1.0, 5.0, 273528611.0, 186.0, 4.0, 1.0, 4.0, 688343967.0, 249.0, 4.0, 4.0, 0.0, 2464172408.0, 248.0, 0.0, 2.0, 4.0, 650260283.0, 253.0, 4.0, 5.0, 4.0, 370176663.0, 110.0, 2.0, 3.0, 3.0, 3522160864.0, 238.0, 0.0, 2.0, 3.0, 2454080060.0, 110.0, 4.0, 0.0, 0.0, 4078299011.0]
C_variable_05314 = [249.0, 4.0, 2.0, 5.0, 3576398684.0, 253.0, 4.0, 1.0, 3.0, 4092332529.0, 253.0, 0.0, 3.0, 5.0, 3234459766.0, 248.0, 3.0, 0.0, 5.0, 2903834780.0, 222.0, 2.0, 2.0, 2.0, 1803850186.0, 41.0, 3.0, 1.0, 2.0, 3083647474.0, 168.0, 0.0, 1.0, 1.0, 3502752361.0, 168.0, 2.0, 1.0, 3.0, 1478195541.0, 222.0, 3.0, 0.0, 2.0, 2874153378.0, 249.0, 5.0, 3.0, 5.0, 1177564427.0, 238.0, 3.0, 0.0, 4.0, 2522883608.0, 238.0, 3.0, 3.0, 4.0, 4104111692.0, 78.0, 3.0, 5.0, 5.0, 798723527.0, 222.0, 4.0, 1.0, 1.0, 2653775112.0, 186.0, 3.0, 5.0, 1.0, 1661903752.0, 168.0, 5.0, 4.0, 4.0, 3191464983.0, 249.0, 5.0, 3.0, 2.0, 3848080563.0, 168.0, 4.0, 5.0, 4.0, 3893810711.0, 135.0, 1.0, 4.0, 3.0, 924287888.0, 243.0, 1.0, 1.0, 2.0, 2520943398.0, 135.0, 3.0, 3.0, 5.0, 694028918.0]
C_variable_05596 = [168.0, 1.0, 3.0, 1.0, 385264756.0, 238.0, 1.0, 0.0, 1.0, 3073316766.0, 78.0, 5.0, 0.0, 0.0, 943630083.0, 248.0, 2.0, 4.0, 5.0, 3474066818.0, 243.0, 3.0, 2.0, 0.0, 3969293399.0, 186.0, 2.0, 4.0, 4.0, 817702981.0, 253.0, 4.0, 1.0, 4.0, 1991568194.0, 238.0, 5.0, 4.0, 1.0, 4271511362.0, 135.0, 1.0, 4.0, 2.0, 1371550973.0, 41.0, 0.0, 2.0, 2.0, 1036041463.0, 186.0, 2.0, 3.0, 2.0, 3669935699.0, 222.0, 3.0, 3.0, 0.0, 3200928582.0, 186.0, 1.0, 4.0, 0.0, 69698582.0, 238.0, 3.0, 5.0, 5.0, 2530396157.0, 110.0, 2.0, 4.0, 1.0, 1221401702.0, 243.0, 5.0, 5.0, 1.0, 4092401378.0, 135.0, 4.0, 2.0, 2.0, 1186957897.0, 249.0, 0.0, 1.0, 2.0, 1293177997.0, 41.0, 5.0, 5.0, 1.0, 2995521354.0, 248.0, 2.0, 2.0, 2.0, 3185085182.0, 41.0, 0.0, 5.0, 3.0, 1221997685.0]
C_variable_04793 = [168.0, 2.0, 2.0, 0.0, 3228126498.0, 248.0, 0.0, 2.0, 0.0, 3635948880.0, 41.0, 2.0, 3.0, 5.0, 2095077238.0, 168.0, 4.0, 0.0, 0.0, 2748923111.0, 249.0, 5.0, 5.0, 0.0, 3817571272.0, 135.0, 4.0, 3.0, 4.0, 1587727171.0, 243.0, 5.0, 2.0, 4.0, 402603745.0, 186.0, 2.0, 1.0, 2.0, 240168752.0, 238.0, 3.0, 0.0, 0.0, 793042858.0, 110.0, 0.0, 3.0, 1.0, 4221134788.0, 249.0, 5.0, 4.0, 2.0, 2215179286.0, 78.0, 5.0, 1.0, 5.0, 2005797462.0, 186.0, 1.0, 0.0, 4.0, 2601971867.0, 110.0, 3.0, 1.0, 3.0, 3053580032.0, 253.0, 0.0, 4.0, 5.0, 3253283809.0, 253.0, 3.0, 2.0, 4.0, 2192804182.0, 253.0, 4.0, 0.0, 3.0, 1638857425.0, 78.0, 3.0, 4.0, 2.0, 3295446837.0, 186.0, 2.0, 3.0, 5.0, 1505587402.0, 78.0, 4.0, 2.0, 0.0, 3043946676.0, 238.0, 2.0, 4.0, 2.0, 3348410316.0]
C_variable_01178 = [249.0, 3.0, 5.0, 0.0, 2783746543.0, 135.0, 5.0, 2.0, 5.0, 4140285034.0, 249.0, 1.0, 5.0, 0.0, 502527047.0, 135.0, 0.0, 3.0, 2.0, 3701303370.0, 243.0, 4.0, 1.0, 2.0, 726691491.0, 168.0, 5.0, 2.0, 2.0, 2923184405.0, 78.0, 4.0, 3.0, 2.0, 1642092657.0, 168.0, 2.0, 4.0, 5.0, 446119261.0, 253.0, 5.0, 2.0, 5.0, 2912074692.0, 249.0, 0.0, 4.0, 1.0, 2269687981.0, 135.0, 1.0, 2.0, 0.0, 3852640217.0, 222.0, 0.0, 3.0, 1.0, 4023296.0, 135.0, 4.0, 4.0, 4.0, 4184354983.0, 222.0, 4.0, 0.0, 2.0, 3770886243.0, 243.0, 0.0, 3.0, 5.0, 1274609648.0, 222.0, 0.0, 5.0, 1.0, 2757081907.0, 253.0, 2.0, 4.0, 5.0, 2188520109.0, 248.0, 1.0, 1.0, 1.0, 3224477198.0, 186.0, 4.0, 4.0, 1.0, 63986157.0, 249.0, 3.0, 0.0, 5.0, 2074776772.0, 253.0, 4.0, 0.0, 4.0, 536802284.0]


# ---- function_00041 (ejpSVPkUJ.js:26052) ----
def function_00041(variable_12253=UNDEF, *_extra):  # JS ignores extra args
    variable_12254 = UNDEF
    variable_12255 = UNDEF
    variable_12256 = UNDEF
    variable_12258 = UNDEF
    variable_12259 = UNDEF
    variable_12260 = UNDEF
    variable_12261 = UNDEF
    variable_12262 = UNDEF
    variable_12263 = UNDEF
    variable_12264 = UNDEF
    variable_12265 = UNDEF
    variable_12266 = UNDEF
    variable_12267 = UNDEF
    variable_12268 = UNDEF
    variable_12269 = UNDEF
    variable_12270 = UNDEF
    variable_12271 = UNDEF
    variable_12272 = UNDEF
    variable_12257 = UNDEF
    variable_12254 = 0.0
    while True:
        _t0 = lt(variable_12254, 6.0)
        if not truthy(_t0):
            break
        _t1 = variable_12254
        _t2 = ld(variable_12253, variable_12254)
        _t3 = _t2
        st(R.state, _t1, _t3)
        _t4 = tonum(variable_12254)
        variable_12254 = add(_t4, 1.0)
    _t5 = [0.0, 1.0, 2.0]
    variable_12255 = _t5
    variable_12256 = 0.0
    while True:
        _t6 = float(len(variable_12255))
        _t7 = lt(variable_12256, _t6)
        if not truthy(_t7):
            break
        _t8 = ld(variable_12255, variable_12256)
        _t9 = 3.0
        if seq(_t8, 1.0):
            _t9 = 0.0
        elif seq(_t8, 0.0):
            _t9 = 1.0
        elif seq(_t8, 2.0):
            _t9 = 2.0
        while True:
            if _t9 <= 0.0:
                _t10 = function_00019()
                _t11 = function_00114()
                _t12 = function_00190()
                _t13 = function_00021()
                _t14 = function_00754()
                _t15 = function_00144()
                _t16 = function_00215()
                break
            if _t9 <= 1.0:
                variable_12258 = 1.0
                while True:
                    _t17 = lt(variable_12258, 6.0)
                    if not truthy(_t17):
                        break
                    _t18 = sub(variable_12258, 1.0)
                    _t19 = ld(R.state, _t18)
                    variable_12259 = _t19
                    _t20 = shr(variable_12259, 27.0)
                    _t21 = band(_t20, 31.0)
                    _t22 = bor(_t21, 1.0)
                    variable_12260 = _t22
                    _t23 = shl(variable_12259, variable_12260)
                    _t24 = sub(32.0, variable_12260)
                    _t25 = shr(variable_12259, _t24)
                    _t26 = bor(_t23, _t25)
                    _t27 = _t26
                    st(R.scratch, 0.0, _t27)
                    _t28 = ld(R.scratch, 0.0)
                    variable_12261 = _t28
                    _t29 = mul(variable_12259, 2654435769.0)
                    _t30 = _t29
                    st(R.scratch, 0.0, _t30)
                    _t31 = variable_12258
                    _t32 = ld(R.state, variable_12258)
                    _t33 = bxor(_t32, variable_12261)
                    _t34 = ld(R.scratch, 0.0)
                    _t35 = bxor(_t33, _t34)
                    _t36 = _t35
                    st(R.state, _t31, _t36)
                    _t37 = tonum(variable_12258)
                    variable_12258 = add(_t37, 1.0)
                variable_12262 = 4.0
                while True:
                    _t38 = le(0.0, variable_12262)
                    if not truthy(_t38):
                        break
                    _t39 = add(variable_12262, 1.0)
                    _t40 = ld(R.state, _t39)
                    variable_12263 = _t40
                    _t41 = shr(variable_12263, 27.0)
                    _t42 = band(_t41, 31.0)
                    _t43 = bor(_t42, 1.0)
                    variable_12264 = _t43
                    _t44 = shl(variable_12263, variable_12264)
                    _t45 = sub(32.0, variable_12264)
                    _t46 = shr(variable_12263, _t45)
                    _t47 = bor(_t44, _t46)
                    _t48 = _t47
                    st(R.scratch, 0.0, _t48)
                    _t49 = ld(R.scratch, 0.0)
                    variable_12265 = _t49
                    _t50 = mul(variable_12263, 2654435769.0)
                    _t51 = _t50
                    st(R.scratch, 0.0, _t51)
                    _t52 = variable_12262
                    _t53 = ld(R.state, variable_12262)
                    _t54 = bxor(_t53, variable_12265)
                    _t55 = ld(R.scratch, 0.0)
                    _t56 = bxor(_t54, _t55)
                    _t57 = _t56
                    st(R.state, _t52, _t57)
                    _t58 = tonum(variable_12262)
                    variable_12262 = sub(_t58, 1.0)
                break
            if _t9 <= 2.0:
                variable_12266 = 1.0
                while True:
                    _t59 = lt(variable_12266, 6.0)
                    if not truthy(_t59):
                        break
                    _t60 = sub(variable_12266, 1.0)
                    _t61 = ld(R.state, _t60)
                    variable_12267 = _t61
                    _t62 = ld(R.state, variable_12266)
                    _t63 = shr(_t62, 27.0)
                    _t64 = band(_t63, 31.0)
                    _t65 = bor(_t64, 1.0)
                    variable_12268 = _t65
                    _t66 = variable_12266
                    _t67 = ld(R.state, variable_12266)
                    _t68 = shl(variable_12267, variable_12268)
                    _t69 = sub(32.0, variable_12268)
                    _t70 = shr(variable_12267, _t69)
                    _t71 = bxor(_t68, _t70)
                    _t72 = add(_t67, _t71)
                    _t73 = _t72
                    st(R.state, _t66, _t73)
                    _t74 = mul(461845907.0, variable_12267)
                    _t75 = _t74
                    st(R.scratch, 0.0, _t75)
                    _t76 = variable_12266
                    _t77 = ld(R.state, _t76)
                    _t78 = ld(R.scratch, 0.0)
                    _t79 = bxor(_t77, _t78)
                    st(R.state, _t76, _t79)
                    _t80 = tonum(variable_12266)
                    variable_12266 = add(_t80, 1.0)
                _t81 = sub(6.0, 2.0)
                variable_12269 = _t81
                while True:
                    _t82 = le(0.0, variable_12269)
                    if not truthy(_t82):
                        break
                    _t83 = add(variable_12269, 1.0)
                    _t84 = ld(R.state, _t83)
                    variable_12270 = _t84
                    _t85 = ld(R.state, variable_12269)
                    _t86 = shr(_t85, 27.0)
                    _t87 = band(_t86, 31.0)
                    _t88 = bor(_t87, 1.0)
                    variable_12271 = _t88
                    _t89 = variable_12269
                    _t90 = ld(R.state, variable_12269)
                    _t91 = shl(variable_12270, variable_12271)
                    _t92 = sub(32.0, variable_12271)
                    _t93 = shr(variable_12270, _t92)
                    _t94 = bor(_t91, _t93)
                    _t95 = add(_t90, _t94)
                    _t96 = _t95
                    st(R.state, _t89, _t96)
                    _t97 = mul(951274213.0, variable_12270)
                    _t98 = _t97
                    st(R.scratch, 0.0, _t98)
                    _t99 = variable_12269
                    _t100 = ld(R.state, _t99)
                    _t101 = ld(R.scratch, 0.0)
                    _t102 = bxor(_t100, _t101)
                    st(R.state, _t99, _t102)
                    _t103 = tonum(variable_12269)
                    variable_12269 = sub(_t103, 1.0)
                variable_12272 = 0.0
                while True:
                    _t104 = lt(variable_12272, 6.0)
                    if not truthy(_t104):
                        break
                    _t105 = ld(R.state, variable_12272)
                    variable_12257 = _t105
                    _t106 = variable_12257
                    _t107 = shr(variable_12257, 15.0)
                    _t108 = bxor(_t106, _t107)
                    variable_12257 = _t108
                    _t109 = mul(variable_12257, 461845907.0)
                    _t110 = _t109
                    st(R.scratch, 0.0, _t110)
                    _t111 = ld(R.scratch, 0.0)
                    _t112 = _t111
                    variable_12257 = _t112
                    _t113 = variable_12257
                    _t114 = shr(variable_12257, 13.0)
                    _t115 = bxor(_t113, _t114)
                    variable_12257 = _t115
                    _t116 = mul(variable_12257, 2654435769.0)
                    _t117 = _t116
                    st(R.scratch, 0.0, _t117)
                    _t118 = ld(R.scratch, 0.0)
                    _t119 = _t118
                    variable_12257 = _t119
                    _t120 = variable_12257
                    _t121 = shr(variable_12257, 15.0)
                    _t122 = bxor(_t120, _t121)
                    variable_12257 = _t122
                    _t123 = variable_12272
                    _t124 = variable_12257
                    st(R.state, _t123, _t124)
                    _t125 = tonum(variable_12272)
                    variable_12272 = add(_t125, 1.0)
                break
            break
        _t126 = tonum(variable_12256)
        variable_12256 = add(_t126, 1.0)
    return R.state
    return UNDEF


# ---- function_00019 (ejpSVPkUJ.js:1288) ----
def function_00019(*_extra):  # JS ignores extra args
    variable_06921 = UNDEF
    variable_06922 = UNDEF
    variable_06923 = UNDEF
    variable_06924 = UNDEF
    variable_06925 = UNDEF
    variable_06926 = UNDEF
    variable_06927 = UNDEF
    variable_06928 = UNDEF
    variable_06929 = UNDEF
    variable_06930 = UNDEF
    variable_06931 = UNDEF
    variable_06932 = UNDEF
    variable_06933 = UNDEF
    variable_06934 = UNDEF
    variable_06935 = UNDEF
    variable_06936 = UNDEF
    variable_06937 = UNDEF
    variable_06938 = UNDEF
    variable_06939 = UNDEF
    variable_06940 = UNDEF
    variable_06941 = UNDEF
    variable_06942 = UNDEF
    variable_06943 = UNDEF
    variable_06944 = UNDEF
    variable_06945 = UNDEF
    variable_06946 = UNDEF
    variable_06947 = UNDEF
    variable_06948 = UNDEF
    variable_06949 = UNDEF
    variable_06950 = UNDEF
    variable_06951 = UNDEF
    variable_06952 = UNDEF
    variable_06953 = UNDEF
    variable_06921 = 1.0
    while True:
        _t0 = lt(variable_06921, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_06921, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(_t2, 3417802197.0)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_06921
        _t6 = ld(R.state, variable_06921)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_06921)
        variable_06921 = add(_t10, 1.0)
    _t11 = ld(R.state, 3.0)
    variable_06922 = _t11
    _t12 = ld(R.state, 0.0)
    variable_06923 = _t12
    _t13 = shr(variable_06923, 28.0)
    _t14 = band(_t13, 3.0)
    _t15 = add(16.0, _t14)
    variable_06924 = _t15
    _t16 = shr(variable_06923, 24.0)
    _t17 = band(_t16, 3.0)
    _t18 = add(16.0, _t17)
    variable_06925 = _t18
    _t19 = shr(variable_06922, variable_06924)
    _t20 = bor(variable_06922, _t19)
    _t21 = shr(variable_06922, variable_06924)
    _t22 = band(variable_06922, _t21)
    _t23 = sub(_t20, _t22)
    _t24 = mul(1.0, _t23)
    variable_06926 = _t24
    _t25 = mul(2246822507.0, variable_06926)
    _t26 = _t25
    st(R.scratch, 0.0, _t26)
    _t27 = ld(R.scratch, 0.0)
    variable_06927 = _t27
    _t28 = shr(variable_06927, variable_06925)
    _t29 = bxor(variable_06927, _t28)
    _t30 = bnot(_t29)
    _t31 = bnot(_t30)
    variable_06928 = _t31
    _t32 = mul(variable_06928, 1818371886.0)
    _t33 = mul(_t32, 1.0)
    variable_06929 = _t33
    _t34 = bxor(variable_06929, variable_06923)
    _t35 = _t34
    st(R.state, 2.0, _t35)
    _t36 = ld(R.state, 1.0)
    variable_06930 = _t36
    _t37 = ld(R.state, 3.0)
    variable_06931 = _t37
    _t38 = shr(variable_06931, 27.0)
    _t39 = band(_t38, 31.0)
    _t40 = bor(_t39, 1.0)
    variable_06932 = _t40
    _t41 = shl(variable_06930, variable_06932)
    _t42 = sub(32.0, variable_06932)
    _t43 = shr(variable_06930, _t42)
    _t44 = add(_t41, _t43)
    _t45 = bor(_t44, 0.0)
    variable_06933 = _t45
    _t46 = bor(variable_06933, variable_06931)
    _t47 = band(variable_06933, variable_06931)
    _t48 = sub(_t46, _t47)
    _t49 = bor(_t48, 25533.0)
    _t50 = bor(variable_06933, variable_06931)
    _t51 = band(variable_06933, variable_06931)
    _t52 = sub(_t50, _t51)
    _t53 = band(_t52, 25533.0)
    _t54 = bnot(_t53)
    _t55 = band(_t49, _t54)
    _t56 = bxor(_t55, 654823327.0)
    _t57 = _t56
    st(R.state, 4.0, _t57)
    _t58 = ld(R.state, 5.0)
    variable_06934 = _t58
    _t59 = ld(R.state, 1.0)
    variable_06935 = _t59
    _t60 = shr(variable_06935, 28.0)
    _t61 = band(_t60, 3.0)
    _t62 = add(18.0, _t61)
    variable_06936 = _t62
    _t63 = shr(variable_06935, 24.0)
    _t64 = band(_t63, 3.0)
    _t65 = add(13.0, _t64)
    variable_06937 = _t65
    _t66 = shr(variable_06934, variable_06936)
    _t67 = bor(variable_06934, _t66)
    _t68 = shr(variable_06934, variable_06936)
    _t69 = band(variable_06934, _t68)
    _t70 = sub(_t67, _t69)
    _t71 = mul(1.0, _t70)
    variable_06938 = _t71
    _t72 = mul(variable_06938, 1367130551.0)
    _t73 = bor(_t72, 0.0)
    variable_06939 = _t73
    _t74 = shr(variable_06939, variable_06937)
    _t75 = bxor(variable_06939, _t74)
    _t76 = bor(_t75, 0.0)
    variable_06940 = _t76
    _t77 = mul(2246822507.0, variable_06940)
    _t78 = _t77
    st(R.scratch, 0.0, _t78)
    _t79 = ld(R.scratch, 0.0)
    variable_06941 = _t79
    _t80 = bxor(variable_06941, variable_06935)
    _t81 = bxor(_t80, 3350055390.0)
    _t82 = _t81
    st(R.state, 2.0, _t82)
    _t83 = ld(R.state, 3.0)
    variable_06942 = _t83
    _t84 = ld(R.state, 1.0)
    variable_06943 = _t84
    _t85 = shr(variable_06943, 27.0)
    _t86 = band(_t85, 31.0)
    _t87 = bor(_t86, 1.0)
    variable_06944 = _t87
    _t88 = shl(variable_06942, variable_06944)
    _t89 = sub(32.0, variable_06944)
    _t90 = shr(variable_06942, _t89)
    _t91 = bor(_t88, _t90)
    _t92 = bor(_t91, 0.0)
    variable_06945 = _t92
    _t93 = bxor(variable_06945, variable_06943)
    _t94 = bor(_t93, 44831.0)
    _t95 = bxor(variable_06945, variable_06943)
    _t96 = band(_t95, 44831.0)
    _t97 = sub(_t94, _t96)
    _t98 = bxor(_t97, 68326938.0)
    _t99 = _t98
    st(R.state, 4.0, _t99)
    _t100 = ld(R.state, 3.0)
    variable_06946 = _t100
    _t101 = ld(R.state, 2.0)
    variable_06947 = _t101
    _t102 = shr(variable_06947, 27.0)
    _t103 = band(_t102, 31.0)
    _t104 = bor(_t103, 1.0)
    variable_06948 = _t104
    _t105 = shr(variable_06946, 21.0)
    _t106 = bor(variable_06946, _t105)
    _t107 = shr(variable_06946, 21.0)
    _t108 = band(variable_06946, _t107)
    _t109 = bnot(_t108)
    _t110 = band(_t106, _t109)
    _t111 = mul(15.0, _t110)
    _t112 = mul(1.0, _t111)
    variable_06949 = _t112
    _t113 = bxor(variable_06949, variable_06947)
    _t114 = mul(241.0, _t113)
    _t115 = mul(_t114, 1.0)
    variable_06950 = _t115
    _t116 = shl(variable_06950, variable_06948)
    _t117 = sub(32.0, variable_06948)
    _t118 = shr(variable_06950, _t117)
    _t119 = bor(_t116, _t118)
    _t120 = bor(_t119, variable_06947)
    _t121 = shl(variable_06950, variable_06948)
    _t122 = sub(32.0, variable_06948)
    _t123 = shr(variable_06950, _t122)
    _t124 = bor(_t121, _t123)
    _t125 = band(_t124, variable_06947)
    _t126 = bnot(_t125)
    _t127 = band(_t120, _t126)
    _t128 = bxor(_t127, 3276922285.0)
    _t129 = _t128
    st(R.state, 4.0, _t129)
    variable_06951 = 4.0
    while True:
        _t130 = le(0.0, variable_06951)
        if not truthy(_t130):
            break
        _t131 = add(variable_06951, 1.0)
        _t132 = ld(R.state, _t131)
        variable_06952 = _t132
        _t133 = shr(variable_06952, 27.0)
        _t134 = band(_t133, 31.0)
        _t135 = bor(_t134, 1.0)
        variable_06953 = _t135
        _t136 = variable_06951
        _t137 = ld(R.state, variable_06951)
        _t138 = shl(variable_06952, variable_06953)
        _t139 = sub(32.0, variable_06953)
        _t140 = shr(variable_06952, _t139)
        _t141 = bor(_t138, _t140)
        _t142 = bxor(_t137, _t141)
        _t143 = _t142
        st(R.state, _t136, _t143)
        _t144 = tonum(variable_06951)
        variable_06951 = sub(_t144, 1.0)
    return UNDEF


# ---- function_00114 (ejpSVPkUJ.js:8629) ----
def function_00114(*_extra):  # JS ignores extra args
    variable_09445 = UNDEF
    variable_09446 = UNDEF
    variable_09447 = UNDEF
    variable_09448 = UNDEF
    variable_09449 = UNDEF
    variable_09450 = UNDEF
    variable_09451 = UNDEF
    variable_09452 = UNDEF
    variable_09453 = UNDEF
    variable_09454 = UNDEF
    variable_09455 = UNDEF
    variable_09456 = UNDEF
    variable_09457 = UNDEF
    variable_09458 = UNDEF
    variable_09459 = UNDEF
    variable_09460 = UNDEF
    variable_09461 = UNDEF
    variable_09462 = UNDEF
    variable_09463 = UNDEF
    variable_09464 = UNDEF
    variable_09465 = UNDEF
    variable_09466 = UNDEF
    variable_09467 = UNDEF
    variable_09468 = UNDEF
    variable_09469 = UNDEF
    variable_09470 = UNDEF
    variable_09471 = UNDEF
    variable_09472 = UNDEF
    variable_09473 = UNDEF
    variable_09474 = UNDEF
    variable_09475 = UNDEF
    variable_09476 = UNDEF
    variable_09477 = UNDEF
    variable_09478 = UNDEF
    variable_09479 = UNDEF
    variable_09480 = UNDEF
    variable_09445 = 1.0
    while True:
        _t0 = lt(variable_09445, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_09445, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(_t2, 3114818257.0)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_09445
        _t6 = ld(R.state, variable_09445)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_09445)
        variable_09445 = add(_t10, 1.0)
    _t11 = ld(R.state, 5.0)
    variable_09446 = _t11
    _t12 = ld(R.state, 4.0)
    variable_09447 = _t12
    _t13 = shr(variable_09446, 16.0)
    variable_09448 = _t13
    _t14 = band(variable_09446, 65535.0)
    variable_09449 = _t14
    _t15 = bor(variable_09447, 1.0)
    _t16 = mul(_t15, variable_09449)
    _t17 = mul(_t16, 1.0)
    _t18 = bor(_t17, 1989014348.0)
    _t19 = bor(variable_09447, 1.0)
    _t20 = mul(_t19, variable_09449)
    _t21 = mul(_t20, 1.0)
    _t22 = band(_t21, 1989014348.0)
    _t23 = sub(_t18, _t22)
    _t24 = _t23
    st(R.scratch, 0.0, _t24)
    _t25 = ld(R.scratch, 0.0)
    _t26 = shr(_t25, 16.0)
    _t27 = band(_t26, 65535.0)
    variable_09450 = _t27
    _t28 = bor(variable_09448, variable_09450)
    _t29 = band(variable_09448, variable_09450)
    _t30 = sub(_t28, _t29)
    variable_09451 = _t30
    variable_09452 = variable_09449
    _t31 = shl(variable_09447, 16.0)
    _t32 = sub(32.0, 16.0)
    _t33 = shr(variable_09447, _t32)
    _t34 = bor(_t31, _t33)
    _t35 = mul(_t34, 1.0)
    variable_09453 = _t35
    _t36 = bor(variable_09453, 1.0)
    _t37 = mul(variable_09451, _t36)
    _t38 = mul(1.0, _t37)
    _t39 = bxor(_t38, 3649364956.0)
    _t40 = _t39
    st(R.scratch, 0.0, _t40)
    _t41 = ld(R.scratch, 0.0)
    _t42 = shr(_t41, 16.0)
    _t43 = band(_t42, 65535.0)
    variable_09454 = _t43
    _t44 = bxor(variable_09452, variable_09454)
    variable_09455 = _t44
    variable_09456 = variable_09451
    _t45 = mul(65536.0, variable_09456)
    _t46 = bor(_t45, variable_09455)
    _t47 = bxor(_t46, variable_09447)
    _t48 = bor(_t47, 0.0)
    _t49 = _t48
    st(R.state, 3.0, _t49)
    _t50 = ld(R.state, 0.0)
    variable_09457 = _t50
    _t51 = ld(R.state, 2.0)
    variable_09458 = _t51
    _t52 = shl(variable_09458, 5.0)
    _t53 = sub(32.0, 5.0)
    _t54 = shr(variable_09458, _t53)
    _t55 = bxor(_t52, _t54)
    _t56 = bxor(variable_09457, _t55)
    variable_09459 = _t56
    _t57 = mul(1664525.0, variable_09459)
    _t58 = add(_t57, 1013904223.0)
    _t59 = bnot(_t58)
    _t60 = bnot(_t59)
    variable_09460 = _t60
    _t61 = bor(variable_09460, variable_09458)
    _t62 = band(variable_09460, variable_09458)
    _t63 = bnot(_t62)
    _t64 = band(_t61, _t63)
    _t65 = shr(variable_09457, 16.0)
    _t66 = shl(variable_09457, 16.0)
    _t67 = bor(_t65, _t66)
    _t68 = bor(_t64, _t67)
    _t69 = bor(variable_09460, variable_09458)
    _t70 = band(variable_09460, variable_09458)
    _t71 = bnot(_t70)
    _t72 = band(_t69, _t71)
    _t73 = shr(variable_09457, 16.0)
    _t74 = shl(variable_09457, 16.0)
    _t75 = bor(_t73, _t74)
    _t76 = band(_t72, _t75)
    _t77 = bnot(_t76)
    _t78 = band(_t68, _t77)
    _t79 = bxor(_t78, 2271312821.0)
    _t80 = _t79
    st(R.state, 3.0, _t80)
    _t81 = ld(R.state, 4.0)
    variable_09461 = _t81
    _t82 = ld(R.state, 3.0)
    variable_09462 = _t82
    _t83 = shr(variable_09462, 27.0)
    _t84 = band(_t83, 31.0)
    _t85 = bor(_t84, 1.0)
    variable_09463 = _t85
    _t86 = shr(variable_09461, 17.0)
    _t87 = bxor(variable_09461, _t86)
    _t88 = mul(_t87, 5.0)
    _t89 = bnot(_t88)
    _t90 = bnot(_t89)
    variable_09464 = _t90
    _t91 = bxor(variable_09464, variable_09462)
    _t92 = mul(_t91, 251.0)
    _t93 = mul(1.0, _t92)
    variable_09465 = _t93
    _t94 = shl(variable_09465, variable_09463)
    _t95 = sub(32.0, variable_09463)
    _t96 = shr(variable_09465, _t95)
    _t97 = add(_t94, _t96)
    _t98 = bor(_t97, variable_09462)
    _t99 = shl(variable_09465, variable_09463)
    _t100 = sub(32.0, variable_09463)
    _t101 = shr(variable_09465, _t100)
    _t102 = add(_t99, _t101)
    _t103 = band(_t102, variable_09462)
    _t104 = bnot(_t103)
    _t105 = band(_t98, _t104)
    _t106 = _t105
    st(R.state, 0.0, _t106)
    _t107 = ld(R.state, 0.0)
    variable_09466 = _t107
    _t108 = ld(R.state, 3.0)
    variable_09467 = _t108
    _t109 = shr(variable_09467, 28.0)
    _t110 = band(_t109, 3.0)
    _t111 = add(16.0, _t110)
    variable_09468 = _t111
    _t112 = shr(variable_09467, 24.0)
    _t113 = band(_t112, 3.0)
    _t114 = add(13.0, _t113)
    variable_09469 = _t114
    _t115 = shr(variable_09466, variable_09468)
    _t116 = bxor(variable_09466, _t115)
    _t117 = bor(_t116, 0.0)
    variable_09470 = _t117
    _t118 = mul(461845907.0, variable_09470)
    _t119 = bor(_t118, 0.0)
    variable_09471 = _t119
    _t120 = shr(variable_09471, variable_09469)
    _t121 = bxor(variable_09471, _t120)
    _t122 = _t121
    st(R.scratch, 0.0, _t122)
    _t123 = ld(R.scratch, 0.0)
    variable_09472 = _t123
    _t124 = mul(773529912.0, variable_09472)
    _t125 = _t124
    st(R.scratch, 0.0, _t125)
    _t126 = ld(R.scratch, 0.0)
    variable_09473 = _t126
    _t127 = bxor(variable_09473, variable_09467)
    _t128 = _t127
    st(R.state, 2.0, _t128)
    _t129 = ld(R.state, 2.0)
    variable_09474 = _t129
    _t130 = ld(R.state, 5.0)
    variable_09475 = _t130
    _t131 = shl(variable_09475, 5.0)
    _t132 = sub(32.0, 5.0)
    _t133 = shr(variable_09475, _t132)
    _t134 = add(_t131, _t133)
    _t135 = bxor(variable_09474, _t134)
    variable_09476 = _t135
    _t136 = mul(1103515245.0, variable_09476)
    _t137 = add(_t136, 12345.0)
    _t138 = bnot(_t137)
    _t139 = bnot(_t138)
    variable_09477 = _t139
    _t140 = bxor(variable_09477, variable_09475)
    _t141 = shr(variable_09474, 16.0)
    _t142 = shl(variable_09474, 16.0)
    _t143 = bor(_t141, _t142)
    _t144 = bxor(_t140, _t143)
    _t145 = bxor(_t144, 310411102.0)
    _t146 = _t145
    st(R.state, 4.0, _t146)
    variable_09478 = 4.0
    while True:
        _t147 = le(0.0, variable_09478)
        if not truthy(_t147):
            break
        _t148 = add(variable_09478, 1.0)
        _t149 = ld(R.state, _t148)
        variable_09479 = _t149
        _t150 = shr(variable_09479, 27.0)
        _t151 = band(_t150, 31.0)
        _t152 = bor(_t151, 1.0)
        variable_09480 = _t152
        _t153 = variable_09478
        _t154 = ld(R.state, variable_09478)
        _t155 = shl(variable_09479, variable_09480)
        _t156 = sub(32.0, variable_09480)
        _t157 = shr(variable_09479, _t156)
        _t158 = add(_t155, _t157)
        _t159 = bxor(_t154, _t158)
        _t160 = _t159
        st(R.state, _t153, _t160)
        _t161 = tonum(variable_09478)
        variable_09478 = sub(_t161, 1.0)
    return UNDEF


# ---- function_00190 (ejpSVPkUJ.js:20489) ----
def function_00190(*_extra):  # JS ignores extra args
    variable_11720 = UNDEF
    variable_11721 = UNDEF
    variable_11722 = UNDEF
    variable_11723 = UNDEF
    variable_11724 = UNDEF
    variable_11725 = UNDEF
    variable_11726 = UNDEF
    variable_11727 = UNDEF
    variable_11728 = UNDEF
    variable_11729 = UNDEF
    variable_11730 = UNDEF
    variable_11731 = UNDEF
    variable_11732 = UNDEF
    variable_11733 = UNDEF
    variable_11734 = UNDEF
    variable_11735 = UNDEF
    variable_11736 = UNDEF
    variable_11737 = UNDEF
    variable_11738 = UNDEF
    variable_11739 = UNDEF
    variable_11740 = UNDEF
    variable_11741 = UNDEF
    variable_11742 = UNDEF
    variable_11743 = UNDEF
    variable_11744 = UNDEF
    variable_11745 = UNDEF
    variable_11746 = UNDEF
    variable_11747 = UNDEF
    variable_11748 = UNDEF
    variable_11749 = UNDEF
    variable_11750 = UNDEF
    variable_11751 = UNDEF
    variable_11752 = UNDEF
    variable_11753 = UNDEF
    variable_11754 = UNDEF
    variable_11755 = UNDEF
    variable_11756 = UNDEF
    variable_11720 = 1.0
    while True:
        _t0 = lt(variable_11720, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_11720, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(_t2, 2332741021.0)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_11720
        _t6 = ld(R.state, variable_11720)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_11720)
        variable_11720 = add(_t10, 1.0)
    _t11 = ld(R.state, 5.0)
    variable_11721 = _t11
    _t12 = ld(R.state, 1.0)
    variable_11722 = _t12
    _t13 = shl(variable_11722, 5.0)
    _t14 = neg(5.0)
    _t15 = band(_t14, 31.0)
    _t16 = shr(variable_11722, _t15)
    _t17 = bor(_t13, _t16)
    _t18 = bor(variable_11721, _t17)
    _t19 = mul(32.0, variable_11722)
    _t20 = neg(5.0)
    _t21 = band(_t20, 31.0)
    _t22 = shr(variable_11722, _t21)
    _t23 = bor(_t19, _t22)
    _t24 = band(variable_11721, _t23)
    _t25 = sub(_t18, _t24)
    variable_11723 = _t25
    _t26 = mul(1103515245.0, variable_11723)
    _t27 = add(_t26, 12345.0)
    _t28 = _t27
    st(R.scratch, 0.0, _t28)
    _t29 = ld(R.scratch, 0.0)
    variable_11724 = _t29
    _t30 = bor(variable_11724, variable_11722)
    _t31 = band(variable_11724, variable_11722)
    _t32 = bnot(_t31)
    _t33 = band(_t30, _t32)
    _t34 = shr(variable_11721, 16.0)
    _t35 = shl(variable_11721, 16.0)
    _t36 = bor(_t34, _t35)
    _t37 = bxor(_t33, _t36)
    _t38 = _t37
    st(R.state, 4.0, _t38)
    _t39 = ld(R.state, 0.0)
    variable_11725 = _t39
    _t40 = ld(R.state, 1.0)
    variable_11726 = _t40
    _t41 = shl(variable_11726, 5.0)
    _t42 = neg(5.0)
    _t43 = band(_t42, 31.0)
    _t44 = shr(variable_11726, _t43)
    _t45 = bor(_t41, _t44)
    _t46 = bor(variable_11725, _t45)
    _t47 = shl(variable_11726, 5.0)
    _t48 = neg(5.0)
    _t49 = band(_t48, 31.0)
    _t50 = shr(variable_11726, _t49)
    _t51 = bor(_t47, _t50)
    _t52 = band(variable_11725, _t51)
    _t53 = bnot(_t52)
    _t54 = band(_t46, _t53)
    variable_11727 = _t54
    _t55 = mul(134775813.0, variable_11727)
    _t56 = add(_t55, 1.0)
    _t57 = bnot(_t56)
    _t58 = bnot(_t57)
    variable_11728 = _t58
    _t59 = bxor(variable_11728, variable_11726)
    _t60 = shr(variable_11725, 16.0)
    _t61 = shl(variable_11725, 16.0)
    _t62 = bor(_t60, _t61)
    _t63 = bxor(_t59, _t62)
    _t64 = _t63
    st(R.state, 4.0, _t64)
    _t65 = ld(R.state, 5.0)
    variable_11729 = _t65
    _t66 = ld(R.state, 3.0)
    variable_11730 = _t66
    _t67 = shr(variable_11730, 27.0)
    _t68 = band(_t67, 31.0)
    _t69 = bor(_t68, 1.0)
    variable_11731 = _t69
    _t70 = shr(variable_11730, 22.0)
    _t71 = band(_t70, 31.0)
    _t72 = bor(_t71, 1.0)
    variable_11732 = _t72
    _t73 = add(variable_11729, variable_11730)
    _t74 = _t73
    st(R.scratch, 0.0, _t74)
    _t75 = ld(R.scratch, 0.0)
    variable_11733 = _t75
    _t76 = shl(variable_11733, variable_11731)
    _t77 = neg(variable_11731)
    _t78 = band(_t77, 31.0)
    _t79 = shr(variable_11733, _t78)
    _t80 = bor(_t76, _t79)
    _t81 = mul(1.0, _t80)
    variable_11734 = _t81
    _t82 = bxor(variable_11734, variable_11730)
    variable_11735 = _t82
    _t83 = add(variable_11735, 4016667810.0)
    _t84 = mul(1.0, _t83)
    variable_11736 = _t84
    _t85 = shl(variable_11736, variable_11732)
    _t86 = sub(32.0, variable_11732)
    _t87 = shr(variable_11736, _t86)
    _t88 = add(_t85, _t87)
    _t89 = imul(_t88, 1.0)
    variable_11737 = _t89
    _t90 = bxor(variable_11737, variable_11729)
    _t91 = bxor(_t90, 2929490764.0)
    _t92 = _t91
    st(R.state, 4.0, _t92)
    _t93 = ld(R.state, 0.0)
    variable_11738 = _t93
    _t94 = ld(R.state, 2.0)
    variable_11739 = _t94
    _t95 = shr(variable_11738, 16.0)
    variable_11740 = _t95
    _t96 = band(variable_11738, 65535.0)
    variable_11741 = _t96
    _t97 = bor(variable_11739, 1.0)
    _t98 = mul(variable_11741, _t97)
    _t99 = bnot(_t98)
    _t100 = bnot(_t99)
    _t101 = bxor(_t100, 3325214490.0)
    _t102 = _t101
    st(R.scratch, 0.0, _t102)
    _t103 = ld(R.scratch, 0.0)
    _t104 = shr(_t103, 16.0)
    _t105 = band(_t104, 65535.0)
    variable_11742 = _t105
    _t106 = bxor(variable_11740, variable_11742)
    variable_11743 = _t106
    variable_11744 = variable_11741
    _t107 = shl(variable_11739, 15.0)
    _t108 = sub(32.0, 15.0)
    _t109 = shr(variable_11739, _t108)
    _t110 = add(_t107, _t109)
    _t111 = bnot(_t110)
    _t112 = bnot(_t111)
    variable_11745 = _t112
    _t113 = bor(variable_11745, 1.0)
    _t114 = mul(_t113, variable_11743)
    _t115 = mul(_t114, 1.0)
    _t116 = bxor(_t115, 3097028184.0)
    _t117 = _t116
    st(R.scratch, 0.0, _t117)
    _t118 = ld(R.scratch, 0.0)
    _t119 = shr(_t118, 16.0)
    _t120 = band(_t119, 65535.0)
    variable_11746 = _t120
    _t121 = bxor(variable_11744, variable_11746)
    variable_11747 = _t121
    variable_11748 = variable_11743
    _t122 = shl(variable_11748, 16.0)
    _t123 = bor(_t122, variable_11747)
    _t124 = bor(_t123, variable_11739)
    _t125 = shl(variable_11748, 16.0)
    _t126 = bor(_t125, variable_11747)
    _t127 = band(_t126, variable_11739)
    _t128 = bnot(_t127)
    _t129 = band(_t124, _t128)
    _t130 = imul(_t129, 1.0)
    _t131 = _t130
    st(R.state, 4.0, _t131)
    _t132 = ld(R.state, 1.0)
    variable_11749 = _t132
    _t133 = ld(R.state, 2.0)
    variable_11750 = _t133
    _t134 = shr(variable_11750, 27.0)
    _t135 = band(_t134, 31.0)
    _t136 = bor(_t135, 1.0)
    variable_11751 = _t136
    _t137 = shr(variable_11749, 8.0)
    _t138 = bxor(variable_11749, _t137)
    _t139 = mul(_t138, 125.0)
    _t140 = _t139
    st(R.scratch, 0.0, _t140)
    _t141 = ld(R.scratch, 0.0)
    variable_11752 = _t141
    _t142 = bxor(variable_11752, variable_11750)
    _t143 = mul(_t142, 27.0)
    _t144 = bnot(_t143)
    _t145 = bnot(_t144)
    variable_11753 = _t145
    _t146 = shl(variable_11753, variable_11751)
    _t147 = sub(32.0, variable_11751)
    _t148 = shr(variable_11753, _t147)
    _t149 = bor(_t146, _t148)
    _t150 = bxor(_t149, variable_11750)
    _t151 = bxor(_t150, 2235757225.0)
    _t152 = _t151
    st(R.state, 5.0, _t152)
    variable_11754 = 4.0
    while True:
        _t153 = le(0.0, variable_11754)
        if not truthy(_t153):
            break
        _t154 = add(variable_11754, 1.0)
        _t155 = ld(R.state, _t154)
        variable_11755 = _t155
        _t156 = shr(variable_11755, 27.0)
        _t157 = band(_t156, 31.0)
        _t158 = bor(_t157, 1.0)
        variable_11756 = _t158
        _t159 = variable_11754
        _t160 = ld(R.state, variable_11754)
        _t161 = shl(variable_11755, variable_11756)
        _t162 = sub(32.0, variable_11756)
        _t163 = shr(variable_11755, _t162)
        _t164 = bor(_t161, _t163)
        _t165 = bxor(_t160, _t164)
        _t166 = _t165
        st(R.state, _t159, _t166)
        _t167 = tonum(variable_11754)
        variable_11754 = sub(_t167, 1.0)
    return UNDEF


# ---- function_00021 (ejpSVPkUJ.js:2061) ----
def function_00021(*_extra):  # JS ignores extra args
    variable_07282 = UNDEF
    variable_07283 = UNDEF
    variable_07284 = UNDEF
    variable_07285 = UNDEF
    variable_07286 = UNDEF
    variable_07287 = UNDEF
    variable_07288 = UNDEF
    variable_07289 = UNDEF
    variable_07290 = UNDEF
    variable_07291 = UNDEF
    variable_07292 = UNDEF
    variable_07293 = UNDEF
    variable_07294 = UNDEF
    variable_07295 = UNDEF
    variable_07296 = UNDEF
    variable_07297 = UNDEF
    variable_07298 = UNDEF
    variable_07299 = UNDEF
    variable_07300 = UNDEF
    variable_07301 = UNDEF
    variable_07302 = UNDEF
    variable_07303 = UNDEF
    variable_07304 = UNDEF
    _t0 = ld(R.state, 5.0)
    _t1 = ld(R.state, 0.0)
    _t2 = ld(R.state, 5.0)
    _t3 = ld(R.state, 1.0)
    _t4 = R.w._57(R.state_ptr, _t0, _t1, _t2, _t3)
    _t5 = [*C_variable_04089, *C_variable_05314, *C_variable_05596, *C_variable_04793, *C_variable_01178]
    variable_07282 = _t5
    variable_07283 = 0.0
    while True:
        _t6 = lt(variable_07283, 6.0)
        if not truthy(_t6):
            break
        variable_07284 = 0.0
        while True:
            _t7 = float(len(variable_07282))
            _t8 = lt(variable_07284, _t7)
            if not truthy(_t8):
                break
            _t9 = variable_07282
            _t10 = tonum(variable_07284)
            variable_07284 = add(_t10, 1.0)
            _t11 = ld(_t9, _t10)
            variable_07285 = _t11
            _t12 = variable_07282
            _t13 = tonum(variable_07284)
            variable_07284 = add(_t13, 1.0)
            _t14 = ld(_t12, _t13)
            variable_07286 = _t14
            _t15 = variable_07282
            _t16 = tonum(variable_07284)
            variable_07284 = add(_t16, 1.0)
            _t17 = ld(_t15, _t16)
            variable_07287 = _t17
            _t18 = variable_07282
            _t19 = tonum(variable_07284)
            variable_07284 = add(_t19, 1.0)
            _t20 = ld(_t18, _t19)
            variable_07288 = _t20
            _t21 = variable_07282
            _t22 = tonum(variable_07284)
            variable_07284 = add(_t22, 1.0)
            _t23 = ld(_t21, _t22)
            variable_07289 = _t23
            _t24 = 12.0
            if seq(variable_07285, 41.0):
                _t24 = 0.0
            elif seq(variable_07285, 238.0):
                _t24 = 1.0
            elif seq(variable_07285, 253.0):
                _t24 = 2.0
            elif seq(variable_07285, 135.0):
                _t24 = 3.0
            elif seq(variable_07285, 243.0):
                _t24 = 4.0
            elif seq(variable_07285, 78.0):
                _t24 = 5.0
            elif seq(variable_07285, 110.0):
                _t24 = 6.0
            elif seq(variable_07285, 168.0):
                _t24 = 7.0
            elif seq(variable_07285, 222.0):
                _t24 = 8.0
            elif seq(variable_07285, 248.0):
                _t24 = 9.0
            elif seq(variable_07285, 186.0):
                _t24 = 10.0
            elif seq(variable_07285, 249.0):
                _t24 = 11.0
            while True:
                if _t24 <= 0.0:
                    _t25 = variable_07286
                    _t26 = ld(R.state, variable_07287)
                    _t27 = ld(R.state, variable_07288)
                    _t28 = R.w._40(_t26, _t27, variable_07289)
                    _t29 = _t28
                    st(R.state, _t25, _t29)
                    break
                if _t24 <= 1.0:
                    _t30 = ld(R.state, variable_07287)
                    _t31 = bxor(_t30, variable_07289)
                    variable_07290 = _t31
                    _t32 = shr(variable_07290, 16.0)
                    _t33 = bxor(variable_07290, _t32)
                    _t34 = mul(2246822507.0, _t33)
                    _t35 = shr(_t34, 0.0)
                    _t36 = _t35
                    variable_07290 = _t36
                    _t37 = shr(variable_07290, 13.0)
                    _t38 = bxor(variable_07290, _t37)
                    _t39 = mul(3266489909.0, _t38)
                    _t40 = shr(_t39, 0.0)
                    _t41 = _t40
                    variable_07290 = _t41
                    _t42 = variable_07286
                    _t43 = shr(variable_07290, 16.0)
                    _t44 = bxor(variable_07290, _t43)
                    _t45 = ld(R.state, variable_07288)
                    _t46 = bxor(_t44, _t45)
                    _t47 = shr(_t46, 0.0)
                    _t48 = _t47
                    st(R.state, _t42, _t48)
                    break
                if _t24 <= 2.0:
                    _t49 = variable_07286
                    _t50 = ld(R.state, variable_07287)
                    _t51 = mul(_t50, 2951404519.0)
                    _t52 = ld(R.state, variable_07288)
                    _t53 = bxor(_t51, _t52)
                    _t54 = bxor(_t53, variable_07289)
                    _t55 = shr(_t54, 0.0)
                    _t56 = _t55
                    st(R.state, _t49, _t56)
                    break
                if _t24 <= 3.0:
                    _t57 = variable_07286
                    _t58 = ld(R.state, variable_07287)
                    _t59 = ld(R.state, variable_07288)
                    _t60 = R.w._49(_t58, _t59, variable_07289)
                    _t61 = _t60
                    st(R.state, _t57, _t61)
                    break
                if _t24 <= 4.0:
                    _t62 = ld(R.state, variable_07287)
                    _t63 = bxor(_t62, variable_07289)
                    variable_07290 = _t63
                    _t64 = shr(variable_07290, 16.0)
                    variable_07291 = _t64
                    _t65 = band(variable_07290, 65535.0)
                    variable_07292 = _t65
                    _t66 = ld(R.state, variable_07288)
                    variable_07293 = _t66
                    _t67 = bor(variable_07293, 1.0)
                    _t68 = mul(variable_07292, _t67)
                    _t69 = shr(_t68, 0.0)
                    _t70 = bxor(_t69, 3065923419.0)
                    _t71 = shr(_t70, 16.0)
                    _t72 = band(_t71, 65535.0)
                    variable_07294 = _t72
                    _t73 = bxor(variable_07291, variable_07294)
                    variable_07295 = _t73
                    _t74 = shl(variable_07293, 13.0)
                    _t75 = shr(variable_07293, 19.0)
                    _t76 = bor(_t74, _t75)
                    _t77 = shr(_t76, 0.0)
                    variable_07296 = _t77
                    _t78 = bor(variable_07296, 1.0)
                    _t79 = mul(_t78, variable_07295)
                    _t80 = shr(_t79, 0.0)
                    _t81 = bxor(_t80, 690247826.0)
                    _t82 = shr(_t81, 16.0)
                    _t83 = band(_t82, 65535.0)
                    variable_07297 = _t83
                    _t84 = variable_07286
                    _t85 = shl(variable_07295, 16.0)
                    _t86 = bxor(variable_07292, variable_07297)
                    _t87 = bor(_t85, _t86)
                    _t88 = bxor(_t87, variable_07293)
                    _t89 = shr(_t88, 0.0)
                    _t90 = _t89
                    st(R.state, _t84, _t90)
                    break
                if _t24 <= 5.0:
                    _t91 = variable_07286
                    _t92 = ld(R.state, variable_07287)
                    _t93 = ld(R.state, variable_07288)
                    _t94 = R.w._0(_t92, _t93, variable_07289)
                    _t95 = _t94
                    st(R.state, _t91, _t95)
                    break
                if _t24 <= 6.0:
                    _t96 = ld(R.state, variable_07287)
                    _t97 = ld(R.state, variable_07288)
                    _t98 = add(_t96, _t97)
                    _t99 = shr(_t98, 0.0)
                    variable_07290 = _t99
                    _t100 = shr(variable_07290, 27.0)
                    _t101 = band(_t100, 31.0)
                    _t102 = bor(_t101, 1.0)
                    variable_07298 = _t102
                    _t103 = shl(variable_07290, variable_07298)
                    _t104 = sub(32.0, variable_07298)
                    _t105 = shr(variable_07290, _t104)
                    _t106 = bor(_t103, _t105)
                    _t107 = shr(_t106, 0.0)
                    _t108 = _t107
                    variable_07290 = _t108
                    _t109 = variable_07286
                    _t110 = bxor(variable_07290, variable_07289)
                    _t111 = bxor(_t110, 1614109212.0)
                    _t112 = shr(_t111, 0.0)
                    _t113 = _t112
                    st(R.state, _t109, _t113)
                    break
                if _t24 <= 7.0:
                    _t114 = ld(R.state, variable_07287)
                    variable_07290 = _t114
                    _t115 = shr(variable_07290, 19.0)
                    _t116 = bxor(variable_07290, _t115)
                    _t117 = ld(R.state, variable_07288)
                    _t118 = bxor(_t116, _t117)
                    _t119 = shr(_t118, 0.0)
                    _t120 = _t119
                    variable_07290 = _t120
                    _t121 = variable_07286
                    _t122 = bxor(variable_07290, variable_07289)
                    _t123 = bxor(_t122, 3278964652.0)
                    _t124 = shr(_t123, 0.0)
                    _t125 = _t124
                    st(R.state, _t121, _t125)
                    break
                if _t24 <= 8.0:
                    _t126 = ld(R.state, variable_07287)
                    _t127 = add(_t126, variable_07289)
                    _t128 = shr(_t127, 0.0)
                    variable_07290 = _t128
                    _t129 = ld(R.state, variable_07288)
                    _t130 = shr(_t129, 27.0)
                    _t131 = band(_t130, 31.0)
                    _t132 = bor(_t131, 1.0)
                    variable_07298 = _t132
                    _t133 = variable_07286
                    _t134 = shl(variable_07290, variable_07298)
                    _t135 = sub(32.0, variable_07298)
                    _t136 = shr(variable_07290, _t135)
                    _t137 = bor(_t134, _t136)
                    _t138 = ld(R.state, variable_07288)
                    _t139 = bxor(_t137, _t138)
                    _t140 = bxor(_t139, 2787938079.0)
                    _t141 = shr(_t140, 0.0)
                    _t142 = _t141
                    st(R.state, _t133, _t142)
                    break
                if _t24 <= 9.0:
                    _t143 = variable_07286
                    _t144 = ld(R.state, variable_07287)
                    _t145 = ld(R.state, variable_07288)
                    _t146 = R.w._3(_t144, _t145, variable_07289)
                    _t147 = _t146
                    st(R.state, _t143, _t147)
                    break
                if _t24 <= 10.0:
                    _t148 = variable_07286
                    _t149 = ld(R.state, variable_07287)
                    _t150 = mul(3458184455.0, _t149)
                    _t151 = ld(R.state, variable_07288)
                    _t152 = bxor(_t150, _t151)
                    _t153 = bxor(_t152, variable_07289)
                    _t154 = shr(_t153, 0.0)
                    _t155 = _t154
                    st(R.state, _t148, _t155)
                    break
                if _t24 <= 11.0:
                    _t156 = variable_07286
                    _t157 = ld(R.state, variable_07287)
                    _t158 = ld(R.state, variable_07288)
                    _t159 = R.w._4(_t157, _t158, variable_07289)
                    _t160 = _t159
                    st(R.state, _t156, _t160)
                    break
                break
        variable_07299 = 1.0
        while True:
            _t161 = lt(variable_07299, 6.0)
            if not truthy(_t161):
                break
            _t162 = sub(variable_07299, 1.0)
            _t163 = ld(R.state, _t162)
            variable_07300 = _t163
            _t164 = shr(variable_07300, 27.0)
            _t165 = band(_t164, 31.0)
            _t166 = bor(_t165, 1.0)
            variable_07301 = _t166
            _t167 = variable_07299
            _t168 = ld(R.state, variable_07299)
            _t169 = shl(variable_07300, variable_07301)
            _t170 = sub(32.0, variable_07301)
            _t171 = shr(variable_07300, _t170)
            _t172 = bor(_t169, _t171)
            _t173 = bxor(_t168, _t172)
            _t174 = shr(_t173, 0.0)
            _t175 = _t174
            st(R.state, _t167, _t175)
            _t176 = tonum(variable_07299)
            variable_07299 = add(_t176, 1.0)
        variable_07302 = 4.0
        while True:
            _t177 = le(0.0, variable_07302)
            if not truthy(_t177):
                break
            _t178 = add(variable_07302, 1.0)
            _t179 = ld(R.state, _t178)
            variable_07303 = _t179
            _t180 = shr(variable_07303, 27.0)
            _t181 = band(_t180, 31.0)
            _t182 = bor(_t181, 1.0)
            variable_07304 = _t182
            _t183 = variable_07302
            _t184 = ld(R.state, variable_07302)
            _t185 = shl(variable_07303, variable_07304)
            _t186 = sub(32.0, variable_07304)
            _t187 = shr(variable_07303, _t186)
            _t188 = bor(_t185, _t187)
            _t189 = bxor(_t184, _t188)
            _t190 = shr(_t189, 0.0)
            _t191 = _t190
            st(R.state, _t183, _t191)
            _t192 = tonum(variable_07302)
            variable_07302 = sub(_t192, 1.0)
        _t193 = tonum(variable_07283)
        variable_07283 = add(_t193, 1.0)
    _t194 = ld(R.state, 5.0)
    _t195 = ld(R.state, 1.0)
    _t196 = ld(R.state, 4.0)
    _t197 = ld(R.state, 3.0)
    _t198 = R.w._52(R.state_ptr, _t194, _t195, _t196, _t197)
    _t199 = ld(R.state, 2.0)
    _t200 = ld(R.state, 3.0)
    _t201 = R.w._54(R.state_ptr, _t199, _t200)
    return UNDEF


# ---- function_00754 (ejpSVPkUJ.js:74471) ----
def function_00754(*_extra):  # JS ignores extra args
    variable_16824 = UNDEF
    variable_16825 = UNDEF
    variable_16826 = UNDEF
    variable_16827 = UNDEF
    variable_16828 = UNDEF
    variable_16829 = UNDEF
    variable_16830 = UNDEF
    variable_16831 = UNDEF
    variable_16832 = UNDEF
    variable_16833 = UNDEF
    variable_16834 = UNDEF
    variable_16835 = UNDEF
    variable_16836 = UNDEF
    variable_16837 = UNDEF
    variable_16838 = UNDEF
    variable_16839 = UNDEF
    variable_16840 = UNDEF
    variable_16841 = UNDEF
    variable_16842 = UNDEF
    variable_16843 = UNDEF
    variable_16844 = UNDEF
    variable_16845 = UNDEF
    variable_16846 = UNDEF
    variable_16847 = UNDEF
    variable_16848 = UNDEF
    variable_16849 = UNDEF
    variable_16850 = UNDEF
    variable_16851 = UNDEF
    variable_16852 = UNDEF
    variable_16853 = UNDEF
    variable_16854 = UNDEF
    variable_16855 = UNDEF
    variable_16856 = UNDEF
    variable_16857 = UNDEF
    variable_16858 = UNDEF
    variable_16859 = UNDEF
    variable_16860 = UNDEF
    variable_16861 = UNDEF
    variable_16862 = UNDEF
    variable_16863 = UNDEF
    variable_16824 = 1.0
    while True:
        _t0 = lt(variable_16824, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_16824, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(1887693895.0, _t2)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_16824
        _t6 = ld(R.state, variable_16824)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_16824)
        variable_16824 = add(_t10, 1.0)
    _t11 = ld(R.state, 5.0)
    variable_16825 = _t11
    _t12 = ld(R.state, 1.0)
    variable_16826 = _t12
    _t13 = shr(variable_16825, 16.0)
    variable_16827 = _t13
    _t14 = band(variable_16825, 65535.0)
    variable_16828 = _t14
    _t15 = bor(variable_16826, 1.0)
    _t16 = mul(_t15, variable_16828)
    _t17 = _t16
    st(R.scratch, 0.0, _t17)
    _t18 = ld(R.scratch, 0.0)
    _t19 = bor(_t18, 1140086266.0)
    _t20 = bor(variable_16826, 1.0)
    _t21 = mul(variable_16828, _t20)
    _t22 = _t21
    st(R.scratch, 0.0, _t22)
    _t23 = ld(R.scratch, 0.0)
    _t24 = band(_t23, 1140086266.0)
    _t25 = sub(_t19, _t24)
    _t26 = _t25
    st(R.scratch, 0.0, _t26)
    _t27 = ld(R.scratch, 0.0)
    _t28 = shr(_t27, 16.0)
    _t29 = band(_t28, 65535.0)
    variable_16829 = _t29
    _t30 = bxor(variable_16827, variable_16829)
    variable_16830 = _t30
    variable_16831 = variable_16828
    _t31 = shl(variable_16826, 11.0)
    _t32 = neg(11.0)
    _t33 = band(_t32, 31.0)
    _t34 = shr(variable_16826, _t33)
    _t35 = bor(_t31, _t34)
    _t36 = mul(1.0, _t35)
    variable_16832 = _t36
    _t37 = bor(variable_16832, 1.0)
    _t38 = mul(variable_16830, _t37)
    _t39 = imul(_t38, 1.0)
    _t40 = bxor(_t39, 178262619.0)
    _t41 = _t40
    st(R.scratch, 0.0, _t41)
    _t42 = ld(R.scratch, 0.0)
    _t43 = shr(_t42, 16.0)
    _t44 = band(_t43, 65535.0)
    variable_16833 = _t44
    _t45 = bxor(variable_16831, variable_16833)
    variable_16834 = _t45
    variable_16835 = variable_16830
    _t46 = shl(variable_16835, 16.0)
    _t47 = bor(_t46, variable_16834)
    _t48 = bor(_t47, variable_16826)
    _t49 = shl(variable_16835, 16.0)
    _t50 = bor(_t49, variable_16834)
    _t51 = band(_t50, variable_16826)
    _t52 = bnot(_t51)
    _t53 = band(_t48, _t52)
    _t54 = imul(_t53, 1.0)
    _t55 = _t54
    st(R.state, 2.0, _t55)
    _t56 = ld(R.state, 4.0)
    variable_16836 = _t56
    _t57 = ld(R.state, 1.0)
    variable_16837 = _t57
    _t58 = mul(variable_16837, 32.0)
    _t59 = sub(32.0, 5.0)
    _t60 = shr(variable_16837, _t59)
    _t61 = add(_t58, _t60)
    _t62 = bxor(variable_16836, _t61)
    variable_16838 = _t62
    _t63 = mul(134775813.0, variable_16838)
    _t64 = add(_t63, 1.0)
    _t65 = bnot(_t64)
    _t66 = bnot(_t65)
    variable_16839 = _t66
    _t67 = bor(variable_16839, variable_16837)
    _t68 = band(variable_16839, variable_16837)
    _t69 = bnot(_t68)
    _t70 = band(_t67, _t69)
    _t71 = shr(variable_16836, 16.0)
    _t72 = shl(variable_16836, 16.0)
    _t73 = bor(_t71, _t72)
    _t74 = bxor(_t70, _t73)
    _t75 = bxor(_t74, 2517542678.0)
    _t76 = _t75
    st(R.state, 3.0, _t76)
    _t77 = ld(R.state, 3.0)
    variable_16840 = _t77
    _t78 = ld(R.state, 4.0)
    variable_16841 = _t78
    _t79 = shr(variable_16841, 28.0)
    _t80 = band(_t79, 3.0)
    _t81 = add(15.0, _t80)
    variable_16842 = _t81
    _t82 = shr(variable_16841, 24.0)
    _t83 = band(_t82, 3.0)
    _t84 = add(16.0, _t83)
    variable_16843 = _t84
    _t85 = shr(variable_16840, variable_16842)
    _t86 = bxor(variable_16840, _t85)
    _t87 = imul(_t86, 1.0)
    variable_16844 = _t87
    _t88 = mul(variable_16844, 951274213.0)
    _t89 = bor(_t88, 0.0)
    variable_16845 = _t89
    _t90 = shr(variable_16845, variable_16843)
    _t91 = bxor(variable_16845, _t90)
    _t92 = _t91
    st(R.scratch, 0.0, _t92)
    _t93 = ld(R.scratch, 0.0)
    variable_16846 = _t93
    _t94 = mul(variable_16846, 1367130551.0)
    _t95 = imul(_t94, 1.0)
    variable_16847 = _t95
    _t96 = bor(variable_16847, variable_16841)
    _t97 = band(variable_16847, variable_16841)
    _t98 = bnot(_t97)
    _t99 = band(_t96, _t98)
    _t100 = bxor(_t99, 3163501120.0)
    _t101 = _t100
    st(R.state, 1.0, _t101)
    _t102 = ld(R.state, 1.0)
    variable_16848 = _t102
    _t103 = ld(R.state, 3.0)
    variable_16849 = _t103
    _t104 = shr(variable_16849, 28.0)
    _t105 = band(_t104, 3.0)
    _t106 = add(17.0, _t105)
    variable_16850 = _t106
    _t107 = shr(variable_16849, 24.0)
    _t108 = band(_t107, 3.0)
    _t109 = add(16.0, _t108)
    variable_16851 = _t109
    _t110 = shr(variable_16848, variable_16850)
    _t111 = bor(variable_16848, _t110)
    _t112 = shr(variable_16848, variable_16850)
    _t113 = band(variable_16848, _t112)
    _t114 = bnot(_t113)
    _t115 = band(_t111, _t114)
    _t116 = bnot(_t115)
    _t117 = bnot(_t116)
    variable_16852 = _t117
    _t118 = mul(3432918353.0, variable_16852)
    _t119 = bor(_t118, 0.0)
    variable_16853 = _t119
    _t120 = shr(variable_16853, variable_16851)
    _t121 = bxor(variable_16853, _t120)
    _t122 = imul(_t121, 1.0)
    variable_16854 = _t122
    _t123 = mul(461845907.0, variable_16854)
    _t124 = mul(_t123, 1.0)
    variable_16855 = _t124
    _t125 = bxor(variable_16855, variable_16849)
    _t126 = bxor(_t125, 798512088.0)
    _t127 = _t126
    st(R.state, 4.0, _t127)
    _t128 = ld(R.state, 1.0)
    variable_16856 = _t128
    _t129 = ld(R.state, 2.0)
    variable_16857 = _t129
    _t130 = shr(variable_16857, 27.0)
    _t131 = band(_t130, 31.0)
    _t132 = bor(_t131, 1.0)
    variable_16858 = _t132
    _t133 = shr(variable_16856, 8.0)
    _t134 = bxor(variable_16856, _t133)
    _t135 = mul(_t134, 253.0)
    _t136 = imul(_t135, 1.0)
    variable_16859 = _t136
    _t137 = bor(variable_16859, variable_16857)
    _t138 = band(variable_16859, variable_16857)
    _t139 = sub(_t137, _t138)
    _t140 = mul(_t139, 43.0)
    _t141 = _t140
    st(R.scratch, 0.0, _t141)
    _t142 = ld(R.scratch, 0.0)
    variable_16860 = _t142
    _t143 = shl(variable_16860, variable_16858)
    _t144 = neg(variable_16858)
    _t145 = band(_t144, 31.0)
    _t146 = shr(variable_16860, _t145)
    _t147 = bor(_t143, _t146)
    _t148 = bor(_t147, variable_16857)
    _t149 = shl(variable_16860, variable_16858)
    _t150 = neg(variable_16858)
    _t151 = band(_t150, 31.0)
    _t152 = shr(variable_16860, _t151)
    _t153 = bor(_t149, _t152)
    _t154 = band(_t153, variable_16857)
    _t155 = bnot(_t154)
    _t156 = band(_t148, _t155)
    _t157 = bxor(_t156, 1991195717.0)
    _t158 = _t157
    st(R.state, 5.0, _t158)
    variable_16861 = 4.0
    while True:
        _t159 = le(0.0, variable_16861)
        if not truthy(_t159):
            break
        _t160 = add(variable_16861, 1.0)
        _t161 = ld(R.state, _t160)
        variable_16862 = _t161
        _t162 = shr(variable_16862, 27.0)
        _t163 = band(_t162, 31.0)
        _t164 = bor(_t163, 1.0)
        variable_16863 = _t164
        _t165 = variable_16861
        _t166 = ld(R.state, variable_16861)
        _t167 = shl(variable_16862, variable_16863)
        _t168 = sub(32.0, variable_16863)
        _t169 = shr(variable_16862, _t168)
        _t170 = bor(_t167, _t169)
        _t171 = bxor(_t166, _t170)
        _t172 = _t171
        st(R.state, _t165, _t172)
        _t173 = tonum(variable_16861)
        variable_16861 = sub(_t173, 1.0)
    return UNDEF


# ---- function_00144 (ejpSVPkUJ.js:11552) ----
def function_00144(*_extra):  # JS ignores extra args
    variable_10534 = UNDEF
    variable_10535 = UNDEF
    variable_10536 = UNDEF
    variable_10537 = UNDEF
    variable_10538 = UNDEF
    variable_10539 = UNDEF
    variable_10540 = UNDEF
    variable_10541 = UNDEF
    variable_10542 = UNDEF
    variable_10543 = UNDEF
    variable_10544 = UNDEF
    variable_10545 = UNDEF
    variable_10546 = UNDEF
    variable_10547 = UNDEF
    variable_10548 = UNDEF
    variable_10549 = UNDEF
    variable_10550 = UNDEF
    variable_10551 = UNDEF
    variable_10552 = UNDEF
    variable_10553 = UNDEF
    variable_10554 = UNDEF
    variable_10555 = UNDEF
    variable_10556 = UNDEF
    variable_10557 = UNDEF
    variable_10558 = UNDEF
    variable_10559 = UNDEF
    variable_10560 = UNDEF
    variable_10561 = UNDEF
    variable_10562 = UNDEF
    variable_10563 = UNDEF
    variable_10564 = UNDEF
    variable_10565 = UNDEF
    variable_10566 = UNDEF
    variable_10567 = UNDEF
    variable_10568 = UNDEF
    variable_10569 = UNDEF
    variable_10570 = UNDEF
    variable_10571 = UNDEF
    variable_10572 = UNDEF
    variable_10573 = UNDEF
    variable_10574 = UNDEF
    variable_10575 = UNDEF
    variable_10534 = 1.0
    while True:
        _t0 = lt(variable_10534, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_10534, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(839647251.0, _t2)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_10534
        _t6 = ld(R.state, variable_10534)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_10534)
        variable_10534 = add(_t10, 1.0)
    _t11 = ld(R.state, 1.0)
    variable_10535 = _t11
    _t12 = ld(R.state, 3.0)
    variable_10536 = _t12
    _t13 = shr(variable_10536, 28.0)
    _t14 = band(_t13, 3.0)
    _t15 = add(15.0, _t14)
    variable_10537 = _t15
    _t16 = shr(variable_10536, 24.0)
    _t17 = band(_t16, 3.0)
    _t18 = add(14.0, _t17)
    variable_10538 = _t18
    _t19 = shr(variable_10535, variable_10537)
    _t20 = bxor(variable_10535, _t19)
    _t21 = mul(1.0, _t20)
    variable_10539 = _t21
    _t22 = mul(variable_10539, 951274213.0)
    _t23 = bnot(_t22)
    _t24 = bnot(_t23)
    variable_10540 = _t24
    _t25 = shr(variable_10540, variable_10538)
    _t26 = bor(variable_10540, _t25)
    _t27 = shr(variable_10540, variable_10538)
    _t28 = band(variable_10540, _t27)
    _t29 = bnot(_t28)
    _t30 = band(_t26, _t29)
    _t31 = imul(_t30, 1.0)
    variable_10541 = _t31
    _t32 = mul(variable_10541, 2246822507.0)
    _t33 = imul(_t32, 1.0)
    variable_10542 = _t33
    _t34 = bor(variable_10542, variable_10536)
    _t35 = band(variable_10542, variable_10536)
    _t36 = sub(_t34, _t35)
    _t37 = _t36
    st(R.state, 2.0, _t37)
    _t38 = ld(R.state, 1.0)
    variable_10543 = _t38
    _t39 = ld(R.state, 3.0)
    variable_10544 = _t39
    _t40 = shr(variable_10544, 28.0)
    _t41 = band(_t40, 3.0)
    _t42 = add(15.0, _t41)
    variable_10545 = _t42
    _t43 = shr(variable_10544, 24.0)
    _t44 = band(_t43, 3.0)
    _t45 = add(15.0, _t44)
    variable_10546 = _t45
    _t46 = shr(variable_10543, variable_10545)
    _t47 = bor(variable_10543, _t46)
    _t48 = shr(variable_10543, variable_10545)
    _t49 = band(variable_10543, _t48)
    _t50 = bnot(_t49)
    _t51 = band(_t47, _t50)
    _t52 = imul(_t51, 1.0)
    variable_10547 = _t52
    _t53 = mul(773529912.0, variable_10547)
    _t54 = _t53
    st(R.scratch, 0.0, _t54)
    _t55 = ld(R.scratch, 0.0)
    variable_10548 = _t55
    _t56 = shr(variable_10548, variable_10546)
    _t57 = bor(variable_10548, _t56)
    _t58 = shr(variable_10548, variable_10546)
    _t59 = band(variable_10548, _t58)
    _t60 = bnot(_t59)
    _t61 = band(_t57, _t60)
    _t62 = mul(_t61, 1.0)
    variable_10549 = _t62
    _t63 = mul(variable_10549, 2246822507.0)
    _t64 = bor(_t63, 0.0)
    variable_10550 = _t64
    _t65 = bxor(variable_10550, variable_10544)
    _t66 = bxor(_t65, 2622545460.0)
    _t67 = _t66
    st(R.state, 4.0, _t67)
    _t68 = ld(R.state, 4.0)
    variable_10551 = _t68
    _t69 = ld(R.state, 2.0)
    variable_10552 = _t69
    _t70 = shr(variable_10552, 27.0)
    _t71 = band(_t70, 31.0)
    _t72 = bor(_t71, 1.0)
    variable_10553 = _t72
    _t73 = shr(variable_10552, 22.0)
    _t74 = band(_t73, 31.0)
    _t75 = bor(_t74, 1.0)
    variable_10554 = _t75
    _t76 = add(variable_10551, variable_10552)
    _t77 = mul(_t76, 1.0)
    variable_10555 = _t77
    _t78 = shl(variable_10555, variable_10553)
    _t79 = sub(32.0, variable_10553)
    _t80 = shr(variable_10555, _t79)
    _t81 = bxor(_t78, _t80)
    _t82 = mul(1.0, _t81)
    variable_10556 = _t82
    _t83 = bxor(variable_10556, variable_10552)
    variable_10557 = _t83
    _t84 = add(variable_10557, 1291600255.0)
    _t85 = mul(1.0, _t84)
    variable_10558 = _t85
    _t86 = shl(variable_10558, variable_10554)
    _t87 = neg(variable_10554)
    _t88 = band(_t87, 31.0)
    _t89 = shr(variable_10558, _t88)
    _t90 = bor(_t86, _t89)
    _t91 = bor(_t90, 0.0)
    variable_10559 = _t91
    _t92 = bxor(variable_10559, variable_10551)
    _t93 = _t92
    st(R.state, 1.0, _t93)
    _t94 = ld(R.state, 5.0)
    variable_10560 = _t94
    _t95 = ld(R.state, 4.0)
    variable_10561 = _t95
    _t96 = shr(variable_10561, 27.0)
    _t97 = band(_t96, 31.0)
    _t98 = bor(_t97, 1.0)
    variable_10562 = _t98
    _t99 = shr(variable_10561, 22.0)
    _t100 = band(_t99, 31.0)
    _t101 = bor(_t100, 1.0)
    variable_10563 = _t101
    _t102 = add(variable_10560, variable_10561)
    _t103 = _t102
    st(R.scratch, 0.0, _t103)
    _t104 = ld(R.scratch, 0.0)
    variable_10564 = _t104
    _t105 = shl(variable_10564, variable_10562)
    _t106 = sub(32.0, variable_10562)
    _t107 = shr(variable_10564, _t106)
    _t108 = add(_t105, _t107)
    _t109 = imul(_t108, 1.0)
    variable_10565 = _t109
    _t110 = bor(variable_10565, variable_10561)
    _t111 = band(variable_10565, variable_10561)
    _t112 = bnot(_t111)
    _t113 = band(_t110, _t112)
    variable_10566 = _t113
    _t114 = add(variable_10566, 3154704155.0)
    _t115 = imul(_t114, 1.0)
    variable_10567 = _t115
    _t116 = shl(variable_10567, variable_10563)
    _t117 = sub(32.0, variable_10563)
    _t118 = shr(variable_10567, _t117)
    _t119 = bxor(_t116, _t118)
    _t120 = mul(1.0, _t119)
    variable_10568 = _t120
    _t121 = bxor(variable_10568, variable_10560)
    _t122 = bxor(_t121, 1686794306.0)
    _t123 = _t122
    st(R.state, 0.0, _t123)
    _t124 = ld(R.state, 3.0)
    variable_10569 = _t124
    _t125 = ld(R.state, 4.0)
    variable_10570 = _t125
    _t126 = shr(variable_10570, 27.0)
    _t127 = band(_t126, 31.0)
    _t128 = bor(_t127, 1.0)
    variable_10571 = _t128
    _t129 = shl(variable_10569, variable_10571)
    _t130 = sub(32.0, variable_10571)
    _t131 = shr(variable_10569, _t130)
    _t132 = bor(_t129, _t131)
    _t133 = bnot(_t132)
    _t134 = bnot(_t133)
    variable_10572 = _t134
    _t135 = bor(variable_10572, variable_10570)
    _t136 = band(variable_10572, variable_10570)
    _t137 = bnot(_t136)
    _t138 = band(_t135, _t137)
    _t139 = bxor(_t138, 54520.0)
    _t140 = bxor(_t139, 2902706309.0)
    _t141 = _t140
    st(R.state, 1.0, _t141)
    variable_10573 = 4.0
    while True:
        _t142 = le(0.0, variable_10573)
        if not truthy(_t142):
            break
        _t143 = add(variable_10573, 1.0)
        _t144 = ld(R.state, _t143)
        variable_10574 = _t144
        _t145 = shr(variable_10574, 27.0)
        _t146 = band(_t145, 31.0)
        _t147 = bor(_t146, 1.0)
        variable_10575 = _t147
        _t148 = variable_10573
        _t149 = ld(R.state, variable_10573)
        _t150 = shl(variable_10574, variable_10575)
        _t151 = sub(32.0, variable_10575)
        _t152 = shr(variable_10574, _t151)
        _t153 = bor(_t150, _t152)
        _t154 = bxor(_t149, _t153)
        _t155 = _t154
        st(R.state, _t148, _t155)
        _t156 = tonum(variable_10573)
        variable_10573 = sub(_t156, 1.0)
    return UNDEF


# ---- function_00215 (ejpSVPkUJ.js:25233) ----
def function_00215(*_extra):  # JS ignores extra args
    variable_12054 = UNDEF
    variable_12055 = UNDEF
    variable_12056 = UNDEF
    variable_12057 = UNDEF
    variable_12058 = UNDEF
    variable_12059 = UNDEF
    variable_12060 = UNDEF
    variable_12061 = UNDEF
    variable_12062 = UNDEF
    variable_12063 = UNDEF
    variable_12064 = UNDEF
    variable_12065 = UNDEF
    variable_12066 = UNDEF
    variable_12067 = UNDEF
    variable_12068 = UNDEF
    variable_12069 = UNDEF
    variable_12070 = UNDEF
    variable_12071 = UNDEF
    variable_12072 = UNDEF
    variable_12073 = UNDEF
    variable_12074 = UNDEF
    variable_12075 = UNDEF
    variable_12076 = UNDEF
    variable_12077 = UNDEF
    variable_12078 = UNDEF
    variable_12079 = UNDEF
    variable_12080 = UNDEF
    variable_12081 = UNDEF
    variable_12082 = UNDEF
    variable_12054 = 1.0
    while True:
        _t0 = lt(variable_12054, 6.0)
        if not truthy(_t0):
            break
        _t1 = sub(variable_12054, 1.0)
        _t2 = ld(R.state, _t1)
        _t3 = mul(_t2, 4239717087.0)
        _t4 = _t3
        st(R.scratch, 0.0, _t4)
        _t5 = variable_12054
        _t6 = ld(R.state, variable_12054)
        _t7 = ld(R.scratch, 0.0)
        _t8 = bxor(_t6, _t7)
        _t9 = _t8
        st(R.state, _t5, _t9)
        _t10 = tonum(variable_12054)
        variable_12054 = add(_t10, 1.0)
    _t11 = ld(R.state, 1.0)
    variable_12055 = _t11
    _t12 = ld(R.state, 0.0)
    variable_12056 = _t12
    _t13 = shr(variable_12056, 28.0)
    _t14 = band(_t13, 3.0)
    _t15 = add(16.0, _t14)
    variable_12057 = _t15
    _t16 = shr(variable_12056, 24.0)
    _t17 = band(_t16, 3.0)
    _t18 = add(16.0, _t17)
    variable_12058 = _t18
    _t19 = shr(variable_12055, variable_12057)
    _t20 = bor(variable_12055, _t19)
    _t21 = shr(variable_12055, variable_12057)
    _t22 = band(variable_12055, _t21)
    _t23 = bnot(_t22)
    _t24 = band(_t20, _t23)
    _t25 = bor(_t24, 0.0)
    variable_12059 = _t25
    _t26 = mul(3432918353.0, variable_12059)
    _t27 = imul(_t26, 1.0)
    variable_12060 = _t27
    _t28 = shr(variable_12060, variable_12058)
    _t29 = bxor(variable_12060, _t28)
    _t30 = _t29
    st(R.scratch, 0.0, _t30)
    _t31 = ld(R.scratch, 0.0)
    variable_12061 = _t31
    _t32 = mul(2246822507.0, variable_12061)
    _t33 = bor(_t32, 0.0)
    variable_12062 = _t33
    _t34 = bxor(variable_12062, variable_12056)
    _t35 = bxor(_t34, 1539003595.0)
    _t36 = _t35
    st(R.state, 2.0, _t36)
    _t37 = ld(R.state, 0.0)
    variable_12063 = _t37
    _t38 = ld(R.state, 1.0)
    variable_12064 = _t38
    _t39 = shr(variable_12064, 27.0)
    _t40 = band(_t39, 31.0)
    _t41 = bor(_t40, 1.0)
    variable_12065 = _t41
    _t42 = shr(variable_12063, 8.0)
    _t43 = bor(variable_12063, _t42)
    _t44 = shr(variable_12063, 8.0)
    _t45 = band(variable_12063, _t44)
    _t46 = sub(_t43, _t45)
    _t47 = mul(_t46, 141.0)
    _t48 = bnot(_t47)
    _t49 = bnot(_t48)
    variable_12066 = _t49
    _t50 = bxor(variable_12066, variable_12064)
    _t51 = mul(_t50, 89.0)
    _t52 = bnot(_t51)
    _t53 = bnot(_t52)
    variable_12067 = _t53
    _t54 = shl(variable_12067, variable_12065)
    _t55 = sub(32.0, variable_12065)
    _t56 = shr(variable_12067, _t55)
    _t57 = add(_t54, _t56)
    _t58 = bor(_t57, variable_12064)
    _t59 = shl(variable_12067, variable_12065)
    _t60 = sub(32.0, variable_12065)
    _t61 = shr(variable_12067, _t60)
    _t62 = add(_t59, _t61)
    _t63 = band(_t62, variable_12064)
    _t64 = bnot(_t63)
    _t65 = band(_t58, _t64)
    _t66 = bxor(_t65, 3216604122.0)
    _t67 = _t66
    st(R.state, 3.0, _t67)
    _t68 = ld(R.state, 4.0)
    variable_12068 = _t68
    _t69 = ld(R.state, 5.0)
    variable_12069 = _t69
    _t70 = shr(variable_12069, 27.0)
    _t71 = band(_t70, 31.0)
    _t72 = bor(_t71, 1.0)
    variable_12070 = _t72
    _t73 = shl(variable_12068, variable_12070)
    _t74 = sub(32.0, variable_12070)
    _t75 = shr(variable_12068, _t74)
    _t76 = bor(_t73, _t75)
    _t77 = bor(_t76, 0.0)
    variable_12071 = _t77
    _t78 = bxor(variable_12071, variable_12069)
    _t79 = bxor(_t78, 21588.0)
    _t80 = bxor(_t79, 3890693109.0)
    _t81 = _t80
    st(R.state, 3.0, _t81)
    _t82 = ld(R.state, 1.0)
    variable_12072 = _t82
    _t83 = ld(R.state, 4.0)
    variable_12073 = _t83
    _t84 = shl(variable_12073, 5.0)
    _t85 = sub(32.0, 5.0)
    _t86 = shr(variable_12073, _t85)
    _t87 = bor(_t84, _t86)
    _t88 = bor(variable_12072, _t87)
    _t89 = mul(32.0, variable_12073)
    _t90 = sub(32.0, 5.0)
    _t91 = shr(variable_12073, _t90)
    _t92 = bor(_t89, _t91)
    _t93 = band(variable_12072, _t92)
    _t94 = sub(_t88, _t93)
    variable_12074 = _t94
    _t95 = mul(134775813.0, variable_12074)
    _t96 = add(_t95, 1.0)
    _t97 = _t96
    st(R.scratch, 0.0, _t97)
    _t98 = ld(R.scratch, 0.0)
    variable_12075 = _t98
    _t99 = bor(variable_12075, variable_12073)
    _t100 = band(variable_12075, variable_12073)
    _t101 = sub(_t99, _t100)
    _t102 = shr(variable_12072, 16.0)
    _t103 = shl(variable_12072, 16.0)
    _t104 = bor(_t102, _t103)
    _t105 = bxor(_t101, _t104)
    _t106 = bxor(_t105, 2951618539.0)
    _t107 = _t106
    st(R.state, 5.0, _t107)
    _t108 = ld(R.state, 0.0)
    variable_12076 = _t108
    _t109 = ld(R.state, 4.0)
    variable_12077 = _t109
    _t110 = shl(variable_12077, 5.0)
    _t111 = shr(variable_12077, 27.0)
    _t112 = bxor(_t110, _t111)
    _t113 = bxor(variable_12076, _t112)
    variable_12078 = _t113
    _t114 = mul(134775813.0, variable_12078)
    _t115 = add(_t114, 1.0)
    _t116 = mul(1.0, _t115)
    variable_12079 = _t116
    _t117 = bor(variable_12079, variable_12077)
    _t118 = band(variable_12079, variable_12077)
    _t119 = bnot(_t118)
    _t120 = band(_t117, _t119)
    _t121 = shr(variable_12076, 16.0)
    _t122 = shl(variable_12076, 16.0)
    _t123 = bor(_t121, _t122)
    _t124 = bor(_t120, _t123)
    _t125 = bor(variable_12079, variable_12077)
    _t126 = band(variable_12079, variable_12077)
    _t127 = bnot(_t126)
    _t128 = band(_t125, _t127)
    _t129 = shr(variable_12076, 16.0)
    _t130 = shl(variable_12076, 16.0)
    _t131 = bor(_t129, _t130)
    _t132 = band(_t128, _t131)
    _t133 = sub(_t124, _t132)
    _t134 = bxor(_t133, 3554531829.0)
    _t135 = _t134
    st(R.state, 5.0, _t135)
    variable_12080 = 4.0
    while True:
        _t136 = le(0.0, variable_12080)
        if not truthy(_t136):
            break
        _t137 = add(variable_12080, 1.0)
        _t138 = ld(R.state, _t137)
        variable_12081 = _t138
        _t139 = shr(variable_12081, 27.0)
        _t140 = band(_t139, 31.0)
        _t141 = bor(_t140, 1.0)
        variable_12082 = _t141
        _t142 = variable_12080
        _t143 = ld(R.state, variable_12080)
        _t144 = shl(variable_12081, variable_12082)
        _t145 = sub(32.0, variable_12082)
        _t146 = shr(variable_12081, _t145)
        _t147 = bor(_t144, _t146)
        _t148 = bxor(_t143, _t147)
        _t149 = _t148
        st(R.state, _t142, _t149)
        _t150 = tonum(variable_12080)
        variable_12080 = sub(_t150, 1.0)
    return UNDEF


# ---- function_00044 / function_00167 / function_00465 (hello fields)

# ---- function_00044 (ejpSVPkUJ.js:4964) ----
def function_00044(variable_07908=UNDEF, *_extra):  # JS ignores extra args
    _t0 = function_00070(variable_07908, 8260.0, 46947.0, 8004.0, 37330.0, 5330.0)
    return _t0
    return UNDEF


# ---- function_00167 (ejpSVPkUJ.js:12845) ----
def function_00167(variable_11047=UNDEF, *_extra):  # JS ignores extra args
    _t0 = function_00829(variable_11047, 50738.0, 35117.0, 54103.0, 31745.0, 60979.0)
    return _t0
    return UNDEF


# ---- function_00465 (ejpSVPkUJ.js:57523) ----
def function_00465(variable_14233=UNDEF, *_extra):  # JS ignores extra args
    _t0 = function_00842(variable_14233, 9874.0, 59073.0, 2302.0, 56015.0, 25908.0)
    return _t0
    return UNDEF


# ---- function_00070 (ejpSVPkUJ.js:5316) ----
def function_00070(variable_08268=UNDEF, variable_08269=UNDEF, variable_08270=UNDEF, variable_08271=UNDEF, variable_08272=UNDEF, variable_08273=UNDEF, *_extra):  # JS ignores extra args
    variable_08274 = UNDEF
    variable_08275 = UNDEF
    variable_08276 = UNDEF
    variable_08277 = UNDEF
    variable_08278 = UNDEF
    variable_08279 = UNDEF
    variable_08280 = UNDEF
    variable_08281 = UNDEF
    variable_08282 = UNDEF
    variable_08283 = UNDEF
    variable_08284 = UNDEF
    _t0 = add(variable_08268, 28824.0)
    _t1 = mul(_t0, 1664525.0)
    _t2 = add(1013904223.0, _t1)
    _t3 = mod(_t2, 4294967296.0)
    variable_08274 = _t3
    _t4 = add(13210.0, variable_08269)
    _t5 = mul(_t4, 1664525.0)
    _t6 = add(1013904223.0, _t5)
    _t7 = mod(_t6, 4294967296.0)
    variable_08275 = _t7
    _t8 = band(32165.0, variable_08270)
    _t9 = bnot(_t8)
    _t10 = band(_t9, 32165.0)
    _t11 = band(32165.0, variable_08270)
    _t12 = bnot(_t11)
    _t13 = band(_t12, variable_08270)
    _t14 = bor(_t10, _t13)
    variable_08276 = _t14
    _t15 = sar(variable_08271, 24.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = sar(variable_08271, 8.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(16.0, _t19)
    _t21 = add(_t17, _t20)
    _t22 = sar(variable_08271, 16.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(8.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_08271, 32.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(32.0, _t27)
    _t29 = add(_t25, _t28)
    variable_08277 = _t29
    _t30 = add(39199.0, variable_08272)
    _t31 = mul(22695477.0, _t30)
    _t32 = add(1.0, _t31)
    _t33 = mod(_t32, 4294967296.0)
    variable_08278 = _t33
    _t34 = bxor(33037.0, variable_08273)
    variable_08279 = _t34
    _t35 = function_00062(variable_08274, variable_08275, variable_08276)
    variable_08280 = _t35
    _t36 = function_00052(variable_08277, variable_08278, variable_08279, variable_08274)
    variable_08281 = _t36
    _t37 = function_00056(variable_08275, variable_08276, variable_08277, variable_08278)
    variable_08282 = _t37
    _t38 = bxor(variable_08280, 2959.0)
    variable_08283 = _t38
    _t39 = bxor(variable_08283, variable_08282)
    _t40 = add(34159.0, _t39)
    _t41 = mul(_t40, 1103515245.0)
    _t42 = add(_t41, 12345.0)
    _t43 = mod(_t42, 2147483648.0)
    variable_08284 = _t43
    return variable_08284
    return UNDEF


# ---- function_00829 (ejpSVPkUJ.js:88329) ----
def function_00829(variable_20613=UNDEF, variable_20614=UNDEF, variable_20615=UNDEF, *_extra):  # JS ignores extra args
    variable_20616 = UNDEF
    variable_20617 = UNDEF
    variable_20618 = UNDEF
    variable_20619 = UNDEF
    variable_20620 = UNDEF
    variable_20621 = UNDEF
    variable_20622 = UNDEF
    variable_20623 = UNDEF
    variable_20624 = UNDEF
    variable_20625 = UNDEF
    variable_20626 = UNDEF
    variable_20627 = UNDEF
    variable_20628 = UNDEF
    variable_20629 = UNDEF
    variable_20630 = UNDEF
    variable_20631 = UNDEF
    variable_20632 = UNDEF
    variable_20633 = UNDEF
    variable_20634 = UNDEF
    variable_20635 = UNDEF
    variable_20636 = UNDEF
    variable_20637 = UNDEF
    variable_20638 = UNDEF
    variable_20639 = UNDEF
    variable_20640 = UNDEF
    variable_20641 = UNDEF
    variable_20642 = UNDEF
    variable_20643 = UNDEF
    variable_20644 = UNDEF
    variable_20645 = UNDEF
    variable_20646 = UNDEF
    variable_20647 = UNDEF
    variable_20648 = UNDEF
    variable_20649 = UNDEF
    variable_20650 = UNDEF
    variable_20651 = UNDEF
    variable_20652 = UNDEF
    variable_20653 = UNDEF
    variable_20654 = UNDEF
    variable_20655 = UNDEF
    variable_20656 = UNDEF
    variable_20657 = UNDEF
    variable_20658 = UNDEF
    variable_20659 = UNDEF
    _t0 = sub(25.0, 76.0)
    variable_20616 = _t0
    _t1 = add(variable_20613, 43248.0)
    _t2 = mul(_t1, 1664525.0)
    _t3 = add(_t2, 1013904223.0)
    _t4 = mod(_t3, 4294967296.0)
    variable_20617 = _t4
    variable_20618 = 47.0
    _t6 = lt(59.0, 85.0)
    _t5 = _t6
    if truthy(_t5):
        _t7 = 182.0
        variable_20618 = _t7
        _t5 = _t7
    variable_20619 = 45.0
    _t8 = seq(variable_20619, 7.0)
    if truthy(_t8):
        _t9 = 40.0
        variable_20619 = _t9
    _t10 = add(5256.0, variable_20614)
    _t11 = mul(2147483629.0, _t10)
    _t12 = add(_t11, 2147483587.0)
    _t13 = mod(_t12, 2147483647.0)
    variable_20620 = _t13
    variable_20621 = 248.0
    _t14 = sub(226.0, 234.0)
    variable_20622 = _t14
    _t15 = JSObj()
    variable_20623 = _t15
    variable_20624 = 33.0
    _t17 = lt(14.0, variable_20624)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 198.0
        variable_20624 = _t18
        _t16 = _t18
    variable_20625 = 14.0
    variable_20626 = 36.0
    variable_20627 = UNDEF
    variable_20628 = UNDEF
    _t19 = leq(119.0, 188.0)
    if truthy(_t19):
        _t20 = 113.0
        variable_20626 = _t20
    variable_20629 = 23.0
    _t21 = le(125.0, 165.0)
    if truthy(_t21):
        _t22 = 115.0
        variable_20629 = _t22
    _t23 = math_floor(UNDEF)
    variable_20630 = _t23
    variable_20631 = UNDEF
    variable_20632 = UNDEF
    variable_20633 = UNDEF
    _t24 = le(12.0, variable_20621)
    if truthy(_t24):
        _t25 = 249.0
        variable_20621 = _t25
    _t26 = JSObj()
    variable_20634 = _t26
    variable_20635 = UNDEF
    variable_20636 = UNDEF
    _t27 = band(variable_20615, 10141.0)
    _t28 = bnot(_t27)
    _t29 = bor(10141.0, variable_20615)
    _t30 = band(_t28, _t29)
    variable_20637 = _t30
    variable_20638 = 232.0
    variable_20639 = 192.0
    variable_20640 = 235.0
    _t31 = le(1.0, variable_20640)
    if truthy(_t31):
        _t32 = 245.0
        variable_20640 = _t32
    _t34 = lt(9.0, variable_20638)
    _t33 = _t34
    if truthy(_t33):
        _t35 = 95.0
        variable_20638 = _t35
        _t33 = _t35
    _t36 = math_floor(UNDEF)
    variable_20641 = _t36
    _t37 = add(25.0, 37.0)
    _t38 = shl(_t37, 14.0)
    variable_20642 = _t38
    variable_20643 = UNDEF
    variable_20644 = UNDEF
    variable_20645 = 195.0
    _t39 = seq(137.0, 71.0)
    if truthy(_t39):
        _t40 = 188.0
        variable_20645 = _t40
    _t42 = seq(203.0, 193.0)
    _t41 = _t42
    if truthy(_t41):
        _t43 = 124.0
        variable_20639 = _t43
        _t41 = _t43
    variable_20646 = 159.0
    _t44 = math_floor(UNDEF)
    variable_20647 = _t44
    _t46 = seq(variable_20646, 10.0)
    _t45 = _t46
    if truthy(_t45):
        _t47 = 30.0
        variable_20646 = _t47
        _t45 = _t47
    variable_20648 = 52.0
    _t48 = add(167.0, 147.0)
    _t49 = shl(_t48, 8.0)
    variable_20649 = _t49
    _t50 = add(44.0, 32.0)
    variable_20650 = _t50
    _t51 = function_00166(variable_20617, variable_20620)
    variable_20651 = _t51
    _t52 = function_00195(variable_20637, variable_20617)
    variable_20652 = _t52
    _t53 = JSObj()
    variable_20653 = _t53
    _t54 = add(251.0, 169.0)
    _t55 = shl(_t54, 8.0)
    variable_20654 = _t55
    _t56 = mul(80.0, 63.0)
    variable_20655 = _t56
    _t57 = math_floor(UNDEF)
    variable_20656 = _t57
    variable_20657 = 91.0
    variable_20658 = 25.0
    _t59 = lt(13.0, variable_20658)
    _t58 = _t59
    if truthy(_t58):
        _t60 = 127.0
        variable_20658 = _t60
        _t58 = _t60
    _t62 = lt(7.0, variable_20657)
    _t61 = _t62
    if truthy(_t61):
        _t63 = 221.0
        variable_20657 = _t63
        _t61 = _t63
    _t64 = bxor(variable_20651, variable_20652)
    _t65 = add(_t64, 62842.0)
    _t66 = mul(22695477.0, _t65)
    _t67 = add(_t66, 1.0)
    _t68 = mod(_t67, 4294967296.0)
    variable_20659 = _t68
    return variable_20659
    return UNDEF


# ---- function_00842 (ejpSVPkUJ.js:90446) ----
def function_00842(variable_21112=UNDEF, variable_21113=UNDEF, variable_21114=UNDEF, variable_21115=UNDEF, *_extra):  # JS ignores extra args
    variable_21116 = UNDEF
    variable_21117 = UNDEF
    variable_21118 = UNDEF
    _t0 = R.w._42(R.state2_ptr, variable_21112, variable_21113, variable_21114, variable_21115)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 3.0)
    _t5 = ld(R.state2, 0.0)
    _t6 = function_00830(_t1, _t2, _t3, _t4, _t5)
    variable_21116 = _t6
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 2.0)
    _t9 = ld(R.state2, 3.0)
    _t10 = ld(R.state2, 0.0)
    _t11 = ld(R.state2, 1.0)
    _t12 = function_00020(_t7, _t8, _t9, _t10, _t11)
    variable_21117 = _t12
    _t13 = bxor(6505.0, variable_21116)
    variable_21118 = _t13
    return variable_21118
    return UNDEF


# ---- function_00062 (ejpSVPkUJ.js:5196) ----
def function_00062(variable_08146=UNDEF, variable_08147=UNDEF, variable_08148=UNDEF, *_extra):  # JS ignores extra args
    variable_08149 = UNDEF
    variable_08150 = UNDEF
    variable_08151 = UNDEF
    variable_08152 = UNDEF
    variable_08153 = UNDEF
    variable_08154 = UNDEF
    variable_08155 = UNDEF
    variable_08156 = UNDEF
    _t0 = add(39051.0, variable_08146)
    _t1 = mul(_t0, 1103515245.0)
    _t2 = add(12345.0, _t1)
    _t3 = mod(_t2, 2147483648.0)
    variable_08149 = _t3
    _t4 = bor(44117.0, variable_08147)
    _t5 = band(variable_08147, 44117.0)
    _t6 = bnot(_t5)
    _t7 = band(_t4, _t6)
    variable_08150 = _t7
    _t8 = sar(variable_08148, 24.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(24.0, _t9)
    _t11 = sar(variable_08148, 16.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_08148, 32.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(16.0, _t16)
    _t18 = add(_t14, _t17)
    _t19 = sar(variable_08148, 8.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(32.0, _t20)
    _t22 = add(_t18, _t21)
    variable_08151 = _t22
    _t23 = function_00060(variable_08149, variable_08150, variable_08151, variable_08149, variable_08150)
    variable_08152 = _t23
    _t24 = function_00073(variable_08151, variable_08149, variable_08150, variable_08151, variable_08149, variable_08150)
    variable_08153 = _t24
    _t25 = function_00074(variable_08151, variable_08149)
    variable_08154 = _t25
    _t26 = bxor(variable_08152, variable_08153)
    _t27 = sar(_t26, 32.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(16.0, _t28)
    _t30 = bxor(variable_08152, variable_08153)
    _t31 = sar(_t30, 24.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(24.0, _t32)
    _t34 = add(_t29, _t33)
    _t35 = bxor(variable_08152, variable_08153)
    _t36 = sar(_t35, 8.0)
    _t37 = band(_t36, 255.0)
    _t38 = shl(32.0, _t37)
    _t39 = add(_t34, _t38)
    _t40 = bxor(variable_08152, variable_08153)
    _t41 = sar(_t40, 16.0)
    _t42 = band(_t41, 255.0)
    _t43 = shl(8.0, _t42)
    _t44 = add(_t39, _t43)
    variable_08155 = _t44
    _t45 = bxor(variable_08155, variable_08154)
    _t46 = sar(_t45, 32.0)
    _t47 = band(_t46, 255.0)
    _t48 = shl(8.0, _t47)
    _t49 = bxor(variable_08155, variable_08154)
    _t50 = sar(_t49, 8.0)
    _t51 = band(_t50, 255.0)
    _t52 = shl(16.0, _t51)
    _t53 = add(_t48, _t52)
    _t54 = bxor(variable_08155, variable_08154)
    _t55 = sar(_t54, 16.0)
    _t56 = band(_t55, 255.0)
    _t57 = shl(32.0, _t56)
    _t58 = add(_t53, _t57)
    _t59 = bxor(variable_08155, variable_08154)
    _t60 = sar(_t59, 24.0)
    _t61 = band(_t60, 255.0)
    _t62 = shl(24.0, _t61)
    _t63 = add(_t58, _t62)
    variable_08156 = _t63
    return variable_08156
    return UNDEF


# ---- function_00052 (ejpSVPkUJ.js:5063) ----
def function_00052(variable_08008=UNDEF, variable_08009=UNDEF, variable_08010=UNDEF, variable_08011=UNDEF, *_extra):  # JS ignores extra args
    variable_08012 = UNDEF
    variable_08013 = UNDEF
    variable_08014 = UNDEF
    variable_08015 = UNDEF
    variable_08016 = UNDEF
    variable_08017 = UNDEF
    variable_08018 = UNDEF
    variable_08019 = UNDEF
    variable_08020 = UNDEF
    _t0 = add(37418.0, variable_08008)
    _t1 = mul(2147483629.0, _t0)
    _t2 = add(2147483587.0, _t1)
    _t3 = mod(_t2, 2147483647.0)
    variable_08012 = _t3
    _t4 = bxor(variable_08009, 57623.0)
    variable_08013 = _t4
    _t5 = band(variable_08010, 40280.0)
    _t6 = bnot(_t5)
    _t7 = band(_t6, variable_08010)
    _t8 = band(variable_08010, 40280.0)
    _t9 = bnot(_t8)
    _t10 = band(_t9, 40280.0)
    _t11 = bor(_t7, _t10)
    variable_08014 = _t11
    _t12 = band(variable_08011, 24601.0)
    _t13 = bnot(_t12)
    _t14 = band(_t13, variable_08011)
    _t15 = band(variable_08011, 24601.0)
    _t16 = bnot(_t15)
    _t17 = band(_t16, 24601.0)
    _t18 = bor(_t14, _t17)
    variable_08015 = _t18
    _t19 = function_00078(variable_08012, variable_08013)
    variable_08016 = _t19
    _t20 = function_00078(variable_08014, variable_08015)
    variable_08017 = _t20
    _t21 = function_00075(variable_08012, variable_08013, variable_08014, variable_08015, variable_08012)
    variable_08018 = _t21
    _t22 = band(43902.0, variable_08016)
    _t23 = bnot(_t22)
    _t24 = band(_t23, 43902.0)
    _t25 = band(43902.0, variable_08016)
    _t26 = bnot(_t25)
    _t27 = band(_t26, variable_08016)
    _t28 = bor(_t24, _t27)
    variable_08019 = _t28
    _t29 = bor(8862.0, variable_08019)
    _t30 = band(8862.0, variable_08019)
    _t31 = bnot(_t30)
    _t32 = band(_t29, _t31)
    variable_08020 = _t32
    return variable_08020
    return UNDEF


# ---- function_00056 (ejpSVPkUJ.js:5119) ----
def function_00056(variable_08068=UNDEF, variable_08069=UNDEF, variable_08070=UNDEF, variable_08071=UNDEF, *_extra):  # JS ignores extra args
    variable_08072 = UNDEF
    variable_08073 = UNDEF
    variable_08074 = UNDEF
    variable_08075 = UNDEF
    variable_08076 = UNDEF
    variable_08077 = UNDEF
    variable_08078 = UNDEF
    variable_08079 = UNDEF
    variable_08080 = UNDEF
    _t0 = band(33107.0, variable_08068)
    _t1 = bnot(_t0)
    _t2 = bor(33107.0, variable_08068)
    _t3 = band(_t1, _t2)
    variable_08072 = _t3
    _t4 = sar(variable_08069, 32.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(24.0, _t5)
    _t7 = sar(variable_08069, 8.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(32.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08069, 16.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_08069, 24.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(16.0, _t16)
    _t18 = add(_t14, _t17)
    variable_08073 = _t18
    _t19 = band(variable_08070, 32053.0)
    _t20 = bnot(_t19)
    _t21 = bor(32053.0, variable_08070)
    _t22 = band(_t20, _t21)
    variable_08074 = _t22
    _t23 = bxor(12240.0, variable_08071)
    variable_08075 = _t23
    _t24 = function_00055(variable_08072, variable_08073, variable_08074, variable_08075)
    variable_08076 = _t24
    _t25 = function_00052(variable_08072, variable_08073, variable_08074, variable_08075)
    variable_08077 = _t25
    _t26 = function_00051(variable_08072, variable_08073, variable_08074, variable_08075, variable_08072)
    variable_08078 = _t26
    _t27 = band(64131.0, variable_08076)
    _t28 = bnot(_t27)
    _t29 = band(_t28, 64131.0)
    _t30 = band(64131.0, variable_08076)
    _t31 = bnot(_t30)
    _t32 = band(_t31, variable_08076)
    _t33 = bor(_t29, _t32)
    variable_08079 = _t33
    _t34 = bxor(variable_08079, variable_08078)
    _t35 = add(44352.0, _t34)
    _t36 = mul(214013.0, _t35)
    _t37 = add(2531011.0, _t36)
    _t38 = mod(_t37, 4294967296.0)
    variable_08080 = _t38
    return variable_08080
    return UNDEF


# ---- function_00166 (ejpSVPkUJ.js:12825) ----
def function_00166(variable_11031=UNDEF, variable_11032=UNDEF, *_extra):  # JS ignores extra args
    variable_11033 = UNDEF
    variable_11034 = UNDEF
    variable_11035 = UNDEF
    variable_11036 = UNDEF
    variable_11037 = UNDEF
    variable_11038 = UNDEF
    variable_11039 = UNDEF
    variable_11040 = UNDEF
    variable_11041 = UNDEF
    variable_11042 = UNDEF
    variable_11043 = UNDEF
    variable_11044 = UNDEF
    variable_11045 = UNDEF
    variable_11046 = UNDEF
    variable_11033 = 248.0
    _t0 = sub(73.0, 213.0)
    variable_11034 = _t0
    _t2 = leq(27.0, 126.0)
    _t1 = _t2
    if truthy(_t1):
        _t3 = 42.0
        variable_11033 = _t3
        _t1 = _t3
    variable_11035 = 141.0
    variable_11036 = UNDEF
    variable_11037 = UNDEF
    variable_11038 = UNDEF
    _t4 = lt(23.0, 247.0)
    if truthy(_t4):
        _t5 = 160.0
        variable_11035 = _t5
    _t6 = bxor(33089.0, variable_11031)
    variable_11039 = _t6
    _t7 = band(29327.0, variable_11032)
    _t8 = bnot(_t7)
    _t9 = band(_t8, 29327.0)
    _t10 = band(29327.0, variable_11032)
    _t11 = bnot(_t10)
    _t12 = band(_t11, variable_11032)
    _t13 = bor(_t9, _t12)
    variable_11040 = _t13
    _t14 = function_00065(variable_11039, variable_11040)
    variable_11041 = _t14
    _t15 = add(199.0, 158.0)
    variable_11042 = _t15
    variable_11043 = 144.0
    variable_11044 = 176.0
    _t16 = lt(13.0, variable_11044)
    if truthy(_t16):
        _t17 = 187.0
        variable_11044 = _t17
    _t19 = le(13.0, variable_11043)
    _t18 = _t19
    if truthy(_t18):
        _t20 = 190.0
        variable_11043 = _t20
        _t18 = _t20
    _t21 = function_00229(variable_11039, variable_11040, variable_11039, variable_11040, variable_11039, variable_11040)
    variable_11045 = _t21
    _t22 = bor(2786.0, variable_11041)
    _t23 = band(variable_11041, 2786.0)
    _t24 = bnot(_t23)
    _t25 = band(_t22, _t24)
    variable_11046 = _t25
    return variable_11046
    return UNDEF


# ---- function_00195 (ejpSVPkUJ.js:21817) ----
def function_00195(variable_11851=UNDEF, variable_11852=UNDEF, *_extra):  # JS ignores extra args
    variable_11853 = UNDEF
    variable_11854 = UNDEF
    variable_11855 = UNDEF
    variable_11856 = UNDEF
    variable_11857 = UNDEF
    variable_11858 = UNDEF
    variable_11859 = UNDEF
    variable_11860 = UNDEF
    variable_11861 = UNDEF
    variable_11862 = UNDEF
    variable_11863 = UNDEF
    variable_11864 = UNDEF
    _t0 = band(5425.0, variable_11851)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_11851)
    _t3 = band(variable_11851, 5425.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 5425.0)
    _t6 = bor(_t2, _t5)
    variable_11853 = _t6
    _t7 = bxor(2176.0, variable_11852)
    variable_11854 = _t7
    _t8 = function_00089(variable_11853, variable_11854, variable_11853, variable_11854, variable_11853, variable_11854)
    variable_11855 = _t8
    variable_11856 = 195.0
    _t9 = seq(3.0, variable_11856)
    if truthy(_t9):
        _t10 = 225.0
        variable_11856 = _t10
    _t11 = function_00214(variable_11853, variable_11854, variable_11853, variable_11854, variable_11853)
    variable_11857 = _t11
    variable_11858 = UNDEF
    _t12 = JSObj()
    variable_11859 = _t12
    _t13 = mul(64.0, 249.0)
    variable_11860 = _t13
    _t14 = bor(52103.0, variable_11855)
    _t15 = band(52103.0, variable_11855)
    _t16 = bnot(_t15)
    _t17 = band(_t14, _t16)
    variable_11861 = _t17
    variable_11862 = UNDEF
    variable_11863 = UNDEF
    variable_11864 = UNDEF
    return variable_11861
    return UNDEF


# ---- function_00830 (ejpSVPkUJ.js:88392) ----
def function_00830(variable_20660=UNDEF, variable_20661=UNDEF, variable_20662=UNDEF, variable_20663=UNDEF, variable_20664=UNDEF, *_extra):  # JS ignores extra args
    variable_20665 = UNDEF
    variable_20666 = UNDEF
    variable_20667 = UNDEF
    _t0 = R.w._56(R.state2_ptr, variable_20660, variable_20661, variable_20662, variable_20663, variable_20664)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = function_00216(_t1, _t2, _t3)
    variable_20665 = _t4
    _t5 = ld(R.state2, 3.0)
    _t6 = ld(R.state2, 4.0)
    _t7 = ld(R.state2, 0.0)
    _t8 = ld(R.state2, 1.0)
    _t9 = ld(R.state2, 2.0)
    _t10 = function_00845(_t5, _t6, _t7, _t8, _t9)
    variable_20666 = _t10
    _t11 = bxor(variable_20665, variable_20666)
    _t12 = add(108.0, _t11)
    _t13 = mul(16807.0, _t12)
    _t14 = add(_t13, 0.0)
    _t15 = mod(_t14, 2147483647.0)
    variable_20667 = _t15
    return variable_20667
    return UNDEF


# ---- function_00020 (ejpSVPkUJ.js:1334) ----
def function_00020(variable_06954=UNDEF, variable_06955=UNDEF, variable_06956=UNDEF, variable_06957=UNDEF, variable_06958=UNDEF, *_extra):  # JS ignores extra args
    variable_06959 = UNDEF
    variable_06960 = UNDEF
    variable_06961 = UNDEF
    variable_06962 = UNDEF
    _t0 = R.w._1(R.state2_ptr, variable_06954, variable_06955, variable_06956, variable_06957, variable_06958)
    _t1 = ld(R.state2, 0.0)
    _t2 = bxor(3097.0, _t1)
    variable_06959 = _t2
    _t3 = band(62089.0, variable_06959)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 62089.0)
    _t6 = band(62089.0, variable_06959)
    _t7 = bnot(_t6)
    _t8 = band(_t7, variable_06959)
    _t9 = bor(_t5, _t8)
    variable_06960 = _t9
    _t10 = bor(63322.0, variable_06960)
    _t11 = band(variable_06960, 63322.0)
    _t12 = bnot(_t11)
    _t13 = band(_t10, _t12)
    variable_06961 = _t13
    _t14 = ld(R.state2, 4.0)
    _t15 = bxor(variable_06961, _t14)
    _t16 = sar(_t15, 24.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(8.0, _t17)
    _t19 = ld(R.state2, 4.0)
    _t20 = bxor(variable_06961, _t19)
    _t21 = sar(_t20, 8.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(16.0, _t22)
    _t24 = add(_t18, _t23)
    _t25 = ld(R.state2, 4.0)
    _t26 = bxor(variable_06961, _t25)
    _t27 = sar(_t26, 0.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(0.0, _t28)
    _t30 = add(_t24, _t29)
    _t31 = ld(R.state2, 4.0)
    _t32 = bxor(variable_06961, _t31)
    _t33 = sar(_t32, 16.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(24.0, _t34)
    _t36 = add(_t30, _t35)
    variable_06962 = _t36
    return variable_06962
    return UNDEF


# ---- function_00060 (ejpSVPkUJ.js:5169) ----
def function_00060(variable_08118=UNDEF, variable_08119=UNDEF, variable_08120=UNDEF, variable_08121=UNDEF, variable_08122=UNDEF, *_extra):  # JS ignores extra args
    variable_08123 = UNDEF
    variable_08124 = UNDEF
    variable_08125 = UNDEF
    variable_08126 = UNDEF
    variable_08127 = UNDEF
    variable_08128 = UNDEF
    variable_08129 = UNDEF
    variable_08130 = UNDEF
    variable_08131 = UNDEF
    variable_08132 = UNDEF
    _t0 = add(9716.0, variable_08118)
    _t1 = mul(_t0, 1664525.0)
    _t2 = add(_t1, 1013904223.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_08123 = _t3
    _t4 = band(variable_08119, 7703.0)
    _t5 = bnot(_t4)
    _t6 = band(_t5, variable_08119)
    _t7 = band(variable_08119, 7703.0)
    _t8 = bnot(_t7)
    _t9 = band(_t8, 7703.0)
    _t10 = bor(_t6, _t9)
    variable_08124 = _t10
    _t11 = bor(variable_08120, 31275.0)
    _t12 = band(31275.0, variable_08120)
    _t13 = bnot(_t12)
    _t14 = band(_t11, _t13)
    variable_08125 = _t14
    _t15 = band(25693.0, variable_08121)
    _t16 = bnot(_t15)
    _t17 = band(_t16, 25693.0)
    _t18 = band(25693.0, variable_08121)
    _t19 = bnot(_t18)
    _t20 = band(_t19, variable_08121)
    _t21 = bor(_t17, _t20)
    variable_08126 = _t21
    _t22 = sar(variable_08122, 8.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(8.0, _t23)
    _t25 = sar(variable_08122, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(32.0, _t26)
    _t28 = add(_t24, _t27)
    _t29 = sar(variable_08122, 16.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(24.0, _t30)
    _t32 = add(_t28, _t31)
    _t33 = sar(variable_08122, 32.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(16.0, _t34)
    _t36 = add(_t32, _t35)
    variable_08127 = _t36
    _t37 = function_00058(variable_08123, variable_08124, variable_08125, variable_08126, variable_08127, variable_08123)
    variable_08128 = _t37
    _t38 = function_00063(variable_08124, variable_08125, variable_08126, variable_08127)
    variable_08129 = _t38
    _t39 = function_00076(variable_08123, variable_08124, variable_08125)
    variable_08130 = _t39
    _t40 = bxor(variable_08128, variable_08129)
    _t41 = sar(_t40, 16.0)
    _t42 = band(_t41, 255.0)
    _t43 = shl(24.0, _t42)
    _t44 = bxor(variable_08128, variable_08129)
    _t45 = sar(_t44, 8.0)
    _t46 = band(_t45, 255.0)
    _t47 = shl(8.0, _t46)
    _t48 = add(_t43, _t47)
    _t49 = bxor(variable_08128, variable_08129)
    _t50 = sar(_t49, 24.0)
    _t51 = band(_t50, 255.0)
    _t52 = shl(32.0, _t51)
    _t53 = add(_t48, _t52)
    _t54 = bxor(variable_08128, variable_08129)
    _t55 = sar(_t54, 32.0)
    _t56 = band(_t55, 255.0)
    _t57 = shl(16.0, _t56)
    _t58 = add(_t53, _t57)
    variable_08131 = _t58
    _t59 = bxor(variable_08131, 31710.0)
    variable_08132 = _t59
    return variable_08132
    return UNDEF


# ---- function_00073 (ejpSVPkUJ.js:5354) ----
def function_00073(variable_08305=UNDEF, variable_08306=UNDEF, variable_08307=UNDEF, variable_08308=UNDEF, variable_08309=UNDEF, variable_08310=UNDEF, *_extra):  # JS ignores extra args
    variable_08311 = UNDEF
    variable_08312 = UNDEF
    variable_08313 = UNDEF
    variable_08314 = UNDEF
    variable_08315 = UNDEF
    variable_08316 = UNDEF
    variable_08317 = UNDEF
    variable_08318 = UNDEF
    variable_08319 = UNDEF
    variable_08320 = UNDEF
    variable_08321 = UNDEF
    _t0 = add(variable_08305, 52483.0)
    _t1 = mod(_t0, 65496.0)
    variable_08311 = _t1
    _t2 = sar(variable_08306, 16.0)
    _t3 = band(_t2, 255.0)
    _t4 = shl(16.0, _t3)
    _t5 = sar(variable_08306, 8.0)
    _t6 = band(_t5, 255.0)
    _t7 = shl(24.0, _t6)
    _t8 = add(_t4, _t7)
    _t9 = sar(variable_08306, 24.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(32.0, _t10)
    _t12 = add(_t8, _t11)
    _t13 = sar(variable_08306, 32.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(8.0, _t14)
    _t16 = add(_t12, _t15)
    variable_08312 = _t16
    _t17 = bxor(variable_08307, 8102.0)
    variable_08313 = _t17
    _t18 = sar(variable_08308, 16.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(24.0, _t19)
    _t21 = sar(variable_08308, 32.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(32.0, _t22)
    _t24 = add(_t20, _t23)
    _t25 = sar(variable_08308, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(8.0, _t26)
    _t28 = add(_t24, _t27)
    _t29 = sar(variable_08308, 8.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = add(_t28, _t31)
    variable_08314 = _t32
    _t33 = band(variable_08309, 29687.0)
    _t34 = bnot(_t33)
    _t35 = band(_t34, 29687.0)
    _t36 = band(29687.0, variable_08309)
    _t37 = bnot(_t36)
    _t38 = band(_t37, variable_08309)
    _t39 = bor(_t35, _t38)
    variable_08315 = _t39
    _t40 = add(62237.0, variable_08310)
    _t41 = mul(_t40, 22695477.0)
    _t42 = add(1.0, _t41)
    _t43 = mod(_t42, 4294967296.0)
    variable_08316 = _t43
    _t44 = function_00071(variable_08311, variable_08312)
    variable_08317 = _t44
    _t45 = function_00071(variable_08313, variable_08314)
    variable_08318 = _t45
    _t46 = function_00071(variable_08315, variable_08316)
    variable_08319 = _t46
    _t47 = bxor(variable_08317, variable_08318)
    _t48 = add(45290.0, _t47)
    _t49 = mod(_t48, 65334.0)
    variable_08320 = _t49
    _t50 = bxor(55575.0, variable_08320)
    variable_08321 = _t50
    return variable_08321
    return UNDEF


# ---- function_00074 (ejpSVPkUJ.js:5369) ----
def function_00074(variable_08322=UNDEF, variable_08323=UNDEF, *_extra):  # JS ignores extra args
    variable_08324 = UNDEF
    variable_08325 = UNDEF
    variable_08326 = UNDEF
    variable_08327 = UNDEF
    variable_08328 = UNDEF
    variable_08329 = UNDEF
    variable_08330 = UNDEF
    _t0 = sar(variable_08322, 8.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(16.0, _t1)
    _t3 = sar(variable_08322, 16.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(32.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_08322, 32.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(8.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08322, 24.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(24.0, _t12)
    _t14 = add(_t10, _t13)
    variable_08324 = _t14
    _t15 = sar(variable_08323, 32.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(32.0, _t16)
    _t18 = sar(variable_08323, 24.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(24.0, _t19)
    _t21 = add(_t17, _t20)
    _t22 = sar(variable_08323, 8.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(8.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_08323, 16.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(16.0, _t27)
    _t29 = add(_t25, _t28)
    variable_08325 = _t29
    _t30 = function_00053(variable_08324, variable_08325, variable_08324, variable_08325, variable_08324, variable_08325)
    variable_08326 = _t30
    _t31 = function_00048(variable_08324, variable_08325, variable_08324, variable_08325, variable_08324)
    variable_08327 = _t31
    _t32 = function_00078(variable_08325, variable_08324)
    variable_08328 = _t32
    _t33 = bor(variable_08326, 58283.0)
    _t34 = band(58283.0, variable_08326)
    _t35 = bnot(_t34)
    _t36 = band(_t33, _t35)
    variable_08329 = _t36
    _t37 = bxor(8337.0, variable_08329)
    variable_08330 = _t37
    return variable_08330
    return UNDEF


# ---- function_00078 (ejpSVPkUJ.js:5420) ----
def function_00078(variable_08372=UNDEF, variable_08373=UNDEF, *_extra):  # JS ignores extra args
    variable_08374 = UNDEF
    variable_08375 = UNDEF
    variable_08376 = UNDEF
    variable_08377 = UNDEF
    variable_08378 = UNDEF
    variable_08379 = UNDEF
    variable_08380 = UNDEF
    _t0 = add(variable_08372, 44664.0)
    _t1 = mul(_t0, 1664525.0)
    _t2 = add(_t1, 1013904223.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_08374 = _t3
    _t4 = bxor(variable_08373, 53080.0)
    variable_08375 = _t4
    _t5 = function_00077(variable_08374, variable_08375, variable_08374, variable_08375, variable_08374)
    variable_08376 = _t5
    _t6 = function_00079(variable_08375, variable_08374, variable_08375, variable_08374, variable_08375)
    variable_08377 = _t6
    _t7 = function_00063(variable_08374, variable_08375, variable_08374, variable_08375)
    variable_08378 = _t7
    _t8 = bxor(variable_08376, variable_08377)
    _t9 = add(_t8, 17769.0)
    _t10 = mod(_t9, 65357.0)
    variable_08379 = _t10
    _t11 = bxor(variable_08379, variable_08378)
    _t12 = add(_t11, 57525.0)
    _t13 = mul(_t12, 22695477.0)
    _t14 = add(1.0, _t13)
    _t15 = mod(_t14, 4294967296.0)
    variable_08380 = _t15
    return variable_08380
    return UNDEF


# ---- function_00075 (ejpSVPkUJ.js:5380) ----
def function_00075(variable_08331=UNDEF, variable_08332=UNDEF, variable_08333=UNDEF, variable_08334=UNDEF, variable_08335=UNDEF, *_extra):  # JS ignores extra args
    variable_08336 = UNDEF
    variable_08337 = UNDEF
    variable_08338 = UNDEF
    variable_08339 = UNDEF
    variable_08340 = UNDEF
    variable_08341 = UNDEF
    variable_08342 = UNDEF
    variable_08343 = UNDEF
    variable_08344 = UNDEF
    variable_08345 = UNDEF
    _t0 = add(variable_08331, 49173.0)
    _t1 = mul(1103515245.0, _t0)
    _t2 = add(_t1, 12345.0)
    _t3 = mod(_t2, 2147483648.0)
    variable_08336 = _t3
    _t4 = add(variable_08332, 52922.0)
    _t5 = mod(_t4, 65337.0)
    variable_08337 = _t5
    _t6 = bxor(variable_08333, 25250.0)
    variable_08338 = _t6
    _t7 = band(variable_08334, 10903.0)
    _t8 = bnot(_t7)
    _t9 = band(_t8, 10903.0)
    _t10 = band(10903.0, variable_08334)
    _t11 = bnot(_t10)
    _t12 = band(_t11, variable_08334)
    _t13 = bor(_t9, _t12)
    variable_08339 = _t13
    _t14 = band(variable_08335, 33814.0)
    _t15 = bnot(_t14)
    _t16 = band(_t15, 33814.0)
    _t17 = band(33814.0, variable_08335)
    _t18 = bnot(_t17)
    _t19 = band(_t18, variable_08335)
    _t20 = bor(_t16, _t19)
    variable_08340 = _t20
    _t21 = function_00043(variable_08336, variable_08337, variable_08338, variable_08339, variable_08340)
    variable_08341 = _t21
    _t22 = function_00080(variable_08336, variable_08337)
    variable_08342 = _t22
    _t23 = function_00043(variable_08338, variable_08339, variable_08340, variable_08336, variable_08337)
    variable_08343 = _t23
    _t24 = bxor(variable_08341, variable_08342)
    _t25 = add(_t24, 19675.0)
    _t26 = mul(_t25, 22695477.0)
    _t27 = add(1.0, _t26)
    _t28 = mod(_t27, 4294967296.0)
    variable_08344 = _t28
    _t29 = band(7922.0, variable_08344)
    _t30 = bnot(_t29)
    _t31 = band(_t30, variable_08344)
    _t32 = band(variable_08344, 7922.0)
    _t33 = bnot(_t32)
    _t34 = band(_t33, 7922.0)
    _t35 = bor(_t31, _t34)
    variable_08345 = _t35
    return variable_08345
    return UNDEF


# ---- function_00055 (ejpSVPkUJ.js:5106) ----
def function_00055(variable_08055=UNDEF, variable_08056=UNDEF, variable_08057=UNDEF, variable_08058=UNDEF, *_extra):  # JS ignores extra args
    variable_08059 = UNDEF
    variable_08060 = UNDEF
    variable_08061 = UNDEF
    variable_08062 = UNDEF
    variable_08063 = UNDEF
    variable_08064 = UNDEF
    variable_08065 = UNDEF
    variable_08066 = UNDEF
    variable_08067 = UNDEF
    _t0 = sar(variable_08055, 32.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(32.0, _t1)
    _t3 = sar(variable_08055, 16.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(16.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_08055, 24.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(24.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08055, 8.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    variable_08059 = _t14
    _t15 = add(50595.0, variable_08056)
    _t16 = mul(_t15, 22695477.0)
    _t17 = add(1.0, _t16)
    _t18 = mod(_t17, 4294967296.0)
    variable_08060 = _t18
    _t19 = band(40066.0, variable_08057)
    _t20 = bnot(_t19)
    _t21 = band(_t20, variable_08057)
    _t22 = band(variable_08057, 40066.0)
    _t23 = bnot(_t22)
    _t24 = band(_t23, 40066.0)
    _t25 = bor(_t21, _t24)
    variable_08061 = _t25
    _t26 = bxor(18768.0, variable_08058)
    variable_08062 = _t26
    _t27 = function_00051(variable_08059, variable_08060, variable_08061, variable_08062, variable_08059)
    variable_08063 = _t27
    _t28 = function_00050(variable_08060, variable_08061, variable_08062, variable_08059, variable_08060)
    variable_08064 = _t28
    _t29 = function_00071(variable_08061, variable_08062)
    variable_08065 = _t29
    _t30 = bxor(variable_08063, variable_08064)
    _t31 = add(_t30, 35287.0)
    _t32 = mul(_t31, 214013.0)
    _t33 = add(2531011.0, _t32)
    _t34 = mod(_t33, 4294967296.0)
    variable_08066 = _t34
    _t35 = bxor(variable_08066, variable_08065)
    _t36 = add(_t35, 16767.0)
    _t37 = mul(_t36, 1664525.0)
    _t38 = add(_t37, 1013904223.0)
    _t39 = mod(_t38, 4294967296.0)
    variable_08067 = _t39
    return variable_08067
    return UNDEF


# ---- function_00051 (ejpSVPkUJ.js:5049) ----
def function_00051(variable_07993=UNDEF, variable_07994=UNDEF, variable_07995=UNDEF, variable_07996=UNDEF, variable_07997=UNDEF, *_extra):  # JS ignores extra args
    variable_07998 = UNDEF
    variable_07999 = UNDEF
    variable_08000 = UNDEF
    variable_08001 = UNDEF
    variable_08002 = UNDEF
    variable_08003 = UNDEF
    variable_08004 = UNDEF
    variable_08005 = UNDEF
    variable_08006 = UNDEF
    variable_08007 = UNDEF
    _t0 = bxor(variable_07993, 62008.0)
    variable_07998 = _t0
    _t1 = sar(variable_07994, 32.0)
    _t2 = band(_t1, 255.0)
    _t3 = shl(24.0, _t2)
    _t4 = sar(variable_07994, 16.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(8.0, _t5)
    _t7 = add(_t3, _t6)
    _t8 = sar(variable_07994, 8.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(32.0, _t9)
    _t11 = add(_t7, _t10)
    _t12 = sar(variable_07994, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(16.0, _t13)
    _t15 = add(_t11, _t14)
    variable_07999 = _t15
    _t16 = add(variable_07995, 46531.0)
    _t17 = mul(22695477.0, _t16)
    _t18 = add(_t17, 1.0)
    _t19 = mod(_t18, 4294967296.0)
    variable_08000 = _t19
    _t20 = band(variable_07996, 1884.0)
    _t21 = bnot(_t20)
    _t22 = band(_t21, 1884.0)
    _t23 = band(1884.0, variable_07996)
    _t24 = bnot(_t23)
    _t25 = band(_t24, variable_07996)
    _t26 = bor(_t22, _t25)
    variable_08001 = _t26
    _t27 = band(variable_07997, 55588.0)
    _t28 = bnot(_t27)
    _t29 = band(_t28, 55588.0)
    _t30 = band(55588.0, variable_07997)
    _t31 = bnot(_t30)
    _t32 = band(_t31, variable_07997)
    _t33 = bor(_t29, _t32)
    variable_08002 = _t33
    _t34 = function_00069(variable_07998, variable_07999, variable_08000, variable_08001, variable_08002)
    variable_08003 = _t34
    _t35 = function_00073(variable_07998, variable_07999, variable_08000, variable_08001, variable_08002, variable_07998)
    variable_08004 = _t35
    _t36 = function_00075(variable_07999, variable_08000, variable_08001, variable_08002, variable_07998)
    variable_08005 = _t36
    _t37 = bxor(variable_08003, 57467.0)
    variable_08006 = _t37
    _t38 = bxor(variable_08006, variable_08005)
    _t39 = add(_t38, 3037.0)
    _t40 = mul(_t39, 1664525.0)
    _t41 = add(_t40, 1013904223.0)
    _t42 = mod(_t41, 4294967296.0)
    variable_08007 = _t42
    return variable_08007
    return UNDEF


# ---- function_00065 (ejpSVPkUJ.js:5232) ----
def function_00065(variable_08181=UNDEF, variable_08182=UNDEF, *_extra):  # JS ignores extra args
    variable_08183 = UNDEF
    variable_08184 = UNDEF
    variable_08185 = UNDEF
    variable_08186 = UNDEF
    variable_08187 = UNDEF
    variable_08188 = UNDEF
    variable_08189 = UNDEF
    variable_08190 = UNDEF
    variable_08191 = UNDEF
    variable_08192 = UNDEF
    variable_08193 = UNDEF
    variable_08194 = UNDEF
    variable_08195 = UNDEF
    variable_08196 = UNDEF
    variable_08197 = UNDEF
    variable_08198 = UNDEF
    variable_08199 = UNDEF
    variable_08200 = UNDEF
    variable_08201 = UNDEF
    _t0 = bor(39282.0, variable_08181)
    _t1 = band(variable_08181, 39282.0)
    _t2 = bnot(_t1)
    _t3 = band(_t0, _t2)
    variable_08183 = _t3
    _t4 = add(11537.0, variable_08182)
    _t5 = mul(2147483629.0, _t4)
    _t6 = add(2147483587.0, _t5)
    _t7 = mod(_t6, 2147483647.0)
    variable_08184 = _t7
    variable_08185 = 37.0
    variable_08186 = 184.0
    _t9 = leq(72.0, 97.0)
    _t8 = _t9
    if truthy(_t8):
        _t10 = 246.0
        variable_08186 = _t10
        _t8 = _t10
    _t12 = lt(122.0, 82.0)
    _t11 = _t12
    if truthy(_t11):
        _t13 = 223.0
        variable_08185 = _t13
        _t11 = _t13
    _t14 = function_00084(variable_08183, variable_08184)
    variable_08187 = _t14
    variable_08188 = UNDEF
    variable_08189 = UNDEF
    variable_08190 = 121.0
    _t15 = math_floor(UNDEF)
    variable_08191 = _t15
    variable_08192 = 2.0
    variable_08193 = 254.0
    _t17 = lt(4.0, variable_08193)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 220.0
        variable_08193 = _t18
        _t16 = _t18
    variable_08194 = 152.0
    _t20 = leq(variable_08194, 8.0)
    _t19 = _t20
    if truthy(_t19):
        _t21 = 144.0
        variable_08194 = _t21
        _t19 = _t21
    _t22 = add(131.0, 127.0)
    variable_08195 = _t22
    _t24 = lt(27.0, variable_08192)
    _t23 = _t24
    if truthy(_t23):
        _t25 = 175.0
        variable_08190 = _t25
        _t23 = _t25
    _t26 = function_00220(variable_08183, variable_08184)
    variable_08196 = _t26
    _t27 = bxor(variable_08187, 26467.0)
    variable_08197 = _t27
    variable_08198 = UNDEF
    variable_08199 = UNDEF
    variable_08200 = UNDEF
    _t28 = mul(93.0, 44.0)
    variable_08201 = _t28
    return variable_08197
    return UNDEF


# ---- function_00229 (ejpSVPkUJ.js:30822) ----
def function_00229(variable_12333=UNDEF, variable_12334=UNDEF, variable_12335=UNDEF, variable_12336=UNDEF, variable_12337=UNDEF, variable_12338=UNDEF, *_extra):  # JS ignores extra args
    variable_12339 = UNDEF
    variable_12340 = UNDEF
    variable_12341 = UNDEF
    variable_12342 = UNDEF
    variable_12343 = UNDEF
    variable_12344 = UNDEF
    variable_12345 = UNDEF
    variable_12346 = UNDEF
    variable_12347 = UNDEF
    variable_12348 = UNDEF
    variable_12349 = UNDEF
    variable_12350 = UNDEF
    variable_12351 = UNDEF
    variable_12352 = UNDEF
    variable_12353 = UNDEF
    variable_12354 = UNDEF
    variable_12355 = UNDEF
    variable_12356 = UNDEF
    variable_12357 = UNDEF
    variable_12358 = UNDEF
    variable_12359 = UNDEF
    variable_12360 = UNDEF
    variable_12361 = UNDEF
    variable_12362 = UNDEF
    variable_12363 = UNDEF
    variable_12364 = UNDEF
    variable_12365 = UNDEF
    variable_12366 = UNDEF
    variable_12367 = UNDEF
    variable_12368 = UNDEF
    variable_12369 = UNDEF
    variable_12370 = UNDEF
    variable_12371 = UNDEF
    variable_12372 = UNDEF
    variable_12373 = UNDEF
    variable_12374 = UNDEF
    variable_12375 = UNDEF
    variable_12376 = UNDEF
    variable_12377 = UNDEF
    variable_12378 = UNDEF
    variable_12379 = UNDEF
    variable_12380 = UNDEF
    variable_12381 = UNDEF
    variable_12382 = UNDEF
    variable_12383 = UNDEF
    variable_12384 = UNDEF
    variable_12385 = UNDEF
    variable_12386 = UNDEF
    variable_12387 = UNDEF
    variable_12388 = UNDEF
    variable_12389 = UNDEF
    variable_12390 = UNDEF
    variable_12339 = UNDEF
    variable_12340 = UNDEF
    variable_12341 = UNDEF
    variable_12342 = UNDEF
    variable_12343 = UNDEF
    variable_12344 = UNDEF
    variable_12345 = UNDEF
    _t0 = add(variable_12333, 34349.0)
    _t1 = mod(_t0, 65426.0)
    variable_12346 = _t1
    variable_12347 = 241.0
    _t2 = leq(variable_12347, 8.0)
    if truthy(_t2):
        _t3 = 169.0
        variable_12347 = _t3
    variable_12348 = 94.0
    variable_12349 = UNDEF
    variable_12350 = 154.0
    _t4 = lt(2.0, variable_12350)
    if truthy(_t4):
        _t5 = 3.0
        variable_12350 = _t5
    _t6 = mul(167.0, 32.0)
    variable_12351 = _t6
    _t8 = seq(variable_12348, 6.0)
    _t7 = _t8
    if truthy(_t7):
        _t9 = 20.0
        variable_12348 = _t9
        _t7 = _t9
    variable_12352 = 159.0
    variable_12353 = 179.0
    _t10 = lt(12.0, variable_12352)
    if truthy(_t10):
        _t11 = 160.0
        variable_12352 = _t11
    _t13 = lt(7.0, variable_12353)
    _t12 = _t13
    if truthy(_t12):
        _t14 = 15.0
        variable_12353 = _t14
        _t12 = _t14
    _t15 = math_floor(UNDEF)
    variable_12354 = _t15
    _t16 = JSObj()
    variable_12355 = _t16
    variable_12356 = 113.0
    _t18 = leq(5.0, variable_12356)
    _t17 = _t18
    if truthy(_t17):
        _t19 = 15.0
        variable_12356 = _t19
        _t17 = _t19
    _t20 = add(variable_12334, 60736.0)
    _t21 = mod(_t20, 65478.0)
    variable_12357 = _t21
    _t22 = add(variable_12335, 30801.0)
    _t23 = mul(214013.0, _t22)
    _t24 = add(_t23, 2531011.0)
    _t25 = mod(_t24, 4294967296.0)
    variable_12358 = _t25
    variable_12359 = 173.0
    _t26 = seq(variable_12359, 1.0)
    if truthy(_t26):
        _t27 = 123.0
        variable_12359 = _t27
    variable_12360 = 194.0
    variable_12361 = 39.0
    _t29 = lt(7.0, variable_12360)
    _t28 = _t29
    if truthy(_t28):
        _t30 = 135.0
        variable_12360 = _t30
        _t28 = _t30
    _t31 = lt(5.0, variable_12361)
    if truthy(_t31):
        _t32 = 241.0
        variable_12361 = _t32
    _t33 = add(52287.0, variable_12336)
    _t34 = mul(2147483629.0, _t33)
    _t35 = add(2147483587.0, _t34)
    _t36 = mod(_t35, 2147483647.0)
    variable_12362 = _t36
    variable_12363 = UNDEF
    variable_12364 = UNDEF
    variable_12365 = UNDEF
    variable_12366 = UNDEF
    variable_12367 = 105.0
    _t37 = leq(2.0, variable_12367)
    if truthy(_t37):
        _t38 = 123.0
        variable_12367 = _t38
    _t39 = neg(32.0)
    variable_12368 = _t39
    _t40 = bxor(30746.0, variable_12337)
    variable_12369 = _t40
    variable_12370 = 103.0
    _t41 = JSObj()
    variable_12371 = _t41
    variable_12372 = 175.0
    _t43 = lt(12.0, variable_12372)
    _t42 = _t43
    if truthy(_t42):
        _t44 = 87.0
        variable_12372 = _t44
        _t42 = _t44
    _t45 = add(73.0, 26.0)
    variable_12373 = _t45
    variable_12374 = 38.0
    variable_12375 = 54.0
    _t46 = lt(14.0, variable_12375)
    if truthy(_t46):
        _t47 = 65.0
        variable_12375 = _t47
    variable_12376 = 12.0
    _t49 = seq(variable_12376, 37.0)
    _t48 = _t49
    if truthy(_t48):
        _t50 = 51.0
        variable_12374 = _t50
        _t48 = _t50
    _t52 = lt(12.0, variable_12370)
    _t51 = _t52
    if truthy(_t51):
        _t53 = 151.0
        variable_12370 = _t53
        _t51 = _t53
    _t54 = sar(variable_12338, 8.0)
    _t55 = band(_t54, 255.0)
    _t56 = shl(8.0, _t55)
    _t57 = sar(variable_12338, 0.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(0.0, _t58)
    _t60 = add(_t56, _t59)
    _t61 = sar(variable_12338, 16.0)
    _t62 = band(_t61, 255.0)
    _t63 = shl(16.0, _t62)
    _t64 = add(_t60, _t63)
    _t65 = sar(variable_12338, 24.0)
    _t66 = band(_t65, 255.0)
    _t67 = shl(24.0, _t66)
    _t68 = add(_t64, _t67)
    variable_12377 = _t68
    variable_12378 = 110.0
    _t69 = seq(28.0, 243.0)
    if truthy(_t69):
        _t70 = 103.0
        variable_12378 = _t70
    _t71 = function_00157(variable_12346, variable_12357, variable_12358, variable_12362, variable_12369)
    variable_12379 = _t71
    _t72 = math_floor(UNDEF)
    variable_12380 = _t72
    _t73 = function_00029(variable_12377, variable_12346)
    variable_12381 = _t73
    variable_12382 = 238.0
    _t75 = leq(10.0, variable_12382)
    _t74 = _t75
    if truthy(_t74):
        _t76 = 219.0
        variable_12382 = _t76
        _t74 = _t76
    _t77 = band(23060.0, variable_12379)
    _t78 = bnot(_t77)
    _t79 = band(_t78, 23060.0)
    _t80 = band(23060.0, variable_12379)
    _t81 = bnot(_t80)
    _t82 = band(_t81, variable_12379)
    _t83 = bor(_t79, _t82)
    variable_12383 = _t83
    _t84 = JSObj()
    variable_12384 = _t84
    _t85 = JSObj()
    variable_12385 = _t85
    variable_12386 = 163.0
    _t86 = seq(variable_12386, 14.0)
    if truthy(_t86):
        _t87 = 26.0
        variable_12386 = _t87
    variable_12387 = 199.0
    _t88 = lt(12.0, variable_12387)
    if truthy(_t88):
        _t89 = 115.0
        variable_12387 = _t89
    _t90 = sub(17.0, 54.0)
    variable_12388 = _t90
    _t91 = mul(139.0, 214.0)
    variable_12389 = _t91
    _t92 = add(57.0, 164.0)
    _t93 = shl(_t92, 11.0)
    variable_12390 = _t93
    return variable_12383
    return UNDEF


# ---- function_00089 (ejpSVPkUJ.js:6256) ----
def function_00089(variable_08761=UNDEF, variable_08762=UNDEF, variable_08763=UNDEF, variable_08764=UNDEF, variable_08765=UNDEF, variable_08766=UNDEF, *_extra):  # JS ignores extra args
    variable_08767 = UNDEF
    variable_08768 = UNDEF
    variable_08769 = UNDEF
    variable_08770 = UNDEF
    variable_08771 = UNDEF
    variable_08772 = UNDEF
    variable_08773 = UNDEF
    variable_08774 = UNDEF
    variable_08775 = UNDEF
    variable_08776 = UNDEF
    variable_08777 = UNDEF
    variable_08778 = UNDEF
    variable_08779 = UNDEF
    variable_08780 = UNDEF
    variable_08781 = UNDEF
    variable_08782 = UNDEF
    variable_08783 = UNDEF
    variable_08784 = UNDEF
    variable_08785 = UNDEF
    variable_08786 = UNDEF
    variable_08787 = UNDEF
    variable_08788 = UNDEF
    variable_08789 = UNDEF
    variable_08790 = UNDEF
    variable_08791 = UNDEF
    variable_08792 = UNDEF
    _t0 = band(variable_08761, 22016.0)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_08761)
    _t3 = band(variable_08761, 22016.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 22016.0)
    _t6 = bor(_t2, _t5)
    variable_08767 = _t6
    variable_08768 = 121.0
    _t8 = le(8.0, variable_08768)
    _t7 = _t8
    if truthy(_t7):
        _t9 = 89.0
        variable_08768 = _t9
        _t7 = _t9
    _t10 = band(variable_08762, 4417.0)
    _t11 = bnot(_t10)
    _t12 = band(_t11, variable_08762)
    _t13 = band(variable_08762, 4417.0)
    _t14 = bnot(_t13)
    _t15 = band(_t14, 4417.0)
    _t16 = bor(_t12, _t15)
    variable_08769 = _t16
    _t17 = bxor(variable_08763, 17619.0)
    variable_08770 = _t17
    variable_08771 = 10.0
    variable_08772 = 59.0
    _t19 = le(variable_08771, 106.0)
    _t18 = _t19
    if truthy(_t18):
        _t20 = 3.0
        variable_08772 = _t20
        _t18 = _t20
    _t21 = bxor(32224.0, variable_08764)
    variable_08773 = _t21
    _t22 = JSObj()
    variable_08774 = _t22
    variable_08775 = 39.0
    _t23 = math_floor(UNDEF)
    variable_08776 = _t23
    _t24 = sar(variable_08765, 0.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(0.0, _t25)
    _t27 = sar(variable_08765, 8.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(24.0, _t28)
    _t30 = add(_t26, _t29)
    _t31 = sar(variable_08765, 24.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(16.0, _t32)
    _t34 = add(_t30, _t33)
    _t35 = sar(variable_08765, 16.0)
    _t36 = band(_t35, 255.0)
    _t37 = shl(8.0, _t36)
    _t38 = add(_t34, _t37)
    variable_08777 = _t38
    variable_08778 = UNDEF
    _t39 = JSObj()
    variable_08779 = _t39
    variable_08780 = 40.0
    _t40 = add(228.0, 228.0)
    _t41 = shl(_t40, 5.0)
    variable_08781 = _t41
    _t43 = seq(variable_08780, 13.0)
    _t42 = _t43
    if truthy(_t42):
        _t44 = 117.0
        variable_08780 = _t44
        _t42 = _t44
    variable_08782 = 40.0
    _t45 = JSObj()
    variable_08783 = _t45
    _t46 = lt(21.0, 243.0)
    if truthy(_t46):
        _t47 = 141.0
        variable_08782 = _t47
    variable_08784 = 171.0
    _t48 = lt(3.0, variable_08784)
    if truthy(_t48):
        _t49 = 100.0
        variable_08784 = _t49
    _t50 = band(variable_08766, 13401.0)
    _t51 = bnot(_t50)
    _t52 = band(_t51, 13401.0)
    _t53 = band(13401.0, variable_08766)
    _t54 = bnot(_t53)
    _t55 = band(_t54, variable_08766)
    _t56 = bor(_t52, _t55)
    variable_08785 = _t56
    variable_08786 = 252.0
    _t58 = lt(197.0, 209.0)
    _t57 = _t58
    if truthy(_t57):
        _t59 = 158.0
        variable_08786 = _t59
        _t57 = _t59
    _t60 = function_00157(variable_08767, variable_08769, variable_08770, variable_08773, variable_08777)
    variable_08787 = _t60
    variable_08788 = UNDEF
    _t61 = function_00214(variable_08785, variable_08767, variable_08769, variable_08770, variable_08773)
    variable_08789 = _t61
    _t62 = bxor(variable_08787, variable_08789)
    _t63 = add(_t62, 63354.0)
    _t64 = mul(214013.0, _t63)
    _t65 = add(2531011.0, _t64)
    _t66 = mod(_t65, 4294967296.0)
    variable_08790 = _t66
    variable_08791 = 12.0
    _t67 = lt(0.0, variable_08791)
    if truthy(_t67):
        _t68 = 36.0
        variable_08791 = _t68
    variable_08792 = 1.0
    _t69 = lt(74.0, 144.0)
    if truthy(_t69):
        _t70 = 15.0
        variable_08792 = _t70
    return variable_08790
    return UNDEF


# ---- function_00214 (ejpSVPkUJ.js:25195) ----
def function_00214(variable_12021=UNDEF, variable_12022=UNDEF, variable_12023=UNDEF, variable_12024=UNDEF, variable_12025=UNDEF, *_extra):  # JS ignores extra args
    variable_12026 = UNDEF
    variable_12027 = UNDEF
    variable_12028 = UNDEF
    variable_12029 = UNDEF
    variable_12030 = UNDEF
    variable_12031 = UNDEF
    variable_12032 = UNDEF
    variable_12033 = UNDEF
    variable_12034 = UNDEF
    variable_12035 = UNDEF
    variable_12036 = UNDEF
    variable_12037 = UNDEF
    variable_12038 = UNDEF
    variable_12039 = UNDEF
    variable_12040 = UNDEF
    variable_12041 = UNDEF
    variable_12042 = UNDEF
    variable_12043 = UNDEF
    variable_12044 = UNDEF
    variable_12045 = UNDEF
    variable_12046 = UNDEF
    variable_12047 = UNDEF
    variable_12048 = UNDEF
    variable_12049 = UNDEF
    variable_12050 = UNDEF
    variable_12051 = UNDEF
    variable_12052 = UNDEF
    variable_12053 = UNDEF
    _t0 = add(variable_12021, 9144.0)
    _t1 = mul(_t0, 22695477.0)
    _t2 = add(1.0, _t1)
    _t3 = mod(_t2, 4294967296.0)
    variable_12026 = _t3
    _t4 = add(8.0, 216.0)
    _t5 = shl(_t4, 13.0)
    variable_12027 = _t5
    variable_12028 = 135.0
    _t7 = seq(164.0, 124.0)
    _t6 = _t7
    if truthy(_t6):
        _t8 = 227.0
        variable_12028 = _t8
        _t6 = _t8
    _t9 = sar(variable_12022, 16.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(24.0, _t10)
    _t12 = sar(variable_12022, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(16.0, _t13)
    _t15 = add(_t11, _t14)
    _t16 = sar(variable_12022, 0.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(8.0, _t17)
    _t19 = add(_t15, _t18)
    _t20 = sar(variable_12022, 8.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(0.0, _t21)
    _t23 = add(_t19, _t22)
    variable_12029 = _t23
    variable_12030 = UNDEF
    _t24 = bxor(variable_12023, 53553.0)
    variable_12031 = _t24
    variable_12032 = 125.0
    variable_12033 = 16.0
    variable_12034 = 247.0
    _t26 = le(6.0, variable_12033)
    _t25 = _t26
    if truthy(_t25):
        _t27 = 23.0
        variable_12033 = _t27
        _t25 = _t27
    variable_12035 = UNDEF
    variable_12036 = 167.0
    _t29 = lt(0.0, variable_12036)
    _t28 = _t29
    if truthy(_t28):
        _t30 = 205.0
        variable_12036 = _t30
        _t28 = _t30
    variable_12037 = UNDEF
    variable_12038 = UNDEF
    variable_12039 = UNDEF
    _t31 = sub(146.0, 234.0)
    variable_12040 = _t31
    variable_12041 = 251.0
    _t32 = leq(variable_12041, 12.0)
    if truthy(_t32):
        _t33 = 89.0
        variable_12041 = _t33
    _t34 = seq(253.0, 84.0)
    if truthy(_t34):
        _t35 = 189.0
        variable_12034 = _t35
    _t36 = add(7661.0, variable_12024)
    _t37 = mul(214013.0, _t36)
    _t38 = add(_t37, 2531011.0)
    _t39 = mod(_t38, 4294967296.0)
    variable_12042 = _t39
    _t40 = bor(8933.0, variable_12025)
    _t41 = band(8933.0, variable_12025)
    _t42 = bnot(_t41)
    _t43 = band(_t40, _t42)
    variable_12043 = _t43
    _t44 = function_00834(variable_12026, variable_12029, variable_12031, variable_12042, variable_12043)
    variable_12044 = _t44
    _t45 = function_00857(variable_12026, variable_12029, variable_12031, variable_12042, variable_12043)
    variable_12045 = _t45
    variable_12046 = 58.0
    _t46 = le(185.0, 82.0)
    if truthy(_t46):
        _t47 = 7.0
        variable_12046 = _t47
    variable_12047 = 49.0
    variable_12048 = 148.0
    variable_12049 = UNDEF
    variable_12050 = UNDEF
    variable_12051 = UNDEF
    variable_12052 = UNDEF
    _t49 = le(252.0, 230.0)
    _t48 = _t49
    if truthy(_t48):
        _t50 = 154.0
        variable_12047 = _t50
        _t48 = _t50
    _t52 = leq(84.0, 8.0)
    _t51 = _t52
    if truthy(_t51):
        _t53 = 216.0
        variable_12048 = _t53
        _t51 = _t53
    _t54 = bxor(variable_12044, 13635.0)
    variable_12053 = _t54
    return variable_12053
    return UNDEF


# ---- function_00216 (ejpSVPkUJ.js:25279) ----
def function_00216(variable_12083=UNDEF, variable_12084=UNDEF, variable_12085=UNDEF, *_extra):  # JS ignores extra args
    variable_12086 = UNDEF
    variable_12087 = UNDEF
    variable_12088 = UNDEF
    _t0 = R.w._36(R.state2_ptr, variable_12083, variable_12084, variable_12085)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 0.0)
    _t5 = ld(R.state2, 1.0)
    _t6 = function_00020(_t1, _t2, _t3, _t4, _t5)
    variable_12086 = _t6
    _t7 = ld(R.state2, 2.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = ld(R.state2, 2.0)
    _t11 = ld(R.state2, 0.0)
    _t12 = ld(R.state2, 1.0)
    _t13 = function_00757(_t7, _t8, _t9, _t10, _t11, _t12)
    variable_12087 = _t13
    _t14 = bxor(variable_12086, 6591.0)
    variable_12088 = _t14
    return variable_12088
    return UNDEF


# ---- function_00845 (ejpSVPkUJ.js:95393) ----
def function_00845(variable_21468=UNDEF, variable_21469=UNDEF, variable_21470=UNDEF, variable_21471=UNDEF, variable_21472=UNDEF, *_extra):  # JS ignores extra args
    variable_21473 = UNDEF
    variable_21474 = UNDEF
    variable_21475 = UNDEF
    _t0 = R.w._22(R.state2_ptr, variable_21468, variable_21469, variable_21470, variable_21471, variable_21472)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 3.0)
    _t5 = ld(R.state2, 4.0)
    _t6 = function_00235(_t1, _t2, _t3, _t4, _t5)
    variable_21473 = _t6
    _t7 = ld(R.state2, 0.0)
    _t8 = ld(R.state2, 1.0)
    _t9 = function_00841(_t7, _t8)
    variable_21474 = _t9
    _t10 = bxor(variable_21473, variable_21474)
    _t11 = sar(_t10, 16.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = bxor(variable_21473, variable_21474)
    _t15 = sar(_t14, 8.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = add(_t13, _t17)
    _t19 = bxor(variable_21473, variable_21474)
    _t20 = sar(_t19, 0.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(0.0, _t21)
    _t23 = add(_t18, _t22)
    _t24 = bxor(variable_21473, variable_21474)
    _t25 = sar(_t24, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(16.0, _t26)
    _t28 = add(_t23, _t27)
    variable_21475 = _t28
    return variable_21475
    return UNDEF


# ---- function_00058 (ejpSVPkUJ.js:5143) ----
def function_00058(variable_08090=UNDEF, variable_08091=UNDEF, variable_08092=UNDEF, variable_08093=UNDEF, variable_08094=UNDEF, variable_08095=UNDEF, *_extra):  # JS ignores extra args
    variable_08096 = UNDEF
    variable_08097 = UNDEF
    variable_08098 = UNDEF
    variable_08099 = UNDEF
    variable_08100 = UNDEF
    variable_08101 = UNDEF
    variable_08102 = UNDEF
    variable_08103 = UNDEF
    variable_08104 = UNDEF
    _t0 = bxor(variable_08090, 23409.0)
    variable_08096 = _t0
    _t1 = bxor(variable_08091, 26380.0)
    variable_08097 = _t1
    _t2 = bxor(variable_08092, 53590.0)
    variable_08098 = _t2
    _t3 = bxor(36633.0, variable_08093)
    variable_08099 = _t3
    _t4 = add(variable_08094, 33017.0)
    _t5 = mul(1103515245.0, _t4)
    _t6 = add(_t5, 12345.0)
    _t7 = mod(_t6, 2147483648.0)
    variable_08100 = _t7
    _t8 = bxor(42490.0, variable_08095)
    variable_08101 = _t8
    _t9 = function_00063(variable_08096, variable_08097, variable_08098, variable_08099)
    variable_08102 = _t9
    _t10 = function_00063(variable_08100, variable_08101, variable_08096, variable_08097)
    variable_08103 = _t10
    _t11 = bxor(variable_08102, variable_08103)
    _t12 = add(19056.0, _t11)
    _t13 = mul(22695477.0, _t12)
    _t14 = add(_t13, 1.0)
    _t15 = mod(_t14, 4294967296.0)
    variable_08104 = _t15
    return variable_08104
    return UNDEF


# ---- function_00063 (ejpSVPkUJ.js:5208) ----
def function_00063(variable_08157=UNDEF, variable_08158=UNDEF, variable_08159=UNDEF, variable_08160=UNDEF, *_extra):  # JS ignores extra args
    variable_08161 = UNDEF
    variable_08162 = UNDEF
    variable_08163 = UNDEF
    variable_08164 = UNDEF
    variable_08165 = UNDEF
    variable_08166 = UNDEF
    variable_08167 = UNDEF
    _t0 = bxor(11762.0, variable_08157)
    variable_08161 = _t0
    _t1 = band(variable_08158, 19425.0)
    _t2 = bnot(_t1)
    _t3 = band(_t2, 19425.0)
    _t4 = band(19425.0, variable_08158)
    _t5 = bnot(_t4)
    _t6 = band(_t5, variable_08158)
    _t7 = bor(_t3, _t6)
    variable_08162 = _t7
    _t8 = sar(variable_08159, 16.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(32.0, _t9)
    _t11 = sar(variable_08159, 32.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_08159, 24.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = add(_t14, _t17)
    _t19 = sar(variable_08159, 8.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(16.0, _t20)
    _t22 = add(_t18, _t21)
    variable_08163 = _t22
    _t23 = band(259.0, variable_08160)
    _t24 = bnot(_t23)
    _t25 = band(_t24, 259.0)
    _t26 = band(259.0, variable_08160)
    _t27 = bnot(_t26)
    _t28 = band(_t27, variable_08160)
    _t29 = bor(_t25, _t28)
    variable_08164 = _t29
    _t30 = bxor(variable_08161, variable_08162)
    _t31 = sar(_t30, 32.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(32.0, _t32)
    _t34 = bxor(variable_08161, variable_08162)
    _t35 = sar(_t34, 8.0)
    _t36 = band(_t35, 255.0)
    _t37 = shl(8.0, _t36)
    _t38 = add(_t33, _t37)
    _t39 = bxor(variable_08161, variable_08162)
    _t40 = sar(_t39, 24.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(24.0, _t41)
    _t43 = add(_t38, _t42)
    _t44 = bxor(variable_08161, variable_08162)
    _t45 = sar(_t44, 16.0)
    _t46 = band(_t45, 255.0)
    _t47 = shl(16.0, _t46)
    _t48 = add(_t43, _t47)
    variable_08165 = _t48
    _t49 = bxor(variable_08165, variable_08163)
    _t50 = add(17757.0, _t49)
    _t51 = mul(1664525.0, _t50)
    _t52 = add(_t51, 1013904223.0)
    _t53 = mod(_t52, 4294967296.0)
    variable_08166 = _t53
    _t54 = bxor(variable_08166, variable_08164)
    _t55 = add(55182.0, _t54)
    _t56 = mul(1664525.0, _t55)
    _t57 = add(_t56, 1013904223.0)
    _t58 = mod(_t57, 4294967296.0)
    variable_08167 = _t58
    return variable_08167
    return UNDEF


# ---- function_00076 (ejpSVPkUJ.js:5394) ----
def function_00076(variable_08346=UNDEF, variable_08347=UNDEF, variable_08348=UNDEF, *_extra):  # JS ignores extra args
    variable_08349 = UNDEF
    variable_08350 = UNDEF
    variable_08351 = UNDEF
    variable_08352 = UNDEF
    variable_08353 = UNDEF
    variable_08354 = UNDEF
    variable_08355 = UNDEF
    variable_08356 = UNDEF
    _t0 = bxor(23323.0, variable_08346)
    variable_08349 = _t0
    _t1 = add(61713.0, variable_08347)
    _t2 = mul(214013.0, _t1)
    _t3 = add(2531011.0, _t2)
    _t4 = mod(_t3, 4294967296.0)
    variable_08350 = _t4
    _t5 = bor(variable_08348, 24198.0)
    _t6 = band(variable_08348, 24198.0)
    _t7 = bnot(_t6)
    _t8 = band(_t5, _t7)
    variable_08351 = _t8
    _t9 = function_00045(variable_08349, variable_08350, variable_08351, variable_08349, variable_08350)
    variable_08352 = _t9
    _t10 = function_00045(variable_08351, variable_08349, variable_08350, variable_08351, variable_08349)
    variable_08353 = _t10
    _t11 = function_00045(variable_08350, variable_08351, variable_08349, variable_08350, variable_08351)
    variable_08354 = _t11
    _t12 = bxor(variable_08352, variable_08353)
    _t13 = sar(_t12, 32.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(16.0, _t14)
    _t16 = bxor(variable_08352, variable_08353)
    _t17 = sar(_t16, 8.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(8.0, _t18)
    _t20 = add(_t15, _t19)
    _t21 = bxor(variable_08352, variable_08353)
    _t22 = sar(_t21, 24.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = add(_t20, _t24)
    _t26 = bxor(variable_08352, variable_08353)
    _t27 = sar(_t26, 16.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(32.0, _t28)
    _t30 = add(_t25, _t29)
    variable_08355 = _t30
    _t31 = bxor(variable_08355, 31181.0)
    variable_08356 = _t31
    return variable_08356
    return UNDEF


# ---- function_00071 (ejpSVPkUJ.js:5331) ----
def function_00071(variable_08285=UNDEF, variable_08286=UNDEF, *_extra):  # JS ignores extra args
    variable_08287 = UNDEF
    variable_08288 = UNDEF
    variable_08289 = UNDEF
    variable_08290 = UNDEF
    variable_08291 = UNDEF
    variable_08292 = UNDEF
    variable_08293 = UNDEF
    _t0 = add(variable_08285, 62874.0)
    _t1 = mul(_t0, 214013.0)
    _t2 = add(2531011.0, _t1)
    _t3 = mod(_t2, 4294967296.0)
    variable_08287 = _t3
    _t4 = sar(variable_08286, 24.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(24.0, _t5)
    _t7 = sar(variable_08286, 32.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(16.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08286, 8.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_08286, 16.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(32.0, _t16)
    _t18 = add(_t14, _t17)
    variable_08288 = _t18
    _t19 = function_00058(variable_08287, variable_08288, variable_08287, variable_08288, variable_08287, variable_08288)
    variable_08289 = _t19
    _t20 = function_00058(variable_08287, variable_08288, variable_08287, variable_08288, variable_08287, variable_08288)
    variable_08290 = _t20
    _t21 = function_00063(variable_08287, variable_08288, variable_08287, variable_08288)
    variable_08291 = _t21
    _t22 = bxor(variable_08289, variable_08290)
    _t23 = sar(_t22, 32.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(16.0, _t24)
    _t26 = bxor(variable_08289, variable_08290)
    _t27 = sar(_t26, 24.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(8.0, _t28)
    _t30 = add(_t25, _t29)
    _t31 = bxor(variable_08289, variable_08290)
    _t32 = sar(_t31, 16.0)
    _t33 = band(_t32, 255.0)
    _t34 = shl(24.0, _t33)
    _t35 = add(_t30, _t34)
    _t36 = bxor(variable_08289, variable_08290)
    _t37 = sar(_t36, 8.0)
    _t38 = band(_t37, 255.0)
    _t39 = shl(32.0, _t38)
    _t40 = add(_t35, _t39)
    variable_08292 = _t40
    _t41 = band(variable_08292, 55949.0)
    _t42 = bnot(_t41)
    _t43 = band(_t42, 55949.0)
    _t44 = band(55949.0, variable_08292)
    _t45 = bnot(_t44)
    _t46 = band(_t45, variable_08292)
    _t47 = bor(_t43, _t46)
    variable_08293 = _t47
    return variable_08293
    return UNDEF


# ---- function_00053 (ejpSVPkUJ.js:5076) ----
def function_00053(variable_08021=UNDEF, variable_08022=UNDEF, variable_08023=UNDEF, variable_08024=UNDEF, variable_08025=UNDEF, variable_08026=UNDEF, *_extra):  # JS ignores extra args
    variable_08027 = UNDEF
    variable_08028 = UNDEF
    variable_08029 = UNDEF
    variable_08030 = UNDEF
    variable_08031 = UNDEF
    variable_08032 = UNDEF
    variable_08033 = UNDEF
    variable_08034 = UNDEF
    variable_08035 = UNDEF
    variable_08036 = UNDEF
    variable_08037 = UNDEF
    _t0 = sar(variable_08021, 24.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(24.0, _t1)
    _t3 = sar(variable_08021, 16.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(32.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_08021, 8.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(16.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08021, 32.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    variable_08027 = _t14
    _t15 = bor(41551.0, variable_08022)
    _t16 = band(variable_08022, 41551.0)
    _t17 = bnot(_t16)
    _t18 = band(_t15, _t17)
    variable_08028 = _t18
    _t19 = sar(variable_08023, 24.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(24.0, _t20)
    _t22 = sar(variable_08023, 32.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(16.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_08023, 16.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(8.0, _t27)
    _t29 = add(_t25, _t28)
    _t30 = sar(variable_08023, 8.0)
    _t31 = band(_t30, 255.0)
    _t32 = shl(32.0, _t31)
    _t33 = add(_t29, _t32)
    variable_08029 = _t33
    _t34 = band(32641.0, variable_08024)
    _t35 = bnot(_t34)
    _t36 = bor(32641.0, variable_08024)
    _t37 = band(_t35, _t36)
    variable_08030 = _t37
    _t38 = add(variable_08025, 35582.0)
    _t39 = mul(214013.0, _t38)
    _t40 = add(_t39, 2531011.0)
    _t41 = mod(_t40, 4294967296.0)
    variable_08031 = _t41
    _t42 = band(1090.0, variable_08026)
    _t43 = bnot(_t42)
    _t44 = bor(variable_08026, 1090.0)
    _t45 = band(_t43, _t44)
    variable_08032 = _t45
    _t46 = function_00073(variable_08027, variable_08028, variable_08029, variable_08030, variable_08031, variable_08032)
    variable_08033 = _t46
    _t47 = function_00043(variable_08027, variable_08028, variable_08029, variable_08030, variable_08031)
    variable_08034 = _t47
    _t48 = function_00063(variable_08032, variable_08027, variable_08028, variable_08029)
    variable_08035 = _t48
    _t49 = band(variable_08033, 8077.0)
    _t50 = bnot(_t49)
    _t51 = band(_t50, 8077.0)
    _t52 = band(8077.0, variable_08033)
    _t53 = bnot(_t52)
    _t54 = band(_t53, variable_08033)
    _t55 = bor(_t51, _t54)
    variable_08036 = _t55
    _t56 = band(3708.0, variable_08036)
    _t57 = bnot(_t56)
    _t58 = bor(variable_08036, 3708.0)
    _t59 = band(_t57, _t58)
    variable_08037 = _t59
    return variable_08037
    return UNDEF


# ---- function_00048 (ejpSVPkUJ.js:5008) ----
def function_00048(variable_07950=UNDEF, variable_07951=UNDEF, variable_07952=UNDEF, variable_07953=UNDEF, variable_07954=UNDEF, *_extra):  # JS ignores extra args
    variable_07955 = UNDEF
    variable_07956 = UNDEF
    variable_07957 = UNDEF
    variable_07958 = UNDEF
    variable_07959 = UNDEF
    variable_07960 = UNDEF
    variable_07961 = UNDEF
    variable_07962 = UNDEF
    variable_07963 = UNDEF
    variable_07964 = UNDEF
    _t0 = bxor(64570.0, variable_07950)
    variable_07955 = _t0
    _t1 = add(variable_07951, 41768.0)
    _t2 = mul(_t1, 214013.0)
    _t3 = add(2531011.0, _t2)
    _t4 = mod(_t3, 4294967296.0)
    variable_07956 = _t4
    _t5 = add(variable_07952, 43923.0)
    _t6 = mul(_t5, 1664525.0)
    _t7 = add(1013904223.0, _t6)
    _t8 = mod(_t7, 4294967296.0)
    variable_07957 = _t8
    _t9 = sar(variable_07953, 32.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(16.0, _t10)
    _t12 = sar(variable_07953, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(8.0, _t13)
    _t15 = add(_t11, _t14)
    _t16 = sar(variable_07953, 16.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(32.0, _t17)
    _t19 = add(_t15, _t18)
    _t20 = sar(variable_07953, 8.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(24.0, _t21)
    _t23 = add(_t19, _t22)
    variable_07958 = _t23
    _t24 = bor(variable_07954, 21896.0)
    _t25 = band(variable_07954, 21896.0)
    _t26 = bnot(_t25)
    _t27 = band(_t24, _t26)
    variable_07959 = _t27
    _t28 = function_00046(variable_07955, variable_07956)
    variable_07960 = _t28
    _t29 = function_00064(variable_07957, variable_07958, variable_07959, variable_07955)
    variable_07961 = _t29
    _t30 = function_00045(variable_07956, variable_07957, variable_07958, variable_07959, variable_07955)
    variable_07962 = _t30
    _t31 = band(52206.0, variable_07960)
    _t32 = bnot(_t31)
    _t33 = bor(variable_07960, 52206.0)
    _t34 = band(_t32, _t33)
    variable_07963 = _t34
    _t35 = bxor(variable_07963, variable_07962)
    _t36 = add(7491.0, _t35)
    _t37 = mul(1103515245.0, _t36)
    _t38 = add(12345.0, _t37)
    _t39 = mod(_t38, 2147483648.0)
    variable_07964 = _t39
    return variable_07964
    return UNDEF


# ---- function_00077 (ejpSVPkUJ.js:5406) ----
def function_00077(variable_08357=UNDEF, variable_08358=UNDEF, variable_08359=UNDEF, variable_08360=UNDEF, variable_08361=UNDEF, *_extra):  # JS ignores extra args
    variable_08362 = UNDEF
    variable_08363 = UNDEF
    variable_08364 = UNDEF
    variable_08365 = UNDEF
    variable_08366 = UNDEF
    variable_08367 = UNDEF
    variable_08368 = UNDEF
    variable_08369 = UNDEF
    variable_08370 = UNDEF
    variable_08371 = UNDEF
    _t0 = sar(variable_08357, 32.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(16.0, _t1)
    _t3 = sar(variable_08357, 24.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(24.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_08357, 8.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(8.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_08357, 16.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(32.0, _t12)
    _t14 = add(_t10, _t13)
    variable_08362 = _t14
    _t15 = bxor(variable_08358, 55978.0)
    variable_08363 = _t15
    _t16 = add(variable_08359, 2934.0)
    _t17 = mul(1664525.0, _t16)
    _t18 = add(_t17, 1013904223.0)
    _t19 = mod(_t18, 4294967296.0)
    variable_08364 = _t19
    _t20 = band(variable_08360, 30642.0)
    _t21 = bnot(_t20)
    _t22 = bor(variable_08360, 30642.0)
    _t23 = band(_t21, _t22)
    variable_08365 = _t23
    _t24 = sar(variable_08361, 8.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(8.0, _t25)
    _t27 = sar(variable_08361, 32.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(24.0, _t28)
    _t30 = add(_t26, _t29)
    _t31 = sar(variable_08361, 24.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(16.0, _t32)
    _t34 = add(_t30, _t33)
    _t35 = sar(variable_08361, 16.0)
    _t36 = band(_t35, 255.0)
    _t37 = shl(32.0, _t36)
    _t38 = add(_t34, _t37)
    variable_08366 = _t38
    _t39 = function_00079(variable_08362, variable_08363, variable_08364, variable_08365, variable_08366)
    variable_08367 = _t39
    _t40 = function_00042(variable_08362, variable_08363, variable_08364, variable_08365, variable_08366)
    variable_08368 = _t40
    _t41 = function_00063(variable_08362, variable_08363, variable_08364, variable_08365)
    variable_08369 = _t41
    _t42 = bxor(variable_08367, variable_08368)
    _t43 = sar(_t42, 32.0)
    _t44 = band(_t43, 255.0)
    _t45 = shl(16.0, _t44)
    _t46 = bxor(variable_08367, variable_08368)
    _t47 = sar(_t46, 8.0)
    _t48 = band(_t47, 255.0)
    _t49 = shl(24.0, _t48)
    _t50 = add(_t45, _t49)
    _t51 = bxor(variable_08367, variable_08368)
    _t52 = sar(_t51, 24.0)
    _t53 = band(_t52, 255.0)
    _t54 = shl(8.0, _t53)
    _t55 = add(_t50, _t54)
    _t56 = bxor(variable_08367, variable_08368)
    _t57 = sar(_t56, 16.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(32.0, _t58)
    _t60 = add(_t55, _t59)
    variable_08370 = _t60
    _t61 = band(23686.0, variable_08370)
    _t62 = bnot(_t61)
    _t63 = bor(23686.0, variable_08370)
    _t64 = band(_t62, _t63)
    variable_08371 = _t64
    return variable_08371
    return UNDEF


# ---- function_00079 (ejpSVPkUJ.js:5431) ----
def function_00079(variable_08381=UNDEF, variable_08382=UNDEF, variable_08383=UNDEF, variable_08384=UNDEF, variable_08385=UNDEF, *_extra):  # JS ignores extra args
    variable_08386 = UNDEF
    variable_08387 = UNDEF
    variable_08388 = UNDEF
    variable_08389 = UNDEF
    variable_08390 = UNDEF
    variable_08391 = UNDEF
    variable_08392 = UNDEF
    variable_08393 = UNDEF
    variable_08394 = UNDEF
    variable_08395 = UNDEF
    _t0 = band(42203.0, variable_08381)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_08381)
    _t3 = band(variable_08381, 42203.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 42203.0)
    _t6 = bor(_t2, _t5)
    variable_08386 = _t6
    _t7 = bxor(50118.0, variable_08382)
    variable_08387 = _t7
    _t8 = bxor(variable_08383, 41620.0)
    variable_08388 = _t8
    _t9 = add(variable_08384, 34240.0)
    _t10 = mul(_t9, 2147483629.0)
    _t11 = add(_t10, 2147483587.0)
    _t12 = mod(_t11, 2147483647.0)
    variable_08389 = _t12
    _t13 = sar(variable_08385, 16.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(32.0, _t14)
    _t16 = sar(variable_08385, 8.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(16.0, _t17)
    _t19 = add(_t15, _t18)
    _t20 = sar(variable_08385, 32.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(8.0, _t21)
    _t23 = add(_t19, _t22)
    _t24 = sar(variable_08385, 24.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(24.0, _t25)
    _t27 = add(_t23, _t26)
    variable_08390 = _t27
    _t28 = function_00073(variable_08386, variable_08387, variable_08388, variable_08389, variable_08390, variable_08386)
    variable_08391 = _t28
    _t29 = function_00073(variable_08387, variable_08388, variable_08389, variable_08390, variable_08386, variable_08387)
    variable_08392 = _t29
    _t30 = function_00063(variable_08388, variable_08389, variable_08390, variable_08386)
    variable_08393 = _t30
    _t31 = bor(43477.0, variable_08391)
    _t32 = band(variable_08391, 43477.0)
    _t33 = bnot(_t32)
    _t34 = band(_t31, _t33)
    variable_08394 = _t34
    _t35 = bxor(variable_08394, variable_08393)
    _t36 = add(_t35, 53616.0)
    _t37 = mul(214013.0, _t36)
    _t38 = add(2531011.0, _t37)
    _t39 = mod(_t38, 4294967296.0)
    variable_08395 = _t39
    return variable_08395
    return UNDEF


# ---- function_00043 (ejpSVPkUJ.js:4950) ----
def function_00043(variable_07893=UNDEF, variable_07894=UNDEF, variable_07895=UNDEF, variable_07896=UNDEF, variable_07897=UNDEF, *_extra):  # JS ignores extra args
    variable_07898 = UNDEF
    variable_07899 = UNDEF
    variable_07900 = UNDEF
    variable_07901 = UNDEF
    variable_07902 = UNDEF
    variable_07903 = UNDEF
    variable_07904 = UNDEF
    variable_07905 = UNDEF
    variable_07906 = UNDEF
    variable_07907 = UNDEF
    _t0 = sar(variable_07893, 24.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(32.0, _t1)
    _t3 = sar(variable_07893, 8.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(16.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_07893, 16.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(24.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_07893, 32.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    variable_07898 = _t14
    _t15 = add(variable_07894, 39144.0)
    _t16 = mod(_t15, 65406.0)
    variable_07899 = _t16
    _t17 = bxor(variable_07895, 34575.0)
    variable_07900 = _t17
    _t18 = band(37841.0, variable_07896)
    _t19 = bnot(_t18)
    _t20 = band(_t19, variable_07896)
    _t21 = band(variable_07896, 37841.0)
    _t22 = bnot(_t21)
    _t23 = band(_t22, 37841.0)
    _t24 = bor(_t20, _t23)
    variable_07901 = _t24
    _t25 = bor(25975.0, variable_07897)
    _t26 = band(25975.0, variable_07897)
    _t27 = bnot(_t26)
    _t28 = band(_t25, _t27)
    variable_07902 = _t28
    _t29 = function_00063(variable_07898, variable_07899, variable_07900, variable_07901)
    variable_07903 = _t29
    _t30 = function_00079(variable_07902, variable_07898, variable_07899, variable_07900, variable_07901)
    variable_07904 = _t30
    _t31 = function_00058(variable_07902, variable_07898, variable_07899, variable_07900, variable_07901, variable_07902)
    variable_07905 = _t31
    _t32 = bor(19326.0, variable_07903)
    _t33 = band(19326.0, variable_07903)
    _t34 = bnot(_t33)
    _t35 = band(_t32, _t34)
    variable_07906 = _t35
    _t36 = bxor(36297.0, variable_07906)
    variable_07907 = _t36
    return variable_07907
    return UNDEF


# ---- function_00080 (ejpSVPkUJ.js:5445) ----
def function_00080(variable_08396=UNDEF, variable_08397=UNDEF, *_extra):  # JS ignores extra args
    variable_08398 = UNDEF
    variable_08399 = UNDEF
    variable_08400 = UNDEF
    variable_08401 = UNDEF
    variable_08402 = UNDEF
    variable_08403 = UNDEF
    variable_08404 = UNDEF
    _t0 = bxor(24508.0, variable_08396)
    variable_08398 = _t0
    _t1 = sar(variable_08397, 16.0)
    _t2 = band(_t1, 255.0)
    _t3 = shl(16.0, _t2)
    _t4 = sar(variable_08397, 8.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(24.0, _t5)
    _t7 = add(_t3, _t6)
    _t8 = sar(variable_08397, 32.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(32.0, _t9)
    _t11 = add(_t7, _t10)
    _t12 = sar(variable_08397, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(8.0, _t13)
    _t15 = add(_t11, _t14)
    variable_08399 = _t15
    _t16 = function_00045(variable_08398, variable_08399, variable_08398, variable_08399, variable_08398)
    variable_08400 = _t16
    _t17 = function_00077(variable_08399, variable_08398, variable_08399, variable_08398, variable_08399)
    variable_08401 = _t17
    _t18 = function_00060(variable_08398, variable_08399, variable_08398, variable_08399, variable_08398)
    variable_08402 = _t18
    _t19 = bxor(variable_08400, variable_08401)
    _t20 = add(_t19, 11269.0)
    _t21 = mul(_t20, 2147483629.0)
    _t22 = add(_t21, 2147483587.0)
    _t23 = mod(_t22, 2147483647.0)
    variable_08403 = _t23
    _t24 = band(variable_08403, 40927.0)
    _t25 = bnot(_t24)
    _t26 = band(_t25, 40927.0)
    _t27 = band(40927.0, variable_08403)
    _t28 = bnot(_t27)
    _t29 = band(_t28, variable_08403)
    _t30 = bor(_t26, _t29)
    variable_08404 = _t30
    return variable_08404
    return UNDEF


# ---- function_00050 (ejpSVPkUJ.js:5035) ----
def function_00050(variable_07978=UNDEF, variable_07979=UNDEF, variable_07980=UNDEF, variable_07981=UNDEF, variable_07982=UNDEF, *_extra):  # JS ignores extra args
    variable_07983 = UNDEF
    variable_07984 = UNDEF
    variable_07985 = UNDEF
    variable_07986 = UNDEF
    variable_07987 = UNDEF
    variable_07988 = UNDEF
    variable_07989 = UNDEF
    variable_07990 = UNDEF
    variable_07991 = UNDEF
    variable_07992 = UNDEF
    _t0 = add(23101.0, variable_07978)
    _t1 = mul(_t0, 1103515245.0)
    _t2 = add(12345.0, _t1)
    _t3 = mod(_t2, 2147483648.0)
    variable_07983 = _t3
    _t4 = bxor(58614.0, variable_07979)
    variable_07984 = _t4
    _t5 = add(variable_07980, 45267.0)
    _t6 = mul(214013.0, _t5)
    _t7 = add(_t6, 2531011.0)
    _t8 = mod(_t7, 4294967296.0)
    variable_07985 = _t8
    _t9 = bxor(variable_07981, 40810.0)
    variable_07986 = _t9
    _t10 = sar(variable_07982, 24.0)
    _t11 = band(_t10, 255.0)
    _t12 = shl(24.0, _t11)
    _t13 = sar(variable_07982, 32.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(8.0, _t14)
    _t16 = add(_t12, _t15)
    _t17 = sar(variable_07982, 8.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(32.0, _t18)
    _t20 = add(_t16, _t19)
    _t21 = sar(variable_07982, 16.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(16.0, _t22)
    _t24 = add(_t20, _t23)
    variable_07987 = _t24
    _t25 = function_00080(variable_07983, variable_07984)
    variable_07988 = _t25
    _t26 = function_00049(variable_07985, variable_07986, variable_07987, variable_07983)
    variable_07989 = _t26
    _t27 = function_00059(variable_07984, variable_07985, variable_07986, variable_07987)
    variable_07990 = _t27
    _t28 = bxor(variable_07988, variable_07989)
    _t29 = sar(_t28, 24.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(24.0, _t30)
    _t32 = bxor(variable_07988, variable_07989)
    _t33 = sar(_t32, 16.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(32.0, _t34)
    _t36 = add(_t31, _t35)
    _t37 = bxor(variable_07988, variable_07989)
    _t38 = sar(_t37, 32.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(8.0, _t39)
    _t41 = add(_t36, _t40)
    _t42 = bxor(variable_07988, variable_07989)
    _t43 = sar(_t42, 8.0)
    _t44 = band(_t43, 255.0)
    _t45 = shl(16.0, _t44)
    _t46 = add(_t41, _t45)
    variable_07991 = _t46
    _t47 = band(13644.0, variable_07991)
    _t48 = bnot(_t47)
    _t49 = band(_t48, variable_07991)
    _t50 = band(variable_07991, 13644.0)
    _t51 = bnot(_t50)
    _t52 = band(_t51, 13644.0)
    _t53 = bor(_t49, _t52)
    variable_07992 = _t53
    return variable_07992
    return UNDEF


# ---- function_00069 (ejpSVPkUJ.js:5302) ----
def function_00069(variable_08253=UNDEF, variable_08254=UNDEF, variable_08255=UNDEF, variable_08256=UNDEF, variable_08257=UNDEF, *_extra):  # JS ignores extra args
    variable_08258 = UNDEF
    variable_08259 = UNDEF
    variable_08260 = UNDEF
    variable_08261 = UNDEF
    variable_08262 = UNDEF
    variable_08263 = UNDEF
    variable_08264 = UNDEF
    variable_08265 = UNDEF
    variable_08266 = UNDEF
    variable_08267 = UNDEF
    _t0 = add(variable_08253, 14772.0)
    _t1 = mul(_t0, 2147483629.0)
    _t2 = add(_t1, 2147483587.0)
    _t3 = mod(_t2, 2147483647.0)
    variable_08258 = _t3
    _t4 = bxor(63080.0, variable_08254)
    variable_08259 = _t4
    _t5 = add(variable_08255, 60304.0)
    _t6 = mul(22695477.0, _t5)
    _t7 = add(_t6, 1.0)
    _t8 = mod(_t7, 4294967296.0)
    variable_08260 = _t8
    _t9 = band(5467.0, variable_08256)
    _t10 = bnot(_t9)
    _t11 = band(_t10, 5467.0)
    _t12 = band(5467.0, variable_08256)
    _t13 = bnot(_t12)
    _t14 = band(_t13, variable_08256)
    _t15 = bor(_t11, _t14)
    variable_08261 = _t15
    _t16 = bor(variable_08257, 40165.0)
    _t17 = band(40165.0, variable_08257)
    _t18 = bnot(_t17)
    _t19 = band(_t16, _t18)
    variable_08262 = _t19
    _t20 = function_00061(variable_08258, variable_08259, variable_08260, variable_08261)
    variable_08263 = _t20
    _t21 = function_00075(variable_08262, variable_08258, variable_08259, variable_08260, variable_08261)
    variable_08264 = _t21
    _t22 = function_00073(variable_08262, variable_08258, variable_08259, variable_08260, variable_08261, variable_08262)
    variable_08265 = _t22
    _t23 = bxor(variable_08263, variable_08264)
    _t24 = sar(_t23, 24.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(16.0, _t25)
    _t27 = bxor(variable_08263, variable_08264)
    _t28 = sar(_t27, 16.0)
    _t29 = band(_t28, 255.0)
    _t30 = shl(8.0, _t29)
    _t31 = add(_t26, _t30)
    _t32 = bxor(variable_08263, variable_08264)
    _t33 = sar(_t32, 32.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(24.0, _t34)
    _t36 = add(_t31, _t35)
    _t37 = bxor(variable_08263, variable_08264)
    _t38 = sar(_t37, 8.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(32.0, _t39)
    _t41 = add(_t36, _t40)
    variable_08266 = _t41
    _t42 = bxor(variable_08266, variable_08265)
    _t43 = add(28765.0, _t42)
    _t44 = mul(_t43, 1664525.0)
    _t45 = add(_t44, 1013904223.0)
    _t46 = mod(_t45, 4294967296.0)
    variable_08267 = _t46
    return variable_08267
    return UNDEF


# ---- function_00084 (ejpSVPkUJ.js:5883) ----
def function_00084(variable_08534=UNDEF, variable_08535=UNDEF, *_extra):  # JS ignores extra args
    variable_08536 = UNDEF
    variable_08537 = UNDEF
    variable_08538 = UNDEF
    variable_08539 = UNDEF
    variable_08540 = UNDEF
    variable_08541 = UNDEF
    variable_08542 = UNDEF
    variable_08543 = UNDEF
    variable_08544 = UNDEF
    variable_08545 = UNDEF
    variable_08546 = UNDEF
    variable_08547 = UNDEF
    variable_08548 = UNDEF
    variable_08549 = UNDEF
    variable_08550 = UNDEF
    variable_08551 = UNDEF
    variable_08552 = UNDEF
    variable_08553 = UNDEF
    variable_08554 = UNDEF
    variable_08555 = UNDEF
    variable_08556 = UNDEF
    variable_08557 = UNDEF
    variable_08558 = UNDEF
    variable_08559 = UNDEF
    variable_08560 = UNDEF
    variable_08561 = UNDEF
    variable_08562 = UNDEF
    variable_08563 = UNDEF
    variable_08564 = UNDEF
    variable_08565 = UNDEF
    variable_08566 = UNDEF
    variable_08567 = UNDEF
    variable_08568 = UNDEF
    variable_08569 = UNDEF
    variable_08570 = UNDEF
    variable_08571 = UNDEF
    variable_08572 = UNDEF
    variable_08573 = UNDEF
    variable_08574 = UNDEF
    variable_08575 = UNDEF
    variable_08576 = UNDEF
    variable_08577 = UNDEF
    variable_08578 = UNDEF
    variable_08579 = UNDEF
    variable_08580 = UNDEF
    variable_08581 = UNDEF
    variable_08582 = UNDEF
    variable_08583 = UNDEF
    variable_08584 = UNDEF
    variable_08585 = UNDEF
    variable_08586 = UNDEF
    variable_08587 = UNDEF
    variable_08588 = UNDEF
    variable_08589 = UNDEF
    variable_08590 = UNDEF
    variable_08591 = UNDEF
    variable_08592 = UNDEF
    variable_08593 = UNDEF
    variable_08594 = UNDEF
    variable_08595 = UNDEF
    variable_08596 = UNDEF
    variable_08597 = UNDEF
    variable_08598 = UNDEF
    variable_08599 = UNDEF
    variable_08600 = UNDEF
    _t0 = JSObj()
    variable_08536 = _t0
    variable_08537 = UNDEF
    variable_08538 = UNDEF
    _t1 = add(22.0, 180.0)
    _t2 = shl(_t1, 2.0)
    variable_08539 = _t2
    variable_08540 = 5.0
    variable_08541 = variable_08540
    _t3 = add(97.0, 48.0)
    variable_08542 = _t3
    _t4 = shl(252.0, 5.0)
    variable_08543 = _t4
    _t5 = sub(207.0, 105.0)
    variable_08544 = _t5
    _t6 = mul(23.0, 237.0)
    variable_08545 = _t6
    _t7 = band(11076.0, variable_08534)
    _t8 = bnot(_t7)
    _t9 = band(_t8, 11076.0)
    _t10 = band(11076.0, variable_08534)
    _t11 = bnot(_t10)
    _t12 = band(_t11, variable_08534)
    _t13 = bor(_t9, _t12)
    variable_08546 = _t13
    _t14 = sar(variable_08535, 8.0)
    _t15 = band(_t14, 255.0)
    _t16 = shl(8.0, _t15)
    _t17 = sar(variable_08535, 0.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(24.0, _t18)
    _t20 = add(_t16, _t19)
    _t21 = sar(variable_08535, 16.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(16.0, _t22)
    _t24 = add(_t20, _t23)
    _t25 = sar(variable_08535, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(0.0, _t26)
    _t28 = add(_t24, _t27)
    variable_08547 = _t28
    variable_08548 = 236.0
    variable_08549 = UNDEF
    variable_08550 = UNDEF
    variable_08551 = UNDEF
    variable_08552 = UNDEF
    variable_08553 = 117.0
    variable_08554 = 252.0
    _t29 = add(120.0, 223.0)
    _t30 = shl(_t29, 13.0)
    variable_08555 = _t30
    _t31 = add(187.0, 77.0)
    variable_08556 = _t31
    _t33 = lt(193.0, 188.0)
    _t32 = _t33
    if truthy(_t32):
        _t34 = 54.0
        variable_08553 = _t34
        _t32 = _t34
    variable_08557 = 207.0
    _t35 = lt(13.0, variable_08557)
    if truthy(_t35):
        _t36 = 81.0
        variable_08557 = _t36
    _t37 = math_floor(UNDEF)
    variable_08558 = _t37
    _t38 = le(87.0, 167.0)
    if truthy(_t38):
        _t39 = 17.0
        variable_08554 = _t39
    variable_08559 = 110.0
    _t40 = JSObj()
    variable_08560 = _t40
    variable_08561 = 248.0
    variable_08562 = UNDEF
    variable_08563 = 27.0
    _t41 = leq(variable_08563, 6.0)
    if truthy(_t41):
        _t42 = 121.0
        variable_08563 = _t42
    _t44 = le(81.0, 241.0)
    _t43 = _t44
    if truthy(_t43):
        _t45 = 20.0
        variable_08559 = _t45
        _t43 = _t45
    variable_08564 = UNDEF
    variable_08565 = UNDEF
    variable_08566 = UNDEF
    _t46 = sub(49.0, 17.0)
    variable_08567 = _t46
    variable_08568 = 6.0
    _t48 = seq(174.0, 26.0)
    _t47 = _t48
    if truthy(_t47):
        _t49 = 112.0
        variable_08568 = _t49
        _t47 = _t49
    variable_08569 = 218.0
    _t50 = lt(9.0, variable_08569)
    if truthy(_t50):
        _t51 = 40.0
        variable_08569 = _t51
    variable_08570 = UNDEF
    variable_08571 = UNDEF
    variable_08572 = UNDEF
    variable_08573 = UNDEF
    _t52 = leq(4.0, variable_08561)
    if truthy(_t52):
        _t53 = 242.0
        variable_08561 = _t53
    variable_08574 = 32.0
    variable_08575 = 73.0
    _t54 = seq(170.0, 215.0)
    if truthy(_t54):
        _t55 = 4.0
        variable_08574 = _t55
    variable_08576 = 211.0
    _t56 = le(13.0, variable_08576)
    if truthy(_t56):
        _t57 = 240.0
        variable_08576 = _t57
    variable_08577 = 153.0
    _t59 = leq(115.0, 154.0)
    _t58 = _t59
    if truthy(_t58):
        _t60 = 79.0
        variable_08577 = _t60
        _t58 = _t60
    _t61 = JSObj()
    variable_08578 = _t61
    _t63 = seq(189.0, 201.0)
    _t62 = _t63
    if truthy(_t62):
        _t64 = 93.0
        variable_08575 = _t64
        _t62 = _t64
    variable_08579 = UNDEF
    variable_08580 = UNDEF
    variable_08581 = UNDEF
    variable_08582 = UNDEF
    variable_08583 = UNDEF
    variable_08584 = UNDEF
    variable_08585 = 79.0
    _t66 = leq(variable_08585, 5.0)
    _t65 = _t66
    if truthy(_t65):
        _t67 = 60.0
        variable_08585 = _t67
        _t65 = _t67
    _t68 = JSObj()
    variable_08586 = _t68
    variable_08587 = 2.0
    _t69 = seq(variable_08587, 6.0)
    if truthy(_t69):
        _t70 = 180.0
        variable_08587 = _t70
    _t71 = leq(22.0, 210.0)
    if truthy(_t71):
        _t72 = 71.0
        variable_08548 = _t72
    variable_08588 = 102.0
    _t73 = add(83.0, 126.0)
    _t74 = shl(_t73, 12.0)
    variable_08589 = _t74
    variable_08590 = 181.0
    _t76 = le(7.0, variable_08588)
    _t75 = _t76
    if truthy(_t75):
        _t77 = 61.0
        variable_08588 = _t77
        _t75 = _t77
    variable_08591 = 125.0
    _t79 = leq(6.0, variable_08591)
    _t78 = _t79
    if truthy(_t78):
        _t80 = 30.0
        variable_08591 = _t80
        _t78 = _t80
    variable_08592 = UNDEF
    variable_08593 = UNDEF
    variable_08594 = UNDEF
    _t81 = JSObj()
    variable_08595 = _t81
    _t82 = le(136.0, 171.0)
    if truthy(_t82):
        _t83 = 62.0
        variable_08590 = _t83
    _t84 = function_00862(variable_08546, variable_08547)
    variable_08596 = _t84
    _t85 = function_00172(variable_08546, variable_08547)
    variable_08597 = _t85
    _t86 = add(72.0, 33.0)
    _t87 = shl(_t86, 9.0)
    variable_08598 = _t87
    _t88 = bxor(variable_08596, variable_08597)
    _t89 = sar(_t88, 8.0)
    _t90 = band(_t89, 255.0)
    _t91 = shl(16.0, _t90)
    _t92 = bxor(variable_08596, variable_08597)
    _t93 = sar(_t92, 24.0)
    _t94 = band(_t93, 255.0)
    _t95 = shl(0.0, _t94)
    _t96 = add(_t91, _t95)
    _t97 = bxor(variable_08596, variable_08597)
    _t98 = sar(_t97, 16.0)
    _t99 = band(_t98, 255.0)
    _t100 = shl(8.0, _t99)
    _t101 = add(_t96, _t100)
    _t102 = bxor(variable_08596, variable_08597)
    _t103 = sar(_t102, 0.0)
    _t104 = band(_t103, 255.0)
    _t105 = shl(24.0, _t104)
    _t106 = add(_t101, _t105)
    variable_08599 = _t106
    _t107 = math_floor(UNDEF)
    variable_08600 = _t107
    return variable_08599
    return UNDEF


# ---- function_00220 (ejpSVPkUJ.js:25408) ----
def function_00220(variable_12125=UNDEF, variable_12126=UNDEF, *_extra):  # JS ignores extra args
    variable_12127 = UNDEF
    variable_12128 = UNDEF
    variable_12129 = UNDEF
    variable_12130 = UNDEF
    variable_12131 = UNDEF
    variable_12132 = UNDEF
    variable_12133 = UNDEF
    variable_12134 = UNDEF
    variable_12135 = UNDEF
    variable_12136 = UNDEF
    variable_12137 = UNDEF
    variable_12138 = UNDEF
    variable_12139 = UNDEF
    variable_12140 = UNDEF
    variable_12141 = UNDEF
    variable_12142 = UNDEF
    variable_12143 = UNDEF
    variable_12144 = UNDEF
    variable_12145 = UNDEF
    variable_12146 = UNDEF
    variable_12147 = UNDEF
    variable_12148 = UNDEF
    variable_12149 = UNDEF
    variable_12150 = UNDEF
    variable_12151 = UNDEF
    variable_12152 = UNDEF
    variable_12153 = UNDEF
    variable_12154 = UNDEF
    variable_12155 = UNDEF
    variable_12156 = UNDEF
    variable_12157 = UNDEF
    variable_12158 = UNDEF
    variable_12159 = UNDEF
    variable_12160 = UNDEF
    variable_12161 = UNDEF
    variable_12162 = UNDEF
    variable_12163 = UNDEF
    _t0 = sub(191.0, 79.0)
    variable_12127 = _t0
    variable_12128 = UNDEF
    _t1 = add(10612.0, variable_12125)
    _t2 = mul(22695477.0, _t1)
    _t3 = add(1.0, _t2)
    _t4 = mod(_t3, 4294967296.0)
    variable_12129 = _t4
    variable_12130 = 9.0
    _t5 = seq(variable_12130, 10.0)
    if truthy(_t5):
        _t6 = 113.0
        variable_12130 = _t6
    _t7 = sar(variable_12126, 16.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(24.0, _t8)
    _t10 = sar(variable_12126, 0.0)
    _t11 = band(_t10, 255.0)
    _t12 = shl(16.0, _t11)
    _t13 = add(_t9, _t12)
    _t14 = sar(variable_12126, 24.0)
    _t15 = band(_t14, 255.0)
    _t16 = shl(8.0, _t15)
    _t17 = add(_t13, _t16)
    _t18 = sar(variable_12126, 8.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(0.0, _t19)
    _t21 = add(_t17, _t20)
    variable_12131 = _t21
    variable_12132 = 63.0
    variable_12133 = 79.0
    _t23 = le(2.0, variable_12132)
    _t22 = _t23
    if truthy(_t22):
        _t24 = 125.0
        variable_12132 = _t24
        _t22 = _t24
    _t26 = le(166.0, 145.0)
    _t25 = _t26
    if truthy(_t25):
        _t27 = 40.0
        variable_12133 = _t27
        _t25 = _t27
    variable_12134 = 132.0
    _t29 = leq(8.0, variable_12134)
    _t28 = _t29
    if truthy(_t28):
        _t30 = 39.0
        variable_12134 = _t30
        _t28 = _t30
    _t31 = function_00028(variable_12129, variable_12131, variable_12129)
    variable_12135 = _t31
    variable_12136 = 35.0
    variable_12137 = UNDEF
    variable_12138 = UNDEF
    variable_12139 = UNDEF
    _t32 = le(10.0, variable_12136)
    if truthy(_t32):
        _t33 = 144.0
        variable_12136 = _t33
    variable_12140 = 13.0
    _t35 = leq(181.0, 35.0)
    _t34 = _t35
    if truthy(_t34):
        _t36 = 100.0
        variable_12140 = _t36
        _t34 = _t36
    _t37 = neg(81.0)
    variable_12141 = _t37
    _t38 = function_00214(variable_12131, variable_12129, variable_12131, variable_12129, variable_12131)
    variable_12142 = _t38
    _t39 = bxor(variable_12135, variable_12142)
    _t40 = add(_t39, 5887.0)
    _t41 = mul(2147483629.0, _t40)
    _t42 = add(2147483587.0, _t41)
    _t43 = mod(_t42, 2147483647.0)
    variable_12143 = _t43
    variable_12144 = 187.0
    _t45 = seq(variable_12144, 11.0)
    _t44 = _t45
    if truthy(_t44):
        _t46 = 12.0
        variable_12144 = _t46
        _t44 = _t46
    variable_12145 = 96.0
    variable_12146 = 203.0
    _t47 = sub(227.0, 62.0)
    variable_12147 = _t47
    _t48 = shl(405.0, 10.0)
    variable_12148 = _t48
    _t50 = lt(7.0, variable_12145)
    _t49 = _t50
    if truthy(_t49):
        _t51 = 105.0
        variable_12145 = _t51
        _t49 = _t51
    variable_12149 = 99.0
    _t52 = sub(8.0, 20.0)
    variable_12150 = _t52
    _t53 = lt(6.0, variable_12149)
    if truthy(_t53):
        _t54 = 203.0
        variable_12149 = _t54
    variable_12151 = UNDEF
    variable_12152 = UNDEF
    variable_12153 = UNDEF
    _t55 = JSObj()
    variable_12154 = _t55
    _t56 = math_floor(UNDEF)
    variable_12155 = _t56
    variable_12156 = 7.0
    _t57 = leq(variable_12156, 232.0)
    if truthy(_t57):
        _t58 = 252.0
        variable_12146 = _t58
    variable_12157 = 199.0
    _t59 = JSObj()
    variable_12158 = _t59
    _t60 = JSObj()
    variable_12159 = _t60
    variable_12160 = UNDEF
    variable_12161 = 100.0
    _t61 = neg(4.0)
    variable_12162 = _t61
    _t62 = le(13.0, variable_12161)
    if truthy(_t62):
        _t63 = 195.0
        variable_12161 = _t63
    _t65 = seq(32.0, 165.0)
    _t64 = _t65
    if truthy(_t64):
        _t66 = 169.0
        variable_12157 = _t66
        _t64 = _t66
    variable_12163 = 233.0
    _t67 = leq(variable_12163, 4.0)
    if truthy(_t67):
        _t68 = 54.0
        variable_12163 = _t68
    return variable_12143
    return UNDEF


# ---- function_00157 (ejpSVPkUJ.js:12397) ----
def function_00157(variable_10747=UNDEF, variable_10748=UNDEF, variable_10749=UNDEF, variable_10750=UNDEF, variable_10751=UNDEF, *_extra):  # JS ignores extra args
    variable_10752 = UNDEF
    variable_10753 = UNDEF
    variable_10754 = UNDEF
    variable_10755 = UNDEF
    variable_10756 = UNDEF
    variable_10757 = UNDEF
    variable_10758 = UNDEF
    variable_10759 = UNDEF
    variable_10760 = UNDEF
    variable_10761 = UNDEF
    variable_10762 = UNDEF
    variable_10763 = UNDEF
    variable_10764 = UNDEF
    variable_10765 = UNDEF
    variable_10766 = UNDEF
    variable_10767 = UNDEF
    variable_10768 = UNDEF
    variable_10769 = UNDEF
    variable_10770 = UNDEF
    variable_10771 = UNDEF
    variable_10772 = UNDEF
    variable_10773 = UNDEF
    variable_10774 = UNDEF
    variable_10775 = UNDEF
    variable_10776 = UNDEF
    variable_10777 = UNDEF
    variable_10778 = UNDEF
    variable_10779 = UNDEF
    variable_10780 = UNDEF
    variable_10781 = UNDEF
    variable_10782 = UNDEF
    variable_10783 = UNDEF
    variable_10784 = UNDEF
    variable_10785 = UNDEF
    variable_10786 = UNDEF
    variable_10787 = UNDEF
    variable_10788 = UNDEF
    variable_10789 = UNDEF
    variable_10790 = UNDEF
    variable_10791 = UNDEF
    variable_10792 = UNDEF
    variable_10793 = UNDEF
    variable_10794 = UNDEF
    variable_10795 = UNDEF
    variable_10796 = UNDEF
    variable_10797 = UNDEF
    variable_10798 = UNDEF
    variable_10799 = UNDEF
    variable_10800 = UNDEF
    variable_10801 = UNDEF
    variable_10802 = UNDEF
    variable_10803 = UNDEF
    variable_10804 = UNDEF
    variable_10805 = UNDEF
    variable_10806 = UNDEF
    _t0 = math_floor(UNDEF)
    variable_10752 = _t0
    _t1 = bor(36564.0, variable_10747)
    _t2 = band(36564.0, variable_10747)
    _t3 = bnot(_t2)
    _t4 = band(_t1, _t3)
    variable_10753 = _t4
    _t5 = band(variable_10748, 53511.0)
    _t6 = bnot(_t5)
    _t7 = band(_t6, 53511.0)
    _t8 = band(53511.0, variable_10748)
    _t9 = bnot(_t8)
    _t10 = band(_t9, variable_10748)
    _t11 = bor(_t7, _t10)
    variable_10754 = _t11
    variable_10755 = 244.0
    _t12 = lt(11.0, variable_10755)
    if truthy(_t12):
        _t13 = 101.0
        variable_10755 = _t13
    _t14 = add(variable_10749, 16287.0)
    _t15 = mul(2147483629.0, _t14)
    _t16 = add(_t15, 2147483587.0)
    _t17 = mod(_t16, 2147483647.0)
    variable_10756 = _t17
    variable_10757 = 52.0
    variable_10758 = UNDEF
    variable_10759 = UNDEF
    variable_10760 = UNDEF
    variable_10761 = 189.0
    _t18 = add(235.0, 107.0)
    variable_10762 = _t18
    _t19 = bxor(2717.0, variable_10750)
    variable_10763 = _t19
    variable_10764 = 103.0
    _t20 = seq(variable_10764, 2.0)
    if truthy(_t20):
        _t21 = 219.0
        variable_10764 = _t21
    variable_10765 = 101.0
    _t23 = le(185.0, 114.0)
    _t22 = _t23
    if truthy(_t22):
        _t24 = 20.0
        variable_10765 = _t24
        _t22 = _t24
    variable_10766 = 1.0
    variable_10767 = UNDEF
    variable_10768 = UNDEF
    _t25 = leq(variable_10766, 1.0)
    if truthy(_t25):
        _t26 = 165.0
        variable_10766 = _t26
    variable_10769 = UNDEF
    variable_10770 = 23.0
    _t27 = le(7.0, variable_10770)
    if truthy(_t27):
        _t28 = 130.0
        variable_10770 = _t28
    _t29 = sar(variable_10751, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = sar(variable_10751, 16.0)
    _t33 = band(_t32, 255.0)
    _t34 = shl(24.0, _t33)
    _t35 = add(_t31, _t34)
    _t36 = sar(variable_10751, 8.0)
    _t37 = band(_t36, 255.0)
    _t38 = shl(8.0, _t37)
    _t39 = add(_t35, _t38)
    _t40 = sar(variable_10751, 24.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(0.0, _t41)
    _t43 = add(_t39, _t42)
    variable_10771 = _t43
    variable_10772 = UNDEF
    variable_10773 = UNDEF
    variable_10774 = UNDEF
    variable_10775 = UNDEF
    _t44 = add(6.0, 25.0)
    variable_10776 = _t44
    variable_10777 = UNDEF
    variable_10778 = UNDEF
    _t45 = function_00084(variable_10753, variable_10754)
    variable_10779 = _t45
    _t46 = function_00214(variable_10756, variable_10763, variable_10771, variable_10753, variable_10754)
    variable_10780 = _t46
    _t47 = mul(5.0, 33.0)
    variable_10781 = _t47
    _t48 = add(86.0, 1.0)
    variable_10782 = _t48
    _t49 = mul(150.0, 250.0)
    variable_10783 = _t49
    variable_10784 = UNDEF
    variable_10785 = UNDEF
    variable_10786 = UNDEF
    variable_10787 = 113.0
    _t50 = le(7.0, variable_10787)
    if truthy(_t50):
        _t51 = 227.0
        variable_10787 = _t51
    variable_10788 = 178.0
    _t52 = mul(65.0, 113.0)
    variable_10789 = _t52
    _t54 = seq(133.0, 47.0)
    _t53 = _t54
    if truthy(_t53):
        _t55 = 236.0
        variable_10788 = _t55
        _t53 = _t55
    _t56 = bxor(variable_10779, variable_10780)
    _t57 = sar(_t56, 8.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(0.0, _t58)
    _t60 = bxor(variable_10779, variable_10780)
    _t61 = sar(_t60, 24.0)
    _t62 = band(_t61, 255.0)
    _t63 = shl(8.0, _t62)
    _t64 = add(_t59, _t63)
    _t65 = bxor(variable_10779, variable_10780)
    _t66 = sar(_t65, 0.0)
    _t67 = band(_t66, 255.0)
    _t68 = shl(24.0, _t67)
    _t69 = add(_t64, _t68)
    _t70 = bxor(variable_10779, variable_10780)
    _t71 = sar(_t70, 16.0)
    _t72 = band(_t71, 255.0)
    _t73 = shl(16.0, _t72)
    _t74 = add(_t69, _t73)
    variable_10790 = _t74
    variable_10791 = 240.0
    _t76 = lt(113.0, 60.0)
    _t75 = _t76
    if truthy(_t75):
        _t77 = 5.0
        variable_10791 = _t77
        _t75 = _t77
    variable_10792 = UNDEF
    variable_10793 = 119.0
    variable_10794 = 1.0
    variable_10795 = 197.0
    _t78 = le(229.0, 246.0)
    if truthy(_t78):
        _t79 = 40.0
        variable_10795 = _t79
    _t80 = lt(8.0, variable_10793)
    if truthy(_t80):
        _t81 = 1.0
        variable_10793 = _t81
    _t82 = sub(65.0, 150.0)
    variable_10796 = _t82
    variable_10797 = 15.0
    variable_10798 = 65.0
    variable_10799 = 219.0
    _t84 = seq(131.0, variable_10797)
    _t83 = _t84
    if truthy(_t83):
        _t85 = 157.0
        variable_10799 = _t85
        _t83 = _t85
    _t86 = le(90.0, 25.0)
    if truthy(_t86):
        _t87 = 77.0
        variable_10798 = _t87
    _t88 = seq(133.0, 16.0)
    if truthy(_t88):
        _t89 = 186.0
        variable_10794 = _t89
    variable_10800 = 137.0
    variable_10801 = UNDEF
    variable_10802 = UNDEF
    variable_10803 = UNDEF
    variable_10804 = UNDEF
    variable_10805 = 56.0
    _t90 = seq(variable_10805, 5.0)
    if truthy(_t90):
        _t91 = 127.0
        variable_10805 = _t91
    _t92 = leq(190.0, 97.0)
    if truthy(_t92):
        _t93 = 228.0
        variable_10800 = _t93
    variable_10806 = 173.0
    _t95 = seq(10.0, variable_10806)
    _t94 = _t95
    if truthy(_t94):
        _t96 = 219.0
        variable_10806 = _t96
        _t94 = _t96
    return variable_10790
    return UNDEF


# ---- function_00029 (ejpSVPkUJ.js:3856) ----
def function_00029(variable_07515=UNDEF, variable_07516=UNDEF, *_extra):  # JS ignores extra args
    variable_07517 = UNDEF
    variable_07518 = UNDEF
    variable_07519 = UNDEF
    variable_07520 = UNDEF
    variable_07521 = UNDEF
    variable_07522 = UNDEF
    variable_07523 = UNDEF
    variable_07524 = UNDEF
    variable_07525 = UNDEF
    variable_07526 = UNDEF
    variable_07527 = UNDEF
    variable_07528 = UNDEF
    variable_07529 = UNDEF
    variable_07530 = UNDEF
    variable_07531 = UNDEF
    variable_07532 = UNDEF
    variable_07533 = UNDEF
    variable_07534 = UNDEF
    variable_07535 = UNDEF
    variable_07536 = UNDEF
    variable_07537 = UNDEF
    variable_07538 = UNDEF
    variable_07539 = UNDEF
    variable_07540 = UNDEF
    variable_07541 = UNDEF
    variable_07542 = UNDEF
    variable_07543 = UNDEF
    variable_07544 = UNDEF
    variable_07545 = UNDEF
    variable_07546 = UNDEF
    variable_07547 = UNDEF
    variable_07548 = UNDEF
    variable_07549 = UNDEF
    variable_07550 = UNDEF
    variable_07551 = UNDEF
    variable_07552 = UNDEF
    variable_07553 = UNDEF
    variable_07554 = UNDEF
    variable_07555 = UNDEF
    variable_07556 = UNDEF
    variable_07557 = UNDEF
    variable_07558 = UNDEF
    variable_07559 = UNDEF
    variable_07560 = UNDEF
    variable_07561 = UNDEF
    variable_07562 = UNDEF
    variable_07563 = UNDEF
    variable_07564 = UNDEF
    variable_07565 = UNDEF
    variable_07566 = UNDEF
    variable_07567 = UNDEF
    variable_07568 = UNDEF
    variable_07569 = UNDEF
    variable_07570 = UNDEF
    variable_07571 = UNDEF
    variable_07572 = UNDEF
    variable_07573 = UNDEF
    variable_07574 = UNDEF
    variable_07575 = UNDEF
    _t0 = add(variable_07515, 59556.0)
    _t1 = mul(2147483629.0, _t0)
    _t2 = add(_t1, 2147483587.0)
    _t3 = mod(_t2, 2147483647.0)
    variable_07517 = _t3
    variable_07518 = 100.0
    variable_07519 = 102.0
    _t5 = leq(variable_07519, 12.0)
    _t4 = _t5
    if truthy(_t4):
        _t6 = 233.0
        variable_07519 = _t6
        _t4 = _t6
    _t7 = neg(25.0)
    variable_07520 = _t7
    variable_07521 = UNDEF
    variable_07522 = UNDEF
    variable_07523 = UNDEF
    variable_07524 = UNDEF
    variable_07525 = UNDEF
    variable_07526 = UNDEF
    variable_07527 = 140.0
    variable_07528 = UNDEF
    variable_07529 = 112.0
    _t8 = JSObj()
    variable_07530 = _t8
    variable_07531 = 77.0
    variable_07532 = 88.0
    _t10 = le(12.0, variable_07532)
    _t9 = _t10
    if truthy(_t9):
        _t11 = 128.0
        variable_07532 = _t11
        _t9 = _t11
    variable_07533 = UNDEF
    variable_07534 = UNDEF
    variable_07535 = 122.0
    variable_07536 = UNDEF
    variable_07537 = UNDEF
    variable_07538 = UNDEF
    variable_07539 = 102.0
    variable_07540 = 17.0
    _t12 = leq(134.0, 218.0)
    if truthy(_t12):
        _t13 = 2.0
        variable_07539 = _t13
    _t14 = seq(87.0, 97.0)
    if truthy(_t14):
        _t15 = 39.0
        variable_07540 = _t15
    variable_07541 = UNDEF
    variable_07542 = UNDEF
    variable_07543 = 136.0
    _t16 = lt(5.0, variable_07543)
    if truthy(_t16):
        _t17 = 54.0
        variable_07543 = _t17
    _t18 = sub(175.0, 10.0)
    variable_07544 = _t18
    variable_07545 = UNDEF
    variable_07546 = UNDEF
    _t19 = seq(13.0, variable_07527)
    if truthy(_t19):
        _t20 = 254.0
        variable_07527 = _t20
    variable_07547 = 213.0
    variable_07548 = 236.0
    variable_07549 = 186.0
    _t22 = le(162.0, 85.0)
    _t21 = _t22
    if truthy(_t21):
        _t23 = 178.0
        variable_07549 = _t23
        _t21 = _t23
    variable_07550 = UNDEF
    variable_07551 = UNDEF
    variable_07552 = UNDEF
    variable_07553 = UNDEF
    _t25 = lt(73.0, 69.0)
    _t24 = _t25
    if truthy(_t24):
        _t26 = 65.0
        variable_07548 = _t26
        _t24 = _t26
    variable_07554 = 249.0
    _t27 = leq(7.0, variable_07554)
    if truthy(_t27):
        _t28 = 105.0
        variable_07554 = _t28
    variable_07555 = 134.0
    _t29 = le(4.0, variable_07555)
    if truthy(_t29):
        _t30 = 85.0
        variable_07555 = _t30
    variable_07556 = 56.0
    _t32 = lt(243.0, 73.0)
    _t31 = _t32
    if truthy(_t31):
        _t33 = 160.0
        variable_07556 = _t33
        _t31 = _t33
    _t34 = mul(238.0, 23.0)
    variable_07557 = _t34
    _t35 = add(225.0, 223.0)
    _t36 = shl(_t35, 14.0)
    variable_07558 = _t36
    variable_07559 = 172.0
    _t38 = lt(150.0, 57.0)
    _t37 = _t38
    if truthy(_t37):
        _t39 = 160.0
        variable_07559 = _t39
        _t37 = _t39
    variable_07560 = UNDEF
    variable_07561 = UNDEF
    _t40 = add(250.0, 95.0)
    variable_07562 = _t40
    _t41 = band(62860.0, variable_07516)
    _t42 = bnot(_t41)
    _t43 = bor(62860.0, variable_07516)
    _t44 = band(_t42, _t43)
    variable_07563 = _t44
    variable_07564 = 43.0
    variable_07565 = 164.0
    _t46 = leq(variable_07564, 6.0)
    _t45 = _t46
    if truthy(_t45):
        _t47 = 234.0
        variable_07564 = _t47
        _t45 = _t47
    _t48 = function_00085(variable_07517, variable_07563)
    variable_07566 = _t48
    _t49 = function_00148(variable_07517, variable_07563)
    variable_07567 = _t49
    variable_07568 = 46.0
    variable_07569 = UNDEF
    _t50 = JSObj()
    variable_07570 = _t50
    _t51 = bor(variable_07566, 32256.0)
    _t52 = band(variable_07566, 32256.0)
    _t53 = bnot(_t52)
    _t54 = band(_t51, _t53)
    variable_07571 = _t54
    _t55 = add(61.0, 125.0)
    variable_07572 = _t55
    _t56 = add(46.0, 251.0)
    _t57 = shl(_t56, 8.0)
    variable_07573 = _t57
    variable_07574 = UNDEF
    variable_07575 = UNDEF
    return variable_07571
    return UNDEF


# ---- function_00834 (ejpSVPkUJ.js:89933) ----
def function_00834(variable_20965=UNDEF, variable_20966=UNDEF, variable_20967=UNDEF, variable_20968=UNDEF, variable_20969=UNDEF, *_extra):  # JS ignores extra args
    variable_20970 = UNDEF
    variable_20971 = UNDEF
    variable_20972 = UNDEF
    variable_20973 = UNDEF
    variable_20974 = UNDEF
    variable_20975 = UNDEF
    variable_20976 = UNDEF
    variable_20977 = UNDEF
    variable_20978 = UNDEF
    variable_20979 = UNDEF
    variable_20980 = UNDEF
    variable_20981 = UNDEF
    variable_20982 = UNDEF
    variable_20983 = UNDEF
    variable_20984 = UNDEF
    variable_20985 = UNDEF
    variable_20986 = UNDEF
    variable_20987 = UNDEF
    variable_20988 = UNDEF
    variable_20989 = UNDEF
    variable_20990 = UNDEF
    _t0 = add(678.0, variable_20965)
    _t1 = mod(_t0, 65397.0)
    variable_20970 = _t1
    variable_20971 = UNDEF
    variable_20972 = UNDEF
    _t2 = bor(49975.0, variable_20966)
    _t3 = band(49975.0, variable_20966)
    _t4 = bnot(_t3)
    _t5 = band(_t2, _t4)
    variable_20973 = _t5
    _t6 = JSObj()
    variable_20974 = _t6
    _t7 = add(190.0, 240.0)
    _t8 = shl(_t7, 12.0)
    variable_20975 = _t8
    _t9 = add(variable_20967, 62886.0)
    _t10 = mul(2147483629.0, _t9)
    _t11 = add(_t10, 2147483587.0)
    _t12 = mod(_t11, 2147483647.0)
    variable_20976 = _t12
    _t13 = bxor(27772.0, variable_20968)
    variable_20977 = _t13
    variable_20978 = 64.0
    _t15 = leq(7.0, variable_20978)
    _t14 = _t15
    if truthy(_t14):
        _t16 = 67.0
        variable_20978 = _t16
        _t14 = _t16
    _t17 = bxor(5621.0, variable_20969)
    variable_20979 = _t17
    _t18 = mul(73.0, 203.0)
    variable_20980 = _t18
    _t19 = function_00857(variable_20970, variable_20973, variable_20976, variable_20977, variable_20979)
    variable_20981 = _t19
    _t20 = neg(28.0)
    variable_20982 = _t20
    variable_20983 = 124.0
    _t22 = lt(6.0, variable_20983)
    _t21 = _t22
    if truthy(_t21):
        _t23 = 63.0
        variable_20983 = _t23
        _t21 = _t23
    variable_20984 = UNDEF
    variable_20985 = UNDEF
    variable_20986 = UNDEF
    _t24 = mul(150.0, 126.0)
    variable_20987 = _t24
    _t25 = function_00084(variable_20970, variable_20973)
    variable_20988 = _t25
    _t26 = band(variable_20981, 60653.0)
    _t27 = bnot(_t26)
    _t28 = bor(variable_20981, 60653.0)
    _t29 = band(_t27, _t28)
    variable_20989 = _t29
    _t30 = add(108.0, 47.0)
    variable_20990 = _t30
    return variable_20989
    return UNDEF


# ---- function_00857 (ejpSVPkUJ.js:96095) ----
def function_00857(variable_21609=UNDEF, variable_21610=UNDEF, variable_21611=UNDEF, variable_21612=UNDEF, variable_21613=UNDEF, *_extra):  # JS ignores extra args
    variable_21614 = UNDEF
    variable_21615 = UNDEF
    variable_21616 = UNDEF
    variable_21617 = UNDEF
    variable_21618 = UNDEF
    variable_21619 = UNDEF
    variable_21620 = UNDEF
    variable_21621 = UNDEF
    variable_21622 = UNDEF
    variable_21623 = UNDEF
    variable_21624 = UNDEF
    variable_21625 = UNDEF
    variable_21626 = UNDEF
    variable_21627 = UNDEF
    variable_21628 = UNDEF
    variable_21629 = UNDEF
    variable_21630 = UNDEF
    variable_21631 = UNDEF
    variable_21632 = UNDEF
    variable_21633 = UNDEF
    variable_21634 = UNDEF
    variable_21635 = UNDEF
    variable_21636 = UNDEF
    variable_21637 = UNDEF
    variable_21638 = UNDEF
    variable_21639 = UNDEF
    variable_21640 = UNDEF
    variable_21641 = UNDEF
    variable_21642 = UNDEF
    variable_21643 = UNDEF
    variable_21644 = UNDEF
    variable_21645 = UNDEF
    variable_21646 = UNDEF
    variable_21647 = UNDEF
    variable_21648 = UNDEF
    variable_21649 = UNDEF
    variable_21650 = UNDEF
    variable_21651 = UNDEF
    variable_21652 = UNDEF
    variable_21653 = UNDEF
    variable_21654 = UNDEF
    variable_21655 = UNDEF
    variable_21656 = UNDEF
    variable_21657 = UNDEF
    variable_21658 = UNDEF
    variable_21659 = UNDEF
    variable_21660 = UNDEF
    variable_21661 = UNDEF
    variable_21662 = UNDEF
    variable_21663 = UNDEF
    variable_21664 = UNDEF
    variable_21665 = UNDEF
    variable_21666 = UNDEF
    variable_21667 = UNDEF
    variable_21668 = UNDEF
    variable_21669 = UNDEF
    variable_21670 = UNDEF
    variable_21671 = UNDEF
    variable_21672 = UNDEF
    variable_21673 = UNDEF
    variable_21674 = UNDEF
    variable_21675 = UNDEF
    variable_21676 = UNDEF
    variable_21677 = UNDEF
    variable_21678 = UNDEF
    variable_21679 = UNDEF
    _t0 = add(65.0, 95.0)
    _t1 = shl(_t0, 9.0)
    variable_21614 = _t1
    _t2 = add(variable_21609, 11996.0)
    _t3 = mul(_t2, 1664525.0)
    _t4 = add(1013904223.0, _t3)
    _t5 = mod(_t4, 4294967296.0)
    variable_21615 = _t5
    variable_21616 = UNDEF
    variable_21617 = UNDEF
    variable_21618 = 235.0
    _t6 = lt(12.0, variable_21618)
    if truthy(_t6):
        _t7 = 90.0
        variable_21618 = _t7
    _t8 = band(variable_21610, 9323.0)
    _t9 = bnot(_t8)
    _t10 = bor(9323.0, variable_21610)
    _t11 = band(_t9, _t10)
    variable_21619 = _t11
    _t12 = band(12253.0, variable_21611)
    _t13 = bnot(_t12)
    _t14 = bor(variable_21611, 12253.0)
    _t15 = band(_t13, _t14)
    variable_21620 = _t15
    variable_21621 = 226.0
    variable_21622 = UNDEF
    variable_21623 = UNDEF
    variable_21624 = UNDEF
    variable_21625 = UNDEF
    variable_21626 = UNDEF
    variable_21627 = UNDEF
    _t17 = lt(151.0, 208.0)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 129.0
        variable_21621 = _t18
        _t16 = _t18
    variable_21628 = 223.0
    _t20 = leq(6.0, variable_21628)
    _t19 = _t20
    if truthy(_t19):
        _t21 = 43.0
        variable_21628 = _t21
        _t19 = _t21
    variable_21629 = 240.0
    _t23 = le(2.0, variable_21629)
    _t22 = _t23
    if truthy(_t22):
        _t24 = 103.0
        variable_21629 = _t24
        _t22 = _t24
    _t25 = bxor(variable_21612, 8978.0)
    variable_21630 = _t25
    variable_21631 = 9.0
    _t26 = sub(152.0, 147.0)
    variable_21632 = _t26
    _t28 = leq(169.0, 77.0)
    _t27 = _t28
    if truthy(_t27):
        _t29 = 185.0
        variable_21631 = _t29
        _t27 = _t29
    _t30 = sar(variable_21613, 24.0)
    _t31 = band(_t30, 255.0)
    _t32 = shl(24.0, _t31)
    _t33 = sar(variable_21613, 8.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(8.0, _t34)
    _t36 = add(_t32, _t35)
    _t37 = sar(variable_21613, 16.0)
    _t38 = band(_t37, 255.0)
    _t39 = shl(0.0, _t38)
    _t40 = add(_t36, _t39)
    _t41 = sar(variable_21613, 0.0)
    _t42 = band(_t41, 255.0)
    _t43 = shl(16.0, _t42)
    _t44 = add(_t40, _t43)
    variable_21633 = _t44
    variable_21634 = 71.0
    variable_21635 = 210.0
    _t46 = leq(variable_21634, 13.0)
    _t45 = _t46
    if truthy(_t45):
        _t47 = 44.0
        variable_21634 = _t47
        _t45 = _t47
    variable_21636 = 133.0
    _t48 = le(7.0, variable_21636)
    if truthy(_t48):
        _t49 = 50.0
        variable_21636 = _t49
    _t50 = add(103.0, 246.0)
    _t51 = shl(_t50, 0.0)
    variable_21637 = _t51
    variable_21638 = 59.0
    variable_21639 = 237.0
    _t52 = le(228.0, 163.0)
    if truthy(_t52):
        _t53 = 1.0
        variable_21638 = _t53
    variable_21640 = UNDEF
    variable_21641 = UNDEF
    _t55 = seq(variable_21639, 4.0)
    _t54 = _t55
    if truthy(_t54):
        _t56 = 169.0
        variable_21639 = _t56
        _t54 = _t56
    _t58 = seq(217.0, 41.0)
    _t57 = _t58
    if truthy(_t57):
        _t59 = 137.0
        variable_21635 = _t59
        _t57 = _t59
    variable_21642 = 64.0
    variable_21643 = UNDEF
    variable_21644 = UNDEF
    _t60 = le(11.0, variable_21642)
    if truthy(_t60):
        _t61 = 214.0
        variable_21642 = _t61
    variable_21645 = UNDEF
    variable_21646 = UNDEF
    variable_21647 = 35.0
    _t63 = seq(11.0, variable_21647)
    _t62 = _t63
    if truthy(_t62):
        _t64 = 199.0
        variable_21647 = _t64
        _t62 = _t64
    variable_21648 = UNDEF
    variable_21649 = UNDEF
    variable_21650 = UNDEF
    variable_21651 = UNDEF
    variable_21652 = UNDEF
    _t65 = add(206.0, 8.0)
    variable_21653 = _t65
    _t66 = bxor(variable_21615, 8339.0)
    variable_21654 = _t66
    variable_21655 = 198.0
    _t67 = add(169.0, 97.0)
    variable_21656 = _t67
    _t69 = lt(181.0, 167.0)
    _t68 = _t69
    if truthy(_t68):
        _t70 = 221.0
        variable_21655 = _t70
        _t68 = _t70
    _t71 = bxor(variable_21654, variable_21620)
    _t72 = sar(_t71, 24.0)
    _t73 = band(_t72, 255.0)
    _t74 = shl(24.0, _t73)
    _t75 = bxor(variable_21654, variable_21620)
    _t76 = sar(_t75, 8.0)
    _t77 = band(_t76, 255.0)
    _t78 = shl(16.0, _t77)
    _t79 = add(_t74, _t78)
    _t80 = bxor(variable_21654, variable_21620)
    _t81 = sar(_t80, 16.0)
    _t82 = band(_t81, 255.0)
    _t83 = shl(8.0, _t82)
    _t84 = add(_t79, _t83)
    _t85 = bxor(variable_21654, variable_21620)
    _t86 = sar(_t85, 0.0)
    _t87 = band(_t86, 255.0)
    _t88 = shl(0.0, _t87)
    _t89 = add(_t84, _t88)
    variable_21657 = _t89
    variable_21658 = 11.0
    variable_21659 = 136.0
    _t91 = le(11.0, variable_21658)
    _t90 = _t91
    if truthy(_t90):
        _t92 = 249.0
        variable_21658 = _t92
        _t90 = _t92
    _t94 = le(25.0, 33.0)
    _t93 = _t94
    if truthy(_t93):
        _t95 = 212.0
        variable_21659 = _t95
        _t93 = _t95
    variable_21660 = UNDEF
    variable_21661 = UNDEF
    variable_21662 = UNDEF
    _t96 = band(16699.0, variable_21657)
    _t97 = bnot(_t96)
    _t98 = band(_t97, 16699.0)
    _t99 = band(16699.0, variable_21657)
    _t100 = bnot(_t99)
    _t101 = band(_t100, variable_21657)
    _t102 = bor(_t98, _t101)
    variable_21663 = _t102
    variable_21664 = 242.0
    variable_21665 = UNDEF
    variable_21666 = UNDEF
    variable_21667 = UNDEF
    variable_21668 = UNDEF
    _t104 = le(12.0, variable_21664)
    _t103 = _t104
    if truthy(_t103):
        _t105 = 48.0
        variable_21664 = _t105
        _t103 = _t105
    variable_21669 = UNDEF
    variable_21670 = UNDEF
    variable_21671 = UNDEF
    variable_21672 = 145.0
    variable_21673 = 93.0
    _t106 = sub(199.0, 250.0)
    variable_21674 = _t106
    _t107 = lt(14.0, variable_21672)
    if truthy(_t107):
        _t108 = 236.0
        variable_21672 = _t108
    _t109 = add(150.0, 226.0)
    variable_21675 = _t109
    _t110 = lt(3.0, variable_21673)
    if truthy(_t110):
        _t111 = 43.0
        variable_21673 = _t111
    _t112 = bxor(variable_21663, 20490.0)
    variable_21676 = _t112
    variable_21677 = UNDEF
    variable_21678 = UNDEF
    variable_21679 = UNDEF
    return variable_21676
    return UNDEF


# ---- function_00757 (ejpSVPkUJ.js:74625) ----
def function_00757(variable_16917=UNDEF, variable_16918=UNDEF, variable_16919=UNDEF, variable_16920=UNDEF, variable_16921=UNDEF, variable_16922=UNDEF, *_extra):  # JS ignores extra args
    variable_16923 = UNDEF
    variable_16924 = UNDEF
    variable_16925 = UNDEF
    _t0 = R.w._47(R.state2_ptr, variable_16917, variable_16918, variable_16919, variable_16920, variable_16921, variable_16922)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 3.0)
    _t5 = ld(R.state2, 4.0)
    _t6 = ld(R.state2, 5.0)
    _t7 = function_00227(_t1, _t2, _t3, _t4, _t5, _t6)
    variable_16923 = _t7
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = ld(R.state2, 2.0)
    _t11 = ld(R.state2, 3.0)
    _t12 = ld(R.state2, 4.0)
    _t13 = function_00088(_t8, _t9, _t10, _t11, _t12)
    variable_16924 = _t13
    _t14 = bxor(variable_16923, variable_16924)
    _t15 = add(16.0, _t14)
    _t16 = mul(_t15, 16807.0)
    _t17 = add(_t16, 0.0)
    _t18 = mod(_t17, 2147483647.0)
    variable_16925 = _t18
    return variable_16925
    return UNDEF


# ---- function_00235 (ejpSVPkUJ.js:30985) ----
def function_00235(variable_12410=UNDEF, variable_12411=UNDEF, variable_12412=UNDEF, variable_12413=UNDEF, variable_12414=UNDEF, *_extra):  # JS ignores extra args
    variable_12415 = UNDEF
    variable_12416 = UNDEF
    variable_12417 = UNDEF
    _t0 = R.w._28(R.state2_ptr, variable_12410, variable_12411, variable_12412, variable_12413, variable_12414)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 3.0)
    _t5 = function_00145(_t1, _t2, _t3, _t4)
    variable_12415 = _t5
    _t6 = ld(R.state2, 4.0)
    _t7 = ld(R.state2, 0.0)
    _t8 = ld(R.state2, 1.0)
    _t9 = ld(R.state2, 2.0)
    _t10 = function_00145(_t6, _t7, _t8, _t9)
    variable_12416 = _t10
    _t11 = bxor(variable_12415, variable_12416)
    _t12 = add(254.0, _t11)
    _t13 = mul(75.0, _t12)
    _t14 = add(_t13, 74.0)
    _t15 = mod(_t14, 65537.0)
    variable_12417 = _t15
    return variable_12417
    return UNDEF


# ---- function_00841 (ejpSVPkUJ.js:90436) ----
def function_00841(variable_21107=UNDEF, variable_21108=UNDEF, *_extra):  # JS ignores extra args
    variable_21109 = UNDEF
    variable_21110 = UNDEF
    variable_21111 = UNDEF
    _t0 = R.w._51(R.state2_ptr, variable_21107, variable_21108)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 0.0)
    _t4 = ld(R.state2, 1.0)
    _t5 = ld(R.state2, 0.0)
    _t6 = function_00020(_t1, _t2, _t3, _t4, _t5)
    variable_21109 = _t6
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = function_00835(_t7, _t8)
    variable_21110 = _t9
    _t10 = bxor(variable_21109, variable_21110)
    _t11 = sar(_t10, 0.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(16.0, _t12)
    _t14 = bxor(variable_21109, variable_21110)
    _t15 = sar(_t14, 8.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = add(_t13, _t17)
    _t19 = bxor(variable_21109, variable_21110)
    _t20 = sar(_t19, 24.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(0.0, _t21)
    _t23 = add(_t18, _t22)
    _t24 = bxor(variable_21109, variable_21110)
    _t25 = sar(_t24, 16.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(8.0, _t26)
    _t28 = add(_t23, _t27)
    variable_21111 = _t28
    return variable_21111
    return UNDEF


# ---- function_00045 (ejpSVPkUJ.js:4968) ----
def function_00045(variable_07909=UNDEF, variable_07910=UNDEF, variable_07911=UNDEF, variable_07912=UNDEF, variable_07913=UNDEF, *_extra):  # JS ignores extra args
    variable_07914 = UNDEF
    variable_07915 = UNDEF
    variable_07916 = UNDEF
    variable_07917 = UNDEF
    variable_07918 = UNDEF
    variable_07919 = UNDEF
    variable_07920 = UNDEF
    variable_07921 = UNDEF
    variable_07922 = UNDEF
    variable_07923 = UNDEF
    _t0 = sar(variable_07909, 24.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(24.0, _t1)
    _t3 = sar(variable_07909, 16.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(32.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_07909, 8.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(16.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_07909, 32.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = add(_t10, _t13)
    variable_07914 = _t14
    _t15 = add(variable_07910, 3024.0)
    _t16 = mul(1103515245.0, _t15)
    _t17 = add(12345.0, _t16)
    _t18 = mod(_t17, 2147483648.0)
    variable_07915 = _t18
    _t19 = sar(variable_07911, 8.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(8.0, _t20)
    _t22 = sar(variable_07911, 32.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(32.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_07911, 16.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(24.0, _t27)
    _t29 = add(_t25, _t28)
    _t30 = sar(variable_07911, 24.0)
    _t31 = band(_t30, 255.0)
    _t32 = shl(16.0, _t31)
    _t33 = add(_t29, _t32)
    variable_07916 = _t33
    _t34 = add(variable_07912, 41324.0)
    _t35 = mul(_t34, 22695477.0)
    _t36 = add(1.0, _t35)
    _t37 = mod(_t36, 4294967296.0)
    variable_07917 = _t37
    _t38 = bor(19607.0, variable_07913)
    _t39 = band(variable_07913, 19607.0)
    _t40 = bnot(_t39)
    _t41 = band(_t38, _t40)
    variable_07918 = _t41
    _t42 = function_00078(variable_07914, variable_07915)
    variable_07919 = _t42
    _t43 = function_00079(variable_07916, variable_07917, variable_07918, variable_07914, variable_07915)
    variable_07920 = _t43
    _t44 = function_00053(variable_07916, variable_07917, variable_07918, variable_07914, variable_07915, variable_07916)
    variable_07921 = _t44
    _t45 = band(49323.0, variable_07919)
    _t46 = bnot(_t45)
    _t47 = band(_t46, 49323.0)
    _t48 = band(49323.0, variable_07919)
    _t49 = bnot(_t48)
    _t50 = band(_t49, variable_07919)
    _t51 = bor(_t47, _t50)
    variable_07922 = _t51
    _t52 = band(variable_07922, 46567.0)
    _t53 = bnot(_t52)
    _t54 = bor(46567.0, variable_07922)
    _t55 = band(_t53, _t54)
    variable_07923 = _t55
    return variable_07923
    return UNDEF


# ---- function_00046 (ejpSVPkUJ.js:4982) ----
def function_00046(variable_07924=UNDEF, variable_07925=UNDEF, *_extra):  # JS ignores extra args
    variable_07926 = UNDEF
    variable_07927 = UNDEF
    variable_07928 = UNDEF
    variable_07929 = UNDEF
    variable_07930 = UNDEF
    variable_07931 = UNDEF
    variable_07932 = UNDEF
    _t0 = add(variable_07924, 49468.0)
    _t1 = mul(_t0, 1103515245.0)
    _t2 = add(_t1, 12345.0)
    _t3 = mod(_t2, 2147483648.0)
    variable_07926 = _t3
    _t4 = add(variable_07925, 30513.0)
    _t5 = mul(214013.0, _t4)
    _t6 = add(_t5, 2531011.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_07927 = _t7
    _t8 = function_00072(variable_07926, variable_07927, variable_07926)
    variable_07928 = _t8
    _t9 = function_00042(variable_07927, variable_07926, variable_07927, variable_07926, variable_07927)
    variable_07929 = _t9
    _t10 = function_00063(variable_07926, variable_07927, variable_07926, variable_07927)
    variable_07930 = _t10
    _t11 = bor(17943.0, variable_07928)
    _t12 = band(variable_07928, 17943.0)
    _t13 = bnot(_t12)
    _t14 = band(_t11, _t13)
    variable_07931 = _t14
    _t15 = bxor(21791.0, variable_07931)
    variable_07932 = _t15
    return variable_07932
    return UNDEF


# ---- function_00064 (ejpSVPkUJ.js:5219) ----
def function_00064(variable_08168=UNDEF, variable_08169=UNDEF, variable_08170=UNDEF, variable_08171=UNDEF, *_extra):  # JS ignores extra args
    variable_08172 = UNDEF
    variable_08173 = UNDEF
    variable_08174 = UNDEF
    variable_08175 = UNDEF
    variable_08176 = UNDEF
    variable_08177 = UNDEF
    variable_08178 = UNDEF
    variable_08179 = UNDEF
    variable_08180 = UNDEF
    _t0 = bor(variable_08168, 15432.0)
    _t1 = band(variable_08168, 15432.0)
    _t2 = bnot(_t1)
    _t3 = band(_t0, _t2)
    variable_08172 = _t3
    _t4 = bxor(12315.0, variable_08169)
    variable_08173 = _t4
    _t5 = bxor(variable_08170, 38714.0)
    variable_08174 = _t5
    _t6 = bxor(58084.0, variable_08171)
    variable_08175 = _t6
    _t7 = function_00047(variable_08172, variable_08173, variable_08174, variable_08175, variable_08172, variable_08173)
    variable_08176 = _t7
    _t8 = function_00052(variable_08174, variable_08175, variable_08172, variable_08173)
    variable_08177 = _t8
    _t9 = function_00058(variable_08174, variable_08175, variable_08172, variable_08173, variable_08174, variable_08175)
    variable_08178 = _t9
    _t10 = band(41134.0, variable_08176)
    _t11 = bnot(_t10)
    _t12 = band(_t11, variable_08176)
    _t13 = band(variable_08176, 41134.0)
    _t14 = bnot(_t13)
    _t15 = band(_t14, 41134.0)
    _t16 = bor(_t12, _t15)
    variable_08179 = _t16
    _t17 = bxor(variable_08179, variable_08178)
    _t18 = add(34681.0, _t17)
    _t19 = mul(_t18, 214013.0)
    _t20 = add(_t19, 2531011.0)
    _t21 = mod(_t20, 4294967296.0)
    variable_08180 = _t21
    return variable_08180
    return UNDEF


# ---- function_00042 (ejpSVPkUJ.js:4936) ----
def function_00042(variable_07878=UNDEF, variable_07879=UNDEF, variable_07880=UNDEF, variable_07881=UNDEF, variable_07882=UNDEF, *_extra):  # JS ignores extra args
    variable_07883 = UNDEF
    variable_07884 = UNDEF
    variable_07885 = UNDEF
    variable_07886 = UNDEF
    variable_07887 = UNDEF
    variable_07888 = UNDEF
    variable_07889 = UNDEF
    variable_07890 = UNDEF
    variable_07891 = UNDEF
    variable_07892 = UNDEF
    _t0 = add(variable_07878, 64762.0)
    _t1 = mul(2147483629.0, _t0)
    _t2 = add(2147483587.0, _t1)
    _t3 = mod(_t2, 2147483647.0)
    variable_07883 = _t3
    _t4 = add(18197.0, variable_07879)
    _t5 = mul(214013.0, _t4)
    _t6 = add(_t5, 2531011.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_07884 = _t7
    _t8 = add(22845.0, variable_07880)
    _t9 = mul(_t8, 214013.0)
    _t10 = add(2531011.0, _t9)
    _t11 = mod(_t10, 4294967296.0)
    variable_07885 = _t11
    _t12 = sar(variable_07881, 16.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(32.0, _t13)
    _t15 = sar(variable_07881, 8.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(16.0, _t16)
    _t18 = add(_t14, _t17)
    _t19 = sar(variable_07881, 32.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(8.0, _t20)
    _t22 = add(_t18, _t21)
    _t23 = sar(variable_07881, 24.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(24.0, _t24)
    _t26 = add(_t22, _t25)
    variable_07886 = _t26
    _t27 = band(variable_07882, 11999.0)
    _t28 = bnot(_t27)
    _t29 = band(_t28, variable_07882)
    _t30 = band(variable_07882, 11999.0)
    _t31 = bnot(_t30)
    _t32 = band(_t31, 11999.0)
    _t33 = bor(_t29, _t32)
    variable_07887 = _t33
    _t34 = function_00058(variable_07883, variable_07884, variable_07885, variable_07886, variable_07887, variable_07883)
    variable_07888 = _t34
    _t35 = function_00053(variable_07884, variable_07885, variable_07886, variable_07887, variable_07883, variable_07884)
    variable_07889 = _t35
    _t36 = function_00063(variable_07885, variable_07886, variable_07887, variable_07883)
    variable_07890 = _t36
    _t37 = bxor(variable_07888, variable_07889)
    _t38 = sar(_t37, 24.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(8.0, _t39)
    _t41 = bxor(variable_07888, variable_07889)
    _t42 = sar(_t41, 16.0)
    _t43 = band(_t42, 255.0)
    _t44 = shl(16.0, _t43)
    _t45 = add(_t40, _t44)
    _t46 = bxor(variable_07888, variable_07889)
    _t47 = sar(_t46, 8.0)
    _t48 = band(_t47, 255.0)
    _t49 = shl(24.0, _t48)
    _t50 = add(_t45, _t49)
    _t51 = bxor(variable_07888, variable_07889)
    _t52 = sar(_t51, 32.0)
    _t53 = band(_t52, 255.0)
    _t54 = shl(32.0, _t53)
    _t55 = add(_t50, _t54)
    variable_07891 = _t55
    _t56 = bxor(variable_07891, 35444.0)
    variable_07892 = _t56
    return variable_07892
    return UNDEF


# ---- function_00049 (ejpSVPkUJ.js:5022) ----
def function_00049(variable_07965=UNDEF, variable_07966=UNDEF, variable_07967=UNDEF, variable_07968=UNDEF, *_extra):  # JS ignores extra args
    variable_07969 = UNDEF
    variable_07970 = UNDEF
    variable_07971 = UNDEF
    variable_07972 = UNDEF
    variable_07973 = UNDEF
    variable_07974 = UNDEF
    variable_07975 = UNDEF
    variable_07976 = UNDEF
    variable_07977 = UNDEF
    _t0 = band(59259.0, variable_07965)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_07965)
    _t3 = band(variable_07965, 59259.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 59259.0)
    _t6 = bor(_t2, _t5)
    variable_07969 = _t6
    _t7 = band(variable_07966, 56097.0)
    _t8 = bnot(_t7)
    _t9 = band(_t8, variable_07966)
    _t10 = band(variable_07966, 56097.0)
    _t11 = bnot(_t10)
    _t12 = band(_t11, 56097.0)
    _t13 = bor(_t9, _t12)
    variable_07970 = _t13
    _t14 = add(43315.0, variable_07967)
    _t15 = mul(1664525.0, _t14)
    _t16 = add(_t15, 1013904223.0)
    _t17 = mod(_t16, 4294967296.0)
    variable_07971 = _t17
    _t18 = sar(variable_07968, 24.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(8.0, _t19)
    _t21 = sar(variable_07968, 32.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(32.0, _t22)
    _t24 = add(_t20, _t23)
    _t25 = sar(variable_07968, 8.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(24.0, _t26)
    _t28 = add(_t24, _t27)
    _t29 = sar(variable_07968, 16.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = add(_t28, _t31)
    variable_07972 = _t32
    _t33 = function_00054(variable_07969, variable_07970, variable_07971, variable_07972, variable_07969, variable_07970)
    variable_07973 = _t33
    _t34 = function_00075(variable_07971, variable_07972, variable_07969, variable_07970, variable_07971)
    variable_07974 = _t34
    _t35 = function_00067(variable_07972, variable_07969, variable_07970, variable_07971, variable_07972, variable_07969)
    variable_07975 = _t35
    _t36 = bxor(variable_07973, variable_07974)
    _t37 = add(_t36, 26191.0)
    _t38 = mul(1664525.0, _t37)
    _t39 = add(1013904223.0, _t38)
    _t40 = mod(_t39, 4294967296.0)
    variable_07976 = _t40
    _t41 = bor(variable_07976, 38630.0)
    _t42 = band(38630.0, variable_07976)
    _t43 = bnot(_t42)
    _t44 = band(_t41, _t43)
    variable_07977 = _t44
    return variable_07977
    return UNDEF


# ---- function_00059 (ejpSVPkUJ.js:5156) ----
def function_00059(variable_08105=UNDEF, variable_08106=UNDEF, variable_08107=UNDEF, variable_08108=UNDEF, *_extra):  # JS ignores extra args
    variable_08109 = UNDEF
    variable_08110 = UNDEF
    variable_08111 = UNDEF
    variable_08112 = UNDEF
    variable_08113 = UNDEF
    variable_08114 = UNDEF
    variable_08115 = UNDEF
    variable_08116 = UNDEF
    variable_08117 = UNDEF
    _t0 = add(variable_08105, 34282.0)
    _t1 = mod(_t0, 65336.0)
    variable_08109 = _t1
    _t2 = band(variable_08106, 45181.0)
    _t3 = bnot(_t2)
    _t4 = band(_t3, 45181.0)
    _t5 = band(45181.0, variable_08106)
    _t6 = bnot(_t5)
    _t7 = band(_t6, variable_08106)
    _t8 = bor(_t4, _t7)
    variable_08110 = _t8
    _t9 = sar(variable_08107, 8.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(16.0, _t10)
    _t12 = sar(variable_08107, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(32.0, _t13)
    _t15 = add(_t11, _t14)
    _t16 = sar(variable_08107, 32.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(8.0, _t17)
    _t19 = add(_t15, _t18)
    _t20 = sar(variable_08107, 16.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(24.0, _t21)
    _t23 = add(_t19, _t22)
    variable_08111 = _t23
    _t24 = band(variable_08108, 25475.0)
    _t25 = bnot(_t24)
    _t26 = band(_t25, 25475.0)
    _t27 = band(25475.0, variable_08108)
    _t28 = bnot(_t27)
    _t29 = band(_t28, variable_08108)
    _t30 = bor(_t26, _t29)
    variable_08112 = _t30
    _t31 = function_00057(variable_08109, variable_08110)
    variable_08113 = _t31
    _t32 = function_00079(variable_08111, variable_08112, variable_08109, variable_08110, variable_08111)
    variable_08114 = _t32
    _t33 = function_00080(variable_08112, variable_08109)
    variable_08115 = _t33
    _t34 = bxor(variable_08113, variable_08114)
    _t35 = add(58498.0, _t34)
    _t36 = mod(_t35, 65531.0)
    variable_08116 = _t36
    _t37 = band(variable_08116, 37009.0)
    _t38 = bnot(_t37)
    _t39 = band(_t38, 37009.0)
    _t40 = band(37009.0, variable_08116)
    _t41 = bnot(_t40)
    _t42 = band(_t41, variable_08116)
    _t43 = bor(_t39, _t42)
    variable_08117 = _t43
    return variable_08117
    return UNDEF


# ---- function_00061 (ejpSVPkUJ.js:5183) ----
def function_00061(variable_08133=UNDEF, variable_08134=UNDEF, variable_08135=UNDEF, variable_08136=UNDEF, *_extra):  # JS ignores extra args
    variable_08137 = UNDEF
    variable_08138 = UNDEF
    variable_08139 = UNDEF
    variable_08140 = UNDEF
    variable_08141 = UNDEF
    variable_08142 = UNDEF
    variable_08143 = UNDEF
    variable_08144 = UNDEF
    variable_08145 = UNDEF
    _t0 = bor(57611.0, variable_08133)
    _t1 = band(variable_08133, 57611.0)
    _t2 = bnot(_t1)
    _t3 = band(_t0, _t2)
    variable_08137 = _t3
    _t4 = add(variable_08134, 56889.0)
    _t5 = mul(_t4, 1664525.0)
    _t6 = add(_t5, 1013904223.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_08138 = _t7
    _t8 = bxor(variable_08135, 62842.0)
    variable_08139 = _t8
    _t9 = band(variable_08136, 1179.0)
    _t10 = bnot(_t9)
    _t11 = band(_t10, variable_08136)
    _t12 = band(variable_08136, 1179.0)
    _t13 = bnot(_t12)
    _t14 = band(_t13, 1179.0)
    _t15 = bor(_t11, _t14)
    variable_08140 = _t15
    _t16 = function_00063(variable_08137, variable_08138, variable_08139, variable_08140)
    variable_08141 = _t16
    _t17 = function_00052(variable_08137, variable_08138, variable_08139, variable_08140)
    variable_08142 = _t17
    _t18 = function_00049(variable_08137, variable_08138, variable_08139, variable_08140)
    variable_08143 = _t18
    _t19 = bxor(variable_08141, variable_08142)
    _t20 = sar(_t19, 24.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(24.0, _t21)
    _t23 = bxor(variable_08141, variable_08142)
    _t24 = sar(_t23, 16.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(8.0, _t25)
    _t27 = add(_t22, _t26)
    _t28 = bxor(variable_08141, variable_08142)
    _t29 = sar(_t28, 32.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = add(_t27, _t31)
    _t33 = bxor(variable_08141, variable_08142)
    _t34 = sar(_t33, 8.0)
    _t35 = band(_t34, 255.0)
    _t36 = shl(32.0, _t35)
    _t37 = add(_t32, _t36)
    variable_08144 = _t37
    _t38 = band(63304.0, variable_08144)
    _t39 = bnot(_t38)
    _t40 = bor(variable_08144, 63304.0)
    _t41 = band(_t39, _t40)
    variable_08145 = _t41
    return variable_08145
    return UNDEF


# ---- function_00862 (ejpSVPkUJ.js:96561) ----
def function_00862(variable_21757=UNDEF, variable_21758=UNDEF, *_extra):  # JS ignores extra args
    variable_21759 = UNDEF
    variable_21760 = UNDEF
    variable_21761 = UNDEF
    variable_21762 = UNDEF
    variable_21763 = UNDEF
    variable_21764 = UNDEF
    variable_21765 = UNDEF
    variable_21766 = UNDEF
    variable_21767 = UNDEF
    variable_21768 = UNDEF
    variable_21769 = UNDEF
    variable_21770 = UNDEF
    variable_21771 = UNDEF
    variable_21772 = UNDEF
    variable_21773 = UNDEF
    variable_21774 = UNDEF
    variable_21775 = UNDEF
    variable_21776 = UNDEF
    variable_21777 = UNDEF
    variable_21778 = UNDEF
    variable_21779 = UNDEF
    variable_21780 = UNDEF
    variable_21781 = UNDEF
    variable_21782 = UNDEF
    variable_21783 = UNDEF
    variable_21784 = UNDEF
    variable_21785 = UNDEF
    variable_21786 = UNDEF
    variable_21787 = UNDEF
    variable_21788 = UNDEF
    variable_21789 = UNDEF
    variable_21790 = UNDEF
    variable_21791 = UNDEF
    variable_21792 = UNDEF
    variable_21793 = UNDEF
    variable_21794 = UNDEF
    variable_21795 = UNDEF
    variable_21796 = UNDEF
    variable_21797 = UNDEF
    variable_21798 = UNDEF
    variable_21799 = UNDEF
    variable_21800 = UNDEF
    variable_21801 = UNDEF
    variable_21802 = UNDEF
    variable_21803 = UNDEF
    _t0 = sub(167.0, 117.0)
    variable_21759 = _t0
    _t1 = band(variable_21757, 20456.0)
    _t2 = bnot(_t1)
    _t3 = band(_t2, 20456.0)
    _t4 = band(20456.0, variable_21757)
    _t5 = bnot(_t4)
    _t6 = band(_t5, variable_21757)
    _t7 = bor(_t3, _t6)
    variable_21760 = _t7
    variable_21761 = UNDEF
    variable_21762 = UNDEF
    variable_21763 = UNDEF
    variable_21764 = UNDEF
    variable_21765 = 200.0
    variable_21766 = 179.0
    _t8 = lt(6.0, variable_21766)
    if truthy(_t8):
        _t9 = 131.0
        variable_21766 = _t9
    variable_21767 = UNDEF
    variable_21768 = UNDEF
    variable_21769 = UNDEF
    variable_21770 = UNDEF
    variable_21771 = 1.0
    _t10 = math_floor(UNDEF)
    variable_21772 = _t10
    _t11 = lt(214.0, variable_21771)
    if truthy(_t11):
        _t12 = 187.0
        variable_21765 = _t12
    variable_21773 = UNDEF
    variable_21774 = UNDEF
    variable_21775 = 96.0
    _t14 = le(150.0, 43.0)
    _t13 = _t14
    if truthy(_t13):
        _t15 = 151.0
        variable_21775 = _t15
        _t13 = _t15
    variable_21776 = 146.0
    _t16 = lt(13.0, variable_21776)
    if truthy(_t16):
        _t17 = 75.0
        variable_21776 = _t17
    variable_21777 = UNDEF
    variable_21778 = 33.0
    variable_21779 = UNDEF
    variable_21780 = UNDEF
    variable_21781 = UNDEF
    _t19 = leq(8.0, variable_21778)
    _t18 = _t19
    if truthy(_t18):
        _t20 = 154.0
        variable_21778 = _t20
        _t18 = _t20
    variable_21782 = 32.0
    _t21 = seq(8.0, variable_21782)
    if truthy(_t21):
        _t22 = 93.0
        variable_21782 = _t22
    variable_21783 = 253.0
    _t23 = le(5.0, variable_21783)
    if truthy(_t23):
        _t24 = 186.0
        variable_21783 = _t24
    variable_21784 = 217.0
    variable_21785 = 242.0
    variable_21786 = 250.0
    _t25 = leq(11.0, variable_21785)
    if truthy(_t25):
        _t26 = 98.0
        variable_21785 = _t26
    _t28 = leq(176.0, 61.0)
    _t27 = _t28
    if truthy(_t27):
        _t29 = 210.0
        variable_21786 = _t29
        _t27 = _t29
    variable_21787 = 9.0
    _t30 = sub(56.0, 69.0)
    variable_21788 = _t30
    variable_21789 = 71.0
    _t31 = le(171.0, variable_21787)
    if truthy(_t31):
        _t32 = 185.0
        variable_21789 = _t32
    variable_21790 = 76.0
    _t33 = seq(181.0, 37.0)
    if truthy(_t33):
        _t34 = 96.0
        variable_21790 = _t34
    variable_21791 = 5.0
    _t35 = bxor(5631.0, variable_21758)
    variable_21792 = _t35
    _t36 = function_00172(variable_21760, variable_21792)
    variable_21793 = _t36
    _t37 = function_00172(variable_21760, variable_21792)
    variable_21794 = _t37
    variable_21795 = UNDEF
    _t38 = JSObj()
    variable_21796 = _t38
    _t39 = bxor(variable_21793, variable_21794)
    _t40 = add(_t39, 30652.0)
    _t41 = mod(_t40, 65457.0)
    variable_21797 = _t41
    variable_21798 = 199.0
    _t42 = leq(variable_21798, 11.0)
    if truthy(_t42):
        _t43 = 172.0
        variable_21798 = _t43
    variable_21799 = 223.0
    _t45 = le(41.0, 163.0)
    _t44 = _t45
    if truthy(_t44):
        _t46 = 252.0
        variable_21799 = _t46
        _t44 = _t46
    variable_21800 = UNDEF
    variable_21801 = UNDEF
    variable_21802 = 9.0
    variable_21803 = 95.0
    _t47 = le(8.0, variable_21802)
    if truthy(_t47):
        _t48 = 254.0
        variable_21802 = _t48
    _t50 = leq(24.0, 239.0)
    _t49 = _t50
    if truthy(_t49):
        _t51 = 31.0
        variable_21803 = _t51
        _t49 = _t51
    return variable_21797
    return UNDEF


# ---- function_00172 (ejpSVPkUJ.js:12990) ----
def function_00172(variable_11157=UNDEF, variable_11158=UNDEF, *_extra):  # JS ignores extra args
    variable_11159 = UNDEF
    variable_11160 = UNDEF
    variable_11161 = UNDEF
    variable_11162 = UNDEF
    variable_11163 = UNDEF
    variable_11164 = UNDEF
    variable_11165 = UNDEF
    variable_11166 = UNDEF
    variable_11167 = UNDEF
    variable_11168 = UNDEF
    variable_11169 = UNDEF
    variable_11170 = UNDEF
    variable_11171 = UNDEF
    variable_11172 = UNDEF
    variable_11173 = UNDEF
    variable_11174 = UNDEF
    variable_11175 = UNDEF
    variable_11176 = UNDEF
    variable_11177 = UNDEF
    variable_11178 = UNDEF
    variable_11179 = UNDEF
    variable_11180 = UNDEF
    variable_11181 = UNDEF
    variable_11182 = UNDEF
    variable_11183 = UNDEF
    variable_11184 = UNDEF
    variable_11159 = 52.0
    _t0 = sar(variable_11157, 16.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(0.0, _t1)
    _t3 = sar(variable_11157, 8.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(8.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_11157, 0.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(16.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_11157, 24.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(24.0, _t12)
    _t14 = add(_t10, _t13)
    variable_11160 = _t14
    _t15 = sub(155.0, 118.0)
    variable_11161 = _t15
    _t16 = math_floor(UNDEF)
    variable_11162 = _t16
    variable_11163 = 158.0
    _t18 = lt(5.0, variable_11163)
    _t17 = _t18
    if truthy(_t17):
        _t19 = 185.0
        variable_11163 = _t19
        _t17 = _t19
    variable_11164 = UNDEF
    variable_11165 = UNDEF
    variable_11166 = UNDEF
    variable_11167 = UNDEF
    variable_11168 = 108.0
    variable_11169 = 186.0
    _t20 = leq(12.0, variable_11168)
    if truthy(_t20):
        _t21 = 46.0
        variable_11168 = _t21
    _t23 = leq(variable_11169, 2.0)
    _t22 = _t23
    if truthy(_t22):
        _t24 = 195.0
        variable_11169 = _t24
        _t22 = _t24
    variable_11170 = UNDEF
    variable_11171 = UNDEF
    variable_11172 = 139.0
    variable_11173 = 145.0
    _t25 = add(11.0, 13.0)
    _t26 = shl(_t25, 13.0)
    variable_11174 = _t26
    _t27 = add(36.0, 146.0)
    _t28 = shl(_t27, 11.0)
    variable_11175 = _t28
    _t29 = lt(79.0, 86.0)
    if truthy(_t29):
        _t30 = 131.0
        variable_11172 = _t30
    _t31 = JSObj()
    variable_11176 = _t31
    _t32 = add(199.0, 11.0)
    _t33 = shl(_t32, 10.0)
    variable_11177 = _t33
    variable_11178 = 166.0
    _t34 = sar(variable_11158, 24.0)
    _t35 = band(_t34, 255.0)
    _t36 = shl(24.0, _t35)
    _t37 = sar(variable_11158, 16.0)
    _t38 = band(_t37, 255.0)
    _t39 = shl(8.0, _t38)
    _t40 = add(_t36, _t39)
    _t41 = sar(variable_11158, 8.0)
    _t42 = band(_t41, 255.0)
    _t43 = shl(0.0, _t42)
    _t44 = add(_t40, _t43)
    _t45 = sar(variable_11158, 0.0)
    _t46 = band(_t45, 255.0)
    _t47 = shl(16.0, _t46)
    _t48 = add(_t44, _t47)
    variable_11179 = _t48
    _t49 = neg(25.0)
    variable_11180 = _t49
    _t50 = function_00857(variable_11160, variable_11179, variable_11160, variable_11179, variable_11160)
    variable_11181 = _t50
    _t51 = function_00857(variable_11179, variable_11160, variable_11179, variable_11160, variable_11179)
    variable_11182 = _t51
    _t52 = bxor(variable_11181, variable_11182)
    _t53 = sar(_t52, 0.0)
    _t54 = band(_t53, 255.0)
    _t55 = shl(8.0, _t54)
    _t56 = bxor(variable_11181, variable_11182)
    _t57 = sar(_t56, 8.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(0.0, _t58)
    _t60 = add(_t55, _t59)
    _t61 = bxor(variable_11181, variable_11182)
    _t62 = sar(_t61, 16.0)
    _t63 = band(_t62, 255.0)
    _t64 = shl(24.0, _t63)
    _t65 = add(_t60, _t64)
    _t66 = bxor(variable_11181, variable_11182)
    _t67 = sar(_t66, 24.0)
    _t68 = band(_t67, 255.0)
    _t69 = shl(16.0, _t68)
    _t70 = add(_t65, _t69)
    variable_11183 = _t70
    _t71 = add(33.0, 28.0)
    variable_11184 = _t71
    return variable_11183
    return UNDEF


# ---- function_00028 (ejpSVPkUJ.js:3420) ----
def function_00028(variable_07317=UNDEF, variable_07318=UNDEF, variable_07319=UNDEF, *_extra):  # JS ignores extra args
    variable_07320 = UNDEF
    variable_07321 = UNDEF
    variable_07322 = UNDEF
    variable_07323 = UNDEF
    variable_07324 = UNDEF
    variable_07325 = UNDEF
    variable_07326 = UNDEF
    variable_07327 = UNDEF
    variable_07328 = UNDEF
    variable_07329 = UNDEF
    variable_07330 = UNDEF
    variable_07331 = UNDEF
    variable_07332 = UNDEF
    variable_07333 = UNDEF
    variable_07334 = UNDEF
    variable_07335 = UNDEF
    variable_07336 = UNDEF
    variable_07337 = UNDEF
    variable_07338 = UNDEF
    variable_07339 = UNDEF
    variable_07340 = UNDEF
    variable_07341 = UNDEF
    variable_07342 = UNDEF
    variable_07343 = UNDEF
    variable_07344 = UNDEF
    variable_07345 = UNDEF
    variable_07346 = UNDEF
    variable_07347 = UNDEF
    variable_07348 = UNDEF
    variable_07349 = UNDEF
    variable_07350 = UNDEF
    variable_07351 = UNDEF
    variable_07352 = UNDEF
    variable_07353 = UNDEF
    variable_07354 = UNDEF
    variable_07355 = UNDEF
    variable_07356 = UNDEF
    variable_07357 = UNDEF
    variable_07358 = UNDEF
    variable_07359 = UNDEF
    variable_07360 = UNDEF
    variable_07361 = UNDEF
    variable_07362 = UNDEF
    variable_07363 = UNDEF
    variable_07364 = UNDEF
    variable_07365 = UNDEF
    variable_07366 = UNDEF
    variable_07367 = UNDEF
    variable_07368 = UNDEF
    variable_07369 = UNDEF
    variable_07370 = UNDEF
    variable_07371 = UNDEF
    variable_07372 = UNDEF
    variable_07373 = UNDEF
    variable_07374 = UNDEF
    variable_07375 = UNDEF
    variable_07376 = UNDEF
    variable_07377 = UNDEF
    _t0 = sar(variable_07317, 0.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(16.0, _t1)
    _t3 = sar(variable_07317, 16.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(0.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_07317, 24.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(8.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_07317, 8.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(24.0, _t12)
    _t14 = add(_t10, _t13)
    variable_07320 = _t14
    _t15 = bxor(variable_07318, 9931.0)
    variable_07321 = _t15
    _t16 = add(231.0, 71.0)
    _t17 = shl(_t16, 14.0)
    variable_07322 = _t17
    _t18 = band(variable_07319, 26559.0)
    _t19 = bnot(_t18)
    _t20 = band(_t19, variable_07319)
    _t21 = band(variable_07319, 26559.0)
    _t22 = bnot(_t21)
    _t23 = band(_t22, 26559.0)
    _t24 = bor(_t20, _t23)
    variable_07323 = _t24
    _t25 = function_00812(variable_07320, variable_07321, variable_07323, variable_07320, variable_07321)
    variable_07324 = _t25
    _t26 = math_floor(UNDEF)
    variable_07325 = _t26
    variable_07326 = 11.0
    variable_07327 = UNDEF
    variable_07328 = UNDEF
    variable_07329 = UNDEF
    _t27 = add(176.0, 200.0)
    variable_07330 = _t27
    variable_07331 = 91.0
    variable_07332 = UNDEF
    variable_07333 = UNDEF
    _t28 = leq(variable_07331, 1.0)
    if truthy(_t28):
        _t29 = 125.0
        variable_07331 = _t29
    _t31 = le(227.0, 186.0)
    _t30 = _t31
    if truthy(_t30):
        _t32 = 246.0
        variable_07326 = _t32
        _t30 = _t32
    variable_07334 = 25.0
    _t34 = le(118.0, 46.0)
    _t33 = _t34
    if truthy(_t33):
        _t35 = 173.0
        variable_07334 = _t35
        _t33 = _t35
    variable_07335 = 136.0
    variable_07336 = 154.0
    _t37 = le(10.0, variable_07336)
    _t36 = _t37
    if truthy(_t36):
        _t38 = 244.0
        variable_07336 = _t38
        _t36 = _t38
    _t39 = leq(24.0, 62.0)
    if truthy(_t39):
        _t40 = 224.0
        variable_07335 = _t40
    variable_07337 = UNDEF
    variable_07338 = UNDEF
    _t41 = function_00214(variable_07323, variable_07320, variable_07321, variable_07323, variable_07320)
    variable_07339 = _t41
    variable_07340 = 49.0
    variable_07341 = 23.0
    variable_07342 = 11.0
    variable_07343 = 187.0
    _t42 = le(14.0, variable_07342)
    if truthy(_t42):
        _t43 = 34.0
        variable_07342 = _t43
    _t44 = lt(65.0, 77.0)
    if truthy(_t44):
        _t45 = 15.0
        variable_07343 = _t45
    _t46 = shl(329.0, 11.0)
    variable_07344 = _t46
    _t47 = JSObj()
    variable_07345 = _t47
    _t49 = seq(180.0, 224.0)
    _t48 = _t49
    if truthy(_t48):
        _t50 = 11.0
        variable_07341 = _t50
        _t48 = _t50
    variable_07346 = 170.0
    _t51 = lt(5.0, variable_07346)
    if truthy(_t51):
        _t52 = 84.0
        variable_07346 = _t52
    _t53 = bxor(variable_07324, variable_07339)
    _t54 = add(_t53, 21537.0)
    _t55 = mul(_t54, 214013.0)
    _t56 = add(_t55, 2531011.0)
    _t57 = mod(_t56, 4294967296.0)
    variable_07347 = _t57
    variable_07348 = 102.0
    _t58 = JSObj()
    variable_07349 = _t58
    variable_07350 = UNDEF
    variable_07351 = 131.0
    variable_07352 = UNDEF
    variable_07353 = UNDEF
    variable_07354 = UNDEF
    variable_07355 = UNDEF
    _t60 = leq(4.0, variable_07351)
    _t59 = _t60
    if truthy(_t59):
        _t61 = 193.0
        variable_07351 = _t61
        _t59 = _t61
    _t62 = JSObj()
    variable_07356 = _t62
    variable_07357 = UNDEF
    variable_07358 = UNDEF
    variable_07359 = UNDEF
    _t63 = leq(76.0, 29.0)
    if truthy(_t63):
        _t64 = 175.0
        variable_07348 = _t64
    variable_07360 = 182.0
    variable_07361 = 119.0
    _t65 = mul(44.0, 144.0)
    variable_07362 = _t65
    variable_07363 = 125.0
    _t67 = lt(3.0, variable_07360)
    _t66 = _t67
    if truthy(_t66):
        _t68 = 25.0
        variable_07360 = _t68
        _t66 = _t68
    _t69 = math_floor(UNDEF)
    variable_07364 = _t69
    _t71 = seq(231.0, 176.0)
    _t70 = _t71
    if truthy(_t70):
        _t72 = 168.0
        variable_07363 = _t72
        _t70 = _t72
    _t73 = add(245.0, 23.0)
    _t74 = shl(_t73, 12.0)
    variable_07365 = _t74
    _t75 = le(14.0, variable_07361)
    if truthy(_t75):
        _t76 = 27.0
        variable_07361 = _t76
    variable_07366 = UNDEF
    variable_07367 = UNDEF
    variable_07368 = UNDEF
    variable_07369 = UNDEF
    variable_07370 = UNDEF
    variable_07371 = UNDEF
    _t77 = math_floor(UNDEF)
    variable_07372 = _t77
    variable_07373 = UNDEF
    variable_07374 = UNDEF
    variable_07375 = UNDEF
    variable_07376 = 206.0
    _t78 = leq(182.0, 168.0)
    if truthy(_t78):
        _t79 = 148.0
        variable_07376 = _t79
    variable_07377 = 56.0
    return variable_07347
    return UNDEF


# ---- function_00085 (ejpSVPkUJ.js:5962) ----
def function_00085(variable_08601=UNDEF, variable_08602=UNDEF, *_extra):  # JS ignores extra args
    variable_08603 = UNDEF
    variable_08604 = UNDEF
    variable_08605 = UNDEF
    variable_08606 = UNDEF
    variable_08607 = UNDEF
    variable_08608 = UNDEF
    variable_08609 = UNDEF
    variable_08610 = UNDEF
    variable_08611 = UNDEF
    variable_08612 = UNDEF
    variable_08613 = UNDEF
    variable_08614 = UNDEF
    variable_08615 = UNDEF
    variable_08616 = UNDEF
    variable_08617 = UNDEF
    variable_08618 = UNDEF
    variable_08619 = UNDEF
    variable_08620 = UNDEF
    variable_08621 = UNDEF
    variable_08622 = UNDEF
    variable_08623 = UNDEF
    variable_08624 = UNDEF
    variable_08625 = UNDEF
    variable_08626 = UNDEF
    variable_08627 = UNDEF
    variable_08628 = UNDEF
    variable_08629 = UNDEF
    variable_08630 = UNDEF
    variable_08631 = UNDEF
    variable_08632 = UNDEF
    variable_08633 = UNDEF
    variable_08634 = UNDEF
    variable_08635 = UNDEF
    variable_08636 = UNDEF
    variable_08637 = UNDEF
    variable_08638 = UNDEF
    variable_08639 = UNDEF
    variable_08640 = UNDEF
    variable_08641 = UNDEF
    variable_08642 = UNDEF
    variable_08643 = UNDEF
    variable_08644 = UNDEF
    variable_08645 = UNDEF
    variable_08646 = UNDEF
    variable_08647 = UNDEF
    variable_08648 = UNDEF
    variable_08649 = UNDEF
    variable_08650 = UNDEF
    variable_08651 = UNDEF
    variable_08652 = UNDEF
    variable_08653 = UNDEF
    variable_08654 = UNDEF
    variable_08655 = UNDEF
    variable_08656 = UNDEF
    variable_08657 = UNDEF
    variable_08658 = UNDEF
    variable_08659 = UNDEF
    variable_08660 = UNDEF
    variable_08661 = UNDEF
    variable_08662 = UNDEF
    variable_08663 = UNDEF
    variable_08664 = UNDEF
    variable_08665 = UNDEF
    variable_08666 = UNDEF
    variable_08603 = 80.0
    _t0 = neg(13.0)
    variable_08604 = _t0
    _t1 = JSObj()
    variable_08605 = _t1
    variable_08606 = 240.0
    _t2 = mul(20.0, 30.0)
    variable_08607 = _t2
    _t3 = le(132.0, 215.0)
    if truthy(_t3):
        _t4 = 180.0
        variable_08606 = _t4
    variable_08608 = 214.0
    _t5 = add(211.0, 119.0)
    _t6 = shl(_t5, 11.0)
    variable_08609 = _t6
    _t7 = lt(1.0, variable_08608)
    if truthy(_t7):
        _t8 = 23.0
        variable_08608 = _t8
    _t9 = lt(143.0, 69.0)
    if truthy(_t9):
        _t10 = 237.0
        variable_08603 = _t10
    variable_08610 = 41.0
    variable_08611 = UNDEF
    variable_08612 = UNDEF
    variable_08613 = UNDEF
    variable_08614 = UNDEF
    variable_08615 = 182.0
    _t12 = seq(variable_08615, 3.0)
    _t11 = _t12
    if truthy(_t11):
        _t13 = 39.0
        variable_08615 = _t13
        _t11 = _t13
    _t14 = math_floor(UNDEF)
    variable_08616 = _t14
    variable_08617 = 224.0
    _t16 = le(11.0, variable_08617)
    _t15 = _t16
    if truthy(_t15):
        _t17 = 146.0
        variable_08617 = _t17
        _t15 = _t17
    variable_08618 = 21.0
    _t19 = seq(9.0, variable_08618)
    _t18 = _t19
    if truthy(_t18):
        _t20 = 91.0
        variable_08618 = _t20
        _t18 = _t20
    _t22 = seq(65.0, 250.0)
    _t21 = _t22
    if truthy(_t21):
        _t23 = 109.0
        variable_08610 = _t23
        _t21 = _t23
    _t24 = add(16.0, 219.0)
    variable_08619 = _t24
    variable_08620 = 150.0
    _t26 = lt(103.0, 222.0)
    _t25 = _t26
    if truthy(_t25):
        _t27 = 20.0
        variable_08620 = _t27
        _t25 = _t27
    variable_08621 = UNDEF
    variable_08622 = UNDEF
    variable_08623 = UNDEF
    variable_08624 = UNDEF
    _t28 = bxor(variable_08601, 63117.0)
    variable_08625 = _t28
    _t29 = add(57943.0, variable_08602)
    _t30 = mod(_t29, 65416.0)
    variable_08626 = _t30
    _t31 = function_00159(variable_08625, variable_08626)
    variable_08627 = _t31
    variable_08628 = 1.0
    _t32 = JSObj()
    variable_08629 = _t32
    variable_08630 = UNDEF
    variable_08631 = UNDEF
    variable_08632 = UNDEF
    _t33 = sub(13.0, 208.0)
    variable_08633 = _t33
    variable_08634 = 109.0
    _t35 = le(9.0, variable_08634)
    _t34 = _t35
    if truthy(_t34):
        _t36 = 239.0
        variable_08634 = _t36
        _t34 = _t36
    variable_08635 = 62.0
    variable_08636 = 27.0
    _t37 = mul(204.0, 17.0)
    variable_08637 = _t37
    _t38 = seq(3.0, variable_08636)
    if truthy(_t38):
        _t39 = 120.0
        variable_08636 = _t39
    variable_08638 = UNDEF
    variable_08639 = UNDEF
    variable_08640 = UNDEF
    variable_08641 = UNDEF
    variable_08642 = UNDEF
    variable_08643 = UNDEF
    variable_08644 = UNDEF
    _t41 = lt(238.0, 205.0)
    _t40 = _t41
    if truthy(_t40):
        _t42 = 37.0
        variable_08635 = _t42
        _t40 = _t42
    _t43 = lt(136.0, 149.0)
    if truthy(_t43):
        _t44 = 182.0
        variable_08628 = _t44
    _t45 = mul(203.0, 144.0)
    variable_08645 = _t45
    variable_08646 = 13.0
    _t46 = seq(13.0, variable_08646)
    if truthy(_t46):
        _t47 = 79.0
        variable_08646 = _t47
    _t48 = JSObj()
    variable_08647 = _t48
    _t49 = function_00132(variable_08625, variable_08626, variable_08625, variable_08626, variable_08625)
    variable_08648 = _t49
    _t50 = sub(64.0, 22.0)
    variable_08649 = _t50
    variable_08650 = UNDEF
    variable_08651 = UNDEF
    variable_08652 = UNDEF
    variable_08653 = 224.0
    _t52 = leq(59.0, 187.0)
    _t51 = _t52
    if truthy(_t51):
        _t53 = 12.0
        variable_08653 = _t53
        _t51 = _t53
    _t54 = JSObj()
    variable_08654 = _t54
    variable_08655 = 132.0
    variable_08656 = 149.0
    variable_08657 = 124.0
    _t55 = lt(0.0, variable_08657)
    if truthy(_t55):
        _t56 = 226.0
        variable_08657 = _t56
    _t58 = seq(134.0, 52.0)
    _t57 = _t58
    if truthy(_t57):
        _t59 = 176.0
        variable_08656 = _t59
        _t57 = _t59
    _t61 = lt(155.0, 218.0)
    _t60 = _t61
    if truthy(_t60):
        _t62 = 51.0
        variable_08655 = _t62
        _t60 = _t62
    variable_08658 = 234.0
    _t64 = seq(variable_08658, 6.0)
    _t63 = _t64
    if truthy(_t63):
        _t65 = 248.0
        variable_08658 = _t65
        _t63 = _t65
    variable_08659 = UNDEF
    variable_08660 = UNDEF
    _t66 = bxor(variable_08627, variable_08648)
    _t67 = add(10026.0, _t66)
    _t68 = mul(1664525.0, _t67)
    _t69 = add(1013904223.0, _t68)
    _t70 = mod(_t69, 4294967296.0)
    variable_08661 = _t70
    variable_08662 = 176.0
    variable_08663 = UNDEF
    variable_08664 = UNDEF
    variable_08665 = UNDEF
    variable_08666 = 9.0
    _t72 = seq(223.0, variable_08666)
    _t71 = _t72
    if truthy(_t71):
        _t73 = 75.0
        variable_08662 = _t73
        _t71 = _t73
    return variable_08661
    return UNDEF


# ---- function_00148 (ejpSVPkUJ.js:12146) ----
def function_00148(variable_10644=UNDEF, variable_10645=UNDEF, *_extra):  # JS ignores extra args
    variable_10646 = UNDEF
    variable_10647 = UNDEF
    variable_10648 = UNDEF
    variable_10649 = UNDEF
    variable_10650 = UNDEF
    variable_10651 = UNDEF
    variable_10652 = UNDEF
    variable_10653 = UNDEF
    variable_10654 = UNDEF
    variable_10655 = UNDEF
    variable_10656 = UNDEF
    variable_10657 = UNDEF
    variable_10658 = UNDEF
    variable_10659 = UNDEF
    variable_10660 = UNDEF
    variable_10661 = UNDEF
    variable_10662 = UNDEF
    variable_10663 = UNDEF
    variable_10664 = UNDEF
    variable_10665 = UNDEF
    variable_10666 = UNDEF
    variable_10667 = UNDEF
    variable_10668 = UNDEF
    variable_10669 = UNDEF
    variable_10670 = UNDEF
    variable_10671 = UNDEF
    variable_10672 = UNDEF
    variable_10673 = UNDEF
    variable_10674 = UNDEF
    variable_10675 = UNDEF
    variable_10676 = UNDEF
    variable_10677 = UNDEF
    variable_10678 = UNDEF
    variable_10679 = UNDEF
    variable_10680 = UNDEF
    variable_10681 = UNDEF
    variable_10682 = UNDEF
    variable_10683 = UNDEF
    variable_10684 = UNDEF
    variable_10685 = UNDEF
    variable_10686 = UNDEF
    variable_10687 = UNDEF
    variable_10688 = UNDEF
    variable_10689 = UNDEF
    variable_10646 = UNDEF
    variable_10647 = UNDEF
    _t0 = add(230.0, 128.0)
    variable_10648 = _t0
    _t1 = add(9.0, 249.0)
    _t2 = shl(_t1, 7.0)
    variable_10649 = _t2
    _t3 = add(45225.0, variable_10644)
    _t4 = mul(_t3, 214013.0)
    _t5 = add(_t4, 2531011.0)
    _t6 = mod(_t5, 4294967296.0)
    variable_10650 = _t6
    variable_10651 = 189.0
    variable_10652 = UNDEF
    variable_10653 = UNDEF
    variable_10654 = UNDEF
    variable_10655 = UNDEF
    variable_10656 = 110.0
    _t7 = leq(25.0, 38.0)
    if truthy(_t7):
        _t8 = 9.0
        variable_10656 = _t8
    _t10 = seq(196.0, 172.0)
    _t9 = _t10
    if truthy(_t9):
        _t11 = 27.0
        variable_10651 = _t11
        _t9 = _t11
    variable_10657 = 78.0
    variable_10658 = UNDEF
    _t12 = leq(11.0, variable_10657)
    if truthy(_t12):
        _t13 = 180.0
        variable_10657 = _t13
    variable_10659 = UNDEF
    variable_10660 = UNDEF
    variable_10661 = UNDEF
    _t14 = JSObj()
    variable_10662 = _t14
    variable_10663 = 106.0
    _t16 = seq(12.0, variable_10663)
    _t15 = _t16
    if truthy(_t15):
        _t17 = 222.0
        variable_10663 = _t17
        _t15 = _t17
    variable_10664 = 117.0
    _t18 = seq(variable_10664, 12.0)
    if truthy(_t18):
        _t19 = 32.0
        variable_10664 = _t19
    _t20 = math_floor(UNDEF)
    variable_10665 = _t20
    _t21 = math_floor(UNDEF)
    variable_10666 = _t21
    _t22 = sar(variable_10645, 8.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = sar(variable_10645, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(8.0, _t26)
    _t28 = add(_t24, _t27)
    _t29 = sar(variable_10645, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = add(_t28, _t31)
    _t33 = sar(variable_10645, 16.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(0.0, _t34)
    _t36 = add(_t32, _t35)
    variable_10667 = _t36
    _t37 = function_00536(variable_10650, variable_10667, variable_10650)
    variable_10668 = _t37
    _t38 = shl(165.0, 7.0)
    variable_10669 = _t38
    _t39 = function_00196(variable_10667, variable_10650, variable_10667, variable_10650, variable_10667, variable_10650)
    variable_10670 = _t39
    variable_10671 = 124.0
    variable_10672 = 97.0
    _t40 = leq(3.0, variable_10672)
    if truthy(_t40):
        _t41 = 206.0
        variable_10672 = _t41
    _t42 = lt(216.0, 5.0)
    if truthy(_t42):
        _t43 = 45.0
        variable_10671 = _t43
    _t44 = add(192.0, 89.0)
    _t45 = mul(16.0, _t44)
    variable_10673 = _t45
    variable_10674 = UNDEF
    variable_10675 = UNDEF
    variable_10676 = UNDEF
    variable_10677 = UNDEF
    variable_10678 = 74.0
    _t47 = seq(variable_10678, 12.0)
    _t46 = _t47
    if truthy(_t46):
        _t48 = 90.0
        variable_10678 = _t48
        _t46 = _t48
    _t49 = sub(152.0, 218.0)
    variable_10679 = _t49
    _t50 = add(184.0, 49.0)
    _t51 = shl(_t50, 8.0)
    variable_10680 = _t51
    _t52 = bxor(variable_10668, variable_10670)
    _t53 = sar(_t52, 24.0)
    _t54 = band(_t53, 255.0)
    _t55 = shl(16.0, _t54)
    _t56 = bxor(variable_10668, variable_10670)
    _t57 = sar(_t56, 0.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(0.0, _t58)
    _t60 = add(_t55, _t59)
    _t61 = bxor(variable_10668, variable_10670)
    _t62 = sar(_t61, 16.0)
    _t63 = band(_t62, 255.0)
    _t64 = shl(8.0, _t63)
    _t65 = add(_t60, _t64)
    _t66 = bxor(variable_10668, variable_10670)
    _t67 = sar(_t66, 8.0)
    _t68 = band(_t67, 255.0)
    _t69 = shl(24.0, _t68)
    _t70 = add(_t65, _t69)
    variable_10681 = _t70
    variable_10682 = 238.0
    _t71 = le(1.0, variable_10682)
    if truthy(_t71):
        _t72 = 122.0
        variable_10682 = _t72
    variable_10683 = 13.0
    variable_10684 = 10.0
    _t73 = leq(219.0, variable_10684)
    if truthy(_t73):
        _t74 = 68.0
        variable_10683 = _t74
    variable_10685 = 162.0
    variable_10686 = UNDEF
    _t75 = leq(103.0, 157.0)
    if truthy(_t75):
        _t76 = 236.0
        variable_10685 = _t76
    variable_10687 = 252.0
    _t77 = math_floor(UNDEF)
    variable_10688 = _t77
    _t78 = shl(254.0, 8.0)
    variable_10689 = _t78
    _t79 = leq(121.0, 30.0)
    if truthy(_t79):
        _t80 = 232.0
        variable_10687 = _t80
    return variable_10681
    return UNDEF


# ---- function_00227 (ejpSVPkUJ.js:30693) ----
def function_00227(variable_12283=UNDEF, variable_12284=UNDEF, variable_12285=UNDEF, variable_12286=UNDEF, variable_12287=UNDEF, variable_12288=UNDEF, *_extra):  # JS ignores extra args
    variable_12289 = UNDEF
    variable_12290 = UNDEF
    variable_12291 = UNDEF
    _t0 = R.w._37(R.state2_ptr, variable_12283, variable_12284, variable_12285, variable_12286, variable_12287, variable_12288)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = function_00483(_t1, _t2)
    variable_12289 = _t3
    _t4 = ld(R.state2, 2.0)
    _t5 = ld(R.state2, 3.0)
    _t6 = function_00483(_t4, _t5)
    variable_12290 = _t6
    _t7 = bxor(variable_12289, variable_12290)
    _t8 = add(249.0, _t7)
    _t9 = mul(_t8, 16807.0)
    _t10 = add(_t9, 0.0)
    _t11 = mod(_t10, 2147483647.0)
    variable_12291 = _t11
    return variable_12291
    return UNDEF


# ---- function_00088 (ejpSVPkUJ.js:6248) ----
def function_00088(variable_08753=UNDEF, variable_08754=UNDEF, variable_08755=UNDEF, variable_08756=UNDEF, variable_08757=UNDEF, *_extra):  # JS ignores extra args
    variable_08758 = UNDEF
    variable_08759 = UNDEF
    variable_08760 = UNDEF
    _t0 = R.w._18(R.state2_ptr, variable_08753, variable_08754, variable_08755, variable_08756, variable_08757)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 3.0)
    _t5 = function_00833(_t1, _t2, _t3, _t4)
    variable_08758 = _t5
    _t6 = ld(R.state2, 4.0)
    _t7 = ld(R.state2, 0.0)
    _t8 = function_00249(_t6, _t7)
    variable_08759 = _t8
    _t9 = bxor(variable_08758, variable_08759)
    _t10 = add(46.0, _t9)
    _t11 = mul(75.0, _t10)
    _t12 = add(_t11, 74.0)
    _t13 = mod(_t12, 65537.0)
    variable_08760 = _t13
    return variable_08760
    return UNDEF


# ---- function_00145 (ejpSVPkUJ.js:11679) ----
def function_00145(variable_10576=UNDEF, variable_10577=UNDEF, variable_10578=UNDEF, variable_10579=UNDEF, *_extra):  # JS ignores extra args
    variable_10580 = UNDEF
    variable_10581 = UNDEF
    variable_10582 = UNDEF
    _t0 = R.w._23(R.state2_ptr, variable_10576, variable_10577, variable_10578, variable_10579)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = function_00873(_t1, _t2, _t3)
    variable_10580 = _t4
    _t5 = ld(R.state2, 3.0)
    _t6 = ld(R.state2, 0.0)
    _t7 = function_00018(_t5, _t6)
    variable_10581 = _t7
    _t8 = bxor(variable_10580, variable_10581)
    _t9 = sar(_t8, 24.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(16.0, _t10)
    _t12 = bxor(variable_10580, variable_10581)
    _t13 = sar(_t12, 0.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(8.0, _t14)
    _t16 = add(_t11, _t15)
    _t17 = bxor(variable_10580, variable_10581)
    _t18 = sar(_t17, 16.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(0.0, _t19)
    _t21 = add(_t16, _t20)
    _t22 = bxor(variable_10580, variable_10581)
    _t23 = sar(_t22, 8.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(24.0, _t24)
    _t26 = add(_t21, _t25)
    variable_10582 = _t26
    return variable_10582
    return UNDEF


# ---- function_00835 (ejpSVPkUJ.js:89958) ----
def function_00835(variable_20991=UNDEF, variable_20992=UNDEF, *_extra):  # JS ignores extra args
    variable_20993 = UNDEF
    variable_20994 = UNDEF
    variable_20995 = UNDEF
    _t0 = R.w._20(R.state2_ptr, variable_20991, variable_20992)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 0.0)
    _t4 = ld(R.state2, 1.0)
    _t5 = ld(R.state2, 0.0)
    _t6 = function_00869(_t1, _t2, _t3, _t4, _t5)
    variable_20993 = _t6
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = ld(R.state2, 0.0)
    _t11 = function_00163(_t7, _t8, _t9, _t10)
    variable_20994 = _t11
    _t12 = bxor(variable_20993, variable_20994)
    _t13 = sar(_t12, 16.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(16.0, _t14)
    _t16 = bxor(variable_20993, variable_20994)
    _t17 = sar(_t16, 24.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(0.0, _t18)
    _t20 = add(_t15, _t19)
    _t21 = bxor(variable_20993, variable_20994)
    _t22 = sar(_t21, 0.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = add(_t20, _t24)
    _t26 = bxor(variable_20993, variable_20994)
    _t27 = sar(_t26, 8.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(8.0, _t28)
    _t30 = add(_t25, _t29)
    variable_20995 = _t30
    return variable_20995
    return UNDEF


# ---- function_00072 (ejpSVPkUJ.js:5342) ----
def function_00072(variable_08294=UNDEF, variable_08295=UNDEF, variable_08296=UNDEF, *_extra):  # JS ignores extra args
    variable_08297 = UNDEF
    variable_08298 = UNDEF
    variable_08299 = UNDEF
    variable_08300 = UNDEF
    variable_08301 = UNDEF
    variable_08302 = UNDEF
    variable_08303 = UNDEF
    variable_08304 = UNDEF
    _t0 = add(5294.0, variable_08294)
    _t1 = mul(_t0, 1664525.0)
    _t2 = add(_t1, 1013904223.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_08297 = _t3
    _t4 = bor(variable_08295, 55665.0)
    _t5 = band(55665.0, variable_08295)
    _t6 = bnot(_t5)
    _t7 = band(_t4, _t6)
    variable_08298 = _t7
    _t8 = add(variable_08296, 54633.0)
    _t9 = mod(_t8, 65404.0)
    variable_08299 = _t9
    _t10 = function_00069(variable_08297, variable_08298, variable_08299, variable_08297, variable_08298)
    variable_08300 = _t10
    _t11 = function_00068(variable_08299, variable_08297, variable_08298, variable_08299, variable_08297, variable_08298)
    variable_08301 = _t11
    _t12 = function_00052(variable_08299, variable_08297, variable_08298, variable_08299)
    variable_08302 = _t12
    _t13 = band(43875.0, variable_08300)
    _t14 = bnot(_t13)
    _t15 = bor(43875.0, variable_08300)
    _t16 = band(_t14, _t15)
    variable_08303 = _t16
    _t17 = bxor(variable_08303, 15116.0)
    variable_08304 = _t17
    return variable_08304
    return UNDEF


# ---- function_00047 (ejpSVPkUJ.js:4993) ----
def function_00047(variable_07933=UNDEF, variable_07934=UNDEF, variable_07935=UNDEF, variable_07936=UNDEF, variable_07937=UNDEF, variable_07938=UNDEF, *_extra):  # JS ignores extra args
    variable_07939 = UNDEF
    variable_07940 = UNDEF
    variable_07941 = UNDEF
    variable_07942 = UNDEF
    variable_07943 = UNDEF
    variable_07944 = UNDEF
    variable_07945 = UNDEF
    variable_07946 = UNDEF
    variable_07947 = UNDEF
    variable_07948 = UNDEF
    variable_07949 = UNDEF
    _t0 = add(39488.0, variable_07933)
    _t1 = mul(214013.0, _t0)
    _t2 = add(_t1, 2531011.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_07939 = _t3
    _t4 = band(49976.0, variable_07934)
    _t5 = bnot(_t4)
    _t6 = band(_t5, variable_07934)
    _t7 = band(variable_07934, 49976.0)
    _t8 = bnot(_t7)
    _t9 = band(_t8, 49976.0)
    _t10 = bor(_t6, _t9)
    variable_07940 = _t10
    _t11 = band(variable_07935, 35856.0)
    _t12 = bnot(_t11)
    _t13 = band(_t12, variable_07935)
    _t14 = band(variable_07935, 35856.0)
    _t15 = bnot(_t14)
    _t16 = band(_t15, 35856.0)
    _t17 = bor(_t13, _t16)
    variable_07941 = _t17
    _t18 = bxor(52219.0, variable_07936)
    variable_07942 = _t18
    _t19 = add(variable_07937, 3575.0)
    _t20 = mod(_t19, 65503.0)
    variable_07943 = _t20
    _t21 = band(6932.0, variable_07938)
    _t22 = bnot(_t21)
    _t23 = band(_t22, variable_07938)
    _t24 = band(variable_07938, 6932.0)
    _t25 = bnot(_t24)
    _t26 = band(_t25, 6932.0)
    _t27 = bor(_t23, _t26)
    variable_07944 = _t27
    _t28 = function_00051(variable_07939, variable_07940, variable_07941, variable_07942, variable_07943)
    variable_07945 = _t28
    _t29 = function_00066(variable_07944, variable_07939, variable_07940, variable_07941, variable_07942, variable_07943)
    variable_07946 = _t29
    _t30 = function_00058(variable_07944, variable_07939, variable_07940, variable_07941, variable_07942, variable_07943)
    variable_07947 = _t30
    _t31 = bxor(variable_07945, variable_07946)
    _t32 = add(_t31, 60709.0)
    _t33 = mul(1664525.0, _t32)
    _t34 = add(1013904223.0, _t33)
    _t35 = mod(_t34, 4294967296.0)
    variable_07948 = _t35
    _t36 = band(variable_07948, 42138.0)
    _t37 = bnot(_t36)
    _t38 = band(_t37, variable_07948)
    _t39 = band(variable_07948, 42138.0)
    _t40 = bnot(_t39)
    _t41 = band(_t40, 42138.0)
    _t42 = bor(_t38, _t41)
    variable_07949 = _t42
    return variable_07949
    return UNDEF


# ---- function_00054 (ejpSVPkUJ.js:5091) ----
def function_00054(variable_08038=UNDEF, variable_08039=UNDEF, variable_08040=UNDEF, variable_08041=UNDEF, variable_08042=UNDEF, variable_08043=UNDEF, *_extra):  # JS ignores extra args
    variable_08044 = UNDEF
    variable_08045 = UNDEF
    variable_08046 = UNDEF
    variable_08047 = UNDEF
    variable_08048 = UNDEF
    variable_08049 = UNDEF
    variable_08050 = UNDEF
    variable_08051 = UNDEF
    variable_08052 = UNDEF
    variable_08053 = UNDEF
    variable_08054 = UNDEF
    _t0 = bxor(10715.0, variable_08038)
    variable_08044 = _t0
    _t1 = sar(variable_08039, 16.0)
    _t2 = band(_t1, 255.0)
    _t3 = shl(24.0, _t2)
    _t4 = sar(variable_08039, 32.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(16.0, _t5)
    _t7 = add(_t3, _t6)
    _t8 = sar(variable_08039, 8.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(32.0, _t9)
    _t11 = add(_t7, _t10)
    _t12 = sar(variable_08039, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(8.0, _t13)
    _t15 = add(_t11, _t14)
    variable_08045 = _t15
    _t16 = sar(variable_08040, 16.0)
    _t17 = band(_t16, 255.0)
    _t18 = shl(8.0, _t17)
    _t19 = sar(variable_08040, 24.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(32.0, _t20)
    _t22 = add(_t18, _t21)
    _t23 = sar(variable_08040, 8.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(16.0, _t24)
    _t26 = add(_t22, _t25)
    _t27 = sar(variable_08040, 32.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(24.0, _t28)
    _t30 = add(_t26, _t29)
    variable_08046 = _t30
    _t31 = bxor(variable_08041, 40782.0)
    variable_08047 = _t31
    _t32 = bxor(variable_08042, 41301.0)
    variable_08048 = _t32
    _t33 = band(variable_08043, 12091.0)
    _t34 = bnot(_t33)
    _t35 = bor(12091.0, variable_08043)
    _t36 = band(_t34, _t35)
    variable_08049 = _t36
    _t37 = function_00067(variable_08044, variable_08045, variable_08046, variable_08047, variable_08048, variable_08049)
    variable_08050 = _t37
    _t38 = function_00067(variable_08044, variable_08045, variable_08046, variable_08047, variable_08048, variable_08049)
    variable_08051 = _t38
    _t39 = function_00042(variable_08044, variable_08045, variable_08046, variable_08047, variable_08048)
    variable_08052 = _t39
    _t40 = bor(variable_08050, 3006.0)
    _t41 = band(variable_08050, 3006.0)
    _t42 = bnot(_t41)
    _t43 = band(_t40, _t42)
    variable_08053 = _t43
    _t44 = band(24460.0, variable_08053)
    _t45 = bnot(_t44)
    _t46 = bor(variable_08053, 24460.0)
    _t47 = band(_t45, _t46)
    variable_08054 = _t47
    return variable_08054
    return UNDEF


# ---- function_00067 (ejpSVPkUJ.js:5272) ----
def function_00067(variable_08219=UNDEF, variable_08220=UNDEF, variable_08221=UNDEF, variable_08222=UNDEF, variable_08223=UNDEF, variable_08224=UNDEF, *_extra):  # JS ignores extra args
    variable_08225 = UNDEF
    variable_08226 = UNDEF
    variable_08227 = UNDEF
    variable_08228 = UNDEF
    variable_08229 = UNDEF
    variable_08230 = UNDEF
    variable_08231 = UNDEF
    variable_08232 = UNDEF
    variable_08233 = UNDEF
    variable_08234 = UNDEF
    variable_08235 = UNDEF
    _t0 = band(variable_08219, 36133.0)
    _t1 = bnot(_t0)
    _t2 = bor(variable_08219, 36133.0)
    _t3 = band(_t1, _t2)
    variable_08225 = _t3
    _t4 = bor(13670.0, variable_08220)
    _t5 = band(variable_08220, 13670.0)
    _t6 = bnot(_t5)
    _t7 = band(_t4, _t6)
    variable_08226 = _t7
    _t8 = bor(31390.0, variable_08221)
    _t9 = band(variable_08221, 31390.0)
    _t10 = bnot(_t9)
    _t11 = band(_t8, _t10)
    variable_08227 = _t11
    _t12 = bxor(variable_08222, 64081.0)
    variable_08228 = _t12
    _t13 = bxor(7550.0, variable_08223)
    variable_08229 = _t13
    _t14 = add(variable_08224, 63950.0)
    _t15 = mul(_t14, 2147483629.0)
    _t16 = add(2147483587.0, _t15)
    _t17 = mod(_t16, 2147483647.0)
    variable_08230 = _t17
    _t18 = function_00077(variable_08225, variable_08226, variable_08227, variable_08228, variable_08229)
    variable_08231 = _t18
    _t19 = function_00052(variable_08230, variable_08225, variable_08226, variable_08227)
    variable_08232 = _t19
    _t20 = function_00042(variable_08228, variable_08229, variable_08230, variable_08225, variable_08226)
    variable_08233 = _t20
    _t21 = bxor(variable_08231, variable_08232)
    _t22 = add(62552.0, _t21)
    _t23 = mul(_t22, 2147483629.0)
    _t24 = add(_t23, 2147483587.0)
    _t25 = mod(_t24, 2147483647.0)
    variable_08234 = _t25
    _t26 = bxor(variable_08234, variable_08233)
    _t27 = add(36760.0, _t26)
    _t28 = mul(_t27, 1103515245.0)
    _t29 = add(12345.0, _t28)
    _t30 = mod(_t29, 2147483648.0)
    variable_08235 = _t30
    return variable_08235
    return UNDEF


# ---- function_00057 (ejpSVPkUJ.js:5132) ----
def function_00057(variable_08081=UNDEF, variable_08082=UNDEF, *_extra):  # JS ignores extra args
    variable_08083 = UNDEF
    variable_08084 = UNDEF
    variable_08085 = UNDEF
    variable_08086 = UNDEF
    variable_08087 = UNDEF
    variable_08088 = UNDEF
    variable_08089 = UNDEF
    _t0 = band(41406.0, variable_08081)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_08081)
    _t3 = band(variable_08081, 41406.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 41406.0)
    _t6 = bor(_t2, _t5)
    variable_08083 = _t6
    _t7 = add(variable_08082, 17922.0)
    _t8 = mul(_t7, 1103515245.0)
    _t9 = add(_t8, 12345.0)
    _t10 = mod(_t9, 2147483648.0)
    variable_08084 = _t10
    _t11 = function_00076(variable_08083, variable_08084, variable_08083)
    variable_08085 = _t11
    _t12 = function_00064(variable_08084, variable_08083, variable_08084, variable_08083)
    variable_08086 = _t12
    _t13 = function_00043(variable_08084, variable_08083, variable_08084, variable_08083, variable_08084)
    variable_08087 = _t13
    _t14 = bxor(variable_08085, 18573.0)
    variable_08088 = _t14
    _t15 = bxor(variable_08088, variable_08087)
    _t16 = add(42346.0, _t15)
    _t17 = mul(_t16, 2147483629.0)
    _t18 = add(_t17, 2147483587.0)
    _t19 = mod(_t18, 2147483647.0)
    variable_08089 = _t19
    return variable_08089
    return UNDEF


# ---- function_00812 (ejpSVPkUJ.js:83133) ----
def function_00812(variable_18382=UNDEF, variable_18383=UNDEF, variable_18384=UNDEF, variable_18385=UNDEF, variable_18386=UNDEF, *_extra):  # JS ignores extra args
    variable_18387 = UNDEF
    variable_18388 = UNDEF
    variable_18389 = UNDEF
    variable_18390 = UNDEF
    variable_18391 = UNDEF
    variable_18392 = UNDEF
    variable_18393 = UNDEF
    variable_18394 = UNDEF
    variable_18395 = UNDEF
    variable_18396 = UNDEF
    variable_18397 = UNDEF
    variable_18398 = UNDEF
    variable_18399 = UNDEF
    variable_18400 = UNDEF
    variable_18401 = UNDEF
    variable_18402 = UNDEF
    variable_18403 = UNDEF
    variable_18404 = UNDEF
    variable_18405 = UNDEF
    variable_18406 = UNDEF
    variable_18407 = UNDEF
    variable_18408 = UNDEF
    variable_18409 = UNDEF
    variable_18410 = UNDEF
    variable_18411 = UNDEF
    variable_18412 = UNDEF
    _t0 = JSObj()
    variable_18387 = _t0
    variable_18388 = 229.0
    _t1 = math_floor(UNDEF)
    variable_18389 = _t1
    _t2 = leq(172.0, 240.0)
    if truthy(_t2):
        _t3 = 27.0
        variable_18388 = _t3
    _t4 = add(19004.0, variable_18382)
    _t5 = mul(1664525.0, _t4)
    _t6 = add(_t5, 1013904223.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_18390 = _t7
    _t8 = band(20375.0, variable_18383)
    _t9 = bnot(_t8)
    _t10 = bor(variable_18383, 20375.0)
    _t11 = band(_t9, _t10)
    variable_18391 = _t11
    _t12 = bor(13329.0, variable_18384)
    _t13 = band(13329.0, variable_18384)
    _t14 = bnot(_t13)
    _t15 = band(_t12, _t14)
    variable_18392 = _t15
    variable_18393 = 196.0
    _t16 = add(162.0, 175.0)
    _t17 = shl(_t16, 4.0)
    variable_18394 = _t17
    _t18 = JSObj()
    variable_18395 = _t18
    _t20 = seq(227.0, 206.0)
    _t19 = _t20
    if truthy(_t19):
        _t21 = 53.0
        variable_18393 = _t21
        _t19 = _t21
    variable_18396 = UNDEF
    variable_18397 = UNDEF
    variable_18398 = UNDEF
    variable_18399 = UNDEF
    _t22 = add(16415.0, variable_18385)
    _t23 = mul(_t22, 22695477.0)
    _t24 = add(1.0, _t23)
    _t25 = mod(_t24, 4294967296.0)
    variable_18400 = _t25
    _t26 = sar(variable_18386, 16.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(24.0, _t27)
    _t29 = sar(variable_18386, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(0.0, _t30)
    _t32 = add(_t28, _t31)
    _t33 = sar(variable_18386, 8.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(16.0, _t34)
    _t36 = add(_t32, _t35)
    _t37 = sar(variable_18386, 24.0)
    _t38 = band(_t37, 255.0)
    _t39 = shl(8.0, _t38)
    _t40 = add(_t36, _t39)
    variable_18401 = _t40
    _t41 = function_00854(variable_18390, variable_18391, variable_18392, variable_18400)
    variable_18402 = _t41
    _t42 = add(102.0, 115.0)
    _t43 = shl(_t42, 5.0)
    variable_18403 = _t43
    _t44 = add(150.0, 170.0)
    variable_18404 = _t44
    variable_18405 = 156.0
    _t45 = mul(228.0, 100.0)
    variable_18406 = _t45
    _t46 = function_00538(variable_18401, variable_18390, variable_18391, variable_18392, variable_18400)
    variable_18407 = _t46
    variable_18408 = 164.0
    _t47 = math_floor(UNDEF)
    variable_18409 = _t47
    _t48 = bxor(variable_18402, variable_18407)
    _t49 = sar(_t48, 0.0)
    _t50 = band(_t49, 255.0)
    _t51 = shl(16.0, _t50)
    _t52 = bxor(variable_18402, variable_18407)
    _t53 = sar(_t52, 24.0)
    _t54 = band(_t53, 255.0)
    _t55 = shl(24.0, _t54)
    _t56 = add(_t51, _t55)
    _t57 = bxor(variable_18402, variable_18407)
    _t58 = sar(_t57, 16.0)
    _t59 = band(_t58, 255.0)
    _t60 = shl(0.0, _t59)
    _t61 = add(_t56, _t60)
    _t62 = bxor(variable_18402, variable_18407)
    _t63 = sar(_t62, 8.0)
    _t64 = band(_t63, 255.0)
    _t65 = shl(8.0, _t64)
    _t66 = add(_t61, _t65)
    variable_18410 = _t66
    variable_18411 = 37.0
    variable_18412 = 174.0
    _t67 = seq(variable_18411, 14.0)
    if truthy(_t67):
        _t68 = 248.0
        variable_18411 = _t68
    _t69 = lt(3.0, variable_18412)
    if truthy(_t69):
        _t70 = 208.0
        variable_18412 = _t70
    return variable_18410
    return UNDEF


# ---- function_00159 (ejpSVPkUJ.js:12542) ----
def function_00159(variable_10866=UNDEF, variable_10867=UNDEF, *_extra):  # JS ignores extra args
    variable_10868 = UNDEF
    variable_10869 = UNDEF
    variable_10870 = UNDEF
    variable_10871 = UNDEF
    variable_10872 = UNDEF
    variable_10873 = UNDEF
    variable_10874 = UNDEF
    variable_10875 = UNDEF
    variable_10876 = UNDEF
    variable_10877 = UNDEF
    variable_10878 = UNDEF
    variable_10879 = UNDEF
    variable_10880 = UNDEF
    variable_10881 = UNDEF
    variable_10882 = UNDEF
    variable_10883 = UNDEF
    variable_10884 = UNDEF
    variable_10885 = UNDEF
    variable_10886 = UNDEF
    variable_10887 = UNDEF
    variable_10888 = UNDEF
    variable_10889 = UNDEF
    variable_10890 = UNDEF
    variable_10891 = UNDEF
    variable_10892 = UNDEF
    variable_10893 = UNDEF
    variable_10894 = UNDEF
    variable_10895 = UNDEF
    variable_10896 = UNDEF
    variable_10897 = UNDEF
    variable_10898 = UNDEF
    _t0 = add(variable_10866, 43621.0)
    _t1 = mod(_t0, 65307.0)
    variable_10868 = _t1
    _t2 = add(variable_10867, 22105.0)
    _t3 = mul(_t2, 1103515245.0)
    _t4 = add(12345.0, _t3)
    _t5 = mod(_t4, 2147483648.0)
    variable_10869 = _t5
    variable_10870 = 198.0
    variable_10871 = UNDEF
    variable_10872 = UNDEF
    variable_10873 = UNDEF
    variable_10874 = UNDEF
    _t7 = lt(8.0, variable_10870)
    _t6 = _t7
    if truthy(_t6):
        _t8 = 228.0
        variable_10870 = _t8
        _t6 = _t8
    _t9 = function_00863(variable_10868, variable_10869, variable_10868)
    variable_10875 = _t9
    variable_10876 = 86.0
    variable_10877 = UNDEF
    variable_10878 = UNDEF
    variable_10879 = 86.0
    _t10 = leq(4.0, variable_10879)
    if truthy(_t10):
        _t11 = 152.0
        variable_10879 = _t11
    variable_10880 = 105.0
    _t12 = sub(173.0, 127.0)
    variable_10881 = _t12
    _t14 = leq(34.0, 41.0)
    _t13 = _t14
    if truthy(_t13):
        _t15 = 163.0
        variable_10880 = _t15
        _t13 = _t15
    _t17 = lt(251.0, 170.0)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 42.0
        variable_10876 = _t18
        _t16 = _t18
    _t19 = function_00538(variable_10869, variable_10868, variable_10869, variable_10868, variable_10869)
    variable_10882 = _t19
    _t20 = band(2047.0, variable_10875)
    _t21 = bnot(_t20)
    _t22 = band(_t21, variable_10875)
    _t23 = band(variable_10875, 2047.0)
    _t24 = bnot(_t23)
    _t25 = band(_t24, 2047.0)
    _t26 = bor(_t22, _t25)
    variable_10883 = _t26
    variable_10884 = 137.0
    variable_10885 = UNDEF
    _t27 = mul(41.0, 211.0)
    variable_10886 = _t27
    _t29 = le(10.0, variable_10884)
    _t28 = _t29
    if truthy(_t28):
        _t30 = 114.0
        variable_10884 = _t30
        _t28 = _t30
    variable_10887 = 224.0
    variable_10888 = UNDEF
    variable_10889 = UNDEF
    variable_10890 = UNDEF
    variable_10891 = 23.0
    _t32 = seq(104.0, 179.0)
    _t31 = _t32
    if truthy(_t31):
        _t33 = 56.0
        variable_10891 = _t33
        _t31 = _t33
    variable_10892 = 244.0
    _t34 = math_floor(UNDEF)
    variable_10893 = _t34
    variable_10894 = 195.0
    _t36 = seq(151.0, 110.0)
    _t35 = _t36
    if truthy(_t35):
        _t37 = 66.0
        variable_10894 = _t37
        _t35 = _t37
    variable_10895 = 127.0
    _t39 = lt(107.0, 79.0)
    _t38 = _t39
    if truthy(_t38):
        _t40 = 179.0
        variable_10895 = _t40
        _t38 = _t40
    variable_10896 = 248.0
    variable_10897 = UNDEF
    _t41 = add(219.0, 167.0)
    variable_10898 = _t41
    _t43 = leq(74.0, 88.0)
    _t42 = _t43
    if truthy(_t42):
        _t44 = 252.0
        variable_10887 = _t44
        _t42 = _t44
    return variable_10883
    return UNDEF


# ---- function_00132 (ejpSVPkUJ.js:9257) ----
def function_00132(variable_09695=UNDEF, variable_09696=UNDEF, variable_09697=UNDEF, variable_09698=UNDEF, variable_09699=UNDEF, *_extra):  # JS ignores extra args
    variable_09700 = UNDEF
    variable_09701 = UNDEF
    variable_09702 = UNDEF
    variable_09703 = UNDEF
    variable_09704 = UNDEF
    variable_09705 = UNDEF
    variable_09706 = UNDEF
    variable_09707 = UNDEF
    variable_09708 = UNDEF
    variable_09709 = UNDEF
    variable_09710 = UNDEF
    variable_09711 = UNDEF
    variable_09712 = UNDEF
    variable_09713 = UNDEF
    variable_09714 = UNDEF
    variable_09715 = UNDEF
    variable_09716 = UNDEF
    variable_09717 = UNDEF
    variable_09718 = UNDEF
    variable_09719 = UNDEF
    variable_09720 = UNDEF
    variable_09721 = UNDEF
    variable_09722 = UNDEF
    variable_09723 = UNDEF
    variable_09724 = UNDEF
    variable_09725 = UNDEF
    variable_09726 = UNDEF
    variable_09727 = UNDEF
    variable_09728 = UNDEF
    variable_09729 = UNDEF
    variable_09730 = UNDEF
    variable_09731 = UNDEF
    variable_09732 = UNDEF
    variable_09733 = UNDEF
    variable_09734 = UNDEF
    variable_09735 = UNDEF
    variable_09736 = UNDEF
    variable_09737 = UNDEF
    variable_09738 = UNDEF
    variable_09739 = UNDEF
    variable_09740 = UNDEF
    variable_09741 = UNDEF
    variable_09742 = UNDEF
    variable_09743 = UNDEF
    variable_09744 = UNDEF
    variable_09745 = UNDEF
    variable_09746 = UNDEF
    variable_09747 = UNDEF
    variable_09748 = UNDEF
    variable_09749 = UNDEF
    variable_09750 = UNDEF
    variable_09751 = UNDEF
    variable_09752 = UNDEF
    variable_09753 = UNDEF
    variable_09754 = UNDEF
    variable_09755 = UNDEF
    variable_09756 = UNDEF
    variable_09757 = UNDEF
    variable_09758 = UNDEF
    variable_09759 = UNDEF
    variable_09760 = UNDEF
    variable_09761 = UNDEF
    variable_09762 = UNDEF
    variable_09763 = UNDEF
    variable_09764 = UNDEF
    variable_09765 = UNDEF
    variable_09766 = UNDEF
    variable_09767 = UNDEF
    variable_09768 = UNDEF
    variable_09700 = UNDEF
    variable_09701 = UNDEF
    variable_09702 = 49.0
    _t0 = math_floor(UNDEF)
    variable_09703 = _t0
    variable_09704 = UNDEF
    variable_09705 = UNDEF
    variable_09706 = UNDEF
    variable_09707 = 17.0
    _t2 = seq(169.0, variable_09707)
    _t1 = _t2
    if truthy(_t1):
        _t3 = 236.0
        variable_09702 = _t3
        _t1 = _t3
    variable_09708 = UNDEF
    variable_09709 = UNDEF
    variable_09710 = UNDEF
    variable_09711 = UNDEF
    variable_09712 = 236.0
    _t4 = lt(0.0, variable_09712)
    if truthy(_t4):
        _t5 = 117.0
        variable_09712 = _t5
    variable_09713 = 176.0
    _t6 = add(244.0, 159.0)
    _t7 = shl(_t6, 12.0)
    variable_09714 = _t7
    _t8 = leq(213.0, 204.0)
    if truthy(_t8):
        _t9 = 136.0
        variable_09713 = _t9
    variable_09715 = UNDEF
    variable_09716 = UNDEF
    variable_09717 = UNDEF
    _t10 = mul(28.0, 117.0)
    variable_09718 = _t10
    _t11 = band(variable_09695, 58936.0)
    _t12 = bnot(_t11)
    _t13 = bor(58936.0, variable_09695)
    _t14 = band(_t12, _t13)
    variable_09719 = _t14
    variable_09720 = 109.0
    _t15 = le(10.0, variable_09720)
    if truthy(_t15):
        _t16 = 26.0
        variable_09720 = _t16
    _t17 = bor(variable_09696, 49806.0)
    _t18 = band(49806.0, variable_09696)
    _t19 = bnot(_t18)
    _t20 = band(_t17, _t19)
    variable_09721 = _t20
    variable_09722 = 176.0
    _t21 = seq(38.0, 130.0)
    if truthy(_t21):
        _t22 = 113.0
        variable_09722 = _t22
    _t23 = add(variable_09697, 44360.0)
    _t24 = mul(_t23, 214013.0)
    _t25 = add(_t24, 2531011.0)
    _t26 = mod(_t25, 4294967296.0)
    variable_09723 = _t26
    _t27 = band(variable_09698, 32621.0)
    _t28 = bnot(_t27)
    _t29 = band(_t28, 32621.0)
    _t30 = band(32621.0, variable_09698)
    _t31 = bnot(_t30)
    _t32 = band(_t31, variable_09698)
    _t33 = bor(_t29, _t32)
    variable_09724 = _t33
    _t34 = add(109.0, 199.0)
    _t35 = shl(_t34, 7.0)
    variable_09725 = _t35
    _t36 = sub(228.0, 46.0)
    variable_09726 = _t36
    variable_09727 = 124.0
    _t37 = mul(109.0, 205.0)
    variable_09728 = _t37
    variable_09729 = UNDEF
    variable_09730 = UNDEF
    variable_09731 = 37.0
    variable_09732 = UNDEF
    variable_09733 = UNDEF
    variable_09734 = UNDEF
    variable_09735 = 32.0
    _t38 = le(0.0, variable_09735)
    if truthy(_t38):
        _t39 = 194.0
        variable_09735 = _t39
    variable_09736 = UNDEF
    variable_09737 = UNDEF
    variable_09738 = UNDEF
    _t40 = math_floor(UNDEF)
    variable_09739 = _t40
    variable_09740 = 10.0
    variable_09741 = 101.0
    variable_09742 = 142.0
    _t42 = seq(variable_09740, 0.0)
    _t41 = _t42
    if truthy(_t41):
        _t43 = 47.0
        variable_09740 = _t43
        _t41 = _t43
    _t44 = leq(155.0, 233.0)
    if truthy(_t44):
        _t45 = 197.0
        variable_09742 = _t45
    variable_09743 = 4.0
    _t46 = lt(variable_09743, 245.0)
    if truthy(_t46):
        _t47 = 195.0
        variable_09741 = _t47
    variable_09744 = UNDEF
    variable_09745 = UNDEF
    variable_09746 = 176.0
    variable_09747 = UNDEF
    variable_09748 = UNDEF
    _t48 = add(87.0, 134.0)
    _t49 = mul(_t48, 1024.0)
    variable_09749 = _t49
    variable_09750 = UNDEF
    variable_09751 = UNDEF
    variable_09752 = UNDEF
    _t51 = leq(12.0, variable_09746)
    _t50 = _t51
    if truthy(_t50):
        _t52 = 111.0
        variable_09746 = _t52
        _t50 = _t52
    variable_09753 = UNDEF
    variable_09754 = UNDEF
    variable_09755 = UNDEF
    _t53 = shl(290.0, 5.0)
    variable_09756 = _t53
    _t54 = seq(93.0, 21.0)
    if truthy(_t54):
        _t55 = 87.0
        variable_09727 = _t55
    variable_09757 = UNDEF
    variable_09758 = UNDEF
    variable_09759 = UNDEF
    _t56 = math_floor(UNDEF)
    variable_09760 = _t56
    _t57 = bxor(5217.0, variable_09699)
    variable_09761 = _t57
    _t58 = function_00811(variable_09719, variable_09721)
    variable_09762 = _t58
    _t59 = add(107.0, 161.0)
    variable_09763 = _t59
    _t60 = function_00157(variable_09723, variable_09724, variable_09761, variable_09719, variable_09721)
    variable_09764 = _t60
    variable_09765 = 236.0
    _t62 = leq(variable_09765, 13.0)
    _t61 = _t62
    if truthy(_t61):
        _t63 = 240.0
        variable_09765 = _t63
        _t61 = _t63
    variable_09766 = 83.0
    _t64 = le(5.0, variable_09766)
    if truthy(_t64):
        _t65 = 66.0
        variable_09766 = _t65
    _t66 = bxor(variable_09762, variable_09764)
    _t67 = sar(_t66, 24.0)
    _t68 = band(_t67, 255.0)
    _t69 = shl(24.0, _t68)
    _t70 = bxor(variable_09762, variable_09764)
    _t71 = sar(_t70, 16.0)
    _t72 = band(_t71, 255.0)
    _t73 = shl(16.0, _t72)
    _t74 = add(_t69, _t73)
    _t75 = bxor(variable_09762, variable_09764)
    _t76 = sar(_t75, 0.0)
    _t77 = band(_t76, 255.0)
    _t78 = shl(8.0, _t77)
    _t79 = add(_t74, _t78)
    _t80 = bxor(variable_09762, variable_09764)
    _t81 = sar(_t80, 8.0)
    _t82 = band(_t81, 255.0)
    _t83 = shl(0.0, _t82)
    _t84 = add(_t79, _t83)
    variable_09767 = _t84
    variable_09768 = 16.0
    _t86 = seq(12.0, variable_09768)
    _t85 = _t86
    if truthy(_t85):
        _t87 = 64.0
        variable_09768 = _t87
        _t85 = _t87
    return variable_09767
    return UNDEF


# ---- function_00536 (ejpSVPkUJ.js:62802) ----
def function_00536(variable_14645=UNDEF, variable_14646=UNDEF, variable_14647=UNDEF, *_extra):  # JS ignores extra args
    variable_14648 = UNDEF
    variable_14649 = UNDEF
    variable_14650 = UNDEF
    variable_14651 = UNDEF
    variable_14652 = UNDEF
    variable_14653 = UNDEF
    variable_14654 = UNDEF
    variable_14655 = UNDEF
    variable_14656 = UNDEF
    variable_14657 = UNDEF
    variable_14658 = UNDEF
    variable_14659 = UNDEF
    variable_14660 = UNDEF
    _t0 = sar(variable_14645, 24.0)
    _t1 = band(_t0, 255.0)
    _t2 = shl(16.0, _t1)
    _t3 = sar(variable_14645, 8.0)
    _t4 = band(_t3, 255.0)
    _t5 = shl(8.0, _t4)
    _t6 = add(_t2, _t5)
    _t7 = sar(variable_14645, 0.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(24.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_14645, 16.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(0.0, _t12)
    _t14 = add(_t10, _t13)
    variable_14648 = _t14
    _t15 = add(variable_14646, 23305.0)
    _t16 = mul(2147483629.0, _t15)
    _t17 = add(2147483587.0, _t16)
    _t18 = mod(_t17, 2147483647.0)
    variable_14649 = _t18
    _t19 = bxor(variable_14647, 45666.0)
    variable_14650 = _t19
    _t20 = function_00228(variable_14648, variable_14649, variable_14650)
    variable_14651 = _t20
    variable_14652 = 154.0
    variable_14653 = 1.0
    variable_14654 = 14.0
    _t21 = add(235.0, 160.0)
    _t22 = mul(_t21, 16.0)
    variable_14655 = _t22
    variable_14656 = 41.0
    variable_14657 = 218.0
    _t24 = seq(variable_14656, 11.0)
    _t23 = _t24
    if truthy(_t23):
        _t25 = 206.0
        variable_14656 = _t25
        _t23 = _t25
    _t27 = lt(1.0, variable_14652)
    _t26 = _t27
    if truthy(_t26):
        _t28 = 117.0
        variable_14652 = _t28
        _t26 = _t28
    _t29 = seq(10.0, variable_14653)
    if truthy(_t29):
        _t30 = 0.0
        variable_14653 = _t30
    _t32 = lt(245.0, 80.0)
    _t31 = _t32
    if truthy(_t31):
        _t33 = 105.0
        variable_14657 = _t33
        _t31 = _t33
    _t35 = le(165.0, 60.0)
    _t34 = _t35
    if truthy(_t34):
        _t36 = 61.0
        variable_14654 = _t36
        _t34 = _t36
    variable_14658 = 223.0
    _t38 = leq(variable_14658, 10.0)
    _t37 = _t38
    if truthy(_t37):
        _t39 = 149.0
        variable_14658 = _t39
        _t37 = _t39
    _t40 = function_00815(variable_14648, variable_14649, variable_14650, variable_14648, variable_14649)
    variable_14659 = _t40
    _t41 = bxor(variable_14651, variable_14659)
    _t42 = sar(_t41, 0.0)
    _t43 = band(_t42, 255.0)
    _t44 = shl(24.0, _t43)
    _t45 = bxor(variable_14651, variable_14659)
    _t46 = sar(_t45, 16.0)
    _t47 = band(_t46, 255.0)
    _t48 = shl(16.0, _t47)
    _t49 = add(_t44, _t48)
    _t50 = bxor(variable_14651, variable_14659)
    _t51 = sar(_t50, 8.0)
    _t52 = band(_t51, 255.0)
    _t53 = shl(8.0, _t52)
    _t54 = add(_t49, _t53)
    _t55 = bxor(variable_14651, variable_14659)
    _t56 = sar(_t55, 24.0)
    _t57 = band(_t56, 255.0)
    _t58 = shl(0.0, _t57)
    _t59 = add(_t54, _t58)
    variable_14660 = _t59
    return variable_14660
    return UNDEF


# ---- function_00196 (ejpSVPkUJ.js:21837) ----
def function_00196(variable_11865=UNDEF, variable_11866=UNDEF, variable_11867=UNDEF, variable_11868=UNDEF, variable_11869=UNDEF, variable_11870=UNDEF, *_extra):  # JS ignores extra args
    variable_11871 = UNDEF
    variable_11872 = UNDEF
    variable_11873 = UNDEF
    variable_11874 = UNDEF
    variable_11875 = UNDEF
    variable_11876 = UNDEF
    variable_11877 = UNDEF
    variable_11878 = UNDEF
    variable_11879 = UNDEF
    variable_11880 = UNDEF
    variable_11881 = UNDEF
    variable_11882 = UNDEF
    variable_11883 = UNDEF
    variable_11884 = UNDEF
    variable_11885 = UNDEF
    variable_11886 = UNDEF
    variable_11887 = UNDEF
    variable_11888 = UNDEF
    variable_11889 = UNDEF
    variable_11890 = UNDEF
    variable_11891 = UNDEF
    variable_11892 = UNDEF
    variable_11893 = UNDEF
    variable_11894 = UNDEF
    variable_11895 = UNDEF
    variable_11896 = UNDEF
    variable_11897 = UNDEF
    variable_11898 = UNDEF
    variable_11899 = UNDEF
    variable_11900 = UNDEF
    variable_11901 = UNDEF
    variable_11902 = UNDEF
    variable_11903 = UNDEF
    variable_11904 = UNDEF
    variable_11905 = UNDEF
    variable_11906 = UNDEF
    variable_11907 = UNDEF
    variable_11908 = UNDEF
    variable_11871 = 7.0
    _t0 = seq(4.0, variable_11871)
    if truthy(_t0):
        _t1 = 235.0
        variable_11871 = _t1
    variable_11872 = 140.0
    _t2 = leq(38.0, 246.0)
    if truthy(_t2):
        _t3 = 187.0
        variable_11872 = _t3
    variable_11873 = UNDEF
    variable_11874 = 19.0
    variable_11875 = 39.0
    _t4 = math_floor(UNDEF)
    variable_11876 = _t4
    _t5 = leq(236.0, 117.0)
    if truthy(_t5):
        _t6 = 157.0
        variable_11875 = _t6
    _t7 = add(variable_11865, 59859.0)
    _t8 = mul(2147483629.0, _t7)
    _t9 = add(_t8, 2147483587.0)
    _t10 = mod(_t9, 2147483647.0)
    variable_11877 = _t10
    variable_11878 = UNDEF
    _t11 = add(13079.0, variable_11866)
    _t12 = mul(_t11, 1664525.0)
    _t13 = add(_t12, 1013904223.0)
    _t14 = mod(_t13, 4294967296.0)
    variable_11879 = _t14
    _t15 = sar(variable_11867, 8.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(0.0, _t16)
    _t18 = sar(variable_11867, 0.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(16.0, _t19)
    _t21 = add(_t17, _t20)
    _t22 = sar(variable_11867, 16.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_11867, 24.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(8.0, _t27)
    _t29 = add(_t25, _t28)
    variable_11880 = _t29
    _t30 = bxor(519.0, variable_11868)
    variable_11881 = _t30
    _t31 = math_floor(UNDEF)
    variable_11882 = _t31
    _t32 = add(41061.0, variable_11869)
    _t33 = mul(_t32, 1103515245.0)
    _t34 = add(12345.0, _t33)
    _t35 = mod(_t34, 2147483648.0)
    variable_11883 = _t35
    variable_11884 = 55.0
    _t36 = seq(1.0, variable_11884)
    if truthy(_t36):
        _t37 = 158.0
        variable_11884 = _t37
    _t38 = sar(variable_11870, 8.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(24.0, _t39)
    _t41 = sar(variable_11870, 0.0)
    _t42 = band(_t41, 255.0)
    _t43 = shl(0.0, _t42)
    _t44 = add(_t40, _t43)
    _t45 = sar(variable_11870, 24.0)
    _t46 = band(_t45, 255.0)
    _t47 = shl(8.0, _t46)
    _t48 = add(_t44, _t47)
    _t49 = sar(variable_11870, 16.0)
    _t50 = band(_t49, 255.0)
    _t51 = shl(16.0, _t50)
    _t52 = add(_t48, _t51)
    variable_11885 = _t52
    variable_11886 = UNDEF
    _t53 = function_00195(variable_11877, variable_11879)
    variable_11887 = _t53
    variable_11888 = UNDEF
    variable_11889 = UNDEF
    variable_11890 = UNDEF
    variable_11891 = 125.0
    _t54 = le(10.0, variable_11891)
    if truthy(_t54):
        _t55 = 139.0
        variable_11891 = _t55
    variable_11892 = 76.0
    variable_11893 = UNDEF
    variable_11894 = UNDEF
    variable_11895 = UNDEF
    _t56 = leq(223.0, 238.0)
    if truthy(_t56):
        _t57 = 224.0
        variable_11892 = _t57
    _t58 = add(187.0, 174.0)
    _t59 = shl(_t58, 0.0)
    variable_11896 = _t59
    _t60 = math_floor(UNDEF)
    variable_11897 = _t60
    variable_11898 = UNDEF
    variable_11899 = UNDEF
    _t61 = sub(91.0, 231.0)
    variable_11900 = _t61
    _t62 = JSObj()
    variable_11901 = _t62
    variable_11902 = 33.0
    variable_11903 = UNDEF
    variable_11904 = UNDEF
    variable_11905 = UNDEF
    _t63 = mul(77.0, 31.0)
    variable_11906 = _t63
    _t64 = lt(20.0, 110.0)
    if truthy(_t64):
        _t65 = 69.0
        variable_11902 = _t65
    _t66 = function_00160(variable_11880, variable_11881, variable_11883)
    variable_11907 = _t66
    _t67 = bxor(variable_11887, 65021.0)
    variable_11908 = _t67
    return variable_11908
    return UNDEF


# ---- function_00483 (ejpSVPkUJ.js:58870) ----
def function_00483(variable_14306=UNDEF, variable_14307=UNDEF, *_extra):  # JS ignores extra args
    variable_14308 = UNDEF
    variable_14309 = UNDEF
    variable_14310 = UNDEF
    _t0 = R.w._13(R.state2_ptr, variable_14306, variable_14307)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 0.0)
    _t4 = ld(R.state2, 1.0)
    _t5 = function_00753(_t1, _t2, _t3, _t4)
    variable_14308 = _t5
    _t6 = ld(R.state2, 0.0)
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = function_00873(_t6, _t7, _t8)
    variable_14309 = _t9
    _t10 = band(variable_14308, 31626.0)
    _t11 = bnot(_t10)
    _t12 = band(_t11, 31626.0)
    _t13 = band(31626.0, variable_14308)
    _t14 = bnot(_t13)
    _t15 = band(_t14, variable_14308)
    _t16 = bor(_t12, _t15)
    variable_14310 = _t16
    return variable_14310
    return UNDEF


# ---- function_00833 (ejpSVPkUJ.js:88412) ----
def function_00833(variable_20675=UNDEF, variable_20676=UNDEF, variable_20677=UNDEF, variable_20678=UNDEF, *_extra):  # JS ignores extra args
    variable_20679 = UNDEF
    variable_20680 = UNDEF
    variable_20681 = UNDEF
    _t0 = R.w._16(R.state2_ptr, variable_20675, variable_20676, variable_20677, variable_20678)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = function_00018(_t1, _t2)
    variable_20679 = _t3
    _t4 = ld(R.state2, 2.0)
    _t5 = ld(R.state2, 3.0)
    _t6 = function_00018(_t4, _t5)
    variable_20680 = _t6
    _t7 = band(2003.0, variable_20679)
    _t8 = bnot(_t7)
    _t9 = band(_t8, variable_20679)
    _t10 = band(variable_20679, 2003.0)
    _t11 = bnot(_t10)
    _t12 = band(_t11, 2003.0)
    _t13 = bor(_t9, _t12)
    variable_20681 = _t13
    return variable_20681
    return UNDEF


# ---- function_00249 (ejpSVPkUJ.js:31717) ----
def function_00249(variable_12918=UNDEF, variable_12919=UNDEF, *_extra):  # JS ignores extra args
    variable_12920 = UNDEF
    variable_12921 = UNDEF
    variable_12922 = UNDEF
    _t0 = R.w._53(R.state2_ptr, variable_12918, variable_12919)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = function_00483(_t1, _t2)
    variable_12920 = _t3
    _t4 = ld(R.state2, 0.0)
    _t5 = ld(R.state2, 1.0)
    _t6 = ld(R.state2, 0.0)
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = function_00227(_t4, _t5, _t6, _t7, _t8, _t9)
    variable_12921 = _t10
    _t11 = bxor(variable_12920, variable_12921)
    _t12 = add(199.0, _t11)
    _t13 = mul(16807.0, _t12)
    _t14 = add(_t13, 0.0)
    _t15 = mod(_t14, 2147483647.0)
    variable_12922 = _t15
    return variable_12922
    return UNDEF


# ---- function_00873 (ejpSVPkUJ.js:97151) ----
def function_00873(variable_22007=UNDEF, variable_22008=UNDEF, variable_22009=UNDEF, *_extra):  # JS ignores extra args
    variable_22010 = UNDEF
    variable_22011 = UNDEF
    variable_22012 = UNDEF
    _t0 = R.w._17(R.state2_ptr, variable_22007, variable_22008, variable_22009)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 0.0)
    _t5 = function_00833(_t1, _t2, _t3, _t4)
    variable_22010 = _t5
    _t6 = ld(R.state2, 1.0)
    _t7 = ld(R.state2, 2.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = function_00833(_t6, _t7, _t8, _t9)
    variable_22011 = _t10
    _t11 = bxor(23832.0, variable_22010)
    variable_22012 = _t11
    return variable_22012
    return UNDEF


# ---- function_00018 (ejpSVPkUJ.js:1206) ----
def function_00018(variable_06916=UNDEF, variable_06917=UNDEF, *_extra):  # JS ignores extra args
    variable_06918 = UNDEF
    variable_06919 = UNDEF
    variable_06920 = UNDEF
    _t0 = R.w._29(R.state2_ptr, variable_06916, variable_06917)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 0.0)
    _t4 = ld(R.state2, 1.0)
    _t5 = ld(R.state2, 0.0)
    _t6 = function_00020(_t1, _t2, _t3, _t4, _t5)
    variable_06918 = _t6
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = ld(R.state2, 0.0)
    _t11 = ld(R.state2, 1.0)
    _t12 = function_00020(_t7, _t8, _t9, _t10, _t11)
    variable_06919 = _t12
    _t13 = bxor(variable_06918, variable_06919)
    _t14 = add(18.0, _t13)
    _t15 = mul(_t14, 8121.0)
    _t16 = add(_t15, 28411.0)
    _t17 = mod(_t16, 134456.0)
    variable_06920 = _t17
    return variable_06920
    return UNDEF


# ---- function_00869 (ejpSVPkUJ.js:96917) ----
def function_00869(variable_21851=UNDEF, variable_21852=UNDEF, variable_21853=UNDEF, variable_21854=UNDEF, variable_21855=UNDEF, *_extra):  # JS ignores extra args
    variable_21856 = UNDEF
    variable_21857 = UNDEF
    variable_21858 = UNDEF
    _t0 = R.w._5(R.state2_ptr, variable_21851, variable_21852, variable_21853, variable_21854, variable_21855)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = function_00216(_t1, _t2, _t3)
    variable_21856 = _t4
    _t5 = ld(R.state2, 3.0)
    _t6 = ld(R.state2, 4.0)
    _t7 = ld(R.state2, 0.0)
    _t8 = ld(R.state2, 1.0)
    _t9 = ld(R.state2, 2.0)
    _t10 = function_00020(_t5, _t6, _t7, _t8, _t9)
    variable_21857 = _t10
    _t11 = bxor(variable_21856, variable_21857)
    _t12 = add(108.0, _t11)
    _t13 = mul(8121.0, _t12)
    _t14 = add(_t13, 28411.0)
    _t15 = mod(_t14, 134456.0)
    variable_21858 = _t15
    return variable_21858
    return UNDEF


# ---- function_00163 (ejpSVPkUJ.js:12657) ----
def function_00163(variable_10976=UNDEF, variable_10977=UNDEF, variable_10978=UNDEF, variable_10979=UNDEF, *_extra):  # JS ignores extra args
    variable_10980 = UNDEF
    variable_10981 = UNDEF
    variable_10982 = UNDEF
    _t0 = R.w._21(R.state2_ptr, variable_10976, variable_10977, variable_10978, variable_10979)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = function_00756(_t1, _t2, _t3)
    variable_10980 = _t4
    _t5 = ld(R.state2, 3.0)
    _t6 = ld(R.state2, 0.0)
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 2.0)
    _t9 = function_00145(_t5, _t6, _t7, _t8)
    variable_10981 = _t9
    _t10 = bor(variable_10980, 25413.0)
    _t11 = band(25413.0, variable_10980)
    _t12 = bnot(_t11)
    _t13 = band(_t10, _t12)
    variable_10982 = _t13
    return variable_10982
    return UNDEF


# ---- function_00068 (ejpSVPkUJ.js:5287) ----
def function_00068(variable_08236=UNDEF, variable_08237=UNDEF, variable_08238=UNDEF, variable_08239=UNDEF, variable_08240=UNDEF, variable_08241=UNDEF, *_extra):  # JS ignores extra args
    variable_08242 = UNDEF
    variable_08243 = UNDEF
    variable_08244 = UNDEF
    variable_08245 = UNDEF
    variable_08246 = UNDEF
    variable_08247 = UNDEF
    variable_08248 = UNDEF
    variable_08249 = UNDEF
    variable_08250 = UNDEF
    variable_08251 = UNDEF
    variable_08252 = UNDEF
    _t0 = add(variable_08236, 16955.0)
    _t1 = mul(214013.0, _t0)
    _t2 = add(2531011.0, _t1)
    _t3 = mod(_t2, 4294967296.0)
    variable_08242 = _t3
    _t4 = add(9436.0, variable_08237)
    _t5 = mul(_t4, 1103515245.0)
    _t6 = add(_t5, 12345.0)
    _t7 = mod(_t6, 2147483648.0)
    variable_08243 = _t7
    _t8 = bor(14774.0, variable_08238)
    _t9 = band(14774.0, variable_08238)
    _t10 = bnot(_t9)
    _t11 = band(_t8, _t10)
    variable_08244 = _t11
    _t12 = bor(48802.0, variable_08239)
    _t13 = band(variable_08239, 48802.0)
    _t14 = bnot(_t13)
    _t15 = band(_t12, _t14)
    variable_08245 = _t15
    _t16 = band(variable_08240, 24998.0)
    _t17 = bnot(_t16)
    _t18 = bor(variable_08240, 24998.0)
    _t19 = band(_t17, _t18)
    variable_08246 = _t19
    _t20 = sar(variable_08241, 8.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(8.0, _t21)
    _t23 = sar(variable_08241, 16.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(16.0, _t24)
    _t26 = add(_t22, _t25)
    _t27 = sar(variable_08241, 32.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(32.0, _t28)
    _t30 = add(_t26, _t29)
    _t31 = sar(variable_08241, 24.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(24.0, _t32)
    _t34 = add(_t30, _t33)
    variable_08247 = _t34
    _t35 = function_00056(variable_08242, variable_08243, variable_08244, variable_08245)
    variable_08248 = _t35
    _t36 = function_00079(variable_08246, variable_08247, variable_08242, variable_08243, variable_08244)
    variable_08249 = _t36
    _t37 = function_00056(variable_08245, variable_08246, variable_08247, variable_08242)
    variable_08250 = _t37
    _t38 = bxor(variable_08248, variable_08249)
    _t39 = sar(_t38, 24.0)
    _t40 = band(_t39, 255.0)
    _t41 = shl(24.0, _t40)
    _t42 = bxor(variable_08248, variable_08249)
    _t43 = sar(_t42, 32.0)
    _t44 = band(_t43, 255.0)
    _t45 = shl(8.0, _t44)
    _t46 = add(_t41, _t45)
    _t47 = bxor(variable_08248, variable_08249)
    _t48 = sar(_t47, 8.0)
    _t49 = band(_t48, 255.0)
    _t50 = shl(16.0, _t49)
    _t51 = add(_t46, _t50)
    _t52 = bxor(variable_08248, variable_08249)
    _t53 = sar(_t52, 16.0)
    _t54 = band(_t53, 255.0)
    _t55 = shl(32.0, _t54)
    _t56 = add(_t51, _t55)
    variable_08251 = _t56
    _t57 = bxor(variable_08251, variable_08250)
    _t58 = add(_t57, 35404.0)
    _t59 = mul(214013.0, _t58)
    _t60 = add(_t59, 2531011.0)
    _t61 = mod(_t60, 4294967296.0)
    variable_08252 = _t61
    return variable_08252
    return UNDEF


# ---- function_00066 (ejpSVPkUJ.js:5257) ----
def function_00066(variable_08202=UNDEF, variable_08203=UNDEF, variable_08204=UNDEF, variable_08205=UNDEF, variable_08206=UNDEF, variable_08207=UNDEF, *_extra):  # JS ignores extra args
    variable_08208 = UNDEF
    variable_08209 = UNDEF
    variable_08210 = UNDEF
    variable_08211 = UNDEF
    variable_08212 = UNDEF
    variable_08213 = UNDEF
    variable_08214 = UNDEF
    variable_08215 = UNDEF
    variable_08216 = UNDEF
    variable_08217 = UNDEF
    variable_08218 = UNDEF
    _t0 = bxor(30142.0, variable_08202)
    variable_08208 = _t0
    _t1 = add(variable_08203, 63025.0)
    _t2 = mod(_t1, 65493.0)
    variable_08209 = _t2
    _t3 = bxor(variable_08204, 30777.0)
    variable_08210 = _t3
    _t4 = add(45939.0, variable_08205)
    _t5 = mul(_t4, 22695477.0)
    _t6 = add(_t5, 1.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_08211 = _t7
    _t8 = sar(variable_08206, 16.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(8.0, _t9)
    _t11 = sar(variable_08206, 24.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(32.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_08206, 32.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = add(_t14, _t17)
    _t19 = sar(variable_08206, 8.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(16.0, _t20)
    _t22 = add(_t18, _t21)
    variable_08212 = _t22
    _t23 = bor(variable_08207, 45652.0)
    _t24 = band(variable_08207, 45652.0)
    _t25 = bnot(_t24)
    _t26 = band(_t23, _t25)
    variable_08213 = _t26
    _t27 = function_00051(variable_08208, variable_08209, variable_08210, variable_08211, variable_08212)
    variable_08214 = _t27
    _t28 = function_00069(variable_08213, variable_08208, variable_08209, variable_08210, variable_08211)
    variable_08215 = _t28
    _t29 = function_00053(variable_08212, variable_08213, variable_08208, variable_08209, variable_08210, variable_08211)
    variable_08216 = _t29
    _t30 = bxor(46918.0, variable_08214)
    variable_08217 = _t30
    _t31 = bxor(variable_08217, 24022.0)
    variable_08218 = _t31
    return variable_08218
    return UNDEF


# ---- function_00854 (ejpSVPkUJ.js:95948) ----
def function_00854(variable_21540=UNDEF, variable_21541=UNDEF, variable_21542=UNDEF, variable_21543=UNDEF, *_extra):  # JS ignores extra args
    variable_21544 = UNDEF
    variable_21545 = UNDEF
    variable_21546 = UNDEF
    variable_21547 = UNDEF
    variable_21548 = UNDEF
    variable_21549 = UNDEF
    variable_21550 = UNDEF
    variable_21551 = UNDEF
    variable_21552 = UNDEF
    variable_21553 = UNDEF
    variable_21554 = UNDEF
    variable_21555 = UNDEF
    variable_21556 = UNDEF
    variable_21557 = UNDEF
    variable_21558 = UNDEF
    variable_21559 = UNDEF
    variable_21560 = UNDEF
    variable_21561 = UNDEF
    variable_21562 = UNDEF
    variable_21563 = UNDEF
    variable_21564 = UNDEF
    variable_21565 = UNDEF
    variable_21566 = UNDEF
    variable_21567 = UNDEF
    variable_21568 = UNDEF
    variable_21569 = UNDEF
    variable_21570 = UNDEF
    variable_21571 = UNDEF
    variable_21572 = UNDEF
    variable_21573 = UNDEF
    variable_21574 = UNDEF
    variable_21575 = UNDEF
    variable_21576 = UNDEF
    variable_21577 = UNDEF
    variable_21578 = UNDEF
    variable_21579 = UNDEF
    variable_21580 = UNDEF
    variable_21581 = UNDEF
    variable_21582 = UNDEF
    variable_21583 = UNDEF
    variable_21544 = 12.0
    _t0 = leq(variable_21544, 12.0)
    if truthy(_t0):
        _t1 = 142.0
        variable_21544 = _t1
    variable_21545 = UNDEF
    variable_21546 = UNDEF
    variable_21547 = UNDEF
    _t2 = bxor(variable_21540, 47078.0)
    variable_21548 = _t2
    _t3 = mul(165.0, 181.0)
    variable_21549 = _t3
    variable_21550 = 140.0
    _t4 = lt(12.0, variable_21550)
    if truthy(_t4):
        _t5 = 74.0
        variable_21550 = _t5
    _t6 = add(49162.0, variable_21541)
    _t7 = mul(214013.0, _t6)
    _t8 = add(_t7, 2531011.0)
    _t9 = mod(_t8, 4294967296.0)
    variable_21551 = _t9
    _t10 = add(238.0, 231.0)
    _t11 = shl(_t10, 6.0)
    variable_21552 = _t11
    variable_21553 = 157.0
    variable_21554 = UNDEF
    variable_21555 = UNDEF
    variable_21556 = 110.0
    _t12 = shl(252.0, 12.0)
    variable_21557 = _t12
    _t14 = le(7.0, variable_21556)
    _t13 = _t14
    if truthy(_t13):
        _t15 = 153.0
        variable_21556 = _t15
        _t13 = _t15
    variable_21558 = 152.0
    _t17 = seq(125.0, 32.0)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 161.0
        variable_21558 = _t18
        _t16 = _t18
    variable_21559 = UNDEF
    variable_21560 = UNDEF
    variable_21561 = UNDEF
    _t20 = lt(211.0, 230.0)
    _t19 = _t20
    if truthy(_t19):
        _t21 = 73.0
        variable_21553 = _t21
        _t19 = _t21
    _t22 = sar(variable_21542, 8.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = sar(variable_21542, 16.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(0.0, _t26)
    _t28 = add(_t24, _t27)
    _t29 = sar(variable_21542, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = add(_t28, _t31)
    _t33 = sar(variable_21542, 24.0)
    _t34 = band(_t33, 255.0)
    _t35 = shl(8.0, _t34)
    _t36 = add(_t32, _t35)
    variable_21562 = _t36
    variable_21563 = 169.0
    _t38 = lt(9.0, variable_21563)
    _t37 = _t38
    if truthy(_t37):
        _t39 = 250.0
        variable_21563 = _t39
        _t37 = _t39
    variable_21564 = UNDEF
    variable_21565 = UNDEF
    variable_21566 = UNDEF
    variable_21567 = UNDEF
    _t40 = sar(variable_21543, 8.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(16.0, _t41)
    _t43 = sar(variable_21543, 24.0)
    _t44 = band(_t43, 255.0)
    _t45 = shl(24.0, _t44)
    _t46 = add(_t42, _t45)
    _t47 = sar(variable_21543, 16.0)
    _t48 = band(_t47, 255.0)
    _t49 = shl(0.0, _t48)
    _t50 = add(_t46, _t49)
    _t51 = sar(variable_21543, 0.0)
    _t52 = band(_t51, 255.0)
    _t53 = shl(8.0, _t52)
    _t54 = add(_t50, _t53)
    variable_21568 = _t54
    _t55 = function_00159(variable_21548, variable_21551)
    variable_21569 = _t55
    _t56 = sub(205.0, 100.0)
    variable_21570 = _t56
    variable_21571 = 46.0
    _t57 = add(183.0, 159.0)
    _t58 = shl(_t57, 6.0)
    variable_21572 = _t58
    _t59 = leq(14.0, variable_21571)
    if truthy(_t59):
        _t60 = 49.0
        variable_21571 = _t60
    variable_21573 = UNDEF
    variable_21574 = UNDEF
    variable_21575 = UNDEF
    _t61 = sub(146.0, 158.0)
    variable_21576 = _t61
    variable_21577 = 188.0
    _t63 = lt(14.0, variable_21577)
    _t62 = _t63
    if truthy(_t62):
        _t64 = 205.0
        variable_21577 = _t64
        _t62 = _t64
    _t65 = function_00195(variable_21562, variable_21568)
    variable_21578 = _t65
    _t66 = sub(123.0, 44.0)
    variable_21579 = _t66
    variable_21580 = 143.0
    variable_21581 = UNDEF
    variable_21582 = UNDEF
    _t67 = band(59041.0, variable_21569)
    _t68 = bnot(_t67)
    _t69 = bor(59041.0, variable_21569)
    _t70 = band(_t68, _t69)
    variable_21583 = _t70
    return variable_21583
    return UNDEF


# ---- function_00538 (ejpSVPkUJ.js:62975) ----
def function_00538(variable_14708=UNDEF, variable_14709=UNDEF, variable_14710=UNDEF, variable_14711=UNDEF, variable_14712=UNDEF, *_extra):  # JS ignores extra args
    variable_14713 = UNDEF
    variable_14714 = UNDEF
    variable_14715 = UNDEF
    variable_14716 = UNDEF
    variable_14717 = UNDEF
    variable_14718 = UNDEF
    variable_14719 = UNDEF
    variable_14720 = UNDEF
    variable_14721 = UNDEF
    variable_14722 = UNDEF
    variable_14723 = UNDEF
    variable_14724 = UNDEF
    variable_14725 = UNDEF
    variable_14726 = UNDEF
    variable_14727 = UNDEF
    variable_14728 = UNDEF
    variable_14729 = UNDEF
    variable_14730 = UNDEF
    variable_14731 = UNDEF
    variable_14732 = UNDEF
    variable_14733 = UNDEF
    variable_14734 = UNDEF
    variable_14735 = UNDEF
    variable_14736 = UNDEF
    variable_14737 = UNDEF
    variable_14738 = UNDEF
    variable_14739 = UNDEF
    variable_14740 = UNDEF
    variable_14741 = UNDEF
    variable_14742 = UNDEF
    variable_14743 = UNDEF
    variable_14744 = UNDEF
    variable_14745 = UNDEF
    variable_14746 = UNDEF
    variable_14747 = UNDEF
    variable_14748 = UNDEF
    variable_14749 = UNDEF
    variable_14750 = UNDEF
    variable_14751 = UNDEF
    variable_14752 = UNDEF
    variable_14753 = UNDEF
    _t0 = add(59035.0, variable_14708)
    _t1 = mul(214013.0, _t0)
    _t2 = add(_t1, 2531011.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_14713 = _t3
    _t4 = bxor(1284.0, variable_14709)
    variable_14714 = _t4
    _t5 = mul(252.0, 175.0)
    variable_14715 = _t5
    variable_14716 = UNDEF
    variable_14717 = UNDEF
    variable_14718 = 114.0
    _t6 = lt(14.0, variable_14718)
    if truthy(_t6):
        _t7 = 179.0
        variable_14718 = _t7
    _t8 = add(variable_14710, 27270.0)
    _t9 = mul(22695477.0, _t8)
    _t10 = add(_t9, 1.0)
    _t11 = mod(_t10, 4294967296.0)
    variable_14719 = _t11
    variable_14720 = 193.0
    _t12 = lt(4.0, variable_14720)
    if truthy(_t12):
        _t13 = 25.0
        variable_14720 = _t13
    _t14 = math_floor(UNDEF)
    variable_14721 = _t14
    variable_14722 = 9.0
    _t16 = le(10.0, variable_14722)
    _t15 = _t16
    if truthy(_t15):
        _t17 = 206.0
        variable_14722 = _t17
        _t15 = _t17
    _t18 = math_floor(UNDEF)
    variable_14723 = _t18
    variable_14724 = 239.0
    _t19 = mul(156.0, 12.0)
    variable_14725 = _t19
    _t21 = lt(0.0, variable_14724)
    _t20 = _t21
    if truthy(_t20):
        _t22 = 253.0
        variable_14724 = _t22
        _t20 = _t22
    variable_14726 = 119.0
    _t23 = add(210.0, 116.0)
    variable_14727 = _t23
    _t24 = lt(3.0, variable_14726)
    if truthy(_t24):
        _t25 = 3.0
        variable_14726 = _t25
    _t26 = bor(variable_14711, 5618.0)
    _t27 = band(variable_14711, 5618.0)
    _t28 = bnot(_t27)
    _t29 = band(_t26, _t28)
    variable_14728 = _t29
    _t30 = neg(63.0)
    variable_14729 = _t30
    variable_14730 = UNDEF
    variable_14731 = UNDEF
    variable_14732 = UNDEF
    variable_14733 = UNDEF
    _t31 = sar(variable_14712, 0.0)
    _t32 = band(_t31, 255.0)
    _t33 = shl(24.0, _t32)
    _t34 = sar(variable_14712, 16.0)
    _t35 = band(_t34, 255.0)
    _t36 = shl(16.0, _t35)
    _t37 = add(_t33, _t36)
    _t38 = sar(variable_14712, 8.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(8.0, _t39)
    _t41 = add(_t37, _t40)
    _t42 = sar(variable_14712, 24.0)
    _t43 = band(_t42, 255.0)
    _t44 = shl(0.0, _t43)
    _t45 = add(_t41, _t44)
    variable_14734 = _t45
    variable_14735 = UNDEF
    variable_14736 = UNDEF
    variable_14737 = UNDEF
    variable_14738 = UNDEF
    variable_14739 = 217.0
    variable_14740 = 56.0
    variable_14741 = 22.0
    _t46 = lt(12.0, variable_14741)
    if truthy(_t46):
        _t47 = 2.0
        variable_14741 = _t47
    _t48 = le(140.0, 61.0)
    if truthy(_t48):
        _t49 = 75.0
        variable_14740 = _t49
    _t50 = sub(8.0, 189.0)
    variable_14742 = _t50
    _t51 = shl(244.0, 9.0)
    variable_14743 = _t51
    variable_14744 = 24.0
    _t52 = function_00169(variable_14713, variable_14714, variable_14719)
    variable_14745 = _t52
    variable_14746 = 208.0
    _t53 = JSObj()
    variable_14747 = _t53
    _t54 = function_00857(variable_14728, variable_14734, variable_14713, variable_14714, variable_14719)
    variable_14748 = _t54
    _t55 = bxor(variable_14745, variable_14748)
    _t56 = sar(_t55, 8.0)
    _t57 = band(_t56, 255.0)
    _t58 = shl(0.0, _t57)
    _t59 = bxor(variable_14745, variable_14748)
    _t60 = sar(_t59, 24.0)
    _t61 = band(_t60, 255.0)
    _t62 = shl(24.0, _t61)
    _t63 = add(_t58, _t62)
    _t64 = bxor(variable_14745, variable_14748)
    _t65 = sar(_t64, 0.0)
    _t66 = band(_t65, 255.0)
    _t67 = shl(16.0, _t66)
    _t68 = add(_t63, _t67)
    _t69 = bxor(variable_14745, variable_14748)
    _t70 = sar(_t69, 16.0)
    _t71 = band(_t70, 255.0)
    _t72 = shl(8.0, _t71)
    _t73 = add(_t68, _t72)
    variable_14749 = _t73
    variable_14750 = 195.0
    _t74 = neg(75.0)
    variable_14751 = _t74
    _t76 = le(127.0, 161.0)
    _t75 = _t76
    if truthy(_t75):
        _t77 = 66.0
        variable_14750 = _t77
        _t75 = _t77
    variable_14752 = 245.0
    variable_14753 = 220.0
    _t79 = leq(10.0, variable_14753)
    _t78 = _t79
    if truthy(_t78):
        _t80 = 124.0
        variable_14753 = _t80
        _t78 = _t80
    _t81 = le(210.0, 79.0)
    if truthy(_t81):
        _t82 = 227.0
        variable_14752 = _t82
    return variable_14749
    return UNDEF


# ---- function_00863 (ejpSVPkUJ.js:96760) ----
def function_00863(variable_21808=UNDEF, variable_21809=UNDEF, variable_21810=UNDEF, *_extra):  # JS ignores extra args
    variable_21811 = UNDEF
    variable_21812 = UNDEF
    variable_21813 = UNDEF
    variable_21814 = UNDEF
    variable_21815 = UNDEF
    variable_21816 = UNDEF
    variable_21817 = UNDEF
    variable_21818 = UNDEF
    variable_21819 = UNDEF
    variable_21820 = UNDEF
    variable_21821 = UNDEF
    variable_21822 = UNDEF
    variable_21823 = UNDEF
    variable_21824 = UNDEF
    variable_21825 = UNDEF
    variable_21826 = UNDEF
    variable_21827 = UNDEF
    variable_21828 = UNDEF
    variable_21829 = UNDEF
    variable_21830 = UNDEF
    variable_21831 = UNDEF
    variable_21832 = UNDEF
    variable_21833 = UNDEF
    variable_21834 = UNDEF
    variable_21835 = UNDEF
    variable_21836 = UNDEF
    variable_21837 = UNDEF
    variable_21838 = UNDEF
    variable_21839 = UNDEF
    variable_21840 = UNDEF
    variable_21841 = UNDEF
    variable_21842 = UNDEF
    variable_21843 = UNDEF
    variable_21844 = UNDEF
    _t0 = add(16720.0, variable_21808)
    _t1 = mod(_t0, 65289.0)
    variable_21811 = _t1
    _t2 = band(variable_21809, 40571.0)
    _t3 = bnot(_t2)
    _t4 = bor(40571.0, variable_21809)
    _t5 = band(_t3, _t4)
    variable_21812 = _t5
    variable_21813 = 253.0
    _t7 = lt(10.0, variable_21813)
    _t6 = _t7
    if truthy(_t6):
        _t8 = 124.0
        variable_21813 = _t8
        _t6 = _t8
    variable_21814 = 179.0
    _t10 = le(11.0, variable_21814)
    _t9 = _t10
    if truthy(_t9):
        _t11 = 8.0
        variable_21814 = _t11
        _t9 = _t11
    _t12 = add(167.0, 15.0)
    _t13 = shl(_t12, 9.0)
    variable_21815 = _t13
    variable_21816 = 126.0
    variable_21817 = 16.0
    variable_21818 = 111.0
    _t14 = le(3.0, variable_21816)
    if truthy(_t14):
        _t15 = 239.0
        variable_21816 = _t15
    _t16 = sub(35.0, 143.0)
    variable_21819 = _t16
    variable_21820 = 175.0
    _t18 = leq(variable_21820, 2.0)
    _t17 = _t18
    if truthy(_t17):
        _t19 = 24.0
        variable_21820 = _t19
        _t17 = _t19
    variable_21821 = 219.0
    _t21 = leq(9.0, variable_21821)
    _t20 = _t21
    if truthy(_t20):
        _t22 = 21.0
        variable_21821 = _t22
        _t20 = _t22
    variable_21822 = 138.0
    _t23 = add(145.0, 14.0)
    variable_21823 = _t23
    _t25 = le(200.0, 224.0)
    _t24 = _t25
    if truthy(_t24):
        _t26 = 159.0
        variable_21818 = _t26
        _t24 = _t26
    variable_21824 = UNDEF
    variable_21825 = UNDEF
    variable_21826 = UNDEF
    variable_21827 = UNDEF
    variable_21828 = 216.0
    _t28 = leq(variable_21828, 1.0)
    _t27 = _t28
    if truthy(_t27):
        _t29 = 203.0
        variable_21828 = _t29
        _t27 = _t29
    variable_21829 = 72.0
    _t31 = leq(32.0, 102.0)
    _t30 = _t31
    if truthy(_t30):
        _t32 = 8.0
        variable_21817 = _t32
        _t30 = _t32
    _t33 = band(60137.0, variable_21810)
    _t34 = bnot(_t33)
    _t35 = bor(variable_21810, 60137.0)
    _t36 = band(_t34, _t35)
    variable_21830 = _t36
    _t37 = function_00168(variable_21811, variable_21812, variable_21830, variable_21811, variable_21812, variable_21830)
    variable_21831 = _t37
    _t38 = add(133.0, 50.0)
    variable_21832 = _t38
    _t39 = math_floor(UNDEF)
    variable_21833 = _t39
    variable_21834 = 206.0
    _t40 = seq(47.0, 235.0)
    if truthy(_t40):
        _t41 = 216.0
        variable_21834 = _t41
    variable_21835 = 241.0
    _t43 = lt(9.0, variable_21835)
    _t42 = _t43
    if truthy(_t42):
        _t44 = 170.0
        variable_21835 = _t44
        _t42 = _t44
    _t45 = math_floor(UNDEF)
    variable_21836 = _t45
    _t46 = function_00162(variable_21811, variable_21812, variable_21830, variable_21811, variable_21812)
    variable_21837 = _t46
    variable_21838 = 13.0
    variable_21839 = UNDEF
    variable_21840 = UNDEF
    variable_21841 = UNDEF
    variable_21842 = UNDEF
    variable_21843 = UNDEF
    _t47 = leq(143.0, 252.0)
    if truthy(_t47):
        _t48 = 132.0
        variable_21838 = _t48
    _t49 = band(variable_21831, 49582.0)
    _t50 = bnot(_t49)
    _t51 = bor(49582.0, variable_21831)
    _t52 = band(_t50, _t51)
    variable_21844 = _t52
    return variable_21844
    return UNDEF


# ---- function_00811 (ejpSVPkUJ.js:83088) ----
def function_00811(variable_18347=UNDEF, variable_18348=UNDEF, *_extra):  # JS ignores extra args
    variable_18349 = UNDEF
    variable_18350 = UNDEF
    variable_18351 = UNDEF
    variable_18352 = UNDEF
    variable_18353 = UNDEF
    variable_18354 = UNDEF
    variable_18355 = UNDEF
    variable_18356 = UNDEF
    variable_18357 = UNDEF
    variable_18358 = UNDEF
    variable_18359 = UNDEF
    variable_18360 = UNDEF
    variable_18361 = UNDEF
    variable_18362 = UNDEF
    variable_18363 = UNDEF
    variable_18364 = UNDEF
    variable_18365 = UNDEF
    variable_18366 = UNDEF
    variable_18367 = UNDEF
    variable_18368 = UNDEF
    variable_18369 = UNDEF
    variable_18370 = UNDEF
    variable_18371 = UNDEF
    variable_18372 = UNDEF
    variable_18373 = UNDEF
    variable_18374 = UNDEF
    variable_18375 = UNDEF
    variable_18376 = UNDEF
    variable_18377 = UNDEF
    variable_18378 = UNDEF
    variable_18379 = UNDEF
    variable_18380 = UNDEF
    variable_18381 = UNDEF
    _t0 = mul(130.0, 196.0)
    variable_18349 = _t0
    _t1 = sar(variable_18347, 0.0)
    _t2 = band(_t1, 255.0)
    _t3 = shl(0.0, _t2)
    _t4 = sar(variable_18347, 8.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(16.0, _t5)
    _t7 = add(_t3, _t6)
    _t8 = sar(variable_18347, 16.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(8.0, _t9)
    _t11 = add(_t7, _t10)
    _t12 = sar(variable_18347, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(24.0, _t13)
    _t15 = add(_t11, _t14)
    variable_18350 = _t15
    variable_18351 = 229.0
    _t17 = lt(10.0, variable_18351)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 101.0
        variable_18351 = _t18
        _t16 = _t18
    variable_18352 = UNDEF
    variable_18353 = 60.0
    _t19 = mul(348.0, 512.0)
    variable_18354 = _t19
    _t20 = add(233.0, 149.0)
    variable_18355 = _t20
    variable_18356 = 34.0
    _t21 = leq(228.0, 215.0)
    if truthy(_t21):
        _t22 = 212.0
        variable_18353 = _t22
    _t24 = lt(101.0, 192.0)
    _t23 = _t24
    if truthy(_t23):
        _t25 = 65.0
        variable_18356 = _t25
        _t23 = _t25
    variable_18357 = UNDEF
    variable_18358 = UNDEF
    variable_18359 = UNDEF
    variable_18360 = 228.0
    variable_18361 = UNDEF
    _t26 = band(35648.0, variable_18348)
    _t27 = bnot(_t26)
    _t28 = band(_t27, variable_18348)
    _t29 = band(variable_18348, 35648.0)
    _t30 = bnot(_t29)
    _t31 = band(_t30, 35648.0)
    _t32 = bor(_t28, _t31)
    variable_18362 = _t32
    variable_18363 = UNDEF
    variable_18364 = UNDEF
    variable_18365 = UNDEF
    variable_18366 = UNDEF
    variable_18367 = 155.0
    _t34 = seq(6.0, variable_18367)
    _t33 = _t34
    if truthy(_t33):
        _t35 = 221.0
        variable_18367 = _t35
        _t33 = _t35
    variable_18368 = 9.0
    _t36 = JSObj()
    variable_18369 = _t36
    variable_18370 = 202.0
    _t37 = leq(211.0, 109.0)
    if truthy(_t37):
        _t38 = 237.0
        variable_18370 = _t38
    _t39 = leq(156.0, 200.0)
    if truthy(_t39):
        _t40 = 219.0
        variable_18368 = _t40
    _t41 = function_00172(variable_18350, variable_18362)
    variable_18371 = _t41
    _t42 = function_00065(variable_18350, variable_18362)
    variable_18372 = _t42
    _t43 = JSObj()
    variable_18373 = _t43
    _t44 = sub(62.0, 11.0)
    variable_18374 = _t44
    _t45 = JSObj()
    variable_18375 = _t45
    _t46 = bxor(variable_18371, variable_18372)
    _t47 = sar(_t46, 8.0)
    _t48 = band(_t47, 255.0)
    _t49 = shl(8.0, _t48)
    _t50 = bxor(variable_18371, variable_18372)
    _t51 = sar(_t50, 16.0)
    _t52 = band(_t51, 255.0)
    _t53 = shl(16.0, _t52)
    _t54 = add(_t49, _t53)
    _t55 = bxor(variable_18371, variable_18372)
    _t56 = sar(_t55, 24.0)
    _t57 = band(_t56, 255.0)
    _t58 = shl(24.0, _t57)
    _t59 = add(_t54, _t58)
    _t60 = bxor(variable_18371, variable_18372)
    _t61 = sar(_t60, 0.0)
    _t62 = band(_t61, 255.0)
    _t63 = shl(0.0, _t62)
    _t64 = add(_t59, _t63)
    variable_18376 = _t64
    variable_18377 = UNDEF
    variable_18378 = UNDEF
    variable_18379 = UNDEF
    variable_18380 = UNDEF
    _t65 = sub(150.0, 52.0)
    variable_18381 = _t65
    return variable_18376
    return UNDEF


# ---- function_00228 (ejpSVPkUJ.js:30701) ----
def function_00228(variable_12292=UNDEF, variable_12293=UNDEF, variable_12294=UNDEF, *_extra):  # JS ignores extra args
    variable_12295 = UNDEF
    variable_12296 = UNDEF
    variable_12297 = UNDEF
    variable_12298 = UNDEF
    variable_12299 = UNDEF
    variable_12300 = UNDEF
    variable_12301 = UNDEF
    variable_12302 = UNDEF
    variable_12303 = UNDEF
    variable_12304 = UNDEF
    variable_12305 = UNDEF
    variable_12306 = UNDEF
    variable_12307 = UNDEF
    variable_12308 = UNDEF
    variable_12309 = UNDEF
    variable_12310 = UNDEF
    variable_12311 = UNDEF
    variable_12312 = UNDEF
    variable_12313 = UNDEF
    variable_12314 = UNDEF
    variable_12315 = UNDEF
    variable_12316 = UNDEF
    variable_12317 = UNDEF
    variable_12318 = UNDEF
    variable_12319 = UNDEF
    variable_12320 = UNDEF
    variable_12321 = UNDEF
    variable_12322 = UNDEF
    variable_12323 = UNDEF
    variable_12324 = UNDEF
    variable_12325 = UNDEF
    variable_12326 = UNDEF
    variable_12327 = UNDEF
    variable_12328 = UNDEF
    variable_12329 = UNDEF
    variable_12330 = UNDEF
    variable_12331 = UNDEF
    variable_12332 = UNDEF
    _t0 = add(81.0, 50.0)
    variable_12295 = _t0
    variable_12296 = 172.0
    _t2 = seq(variable_12296, 5.0)
    _t1 = _t2
    if truthy(_t1):
        _t3 = 131.0
        variable_12296 = _t3
        _t1 = _t3
    _t4 = sar(variable_12292, 16.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(8.0, _t5)
    _t7 = sar(variable_12292, 0.0)
    _t8 = band(_t7, 255.0)
    _t9 = shl(0.0, _t8)
    _t10 = add(_t6, _t9)
    _t11 = sar(variable_12292, 24.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(16.0, _t12)
    _t14 = add(_t10, _t13)
    _t15 = sar(variable_12292, 8.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(24.0, _t16)
    _t18 = add(_t14, _t17)
    variable_12297 = _t18
    variable_12298 = 19.0
    variable_12299 = 131.0
    _t19 = leq(240.0, 239.0)
    if truthy(_t19):
        _t20 = 207.0
        variable_12299 = _t20
    variable_12300 = 174.0
    _t21 = sub(41.0, 244.0)
    variable_12301 = _t21
    variable_12302 = 44.0
    _t23 = seq(196.0, 66.0)
    _t22 = _t23
    if truthy(_t22):
        _t24 = 72.0
        variable_12302 = _t24
        _t22 = _t24
    variable_12303 = 23.0
    _t25 = leq(5.0, variable_12303)
    if truthy(_t25):
        _t26 = 160.0
        variable_12303 = _t26
    _t27 = lt(9.0, variable_12300)
    if truthy(_t27):
        _t28 = 67.0
        variable_12300 = _t28
    variable_12304 = UNDEF
    variable_12305 = UNDEF
    _t29 = sar(variable_12293, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(16.0, _t30)
    _t32 = sar(variable_12293, 16.0)
    _t33 = band(_t32, 255.0)
    _t34 = shl(0.0, _t33)
    _t35 = add(_t31, _t34)
    _t36 = sar(variable_12293, 24.0)
    _t37 = band(_t36, 255.0)
    _t38 = shl(24.0, _t37)
    _t39 = add(_t35, _t38)
    _t40 = sar(variable_12293, 8.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(8.0, _t41)
    _t43 = add(_t39, _t42)
    variable_12306 = _t43
    _t44 = add(variable_12294, 47822.0)
    _t45 = mul(_t44, 1664525.0)
    _t46 = add(1013904223.0, _t45)
    _t47 = mod(_t46, 4294967296.0)
    variable_12307 = _t47
    _t48 = function_00214(variable_12297, variable_12306, variable_12307, variable_12297, variable_12306)
    variable_12308 = _t48
    variable_12309 = 68.0
    variable_12310 = 40.0
    _t49 = leq(175.0, 223.0)
    if truthy(_t49):
        _t50 = 63.0
        variable_12309 = _t50
    variable_12311 = 136.0
    variable_12312 = UNDEF
    variable_12313 = UNDEF
    variable_12314 = UNDEF
    variable_12315 = UNDEF
    variable_12316 = 148.0
    _t52 = lt(13.0, variable_12316)
    _t51 = _t52
    if truthy(_t51):
        _t53 = 189.0
        variable_12316 = _t53
        _t51 = _t53
    _t54 = leq(244.0, 254.0)
    if truthy(_t54):
        _t55 = 16.0
        variable_12311 = _t55
    _t57 = le(5.0, variable_12310)
    _t56 = _t57
    if truthy(_t56):
        _t58 = 63.0
        variable_12310 = _t58
        _t56 = _t58
    variable_12317 = 135.0
    _t60 = lt(9.0, variable_12317)
    _t59 = _t60
    if truthy(_t59):
        _t61 = 190.0
        variable_12317 = _t61
        _t59 = _t61
    variable_12318 = UNDEF
    _t62 = add(132.0, 139.0)
    variable_12319 = _t62
    variable_12320 = 238.0
    variable_12321 = 225.0
    _t64 = leq(112.0, 236.0)
    _t63 = _t64
    if truthy(_t63):
        _t65 = 157.0
        variable_12321 = _t65
        _t63 = _t65
    _t67 = lt(65.0, 12.0)
    _t66 = _t67
    if truthy(_t66):
        _t68 = 189.0
        variable_12320 = _t68
        _t66 = _t68
    variable_12322 = UNDEF
    variable_12323 = UNDEF
    variable_12324 = UNDEF
    variable_12325 = UNDEF
    _t69 = function_00740(variable_12307, variable_12297, variable_12306, variable_12307)
    variable_12326 = _t69
    variable_12327 = 177.0
    variable_12328 = 251.0
    _t70 = mul(9.0, 4.0)
    variable_12329 = _t70
    _t72 = seq(89.0, 148.0)
    _t71 = _t72
    if truthy(_t71):
        _t73 = 172.0
        variable_12328 = _t73
        _t71 = _t73
    _t74 = bxor(variable_12308, variable_12326)
    _t75 = add(12207.0, _t74)
    _t76 = mul(_t75, 2147483629.0)
    _t77 = add(_t76, 2147483587.0)
    _t78 = mod(_t77, 2147483647.0)
    variable_12330 = _t78
    variable_12331 = UNDEF
    variable_12332 = UNDEF
    return variable_12330
    return UNDEF


# ---- function_00815 (ejpSVPkUJ.js:87594) ----
def function_00815(variable_20063=UNDEF, variable_20064=UNDEF, variable_20065=UNDEF, variable_20066=UNDEF, variable_20067=UNDEF, *_extra):  # JS ignores extra args
    variable_20068 = UNDEF
    variable_20069 = UNDEF
    variable_20070 = UNDEF
    variable_20071 = UNDEF
    variable_20072 = UNDEF
    variable_20073 = UNDEF
    variable_20074 = UNDEF
    variable_20075 = UNDEF
    variable_20076 = UNDEF
    variable_20077 = UNDEF
    variable_20078 = UNDEF
    variable_20079 = UNDEF
    variable_20080 = UNDEF
    variable_20081 = UNDEF
    variable_20082 = UNDEF
    variable_20083 = UNDEF
    _t0 = add(60143.0, variable_20063)
    _t1 = mul(2147483629.0, _t0)
    _t2 = add(2147483587.0, _t1)
    _t3 = mod(_t2, 2147483647.0)
    variable_20068 = _t3
    _t4 = bxor(57016.0, variable_20064)
    variable_20069 = _t4
    _t5 = add(variable_20065, 15238.0)
    _t6 = mul(1664525.0, _t5)
    _t7 = add(_t6, 1013904223.0)
    _t8 = mod(_t7, 4294967296.0)
    variable_20070 = _t8
    _t9 = add(variable_20066, 50142.0)
    _t10 = mul(214013.0, _t9)
    _t11 = add(2531011.0, _t10)
    _t12 = mod(_t11, 4294967296.0)
    variable_20071 = _t12
    variable_20072 = 89.0
    _t13 = leq(variable_20072, 7.0)
    if truthy(_t13):
        _t14 = 153.0
        variable_20072 = _t14
    _t15 = add(variable_20067, 34115.0)
    _t16 = mod(_t15, 65534.0)
    variable_20073 = _t16
    _t17 = function_00538(variable_20068, variable_20069, variable_20070, variable_20071, variable_20073)
    variable_20074 = _t17
    variable_20075 = 80.0
    _t19 = le(14.0, 225.0)
    _t18 = _t19
    if truthy(_t18):
        _t20 = 42.0
        variable_20075 = _t20
        _t18 = _t20
    _t21 = shl(345.0, 2.0)
    variable_20076 = _t21
    _t22 = function_00085(variable_20068, variable_20069)
    variable_20077 = _t22
    _t23 = bxor(variable_20074, variable_20077)
    _t24 = add(19537.0, _t23)
    _t25 = mul(1103515245.0, _t24)
    _t26 = add(12345.0, _t25)
    _t27 = mod(_t26, 2147483648.0)
    variable_20078 = _t27
    variable_20079 = 2.0
    variable_20080 = 102.0
    variable_20081 = 125.0
    _t29 = leq(variable_20080, 0.0)
    _t28 = _t29
    if truthy(_t28):
        _t30 = 149.0
        variable_20080 = _t30
        _t28 = _t30
    variable_20082 = 154.0
    _t31 = sub(99.0, 32.0)
    variable_20083 = _t31
    _t32 = le(30.0, 93.0)
    if truthy(_t32):
        _t33 = 72.0
        variable_20081 = _t33
    _t34 = seq(246.0, 48.0)
    if truthy(_t34):
        _t35 = 83.0
        variable_20079 = _t35
    return variable_20078
    return UNDEF


# ---- function_00160 (ejpSVPkUJ.js:12583) ----
def function_00160(variable_10899=UNDEF, variable_10900=UNDEF, variable_10901=UNDEF, *_extra):  # JS ignores extra args
    variable_10902 = UNDEF
    variable_10903 = UNDEF
    variable_10904 = UNDEF
    variable_10905 = UNDEF
    variable_10906 = UNDEF
    variable_10907 = UNDEF
    variable_10908 = UNDEF
    variable_10909 = UNDEF
    variable_10910 = UNDEF
    variable_10911 = UNDEF
    variable_10912 = UNDEF
    variable_10913 = UNDEF
    variable_10914 = UNDEF
    variable_10915 = UNDEF
    variable_10916 = UNDEF
    variable_10917 = UNDEF
    variable_10918 = UNDEF
    variable_10919 = UNDEF
    variable_10920 = UNDEF
    variable_10921 = UNDEF
    variable_10922 = UNDEF
    variable_10923 = UNDEF
    variable_10924 = UNDEF
    variable_10925 = UNDEF
    variable_10926 = UNDEF
    variable_10927 = UNDEF
    variable_10928 = UNDEF
    variable_10929 = UNDEF
    variable_10930 = UNDEF
    variable_10931 = UNDEF
    variable_10932 = UNDEF
    variable_10933 = UNDEF
    _t0 = band(variable_10899, 11673.0)
    _t1 = bnot(_t0)
    _t2 = bor(11673.0, variable_10899)
    _t3 = band(_t1, _t2)
    variable_10902 = _t3
    _t4 = add(41.0, 178.0)
    variable_10903 = _t4
    variable_10904 = UNDEF
    variable_10905 = UNDEF
    variable_10906 = UNDEF
    _t5 = mul(239.0, 175.0)
    variable_10907 = _t5
    variable_10908 = UNDEF
    _t6 = bxor(63967.0, variable_10900)
    variable_10909 = _t6
    variable_10910 = UNDEF
    variable_10911 = UNDEF
    variable_10912 = UNDEF
    variable_10913 = UNDEF
    _t7 = add(variable_10901, 28246.0)
    _t8 = mul(_t7, 2147483629.0)
    _t9 = add(_t8, 2147483587.0)
    _t10 = mod(_t9, 2147483647.0)
    variable_10914 = _t10
    _t11 = function_00117(variable_10902, variable_10909, variable_10914, variable_10902, variable_10909, variable_10914)
    variable_10915 = _t11
    _t12 = function_00128(variable_10902, variable_10909)
    variable_10916 = _t12
    variable_10917 = 142.0
    variable_10918 = UNDEF
    variable_10919 = UNDEF
    variable_10920 = UNDEF
    variable_10921 = UNDEF
    _t13 = sub(226.0, 172.0)
    variable_10922 = _t13
    _t14 = seq(7.0, variable_10917)
    if truthy(_t14):
        _t15 = 252.0
        variable_10917 = _t15
    variable_10923 = 156.0
    _t17 = lt(14.0, variable_10923)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 132.0
        variable_10923 = _t18
        _t16 = _t18
    _t19 = bor(101.0, variable_10915)
    _t20 = band(variable_10915, 101.0)
    _t21 = bnot(_t20)
    _t22 = band(_t19, _t21)
    variable_10924 = _t22
    variable_10925 = UNDEF
    variable_10926 = UNDEF
    variable_10927 = UNDEF
    variable_10928 = UNDEF
    variable_10929 = 226.0
    variable_10930 = 253.0
    variable_10931 = UNDEF
    _t23 = leq(variable_10930, 10.0)
    if truthy(_t23):
        _t24 = 91.0
        variable_10930 = _t24
    variable_10932 = 176.0
    _t26 = seq(231.0, 247.0)
    _t25 = _t26
    if truthy(_t25):
        _t27 = 67.0
        variable_10932 = _t27
        _t25 = _t27
    _t28 = JSObj()
    variable_10933 = _t28
    return variable_10924
    return UNDEF


# ---- function_00753 (ejpSVPkUJ.js:74462) ----
def function_00753(variable_16817=UNDEF, variable_16818=UNDEF, variable_16819=UNDEF, variable_16820=UNDEF, *_extra):  # JS ignores extra args
    variable_16821 = UNDEF
    variable_16822 = UNDEF
    variable_16823 = UNDEF
    _t0 = R.w._34(R.state2_ptr, variable_16817, variable_16818, variable_16819, variable_16820)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = function_00756(_t1, _t2, _t3)
    variable_16821 = _t4
    _t5 = ld(R.state2, 3.0)
    _t6 = ld(R.state2, 0.0)
    _t7 = ld(R.state2, 1.0)
    _t8 = ld(R.state2, 2.0)
    _t9 = function_00163(_t5, _t6, _t7, _t8)
    variable_16822 = _t9
    _t10 = bxor(variable_16821, variable_16822)
    _t11 = add(87.0, _t10)
    _t12 = mul(48271.0, _t11)
    _t13 = add(_t12, 0.0)
    _t14 = mod(_t13, 2147483647.0)
    variable_16823 = _t14
    return variable_16823
    return UNDEF


# ---- function_00756 (ejpSVPkUJ.js:74617) ----
def function_00756(variable_16911=UNDEF, variable_16912=UNDEF, variable_16913=UNDEF, *_extra):  # JS ignores extra args
    variable_16914 = UNDEF
    variable_16915 = UNDEF
    variable_16916 = UNDEF
    _t0 = R.w._35(R.state2_ptr, variable_16911, variable_16912, variable_16913)
    _t1 = ld(R.state2, 0.0)
    _t2 = ld(R.state2, 1.0)
    _t3 = ld(R.state2, 2.0)
    _t4 = ld(R.state2, 0.0)
    _t5 = ld(R.state2, 1.0)
    _t6 = function_00235(_t1, _t2, _t3, _t4, _t5)
    variable_16914 = _t6
    _t7 = ld(R.state2, 2.0)
    _t8 = ld(R.state2, 0.0)
    _t9 = ld(R.state2, 1.0)
    _t10 = ld(R.state2, 2.0)
    _t11 = ld(R.state2, 0.0)
    _t12 = function_00020(_t7, _t8, _t9, _t10, _t11)
    variable_16915 = _t12
    _t13 = bxor(variable_16914, variable_16915)
    _t14 = sar(_t13, 8.0)
    _t15 = band(_t14, 255.0)
    _t16 = shl(8.0, _t15)
    _t17 = bxor(variable_16914, variable_16915)
    _t18 = sar(_t17, 0.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(0.0, _t19)
    _t21 = add(_t16, _t20)
    _t22 = bxor(variable_16914, variable_16915)
    _t23 = sar(_t22, 16.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(24.0, _t24)
    _t26 = add(_t21, _t25)
    _t27 = bxor(variable_16914, variable_16915)
    _t28 = sar(_t27, 24.0)
    _t29 = band(_t28, 255.0)
    _t30 = shl(16.0, _t29)
    _t31 = add(_t26, _t30)
    variable_16916 = _t31
    return variable_16916
    return UNDEF


# ---- function_00169 (ejpSVPkUJ.js:12890) ----
def function_00169(variable_11086=UNDEF, variable_11087=UNDEF, variable_11088=UNDEF, *_extra):  # JS ignores extra args
    variable_11089 = UNDEF
    variable_11090 = UNDEF
    variable_11091 = UNDEF
    variable_11092 = UNDEF
    variable_11093 = UNDEF
    variable_11094 = UNDEF
    variable_11095 = UNDEF
    variable_11096 = UNDEF
    variable_11097 = UNDEF
    variable_11098 = UNDEF
    variable_11099 = UNDEF
    variable_11100 = UNDEF
    variable_11101 = UNDEF
    _t0 = band(21534.0, variable_11086)
    _t1 = bnot(_t0)
    _t2 = band(_t1, variable_11086)
    _t3 = band(variable_11086, 21534.0)
    _t4 = bnot(_t3)
    _t5 = band(_t4, 21534.0)
    _t6 = bor(_t2, _t5)
    variable_11089 = _t6
    _t7 = add(41464.0, variable_11087)
    _t8 = mul(1103515245.0, _t7)
    _t9 = add(_t8, 12345.0)
    _t10 = mod(_t9, 2147483648.0)
    variable_11090 = _t10
    _t11 = sar(variable_11088, 24.0)
    _t12 = band(_t11, 255.0)
    _t13 = shl(8.0, _t12)
    _t14 = sar(variable_11088, 0.0)
    _t15 = band(_t14, 255.0)
    _t16 = shl(0.0, _t15)
    _t17 = add(_t13, _t16)
    _t18 = sar(variable_11088, 16.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(16.0, _t19)
    _t21 = add(_t17, _t20)
    _t22 = sar(variable_11088, 8.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = add(_t21, _t24)
    variable_11091 = _t25
    variable_11092 = UNDEF
    variable_11093 = UNDEF
    variable_11094 = UNDEF
    _t26 = shl(375.0, 9.0)
    variable_11095 = _t26
    _t27 = function_00128(variable_11089, variable_11090)
    variable_11096 = _t27
    _t28 = function_00172(variable_11091, variable_11089)
    variable_11097 = _t28
    _t29 = bxor(53508.0, variable_11096)
    variable_11098 = _t29
    variable_11099 = 55.0
    variable_11100 = 68.0
    _t30 = leq(7.0, variable_11099)
    if truthy(_t30):
        _t31 = 242.0
        variable_11099 = _t31
    _t33 = lt(13.0, variable_11100)
    _t32 = _t33
    if truthy(_t32):
        _t34 = 243.0
        variable_11100 = _t34
        _t32 = _t34
    variable_11101 = 169.0
    _t36 = seq(130.0, 161.0)
    _t35 = _t36
    if truthy(_t35):
        _t37 = 203.0
        variable_11101 = _t37
        _t35 = _t37
    return variable_11098
    return UNDEF


# ---- function_00168 (ejpSVPkUJ.js:12849) ----
def function_00168(variable_11048=UNDEF, variable_11049=UNDEF, variable_11050=UNDEF, variable_11051=UNDEF, variable_11052=UNDEF, variable_11053=UNDEF, *_extra):  # JS ignores extra args
    variable_11054 = UNDEF
    variable_11055 = UNDEF
    variable_11056 = UNDEF
    variable_11057 = UNDEF
    variable_11058 = UNDEF
    variable_11059 = UNDEF
    variable_11060 = UNDEF
    variable_11061 = UNDEF
    variable_11062 = UNDEF
    variable_11063 = UNDEF
    variable_11064 = UNDEF
    variable_11065 = UNDEF
    variable_11066 = UNDEF
    variable_11067 = UNDEF
    variable_11068 = UNDEF
    variable_11069 = UNDEF
    variable_11070 = UNDEF
    variable_11071 = UNDEF
    variable_11072 = UNDEF
    variable_11073 = UNDEF
    variable_11074 = UNDEF
    variable_11075 = UNDEF
    variable_11076 = UNDEF
    variable_11077 = UNDEF
    variable_11078 = UNDEF
    variable_11079 = UNDEF
    variable_11080 = UNDEF
    variable_11081 = UNDEF
    variable_11082 = UNDEF
    variable_11083 = UNDEF
    variable_11084 = UNDEF
    variable_11085 = UNDEF
    _t0 = math_floor(UNDEF)
    variable_11054 = _t0
    variable_11055 = UNDEF
    variable_11056 = UNDEF
    _t1 = band(298.0, variable_11048)
    _t2 = bnot(_t1)
    _t3 = band(_t2, variable_11048)
    _t4 = band(variable_11048, 298.0)
    _t5 = bnot(_t4)
    _t6 = band(_t5, 298.0)
    _t7 = bor(_t3, _t6)
    variable_11057 = _t7
    _t8 = add(variable_11049, 62380.0)
    _t9 = mul(_t8, 2147483629.0)
    _t10 = add(_t9, 2147483587.0)
    _t11 = mod(_t10, 2147483647.0)
    variable_11058 = _t11
    variable_11059 = UNDEF
    variable_11060 = 191.0
    _t13 = leq(7.0, variable_11060)
    _t12 = _t13
    if truthy(_t12):
        _t14 = 174.0
        variable_11060 = _t14
        _t12 = _t14
    _t15 = sar(variable_11050, 16.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(8.0, _t16)
    _t18 = sar(variable_11050, 24.0)
    _t19 = band(_t18, 255.0)
    _t20 = shl(0.0, _t19)
    _t21 = add(_t17, _t20)
    _t22 = sar(variable_11050, 0.0)
    _t23 = band(_t22, 255.0)
    _t24 = shl(24.0, _t23)
    _t25 = add(_t21, _t24)
    _t26 = sar(variable_11050, 8.0)
    _t27 = band(_t26, 255.0)
    _t28 = shl(16.0, _t27)
    _t29 = add(_t25, _t28)
    variable_11061 = _t29
    _t30 = band(variable_11051, 1813.0)
    _t31 = bnot(_t30)
    _t32 = bor(1813.0, variable_11051)
    _t33 = band(_t31, _t32)
    variable_11062 = _t33
    _t34 = add(170.0, 245.0)
    variable_11063 = _t34
    variable_11064 = 191.0
    _t35 = seq(1.0, variable_11064)
    if truthy(_t35):
        _t36 = 93.0
        variable_11064 = _t36
    variable_11065 = 159.0
    _t37 = le(14.0, variable_11065)
    if truthy(_t37):
        _t38 = 72.0
        variable_11065 = _t38
    _t39 = band(variable_11052, 18499.0)
    _t40 = bnot(_t39)
    _t41 = band(_t40, variable_11052)
    _t42 = band(variable_11052, 18499.0)
    _t43 = bnot(_t42)
    _t44 = band(_t43, 18499.0)
    _t45 = bor(_t41, _t44)
    variable_11066 = _t45
    _t46 = band(43034.0, variable_11053)
    _t47 = bnot(_t46)
    _t48 = band(_t47, 43034.0)
    _t49 = band(43034.0, variable_11053)
    _t50 = bnot(_t49)
    _t51 = band(_t50, variable_11053)
    _t52 = bor(_t48, _t51)
    variable_11067 = _t52
    _t53 = function_00538(variable_11057, variable_11058, variable_11061, variable_11062, variable_11066)
    variable_11068 = _t53
    variable_11069 = 58.0
    variable_11070 = 133.0
    _t54 = mul(112.0, 109.0)
    variable_11071 = _t54
    _t56 = seq(167.0, 159.0)
    _t55 = _t56
    if truthy(_t55):
        _t57 = 28.0
        variable_11069 = _t57
        _t55 = _t57
    _t58 = lt(10.0, variable_11070)
    if truthy(_t58):
        _t59 = 102.0
        variable_11070 = _t59
    variable_11072 = UNDEF
    variable_11073 = UNDEF
    variable_11074 = UNDEF
    _t60 = function_00214(variable_11067, variable_11057, variable_11058, variable_11061, variable_11062)
    variable_11075 = _t60
    _t61 = mul(166.0, 103.0)
    variable_11076 = _t61
    variable_11077 = 206.0
    variable_11078 = UNDEF
    variable_11079 = UNDEF
    variable_11080 = UNDEF
    variable_11081 = UNDEF
    _t62 = leq(variable_11077, 1.0)
    if truthy(_t62):
        _t63 = 125.0
        variable_11077 = _t63
    variable_11082 = 54.0
    variable_11083 = 111.0
    _t64 = bor(variable_11068, 9302.0)
    _t65 = band(9302.0, variable_11068)
    _t66 = bnot(_t65)
    _t67 = band(_t64, _t66)
    variable_11084 = _t67
    _t68 = add(195.0, 201.0)
    variable_11085 = _t68
    return variable_11084
    return UNDEF


# ---- function_00162 (ejpSVPkUJ.js:12625) ----
def function_00162(variable_10938=UNDEF, variable_10939=UNDEF, variable_10940=UNDEF, variable_10941=UNDEF, variable_10942=UNDEF, *_extra):  # JS ignores extra args
    variable_10943 = UNDEF
    variable_10944 = UNDEF
    variable_10945 = UNDEF
    variable_10946 = UNDEF
    variable_10947 = UNDEF
    variable_10948 = UNDEF
    variable_10949 = UNDEF
    variable_10950 = UNDEF
    variable_10951 = UNDEF
    variable_10952 = UNDEF
    variable_10953 = UNDEF
    variable_10954 = UNDEF
    variable_10955 = UNDEF
    variable_10956 = UNDEF
    variable_10957 = UNDEF
    variable_10958 = UNDEF
    variable_10959 = UNDEF
    variable_10960 = UNDEF
    variable_10961 = UNDEF
    variable_10962 = UNDEF
    variable_10963 = UNDEF
    variable_10964 = UNDEF
    variable_10965 = UNDEF
    variable_10966 = UNDEF
    variable_10967 = UNDEF
    variable_10968 = UNDEF
    variable_10969 = UNDEF
    variable_10970 = UNDEF
    variable_10971 = UNDEF
    variable_10972 = UNDEF
    variable_10973 = UNDEF
    variable_10974 = UNDEF
    variable_10975 = UNDEF
    _t0 = JSObj()
    variable_10943 = _t0
    variable_10944 = 171.0
    _t2 = seq(254.0, 195.0)
    _t1 = _t2
    if truthy(_t1):
        _t3 = 240.0
        variable_10944 = _t3
        _t1 = _t3
    variable_10945 = 3.0
    _t4 = JSObj()
    variable_10946 = _t4
    _t5 = math_floor(UNDEF)
    variable_10947 = _t5
    _t6 = bor(variable_10938, 62570.0)
    _t7 = band(variable_10938, 62570.0)
    _t8 = bnot(_t7)
    _t9 = band(_t6, _t8)
    variable_10948 = _t9
    variable_10949 = UNDEF
    variable_10950 = UNDEF
    variable_10951 = UNDEF
    variable_10952 = UNDEF
    variable_10953 = UNDEF
    _t10 = band(variable_10939, 11501.0)
    _t11 = bnot(_t10)
    _t12 = band(_t11, 11501.0)
    _t13 = band(11501.0, variable_10939)
    _t14 = bnot(_t13)
    _t15 = band(_t14, variable_10939)
    _t16 = bor(_t12, _t15)
    variable_10954 = _t16
    variable_10955 = UNDEF
    variable_10956 = UNDEF
    variable_10957 = UNDEF
    variable_10958 = UNDEF
    _t17 = sar(variable_10940, 0.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(8.0, _t18)
    _t20 = sar(variable_10940, 16.0)
    _t21 = band(_t20, 255.0)
    _t22 = shl(24.0, _t21)
    _t23 = add(_t19, _t22)
    _t24 = sar(variable_10940, 24.0)
    _t25 = band(_t24, 255.0)
    _t26 = shl(0.0, _t25)
    _t27 = add(_t23, _t26)
    _t28 = sar(variable_10940, 8.0)
    _t29 = band(_t28, 255.0)
    _t30 = shl(16.0, _t29)
    _t31 = add(_t27, _t30)
    variable_10959 = _t31
    variable_10960 = UNDEF
    variable_10961 = UNDEF
    variable_10962 = UNDEF
    variable_10963 = UNDEF
    _t32 = bxor(variable_10941, 47510.0)
    variable_10964 = _t32
    variable_10965 = UNDEF
    variable_10966 = UNDEF
    variable_10967 = UNDEF
    _t33 = add(36828.0, variable_10942)
    _t34 = mul(_t33, 1664525.0)
    _t35 = add(_t34, 1013904223.0)
    _t36 = mod(_t35, 4294967296.0)
    variable_10968 = _t36
    _t37 = function_00172(variable_10948, variable_10954)
    variable_10969 = _t37
    variable_10970 = 30.0
    _t39 = leq(variable_10970, 6.0)
    _t38 = _t39
    if truthy(_t38):
        _t40 = 240.0
        variable_10970 = _t40
        _t38 = _t40
    _t41 = JSObj()
    variable_10971 = _t41
    variable_10972 = UNDEF
    _t42 = function_00195(variable_10959, variable_10964)
    variable_10973 = _t42
    _t43 = mul(240.0, 119.0)
    variable_10974 = _t43
    _t44 = band(58667.0, variable_10969)
    _t45 = bnot(_t44)
    _t46 = bor(58667.0, variable_10969)
    _t47 = band(_t45, _t46)
    variable_10975 = _t47
    return variable_10975
    return UNDEF


# ---- function_00740 (ejpSVPkUJ.js:74138) ----
def function_00740(variable_16688=UNDEF, variable_16689=UNDEF, variable_16690=UNDEF, variable_16691=UNDEF, *_extra):  # JS ignores extra args
    variable_16692 = UNDEF
    variable_16693 = UNDEF
    variable_16694 = UNDEF
    variable_16695 = UNDEF
    variable_16696 = UNDEF
    variable_16697 = UNDEF
    variable_16698 = UNDEF
    variable_16699 = UNDEF
    variable_16700 = UNDEF
    variable_16701 = UNDEF
    variable_16702 = UNDEF
    variable_16703 = UNDEF
    variable_16704 = UNDEF
    variable_16705 = UNDEF
    variable_16706 = UNDEF
    variable_16707 = UNDEF
    variable_16708 = UNDEF
    variable_16709 = UNDEF
    variable_16710 = UNDEF
    variable_16711 = UNDEF
    variable_16712 = UNDEF
    variable_16713 = UNDEF
    variable_16714 = UNDEF
    variable_16715 = UNDEF
    _t0 = add(82.0, 223.0)
    variable_16692 = _t0
    variable_16693 = 12.0
    variable_16694 = UNDEF
    variable_16695 = UNDEF
    variable_16696 = UNDEF
    _t2 = seq(226.0, 124.0)
    _t1 = _t2
    if truthy(_t1):
        _t3 = 88.0
        variable_16693 = _t3
        _t1 = _t3
    variable_16697 = 180.0
    _t5 = lt(107.0, 57.0)
    _t4 = _t5
    if truthy(_t4):
        _t6 = 124.0
        variable_16697 = _t6
        _t4 = _t6
    _t7 = band(24560.0, variable_16688)
    _t8 = bnot(_t7)
    _t9 = bor(24560.0, variable_16688)
    _t10 = band(_t8, _t9)
    variable_16698 = _t10
    variable_16699 = 220.0
    _t11 = sub(165.0, 193.0)
    variable_16700 = _t11
    _t12 = sar(variable_16689, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(24.0, _t13)
    _t15 = sar(variable_16689, 16.0)
    _t16 = band(_t15, 255.0)
    _t17 = shl(8.0, _t16)
    _t18 = add(_t14, _t17)
    _t19 = sar(variable_16689, 8.0)
    _t20 = band(_t19, 255.0)
    _t21 = shl(16.0, _t20)
    _t22 = add(_t18, _t21)
    _t23 = sar(variable_16689, 0.0)
    _t24 = band(_t23, 255.0)
    _t25 = shl(0.0, _t24)
    _t26 = add(_t22, _t25)
    variable_16701 = _t26
    _t27 = sar(variable_16690, 8.0)
    _t28 = band(_t27, 255.0)
    _t29 = shl(8.0, _t28)
    _t30 = sar(variable_16690, 16.0)
    _t31 = band(_t30, 255.0)
    _t32 = shl(24.0, _t31)
    _t33 = add(_t29, _t32)
    _t34 = sar(variable_16690, 0.0)
    _t35 = band(_t34, 255.0)
    _t36 = shl(16.0, _t35)
    _t37 = add(_t33, _t36)
    _t38 = sar(variable_16690, 24.0)
    _t39 = band(_t38, 255.0)
    _t40 = shl(0.0, _t39)
    _t41 = add(_t37, _t40)
    variable_16702 = _t41
    _t42 = bor(20490.0, variable_16691)
    _t43 = band(variable_16691, 20490.0)
    _t44 = bnot(_t43)
    _t45 = band(_t42, _t44)
    variable_16703 = _t45
    _t46 = math_floor(UNDEF)
    variable_16704 = _t46
    variable_16705 = 99.0
    _t47 = leq(101.0, 225.0)
    if truthy(_t47):
        _t48 = 59.0
        variable_16705 = _t48
    _t49 = JSObj()
    variable_16706 = _t49
    _t50 = function_00130(variable_16698, variable_16701)
    variable_16707 = _t50
    _t51 = function_00213(variable_16702, variable_16703, variable_16698, variable_16701)
    variable_16708 = _t51
    variable_16709 = 32.0
    variable_16710 = UNDEF
    variable_16711 = UNDEF
    variable_16712 = UNDEF
    variable_16713 = UNDEF
    variable_16714 = 113.0
    _t53 = seq(8.0, variable_16714)
    _t52 = _t53
    if truthy(_t52):
        _t54 = 85.0
        variable_16714 = _t54
        _t52 = _t54
    _t56 = seq(6.0, variable_16709)
    _t55 = _t56
    if truthy(_t55):
        _t57 = 181.0
        variable_16709 = _t57
        _t55 = _t57
    _t58 = bxor(variable_16707, variable_16708)
    _t59 = add(54447.0, _t58)
    _t60 = mul(22695477.0, _t59)
    _t61 = add(1.0, _t60)
    _t62 = mod(_t61, 4294967296.0)
    variable_16715 = _t62
    return variable_16715
    return UNDEF


# ---- function_00117 (ejpSVPkUJ.js:8759) ----
def function_00117(variable_09501=UNDEF, variable_09502=UNDEF, variable_09503=UNDEF, variable_09504=UNDEF, variable_09505=UNDEF, variable_09506=UNDEF, *_extra):  # JS ignores extra args
    variable_09507 = UNDEF
    variable_09508 = UNDEF
    variable_09509 = UNDEF
    variable_09510 = UNDEF
    variable_09511 = UNDEF
    variable_09512 = UNDEF
    variable_09513 = UNDEF
    variable_09514 = UNDEF
    variable_09515 = UNDEF
    variable_09516 = UNDEF
    variable_09517 = UNDEF
    variable_09518 = UNDEF
    variable_09519 = UNDEF
    variable_09520 = UNDEF
    variable_09521 = UNDEF
    variable_09522 = UNDEF
    variable_09523 = UNDEF
    variable_09524 = UNDEF
    variable_09525 = UNDEF
    variable_09526 = UNDEF
    variable_09527 = UNDEF
    variable_09528 = UNDEF
    variable_09529 = UNDEF
    variable_09530 = UNDEF
    variable_09531 = UNDEF
    variable_09532 = UNDEF
    variable_09533 = UNDEF
    variable_09534 = UNDEF
    variable_09535 = UNDEF
    variable_09536 = UNDEF
    variable_09537 = UNDEF
    variable_09538 = UNDEF
    variable_09539 = UNDEF
    variable_09507 = UNDEF
    variable_09508 = 189.0
    variable_09509 = 206.0
    _t0 = seq(118.0, 11.0)
    if truthy(_t0):
        _t1 = 17.0
        variable_09509 = _t1
    _t2 = seq(variable_09508, 7.0)
    if truthy(_t2):
        _t3 = 141.0
        variable_09508 = _t3
    _t4 = add(variable_09501, 59756.0)
    _t5 = mul(_t4, 2147483629.0)
    _t6 = add(2147483587.0, _t5)
    _t7 = mod(_t6, 2147483647.0)
    variable_09510 = _t7
    _t8 = band(28988.0, variable_09502)
    _t9 = bnot(_t8)
    _t10 = bor(28988.0, variable_09502)
    _t11 = band(_t9, _t10)
    variable_09511 = _t11
    _t12 = add(56011.0, variable_09503)
    _t13 = mod(_t12, 65298.0)
    variable_09512 = _t13
    _t14 = sar(variable_09504, 8.0)
    _t15 = band(_t14, 255.0)
    _t16 = shl(0.0, _t15)
    _t17 = sar(variable_09504, 16.0)
    _t18 = band(_t17, 255.0)
    _t19 = shl(24.0, _t18)
    _t20 = add(_t16, _t19)
    _t21 = sar(variable_09504, 0.0)
    _t22 = band(_t21, 255.0)
    _t23 = shl(16.0, _t22)
    _t24 = add(_t20, _t23)
    _t25 = sar(variable_09504, 24.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(8.0, _t26)
    _t28 = add(_t24, _t27)
    variable_09513 = _t28
    _t29 = sar(variable_09505, 0.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(8.0, _t30)
    _t32 = sar(variable_09505, 24.0)
    _t33 = band(_t32, 255.0)
    _t34 = shl(24.0, _t33)
    _t35 = add(_t31, _t34)
    _t36 = sar(variable_09505, 16.0)
    _t37 = band(_t36, 255.0)
    _t38 = shl(0.0, _t37)
    _t39 = add(_t35, _t38)
    _t40 = sar(variable_09505, 8.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(16.0, _t41)
    _t43 = add(_t39, _t42)
    variable_09514 = _t43
    _t44 = bxor(variable_09506, 60093.0)
    variable_09515 = _t44
    _t45 = function_00195(variable_09510, variable_09511)
    variable_09516 = _t45
    variable_09517 = 252.0
    variable_09518 = 254.0
    variable_09519 = 7.0
    _t47 = le(10.0, variable_09518)
    _t46 = _t47
    if truthy(_t46):
        _t48 = 112.0
        variable_09518 = _t48
        _t46 = _t48
    variable_09520 = UNDEF
    variable_09521 = UNDEF
    variable_09522 = UNDEF
    _t49 = math_floor(UNDEF)
    variable_09523 = _t49
    _t50 = mul(8.0, 149.0)
    variable_09524 = _t50
    _t51 = mul(193.0, 163.0)
    variable_09525 = _t51
    variable_09526 = 24.0
    _t52 = JSObj()
    variable_09527 = _t52
    _t54 = leq(variable_09526, 9.0)
    _t53 = _t54
    if truthy(_t53):
        _t55 = 50.0
        variable_09526 = _t55
        _t53 = _t55
    variable_09528 = 41.0
    variable_09529 = 199.0
    _t57 = seq(variable_09528, 10.0)
    _t56 = _t57
    if truthy(_t56):
        _t58 = 51.0
        variable_09528 = _t58
        _t56 = _t58
    variable_09530 = UNDEF
    variable_09531 = UNDEF
    variable_09532 = UNDEF
    variable_09533 = UNDEF
    _t59 = math_floor(UNDEF)
    variable_09534 = _t59
    variable_09535 = 3.0
    _t61 = lt(6.0, variable_09535)
    _t60 = _t61
    if truthy(_t60):
        _t62 = 207.0
        variable_09535 = _t62
        _t60 = _t62
    variable_09536 = 170.0
    _t63 = lt(88.0, 121.0)
    if truthy(_t63):
        _t64 = 71.0
        variable_09536 = _t64
    _t65 = math_floor(UNDEF)
    variable_09537 = _t65
    _t67 = le(199.0, 150.0)
    _t66 = _t67
    if truthy(_t66):
        _t68 = 97.0
        variable_09529 = _t68
        _t66 = _t68
    _t69 = seq(82.0, 247.0)
    if truthy(_t69):
        _t70 = 157.0
        variable_09519 = _t70
    _t71 = function_00522(variable_09512, variable_09513, variable_09514, variable_09515, variable_09510)
    variable_09538 = _t71
    _t72 = bxor(variable_09516, 1826.0)
    variable_09539 = _t72
    return variable_09539
    return UNDEF


# ---- function_00128 (ejpSVPkUJ.js:9103) ----
def function_00128(variable_09585=UNDEF, variable_09586=UNDEF, *_extra):  # JS ignores extra args
    variable_09587 = UNDEF
    variable_09588 = UNDEF
    variable_09589 = UNDEF
    variable_09590 = UNDEF
    variable_09591 = UNDEF
    variable_09592 = UNDEF
    variable_09593 = UNDEF
    variable_09594 = UNDEF
    variable_09595 = UNDEF
    variable_09596 = UNDEF
    variable_09597 = UNDEF
    variable_09598 = UNDEF
    variable_09599 = UNDEF
    variable_09600 = UNDEF
    variable_09601 = UNDEF
    variable_09602 = UNDEF
    variable_09603 = UNDEF
    variable_09604 = UNDEF
    variable_09605 = UNDEF
    variable_09606 = UNDEF
    variable_09607 = UNDEF
    variable_09608 = UNDEF
    variable_09609 = UNDEF
    variable_09610 = UNDEF
    variable_09611 = UNDEF
    variable_09612 = UNDEF
    variable_09613 = UNDEF
    variable_09614 = UNDEF
    variable_09615 = UNDEF
    variable_09616 = UNDEF
    variable_09617 = UNDEF
    variable_09618 = UNDEF
    variable_09619 = UNDEF
    variable_09620 = UNDEF
    variable_09621 = UNDEF
    variable_09622 = UNDEF
    variable_09623 = UNDEF
    variable_09624 = UNDEF
    variable_09625 = UNDEF
    variable_09626 = UNDEF
    variable_09627 = UNDEF
    variable_09628 = UNDEF
    variable_09629 = UNDEF
    variable_09630 = UNDEF
    variable_09631 = UNDEF
    variable_09632 = UNDEF
    variable_09633 = UNDEF
    variable_09634 = UNDEF
    variable_09635 = UNDEF
    variable_09636 = UNDEF
    variable_09637 = UNDEF
    variable_09638 = UNDEF
    variable_09639 = UNDEF
    variable_09640 = UNDEF
    variable_09641 = UNDEF
    _t0 = add(32.0, 145.0)
    variable_09587 = _t0
    _t1 = add(182.0, 7.0)
    variable_09588 = _t1
    _t2 = sar(variable_09585, 24.0)
    _t3 = band(_t2, 255.0)
    _t4 = shl(24.0, _t3)
    _t5 = sar(variable_09585, 8.0)
    _t6 = band(_t5, 255.0)
    _t7 = shl(8.0, _t6)
    _t8 = add(_t4, _t7)
    _t9 = sar(variable_09585, 0.0)
    _t10 = band(_t9, 255.0)
    _t11 = shl(16.0, _t10)
    _t12 = add(_t8, _t11)
    _t13 = sar(variable_09585, 16.0)
    _t14 = band(_t13, 255.0)
    _t15 = shl(0.0, _t14)
    _t16 = add(_t12, _t15)
    variable_09589 = _t16
    variable_09590 = 125.0
    _t17 = sub(51.0, 24.0)
    variable_09591 = _t17
    _t18 = leq(0.0, variable_09590)
    if truthy(_t18):
        _t19 = 247.0
        variable_09590 = _t19
    _t20 = band(41328.0, variable_09586)
    _t21 = bnot(_t20)
    _t22 = bor(variable_09586, 41328.0)
    _t23 = band(_t21, _t22)
    variable_09592 = _t23
    variable_09593 = 132.0
    variable_09594 = 29.0
    _t25 = lt(7.0, variable_09594)
    _t24 = _t25
    if truthy(_t24):
        _t26 = 89.0
        variable_09594 = _t26
        _t24 = _t26
    variable_09595 = UNDEF
    variable_09596 = 233.0
    _t28 = seq(13.0, variable_09596)
    _t27 = _t28
    if truthy(_t27):
        _t29 = 95.0
        variable_09596 = _t29
        _t27 = _t29
    _t30 = le(2.0, variable_09593)
    if truthy(_t30):
        _t31 = 148.0
        variable_09593 = _t31
    variable_09597 = UNDEF
    variable_09598 = 121.0
    variable_09599 = 175.0
    _t33 = seq(39.0, 142.0)
    _t32 = _t33
    if truthy(_t32):
        _t34 = 94.0
        variable_09598 = _t34
        _t32 = _t34
    _t35 = math_floor(UNDEF)
    variable_09600 = _t35
    variable_09601 = 66.0
    _t37 = le(2.0, variable_09601)
    _t36 = _t37
    if truthy(_t36):
        _t38 = 105.0
        variable_09601 = _t38
        _t36 = _t38
    _t39 = leq(variable_09599, 10.0)
    if truthy(_t39):
        _t40 = 16.0
        variable_09599 = _t40
    variable_09602 = 106.0
    _t41 = add(1.0, 25.0)
    variable_09603 = _t41
    variable_09604 = 64.0
    _t42 = seq(variable_09602, 8.0)
    if truthy(_t42):
        _t43 = 217.0
        variable_09602 = _t43
    variable_09605 = 125.0
    variable_09606 = UNDEF
    variable_09607 = UNDEF
    variable_09608 = UNDEF
    variable_09609 = UNDEF
    _t44 = math_floor(UNDEF)
    variable_09610 = _t44
    _t45 = function_00157(variable_09589, variable_09592, variable_09589, variable_09592, variable_09589)
    variable_09611 = _t45
    _t46 = function_00707(variable_09592, variable_09589, variable_09592, variable_09589, variable_09592)
    variable_09612 = _t46
    variable_09613 = UNDEF
    _t47 = add(228.0, 96.0)
    variable_09614 = _t47
    _t48 = bxor(variable_09611, 6033.0)
    variable_09615 = _t48
    variable_09616 = UNDEF
    variable_09617 = UNDEF
    variable_09618 = UNDEF
    variable_09619 = 243.0
    variable_09620 = 143.0
    _t49 = leq(8.0, variable_09619)
    if truthy(_t49):
        _t50 = 202.0
        variable_09619 = _t50
    variable_09621 = UNDEF
    variable_09622 = UNDEF
    variable_09623 = 251.0
    variable_09624 = UNDEF
    variable_09625 = UNDEF
    variable_09626 = UNDEF
    variable_09627 = 158.0
    _t51 = add(234.0, 66.0)
    _t52 = shl(_t51, 9.0)
    variable_09628 = _t52
    _t53 = le(32.0, 137.0)
    if truthy(_t53):
        _t54 = 235.0
        variable_09627 = _t54
    variable_09629 = 200.0
    _t56 = leq(143.0, 118.0)
    _t55 = _t56
    if truthy(_t55):
        _t57 = 19.0
        variable_09629 = _t57
        _t55 = _t57
    variable_09630 = UNDEF
    variable_09631 = UNDEF
    variable_09632 = UNDEF
    variable_09633 = 30.0
    _t58 = seq(2.0, variable_09633)
    if truthy(_t58):
        _t59 = 136.0
        variable_09633 = _t59
    _t60 = JSObj()
    variable_09634 = _t60
    _t61 = JSObj()
    variable_09635 = _t61
    variable_09636 = UNDEF
    variable_09637 = UNDEF
    variable_09638 = UNDEF
    variable_09639 = UNDEF
    _t62 = mul(106.0, 190.0)
    variable_09640 = _t62
    _t64 = le(239.0, 31.0)
    _t63 = _t64
    if truthy(_t63):
        _t65 = 239.0
        variable_09623 = _t65
        _t63 = _t65
    _t67 = le(3.0, variable_09620)
    _t66 = _t67
    if truthy(_t66):
        _t68 = 237.0
        variable_09620 = _t68
        _t66 = _t68
    _t69 = math_floor(UNDEF)
    variable_09641 = _t69
    return variable_09615
    return UNDEF


# ---- function_00130 (ejpSVPkUJ.js:9210) ----
def function_00130(variable_09660=UNDEF, variable_09661=UNDEF, *_extra):  # JS ignores extra args
    variable_09662 = UNDEF
    variable_09663 = UNDEF
    variable_09664 = UNDEF
    variable_09665 = UNDEF
    variable_09666 = UNDEF
    variable_09667 = UNDEF
    variable_09668 = UNDEF
    variable_09669 = UNDEF
    variable_09670 = UNDEF
    variable_09671 = UNDEF
    variable_09672 = UNDEF
    variable_09673 = UNDEF
    variable_09674 = UNDEF
    variable_09675 = UNDEF
    variable_09676 = UNDEF
    variable_09677 = UNDEF
    variable_09678 = UNDEF
    variable_09679 = UNDEF
    variable_09680 = UNDEF
    variable_09681 = UNDEF
    variable_09682 = UNDEF
    variable_09683 = UNDEF
    variable_09684 = UNDEF
    variable_09685 = UNDEF
    variable_09686 = UNDEF
    variable_09687 = UNDEF
    variable_09688 = UNDEF
    variable_09689 = UNDEF
    variable_09690 = UNDEF
    variable_09691 = UNDEF
    _t0 = add(43803.0, variable_09660)
    _t1 = mul(22695477.0, _t0)
    _t2 = add(_t1, 1.0)
    _t3 = mod(_t2, 4294967296.0)
    variable_09662 = _t3
    variable_09663 = 23.0
    _t4 = leq(80.0, 153.0)
    if truthy(_t4):
        _t5 = 32.0
        variable_09663 = _t5
    _t6 = add(137.0, 227.0)
    _t7 = shl(_t6, 1.0)
    variable_09664 = _t7
    _t8 = JSObj()
    variable_09665 = _t8
    variable_09666 = 30.0
    _t10 = lt(11.0, variable_09666)
    _t9 = _t10
    if truthy(_t9):
        _t11 = 198.0
        variable_09666 = _t11
        _t9 = _t11
    variable_09667 = 17.0
    _t12 = add(variable_09661, 11808.0)
    _t13 = mul(1664525.0, _t12)
    _t14 = add(_t13, 1013904223.0)
    _t15 = mod(_t14, 4294967296.0)
    variable_09668 = _t15
    _t16 = function_00213(variable_09662, variable_09668, variable_09662, variable_09668)
    variable_09669 = _t16
    variable_09670 = UNDEF
    variable_09671 = UNDEF
    variable_09672 = UNDEF
    variable_09673 = UNDEF
    _t17 = add(231.0, 53.0)
    variable_09674 = _t17
    _t18 = function_00196(variable_09662, variable_09668, variable_09662, variable_09668, variable_09662, variable_09668)
    variable_09675 = _t18
    variable_09676 = 241.0
    _t19 = shl(174.0, 0.0)
    variable_09677 = _t19
    variable_09678 = 1.0
    _t21 = lt(variable_09678, 165.0)
    _t20 = _t21
    if truthy(_t20):
        _t22 = 90.0
        variable_09676 = _t22
        _t20 = _t22
    variable_09679 = 224.0
    variable_09680 = 233.0
    _t24 = leq(9.0, variable_09679)
    _t23 = _t24
    if truthy(_t23):
        _t25 = 185.0
        variable_09679 = _t25
        _t23 = _t25
    _t27 = le(4.0, variable_09680)
    _t26 = _t27
    if truthy(_t26):
        _t28 = 208.0
        variable_09680 = _t28
        _t26 = _t28
    variable_09681 = 208.0
    variable_09682 = 62.0
    _t29 = le(10.0, variable_09681)
    if truthy(_t29):
        _t30 = 216.0
        variable_09681 = _t30
    variable_09683 = 205.0
    _t31 = seq(237.0, 228.0)
    if truthy(_t31):
        _t32 = 247.0
        variable_09683 = _t32
    _t33 = add(139.0, 97.0)
    _t34 = shl(_t33, 5.0)
    variable_09684 = _t34
    _t36 = seq(89.0, 15.0)
    _t35 = _t36
    if truthy(_t35):
        _t37 = 34.0
        variable_09682 = _t37
        _t35 = _t37
    _t38 = band(43739.0, variable_09669)
    _t39 = bnot(_t38)
    _t40 = band(_t39, variable_09669)
    _t41 = band(variable_09669, 43739.0)
    _t42 = bnot(_t41)
    _t43 = band(_t42, 43739.0)
    _t44 = bor(_t40, _t43)
    variable_09685 = _t44
    _t45 = add(4.0, 114.0)
    _t46 = shl(_t45, 3.0)
    variable_09686 = _t46
    variable_09687 = 0.0
    variable_09688 = UNDEF
    variable_09689 = UNDEF
    variable_09690 = UNDEF
    variable_09691 = UNDEF
    return variable_09685
    return UNDEF


# ---- function_00213 (ejpSVPkUJ.js:25128) ----
def function_00213(variable_11965=UNDEF, variable_11966=UNDEF, variable_11967=UNDEF, variable_11968=UNDEF, *_extra):  # JS ignores extra args
    variable_11969 = UNDEF
    variable_11970 = UNDEF
    variable_11971 = UNDEF
    variable_11972 = UNDEF
    variable_11973 = UNDEF
    variable_11974 = UNDEF
    variable_11975 = UNDEF
    variable_11976 = UNDEF
    variable_11977 = UNDEF
    variable_11978 = UNDEF
    variable_11979 = UNDEF
    variable_11980 = UNDEF
    variable_11981 = UNDEF
    variable_11982 = UNDEF
    variable_11983 = UNDEF
    variable_11984 = UNDEF
    variable_11985 = UNDEF
    variable_11986 = UNDEF
    variable_11987 = UNDEF
    variable_11988 = UNDEF
    variable_11989 = UNDEF
    variable_11990 = UNDEF
    variable_11991 = UNDEF
    variable_11992 = UNDEF
    variable_11993 = UNDEF
    variable_11994 = UNDEF
    variable_11995 = UNDEF
    variable_11996 = UNDEF
    variable_11997 = UNDEF
    variable_11998 = UNDEF
    variable_11999 = UNDEF
    variable_12000 = UNDEF
    variable_12001 = UNDEF
    variable_12002 = UNDEF
    variable_12003 = UNDEF
    variable_12004 = UNDEF
    variable_12005 = UNDEF
    variable_12006 = UNDEF
    variable_12007 = UNDEF
    variable_12008 = UNDEF
    variable_12009 = UNDEF
    variable_12010 = UNDEF
    variable_12011 = UNDEF
    variable_12012 = UNDEF
    variable_12013 = UNDEF
    variable_12014 = UNDEF
    variable_12015 = UNDEF
    variable_12016 = UNDEF
    variable_12017 = UNDEF
    variable_12018 = UNDEF
    variable_12019 = UNDEF
    variable_12020 = UNDEF
    _t0 = add(47140.0, variable_11965)
    _t1 = mul(214013.0, _t0)
    _t2 = add(2531011.0, _t1)
    _t3 = mod(_t2, 4294967296.0)
    variable_11969 = _t3
    _t4 = add(variable_11966, 6955.0)
    _t5 = mul(214013.0, _t4)
    _t6 = add(_t5, 2531011.0)
    _t7 = mod(_t6, 4294967296.0)
    variable_11970 = _t7
    variable_11971 = UNDEF
    variable_11972 = UNDEF
    _t8 = bxor(variable_11967, 1509.0)
    variable_11973 = _t8
    variable_11974 = 93.0
    _t9 = leq(variable_11974, 5.0)
    if truthy(_t9):
        _t10 = 164.0
        variable_11974 = _t10
    _t11 = add(variable_11968, 1928.0)
    _t12 = mod(_t11, 65490.0)
    variable_11975 = _t12
    _t13 = function_00538(variable_11969, variable_11970, variable_11973, variable_11975, variable_11969)
    variable_11976 = _t13
    variable_11977 = UNDEF
    variable_11978 = UNDEF
    variable_11979 = UNDEF
    _t14 = math_floor(UNDEF)
    variable_11980 = _t14
    _t15 = JSObj()
    variable_11981 = _t15
    _t16 = add(2.0, 46.0)
    _t17 = shl(_t16, 14.0)
    variable_11982 = _t17
    _t18 = sub(25.0, 90.0)
    variable_11983 = _t18
    _t19 = function_00815(variable_11970, variable_11973, variable_11975, variable_11969, variable_11970)
    variable_11984 = _t19
    variable_11985 = 164.0
    _t20 = JSObj()
    variable_11986 = _t20
    variable_11987 = UNDEF
    variable_11988 = UNDEF
    variable_11989 = UNDEF
    _t21 = lt(7.0, variable_11985)
    if truthy(_t21):
        _t22 = 239.0
        variable_11985 = _t22
    _t23 = mul(11.0, 226.0)
    variable_11990 = _t23
    _t24 = bxor(variable_11976, variable_11984)
    _t25 = sar(_t24, 16.0)
    _t26 = band(_t25, 255.0)
    _t27 = shl(0.0, _t26)
    _t28 = bxor(variable_11976, variable_11984)
    _t29 = sar(_t28, 8.0)
    _t30 = band(_t29, 255.0)
    _t31 = shl(24.0, _t30)
    _t32 = add(_t27, _t31)
    _t33 = bxor(variable_11976, variable_11984)
    _t34 = sar(_t33, 0.0)
    _t35 = band(_t34, 255.0)
    _t36 = shl(8.0, _t35)
    _t37 = add(_t32, _t36)
    _t38 = bxor(variable_11976, variable_11984)
    _t39 = sar(_t38, 24.0)
    _t40 = band(_t39, 255.0)
    _t41 = shl(16.0, _t40)
    _t42 = add(_t37, _t41)
    variable_11991 = _t42
    _t43 = math_floor(UNDEF)
    variable_11992 = _t43
    variable_11993 = 154.0
    _t45 = seq(6.0, variable_11993)
    _t44 = _t45
    if truthy(_t44):
        _t46 = 203.0
        variable_11993 = _t46
        _t44 = _t46
    variable_11994 = 109.0
    _t47 = lt(142.0, 184.0)
    if truthy(_t47):
        _t48 = 67.0
        variable_11994 = _t48
    variable_11995 = 93.0
    variable_11996 = 151.0
    _t50 = leq(11.0, variable_11996)
    _t49 = _t50
    if truthy(_t49):
        _t51 = 63.0
        variable_11996 = _t51
        _t49 = _t51
    _t52 = add(11.0, 248.0)
    variable_11997 = _t52
    _t53 = le(93.0, 188.0)
    if truthy(_t53):
        _t54 = 156.0
        variable_11995 = _t54
    variable_11998 = 235.0
    _t56 = seq(176.0, 138.0)
    _t55 = _t56
    if truthy(_t55):
        _t57 = 33.0
        variable_11998 = _t57
        _t55 = _t57
    variable_11999 = 3.0
    _t58 = sub(227.0, 173.0)
    variable_12000 = _t58
    variable_12001 = 33.0
    _t60 = leq(variable_11999, 13.0)
    _t59 = _t60
    if truthy(_t59):
        _t61 = 195.0
        variable_11999 = _t61
        _t59 = _t61
    variable_12002 = UNDEF
    variable_12003 = UNDEF
    _t62 = math_floor(UNDEF)
    variable_12004 = _t62
    variable_12005 = 120.0
    _t64 = le(14.0, variable_12005)
    _t63 = _t64
    if truthy(_t63):
        _t65 = 131.0
        variable_12005 = _t65
        _t63 = _t65
    variable_12006 = 237.0
    variable_12007 = UNDEF
    _t66 = leq(73.0, 27.0)
    if truthy(_t66):
        _t67 = 216.0
        variable_12006 = _t67
    variable_12008 = UNDEF
    variable_12009 = UNDEF
    variable_12010 = UNDEF
    variable_12011 = UNDEF
    variable_12012 = UNDEF
    _t68 = JSObj()
    variable_12013 = _t68
    _t69 = math_floor(UNDEF)
    variable_12014 = _t69
    variable_12015 = 190.0
    _t70 = sub(175.0, 61.0)
    variable_12016 = _t70
    variable_12017 = 55.0
    _t72 = lt(2.0, variable_12017)
    _t71 = _t72
    if truthy(_t71):
        _t73 = 18.0
        variable_12017 = _t73
        _t71 = _t73
    _t74 = leq(57.0, 233.0)
    if truthy(_t74):
        _t75 = 174.0
        variable_12015 = _t75
    variable_12018 = 10.0
    _t76 = seq(2.0, variable_12018)
    if truthy(_t76):
        _t77 = 153.0
        variable_12018 = _t77
    _t78 = add(50.0, 86.0)
    variable_12019 = _t78
    _t79 = JSObj()
    variable_12020 = _t79
    _t80 = le(64.0, 155.0)
    if truthy(_t80):
        _t81 = 175.0
        variable_12001 = _t81
    return variable_11991
    return UNDEF


# ---- function_00522 (ejpSVPkUJ.js:61972) ----
def function_00522(variable_14544=UNDEF, variable_14545=UNDEF, variable_14546=UNDEF, variable_14547=UNDEF, variable_14548=UNDEF, *_extra):  # JS ignores extra args
    variable_14549 = UNDEF
    variable_14550 = UNDEF
    variable_14551 = UNDEF
    variable_14552 = UNDEF
    variable_14553 = UNDEF
    variable_14554 = UNDEF
    variable_14555 = UNDEF
    variable_14556 = UNDEF
    variable_14557 = UNDEF
    variable_14558 = UNDEF
    variable_14559 = UNDEF
    variable_14560 = UNDEF
    variable_14561 = UNDEF
    variable_14562 = UNDEF
    variable_14563 = UNDEF
    variable_14564 = UNDEF
    variable_14565 = UNDEF
    variable_14566 = UNDEF
    variable_14567 = UNDEF
    variable_14568 = UNDEF
    variable_14569 = UNDEF
    variable_14570 = UNDEF
    variable_14571 = UNDEF
    variable_14572 = UNDEF
    variable_14573 = UNDEF
    variable_14574 = UNDEF
    variable_14575 = UNDEF
    variable_14576 = UNDEF
    variable_14577 = UNDEF
    variable_14578 = UNDEF
    _t0 = sub(148.0, 60.0)
    variable_14549 = _t0
    _t1 = sar(variable_14544, 0.0)
    _t2 = band(_t1, 255.0)
    _t3 = shl(24.0, _t2)
    _t4 = sar(variable_14544, 16.0)
    _t5 = band(_t4, 255.0)
    _t6 = shl(8.0, _t5)
    _t7 = add(_t3, _t6)
    _t8 = sar(variable_14544, 8.0)
    _t9 = band(_t8, 255.0)
    _t10 = shl(0.0, _t9)
    _t11 = add(_t7, _t10)
    _t12 = sar(variable_14544, 24.0)
    _t13 = band(_t12, 255.0)
    _t14 = shl(16.0, _t13)
    _t15 = add(_t11, _t14)
    variable_14550 = _t15
    _t16 = band(variable_14545, 42605.0)
    _t17 = bnot(_t16)
    _t18 = band(_t17, variable_14545)
    _t19 = band(variable_14545, 42605.0)
    _t20 = bnot(_t19)
    _t21 = band(_t20, 42605.0)
    _t22 = bor(_t18, _t21)
    variable_14551 = _t22
    _t23 = bor(variable_14546, 64968.0)
    _t24 = band(variable_14546, 64968.0)
    _t25 = bnot(_t24)
    _t26 = band(_t23, _t25)
    variable_14552 = _t26
    _t27 = math_floor(UNDEF)
    variable_14553 = _t27
    _t28 = bor(variable_14547, 28536.0)
    _t29 = band(28536.0, variable_14547)
    _t30 = bnot(_t29)
    _t31 = band(_t28, _t30)
    variable_14554 = _t31
    variable_14555 = UNDEF
    _t32 = band(38415.0, variable_14548)
    _t33 = bnot(_t32)
    _t34 = bor(38415.0, variable_14548)
    _t35 = band(_t33, _t34)
    variable_14556 = _t35
    variable_14557 = UNDEF
    variable_14558 = UNDEF
    variable_14559 = UNDEF
    _t36 = function_00195(variable_14550, variable_14551)
    variable_14560 = _t36
    variable_14561 = 181.0
    _t38 = seq(variable_14561, 10.0)
    _t37 = _t38
    if truthy(_t37):
        _t39 = 184.0
        variable_14561 = _t39
        _t37 = _t39
    _t40 = function_00847(variable_14552, variable_14554, variable_14556, variable_14550, variable_14551, variable_14552)
    variable_14562 = _t40
    variable_14563 = 249.0
    variable_14564 = 62.0
    variable_14565 = 89.0
    _t41 = leq(68.0, 64.0)
    if truthy(_t41):
        _t42 = 50.0
        variable_14564 = _t42
    _t44 = seq(11.0, variable_14563)
    _t43 = _t44
    if truthy(_t43):
        _t45 = 250.0
        variable_14563 = _t45
        _t43 = _t45
    variable_14566 = 162.0
    variable_14567 = UNDEF
    variable_14568 = UNDEF
    _t46 = JSObj()
    variable_14569 = _t46
    variable_14570 = UNDEF
    variable_14571 = UNDEF
    _t47 = JSObj()
    variable_14572 = _t47
    _t49 = lt(0.0, variable_14565)
    _t48 = _t49
    if truthy(_t48):
        _t50 = 198.0
        variable_14565 = _t50
        _t48 = _t50
    _t51 = bxor(variable_14560, variable_14562)
    _t52 = sar(_t51, 16.0)
    _t53 = band(_t52, 255.0)
    _t54 = shl(0.0, _t53)
    _t55 = bxor(variable_14560, variable_14562)
    _t56 = sar(_t55, 8.0)
    _t57 = band(_t56, 255.0)
    _t58 = shl(24.0, _t57)
    _t59 = add(_t54, _t58)
    _t60 = bxor(variable_14560, variable_14562)
    _t61 = sar(_t60, 0.0)
    _t62 = band(_t61, 255.0)
    _t63 = shl(8.0, _t62)
    _t64 = add(_t59, _t63)
    _t65 = bxor(variable_14560, variable_14562)
    _t66 = sar(_t65, 24.0)
    _t67 = band(_t66, 255.0)
    _t68 = shl(16.0, _t67)
    _t69 = add(_t64, _t68)
    variable_14573 = _t69
    variable_14574 = 87.0
    variable_14575 = 113.0
    variable_14576 = UNDEF
    variable_14577 = UNDEF
    variable_14578 = UNDEF
    _t70 = leq(198.0, 0.0)
    if truthy(_t70):
        _t71 = 81.0
        variable_14574 = _t71
    return variable_14573
    return UNDEF


# ---- function_00707 (ejpSVPkUJ.js:71913) ----
def function_00707(variable_15971=UNDEF, variable_15972=UNDEF, variable_15973=UNDEF, variable_15974=UNDEF, variable_15975=UNDEF, *_extra):  # JS ignores extra args
    variable_15976 = UNDEF
    variable_15977 = UNDEF
    variable_15978 = UNDEF
    variable_15979 = UNDEF
    variable_15980 = UNDEF
    variable_15981 = UNDEF
    variable_15982 = UNDEF
    variable_15983 = UNDEF
    variable_15984 = UNDEF
    variable_15985 = UNDEF
    variable_15986 = UNDEF
    variable_15987 = UNDEF
    variable_15988 = UNDEF
    variable_15989 = UNDEF
    variable_15990 = UNDEF
    variable_15991 = UNDEF
    variable_15992 = UNDEF
    variable_15993 = UNDEF
    variable_15994 = UNDEF
    variable_15995 = UNDEF
    variable_15996 = UNDEF
    variable_15997 = UNDEF
    variable_15998 = UNDEF
    variable_15999 = UNDEF
    variable_16000 = UNDEF
    variable_16001 = UNDEF
    variable_16002 = UNDEF
    variable_16003 = UNDEF
    variable_16004 = UNDEF
    variable_16005 = UNDEF
    variable_16006 = UNDEF
    variable_16007 = UNDEF
    variable_16008 = UNDEF
    variable_16009 = UNDEF
    variable_16010 = UNDEF
    variable_16011 = UNDEF
    variable_16012 = UNDEF
    variable_16013 = UNDEF
    variable_16014 = UNDEF
    variable_16015 = UNDEF
    variable_16016 = UNDEF
    variable_16017 = UNDEF
    variable_16018 = UNDEF
    variable_16019 = UNDEF
    variable_16020 = UNDEF
    variable_16021 = UNDEF
    variable_16022 = UNDEF
    variable_16023 = UNDEF
    variable_16024 = UNDEF
    variable_16025 = UNDEF
    _t0 = add(32.0, 176.0)
    _t1 = shl(_t0, 3.0)
    variable_15976 = _t1
    variable_15977 = 116.0
    _t3 = le(12.0, variable_15977)
    _t2 = _t3
    if truthy(_t2):
        _t4 = 112.0
        variable_15977 = _t4
        _t2 = _t4
    variable_15978 = UNDEF
    variable_15979 = UNDEF
    variable_15980 = UNDEF
    variable_15981 = UNDEF
    variable_15982 = UNDEF
    variable_15983 = UNDEF
    variable_15984 = 9.0
    variable_15985 = UNDEF
    variable_15986 = UNDEF
    variable_15987 = 105.0
    _t6 = le(10.0, variable_15987)
    _t5 = _t6
    if truthy(_t5):
        _t7 = 201.0
        variable_15987 = _t7
        _t5 = _t7
    _t8 = math_floor(UNDEF)
    variable_15988 = _t8
    variable_15989 = UNDEF
    _t10 = leq(101.0, 151.0)
    _t9 = _t10
    if truthy(_t9):
        _t11 = 29.0
        variable_15984 = _t11
        _t9 = _t11
    _t12 = math_floor(UNDEF)
    variable_15990 = _t12
    variable_15991 = 207.0
    _t14 = lt(12.0, variable_15991)
    _t13 = _t14
    if truthy(_t13):
        _t15 = 250.0
        variable_15991 = _t15
        _t13 = _t15
    _t16 = math_floor(UNDEF)
    variable_15992 = _t16
    variable_15993 = UNDEF
    variable_15994 = UNDEF
    variable_15995 = UNDEF
    variable_15996 = UNDEF
    variable_15997 = 111.0
    _t18 = lt(9.0, variable_15997)
    _t17 = _t18
    if truthy(_t17):
        _t19 = 43.0
        variable_15997 = _t19
        _t17 = _t19
    _t20 = add(42480.0, variable_15971)
    _t21 = mod(_t20, 65457.0)
    variable_15998 = _t21
    _t22 = add(variable_15972, 36052.0)
    _t23 = mul(1103515245.0, _t22)
    _t24 = add(12345.0, _t23)
    _t25 = mod(_t24, 2147483648.0)
    variable_15999 = _t25
    _t26 = math_floor(UNDEF)
    variable_16000 = _t26
    _t27 = add(variable_15973, 15826.0)
    _t28 = mod(_t27, 65463.0)
    variable_16001 = _t28
    _t29 = band(29534.0, variable_15974)
    _t30 = bnot(_t29)
    _t31 = bor(variable_15974, 29534.0)
    _t32 = band(_t30, _t31)
    variable_16002 = _t32
    variable_16003 = 231.0
    _t33 = seq(variable_16003, 11.0)
    if truthy(_t33):
        _t34 = 120.0
        variable_16003 = _t34
    _t35 = add(24367.0, variable_15975)
    _t36 = mul(_t35, 22695477.0)
    _t37 = add(1.0, _t36)
    _t38 = mod(_t37, 4294967296.0)
    variable_16004 = _t38
    _t39 = sub(115.0, 15.0)
    variable_16005 = _t39
    variable_16006 = 12.0
    _t41 = leq(variable_16006, 4.0)
    _t40 = _t41
    if truthy(_t40):
        _t42 = 42.0
        variable_16006 = _t42
        _t40 = _t42
    variable_16007 = 247.0
    _t43 = lt(5.0, variable_16007)
    if truthy(_t43):
        _t44 = 129.0
        variable_16007 = _t44
    variable_16008 = 199.0
    variable_16009 = 74.0
    _t45 = add(90.0, 91.0)
    _t46 = shl(_t45, 13.0)
    variable_16010 = _t46
    _t47 = seq(7.0, variable_16008)
    if truthy(_t47):
        _t48 = 74.0
        variable_16008 = _t48
    _t50 = leq(variable_16009, 3.0)
    _t49 = _t50
    if truthy(_t49):
        _t51 = 37.0
        variable_16009 = _t51
        _t49 = _t51
    _t52 = add(168.0, 199.0)
    _t53 = shl(_t52, 7.0)
    variable_16011 = _t53
    _t54 = neg(88.0)
    variable_16012 = _t54
    variable_16013 = 42.0
    _t55 = leq(8.0, variable_16013)
    if truthy(_t55):
        _t56 = 130.0
        variable_16013 = _t56
    _t57 = add(197.0, 93.0)
    _t58 = shl(_t57, 1.0)
    variable_16014 = _t58
    _t59 = function_00857(variable_15998, variable_15999, variable_16001, variable_16002, variable_16004)
    variable_16015 = _t59
    variable_16016 = 4.0
    _t60 = le(2.0, variable_16016)
    if truthy(_t60):
        _t61 = 73.0
        variable_16016 = _t61
    variable_16017 = 244.0
    variable_16018 = 13.0
    _t62 = mul(78.0, 172.0)
    variable_16019 = _t62
    variable_16020 = 13.0
    _t64 = lt(variable_16020, 170.0)
    _t63 = _t64
    if truthy(_t63):
        _t65 = 57.0
        variable_16018 = _t65
        _t63 = _t65
    _t66 = math_floor(UNDEF)
    variable_16021 = _t66
    variable_16022 = 216.0
    _t67 = add(221.0, 11.0)
    variable_16023 = _t67
    _t69 = lt(4.0, variable_16022)
    _t68 = _t69
    if truthy(_t68):
        _t70 = 109.0
        variable_16022 = _t70
        _t68 = _t70
    _t71 = function_00162(variable_15998, variable_15999, variable_16001, variable_16002, variable_16004)
    variable_16024 = _t71
    _t72 = band(16435.0, variable_16015)
    _t73 = bnot(_t72)
    _t74 = band(_t73, variable_16015)
    _t75 = band(variable_16015, 16435.0)
    _t76 = bnot(_t75)
    _t77 = band(_t76, 16435.0)
    _t78 = bor(_t74, _t77)
    variable_16025 = _t78
    return variable_16025
    return UNDEF


# ---- function_00847 (ejpSVPkUJ.js:95559) ----
def function_00847(variable_21486=UNDEF, variable_21487=UNDEF, variable_21488=UNDEF, variable_21489=UNDEF, variable_21490=UNDEF, variable_21491=UNDEF, *_extra):  # JS ignores extra args
    variable_21492 = UNDEF
    variable_21493 = UNDEF
    variable_21494 = UNDEF
    variable_21495 = UNDEF
    variable_21496 = UNDEF
    variable_21497 = UNDEF
    variable_21498 = UNDEF
    variable_21499 = UNDEF
    variable_21500 = UNDEF
    variable_21501 = UNDEF
    variable_21502 = UNDEF
    variable_21503 = UNDEF
    variable_21504 = UNDEF
    variable_21505 = UNDEF
    variable_21506 = UNDEF
    variable_21507 = UNDEF
    variable_21508 = UNDEF
    variable_21509 = UNDEF
    variable_21510 = UNDEF
    variable_21511 = UNDEF
    variable_21512 = UNDEF
    variable_21513 = UNDEF
    variable_21514 = UNDEF
    variable_21515 = UNDEF
    variable_21516 = UNDEF
    variable_21517 = UNDEF
    variable_21518 = UNDEF
    variable_21519 = UNDEF
    variable_21520 = UNDEF
    variable_21521 = UNDEF
    variable_21522 = UNDEF
    variable_21523 = UNDEF
    variable_21524 = UNDEF
    variable_21525 = UNDEF
    variable_21526 = UNDEF
    variable_21527 = UNDEF
    variable_21528 = UNDEF
    variable_21529 = UNDEF
    variable_21492 = 42.0
    _t1 = le(14.0, variable_21492)
    _t0 = _t1
    if truthy(_t0):
        _t2 = 37.0
        variable_21492 = _t2
        _t0 = _t2
    variable_21493 = 137.0
    _t3 = seq(39.0, 198.0)
    if truthy(_t3):
        _t4 = 199.0
        variable_21493 = _t4
    variable_21494 = 15.0
    variable_21495 = 21.0
    variable_21496 = 253.0
    _t6 = leq(34.0, 189.0)
    _t5 = _t6
    if truthy(_t5):
        _t7 = 42.0
        variable_21494 = _t7
        _t5 = _t7
    variable_21497 = UNDEF
    variable_21498 = UNDEF
    variable_21499 = UNDEF
    variable_21500 = UNDEF
    _t8 = leq(123.0, 40.0)
    if truthy(_t8):
        _t9 = 214.0
        variable_21495 = _t9
    _t11 = le(140.0, 211.0)
    _t10 = _t11
    if truthy(_t10):
        _t12 = 50.0
        variable_21496 = _t12
        _t10 = _t12
    variable_21501 = 44.0
    variable_21502 = 161.0
    _t14 = lt(9.0, variable_21502)
    _t13 = _t14
    if truthy(_t13):
        _t15 = 26.0
        variable_21502 = _t15
        _t13 = _t15
    _t17 = leq(variable_21501, 10.0)
    _t16 = _t17
    if truthy(_t16):
        _t18 = 208.0
        variable_21501 = _t18
        _t16 = _t18
    _t19 = add(5809.0, variable_21486)
    _t20 = mul(_t19, 22695477.0)
    _t21 = add(_t20, 1.0)
    _t22 = mod(_t21, 4294967296.0)
    variable_21503 = _t22
    variable_21504 = 25.0
    variable_21505 = 114.0
    variable_21506 = UNDEF
    variable_21507 = UNDEF
    variable_21508 = UNDEF
    variable_21509 = UNDEF
    variable_21510 = 111.0
    _t24 = leq(212.0, 73.0)
    _t23 = _t24
    if truthy(_t23):
        _t25 = 119.0
        variable_21510 = _t25
        _t23 = _t25
    variable_21511 = UNDEF
    variable_21512 = UNDEF
    variable_21513 = UNDEF
    variable_21514 = UNDEF
    variable_21515 = 90.0
    _t27 = lt(94.0, 51.0)
    _t26 = _t27
    if truthy(_t26):
        _t28 = 130.0
        variable_21515 = _t28
        _t26 = _t28
    _t30 = seq(31.0, 164.0)
    _t29 = _t30
    if truthy(_t29):
        _t31 = 130.0
        variable_21504 = _t31
        _t29 = _t31
    _t32 = bxor(variable_21487, 62152.0)
    variable_21516 = _t32
    _t33 = band(variable_21488, 50802.0)
    _t34 = bnot(_t33)
    _t35 = band(_t34, 50802.0)
    _t36 = band(50802.0, variable_21488)
    _t37 = bnot(_t36)
    _t38 = band(_t37, variable_21488)
    _t39 = bor(_t35, _t38)
    variable_21517 = _t39
    _t40 = sar(variable_21489, 8.0)
    _t41 = band(_t40, 255.0)
    _t42 = shl(16.0, _t41)
    _t43 = sar(variable_21489, 24.0)
    _t44 = band(_t43, 255.0)
    _t45 = shl(0.0, _t44)
    _t46 = add(_t42, _t45)
    _t47 = sar(variable_21489, 16.0)
    _t48 = band(_t47, 255.0)
    _t49 = shl(8.0, _t48)
    _t50 = add(_t46, _t49)
    _t51 = sar(variable_21489, 0.0)
    _t52 = band(_t51, 255.0)
    _t53 = shl(24.0, _t52)
    _t54 = add(_t50, _t53)
    variable_21518 = _t54
    _t55 = add(234.0, 140.0)
    variable_21519 = _t55
    _t56 = bxor(15720.0, variable_21490)
    variable_21520 = _t56
    _t57 = sar(variable_21491, 16.0)
    _t58 = band(_t57, 255.0)
    _t59 = shl(0.0, _t58)
    _t60 = sar(variable_21491, 0.0)
    _t61 = band(_t60, 255.0)
    _t62 = shl(24.0, _t61)
    _t63 = add(_t59, _t62)
    _t64 = sar(variable_21491, 24.0)
    _t65 = band(_t64, 255.0)
    _t66 = shl(16.0, _t65)
    _t67 = add(_t63, _t66)
    _t68 = sar(variable_21491, 8.0)
    _t69 = band(_t68, 255.0)
    _t70 = shl(8.0, _t69)
    _t71 = add(_t67, _t70)
    variable_21521 = _t71
    _t72 = math_floor(UNDEF)
    variable_21522 = _t72
    variable_21523 = 3.0
    _t74 = leq(9.0, variable_21523)
    _t73 = _t74
    if truthy(_t73):
        _t75 = 135.0
        variable_21523 = _t75
        _t73 = _t75
    _t76 = function_00213(variable_21503, variable_21516, variable_21517, variable_21518)
    variable_21524 = _t76
    _t77 = function_00128(variable_21520, variable_21521)
    variable_21525 = _t77
    _t78 = math_floor(UNDEF)
    variable_21526 = _t78
    variable_21527 = 3.0
    variable_21528 = 63.0
    _t79 = le(8.0, variable_21528)
    if truthy(_t79):
        _t80 = 101.0
        variable_21528 = _t80
    _t82 = le(183.0, 65.0)
    _t81 = _t82
    if truthy(_t81):
        _t83 = 176.0
        variable_21527 = _t83
        _t81 = _t83
    _t84 = bxor(variable_21524, variable_21525)
    _t85 = add(_t84, 64697.0)
    _t86 = mul(22695477.0, _t85)
    _t87 = add(1.0, _t86)
    _t88 = mod(_t87, 4294967296.0)
    variable_21529 = _t88
    return variable_21529
    return UNDEF


# =============================================================================================================
# game.wasm -> Python (parsed and translated at startup; the module below is the game's own wasm binary)
#
#   values: i32/i64 are unsigned Python ints, f64 is a float. The operand stack is resolved at translation
#   time (slot d = local `s<d>`, pure ops folded into expressions). Python allows only 20 statically nested
#   loops while game.wasm nests blocks 38 deep, so only wasm `loop`s become `while True:`; `block`/`if` are
#   flattened: a forward branch sets `_go = <label id>`, straight-line segments are guarded by `if not _go:`
#   and the label end clears `_go`. Branches leaving a loop do `_go = id; break` and are forwarded after it.
# =============================================================================================================

GAME_WASM_B64 = (
    "eNrNvQlYVdm1LrrW2i1umm3f64ZtKlVJVVKNZTVJpWrnJlWpnJyc++59t3nv3ftMznl55xyspI7NqVSlGrHvQEWxR8UW7DuwKVFB"
    "QVAQEVEUUVFBQVFRsUOUN9ccc6yxOppdJt+7Vd/n2uy9/jXGHGPOueaco5N+P/qPsiRJ8nq51+/ksfLY3ylj1X8dY8eOlX7nGjuW"
    "XxX1H89Y+E/8yi4y+9Y9VtwjSb9zik/yV7+LGDuWbndrn6LG6v9jXzjF1YVfeHU/IkXpd/JXKmdffcWeLMljlUjZ+Yvfj/mD40+f"
    "/lnyOT79k1uWfYrsVP9TImRZkhW5ew9PpFtyyew/h8vNWhjhdHoUj0fqKTslKUqS3Uo0+zbG7XepP3d1SJ4Ijyciwu11eCO7ubwO"
    "pYuji8vB/lKUKCU6RmH3Kd26dGXfuJzqU90fRI6VQ5IvvH+kULVX/Zg9TfZ5Zjs+cAwf+qoks3/fkBTH8NfelByO4W+8ITnZv69L"
    "bmX4G1If9vU7Ul/H8NffkvqzG9+UBijDX5Vi2RdvSq+yL4ZKg9jdr0qvsX9fk95g/74tva0MHya9w5CvSe8qw4dKP1WGvy69yf4e"
    "qv479B1JJfyaFGIPGSb9XBn+tjTUNXz4n/7wZ+lH7Ppv//on6Zee4cP//U/qpw8jhg//p08/+eQP/zRG+sg3fPioMWP+dfg//n70"
    "Hxxd3H/8wx8/HfWFIinD35T+nj3ydem3yvDXpH9Qhr8j/UfGyVvS/8aIvir9J0bobek/s39fk/539u+r0n9hv74p/VfH8Ddfl/4b"
    "+zxM+u8M/7b0f7DPQ6X/k6Helv4vducb0v9g9wyT/if79w3p/2bfvCMNZ7++Lv2OfTNU+j3791XpH9m/b0r/xL5/Q/p/2D1DpT8o"
    "w9+S/l/2sHekf2Y/vib9C3v8W9K/slvekuLZ52HSCPZ5mPQJu/116Y/snrekP3nlX3eZ/cDxpx9IASkgjwgo8aHSLfOfekbHsT9D"
    "vT4LDR4ZkkfFyWMCUijAbvhslO9DWRkbkNXb4+Mc7Kb+n6l3KGMCDnaHwu4YHbo/+/B/HR1H+FhFvT3A7pHxHt+PGcVQxGcBaXRo"
    "yaVn6/7ySUBmREMx/JuC8ku137BvQlEqpLt6v1vyS1v3+GIZ7EXFG1I+C8h/7/xA8ql/OtlNypj4gDJMkXw/VB/sVxn2fzaKUZVD"
    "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"
)

_WI32, _WI64, _WF32, _WF64 = 0x7F, 0x7E, 0x7D, 0x7C
_WVALTYPE = {_WI32: "i32", _WI64: "i64", _WF32: "f32", _WF64: "f64", 0x70: "funcref", 0x6F: "externref"}


class _WasmReader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def byte(self):
        b = self.data[self.pos]
        self.pos += 1
        return b

    def u32(self):
        r = shift = 0
        while True:
            b = self.byte()
            r |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                return r

    def sleb(self, bits):
        r = shift = 0
        while True:
            b = self.byte()
            r |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                break
        if shift < bits and b & 0x40:
            r -= 1 << shift
        r &= (1 << bits) - 1
        if r >> (bits - 1):
            r -= 1 << bits
        return r

    def bytes(self, n):
        b = self.data[self.pos:self.pos + n]
        self.pos += n
        return b

    def name(self):
        return self.bytes(self.u32()).decode("utf-8")

    def f32_bits(self):
        return struct.unpack("<I", self.bytes(4))[0]

    def f64_bits(self):
        return struct.unpack("<Q", self.bytes(8))[0]


class _WasmFunc:
    def __init__(self, type_idx):
        self.type_idx = type_idx
        self.locals = []   # valtypes (excluding params)
        self.body = []     # [(op, imm)]


class _WasmModule:
    def __init__(self):
        self.types = []      # [(params, results)]
        self.imports = []    # [(module, name, kind, desc)]
        self.funcs = []
        self.tables = []
        self.memories = []   # [(min, max)]
        self.globals = []    # [(valtype, mutable, init_expr)]
        self.exports = {}    # name -> (kind, index)
        self.start = None
        self.elements = []
        self.datas = []      # [(mem_idx, offset_expr or None, bytes)]
        self.n_func_imports = 0


def _wasm_limits(r):
    flag = r.byte()
    mn = r.u32()
    mx = r.u32() if flag & 1 else None
    return mn, mx


def _wasm_const_expr(r):
    ops = []
    while True:
        op = r.byte()
        if op == 0x0B:
            return ops
        if op == 0x41:
            ops.append(("i32.const", r.sleb(32)))
        elif op == 0x42:
            ops.append(("i64.const", r.sleb(64)))
        elif op == 0x43:
            ops.append(("f32.const", r.f32_bits()))
        elif op == 0x44:
            ops.append(("f64.const", r.f64_bits()))
        elif op == 0x23:
            ops.append(("global.get", r.u32()))
        elif op == 0xD2:
            ops.append(("ref.func", r.u32()))
        else:
            raise ValueError("const expr op 0x%02x" % op)


_WOPS = {
    0x00: ("unreachable", None), 0x01: ("nop", None), 0x02: ("block", "bt"), 0x03: ("loop", "bt"),
    0x04: ("if", "bt"), 0x05: ("else", None), 0x0B: ("end", None), 0x0C: ("br", "u32"), 0x0D: ("br_if", "u32"),
    0x0E: ("br_table", "brtable"), 0x0F: ("return", None), 0x10: ("call", "u32"),
    0x11: ("call_indirect", "callind"), 0x1A: ("drop", None), 0x1B: ("select", None), 0x1C: ("select", "selt"),
    0x20: ("local.get", "u32"), 0x21: ("local.set", "u32"), 0x22: ("local.tee", "u32"),
    0x23: ("global.get", "u32"), 0x24: ("global.set", "u32"),
    0x3F: ("memory.size", "byte"), 0x40: ("memory.grow", "byte"),
    0x41: ("i32.const", "i32"), 0x42: ("i64.const", "i64"), 0x43: ("f32.const", "f32"), 0x44: ("f64.const", "f64"),
}
for _i, _n in enumerate(["i32.load", "i64.load", "f32.load", "f64.load", "i32.load8_s", "i32.load8_u",
                         "i32.load16_s", "i32.load16_u", "i64.load8_s", "i64.load8_u", "i64.load16_s",
                         "i64.load16_u", "i64.load32_s", "i64.load32_u", "i32.store", "i64.store", "f32.store",
                         "f64.store", "i32.store8", "i32.store16", "i64.store8", "i64.store16", "i64.store32"]):
    _WOPS[0x28 + _i] = (_n, "memarg")
for _i, _n in enumerate("""i32.eqz i32.eq i32.ne i32.lt_s i32.lt_u i32.gt_s i32.gt_u i32.le_s i32.le_u i32.ge_s
i32.ge_u i64.eqz i64.eq i64.ne i64.lt_s i64.lt_u i64.gt_s i64.gt_u i64.le_s i64.le_u i64.ge_s i64.ge_u
f32.eq f32.ne f32.lt f32.gt f32.le f32.ge f64.eq f64.ne f64.lt f64.gt f64.le f64.ge
i32.clz i32.ctz i32.popcnt i32.add i32.sub i32.mul i32.div_s i32.div_u i32.rem_s i32.rem_u i32.and i32.or i32.xor
i32.shl i32.shr_s i32.shr_u i32.rotl i32.rotr
i64.clz i64.ctz i64.popcnt i64.add i64.sub i64.mul i64.div_s i64.div_u i64.rem_s i64.rem_u i64.and i64.or i64.xor
i64.shl i64.shr_s i64.shr_u i64.rotl i64.rotr
f32.abs f32.neg f32.ceil f32.floor f32.trunc f32.nearest f32.sqrt f32.add f32.sub f32.mul f32.div f32.min f32.max
f32.copysign
f64.abs f64.neg f64.ceil f64.floor f64.trunc f64.nearest f64.sqrt f64.add f64.sub f64.mul f64.div f64.min f64.max
f64.copysign
i32.wrap_i64 i32.trunc_f32_s i32.trunc_f32_u i32.trunc_f64_s i32.trunc_f64_u i64.extend_i32_s i64.extend_i32_u
i64.trunc_f32_s i64.trunc_f32_u i64.trunc_f64_s i64.trunc_f64_u f32.convert_i32_s f32.convert_i32_u
f32.convert_i64_s f32.convert_i64_u f32.demote_f64 f64.convert_i32_s f64.convert_i32_u f64.convert_i64_s
f64.convert_i64_u f64.promote_f32 i32.reinterpret_f32 i64.reinterpret_f64 f32.reinterpret_i32 f64.reinterpret_i64
i32.extend8_s i32.extend16_s i64.extend8_s i64.extend16_s i64.extend32_s""".split()):
    _WOPS[0x45 + _i] = (_n, None)
_WOPS_FC = {0: "i32.trunc_sat_f32_s", 1: "i32.trunc_sat_f32_u", 2: "i32.trunc_sat_f64_s", 3: "i32.trunc_sat_f64_u",
            4: "i64.trunc_sat_f32_s", 5: "i64.trunc_sat_f32_u", 6: "i64.trunc_sat_f64_s", 7: "i64.trunc_sat_f64_u",
            8: "memory.init", 9: "data.drop", 10: "memory.copy", 11: "memory.fill"}


def _wasm_blocktype(r):
    b = r.data[r.pos]
    if b == 0x40:
        r.pos += 1
        return None
    if b in _WVALTYPE:
        r.pos += 1
        return ("val", b)
    return ("type", r.sleb(33))


def _wasm_code(r, end):
    body = []
    while r.pos < end:
        op = r.byte()
        if op == 0xFC:
            name = _WOPS_FC[r.u32()]
            if name == "memory.init":
                imm = (r.u32(), r.byte())
            elif name == "data.drop":
                imm = r.u32()
            elif name == "memory.copy":
                imm = (r.byte(), r.byte())
            elif name == "memory.fill":
                imm = r.byte()
            else:
                imm = None
            body.append((name, imm))
            continue
        name, kind = _WOPS[op]
        if kind is None:
            imm = None
        elif kind == "bt":
            imm = _wasm_blocktype(r)
        elif kind == "u32":
            imm = r.u32()
        elif kind == "byte":
            imm = r.byte()
        elif kind == "brtable":
            n = r.u32()
            imm = ([r.u32() for _ in range(n)], r.u32())
        elif kind == "callind":
            imm = (r.u32(), r.u32())
        elif kind == "selt":
            imm = [r.byte() for _ in range(r.u32())]
        elif kind == "i32":
            imm = r.sleb(32)
        elif kind == "i64":
            imm = r.sleb(64)
        elif kind == "f32":
            imm = r.f32_bits()
        elif kind == "f64":
            imm = r.f64_bits()
        else:  # memarg
            imm = (r.u32(), r.u32())  # (align, offset)
        body.append((name, imm))
    return body


def wasm_parse(data):
    r = _WasmReader(data)
    if r.bytes(4) != b"\0asm" or r.bytes(4) != b"\1\0\0\0":
        raise ValueError("not a wasm v1 module")
    m = _WasmModule()
    func_types = []
    while r.pos < len(data):
        sid = r.byte()
        size = r.u32()
        end = r.pos + size
        if sid == 1:
            for _ in range(r.u32()):
                assert r.byte() == 0x60
                params = [r.byte() for _ in range(r.u32())]
                results = [r.byte() for _ in range(r.u32())]
                m.types.append((params, results))
        elif sid == 2:
            for _ in range(r.u32()):
                mod, nm, kind = r.name(), r.name(), r.byte()
                if kind == 0:
                    desc = r.u32()
                    m.n_func_imports += 1
                elif kind == 1:
                    desc = (r.byte(), _wasm_limits(r))
                elif kind == 2:
                    desc = _wasm_limits(r)
                else:
                    desc = (r.byte(), r.byte())
                m.imports.append((mod, nm, kind, desc))
        elif sid == 3:
            func_types = [r.u32() for _ in range(r.u32())]
        elif sid == 4:
            for _ in range(r.u32()):
                m.tables.append((r.byte(), _wasm_limits(r)))
        elif sid == 5:
            for _ in range(r.u32()):
                m.memories.append(_wasm_limits(r))
        elif sid == 6:
            for _ in range(r.u32()):
                vt, mut = r.byte(), r.byte()
                m.globals.append((vt, mut, _wasm_const_expr(r)))
        elif sid == 7:
            for _ in range(r.u32()):
                nm, kind, idx = r.name(), r.byte(), r.u32()
                m.exports[nm] = (kind, idx)
        elif sid == 8:
            m.start = r.u32()
        elif sid == 9:
            for _ in range(r.u32()):
                if r.u32() != 0:
                    raise ValueError("unsupported element segment")
                off = _wasm_const_expr(r)
                m.elements.append((0, off, [r.u32() for _ in range(r.u32())]))
        elif sid == 10:
            for i in range(r.u32()):
                fend = r.u32() + r.pos
                f = _WasmFunc(func_types[i])
                for _ in range(r.u32()):
                    cnt, vt = r.u32(), r.byte()
                    f.locals += [vt] * cnt
                f.body = _wasm_code(r, fend)
                m.funcs.append(f)
        elif sid == 11:
            for _ in range(r.u32()):
                flag = r.u32()
                if flag == 0:
                    off = _wasm_const_expr(r)
                    m.datas.append((0, off, r.bytes(r.u32())))
                elif flag == 1:
                    m.datas.append((0, None, r.bytes(r.u32())))
                else:
                    mi = r.u32()
                    off = _wasm_const_expr(r)
                    m.datas.append((mi, off, r.bytes(r.u32())))
        r.pos = end
    return m


# ---- runtime helpers the translated code uses (it is exec'd in a namespace built from these)

class WasmTrap(Exception):
    pass


def _w_divs(a, b):
    a = (a ^ 0x80000000) - 0x80000000
    b = (b ^ 0x80000000) - 0x80000000
    if b == 0:
        raise WasmTrap("integer divide by zero")
    if a == -0x80000000 and b == -1:
        raise WasmTrap("integer overflow")
    q = abs(a) // abs(b)
    return (q if (a < 0) == (b < 0) else -q) & 0xFFFFFFFF


def _w_rems(a, b):
    a = (a ^ 0x80000000) - 0x80000000
    b = (b ^ 0x80000000) - 0x80000000
    if b == 0:
        raise WasmTrap("integer divide by zero")
    r = abs(a) % abs(b)
    return (-r if a < 0 else r) & 0xFFFFFFFF


def _w_divu(a, b):
    if b == 0:
        raise WasmTrap("integer divide by zero")
    return a // b


def _w_remu(a, b):
    if b == 0:
        raise WasmTrap("integer divide by zero")
    return a % b


def _w_rotl32(x, k):
    k &= 31
    return ((x << k) | (x >> (32 - k))) & 0xFFFFFFFF


def _w_rotr32(x, k):
    k &= 31
    return ((x >> k) | (x << (32 - k))) & 0xFFFFFFFF


def _w_trunc_s32(f):
    if f != f or f >= 2147483648.0 or f <= -2147483649.0:
        raise WasmTrap("invalid conversion to integer")
    return int(f) & 0xFFFFFFFF


def _w_trunc_u32(f):
    if f != f or f >= 4294967296.0 or f <= -1.0:
        raise WasmTrap("invalid conversion to integer")
    return int(f)


def _w_trunc_s64(f):
    if f != f or f >= 9223372036854775808.0 or f < -9223372036854775808.0:
        raise WasmTrap("invalid conversion to integer")
    return int(f) & 0xFFFFFFFFFFFFFFFF


def _w_finite(f):
    return f == f and f not in (INF, -INF)


def _w_fmin(a, b):
    if a != a or b != b:
        return NAN
    if a == b == 0.0:
        return a if math.copysign(1, a) < 0 else b
    return a if a < b else b


def _w_fmax(a, b):
    if a != a or b != b:
        return NAN
    if a == b == 0.0:
        return b if math.copysign(1, a) < 0 else a
    return a if a > b else b


def _w_fdiv(a, b):
    try:
        return a / b
    except ZeroDivisionError:
        if a != a or a == 0:
            return NAN
        return math.copysign(INF, a) * math.copysign(1.0, b)


_WASM_HELPERS = {
    "Trap": WasmTrap,
    "_U32": struct.Struct("<I").unpack_from, "_U64": struct.Struct("<Q").unpack_from,
    "_U16": struct.Struct("<H").unpack_from, "_F64": struct.Struct("<d").unpack_from,
    "_P32": struct.Struct("<I").pack_into, "_P64": struct.Struct("<Q").pack_into,
    "_P16": struct.Struct("<H").pack_into, "_PF64": struct.Struct("<d").pack_into,
    "_divs": _w_divs, "_rems": _w_rems, "_divu": _w_divu, "_remu": _w_remu,
    "_clz32": lambda x: 32 - x.bit_length(),
    "_ctz32": lambda x: (x & -x).bit_length() - 1 if x else 32,
    "_popcnt": lambda x: bin(x).count("1"),
    "_rotl32": _w_rotl32, "_rotr32": _w_rotr32,
    "_trunc_s32": _w_trunc_s32, "_trunc_u32": _w_trunc_u32, "_trunc_s64": _w_trunc_s64,
    "_floor": lambda f: float(math.floor(f)) if _w_finite(f) else f,
    "_ceil": lambda f: float(math.ceil(f)) if _w_finite(f) else f,
    "_ftrunc": lambda f: float(int(f)) if _w_finite(f) else f,
    "_nearest": lambda f: math.copysign(float(round(f)), f) if _w_finite(f) else f,
    "_sqrt": lambda f: math.sqrt(f) if f >= 0 else (f if f == 0 else NAN),
    "_fmin": _w_fmin, "_fmax": _w_fmax, "_fdiv": _w_fdiv,
    "_f64_bits": lambda x: struct.unpack("<d", struct.pack("<Q", x))[0],
    "_bits_f64": lambda f: struct.unpack("<Q", struct.pack("<d", f))[0],
}


# ---- translator

def _ws32(e):
    return "((%s ^ 0x80000000) - 0x80000000)" % e


def _ws64(e):
    return "((%s ^ 0x8000000000000000) - 0x8000000000000000)" % e


_WBIN = {
    "i32.add": "((%s + %s) & 0xFFFFFFFF)", "i32.sub": "((%s - %s) & 0xFFFFFFFF)",
    "i32.mul": "((%s * %s) & 0xFFFFFFFF)", "i32.and": "(%s & %s)", "i32.or": "(%s | %s)", "i32.xor": "(%s ^ %s)",
    "i32.shl": "((%s << (%s & 31)) & 0xFFFFFFFF)", "i32.shr_u": "(%s >> (%s & 31))",
    "i32.eq": "(%s == %s)", "i32.ne": "(%s != %s)", "i32.lt_u": "(%s < %s)", "i32.gt_u": "(%s > %s)",
    "i32.le_u": "(%s <= %s)", "i32.ge_u": "(%s >= %s)",
    "i32.div_u": "_divu(%s, %s)", "i32.rem_u": "_remu(%s, %s)", "i32.div_s": "_divs(%s, %s)",
    "i32.rem_s": "_rems(%s, %s)", "i32.rotl": "_rotl32(%s, %s)", "i32.rotr": "_rotr32(%s, %s)",
    "i64.add": "((%s + %s) & 0xFFFFFFFFFFFFFFFF)", "i64.sub": "((%s - %s) & 0xFFFFFFFFFFFFFFFF)",
    "i64.mul": "((%s * %s) & 0xFFFFFFFFFFFFFFFF)", "i64.and": "(%s & %s)", "i64.or": "(%s | %s)",
    "i64.xor": "(%s ^ %s)", "i64.shl": "((%s << (%s & 63)) & 0xFFFFFFFFFFFFFFFF)", "i64.shr_u": "(%s >> (%s & 63))",
    "i64.eq": "(%s == %s)", "i64.ne": "(%s != %s)", "i64.lt_u": "(%s < %s)", "i64.gt_u": "(%s > %s)",
    "i64.le_u": "(%s <= %s)", "i64.ge_u": "(%s >= %s)", "i64.div_u": "_divu(%s, %s)", "i64.rem_u": "_remu(%s, %s)",
    "f64.add": "(%s + %s)", "f64.sub": "(%s - %s)", "f64.mul": "(%s * %s)", "f64.div": "_fdiv(%s, %s)",
    "f64.eq": "(%s == %s)", "f64.ne": "(%s != %s)", "f64.lt": "(%s < %s)", "f64.gt": "(%s > %s)",
    "f64.le": "(%s <= %s)", "f64.ge": "(%s >= %s)", "f64.min": "_fmin(%s, %s)", "f64.max": "_fmax(%s, %s)",
}
for _op, _c in (("lt", "<"), ("gt", ">"), ("le", "<="), ("ge", ">=")):
    _WBIN["i32.%s_s" % _op] = "((%%s ^ 0x80000000) %s (%%s ^ 0x80000000))" % _c
    _WBIN["i64.%s_s" % _op] = "((%%s ^ 0x8000000000000000) %s (%%s ^ 0x8000000000000000))" % _c
_WBIN["i32.shr_s"] = "((" + _ws32("%s") + " >> (%s & 31)) & 0xFFFFFFFF)"
_WBIN["i64.shr_s"] = "((" + _ws64("%s") + " >> (%s & 63)) & 0xFFFFFFFFFFFFFFFF)"

_WUN = {
    "i32.eqz": "(%s == 0)", "i64.eqz": "(%s == 0)",
    "i32.clz": "_clz32(%s)", "i32.ctz": "_ctz32(%s)", "i32.popcnt": "_popcnt(%s)",
    "i32.extend8_s": "((((%s & 255) ^ 128) - 128) & 0xFFFFFFFF)",
    "i32.extend16_s": "((((%s & 65535) ^ 32768) - 32768) & 0xFFFFFFFF)",
    "i32.wrap_i64": "(%s & 0xFFFFFFFF)", "i64.extend_i32_u": "(%s + 0)",
    "i64.extend_i32_s": "(((%s ^ 0x80000000) - 0x80000000) & 0xFFFFFFFFFFFFFFFF)",
    "i32.trunc_f64_s": "_trunc_s32(%s)", "i32.trunc_f64_u": "_trunc_u32(%s)", "i64.trunc_f64_s": "_trunc_s64(%s)",
    "f64.convert_i32_s": "float((%s ^ 0x80000000) - 0x80000000)", "f64.convert_i32_u": "float(%s)",
    "f64.convert_i64_s": "float((%s ^ 0x8000000000000000) - 0x8000000000000000)", "f64.convert_i64_u": "float(%s)",
    "f64.floor": "_floor(%s)", "f64.ceil": "_ceil(%s)", "f64.trunc": "_ftrunc(%s)", "f64.nearest": "_nearest(%s)",
    "f64.abs": "abs(%s)", "f64.neg": "(-%s)", "f64.sqrt": "_sqrt(%s)",
    "i64.reinterpret_f64": "_bits_f64(%s)", "f64.reinterpret_i64": "_f64_bits(%s)",
}
_WLOAD = {"i32.load": "_U32(mem, %s)[0]", "i64.load": "_U64(mem, %s)[0]", "f64.load": "_F64(mem, %s)[0]",
          "i32.load8_u": "mem[%s]", "i32.load8_s": "(((mem[%s] ^ 128) - 128) & 0xFFFFFFFF)",
          "i32.load16_u": "_U16(mem, %s)[0]", "i32.load16_s": "(((_U16(mem, %s)[0] ^ 32768) - 32768) & 0xFFFFFFFF)",
          "i64.load8_u": "mem[%s]", "i64.load16_u": "_U16(mem, %s)[0]", "i64.load32_u": "_U32(mem, %s)[0]"}
_WSTORE = {"i32.store": "_P32(mem, %s, %s)", "i64.store": "_P64(mem, %s, %s)", "f64.store": "_PF64(mem, %s, %s)",
           "i32.store8": "mem[%s] = %s & 255", "i32.store16": "_P16(mem, %s, %s & 65535)",
           "i64.store8": "mem[%s] = %s & 255", "i64.store16": "_P16(mem, %s, %s & 65535)",
           "i64.store32": "_P32(mem, %s, %s & 0xFFFFFFFF)"}
_WZERO = {_WI32: "0", _WI64: "0", _WF64: "0.0", _WF32: "0.0"}


def _wf64_literal(bits):
    f = struct.unpack("<d", struct.pack("<Q", bits))[0]
    if f != f:
        return "float('nan')"
    if f in (INF, -INF):
        return "float('%s')" % ("inf" if f > 0 else "-inf")
    return repr(f)


class _WLabel:
    __slots__ = ("kind", "id", "else_id", "base", "result", "else_seen")

    def __init__(self, kind, lid, base, result):
        self.kind, self.id, self.base, self.result = kind, lid, base, result
        self.else_id = None
        self.else_seen = False


class _WasmFuncTranslator:
    def __init__(self, mod, fidx, func):
        self.mod, self.fidx, self.func = mod, fidx, func
        params, self.results = mod.types[func.type_idx]
        self.nparams = len(params)
        self.ltypes = list(params) + list(func.locals)
        self.out = []          # (indent, text)
        self.seg = []          # current guarded segment: (relative indent, text)
        self.indent = 1
        self.stack = []        # [[expr, nesting]]
        self.labels = []
        self.loops = []
        self.next_id = 1
        self.loop_hi = {}      # loop label id -> last label id allocated inside the loop
        self.globals_set = set()

    # -- emitting
    def line(self, text, rel=0):
        self.seg.append((rel, text))

    def flush(self):
        if self.seg:
            self.out.append((self.indent, "if not _go:"))
            self.out += [(self.indent + 1 + rel, t) for rel, t in self.seg]
            self.seg = []

    def raw(self, text, rel=0):
        self.out.append((self.indent + rel, text))

    # -- operand stack
    @staticmethod
    def _simple(e, d):
        return e == "s%d" % d or e.lstrip("-").replace(".", "", 1).isdigit()

    def materialize(self):
        for d, (e, _) in enumerate(self.stack):
            if not self._simple(e, d):
                self.line("s%d = %s" % (d, e))
                self.stack[d] = ["s%d" % d, 0]

    def push(self, e, nest=0):
        self.stack.append([e, nest])
        if nest > 24 or len(e) > 600:
            self.materialize()

    def pop(self):
        return self.stack.pop()

    def new_id(self):
        self.next_id += 1
        return self.next_id - 1

    def ftype(self, fidx):
        nimp = self.mod.n_func_imports
        if fidx < nimp:
            return self.mod.types[self.mod.imports[fidx][3]]
        return self.mod.types[self.mod.funcs[fidx - nimp].type_idx]

    def br_lines(self, depth):
        target = self.labels[len(self.labels) - 1 - depth]
        if target.kind == "func":
            return ["return %s" % self.stack[-1][0] if self.results else "return"]
        lines = []
        if target.kind != "loop" and target.result:
            lines.append("s%d = %s" % (target.base, self.stack[-1][0]))
        inner = self.loops[-1] if self.loops else None
        if target is inner:
            lines.append("continue")
        elif inner is None or self.labels.index(target) > self.labels.index(inner):
            lines.append("_go = %d" % target.id)
        else:
            lines += ["_go = %d" % target.id, "break"]
        return lines

    # -- translation
    def translate(self):
        self.labels.append(_WLabel("func", 0, 0, bool(self.results)))
        dead = 0  # >0 while skipping unreachable code (nesting depth inside the dead region)
        for op, imm in self.func.body:
            if dead:
                if op in ("block", "loop", "if"):
                    dead += 1
                elif op == "else" and dead == 1:
                    dead = 0
                    self.op("else", True)
                elif op == "end":
                    dead -= 1
                    if not dead:
                        self.end(dead_end=True)
                continue
            self.op(op, imm)
            if op in ("br", "br_table", "return", "unreachable"):
                dead = 1
            if not self.labels:
                break
        return self.render()

    def end(self, dead_end=False):
        lab = self.labels.pop()
        if lab.kind == "func":
            if not dead_end:
                self.materialize()
                self.line("return %s" % self.stack[-1][0] if self.results else "return")
            self.flush()
            return
        if not dead_end:
            self.materialize()
            if lab.result:
                self.line("s%d = %s" % (lab.base, self.stack[-1][0]))
        self.stack = self.stack[:lab.base]
        self.flush()
        if lab.kind == "loop":
            self.raw("break")
            self.indent -= 1
            self.loops.pop()
            self.loop_hi[lab.id] = self.next_id - 1
            enc = self.loops[-1] if self.loops else None
            if enc is not None:
                self.raw("if _go:")
                self.raw("if _go == %d:" % enc.id, 1)
                self.raw("_go = 0", 2)
                self.raw("continue", 2)
                self.raw("if not (%d < _go <= @HI%d@):" % (enc.id, enc.id), 1)
                self.raw("break", 2)
        else:
            self.raw("if _go == %d: _go = 0" % lab.id)
            if lab.kind == "if" and not lab.else_seen:
                self.raw("if _go == %d: _go = 0" % lab.else_id)
        if lab.result:
            self.stack.append(["s%d" % lab.base, 0])

    def op(self, op, imm):
        st_ = self.stack
        if op == "nop":
            return
        if op in ("block", "loop"):
            self.materialize()
            self.flush()
            lab = _WLabel(op, self.new_id(), len(st_), imm is not None)
            self.labels.append(lab)
            if op == "loop":
                self.raw("while True:")
                self.indent += 1
                self.loops.append(lab)
        elif op == "if":
            cond = self.pop()[0]
            self.materialize()
            lab = _WLabel("if", self.new_id(), len(st_), imm is not None)
            lab.else_id = self.new_id()
            self.line("if not %s: _go = %d" % (cond, lab.else_id))
            self.flush()
            self.labels.append(lab)
        elif op == "else":
            lab = self.labels[-1]
            if not imm:  # imm=True: the then-branch ended unreachable
                self.materialize()
                if lab.result:
                    self.line("s%d = %s" % (lab.base, st_[-1][0]))
                self.line("_go = %d" % lab.id)
            self.flush()
            self.raw("if _go == %d: _go = 0" % lab.else_id)
            lab.else_seen = True
            self.stack = self.stack[:lab.base]
        elif op == "end":
            self.end()
        elif op == "br":
            self.materialize()
            for t in self.br_lines(imm):
                self.line(t)
            self.flush()
        elif op == "br_if":
            cond = self.pop()[0]
            self.materialize()
            self.line("if %s:" % cond)
            for t in self.br_lines(imm):
                self.line(t, 1)
            self.flush()
        elif op == "br_table":
            idx = self.pop()[0]
            self.materialize()
            targets, default = imm
            self.line("_t = %s" % idx)
            for i, t in enumerate(targets):
                self.line(("if" if i == 0 else "elif") + " _t == %d:" % i)
                for x in self.br_lines(t):
                    self.line(x, 1)
            self.line("else:" if targets else "if True:")
            for x in self.br_lines(default):
                self.line(x, 1)
            self.flush()
        elif op == "return":
            self.materialize()
            self.line("return %s" % st_[-1][0] if self.results else "return")
            self.flush()
        elif op == "unreachable":
            self.materialize()
            self.line("raise Trap('unreachable')")
            self.flush()
        elif op == "drop":
            self.pop()
        elif op == "select":
            c, nc = self.pop()
            b, nb = self.pop()
            a, na = self.pop()
            self.push("(%s if %s else %s)" % (a, c, b), max(na, nb, nc) + 1)
        elif op == "local.get":
            self.push("l%d" % imm)
        elif op in ("local.set", "local.tee"):
            v = self.pop()[0]
            self.materialize()
            self.line("l%d = %s" % (imm, v))
            if op == "local.tee":
                self.push("l%d" % imm)
        elif op == "global.get":
            self.push("g%d" % imm)
        elif op == "global.set":
            v = self.pop()[0]
            self.materialize()
            self.line("g%d = %s" % (imm, v))
            self.globals_set.add(imm)
        elif op == "i32.const":
            self.push(str(imm & 0xFFFFFFFF))
        elif op == "i64.const":
            self.push(str(imm & 0xFFFFFFFFFFFFFFFF))
        elif op == "f64.const":
            self.push(_wf64_literal(imm))
        elif op == "call":
            ptypes, rtypes = self.ftype(imm)
            n = len(ptypes)
            args = [e for e, _ in st_[len(st_) - n:]] if n else []
            del st_[len(st_) - n:]
            self.materialize()
            call = "f%d(%s)" % (imm, ", ".join(args))
            if rtypes:
                d = len(st_)
                self.line("s%d = %s" % (d, call))
                st_.append(["s%d" % d, 0])
            else:
                self.line(call)
        elif op == "memory.size":
            self.push("(len(mem) >> 16)")
        elif op == "memory.grow":
            v = self.pop()[0]
            self.materialize()
            d = len(st_)
            self.line("s%d = _grow(%s)" % (d, v))
            st_.append(["s%d" % d, 0])
        elif op in _WLOAD:
            a, n = self.pop()
            self.push(_WLOAD[op] % (a if imm[1] == 0 else "(%s + %d)" % (a, imm[1])), n + 1)
        elif op in _WSTORE:
            v = self.pop()[0]
            a = self.pop()[0]
            self.materialize()
            self.line(_WSTORE[op] % (a if imm[1] == 0 else "(%s + %d)" % (a, imm[1]), v))
        elif op in _WBIN:
            b, nb = self.pop()
            a, na = self.pop()
            self.push(_WBIN[op] % (a, b), max(na, nb) + 1)
        elif op in _WUN:
            a, na = self.pop()
            self.push(_WUN[op] % a, na + 1)
        else:
            raise NotImplementedError("wasm op " + op)

    def render(self):
        lines = ["def f%d(%s):" % (self.fidx, ", ".join("l%d" % i for i in range(self.nparams)))]
        if self.globals_set:
            lines.append("    nonlocal " + ", ".join("g%d" % g for g in sorted(self.globals_set)))
        for i in range(self.nparams, len(self.ltypes)):
            lines.append("    l%d = %s" % (i, _WZERO[self.ltypes[i]]))
        lines.append("    _go = 0")
        lines += ["    " * ind + t for ind, t in self.out]
        src = "\n".join(lines)
        for lid, hi in self.loop_hi.items():
            src = src.replace("@HI%d@" % lid, str(hi))
        return src


def wasm_to_python(data):
    """Python source defining instantiate(imports) -> SimpleNamespace(memory, exports, types)."""
    mod = wasm_parse(data)
    if mod.elements or mod.tables:
        raise NotImplementedError("wasm tables")
    out = ["def instantiate(imports):"]
    mn, mx = mod.memories[0]
    out += ["    mem = bytearray(%d)" % (mn * 65536),
            "    def _grow(n):",
            "        old = len(mem) >> 16",
            "        if old + n > %d: return 0xFFFFFFFF" % (mx if mx is not None else 65536),
            "        mem.extend(bytes(n * 65536))",
            "        return old"]
    for i, (vt, mut, ((kind, v),)) in enumerate(mod.globals):
        val = {"i32.const": lambda: str(v & 0xFFFFFFFF), "i64.const": lambda: str(v & 0xFFFFFFFFFFFFFFFF),
               "f64.const": lambda: _wf64_literal(v)}[kind]()
        out.append("    g%d = %s" % (i, val))
    for i, (m_, n_, kind, _) in enumerate(mod.imports):
        if kind != 0:
            raise NotImplementedError("non-function wasm import")
        out.append("    f%d = imports[%r]" % (i, "%s.%s" % (m_, n_)))
    for i, f in enumerate(mod.funcs):
        src = _WasmFuncTranslator(mod, mod.n_func_imports + i, f).translate()
        out += ["    " + ln for ln in src.split("\n")]
    for _, off, data_ in mod.datas:
        if off is not None:
            ((_, v),) = off
            out.append("    mem[%d:%d] = %r" % (v, v + len(data_), bytes(data_)))
    if mod.start is not None:
        out.append("    f%d()" % mod.start)
    exports, types = [], {}
    for name, (kind, idx) in mod.exports.items():
        if kind == 0:
            exports.append("%r: f%d" % (name, idx))
            t = mod.types[mod.imports[idx][3]] if idx < mod.n_func_imports else \
                mod.types[mod.funcs[idx - mod.n_func_imports].type_idx]
            types[name] = ([_WVALTYPE[x] for x in t[0]], [_WVALTYPE[x] for x in t[1]])
        elif kind == 3:
            exports.append("%r: (lambda: g%d)" % (name, idx))
    out.append("    return _NS(memory=mem, exports={%s}, types=%r)" % (", ".join(exports), types))
    return "\n".join(out) + "\n"


_GAME_WASM_CODE = None


def _game_wasm_instantiate(now):
    global _GAME_WASM_CODE
    if _GAME_WASM_CODE is None:
        wasm = zlib.decompress(base64.b64decode("".join(GAME_WASM_B64)))
        _GAME_WASM_CODE = compile(wasm_to_python(wasm), "<game.wasm>", "exec")
    ns = dict(_WASM_HELPERS, _NS=SimpleNamespace)
    exec(_GAME_WASM_CODE, ns)
    return ns["instantiate"]({"Date.now": now})


# =============================================================================================================
# game.wasm instance exposed the way the JS bundle uses it (AssemblyScript loader glue)
# =============================================================================================================

# ejpSVPkUJ.js:807 function_00015 -- (alignLog2, signed, float) -> typed array kind
_KINDS = {(0, False, False): "u8", (0, True, False): "i8", (1, False, False): "u16", (1, True, False): "i16",
          (2, False, False): "u32", (2, True, False): "i32", (2, False, True): "f32", (3, False, True): "f64"}
_ARRAYBUFFERVIEW_STATICSIZE = 4   # ejpSVPkUJ.js:740 flag 4
_ARRAY = 2                        # flag 2: Array<T> carries its own length at +12
_VAL_SIGNED = 1 << 11
_VAL_FLOAT = 1 << 12


class _WasmMemory:
    def __init__(self, buf):
        self.buf = buf

    def read(self, off, n):
        if off < 0 or off + n > len(self.buf):
            raise IndexError("wasm memory read out of bounds")
        return bytes(self.buf[off:off + n])

    def write(self, off, data):
        if off < 0 or off + len(data) > len(self.buf):
            raise IndexError("wasm memory write out of bounds")
        self.buf[off:off + len(data)] = data


class Runtime:
    def __init__(self, now=lambda: float(int(time.time() * 1000))):
        inst = _game_wasm_instantiate(now)
        self.rtti_base = inst.exports["__rtti_base"]()
        self._mem = _WasmMemory(inst.memory)

        def wrap(name):
            f = inst.exports[name]
            has_result = bool(inst.types[name][1])

            def call(*args):
                # JS -> wasm i32 params use ToInt32; an i32 result is a signed JS number
                r = f(*[toint32(a) & 0xFFFFFFFF for a in args])
                return float((r ^ 0x80000000) - 0x80000000) if has_result else None
            return call

        self.w = SimpleNamespace(**{"_%d" % i: wrap("_%d" % i) for i in range(58)})
        pin, unpin = wrap("__pin"), wrap("__unpin")
        self.pin = lambda p: int(pin(p)) & 0xFFFFFFFF
        self.unpin = lambda p: unpin(p)

        # ejpSVPkUJ.js:25542  variable_04867 = __pin(_6(6)); variable_04868 = function_00009(variable_04867)
        self.state_ptr = float(self.pin(int(self.w._6(6))))
        self.state = self.view(int(self.state_ptr))
        # ejpSVPkUJ.js:25547  variable_04870 = new Uint32Array(variable_03384 = 1)
        self.scratch = TypedArray("u32", 1)
        # ejpSVPkUJ.js:31729  variable_05246 = __pin(_38(9)); variable_05247 = function_00009(variable_05246)
        self.state2_ptr = float(self.pin(int(self.w._38(9))))
        self.state2 = self.view(int(self.state2_ptr))

    def u32(self, addr):
        return struct.unpack("<I", self._mem.read(addr, 4))[0]

    def view(self, ptr):
        """ejpSVPkUJ.js:736 function_00009 -- typed-array view over an AssemblyScript array object."""
        rt_id = self.u32(ptr - 8)
        flags = self.u32(self.rtti_base + 4 + rt_id * 8)
        v = (flags >> 6) & 31
        align = v.bit_length() - 1 if v else -1
        data = ptr if flags & _ARRAYBUFFERVIEW_STATICSIZE else self.u32(ptr + 4)
        length = self.u32(ptr + 12) if flags & _ARRAY else self.u32(data - 4) >> align
        kind = _KINDS[(align, bool(flags & _VAL_SIGNED), bool(flags & _VAL_FLOAT))]
        return TypedArray(kind, length, self._mem, data)


# =============================================================================================================
# wss query token
#   token2 "<hex A>|<kanji B>" -> server-sent JS ᴎ︇̵(A) -> function_01153 -> split(":")[2]
#   -> function_01156 (prefix + "_" + digits(function_00041(nums))) -> prop_07498 (wasm _55) -> hex
# =============================================================================================================

_P_XOR = [58, 251, 150, 48, 207, 113, 51, 183, 166, 58, 234, 82]
_P_LFSR_SEED = 23320
_P_LFSR_TAPS = [2, 5, 9]
_P_SWAP_DIST = [1, 17, 25, 2, 7, 30, 27, 12, 18, 9, 29, 28, 28, 28, 8, 8]
_P_CHUNK = 6
_P_ROT = [1, 7, 5, 1, 7]


def _hex_bytes(s):
    return [int(s[i:i + 2], 16) for i in range(0, len(s), 2)]


def _swap_by_distances(a, dists):
    for d in reversed(dists):
        i = 0
        while i + d < len(a):
            a[i], a[i + d] = a[i + d], a[i]
            i += 2 * d


def _reverse_chunks(a, n):
    i = 0
    while i + n <= len(a):
        a[i:i + n] = a[i:i + n][::-1]
        i += n


def payload_decrypt(a_hex):
    """The function ᴎ︇̵ that token2's kanji part decodes to, applied to its hex part."""
    a = _hex_bytes(a_hex)
    for i in range(len(a)):
        t = (a[i] ^ _P_XOR[i % 12]) & 0xFF
        t = (t ^ (t >> 1)) & 0xFF
        t = (t ^ (t >> 2)) & 0xFF
        a[i] = (t ^ (t >> 4)) & 0xFF
    s = _P_LFSR_SEED
    for i in range(len(a)):
        a[i] = (a[i] ^ (s & 0xFF)) & 0xFF
        bit = 0
        for tap in _P_LFSR_TAPS:
            bit ^= (s >> tap) & 1
        s = ((s >> 1) | (bit << 15)) & 0xFFFF
    a.reverse()
    _swap_by_distances(a, _P_SWAP_DIST)
    _reverse_chunks(a, _P_CHUNK)
    for i in range(len(a)):
        r = _P_ROT[i % 5]
        a[i] = ((a[i] >> r) | (a[i] << (8 - r))) & 0xFF
    return "".join(chr(x & 0xFF) for x in a)


# function_01182 (ejpSVPkUJ.js:83941): innerHTML of a cloned <u> holding these three children
_FP_HTML = '<h3 class="n16">Fox</h3><span class="n62">Fox</span><h2 class="n78">Hotel</h2>'
_FP_CHILDREN = 3
_S1 = [13, 3, 4, 10, 14, 12, 11, 6, 2, 1, 5, 9, 8, 15, 0, 7]     # variable_18425
_S2 = [8, 14, 10, 4, 0, 13, 3, 11, 12, 1, 7, 9, 15, 2, 6, 5]     # variable_18430
_S3 = [4, 13, 15, 3, 14, 7, 2, 10, 8, 9, 12, 6, 1, 5, 11, 0]     # variable_18419
_S4 = [11, 4, 10, 0, 7, 1, 13, 8, 5, 9, 2, 3, 6, 15, 12, 14]     # variable_18422
_K4 = [129, 178, 55, 89]                                         # variable_18415
_SWAP4 = [26, 3, 27, 16]                                         # variable_18421
_XOR4 = [177, 33, 69, 42]                                        # variable_18423
_ROT7 = [3, 6, 5, 3, 4, 1, 3]                                    # variable_18431


def dom_fingerprint():
    out, v = [], 0
    for i, ch in enumerate(_FP_HTML):
        v = (31 * v + ord(ch)) & 0xFF
        if i % 8 == 7:
            out.append(v)
            v = 0
    out.append(v)
    out.append(_FP_CHILDREN & 0xFF)
    return out


def _nib(box, b):
    return ((box[(b >> 4) & 15] << 4) | box[b & 15]) & 0xFF


def function_01153(s):
    """ejpSVPkUJ.js:83939: DOM-fingerprint swap, then 7 byte stages and a reverse."""
    fp = dom_fingerprint()
    b = _hex_bytes(s)
    k = (len(fp) & ~1) - 2
    while k >= 0 and len(b) >= 2:
        i = (fp[k] ^ 91) % len(b)
        j = (fp[k + 1] ^ 91) % len(b)
        b[i], b[j] = b[j], b[i]
        k -= 2
    a = _hex_bytes("".join(chr(x) for x in b))       # function_01158
    a = [SBOX[x] for x in a]                          # function_01170
    _reverse_chunks(a, 6)                             # function_01154
    for i in range(0, len(a) - 1, 2):                 # function_01164
        x, y = a[i], a[i + 1]
        y = (y ^ ((x + 150) & 0xFF)) & 0xFF
        a[i], a[i + 1] = (x ^ ((y + 206) & 0xFF)) & 0xFF, y
    for i in range(len(a)):                           # function_01159
        b_ = (a[i] ^ _K4[3]) & 0xFF
        b_ = _nib(_S1, b_) ^ _K4[2]
        b_ = _nib(_S2, b_) ^ _K4[1]
        b_ = _nib(_S3, b_) ^ _K4[0]
        a[i] = _nib(_S4, b_)
    _swap_by_distances(a, _SWAP4)                     # function_01163
    for i in range(len(a)):                           # function_01167
        a[i] = (a[i] ^ _XOR4[i % 4]) & 0xFF
    for i in range(len(a)):                           # function_01165
        r = _ROT7[i % 7]
        a[i] = ((a[i] >> r) | (a[i] << (8 - r))) & 0xFF
    a.reverse()                                       # function_01151
    return "".join(chr(x) for x in a)


class TokenBuilder:
    def __init__(self, rt):
        self.rt = rt
        # function_01102 (ejpSVPkUJ.js:73907): cipher key table copied once into a pinned Uint8Array
        self._key_ptr = rt.pin(int(rt.w._11(len(CIPHER_KEY))))
        kv = rt.view(self._key_ptr)
        for i, v in enumerate(CIPHER_KEY):
            kv.set(i, v)

    def plain_token(self, decoded):
        """function_01173 -> function_01156: "p_[n0,..,n5]" (3rd ':' field) -> "p_" + digits."""
        prefix, nums = decoded.split(":")[2].split("_", 1)
        mixed = function_00041([float(x) for x in json.loads(nums)]).tolist()
        return prefix + "_" + "".join(str(int(x)) for x in mixed)

    def encrypt(self, text):
        """prop_07498 = function_01101: [0x02] + utf8(text) -> wasm _55(key, data, 0, 0) in place."""
        data = [2] + list(text.encode("utf-8"))
        ptr = self.rt.pin(int(self.rt.w._11(len(data))))
        view = self.rt.view(ptr)
        for i, v in enumerate(data):
            view.set(i, v)
        self.rt.w._55(self._key_ptr, ptr, 0, 0)
        out = [int(view.get(i)) for i in range(len(data))]
        self.rt.unpin(ptr)
        return out

    def query_from_token2(self, token2_body):
        a_hex, _, b = token2_body.partition("|")
        digest = hashlib.sha256(b.encode("utf-8")).hexdigest()
        if digest != PAYLOAD_SHA256:
            raise RuntimeError("token2 sent a different JS payload (sha256 %s); payload_decrypt() must be "
                               "re-derived from it" % digest)
        token = self.plain_token(function_01153(payload_decrypt(a_hex)))
        return "".join("%02x" % x for x in self.encrypt(token)), token


# =============================================================================================================
# First ws message ("hello", sent in onopen, ejpSVPkUJ.js:77771) and the client -> server frame cipher
#   [16] prop_07611 = "<a>_" + abs(function_00044(b))   token.starve.io/token?id=0 -> "a_b"
#   [18] prop_07612 = "<a>_" + abs(function_00167(b))   token2/b52b... entry 0 "a_b"
#   [19] prop_07613 = "<a>_" + abs(function_00465(b))   token2/b52b... entry 1 "a_b"
#   [4]  prop_00310 = kot2[:6] + random14[6:]           kot2 = baguette(kot1), kot1 from accounts.js
# =============================================================================================================

# js/token.js window.baguette(): kot1 (accounts.js) -> kot2
_BN = [75, 82, 124, 1, 3, 184, 174, 37, 193, 33, 29, 217, 171, 79, 159, 33, 232, 0, 10, 21, 25, 90, 182, 43, 248, 82, 137, 126, 104, 44]
_BR = [37, 199, 74, 242, 60, 185, 34, 80, 66, 160, 33, 136, 60, 120, 19, 181, 205, 201, 196, 59, 9, 52, 55, 78, 222, 222, 152, 139, 110, 195]
_BH = [22, 133, 125, 129, 203, 61, 169, 0, 168, 80, 191, 194, 173, 221, 187, 170, 196, 80, 238, 136, 18, 236, 212, 96, 150, 62, 45, 104, 245, 202]
_BT = [130, 243, 195, 87, 202, 26, 198, 120, 191, 141, 96, 76, 159, 131, 233, 179, 3, 50, 3, 127, 212, 21, 2, 242, 164, 252, 210, 233, 220, 82]
_BA = [19, 232, 252, 149, 171, 247, 166, 56, 5, 232, 217, 228, 49, 13, 86, 190, 25, 226, 194, 87, 11, 147, 250, 1, 156, 227, 210, 57, 37, 181]
_BC = [111, 57, 53, 64, 155, 73, 187, 232, 162, 76, 3, 44, 211, 190, 133, 238, 144, 173, 214, 105, 160, 123, 180, 165, 23, 232, 252, 174, 202, 176]
_BF = [244, 184, 244, 92, 17, 85, 173, 243, 145, 13, 184, 125, 69, 153, 197, 9, 4, 253, 198, 186, 38, 193, 188, 196, 7, 186, 63, 65, 49, 176]


def kot1_from_accounts_js(src):
    """accounts.js: `const e = [..]; window[a(c)] = e;` with a(c) == "kot1"."""
    name = re.search(r"window\[a\(c\)\]\s*=\s*(\w+)", src).group(1)
    return [int(x) for x in re.search(r"const %s\s*=\s*\[([^\]]*)\]" % name, src).group(1).split(",")]


def baguette(kot1):
    out, prev = [], 0
    for i, v in enumerate(kot1):
        code = (v ^ _BN[i + 2] ^ _BR[i + 1] ^ _BH[i + 3] ^ ((_BT[i + prev % 4] + _BA[i + 2]) % 241)
                ^ _BC[i + 1 + prev % 3] ^ _BF[i])
        prev = v
        out.append(chr(code))
    return "".join(out)


def client_token(kot2, rnd=random):
    """prop_00310: global_00012.prop_00307(14) with the first 6 chars replaced by kot2's."""
    s = "".join(chr(48 + rnd.randrange(74)) for _ in range(14))
    return kot2[:6] + s[6:]


def _split_token(s):
    a, _, b = s.strip().partition("_")
    return a, float(b)


def token_field(token_body):
    """token.starve.io/token?id=0 "a_b" -> prop_07611"""
    a, b = _split_token(token_body)
    return "%s_%d" % (a, abs(function_00044(b)))


def b52b_fields(body):
    """token2/b52b... "a_b,c_d,e_f" -> (prop_07612, prop_07613, key07797, key07798)"""
    parts = body.strip().split(",")
    a0, b0 = _split_token(parts[0])
    a1, b1 = _split_token(parts[1])
    k12 = abs(function_00167(b0))  # :85938 Math.abs(function_00167(..))
    k13 = abs(function_00465(b1))
    return "%s_%d" % (a0, k12), "%s_%d" % (a1, k13), k12, k13


def hello_message(nickname, token07611, token00310, f07612, f07613, screen=(1280, 800), version=52,
                  token00311="", skins=(0, 0, 0, 0, 1, 0)):
    """ejpSVPkUJ.js:77771 (fields not derived from tokens are the defaults seen in a browser)."""
    return [nickname, screen[0] + 200, screen[1] + 200, version, token00310, token00311, 0, *skins,
            0, 0, None, token07611, "_", f07612, f07613]


def js_stringify(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False)


def encrypt_frame(payload, rnd=os.urandom):
    """ws.send wrapper (:77081): [r0, r1, enc(type, data)], key = r0 << 8 | r1; str -> type 0, bytes -> 1."""
    if isinstance(payload, str):
        kind, data = 0, payload.encode("utf-8")
    else:
        kind, data = 1, bytes(payload)
    r0, r1 = rnd(2)
    buf = [float(kind)] + [float(x) for x in data]
    function_00852(buf, float(r0 << 8 | r1))
    return bytes([r0, r1] + [int(x) & 0xFF for x in buf])


# =============================================================================================================
# Server -> client binary decoder: function_00232 (ejpSVPkUJ.js:30961), keys prop_07797/prop_07798 = k12/k13
#   1. even bytes ^= k12 & 255, odd bytes ^= k13 & 255                              (function_00233)
#   2. buf[0] % 4 -> in-place wasm transform with a constant table:
#        0 -> _48 (function_00129)  1 -> _12 (function_00780)  2 -> _39 (function_00739)  3 -> _7 (function_00537)
#   3. result = buf[2:]; result[0] is the message type
# =============================================================================================================

RECV_TABLES = {
    'function_00129': [64, 153, 183, 129, 97, 181, 56, 144, 235, 147, 23, 6, 54, 223, 238, 76, 42, 168, 39, 176, 93, 44, 145, 71, 141, 241, 215, 187, 187, 156, 34, 213, 7, 15, 207, 129, 184, 205, 100, 115, 193, 91, 154, 2, 50, 206, 64, 173, 137, 181, 250, 153, 24, 155, 251, 69, 136, 125, 216, 85, 62, 98, 231, 16, 128, 217, 148, 18, 95, 157, 69, 18, 38, 247, 129, 33, 18, 253, 142, 187, 101, 185, 249, 36, 63, 99, 116, 28, 89, 12, 96, 26, 131, 22, 255, 230, 63, 97, 95, 218, 160, 116, 131, 49, 154, 224, 3, 120, 163, 44, 5, 19, 52, 206, 88, 105, 112, 55, 245, 96, 97, 239, 30, 149, 19, 32, 57, 154, 242, 247, 252, 188, 146, 21, 17, 253, 147, 43, 213, 85, 193, 108, 249, 139, 189, 14, 126, 102, 79, 52, 62, 79, 69, 51, 98, 108, 215, 166, 219, 109, 215, 180, 229, 105, 0, 245, 23, 137, 89, 112, 211, 85, 246, 191, 10, 104, 203, 247, 54, 225, 69, 142, 87, 133, 11, 174, 139, 155, 160, 19, 152, 218, 57, 6, 45, 60, 66, 242, 114, 49, 123, 155, 54, 10, 48, 98, 141, 10, 215, 201, 86, 76, 157, 102, 112, 195, 35, 240, 177, 112, 184, 168, 183, 37, 127, 77, 70, 99, 10, 117, 98, 56, 173, 65, 140, 226, 201, 112, 241, 77, 210, 217, 113, 135, 98, 242, 40, 72, 21, 32, 166, 45, 34, 68, 140, 227, 95, 40, 117, 166, 167, 112, 128, 220, 40, 65, 200, 137, 157, 189, 250, 97, 153, 15, 19, 123, 22, 175, 202, 22, 205, 217, 4, 9, 214, 104, 72, 20, 219, 223, 92, 206, 221, 162, 202, 82, 107, 19, 213, 116, 28, 215, 198, 104, 228, 245, 250, 123, 170, 200, 252, 8, 187, 4, 120, 76, 225, 65, 244, 246, 186, 203, 191, 227, 221, 242, 95, 63, 60, 82, 27, 79, 40, 49, 31, 94, 166, 229, 208, 153, 51, 91, 193, 76, 251],
    'function_00780': [66, 217, 249, 32, 167, 138, 187, 144, 78, 242, 60, 198, 70, 14, 232, 89, 123, 105, 218, 131, 81, 80, 154, 246, 241, 73, 172, 253, 93, 193, 91, 254, 139, 149, 141, 187, 72, 14, 186, 155, 39, 224, 184, 169, 231, 129, 5, 2, 232, 140, 20, 207, 226, 91, 50, 57, 137, 244, 147, 241, 45, 249, 83, 14, 56, 12, 26, 31, 135, 106, 192, 169, 231, 163, 154, 17, 90, 211, 53, 204, 151, 56, 195],
    'function_00739': [140, 110, 19, 93, 64, 170, 156, 132, 38, 162, 55, 211, 157, 218, 130, 168, 49, 99, 172, 51, 200, 33, 189, 16, 175, 0, 60, 92, 237, 98, 137, 188, 141, 143, 195, 70, 17, 62, 159, 209, 133, 127, 124, 115, 37, 17, 238, 91, 156, 75, 122, 118, 153, 107, 231, 142, 163, 254, 255, 220, 108, 245, 253, 186, 109, 252, 15, 21, 47, 135, 227, 194, 13, 52, 201, 19, 52, 233, 81, 63, 140, 188, 8, 147, 22, 161, 184, 165, 176, 210, 30, 205, 137, 114, 89, 53, 68, 208, 24, 187, 74, 33, 75, 134, 7, 103],
    'function_00537': [20, 57, 72, 250, 145, 227, 231, 112, 202, 172, 254, 45, 5, 254, 46, 182, 82, 157, 124, 150, 245, 35, 102, 24, 68, 70, 48, 246, 145, 4, 117, 181, 102, 9, 94, 94, 36, 207, 94, 204, 18, 28, 155, 0, 55, 152, 140, 235, 80, 211, 134, 125, 146, 221, 240, 73, 130, 203, 206, 196, 231, 81, 161, 150, 36, 161, 68, 84, 241, 146, 199, 141, 131, 167, 186, 225, 133, 192, 226, 32, 142, 82, 56, 30, 225, 201, 16, 147, 113, 235, 252, 128, 180, 128, 66, 190],
}

_RECV_BRANCH = {0: ("_48", "function_00129", 5), 1: ("_12", "function_00780", 4),
                2: ("_39", "function_00739", 5), 3: ("_7", "function_00537", 5)}


class RecvDecoder:
    def __init__(self, rt, k12, k13):
        self.rt, self.k12, self.k13 = rt, int(k12) & 255, int(k13) & 255
        self._tables = {}
        self._bufs = {}  # length -> (ptr, data offset); the JS also caches one wasm buffer per length

    def _alloc(self, n):
        ptr = int(self.rt.pin(int(self.rt.w._11(n))))  # __pin(_11(n)) -> Uint8Array object
        return ptr, self.rt.view(ptr).offset

    def _table(self, key):
        if key not in self._tables:
            data = bytes(RECV_TABLES[key])
            ptr, off = self._alloc(len(data))
            self.rt._mem.write(off, data)
            self._tables[key] = ptr
        return self._tables[key]

    def decode(self, data):
        buf = bytearray(data)
        for i in range(0, len(buf), 2):
            buf[i] ^= self.k12
        for i in range(1, len(buf), 2):
            buf[i] ^= self.k13
        if buf:
            fn, key, nzero = _RECV_BRANCH[buf[0] % 4]
            n = len(buf)
            if n not in self._bufs:
                self._bufs[n] = self._alloc(n)
            ptr, off = self._bufs[n]
            self.rt._mem.write(off, bytes(buf))
            getattr(self.rt.w, fn)(self._table(key), ptr, *([0] * nzero))
            buf = bytearray(self.rt._mem.read(off, n))
        return bytes(buf[2:])


# =============================================================================================================
# Network: requests with a Chrome-like TLS setup, WebSocket over the taken-over socket
# =============================================================================================================

DOMAIN = "starve.io"
LIST_URL = "https://starve.io/list"
TOKEN2_URL = "https://token2.starve.io/67e6b8530b4f990d95905a28"
SERVER_ID = "osakapvp1"
NICKNAME = "[{n}] claude code"   # hello field 0 ({n} = bot number); "" -> server names you "unnamed#N"
BOTS = 10                  # bots kept in the game; each joins in turn (see TOKEN2_INTERVAL) and rejoins after dying
# token2 answers an empty body when fetched again within ~90 s, and every connection needs a fresh token,
# so bots join one at a time at most every TOKEN2_INTERVAL seconds (the rate limit is respected, not bypassed)
TOKEN2_INTERVAL = 100.0
# said in game chat ([32, text], ejpSVPkUJ.js:76648 prop_07749) right after joining and then periodically,
# so other players can see this player is an automated client run by Claude Code
ANNOUNCE = "I'm Claude Code (AI bot)"
ANNOUNCE_EVERY = 30.0
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

# Chrome's TLS1.2 cipher order (TLS1.3 suites are fixed by OpenSSL and already match).
CHROME_CIPHERS = ":".join([
    "ECDHE-ECDSA-AES128-GCM-SHA256", "ECDHE-RSA-AES128-GCM-SHA256",
    "ECDHE-ECDSA-AES256-GCM-SHA384", "ECDHE-RSA-AES256-GCM-SHA384",
    "ECDHE-ECDSA-CHACHA20-POLY1305", "ECDHE-RSA-CHACHA20-POLY1305",
    "ECDHE-RSA-AES128-SHA", "ECDHE-RSA-AES256-SHA",
    "AES128-GCM-SHA256", "AES256-GCM-SHA384", "AES128-SHA", "AES256-SHA",
])


class ChromeTLSAdapter(HTTPAdapter):
    def _ctx(self):
        ctx = ssl.create_default_context()
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        ctx.set_ciphers(CHROME_CIPHERS)
        ctx.set_alpn_protocols(["http/1.1"])  # WebSocket upgrade needs HTTP/1.1
        return ctx

    def init_poolmanager(self, *a, **kw):
        kw["ssl_context"] = self._ctx()
        return super().init_poolmanager(*a, **kw)

    def proxy_manager_for(self, *a, **kw):
        kw["ssl_context"] = self._ctx()
        return super().proxy_manager_for(*a, **kw)


def new_session():
    s = requests.Session()
    s.mount("https://", ChromeTLSAdapter())
    s.headers.update({"User-Agent": UA})
    return s


# ---------------------------------------------------------------- frames (RFC 6455)

def _xor_mask(data, mask):
    n = len(data)
    if not n:
        return b""
    key = (mask * (n // 4 + 1))[:n]
    return (int.from_bytes(data, "little") ^ int.from_bytes(key, "little")).to_bytes(n, "little")


class WSConn:
    def __init__(self, resp):
        self.resp = resp
        fp = resp.raw._fp.fp  # http.client's buffered reader: may already hold frame bytes
        self.sock = resp.raw._connection.sock if resp.raw._connection else fp.raw._sock
        # take over whatever the buffered reader already holds, then read the socket directly
        # (a socket.makefile() reader becomes unusable after its first timeout)
        self.buf = b""
        self.sock.setblocking(False)
        try:
            while True:
                chunk = fp.read1(65536)
                if not chunk:
                    break
                self.buf += chunk
        except (BlockingIOError, ssl.SSLWantReadError, OSError):
            pass
        self.sock.setblocking(True)
        self.timeout = None

    def _read(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise ConnectionError("socket closed")
            self.buf += chunk
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def send(self, opcode, payload=b""):
        if isinstance(payload, str):
            payload = payload.encode()
        n = len(payload)
        head = bytes([0x80 | opcode])
        if n < 126:
            head += bytes([0x80 | n])
        elif n < 65536:
            head += bytes([0x80 | 126]) + struct.pack(">H", n)
        else:
            head += bytes([0x80 | 127]) + struct.pack(">Q", n)
        mask = os.urandom(4)
        self.sock.sendall(head + mask + _xor_mask(payload, mask))

    def recv(self):
        if not self.buf and self.timeout is not None and not self.sock.pending():
            if not select.select([self.sock], [], [], self.timeout)[0]:
                raise TimeoutError
        b0, b1 = self._read(2)
        opcode, n = b0 & 0x0F, b1 & 0x7F
        if n == 126:
            n = struct.unpack(">H", self._read(2))[0]
        elif n == 127:
            n = struct.unpack(">Q", self._read(8))[0]
        mask = self._read(4) if b1 & 0x80 else None
        data = self._read(n)
        if mask:
            data = _xor_mask(data, mask)
        if opcode == 9:  # ping -> pong
            self.send(10, data)
        return opcode, data

    def settimeout(self, t):
        """Wait at most t seconds for the next frame to start (TimeoutError); a started frame is read fully."""
        self.timeout = t

    def close(self):
        try:
            self.send(8, struct.pack(">H", 1000))
        except OSError:
            pass
        self.resp.close()


def ws_connect(session, wss_url, origin="https://starve.io", timeout=10):
    url = "https://" + wss_url[len("wss://"):] if wss_url.startswith("wss://") else wss_url
    key = base64.b64encode(os.urandom(16)).decode()
    headers = {
        "Host": url.split("/")[2],
        "Connection": "Upgrade",
        "Upgrade": "websocket",
        "Sec-WebSocket-Version": "13",
        "Sec-WebSocket-Key": key,
        "Origin": origin,
        "Pragma": "no-cache",
        "Cache-Control": "no-cache",
        "Accept-Encoding": "gzip, deflate, br, zstd",
        "Accept-Language": "ja,en-US;q=0.9,en;q=0.8",
    }
    resp = session.get(url, headers=headers, stream=True, timeout=timeout, allow_redirects=False)
    if resp.status_code != 101:
        body = resp.raw.read(300, decode_content=False) if resp.raw else b""
        resp.close()
        return None, resp, body
    expect = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
    if resp.headers.get("Sec-WebSocket-Accept") != expect:
        resp.close()
        raise ConnectionError("bad Sec-WebSocket-Accept")
    return WSConn(resp), resp, b""


# ---------------------------------------------------------------- starve specifics

def get_server(session, server_id):
    r = session.get(LIST_URL, timeout=10)
    r.raise_for_status()
    for region in r.json():
        hosts = [region["n"] + str(p[0]) for p in region["p"]]
        for name, reg, *_ in region["l"]:
            if reg + name == server_id:
                return {"id": server_id, "hosts": hosts}
    raise LookupError(server_id)


TOKEN2_HEADERS = {
    # Without "Sec-Fetch-Mode: cors" token2 still answers 200 with a well-formed body, but the token
    # it yields is silently rejected at the wss handshake (Cloudflare 520). TLS fingerprint and
    # HTTP/2 do not matter.
    "Sec-Fetch-Mode": "cors",
    "Sec-Fetch-Site": "same-site",
    "Sec-Fetch-Dest": "empty",
    "Origin": "https://starve.io",  # without it the kanji payload part is empty
    "Referer": "https://starve.io/",
    "Accept": "*/*",
    "Content-Type": "application/x-www-form-urlencoded",
}


ACCOUNTS_JS_URL = "https://token.starve.io/accounts.js"
TOKEN_ID_URL = "https://token.starve.io/token?id=0"
TOKEN2_B52B_URL = "https://token2.starve.io/b52b1cb2eac2d61908cca9cb"
SCRIPT_HEADERS = {"Sec-Fetch-Mode": "no-cors", "Sec-Fetch-Site": "same-site", "Sec-Fetch-Dest": "script",
                  "Referer": "https://starve.io/", "Accept": "*/*"}


def _get(session, url, headers):
    r = session.get(url, headers=headers, timeout=10)
    r.raise_for_status()
    if not r.text:
        raise RuntimeError(f"{url} returned an empty body (token2 rate limit? wait ~100 s)")
    return r.text


def prepare(session, server, nickname=""):
    """Everything the browser fetches/computes before onopen: wss URL, the first message, and the
    receive decoder (keyed by the same token2 b52b values)."""
    kot1 = kot1_from_accounts_js(_get(session, ACCOUNTS_JS_URL, SCRIPT_HEADERS))
    # same moment as the browser (PLAY click): token2 67e6, token?id=0, token2 b52b
    # token2 is rate limited: back-to-back fetches (~<90 s) return an empty body
    t2 = _get(session, TOKEN2_URL, TOKEN2_HEADERS)
    tok = _get(session, TOKEN_ID_URL, TOKEN2_HEADERS)
    b52b = _get(session, TOKEN2_B52B_URL, TOKEN2_HEADERS)
    global R
    R = rt = Runtime()  # one game.wasm instance, shared by the token cipher, hello converters and decoder
    query, _ = TokenBuilder(rt).query_from_token2(t2)
    f12, f13, k12, k13 = b52b_fields(b52b)
    msg = hello_message(nickname, token_field(tok), client_token(baguette(kot1)), f12, f13)
    url = f"wss://{random.choice(server['hosts'])}.{DOMAIN}/{server['id']}?{query}"
    return url, msg, RecvDecoder(rt, k12, k13)


# ---------------------------------------------------------------- game messages

SCREEN = (1280, 800)        # matches hello_message() screen; [15,...] carries the visible world rect
PING_EVERY = 60.0           # ejpSVPkUJ.js:76688 prop_07541 = 60000 ms, ping() sends prop_07537 = "[26]"
PLAYER_TYPE = 0             # unit type of players (variable_05637.prop_02589, first counter value)


def parse_units(msg):
    """Binary types 0/1 (ejpSVPkUJ.js:76001 prop_07228): 2-byte header, then 20-byte records.
    u16 view: [0]=pid_lo|angle<<8, [1]=flags, [2]=type, [3]=x, [4]=y, [5]=id|pid_hi<<14, [6..9]=extra"""
    out = []
    for i in range((len(msg) - 2) // 20):
        off = 2 + 20 * i
        u = struct.unpack_from("<10H", msg, off)
        pid = msg[off] | (u[5] >> 14) << 8
        x, y = (v - 65536 if v >= 65000 else v for v in (u[3], u[4]))
        out.append({"pid": pid, "id": u[5] & 16383, "flags": u[1], "type": u[2], "x": x, "y": y,
                    "angle": msg[off + 1], "extra": u[6:]})
    return out


def show_text(data):
    s = data.decode("utf-8", "replace")
    try:
        m = json.loads(s)
    except ValueError:
        return f"text   {len(data):6}B {s[:200]}"
    if isinstance(m, list) and m and m[0] == 3:
        players = ", ".join(f"{p.get('i')}:{p.get('n')}" for p in m[4]) if isinstance(m[4], list) else "?"
        return f"text   {len(data):6}B init [3,...] my id={m[9]} players=[{players}]"
    return f"text   {len(data):6}B {s[:200]}"


class Session:
    def __init__(self, ws, dec, name="", t0=None):
        self.ws, self.dec, self.name = ws, dec, name
        self.t0 = time.time() if t0 is None else t0
        self.my_id = None
        self.view_cell = None
        self.last_ping = time.time()
        self.last_announce = None  # set when the init message arrives (we are in the world from then on)

    def announce(self):
        self.last_announce = time.time()
        self.send_json([32, ANNOUNCE])

    def log(self, direction, text):
        _log(self.t0, self.name, f"{direction} {text}")

    def send_json(self, obj):
        s = js_stringify(obj) if not isinstance(obj, str) else obj
        frame = encrypt_frame(s)
        self.ws.send(2, frame)  # the client sends a Uint8Array -> binary ws frame
        self.log("SEND", f"{len(frame):6}B {s[:200]}   ({frame[:24].hex()}{'..' if len(frame) > 24 else ''})")

    def on_units(self, units):
        for u in units:
            if u["pid"] == self.my_id and u["type"] == PLAYER_TYPE and not u["flags"] & 1:
                # ejpSVPkUJ.js:76683: send [15, left, top, w, h] when the 100-unit camera cell changes
                left, top = int(u["x"] - SCREEN[0] / 2), int(u["y"] - SCREEN[1] / 2)
                cell = (left // 100, top // 100)
                if cell != self.view_cell:
                    self.view_cell = cell
                    self.send_json([15, left, top, SCREEN[0], SCREEN[1]])

    def handle(self, op, data):
        if op == 1:
            self.log("RECV", show_text(data))
            try:
                m = json.loads(data)
                if isinstance(m, list) and m and m[0] == 3:
                    self.my_id = m[9]  # ejpSVPkUJ.js:76869
                    self.announce()
            except ValueError:
                pass
        elif op == 2:
            msg = self.dec.decode(data)
            kind = msg[0] if msg else None
            line = f"bin    {len(data):6}B type={kind} {msg.hex()[:96]}"
            if kind in (0, 1):
                units = parse_units(msg)
                me = [u for u in units if u["pid"] == self.my_id and u["type"] == PLAYER_TYPE]
                line += f"  units={len(units)}" + (f" me=({me[0]['x']},{me[0]['y']})" if me else "")
                self.log("RECV", line)
                self.on_units(units)
                return
            if kind == 25 and len(msg) > 1:  # ejpSVPkUJ.js:76741 prop_07765: game over, msg[1] = cause (6 = wolf)
                line += f"  GAME OVER cause={msg[1]}"
            self.log("RECV", line)
        elif op == 8:
            code = struct.unpack(">H", data[:2])[0] if len(data) >= 2 else None
            self.log("RECV", f"close code={code} reason={data[2:].decode('utf-8', 'replace')!r}")
        else:
            self.log("RECV", f"op={op} {len(data)}B {data[:32].hex()}")

    def run(self, stop):
        """Until the server closes, the connection drops, or `stop` (threading.Event) is set."""
        self.ws.settimeout(1.0)
        try:
            while not stop.is_set():
                if time.time() - self.last_ping >= PING_EVERY:
                    self.last_ping = time.time()
                    self.send_json("[26]")
                if self.last_announce is not None and time.time() - self.last_announce >= ANNOUNCE_EVERY:
                    self.announce()
                try:
                    op, data = self.ws.recv()
                except (socket.timeout, TimeoutError):
                    continue
                self.handle(op, data)
                if op == 8:
                    return
        except (ConnectionError, OSError) as e:
            self.log("----", f"closed: {e}")


_print_lock = threading.Lock()


def _log(t0, name, text):
    with _print_lock:
        print(f"[{time.time() - t0:8.2f}] {name:>26} {text}", flush=True)


class JoinGate:
    """First come, first served turns to join. A turn starts at least TOKEN2_INTERVAL after the previous one
    (token2 rate limit) and is exclusive, which also keeps the shared `R` of the JS ports to one bot."""

    def __init__(self, interval):
        self.interval = interval
        self.cond = threading.Condition()
        self.queue = []
        self.busy = False
        self.last = None

    def wait_turn(self, who, stop):
        with self.cond:
            self.queue.append(who)
            try:
                while not stop.is_set():
                    if self.queue[0] == who and not self.busy:
                        wait = 0 if self.last is None else self.last + self.interval - time.time()
                        if wait <= 0:
                            self.busy = True
                            self.last = time.time()
                            return True
                        self.cond.wait(min(wait, 1.0))
                    else:
                        self.cond.wait(1.0)
                return False
            finally:
                self.queue.remove(who)
                self.cond.notify_all()

    def done(self):
        with self.cond:
            self.busy = False
            self.cond.notify_all()


def run_bot(n, server, gate, stop, t0):
    name = NICKNAME.format(n=n)
    lives = 0
    while not stop.is_set():
        if not gate.wait_turn(n, stop):
            return
        try:
            s = new_session()
            _log(t0, name, "---- joining: fetching tokens")
            tp = time.time()
            url, msg, dec = prepare(s, server, name)
            ws, resp, body = ws_connect(s, url)
        except Exception as e:  # noqa: BLE001  (network errors, token2 rate limit, ...): retry on a later turn
            _log(t0, name, f"---- join failed: {e!r}")
            continue
        finally:
            gate.done()
        if ws is None:
            _log(t0, name, f"---- HTTP {resp.status_code} {body[:120]!r}")
            continue
        lives += 1
        _log(t0, name, f"---- HTTP 101, prepared in {time.time() - tp:.1f}s (life #{lives})")
        sess = Session(ws, dec, name, t0)
        try:
            sess.send_json(msg)  # hello
            sess.run(stop)
        except OSError as e:
            _log(t0, name, f"---- closed: {e!r}")
        ws.close()
        if not stop.is_set():
            _log(t0, name, "---- disconnected; queued to rejoin")


def main(bots=BOTS, duration=None):
    t0 = time.time()
    server = get_server(new_session(), SERVER_ID)
    print(f"{bots} bot(s) on {SERVER_ID}; one joins every {TOKEN2_INTERVAL:.0f}s at most (token2 rate limit)")
    stop = threading.Event()
    gate = JoinGate(TOKEN2_INTERVAL)
    threads = [threading.Thread(target=run_bot, args=(n, server, gate, stop, t0), daemon=True)
               for n in range(1, bots + 1)]
    for t in threads:
        t.start()
        time.sleep(0.05)  # queue them in bot-number order
    try:
        while any(t.is_alive() for t in threads) and (duration is None or time.time() - t0 < duration):
            time.sleep(0.5)
    except KeyboardInterrupt:
        print("stopping...")
    stop.set()
    for t in threads:
        t.join(timeout=5)
    return True


if __name__ == "__main__":
    # python wss_requests.py [--bots N] [seconds]   (no seconds: run until Ctrl+C)
    args = sys.argv[1:]
    n_bots = BOTS
    if "--bots" in args:
        i = args.index("--bots")
        n_bots = int(args[i + 1])
        del args[i:i + 2]
    sys.exit(0 if main(n_bots, float(args[0]) if args else None) else 1)
