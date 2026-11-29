"""Decode the Lean witness data and check it against the published witness.

Usage: python3 -I scripts/verify_data.py [witness_262144_v3.json]

Parses `C1aUpper/Data0.lean` to `C1aUpper/Data3.lean` and the constants in
`C1aUpper/Witness.lean`, rebuilds the base-2^99 number `A` exactly as
`C1aUpper.packD` does, and checks:

* the decoded heights are the witness heights (when the JSON is given, its SHA-256 must be the
  published one and its `weights` must equal the decoded heights);
* every digit of `A` is the corresponding height, and `A < 2^(99 N)`;
* `N`, `amax`, `S` and `M` in `Witness.lean` match the heights, and `M` is the exact maximum
  autoconvolution value (one big-integer squaring of `A`);
* `A mod (2^127 - 1)` is the value that the kernel checks in `C1aUpper.Witness.fingerprint`;
* `2 N M / S^2` is the rational in `Challenge.lean`.

It uses only the Python standard library.
"""

import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WITNESS_SHA256 = "3d395c6a3ce7616d2ff4360b3e78484663a8a0f28bdf7ec641b4875ab6908775"
HEIGHTS_SHA256 = "539d7ce394fa631c14943466141fe09a4a9aa7b216558ef647192215fcd61c69"
BOUND = Fraction(24440309691768679463247675392, 16264647129627086646956500225)
CHUNK_RE = re.compile(r"^def (c\d+_\d+) : Nat × Nat := \((\d+), (0x[0-9a-f]+|0)\)$")


def lean_nat(text, name):
    match = re.search(rf"^def {name} : Nat := (\d+)$", text, re.MULTILINE)
    if not match:
        raise SystemExit(f"Witness.lean: no constant {name}")
    return int(match.group(1))


def pats(b, j, r):
    """Python mirror of `C1aUpper.pats`."""
    out = []
    while j > 0:
        j -= 1
        out.append(r)
        r = r + (r << (b * 2**j))
    return out


def spread_l(w, b, i, rs, x):
    """Python mirror of `C1aUpper.spreadL`."""
    for r in rs:
        if i == 0:
            break
        i -= 1
        lo = x & ((2 ** (w * 2**i) - 1) * r)
        x = lo + (max(x - lo, 0) << ((b - w) * 2**i))
    return x


def pack_d(b, L, rs, fuel, cs, n):
    """Python mirror of `C1aUpper.packD`, including its fuel."""
    if fuel == 0:
        return 0
    if n <= 1:
        if n == 0:
            return 0
        w, x = cs[0] if cs else (0, 0)
        return spread_l(w, b, L, rs, x)
    h = n // 2
    return pack_d(b, L, rs, fuel - 1, cs[:h], h) + (
        pack_d(b, L, rs, fuel - 1, cs[h:], n - h) << (b * 2**L * h)
    )


def digits(x, b, n):
    """The lowest n base-2^b digits of x, by halving (linear-time shifts at each level)."""
    if n <= 64:
        mask = (1 << b) - 1
        return [(x >> (b * i)) & mask for i in range(n)]
    h = n // 2
    return digits(x & ((1 << (b * h)) - 1), b, h) + digits(x >> (b * h), b, n - h)


def main():
    witness = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    text = (ROOT / "C1aUpper/Witness.lean").read_text(encoding="utf-8")
    n, b, amax, m, s, fuel = (lean_nat(text, k) for k in ("N", "b", "amax", "M", "S", "fuel"))
    if "def Rs : List Nat := pats b 8 1" not in text:
        raise SystemExit("Witness.lean: unexpected definition of Rs")
    if "def A : Nat := packD b 8 Rs fuel chunks 1024" not in text:
        raise SystemExit("Witness.lean: unexpected definition of A")
    if "Data0.part ++ Data1.part ++ Data2.part ++ Data3.part" not in text:
        raise SystemExit("Witness.lean: unexpected chunk order")

    chunks = []
    for p in range(4):
        src = (ROOT / f"C1aUpper/Data{p}.lean").read_text(encoding="utf-8")
        defs = {}
        for line in src.splitlines():
            if line.startswith("def c"):
                match = CHUNK_RE.match(line)
                if not match:
                    raise SystemExit(f"Data{p}.lean: malformed chunk line {line[:60]}")
                defs[match.group(1)] = (int(match.group(2)), int(match.group(3), 0))
        body = src.split("def part : List (Nat × Nat) := [", 1)[1].split("]", 1)[0]
        names = [t.strip() for t in body.split(",")]
        if names != [f"c{p}_{j}" for j in range(len(defs))]:
            raise SystemExit(f"Data{p}.lean: part list is not c{p}_0, c{p}_1, ... in order")
        chunks += [defs[k] for k in names]

    k = 256
    if len(chunks) * k != n or len(chunks) != 1024:
        raise SystemExit("chunk count does not match N")
    heights = []
    for w, x in chunks:
        if x >> (w * k):
            raise SystemExit("a chunk literal has bits above its k fields")
        heights += [(x >> (w * i)) & ((1 << w) - 1) for i in range(k)]
    digest = hashlib.sha256(",".join(map(str, heights)).encode()).hexdigest()
    print(f"decoded {len(heights)} heights, SHA-256 of decimal list {digest}")
    if digest != HEIGHTS_SHA256:
        raise SystemExit("decoded heights differ from the recorded heights digest")

    if witness is not None:
        raw = witness.read_bytes()
        if hashlib.sha256(raw).hexdigest() != WITNESS_SHA256:
            raise SystemExit(f"{witness}: SHA-256 is not the published witness")
        if [int(x) for x in json.loads(raw)["weights"]] != heights:
            raise SystemExit("decoded heights differ from the witness JSON weights")
        print(f"decoded heights equal the weights of {witness.name} (SHA-256 {WITNESS_SHA256})")

    a = pack_d(b, 8, pats(b, 8, 1), fuel, chunks, len(chunks))
    if a >> (b * n) or digits(a, b, n) != heights:
        raise SystemExit("A does not have the heights as its base-2^b digits")
    if max(heights) > amax or sum(heights) != s or n * amax**2 >= 1 << (b - 1):
        raise SystemExit("amax, S or the carry bound does not match")
    sq = a * a
    conv = digits(sq, b, 2 * n)
    if max(conv) != m or sq >> (2 * b * n):
        raise SystemExit("M is not the maximum autoconvolution value")
    if a % (2**b - 1) != s:
        raise SystemExit("A mod (2^b - 1) is not S")
    cert = (ROOT / "C1aUpper/Certificate.lean").read_text(encoding="utf-8")
    fp = re.search(r"theorem fingerprint : A % \(2 \^ 127 - 1\) = (\d+) :=", cert)
    if not fp or int(fp.group(1)) != a % (2**127 - 1):
        raise SystemExit("Certificate.lean fingerprint differs from the witness")
    print(f"A mod (2^127 - 1) = {fp.group(1)} matches C1aUpper.Witness.fingerprint")
    if Fraction(2 * n * m, s * s) != BOUND:
        raise SystemExit("2 N M / S^2 differs from the Challenge bound")
    print(f"A has the heights as digits; max(A*A digits) = M = {m} at lag {conv.index(m)}")
    print(f"2 N M / S^2 = {BOUND.numerator}/{BOUND.denominator}")
    print("OK")


if __name__ == "__main__":
    main()
