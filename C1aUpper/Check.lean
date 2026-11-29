/-
Copyright 2026 Will Kirschenman.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/-!
# Kernel-evaluated functions (`C1aUpper.Check`)

Executable `ℕ` functions that the kernel evaluates inside `decide +kernel`. They depend only on
Lean core, so this module needs no Mathlib.

The certificate in `C1aUpper.Certificate` uses only operations that every bundled checker
evaluates in quasi-linear time on numbers of tens of millions of bits: addition, subtraction,
multiplication, bitwise `&&&`, left shifts, comparison, and division by the 99-bit number
`2 ^ 99 - 1`. It never shifts right or divides by a large number: NanoDa
0.4.17 (bundled with Lean v4.36.0) computes `x >>> k` as `x / 2 ^ k` by schoolbook division,
which is quadratic.

* `rep b n` is the base-`2 ^ b` repunit `∑ i < n, (2 ^ b) ^ i`.
* `spreadL w b L Rs X` moves the `2 ^ L` packed `w`-bit fields of `X` into `b`-bit slots. It
  works on all fields at once: each of its `L` steps splits every block of fields in half with one
  mask and shifts the upper halves up, so a chunk of 256 fields takes 8 steps.
* `pats b L R` lists the block patterns those steps use.
* `packD b L Rs fuel cs n` concatenates the first `n` spread chunks of `cs`, lowest first, by
  halving the list.

`spreadL`, `pats` and `packD` only build the witness number, and they run on chunks of at most
about 25,000 bits before the final concatenation. The proof never relies on their behavior: it
checks the digits of whatever number they produce.
-/

@[expose] public section

namespace C1aUpper

/-- The base-`2 ^ b` repunit with `n` digits `1`: `∑ i < n, (2 ^ b) ^ i`
(see `C1aUpper.rep_eq`). -/
def rep (b n : Nat) : Nat := ((1 <<< (b * n)) - 1) / (2 ^ b - 1)

/-- `pats b j R` is `[R, R₁, R₂, …]` (length `j`) with `Rₖ₊₁ = Rₖ + (Rₖ <<< (b * 2 ^ (j - k - 1)))`.
Starting from `R = 1` with `j = L`, entry `k` has a `1` at the start of every block of
`2 ^ (L - k)` slots of width `b` among `2 ^ L` slots. -/
def pats (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | j + 1, R => R :: pats b j (R + (R <<< (b * 2 ^ j)))

/-- `spreadL w b j Rs X` applies spreading steps `j - 1, …, 0` with the block patterns `Rs`. In
step `i`, every block of `2 ^ (i + 1)` fields holds its fields packed at width `w`; the step keeps
the lower `2 ^ i` fields of each block (one `&&&` with a mask) and shifts the upper `2 ^ i` fields
up by `(b - w) * 2 ^ i` bits. After all steps the fields sit in slots of width `b`. -/
def spreadL (w b : Nat) : Nat → List Nat → Nat → Nat
  | i + 1, R :: Rs, X =>
    spreadL w b i Rs ((X &&& ((2 ^ (w * 2 ^ i) - 1) * R)) +
      ((X - (X &&& ((2 ^ (w * 2 ^ i) - 1) * R))) <<< ((b - w) * 2 ^ i)))
  | _, _, X => X

/-- `packD b L Rs fuel cs n` spreads each of the first `n` chunks `(w, X)` of `cs` (holding
`2 ^ L` fields of width `w`) into `2 ^ L` slots of width `b` with `spreadL w b L Rs`, and
concatenates the results, lowest chunk first. -/
def packD (b L : Nat) (Rs : List Nat) : Nat → List (Nat × Nat) → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, cs, n =>
    if n ≤ 1 then
      (if n = 0 then 0 else spreadL (cs.headD (0, 0)).1 b L Rs (cs.headD (0, 0)).2)
    else packD b L Rs fuel (cs.take (n / 2)) (n / 2) +
      (packD b L Rs fuel (cs.drop (n / 2)) (n - n / 2) <<< (b * 2 ^ L * (n / 2)))

end C1aUpper
