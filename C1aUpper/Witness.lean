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

public import C1aUpper.Check
public import C1aUpper.Data0
public import C1aUpper.Data1
public import C1aUpper.Data2
public import C1aUpper.Data3

/-!
# The 262144-step witness as one Kronecker number (`C1aUpper.Witness`)

`A` holds the `N = 262144` step heights as base-`2 ^ 99` digits, lowest first. It is assembled
from the 1024 compact chunks in `C1aUpper.Data0` to `C1aUpper.Data3` by `C1aUpper.packD`.
`scripts/verify_data.py` decodes those chunks, mirrors `packD` exactly (including its fuel), and
checks the result against the published witness.
-/

@[expose] public section

namespace C1aUpper.Witness

/-- Number of steps. -/
def N : Nat := 262144
/-- Bits per Kronecker digit: the base is `2 ^ b`. -/
def b : Nat := 99
/-- Upper bound on every step height. -/
def amax : Nat := 1000000000000
/-- Maximum discrete autoconvolution value of the heights. -/
def M : Nat := 1165404781902727101480850
/-- Sum of the heights. -/
def S : Nat := 637664628343675
/-- The offset that `C1aUpper.Witness.h2` adds to every digit of `A`: `2 ^ 98 - 1 - amax`. -/
def cA : Nat := 2 ^ 98 - 1 - amax
/-- The offset that `C1aUpper.Witness.hM` adds to every digit of `A * A`: `2 ^ 98 - 1 - M`. -/
def cM : Nat := 2 ^ 98 - 1 - M
/-- The modulus `2 ^ b - 1`, by which every power of the base is `1`. -/
def D : Nat := 2 ^ b - 1

/-- Recursion fuel for `packD` (1024 chunks). -/
def fuel : Nat := 12

/-- Block patterns for spreading a chunk of `2 ^ 8 = 256` fields into slots of width `b`. -/
def Rs : List Nat := pats b 8 1

/-- All 1024 chunks, lowest first; each holds 256 heights. -/
def chunks : List (Nat × Nat) := Data0.part ++ Data1.part ++ Data2.part ++ Data3.part

/-- The step heights packed as base-`2 ^ b` digits. -/
def A : Nat := packD b 8 Rs fuel chunks 1024

end C1aUpper.Witness
