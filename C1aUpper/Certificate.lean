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

public import C1aUpper.Witness

/-!
# Kernel checks on the witness (`C1aUpper.Certificate`)

Each fact is a closed computation on `ℕ` checked by `decide +kernel`: the kernel evaluates it with
its arbitrary-precision `Nat` arithmetic. No compiled code is trusted: the kernel itself
evaluates every check. Writing `R n = rep b n` (the base-`2 ^ b` repunit with `n` digits) and `G n = R n <<< 98`
(a `1` in bit 98 of each of the lowest `n` digits):

* `hA`: `A` has at most `N` digits.
* `h1`: bit 98 of every digit of `A` is `0`, so every digit is below `2 ^ 98`.
* `h2`: adding `cA = 2 ^ 98 - 1 - amax` to every digit of `A` sets no bit 98, so every digit is at most
  `amax`.
* `hB`: `N * amax ^ 2 < 2 ^ 98`, so no digit of `A * A` reaches bit 98.
* `hM`: adding `cM = 2 ^ 98 - 1 - M` to every digit of `A * A` sets no bit 98, so every digit of
  `A * A` (an autoconvolution value) is at most `M`.
* `hS`: `A % D = S` with `D = 2 ^ b - 1`; since `2 ^ b ≡ 1`, this is the digit sum.

`fingerprint` is not used by the proof. It records `A` modulo the Mersenne prime `2 ^ 127 - 1`,
which `scripts/verify_data.py` recomputes from the published witness, so a reader can confirm that
the number the kernel builds is the published witness.

`C1aUpper.Kron` turns these facts into bounds on the heights.
-/

@[expose] public section

namespace C1aUpper.Witness

theorem hA : A < 1 <<< (b * N) := by decide +kernel

theorem h1 : A &&& (rep b N <<< 98) = 0 := by decide +kernel

theorem h2 : (A + cA * rep b N) &&& (rep b N <<< 98) = 0 := by decide +kernel

theorem hB : N * amax ^ 2 < 2 ^ 98 := by decide +kernel

theorem hM : (A * A + cM * rep b (2 * N)) &&& (rep b (2 * N) <<< 98) = 0 := by
  decide +kernel

theorem hS : A % D = S := by decide +kernel

/-- `A` modulo the Mersenne prime `2 ^ 127 - 1`; see the module documentation. -/
theorem fingerprint : A % (2 ^ 127 - 1) = 79986162580093882289073843673213169991 := by
  decide +kernel

end C1aUpper.Witness
