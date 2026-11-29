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

public import C1aUpper.Analytic
public import C1aUpper.Certificate

/-!
# Upper bound on `Constant1a.C1a` from the 262144-step witness (`C1aUpper.Main`)

`C1aUpper.kron_cert` turns the kernel checks of `C1aUpper.Certificate` into the facts that every
discrete autoconvolution value of the witness heights is at most `M` and that the heights sum to
`S`. `C1aUpper.C1a_le_of_steps` then gives `C1a ≤ 2 N M / S ^ 2`.
-/

@[expose] public section

namespace C1aUpper

open Finset

/-- The witness heights: the base-`2 ^ 99` digits of `Witness.A`. -/
def heights : ℕ → ℕ := digit (2 ^ Witness.b) Witness.A

/-- Every discrete autoconvolution value of the heights is at most `M`, and the heights sum to
`S`. -/
theorem witness_facts :
    (∀ m < 2 * Witness.N, conv Witness.N heights m ≤ Witness.M) ∧
      Witness.S = ∑ i ∈ range Witness.N, heights i :=
  kron_cert Witness.b 98 Witness.N Witness.amax Witness.M Witness.S Witness.A Witness.cA
    Witness.cM Witness.D (by decide) (by decide) (by decide) (by decide) Witness.hA Witness.h1 Witness.h2 Witness.hB Witness.hM Witness.hS

/-- **Main theorem.** The exact upper bound `2 N M / S ^ 2` certified by the 262144-step
witness. -/
theorem c1a_upper_exact :
    Constant1a.C1a ≤ (24440309691768679463247675392 : ℝ) / 16264647129627086646956500225 := by
  obtain ⟨hconv, hsum⟩ := witness_facts
  have h := C1a_le_of_steps Witness.N (by decide) heights Witness.M Witness.S (by decide)
    hsum.le hconv
  have e : (2 * (Witness.N : ℝ) * Witness.M) / (Witness.S : ℝ) ^ 2 =
      24440309691768679463247675392 / 16264647129627086646956500225 := by
    norm_num [Witness.N, Witness.M, Witness.S]
  rwa [e] at h

/-- The rounded decimal bound `C1a ≤ 1.502664613439360`. -/
theorem c1a_upper_decimal :
    Constant1a.C1a ≤ (1502664613439360 : ℝ) / 1000000000000000 :=
  le_trans c1a_upper_exact (by norm_num)

/-- The bound is strictly below the earlier 262144-step bound
`30550410444162607556776689664 / 20330824246169453284105633005` of Josh Hurst
(teorth/optimizationproblems pull request 408). -/
theorem c1a_upper_lt_pr408 :
    Constant1a.C1a < (30550410444162607556776689664 : ℝ) / 20330824246169453284105633005 :=
  lt_of_le_of_lt c1a_upper_exact (by norm_num)

end C1aUpper
