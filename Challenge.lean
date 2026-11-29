/-
Copyright 2025 The Formal Conjectures Authors.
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

Adapted from google-deepmind/formal-conjectures
(FormalConjectures/OptimizationConstants/1a.lean, commit 9097e2f90e66),
removing the `@[optimization_constant "1a"]` attribute.
-/
module

public import Mathlib

/-!
# Upper bound $C_{1a} \le 1.5026646134393598\ldots$ for Tao's autocorrelation constant 1a (`Challenge`)

This file states the definition of the Sidon-set autocorrelation constant $C_{1a}$ and two upper
bounds on it, both certified by one explicit step function with $262144$ equal steps on
$[-1/4, 1/4]$:

* `Constant1a.c1a_le_exact`: $C_{1a} \le 24440309691768679463247675392 / 16264647129627086646956500225
  = 1.50266461343935982\ldots$;
* `Constant1a.c1a_le_1502664613439360`: the rounded bound $C_{1a} \le 1.502664613439360$.

The definition of `Constant1a.C1a` reproduces verbatim the definition in
`google-deepmind/formal-conjectures` (`FormalConjectures/OptimizationConstants/1a.lean`, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) without its `optimization_constant` attribute, using
only canonical Mathlib.

*References:*
- [Tao's optimization constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html)
- [M2010] Máté Matolcsi and Carlos Vinuesa, *Improved bounds on the supremum of autoconvolutions*,
  J. Math. Anal. Appl. 372(2) (2010), 439–447, [arXiv:0907.1379](https://arxiv.org/abs/0907.1379)
-/

@[expose] public section

open MeasureTheory Set

namespace Constant1a

/-- **Tao's Optimization constant 1a / An autocorrelation constant related to Sidon sets**:
The largest constant $C$ such that
$$\max_{-1/2 \le t \le 1/2} \int_{\mathbb{R}} f(t - x) f(x)\,dx
  \ge C \left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2$$
for all nonnegative $f \colon \mathbb{R} \to \mathbb{R}$.

The inequality is only required for square-integrable $f$. This does not change the constant
(see [M2010, §2]), and it guarantees that every autoconvolution integral exists and that the
supremum over $t$ is finite.
This number is related to the maximal size of Sidon sets in additive combinatorics. -/
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

/-- Upper bound $C_{1a} \le 24440309691768679463247675392 / 16264647129627086646956500225$
$= 1.50266461343935982\ldots$ on the Sidon autocorrelation constant `Constant1a.C1a`. -/
theorem c1a_le_exact :
    C1a ≤ (24440309691768679463247675392 : ℝ) / 16264647129627086646956500225 := by
  sorry

/-- Rounded upper bound $C_{1a} \le 1.502664613439360$ on the Sidon autocorrelation constant
`Constant1a.C1a`. -/
theorem c1a_le_1502664613439360 : C1a ≤ (1502664613439360 : ℝ) / 1000000000000000 := by
  sorry

end Constant1a
