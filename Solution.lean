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

public import C1aUpper

/-!
# Proved Solution (`Solution`)

Proves the two theorems stated in `Challenge.lean`, with the same statements, from
`C1aUpper.c1a_upper_exact` and `C1aUpper.c1a_upper_decimal` in `C1aUpper/Main.lean`. The proof
uses only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace Constant1a

/-- Upper bound $C_{1a} \le 24440309691768679463247675392 / 16264647129627086646956500225$
$= 1.50266461343935982\ldots$ on the Sidon autocorrelation constant `Constant1a.C1a`. -/
theorem c1a_le_exact :
    C1a ≤ (24440309691768679463247675392 : ℝ) / 16264647129627086646956500225 :=
  C1aUpper.c1a_upper_exact

/-- Rounded upper bound $C_{1a} \le 1.502664613439360$ on the Sidon autocorrelation constant
`Constant1a.C1a`. -/
theorem c1a_le_1502664613439360 : C1a ≤ (1502664613439360 : ℝ) / 1000000000000000 :=
  C1aUpper.c1a_upper_decimal

end Constant1a
