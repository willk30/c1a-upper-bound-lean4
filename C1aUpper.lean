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

public import C1aUpper.Defs
public import C1aUpper.Check
public import C1aUpper.Data0
public import C1aUpper.Data1
public import C1aUpper.Data2
public import C1aUpper.Data3
public import C1aUpper.Witness
public import C1aUpper.Certificate
public import C1aUpper.Kron
public import C1aUpper.Analytic
public import C1aUpper.Main

/-!
# `C1aUpper`: a certified upper bound on `Constant1a.C1a`

Library root. The proof of `C1a ≤ 24440309691768679463247675392 / 16264647129627086646956500225`
is `C1aUpper.c1a_upper_exact` in `C1aUpper.Main`.
-/
