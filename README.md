# Upper bound $C_{1a} \le 1.5026646134393598\ldots$ in Lean 4

A standalone Lean 4 / Mathlib proof that Terence Tao's [optimization constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html), the Sidon-set autocorrelation constant, satisfies

$$C_{1a} \le \frac{24440309691768679463247675392}{16264647129627086646956500225} = 1.50266461343935982\ldots \le 1.502664613439360.$$

This is the [Kir2026] entry of Tao's table. It improves Josh Hurst's 262,144-step bound (pull request 408, $1.5026646275749806\ldots$) by $1.41356 \times 10^{-8}$.

The statement in [`Challenge.lean`](Challenge.lean) imports only Mathlib and reproduces `Constant1a.C1a` verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OptimizationConstants/1a.lean) at commit `9097e2f90e66`, without its `optimization_constant` attribute. [`Solution.lean`](Solution.lean) proves both theorems of the Challenge:

- `Constant1a.c1a_le_exact : C1a ≤ 24440309691768679463247675392 / 16264647129627086646956500225`
- `Constant1a.c1a_le_1502664613439360 : C1a ≤ 1502664613439360 / 1000000000000000`

The proof uses only `propext`, `Quot.sound` and `Classical.choice`. Outside `Challenge.lean` there is no `sorry` and no `native_decide`.

## The proof

The witness is a nonnegative step function with $N = 262144$ equal steps on $[-1/4, 1/4]$ and integer heights $a_i \le 10^{12}$. The heights sum to $S = 637664628343675$, and the largest discrete autoconvolution value $\max_m \sum_{i+j=m} a_i a_j$ is $M = 1165404781902727101480850$.

1. [`C1aUpper/Analytic.lean`](C1aUpper/Analytic.lean) proves $C_{1a} \le 2NM/S^2$ for any such step function (`C1aUpper.C1a_le_of_steps`).
2. The heights are the base-$2^{99}$ digits of one natural number $A$ (`C1aUpper.Witness.A`). Since $N \cdot 10^{24} < 2^{98}$, no autoconvolution value reaches bit 98 of its digit in $A \cdot A$, so the digits of $A \cdot A$ are exactly the autoconvolution values.
3. [`C1aUpper/Certificate.lean`](C1aUpper/Certificate.lean) checks six facts about $A$ with `decide +kernel`. With `R` the base-$2^{99}$ repunit and `G = R <<< 98`, which has bit 98 set in every digit:
   - `A &&& G = 0` and `(A + cA * R) &&& G = 0` with $c_A = 2^{98} - 1 - 10^{12}$: every height is at most $10^{12}$;
   - `(A * A + cM * R) &&& G = 0` with $c_M = 2^{98} - 1 - M$: every autoconvolution value is at most $M$;
   - `A % (2^99 - 1) = S`: the heights sum to $S$, because $2^{99} \equiv 1$;
   - `A < 1 <<< (99 * N)` and $N \cdot (10^{12})^2 < 2^{98}$.

   [`C1aUpper/Kron.lean`](C1aUpper/Kron.lean) turns these into statements about the heights (`C1aUpper.kron_cert`, using the guard-bit lemma `C1aUpper.guard`).
4. [`C1aUpper/Main.lean`](C1aUpper/Main.lean) combines the two parts.

The certificate avoids right shifts and division by large numbers. NanoDa 0.4.17, which Lean v4.36.0 bundles, computes `x >>> k` as `x / 2^k` with schoolbook division. On these 26- to 52-million-bit numbers that division is quadratic: one split of $A \cdot A$ took 145 s. The operations used here (`+`, `-`, `*`, `&&&`, `<<<`, and `%` by a 99-bit number) take milliseconds.

## Data

[`C1aUpper/Data0.lean`](C1aUpper/Data0.lean) to `Data3.lean` hold the 262,144 heights in 1024 chunks of 256 consecutive heights. Each chunk is one hexadecimal literal whose fields have the bit length of the chunk's largest height. All 284 all-zero chunks are `(0, 0)`. `C1aUpper.spreadL` moves each chunk's fields into 99-bit slots in 8 mask-and-shift steps, and `C1aUpper.packD` concatenates the chunks. The four data files total 1.43 MiB. The earlier zero-padded encoding needed 4.48 MB.

The proof does not depend on how $A$ is built: the kernel checks the digits of whatever number these functions produce. That this number encodes the published witness is checked outside Lean:

```sh
python3 -I scripts/verify_data.py witness_262144_v3.json
```

This decodes the chunks and compares them with the `weights` of `witness_262144_v3.json` (SHA-256 `3d395c6a3ce7616d2ff4360b3e78484663a8a0f28bdf7ec641b4875ab6908775`, from the [earlier certificate](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper)). It then rebuilds $A$ exactly as `packD` does, checks every digit, recomputes $M$ from one exact squaring and $S$ from the digit sum, and checks $2NM/S^2$. `scripts/gen_data.py` regenerates the data files from the witness.

## Building and checking

Lean `v4.36.0` with Mathlib `v4.36.0`:

```sh
lake exe cache get
lake build                         # Challenge, Solution and the C1aUpper library
lake build C1aUpper.ProofAudit     # prints the axioms of the main theorems
python3 -I scripts/check_sources.py
```

To run Lean's comparator with NanoDa, export both modules with the toolchain's `leanexport` (passing `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, the compared theorems and standard axioms, plus Lake's primitive targets) and invoke `lake comparator` with a configuration pointing `external_kernels` to the bundled `nanoda_bin`. Palomar runs this step in its verification workflow automatically.

## Submission

Submit through the [Palomar submission form](https://submit.palomar-registry.org/) with comparator configuration `comparator.json`.

## Provenance

The witness was refined numerically from the heights published with pull request 408 by Josh Hurst. Prepared with AI assistance; reviewed by Will Kirschenman. See [`formalization.yaml`](formalization.yaml).

Licensed under the Apache License 2.0.
