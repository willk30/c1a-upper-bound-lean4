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

public import Mathlib
public import C1aUpper.Check

/-!
# Kronecker substitution certificate for discrete autoconvolutions (`C1aUpper.Kron`)

Pure `ℕ` lemmas. A vector `a` is stored as the base-`B` digits of one number `A`, with
`B = 2 ^ (g + 1)`. One multiplication `A * A` encodes every autoconvolution value as a digit.
The digit bounds are certified without extracting digits:

* `guard`: if every digit of `X` is below `2 ^ (g + 1)` and `X &&& (rep (g + 1) n <<< g) = 0`
  (bit `g` of each of the lowest `n` digits is clear), then every digit is below `2 ^ g`.
  Adding a constant `c` to every digit first turns this into the bound `digit ≤ 2 ^ g - 1 - c`.
* `sum_modEq`: since `B ≡ 1 [MOD B - 1]`, a number is congruent to its digit sum.

`kron_cert` combines them with the carry bound `N * amax ^ 2 < 2 ^ g`.
-/

@[expose] public section

namespace C1aUpper

open Finset

/-- Discrete autoconvolution of `a` restricted to indices `< N`. -/
def conv (N : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * a j else 0

/-- The `i`-th base-`B` digit of `Y`. -/
def digit (B Y i : ℕ) : ℕ := Y / B ^ i % B

lemma digit_zero {B Y : ℕ} : digit B Y 0 = Y % B := by simp [digit]

theorem sum_digit_pow (B Y : ℕ) : ∀ n, ∑ i ∈ range n, digit B Y i * B ^ i = Y % B ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, digit]; ring

theorem digit_of_sum (B : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ m < n, d m < B) →
    ∀ k < n, digit B (∑ m ∈ range n, d m * B ^ m) k = d k := by
  intro n
  induction n with
  | zero => intro d _ k hk; omega
  | succ n ih =>
    intro d hd k hk
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0 (by omega))
    have hrepr : ∑ m ∈ range (n + 1), d m * B ^ m
        = d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      rw [add_comm]; congr 1
      · simp
      · apply Finset.sum_congr rfl; intro m _; ring
    rw [hrepr]
    have hd0 := hd 0 (by omega)
    rcases k with _ | k
    · rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    · have : digit B (d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m) (k + 1)
          = digit B (∑ m ∈ range n, d (m + 1) * B ^ m) k := by
        unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hd0, zero_add]
      rw [this]
      exact ih (fun m => d (m + 1)) (fun m hm => hd (m + 1) (by omega)) k (by omega)

theorem sq_pack (B N : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ range N, a i * B ^ i) * (∑ i ∈ range N, a i * B ^ i)
      = ∑ m ∈ range (2 * N), conv N a m * B ^ m := by
  rw [Finset.sum_mul_sum]
  have h1 : ∀ i ∈ range N, ∀ j ∈ range N, a i * B ^ i * (a j * B ^ j)
      = ∑ m ∈ range (2 * N), if i + j = m then a i * a j * B ^ m else 0 := by
    intro i hi j hj
    rw [Finset.sum_ite_eq]
    rw [ite_eq_left (by simp at hi hj ⊢; omega), pow_add]; ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm, conv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> first | omega | ring

theorem conv_le (N : ℕ) (a : ℕ → ℕ) (amax : ℕ) (ha : ∀ i < N, a i ≤ amax) (m : ℕ) :
    conv N a m ≤ N * amax ^ 2 := by
  unfold conv
  calc ∑ i ∈ range N, ∑ j ∈ range N, (if i + j = m then a i * a j else 0)
      ≤ ∑ i ∈ range N, amax ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        calc ∑ j ∈ range N, (if i + j = m then a i * a j else 0)
            ≤ ∑ j ∈ range N, (if j = m - i then a i * a j else 0) := by
              apply Finset.sum_le_sum; intro j _
              split_ifs with h1 h2 <;> first | exact le_rfl | omega
          _ = if m - i ∈ range N then a i * a (m - i) else 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ amax ^ 2 := by
              split_ifs with h
              · simp at hi h
                rw [sq]; exact Nat.mul_le_mul (ha i hi) (ha _ h)
              · exact Nat.zero_le _
    _ = N * amax ^ 2 := by simp

/-- `rep b n` is the base-`2 ^ b` repunit. -/
theorem rep_eq (b n : ℕ) (hb : 1 ≤ b) : rep b n = ∑ i ∈ range n, (2 ^ b) ^ i := by
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [Nat.geomSum_eq h2 n, rep, Nat.one_shiftLeft, pow_mul]

/-- Digits of a bitwise `and` in a power-of-two base. -/
theorem digit_land (b X Y m : ℕ) :
    digit (2 ^ b) (X &&& Y) m = digit (2 ^ b) X m &&& digit (2 ^ b) Y m := by
  unfold digit
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  cases decide (i < b) <;> simp

/-- **Guard-bit check.** If every digit `d m` is below `2 ^ (g + 1)` and bit `g` of every digit
of `∑ d m * (2 ^ (g + 1)) ^ m` is clear, then every digit is below `2 ^ g`. -/
theorem guard (g n : ℕ) (d : ℕ → ℕ) (hd : ∀ m < n, d m < 2 ^ (g + 1))
    (h : (∑ m ∈ range n, d m * (2 ^ (g + 1)) ^ m) &&& (rep (g + 1) n <<< g) = 0) :
    ∀ m < n, d m < 2 ^ g := by
  intro m hm
  have hG : rep (g + 1) n <<< g = ∑ i ∈ range n, (fun _ => 2 ^ g) i * (2 ^ (g + 1)) ^ i := by
    rw [Nat.shiftLeft_eq, rep_eq _ _ (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have e1 := digit_of_sum _ n d hd m hm
  have e2 := digit_of_sum _ n (fun _ => 2 ^ g)
    (fun _ _ => Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self g)) m hm
  rw [← hG] at e2
  have h0 := congrArg (fun Z => digit (2 ^ (g + 1)) Z m) h
  simp only [digit_land, e1, e2] at h0
  have hz : digit (2 ^ (g + 1)) 0 m = 0 := by simp [digit]
  rw [hz, Nat.and_two_pow] at h0
  have hbit : (d m).testBit g = false := by
    cases hc : (d m).testBit g
    · rfl
    · rw [hc] at h0; simp at h0
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact hbit
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (hd m hm) (Nat.pow_le_pow_right (by norm_num) hi))

/-- A number written in base `B` is congruent to its digit sum modulo `B - 1`. -/
theorem sum_modEq (B : ℕ) (hB : 1 ≤ B) (a : ℕ → ℕ) :
    ∀ n, (∑ i ∈ range n, a i * B ^ i) ≡ ∑ i ∈ range n, a i [MOD B - 1] := by
  have h1 : B ≡ 1 [MOD B - 1] := Nat.modEq_sub hB
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add (by simpa using (h1.pow n).mul_left (a n))

/-- **Kronecker certificate.** Facts about `A` that the kernel can check quickly bound every
autoconvolution value of the base-`2 ^ b` digit vector of `A` by `M` and give its exact sum
`S`, when `b = g + 1`. -/
theorem kron_cert (b g N amax M S A cA cM D : ℕ) (hb : b = g + 1)
    (hcA : cA = 2 ^ g - 1 - amax) (hcM : cM = 2 ^ g - 1 - M) (hD : D = 2 ^ b - 1)
    (hA : A < 1 <<< (b * N))
    (h1 : A &&& (rep b N <<< g) = 0)
    (h2 : (A + cA * rep b N) &&& (rep b N <<< g) = 0)
    (hB : N * amax ^ 2 < 2 ^ g)
    (hM : (A * A + cM * rep b (2 * N)) &&& (rep b (2 * N) <<< g) = 0)
    (hS : A % D = S) :
    (∀ m < 2 * N, conv N (digit (2 ^ b) A) m ≤ M) ∧
      S = ∑ i ∈ range N, digit (2 ^ b) A i := by
  subst hb hcA hcM hD
  set B := 2 ^ (g + 1) with hBdef
  set a := digit B A with hadef
  have hBpos : 0 < B := by positivity
  have hBg : B = 2 * 2 ^ g := by rw [hBdef, pow_succ]; ring
  have hA' : A < B ^ N := by rwa [Nat.one_shiftLeft, pow_mul] at hA
  have hpack : ∑ i ∈ range N, a i * B ^ i = A := by
    rw [hadef, sum_digit_pow, Nat.mod_eq_of_lt hA']
  have hR : ∀ n, rep (g + 1) n = ∑ i ∈ range n, B ^ i := fun n => rep_eq _ _ (by omega)
  have haB : ∀ i < N, a i < B := fun i _ => Nat.mod_lt _ hBpos
  -- every digit is below `2 ^ g`
  have hlo : ∀ i < N, a i < 2 ^ g := by
    apply guard g N a haB
    rw [hpack]; exact h1
  -- every digit is at most `amax`
  have ha : ∀ i < N, a i ≤ amax := by
    have hsum : A + (2 ^ g - 1 - amax) * rep (g + 1) N
        = ∑ i ∈ range N, (a i + (2 ^ g - 1 - amax)) * B ^ i := by
      rw [← hpack, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have := guard g N (fun i => a i + (2 ^ g - 1 - amax))
      (fun i hi => by have := hlo i hi; omega) (by rw [← hsum]; exact h2)
    intro i hi
    have h' : a i + (2 ^ g - 1 - amax) < 2 ^ g := this i hi
    omega
  -- every autoconvolution value is at most `M`
  have hc : ∀ m, conv N a m < 2 ^ g := fun m => lt_of_le_of_lt (conv_le N a amax ha m) hB
  have hconv : ∀ m < 2 * N, conv N a m ≤ M := by
    have hsum : A * A + (2 ^ g - 1 - M) * rep (g + 1) (2 * N)
        = ∑ m ∈ range (2 * N), (conv N a m + (2 ^ g - 1 - M)) * B ^ m := by
      rw [← hpack, sq_pack, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have := guard g (2 * N) (fun m => conv N a m + (2 ^ g - 1 - M))
      (fun m _ => by have := hc m; omega) (by rw [← hsum]; exact hM)
    intro m hm
    have h' : conv N a m + (2 ^ g - 1 - M) < 2 ^ g := this m hm
    omega
  refine ⟨hconv, ?_⟩
  -- the digit sum is `S`
  have hsumlt : ∑ i ∈ range N, a i < B - 1 := by
    have hle : ∑ i ∈ range N, a i ≤ N * amax := by
      calc ∑ i ∈ range N, a i ≤ ∑ _i ∈ range N, amax :=
            Finset.sum_le_sum (fun i hi => ha i (Finset.mem_range.mp hi))
        _ = N * amax := by simp
    have : N * amax ≤ N * amax ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
    omega
  have hmod := sum_modEq B (by omega) a N
  rw [hpack] at hmod
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hsumlt] at hmod
  rw [← hS, hmod]

end C1aUpper
