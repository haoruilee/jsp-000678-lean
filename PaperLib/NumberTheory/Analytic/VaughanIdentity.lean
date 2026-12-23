module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Vaughan's Convolution Identity and Mean-Square Arithmetic Bounds

This module formalizes Vaughan's algebraic identity in the Dirichlet convolution ring of real
arithmetic functions and its bilinear summatory decomposition for sequences valued in a real
module, together with pointwise support bounds for the Vaughan auxiliary weights and mean-square
estimates for the divisor-counting and von Mangoldt functions:

- Truncated Möbius and von Mangoldt kernels (`ArithmeticFunction.moebiusTrunc`,
  `ArithmeticFunction.vonMangoldtTrunc`), their high-range remainders
  (`ArithmeticFunction.moebiusRem`, `ArithmeticFunction.vonMangoldtRem`), and the Type I and
  Type II Vaughan convolution weights (`ArithmeticFunction.vaughanWeightA`,
  `ArithmeticFunction.vaughanWeightB`).
- Pointwise magnitude and support bounds for `vaughanWeightA` and `vaughanWeightB`
  (`ArithmeticFunction.abs_vaughanWeightA_le_log`,
  `ArithmeticFunction.vaughanWeightA_eq_zero_of_gt`,
  `ArithmeticFunction.abs_vaughanWeightB_le_card_divisors`,
  `ArithmeticFunction.vaughanWeightB_eq_zero_of_le`), along with summatory first- and
  second-moment bounds for divisor counts and `vonMangoldt`
  (`ArithmeticFunction.sum_Icc_card_divisors_sq_le`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_le`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_sq_le`).
- Vaughan's exact identity in `ArithmeticFunction ℝ`
  (`ArithmeticFunction.vonMangoldt_eq_vaughan_decomp`) and its four-piece summatory
  decomposition (`ArithmeticFunction.vaughanSumZero`, `ArithmeticFunction.vaughanSumTypeIOne`,
  `ArithmeticFunction.vaughanSumTypeITwo`, `ArithmeticFunction.vaughanSumTypeII`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_smul_eq_vaughan`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan`).

## Main declarations

- `ArithmeticFunction.moebiusTrunc`, `ArithmeticFunction.vonMangoldtTrunc`,
  `ArithmeticFunction.moebiusRem`, `ArithmeticFunction.vonMangoldtRem`: truncated Möbius and
  von Mangoldt kernels and their high-range remainders.
- `ArithmeticFunction.vaughanWeightA`, `ArithmeticFunction.vaughanWeightB`: Type I and Type II
  Vaughan auxiliary convolution weights.
- `ArithmeticFunction.abs_vaughanWeightA_le_log`,
  `ArithmeticFunction.vaughanWeightA_eq_zero_of_gt`,
  `ArithmeticFunction.abs_vaughanWeightB_le_card_divisors`,
  `ArithmeticFunction.vaughanWeightB_eq_zero_of_le`: pointwise magnitude and support bounds on
  the Vaughan weights.
- `ArithmeticFunction.sum_Icc_card_divisors_sq_le`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_le`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_sq_le`: summatory mean and mean-square bounds for
  `Nat.divisors.card` and `ArithmeticFunction.vonMangoldt`.
- `ArithmeticFunction.vonMangoldt_eq_vaughan_decomp`: algebraic Vaughan decomposition in the
  Dirichlet ring `ArithmeticFunction ℝ`.
- `ArithmeticFunction.vaughanSumZero`, `ArithmeticFunction.vaughanSumTypeIOne`,
  `ArithmeticFunction.vaughanSumTypeITwo`, `ArithmeticFunction.vaughanSumTypeII`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_smul_eq_vaughan`,
  `ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan`: summatory Type I / Type II bilinear
  Vaughan identity over real modules and over `ℂ`.
-/

public section

namespace ArithmeticFunction

/-! ### Truncated Kernels and Vaughan Convolution Weights -/

/-- The truncated Möbius arithmetic function $M_V$, equal to $\mu(n)$ for $n \le V$ and $0$ for
$n > V$ (with $M_V(0) = 0$). -/
noncomputable def moebiusTrunc (V : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ V then (moebius n : ℝ) else 0, by simp⟩

/-- Definitional equality for `moebiusTrunc`. -/
lemma moebiusTrunc_def (V : ℝ) :
    moebiusTrunc V = ⟨fun n ↦ if (n : ℝ) ≤ V then (moebius n : ℝ) else 0, by simp⟩ := by
  rfl

/-- Pointwise evaluation of `moebiusTrunc`. -/
@[simp, grind =]
lemma moebiusTrunc_apply (V : ℝ) (n : ℕ) :
    moebiusTrunc V n = if (n : ℝ) ≤ V then (moebius n : ℝ) else 0 := by
  rfl

/-- The truncated von Mangoldt arithmetic function $F_U$, equal to $\Lambda(n)$ for $n \le U$
and $0$ for $n > U$ (with $F_U(0) = 0$). -/
noncomputable def vonMangoldtTrunc (U : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then vonMangoldt n else 0, by simp⟩

/-- Definitional equality for `vonMangoldtTrunc`. -/
lemma vonMangoldtTrunc_def (U : ℝ) :
    vonMangoldtTrunc U = ⟨fun n ↦ if (n : ℝ) ≤ U then vonMangoldt n else 0, by simp⟩ := by
  rfl

/-- Pointwise evaluation of `vonMangoldtTrunc`. -/
@[simp, grind =]
lemma vonMangoldtTrunc_apply (U : ℝ) (n : ℕ) :
    vonMangoldtTrunc U n = if (n : ℝ) ≤ U then vonMangoldt n else 0 := by
  rfl

/-- The high-range Möbius remainder $R_V = \mu - M_V$, supported on integers $n > V$. -/
noncomputable def moebiusRem (V : ℝ) : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ) - moebiusTrunc V

/-- Definitional equality for `moebiusRem`. -/
lemma moebiusRem_def (V : ℝ) :
    moebiusRem V = (moebius : ArithmeticFunction ℝ) - moebiusTrunc V := by
  rfl

/-- Pointwise evaluation of `moebiusRem`. -/
@[simp, grind =]
lemma moebiusRem_apply (V : ℝ) (n : ℕ) :
    moebiusRem V n = if V < (n : ℝ) then (moebius n : ℝ) else 0 := by
  rw [moebiusRem_def, sub_apply, intCoe_apply, moebiusTrunc_apply]
  split_ifs with h1 h2
  · linarith
  · exact sub_self _
  · exact sub_zero _
  · linarith

/-- The high-range von Mangoldt remainder $G_U = \Lambda - F_U$, supported on integers
$n > U$. -/
noncomputable def vonMangoldtRem (U : ℝ) : ArithmeticFunction ℝ :=
  vonMangoldt - vonMangoldtTrunc U

/-- Definitional equality for `vonMangoldtRem`. -/
lemma vonMangoldtRem_def (U : ℝ) :
    vonMangoldtRem U = vonMangoldt - vonMangoldtTrunc U := by
  rfl

/-- Pointwise evaluation of `vonMangoldtRem`. -/
@[simp, grind =]
lemma vonMangoldtRem_apply (U : ℝ) (n : ℕ) :
    vonMangoldtRem U n = if U < (n : ℝ) then vonMangoldt n else 0 := by
  rw [vonMangoldtRem_def, sub_apply, vonMangoldtTrunc_apply]
  split_ifs with h1 h2
  · linarith
  · exact sub_self _
  · exact sub_zero _
  · linarith

/-- Vaughan's Type I auxiliary convolution weight $a_{U,V} = M_V * F_U$. -/
noncomputable def vaughanWeightA (U V : ℝ) : ArithmeticFunction ℝ :=
  moebiusTrunc V * vonMangoldtTrunc U

/-- Definitional equality for `vaughanWeightA`. -/
lemma vaughanWeightA_def (U V : ℝ) :
    vaughanWeightA U V = moebiusTrunc V * vonMangoldtTrunc U := by
  rfl

/-- Antidiagonal divisor-sum formula for `vaughanWeightA`. -/
@[simp, grind =]
lemma vaughanWeightA_apply (U V : ℝ) (d : ℕ) :
    vaughanWeightA U V d =
      ∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc V x.1 * vonMangoldtTrunc U x.2 := by
  rfl

/-- Vaughan's Type II auxiliary convolution weight $b_V = \mathbf{1} * R_V$. -/
noncomputable def vaughanWeightB (V : ℝ) : ArithmeticFunction ℝ :=
  (zeta : ArithmeticFunction ℝ) * moebiusRem V

/-- Definitional equality for `vaughanWeightB`. -/
lemma vaughanWeightB_def (V : ℝ) :
    vaughanWeightB V = (zeta : ArithmeticFunction ℝ) * moebiusRem V := by
  rfl

/-- Pointwise divisor-sum formula for `vaughanWeightB`:
$b_V(m) = \sum_{d \mid m,\, d > V} \mu(d)$. -/
@[simp, grind =]
lemma vaughanWeightB_apply (V : ℝ) (m : ℕ) :
    vaughanWeightB V m = ∑ d ∈ m.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (moebius d : ℝ) := by
  rw [vaughanWeightB_def, coe_zeta_mul_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ ↦ moebiusRem_apply V d

/-! ### Weight Support and Mean-Square Divisor and von Mangoldt Bounds -/

private lemma abs_moebiusTrunc_le_one (V : ℝ) (n : ℕ) : |moebiusTrunc V n| ≤ 1 := by
  rw [moebiusTrunc_apply]
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

private lemma vonMangoldtTrunc_nonneg (U : ℝ) (n : ℕ) : 0 ≤ vonMangoldtTrunc U n := by
  rw [vonMangoldtTrunc_apply]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

private lemma vonMangoldtTrunc_le_vonMangoldt (U : ℝ) (n : ℕ) :
    vonMangoldtTrunc U n ≤ vonMangoldt n := by
  rw [vonMangoldtTrunc_apply]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- For every real pair $(U, V)$ and every positive integer $d \ge 1$, the Type I Vaughan weight
satisfies $|a_{U,V}(d)| \le \log d$. -/
theorem abs_vaughanWeightA_le_log (U V : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    |vaughanWeightA U V d| ≤ Real.log d := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  rw [vaughanWeightA_apply]
  calc
    |∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc V x.1 * vonMangoldtTrunc U x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal, |moebiusTrunc V x.1 * vonMangoldtTrunc U x.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ d.divisorsAntidiagonal, vonMangoldt x.2 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (vonMangoldtTrunc_nonneg U x.2)]
      calc
        |moebiusTrunc V x.1| * vonMangoldtTrunc U x.2
          ≤ 1 * vonMangoldt x.2 :=
          mul_le_mul (abs_moebiusTrunc_le_one V x.1) (vonMangoldtTrunc_le_vonMangoldt U x.2)
            (vonMangoldtTrunc_nonneg U x.2) zero_le_one
        _ = vonMangoldt x.2 := one_mul _
    _ = ∑ r ∈ d.divisors, vonMangoldt r := by
      refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,
          mul_comm]⟩, hd0⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
        have hr0 : x₂.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx₂
        ext
        · exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0)
            (by simpa [h] using h1.trans h2.symm)
        · exact h
      · intro r hr
        exact ⟨(d / r, r),
          Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr), hd0⟩,
          rfl⟩
    _ = Real.log d := vonMangoldt_sum

/-- When $U \ge 1$ and $V \ge 1$, the Type I Vaughan weight $a_{U,V}(d)$ vanishes for every
integer $d > U V$. -/
theorem vaughanWeightA_eq_zero_of_gt {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) {d : ℕ}
    (hd : U * V < (d : ℝ)) : vaughanWeightA U V d = 0 := by
  rw [vaughanWeightA_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [moebiusTrunc_apply, vonMangoldtTrunc_apply]
  split_ifs with hx1 hx2
  · exfalso
    have hm : x.1 ≤ ⌊V⌋₊ := Nat.le_floor hx1
    have hr : x.2 ≤ ⌊U⌋₊ := Nat.le_floor hx2
    have hmul_nat : d ≤ ⌊U⌋₊ * ⌊V⌋₊ := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, mul_comm]
      exact Nat.mul_le_mul hr hm
    have hmul_real : (d : ℝ) ≤ U * V := calc
      (d : ℝ) ≤ ((⌊U⌋₊ * ⌊V⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hmul_nat
      _ = (⌊U⌋₊ : ℝ) * (⌊V⌋₊ : ℝ) := Nat.cast_mul _ _
      _ ≤ U * V := mul_le_mul (Nat.floor_le (zero_le_one.trans hU))
          (Nat.floor_le (zero_le_one.trans hV)) (Nat.cast_nonneg _) (zero_le_one.trans hU)
    linarith
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

/-- For every real cutoff $V$ and natural number $m$, the Type II Vaughan weight is bounded in
magnitude by the divisor count: $|b_V(m)| \le \tau(m)$. -/
theorem abs_vaughanWeightB_le_card_divisors (V : ℝ) (m : ℕ) :
    |vaughanWeightB V m| ≤ (m.divisors.card : ℝ) := by
  rw [vaughanWeightB_apply]
  calc
    |∑ d ∈ m.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (moebius d : ℝ)|
      ≤ ∑ d ∈ m.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), |(moebius d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (1 : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ by exact_mod_cast abs_moebius_le_one
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
    _ = (m.divisors.card : ℝ) := by simp

/-- The Type II Vaughan weight $b_V(m)$ vanishes whenever $m \le V$. -/
theorem vaughanWeightB_eq_zero_of_le {V : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ V) :
    vaughanWeightB V m = 0 := by
  rw [vaughanWeightB_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  have hdm : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.divisor_le hd.1)
  linarith

open scoped Pointwise in
private lemma card_divisors_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private lemma sum_Icc_sum_divisorsAntidiagonal {M : Type*} [AddCommMonoid M]
    {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨_, hnX⟩, hdk, hn0⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdX : d ≤ ⌊X⌋₊ := (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnX
    have hkX : k ≤ ⌊X / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr ?_)
      calc
        (d : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hdk
        _ ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hnX
        _ ≤ X := Nat.floor_le hX
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdX⟩, Finset.mem_Icc.mpr ⟨hk0, hkX⟩⟩
  · rintro ⟨d, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, hk1, hkX⟩
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdkX : d * k ≤ ⌊X⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp ?_
      exact (Nat.cast_le.mpr hkX).trans (Nat.floor_le (div_nonneg hX (Nat.cast_nonneg d)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdkX⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hdk_pos⟩⟩
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨d, k⟩ _
    rfl
  · rintro ⟨n, d, k⟩ _
    rfl

private lemma card_divisors_eq_card_antidiagonal (n : ℕ) :
    n.divisors.card = n.divisorsAntidiagonal.card := by
  rw [← Nat.map_div_left_divisors, Finset.card_map]

private lemma sum_Icc_inv_le_one_add_log {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ)⁻¹ ≤ 1 + Real.log Y := by
  have h := harmonic_floor_le_one_add_log Y hY
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h

private lemma sum_Icc_card_divisors_le {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k.divisors.card : ℝ) ≤ Y * (1 + Real.log Y) := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  calc
    ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k.divisors.card : ℝ)
      = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ _x ∈ k.divisorsAntidiagonal, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [card_divisors_eq_card_antidiagonal, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ _b ∈ Finset.Icc 1 ⌊Y / a⌋₊, (1 : ℝ) :=
      sum_Icc_sum_divisorsAntidiagonal hY0 (fun _ _ ↦ (1 : ℝ))
    _ = ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (⌊Y / a⌋₊ : ℝ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, Y * (a : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← div_eq_mul_inv]
      exact Nat.floor_le (div_nonneg hY0 (Nat.cast_nonneg a))
    _ = Y * ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ Y * (1 + Real.log Y) := mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hY) hY0

/-- Mean-square bound for the divisor-counting function: for every real $X \ge 1$,
$\sum_{1 \le n \le X} \tau(n)^2 \le X (1 + \log X)^3$. -/
theorem sum_Icc_card_divisors_sq_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n.divisors.card : ℝ) ^ 2) ≤ X * (1 + Real.log X) ^ 3 := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hlogX : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  calc
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((n.divisors.card : ℝ) ^ 2)
      = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ _x ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sq, card_divisors_eq_card_antidiagonal, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ∑ x ∈ n.divisorsAntidiagonal, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) := by
      refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun x hx ↦ ?_
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (card_divisors_mul_le x.1 x.2)
    _ = ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, (d.divisors.card : ℝ) * (k.divisors.card : ℝ) :=
      sum_Icc_sum_divisorsAntidiagonal hX0
        (fun d k ↦ (d.divisors.card : ℝ) * (k.divisors.card : ℝ))
    _ = ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
          (d.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, (k.divisors.card : ℝ) := by
      refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d.divisors.card : ℝ) * ((X / d) * (1 + Real.log X)) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd.1
      have hd_le : (d : ℝ) ≤ X := (Nat.cast_le.mpr hd.2).trans (Nat.floor_le hX0)
      have hXd1 : 1 ≤ X / d := (one_le_div hd_pos).mpr hd_le
      have hXd_le : X / d ≤ X := div_le_self hX0 (Nat.one_le_cast.mpr hd.1)
      have hlog_le : 1 + Real.log (X / d) ≤ 1 + Real.log X :=
        add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hXd1) hXd_le) 1
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (sum_Icc_card_divisors_le hXd1).trans
        (mul_le_mul_of_nonneg_left hlog_le (zero_le_one.trans hXd1))
    _ = X * (1 + Real.log X) * ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d.divisors.card : ℝ) * (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    _ = X * (1 + Real.log X) *
          ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ d.divisorsAntidiagonal, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      calc
        (d.divisors.card : ℝ) * (d : ℝ)⁻¹
          = ∑ _x ∈ d.divisorsAntidiagonal, (d : ℝ)⁻¹ := by
          rw [card_divisors_eq_card_antidiagonal, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x ∈ d.divisorsAntidiagonal, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← mul_inv, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
    _ = X * (1 + Real.log X) *
          ∑ u ∈ Finset.Icc 1 ⌊X⌋₊, ∑ v ∈ Finset.Icc 1 ⌊X / u⌋₊, (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
      rw [sum_Icc_sum_divisorsAntidiagonal hX0 (fun u v ↦ (u : ℝ)⁻¹ * (v : ℝ)⁻¹)]
    _ ≤ X * (1 + Real.log X) *
          ∑ u ∈ Finset.Icc 1 ⌊X⌋₊, ∑ v ∈ Finset.Icc 1 ⌊X⌋₊, (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (by positivity)
      rw [Finset.mem_Icc] at hu
      have hsub : Finset.Icc 1 ⌊X / u⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ :=
        Finset.Icc_subset_Icc_right
          (Nat.floor_mono (div_le_self hX0 (Nat.one_le_cast.mpr hu.1)))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = X * (1 + Real.log X) * (∑ u ∈ Finset.Icc 1 ⌊X⌋₊, (u : ℝ)⁻¹) ^ 2 := by
      congr 1
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ X * (1 + Real.log X) * (1 + Real.log X) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_Icc_inv_le_one_add_log hX) 2
    _ = X * (1 + Real.log X) ^ 3 := by ring

/-- Elementary Chebyshev upper bound: for every real $X \ge 1$,
$\sum_{1 \le n \le X} \Lambda(n) \le X \log X$. -/
theorem sum_Icc_vonMangoldt_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, vonMangoldt n ≤ X * Real.log X := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  calc
    ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, vonMangoldt r
      ≤ ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, ∑ _k ∈ Finset.Icc 1 ⌊X / r⌋₊, vonMangoldt r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.1
      have hr_le : (r : ℝ) ≤ X := (Nat.cast_le.mpr hr.2).trans (Nat.floor_le hX0)
      have hfl : 1 ≤ ⌊X / r⌋₊ :=
        Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div hr_pos).mpr hr_le)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact le_mul_of_one_le_left vonMangoldt_nonneg (Nat.one_le_cast.mpr hfl)
    _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, vonMangoldt x.1 :=
      (sum_Icc_sum_divisorsAntidiagonal hX0 (fun r _ ↦ vonMangoldt r)).symm
    _ = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Real.log n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← log_apply, ← vonMangoldt_mul_zeta, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [natCoe_apply, zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx),
        Nat.cast_one, mul_one]
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, Real.log X := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      exact Real.log_le_log (Nat.cast_pos.mpr hn.1)
        ((Nat.cast_le.mpr hn.2).trans (Nat.floor_le hX0))
    _ = (⌊X⌋₊ : ℝ) * Real.log X := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ X * Real.log X := mul_le_mul_of_nonneg_right (Nat.floor_le hX0) (Real.log_nonneg hX)

/-- Mean-square bound for the von Mangoldt function: for every real $X \ge 1$,
$\sum_{1 \le n \le X} \Lambda(n)^2 \le X (\log X)^2$. -/
theorem sum_Icc_vonMangoldt_sq_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (vonMangoldt n) ^ 2 ≤ X * (Real.log X) ^ 2 := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  calc
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (vonMangoldt n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, vonMangoldt n * Real.log X := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [sq]
      refine mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans ?_) vonMangoldt_nonneg
      exact Real.log_le_log (Nat.cast_pos.mpr hn.1)
        ((Nat.cast_le.mpr hn.2).trans (Nat.floor_le hX0))
    _ = (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, vonMangoldt n) * Real.log X := (Finset.sum_mul _ _ _).symm
    _ ≤ (X * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right (sum_Icc_vonMangoldt_le hX) (Real.log_nonneg hX)
    _ = X * (Real.log X) ^ 2 := by ring

/-! ### Pointwise Algebraic and Bilinear Summatory Vaughan Identity -/

/-- Vaughan's algebraic identity in the Dirichlet convolution ring `ArithmeticFunction ℝ`:
$\Lambda = F_U - a_{U,V} * \mathbf{1} + M_V * \log + b_V * G_U$ for all real parameters
$U, V \in \mathbb{R}$. -/
theorem vonMangoldt_eq_vaughan_decomp (U V : ℝ) :
    vonMangoldt =
      vonMangoldtTrunc U - vaughanWeightA U V * (zeta : ArithmeticFunction ℝ) +
        moebiusTrunc V * ArithmeticFunction.log + vaughanWeightB V * vonMangoldtRem U := by
  have hzeta_moeb : (zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ) = 1 :=
    coe_zeta_mul_coe_moebius
  have hlog : vonMangoldt * (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    vonMangoldt_mul_zeta
  rw [vaughanWeightA_def, vaughanWeightB_def, moebiusRem_def, vonMangoldtRem_def]
  linear_combination -(vonMangoldt - vonMangoldtTrunc U) * hzeta_moeb + moebiusTrunc V * hlog

section Summatory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Initial short-range piece $S_0(U, N; f) = \sum_{1 \le n \le \min(N, U)} \Lambda(n) \cdot f(n)$
in Vaughan's summatory decomposition. -/
noncomputable def vaughanSumZero (U N : ℝ) (f : ℕ → E) : E :=
  ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, vonMangoldt n • f n

/-- Definitional equality for `vaughanSumZero`. -/
lemma vaughanSumZero_def (U N : ℝ) (f : ℕ → E) :
    vaughanSumZero U N f = ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, vonMangoldt n • f n := by
  rfl

/-- `vaughanSumZero` vanishes on the zero sequence. -/
@[simp, grind =]
lemma vaughanSumZero_zero (U N : ℝ) : vaughanSumZero U N (0 : ℕ → E) = 0 := by
  simp [vaughanSumZero_def]

/-- First Type I progression piece
$S_{\mathrm{I},1}(U, V, N; f) = \sum_{1 \le d \le U V} a_{U,V}(d) \sum_{1 \le k \le N / d} f(d k)$
in Vaughan's summatory decomposition. -/
noncomputable def vaughanSumTypeIOne (U V N : ℝ) (f : ℕ → E) : E :=
  ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊, vaughanWeightA U V d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k)

/-- Definitional equality for `vaughanSumTypeIOne`. -/
lemma vaughanSumTypeIOne_def (U V N : ℝ) (f : ℕ → E) :
    vaughanSumTypeIOne U V N f =
      ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊,
        vaughanWeightA U V d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := by
  rfl

/-- `vaughanSumTypeIOne` vanishes on the zero sequence. -/
@[simp, grind =]
lemma vaughanSumTypeIOne_zero (U V N : ℝ) : vaughanSumTypeIOne U V N (0 : ℕ → E) = 0 := by
  simp [vaughanSumTypeIOne_def]

/-- Second Type I logarithmic progression piece
$S_{\mathrm{I},2}(V, N; f) = \sum_{1 \le m \le V} \mu(m) \sum_{1 \le k \le N / m} (\log k) f(m k)$
in Vaughan's summatory decomposition. -/
noncomputable def vaughanSumTypeITwo (V N : ℝ) (f : ℕ → E) : E :=
  ∑ m ∈ Finset.Icc 1 ⌊V⌋₊, (moebius m : ℝ) • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k)

/-- Definitional equality for `vaughanSumTypeITwo`. -/
lemma vaughanSumTypeITwo_def (V N : ℝ) (f : ℕ → E) :
    vaughanSumTypeITwo V N f =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        (moebius m : ℝ) • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) := by
  rfl

/-- `vaughanSumTypeITwo` vanishes on the zero sequence. -/
@[simp, grind =]
lemma vaughanSumTypeITwo_zero (V N : ℝ) : vaughanSumTypeITwo V N (0 : ℕ → E) = 0 := by
  simp [vaughanSumTypeITwo_def]

/-- Type II bilinear convolution piece
$S_{\mathrm{II}}(U, V, N; f) =
\sum_{V < m \le N / U} b_V(m) \sum_{U < r \le N / m} \Lambda(r) f(m r)$
in Vaughan's summatory decomposition. -/
noncomputable def vaughanSumTypeII (U V N : ℝ) (f : ℕ → E) : E :=
  ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
    vaughanWeightB V m • ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r)

/-- Definitional equality for `vaughanSumTypeII`. -/
lemma vaughanSumTypeII_def (U V N : ℝ) (f : ℕ → E) :
    vaughanSumTypeII U V N f =
      ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
        vaughanWeightB V m • ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r) := by
  rfl

/-- `vaughanSumTypeII` vanishes on the zero sequence. -/
@[simp, grind =]
lemma vaughanSumTypeII_zero (U V N : ℝ) : vaughanSumTypeII U V N (0 : ℕ → E) = 0 := by
  simp [vaughanSumTypeII_def]

private lemma sum_Icc_conv_smul_eq {N : ℝ} (hN : 0 ≤ N)
    (a b : ArithmeticFunction ℝ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((a * b) n) • f n =
      ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, a d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, b k • f (d * k) := by
  calc
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((a * b) n) • f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          ∑ x ∈ n.divisorsAntidiagonal, a x.1 • (b x.2 • f (x.1 * x.2)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_smul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, a d • (b k • f (d * k)) :=
      sum_Icc_sum_divisorsAntidiagonal hN (fun d k ↦ a d • (b k • f (d * k)))
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, a d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, b k • f (d * k) := by
      refine Finset.sum_congr rfl fun d _ ↦ Finset.smul_sum.symm

private lemma Icc_one_floor_div_eq_empty_of_gt {N : ℝ} {d : ℕ} (hd : ⌊N⌋₊ < d) :
    Finset.Icc 1 ⌊N / d⌋₊ = ∅ := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hNd : N < (d : ℝ) := (Nat.lt_floor_add_one N).trans_le (by exact_mod_cast hd)
  have hdiv : N / (d : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hd0)).mpr hNd
  have hfl : ⌊N / d⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv
  simp [hfl]

private lemma sum_Icc_vonMangoldtTrunc_smul_eq {U N : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N)
    (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldtTrunc U n • f n = vaughanSumZero U N f := by
  rw [vaughanSumZero_def]
  have hsub : Finset.Icc 1 ⌊min N U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left N U))
  refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm.trans ?_
  · rw [Finset.mem_Icc] at hn hnot
    have hnN : (n : ℝ) ≤ N := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hN)
    have hnU : ¬ (n : ℝ) ≤ U := fun hle ↦ hnot ⟨hn.1, Nat.le_floor (le_min hnN hle)⟩
    rw [vonMangoldtTrunc_apply, ite_eq_right hnU, zero_smul]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hnU : (n : ℝ) ≤ U :=
      (Nat.cast_le.mpr hn.2).trans ((Nat.floor_le (le_min hN hU)).trans (min_le_right N U))
    rw [vonMangoldtTrunc_apply, ite_eq_left hnU]

private lemma sum_Icc_vaughanWeightA_zeta_smul_eq {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 0 ≤ N) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((vaughanWeightA U V * (zeta : ArithmeticFunction ℝ)) n) • f n =
      vaughanSumTypeIOne U V N f := by
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeIOne_def]
  have hinner : ∀ d : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, ((zeta : ArithmeticFunction ℝ) k) • f (d * k)) =
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := fun d ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [natCoe_apply, zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1),
        Nat.cast_one, one_smul]
  simp_rw [hinner]
  rcases le_total ⌊N⌋₊ ⌊U * V⌋₊ with hle | hle
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_
    rw [Finset.mem_Icc] at hd hnot
    have hgt : ⌊N⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    rw [Icc_one_floor_div_eq_empty_of_gt hgt, Finset.sum_empty, smul_zero]
  · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hd hnot
    have hgt : ⌊U * V⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    have hUV : U * V < (d : ℝ) := (Nat.lt_floor_add_one (U * V)).trans_le (by exact_mod_cast hgt)
    rw [vaughanWeightA_eq_zero_of_gt hU hV hUV, zero_smul]

private lemma sum_Icc_moebiusTrunc_log_smul_eq {V N : ℝ}
    (hV : 0 ≤ V) (hN : 0 ≤ N) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((moebiusTrunc V * ArithmeticFunction.log) n) • f n =
      vaughanSumTypeITwo V N f := by
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeITwo_def]
  simp_rw [log_apply]
  have heq :
      ∑ m ∈ Finset.Icc 1 ⌊N⌋₊,
        moebiusTrunc V m • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        moebiusTrunc V m • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) := by
    rcases le_total ⌊N⌋₊ ⌊V⌋₊ with hle | hle
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_
      rw [Finset.mem_Icc] at hm hnot
      have hgt : ⌊N⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hm.1, h⟩)
      rw [Icc_one_floor_div_eq_empty_of_gt hgt, Finset.sum_empty, smul_zero]
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hm hnot
      have hgt : ⌊V⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hm.1, h⟩)
      have hVm : ¬ (m : ℝ) ≤ V :=
        not_le.mpr ((Nat.lt_floor_add_one V).trans_le (by exact_mod_cast hgt))
      rw [moebiusTrunc_apply, ite_eq_right hVm, zero_smul]
  rw [heq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hmV : (m : ℝ) ≤ V := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le hV)
  rw [moebiusTrunc_apply, ite_eq_left hmV]

private lemma sum_Icc_vaughanWeightB_vonMangoldtRem_smul_eq {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 0 ≤ N) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((vaughanWeightB V * vonMangoldtRem U) n) • f n =
      vaughanSumTypeII U V N f := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hUfl : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hU)
  have hVfl : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hV)
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeII_def]
  have hinner : ∀ m : ℕ,
      (∑ r ∈ Finset.Icc 1 ⌊N / m⌋₊, vonMangoldtRem U r • f (m * r)) =
        ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r) := fun m ↦ by
    have hsub : Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊ ⊆ Finset.Icc 1 ⌊N / m⌋₊ := fun r hr ↦ by
      rw [Finset.mem_Ioc] at hr
      exact Finset.mem_Icc.mpr ⟨hUfl.trans hr.1.le, hr.2⟩
    refine (Finset.sum_subset hsub fun r hr hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_Icc] at hr
      rw [Finset.mem_Ioc] at hnot
      have hrU : r ≤ ⌊U⌋₊ := le_of_not_gt (fun h ↦ hnot ⟨h, hr.2⟩)
      have hle : ¬ U < (r : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hrU).trans (Nat.floor_le hU0))
      rw [vonMangoldtRem_apply, ite_eq_right hle, zero_smul]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      have hgt : U < (r : ℝ) := (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hr.1)
      rw [vonMangoldtRem_apply, ite_eq_left hgt]
  simp_rw [hinner]
  have houter : Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hVfl.trans hm.1.le,
      hm.2.trans (Nat.floor_mono (div_le_self hN hU))⟩
  refine (Finset.sum_subset houter fun m hm hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_Ioc] at hnot
  rcases le_or_gt m ⌊V⌋₊ with hmV | hmV
  · have hle : (m : ℝ) ≤ V := (Nat.cast_le.mpr hmV).trans (Nat.floor_le hV0)
    rw [vaughanWeightB_eq_zero_of_le hle, zero_smul]
  · have hmNU : ⌊N / U⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hmV, h⟩)
    have hgt : N / U < (m : ℝ) :=
      (Nat.lt_floor_add_one (N / U)).trans_le (by exact_mod_cast hmNU)
    have hN_lt : N < (m : ℝ) * U := (div_lt_iff₀ (zero_lt_one.trans_le hU)).mp hgt
    have hNm_lt : N / (m : ℝ) < U := (div_lt_iff₀' (Nat.cast_pos.mpr hm.1)).mpr hN_lt
    have hfl_le : ⌊N / m⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hNm_lt.le
    rw [Finset.Ioc_eq_empty_of_le hfl_le, Finset.sum_empty, smul_zero]

/-- Bilinear summatory Vaughan identity: for $U \ge 1$, $V \ge 1$, $N \ge 1$, any real module
$E$, and any sequence $f : \mathbb{N} \to E$,
$\sum_{1 \le n \le N} \Lambda(n) \cdot f(n) =
S_0(U, N; f) - S_{\mathrm{I},1}(U, V, N; f) + S_{\mathrm{I},2}(V, N; f) +
S_{\mathrm{II}}(U, V, N; f)$. -/
theorem sum_Icc_vonMangoldt_smul_eq_vaughan {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 1 ≤ N) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldt n • f n =
      vaughanSumZero U N f - vaughanSumTypeIOne U V N f +
        vaughanSumTypeITwo V N f + vaughanSumTypeII U V N f := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hdecomp := vonMangoldt_eq_vaughan_decomp U V
  calc
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldt n • f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          (vonMangoldtTrunc U n • f n -
            ((vaughanWeightA U V * (zeta : ArithmeticFunction ℝ)) n) • f n +
            ((moebiusTrunc V * ArithmeticFunction.log) n) • f n +
            ((vaughanWeightB V * vonMangoldtRem U) n) • f n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn := DFunLike.congr_fun hdecomp n
      rw [hn, add_apply, add_apply, sub_apply, add_smul, add_smul, sub_smul]
    _ = (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldtTrunc U n • f n) -
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((vaughanWeightA U V * (zeta : ArithmeticFunction ℝ)) n) • f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((moebiusTrunc V * ArithmeticFunction.log) n) • f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((vaughanWeightB V * vonMangoldtRem U) n) • f n) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = vaughanSumZero U N f - vaughanSumTypeIOne U V N f +
          vaughanSumTypeITwo V N f + vaughanSumTypeII U V N f := by
      rw [sum_Icc_vonMangoldtTrunc_smul_eq hU0 hN0,
        sum_Icc_vaughanWeightA_zeta_smul_eq hU hV hN0,
        sum_Icc_moebiusTrunc_log_smul_eq hV0 hN0,
        sum_Icc_vaughanWeightB_vonMangoldtRem_smul_eq hU hV hN0]

end Summatory

/-- Complex multiplication formula for `vaughanSumZero` on sequences `f : ℕ → ℂ`. -/
lemma vaughanSumZero_eq_sum_mul (U N : ℝ) (f : ℕ → ℂ) :
    vaughanSumZero U N f = ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (vonMangoldt n : ℂ) * f n := by
  simp_rw [vaughanSumZero_def, Complex.real_smul]

/-- Complex multiplication formula for `vaughanSumTypeIOne` on sequences `f : ℕ → ℂ`. -/
lemma vaughanSumTypeIOne_eq_sum_mul (U V N : ℝ) (f : ℕ → ℂ) :
    vaughanSumTypeIOne U V N f =
      ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊,
        (vaughanWeightA U V d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := by
  simp_rw [vaughanSumTypeIOne_def, Complex.real_smul]

/-- Complex multiplication formula for `vaughanSumTypeITwo` on sequences `f : ℕ → ℂ`. -/
lemma vaughanSumTypeITwo_eq_sum_mul (V N : ℝ) (f : ℕ → ℂ) :
    vaughanSumTypeITwo V N f =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        (moebius m : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, (Real.log k : ℂ) * f (m * k) := by
  simp_rw [vaughanSumTypeITwo_def, Complex.real_smul, Complex.ofReal_intCast]

/-- Complex multiplication formula for `vaughanSumTypeII` on sequences `f : ℕ → ℂ`. -/
lemma vaughanSumTypeII_eq_sum_mul (U V N : ℝ) (f : ℕ → ℂ) :
    vaughanSumTypeII U V N f =
      ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
        (vaughanWeightB V m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (vonMangoldt r : ℂ) * f (m * r) := by
  simp_rw [vaughanSumTypeII_def, Complex.real_smul]

/-- Complex-specialized summatory Vaughan identity: for $U \ge 1$, $V \ge 1$, $N \ge 1$, and any
complex sequence $f : \mathbb{N} \to \mathbb{C}$,
$\sum_{1 \le n \le N} \Lambda(n) f(n) =
S_0(U, N; f) - S_{\mathrm{I},1}(U, V, N; f) + S_{\mathrm{I},2}(V, N; f) +
S_{\mathrm{II}}(U, V, N; f)$. -/
theorem sum_Icc_vonMangoldt_mul_eq_vaughan {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 1 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (vonMangoldt n : ℂ) * f n =
      vaughanSumZero U N f - vaughanSumTypeIOne U V N f +
        vaughanSumTypeITwo V N f + vaughanSumTypeII U V N f := by
  simp_rw [← Complex.real_smul]
  exact sum_Icc_vonMangoldt_smul_eq_vaughan hU hV hN f

end ArithmeticFunction
