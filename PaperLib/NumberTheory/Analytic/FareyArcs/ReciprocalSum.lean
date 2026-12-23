module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Reciprocal Rational-Approximation Sums

This module establishes constant-cap and hyperbolic reciprocal rational-approximation sum bounds
for the guarded exponential-sum cap $\kappa(Y, m\alpha)$ along arithmetic progressions when
$\alpha$ admits a rational approximation $|\alpha - a/q| \le q^{-2}$ with $\gcd(a, q) = 1$:

- Blockwise pigeonhole bucketing of fractional parts $\{m\alpha\}$ into $2q$ equal intervals of
  length $(2q)^{-1}$ and harmonic summation over interior buckets.
- Constant-cap reciprocal sum bound `CircleMethod.sum_Icc_expSumCap_const_le` over $[1, M]$.
- Hyperbolic-cap reciprocal sum bound `CircleMethod.sum_Icc_expSumCap_div_le` for
  $\sum_{m=1}^{M} \kappa(N/m, m\alpha)$ via an initial short-range estimate and dyadic
  decomposition.

## Main declarations

- `CircleMethod.sum_Icc_expSumCap_const_le`: constant-cap rational-approximation reciprocal sum
  bound $\sum_{m=1}^{M} \kappa(Y, m\alpha) \le (3M/q + 1)(2Y + 4q(1 + \log q))$.
- `CircleMethod.sum_Icc_expSumCap_div_le`: hyperbolic rational-approximation reciprocal sum bound
  $\sum_{m=1}^{M} \kappa(N/m, m\alpha) \le (20N/q + 24M + 14q)(1 + \log M)(1 + \log q)$.
-/

public section

namespace CircleMethod

/-! ### Reciprocal rational-approximation sums -/

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma distInt_int_mul_ge_one_div_two_mul {q : ℕ} {a h : ℤ} {α : ℝ}
    (hq : 2 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hh1 : 1 ≤ h.natAbs) (hh2 : h.natAbs ≤ q / 2) :
    1 / (2 * (q : ℝ)) ≤ Real.distInt (h * α) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hnot_dvd : ¬ ((q : ℤ) ∣ h * a) := by
    intro hdvd
    have hdvd_h : (q : ℤ) ∣ h := hcop.symm.dvd_of_dvd_mul_left (mul_comm h a ▸ hdvd)
    have hdvd_nat : q ∣ h.natAbs := by
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd_h
    have hle := Nat.le_of_dvd hh1 hdvd_nat
    omega
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt (((h * a : ℤ) : ℝ) / q) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (((h * a : ℤ) : ℝ) / q)
    rw [hk]
    have hnum_ne : h * a - k * q ≠ 0 := fun heq ↦ hnot_dvd ⟨k, by linarith⟩
    rw [show ((h * a : ℤ) : ℝ) / q - k = ((h * a - k * q : ℤ) : ℝ) / q by
      field_simp; push_cast; ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hnum_ne) hq_pos.le
  have herr_ub : |(h : ℝ) * (α - (a : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
    have hh_abs : |(h : ℝ)| ≤ (q : ℝ) / 2 := by
      have h2R : 2 * (h.natAbs : ℝ) ≤ q := by exact_mod_cast (show 2 * h.natAbs ≤ q by omega)
      have habs_eq : |(h : ℝ)| = (h.natAbs : ℝ) := by
        rcases Int.natAbs_eq h with heq | heq
        · conv_lhs => rw [heq, Int.cast_natCast]
          exact abs_of_nonneg (Nat.cast_nonneg _)
        · conv_lhs => rw [heq, Int.cast_neg, Int.cast_natCast]
          rw [abs_neg]
          exact abs_of_nonneg (Nat.cast_nonneg _)
      linarith
    rw [abs_mul]
    calc |(h : ℝ)| * |α - (a : ℝ) / q|
        ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
          mul_le_mul hh_abs hα (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp
  have hsplit : ((h * a : ℤ) : ℝ) / q = h * α + (-(h * (α - (a : ℝ) / q))) := by
    push_cast; field_simp; ring
  have htri : Real.distInt (((h * a : ℤ) : ℝ) / q) ≤
      Real.distInt (h * α) + |(h : ℝ) * (α - (a : ℝ) / q)| := by
    rw [hsplit]
    refine (Real.distInt_add_le _ _).trans ?_
    rw [Real.distInt_neg]
    gcongr
    simpa using Real.distInt_le_abs_sub_int ((h : ℝ) * (α - (a : ℝ) / q)) 0
  have hhalf_sub : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp; ring
  linarith

private noncomputable def fracBucket (q : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  ⌊Int.fract ((m : ℝ) * α) * (2 * q)⌋₊

private lemma fracBucket_mem_range {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (m : ℕ) :
    fracBucket q α m ∈ Finset.range (2 * q) := by
  rw [Finset.mem_range, fracBucket]
  have hpos : (0 : ℝ) < 2 * q := by positivity
  refine (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hpos.le)).mpr ?_
  calc Int.fract ((m : ℝ) * α) * (2 * q)
      < 1 * (2 * (q : ℝ)) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hpos
    _ = ((2 * q : ℕ) : ℝ) := by push_cast; ring

private lemma fracBucket_injOn {q : ℕ} (hq : 2 ≤ q) {α : ℝ} {S : Finset ℕ}
    (hsp : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ →
      1 / (2 * (q : ℝ)) ≤ Real.distInt (((m₁ : ℝ) - m₂) * α)) :
    Set.InjOn (fracBucket q α) S := by
  intro m₁ hm₁ m₂ hm₂ heq
  by_contra hne
  rw [Finset.mem_coe] at hm₁ hm₂
  have h2q : (0 : ℝ) < 2 * q := by positivity
  set r : ℕ := fracBucket q α m₁
  have hu₁_lo : (r : ℝ) ≤ Int.fract ((m₁ : ℝ) * α) * (2 * q) :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) h2q.le)
  have hu₁_hi : Int.fract ((m₁ : ℝ) * α) * (2 * q) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu₂_lo : (r : ℝ) ≤ Int.fract ((m₂ : ℝ) * α) * (2 * q) := by
    rw [show (r : ℝ) = fracBucket q α m₂ by exact_mod_cast heq]
    exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) h2q.le)
  have hu₂_hi : Int.fract ((m₂ : ℝ) * α) * (2 * q) < (r : ℝ) + 1 := by
    rw [show (r : ℝ) = fracBucket q α m₂ by exact_mod_cast heq]
    exact Nat.lt_floor_add_one _
  have hdiff_lt : |Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)| <
      1 / (2 * (q : ℝ)) := by
    rw [lt_div_iff₀ h2q, ← abs_of_pos h2q, ← abs_mul, sub_mul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdist_le : Real.distInt (((m₁ : ℝ) - m₂) * α) ≤
      |Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)| := by
    have hsplit : ((m₁ : ℝ) - m₂) * α =
        (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)) +
          ((⌊(m₁ : ℝ) * α⌋ - ⌊(m₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
      have hf₁ := Int.fract_add_floor ((m₁ : ℝ) * α)
      have hf₂ := Int.fract_add_floor ((m₂ : ℝ) * α)
      push_cast
      linarith
    rw [hsplit, Real.distInt_add_intCast]
    simpa using Real.distInt_le_abs_sub_int
      (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)) 0
  linarith [hsp m₁ hm₁ m₂ hm₂ hne]

private lemma distInt_ge_of_fracBucket_lt {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (m : ℕ)
    (hrq : fracBucket q α m < q) :
    (fracBucket q α m : ℝ) / (2 * q) ≤ Real.distInt ((m : ℝ) * α) := by
  have h2q : (0 : ℝ) < 2 * q := by positivity
  set r : ℕ := fracBucket q α m
  set u : ℝ := Int.fract ((m : ℝ) * α)
  have hu_lo : (r : ℝ) / (2 * q) ≤ u :=
    (div_le_iff₀ h2q).mpr (Nat.floor_le (mul_nonneg (Int.fract_nonneg ((m : ℝ) * α)) h2q.le))
  have hu_hi : u < (1 : ℝ) / 2 := by
    have hlt : u < ((r : ℝ) + 1) / (2 * q) :=
      (lt_div_iff₀ h2q).mpr (Nat.lt_floor_add_one (u * (2 * q)))
    have hr_le : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
    have hq_div : (q : ℝ) / (2 * q) = 1 / 2 := by
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      field_simp
    exact hlt.trans_le ((div_le_div_of_nonneg_right hr_le h2q.le).trans_eq hq_div)
  rw [Real.distInt_def, abs_sub_round_eq_min, min_eq_left (by linarith)]
  exact hu_lo

private lemma distInt_ge_of_fracBucket_ge {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (m : ℕ)
    (hrq : q ≤ fracBucket q α m) (hr2 : fracBucket q α m < 2 * q - 1) :
    ((2 * q - 1 - fracBucket q α m : ℕ) : ℝ) / (2 * q) ≤ Real.distInt ((m : ℝ) * α) := by
  have h2q : (0 : ℝ) < 2 * q := by positivity
  set r : ℕ := fracBucket q α m
  set u : ℝ := Int.fract ((m : ℝ) * α)
  have hle : (r : ℝ) / (2 * q) ≤ u :=
    (div_le_iff₀ h2q).mpr (Nat.floor_le (mul_nonneg (Int.fract_nonneg ((m : ℝ) * α)) h2q.le))
  have hu_lo : (1 : ℝ) / 2 ≤ u := by
    have hq_le : (q : ℝ) ≤ r := by exact_mod_cast hrq
    have hq_div : (q : ℝ) / (2 * q) = 1 / 2 := by
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      field_simp
    exact (hq_div.symm.trans_le (div_le_div_of_nonneg_right hq_le h2q.le)).trans hle
  have hu_hi : u < ((r : ℝ) + 1) / (2 * q) :=
    (lt_div_iff₀ h2q).mpr (Nat.lt_floor_add_one (u * (2 * q)))
  rw [Real.distInt_def, abs_sub_round_eq_min, min_eq_right (by linarith)]
  have hcast : 1 - ((r : ℝ) + 1) / (2 * q) = ((2 * q - 1 - r : ℕ) : ℝ) / (2 * q) := by
    have hreal : ((2 * q - 1 - r : ℕ) : ℝ) + ((r : ℝ) + 1) = 2 * q := by
      exact_mod_cast (show (2 * q - 1 - r) + (r + 1) = 2 * q by omega)
    field_simp
    linarith
  linarith

private noncomputable def capBound (Y₀ Y₁ : ℝ) (q r : ℕ) : ℝ :=
  if r = 0 then Y₀
  else if r = 2 * q - 1 then Y₁
  else if r < q then (2 * (q : ℝ)) / r
  else (2 * (q : ℝ)) / ((2 * q - 1 - r : ℕ) : ℝ)

private lemma capBound_nonneg {Y₀ Y₁ : ℝ} (hY₀ : 0 ≤ Y₀) (hY₁ : 0 ≤ Y₁) (q r : ℕ) :
    0 ≤ capBound Y₀ Y₁ q r := by
  dsimp only [capBound]
  split_ifs <;> positivity

private lemma capBound_top (Y₀ Y₁ : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    capBound Y₀ Y₁ q (2 * q - 1) = Y₁ := by
  have h0 : 2 * q - 1 ≠ 0 := by omega
  simp [capBound, h0]

private lemma expSumCap_le_capBound_interior {Y₀ Y₁ X α : ℝ} {q m : ℕ}
    (hq : 2 ≤ q) (hr0 : fracBucket q α m ≠ 0) (hr1 : fracBucket q α m ≠ 2 * q - 1) :
    Real.expSumCap X ((m : ℝ) * α) ≤ capBound Y₀ Y₁ q (fracBucket q α m) := by
  set r := fracBucket q α m
  have hr_lt : r < 2 * q := Finset.mem_range.mp (fracBucket_mem_range hq α m)
  by_cases hlt : r < q
  · have hlb := distInt_ge_of_fracBucket_lt hq α m hlt
    have hr_pos : (0 : ℝ) < (r : ℝ) / (2 * q) := by
      have : 1 ≤ r := by omega
      positivity
    have hcap := Real.expSumCap_le_inv_distInt (Y := X) (hr_pos.trans_le hlb)
    have hinv : (Real.distInt ((m : ℝ) * α))⁻¹ ≤ (2 * (q : ℝ)) / r := by
      rw [← one_div, ← one_div_div (r : ℝ) (2 * (q : ℝ))]
      exact one_div_le_one_div_of_le hr_pos hlb
    simpa [capBound, r, hr0, hr1, hlt] using hcap.trans hinv
  · have hlb := distInt_ge_of_fracBucket_ge hq α m (by omega) (by omega)
    set s : ℕ := 2 * q - 1 - r
    have hs_pos : (0 : ℝ) < (s : ℝ) / (2 * q) := by
      have : 1 ≤ s := by omega
      positivity
    have hcap := Real.expSumCap_le_inv_distInt (Y := X) (hs_pos.trans_le hlb)
    have hinv : (Real.distInt ((m : ℝ) * α))⁻¹ ≤ (2 * (q : ℝ)) / s := by
      rw [← one_div, ← one_div_div (s : ℝ) (2 * (q : ℝ))]
      exact one_div_le_one_div_of_le hs_pos hlb
    simpa [capBound, r, s, hr0, hr1, hlt] using hcap.trans hinv

private lemma sum_range_capBound_le {q : ℕ} {Y₀ Y₁ : ℝ} (hq : 2 ≤ q) :
    ∑ r ∈ Finset.range (2 * q), capBound Y₀ Y₁ q r ≤ Y₀ + Y₁ + 4 * q * (1 + Real.log q) := by
  have hharm : ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r ≤ 2 * q * (1 + Real.log q) := by
    have hsub : ∑ r ∈ Finset.Icc 1 (q - 1), (r : ℝ)⁻¹ ≤ 1 + Real.log q := by
      calc ∑ r ∈ Finset.Icc 1 (q - 1), (r : ℝ)⁻¹
          ≤ ∑ r ∈ Finset.Icc 1 q, (r : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              (fun r _ _ ↦ by positivity)
        _ = (harmonic q : ℝ) := by simp [harmonic_eq_sum_Icc]
        _ ≤ 1 + Real.log q := harmonic_le_one_add_log q
    have hfac : ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r =
        2 * (q : ℝ) * ∑ r ∈ Finset.Icc 1 (q - 1), (r : ℝ)⁻¹ := by
      simp [div_eq_mul_inv, ← Finset.mul_sum]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  rw [Nat.two_mul q, Finset.sum_range_add]
  have hfirst : ∑ r ∈ Finset.range q, capBound Y₀ Y₁ q r =
      Y₀ + ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r := by
    have hq_split : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hc0 : capBound Y₀ Y₁ q 0 = Y₀ := by simp [capBound]
    rw [hq_split, Finset.sum_insert (by simp), hc0]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hr0 : r ≠ 0 := by omega
    have hr1 : r ≠ 2 * q - 1 := by omega
    have hlt : r < q := by omega
    simp only [capBound, hr0, hr1, hlt, ↓reduceIte]
  have hsecond : ∑ s ∈ Finset.range q, capBound Y₀ Y₁ q (q + s) =
      Y₁ + ∑ r ∈ Finset.Icc 1 (q - 1), (2 * (q : ℝ)) / r := by
    have hr_eq : Finset.range q = Finset.range ((q - 1) + 1) := by congr 1; omega
    have htop_val : capBound Y₀ Y₁ q (q + (q - 1)) = Y₁ := by
      rw [show q + (q - 1) = 2 * q - 1 by omega]
      exact capBound_top Y₀ Y₁ hq
    rw [hr_eq, Finset.sum_range_succ, add_comm, htop_val]
    congr 1
    refine Finset.sum_nbij (fun s ↦ q - 1 - s) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
      dsimp only at heq
      omega
    · intro r hr
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Icc] at hr
      exact ⟨q - 1 - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by omega⟩
    · intro s hs
      rw [Finset.mem_range] at hs
      have h0 : q + s ≠ 0 := by omega
      have h1 : q + s ≠ 2 * q - 1 := by omega
      have hlt : ¬ (q + s < q) := by omega
      have hsub : 2 * q - 1 - (q + s) = q - 1 - s := by omega
      simp only [capBound, h0, h1, hlt, hsub, ↓reduceIte]
  rw [hfirst, hsecond]
  linarith

private lemma natAbs_sub_bounds {a b L : ℕ} (hne : a ≠ b) (ha : a < b + L) (hb : b < a + L) :
    1 ≤ ((a : ℤ) - b).natAbs ∧ ((a : ℤ) - b).natAbs ≤ L - 1 := by
  refine ⟨Int.natAbs_pos.mpr (by omega), ?_⟩
  rcases Int.natAbs_eq ((a : ℤ) - b) with heq | heq <;> omega

private lemma sum_Ico_block_expSumCap_le {q : ℕ} {a : ℤ} {α Y : ℝ}
    (hq : 1 ≤ q) (hY : 0 ≤ Y) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (A : ℕ) :
    ∑ m ∈ Finset.Ico A (A + max 1 (q / 2)), Real.expSumCap Y (m * α) ≤
      2 * Y + 4 * q * (1 + Real.log q) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hsing : Finset.Ico A (A + max 1 (1 / 2)) = {A} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
    simp only [Nat.cast_one, Real.log_one, add_zero, mul_one]
    linarith [Real.expSumCap_le_left Y (A * α)]
  · have hq2 : 2 ≤ q := by omega
    set S : Finset ℕ := Finset.Ico A (A + max 1 (q / 2))
    have hinj : Set.InjOn (fracBucket q α) S := by
      refine fracBucket_injOn hq2 fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
      rw [Finset.mem_Ico] at hm₁ hm₂
      have hmax : max 1 (q / 2) = q / 2 := max_eq_right (by omega)
      rw [hmax] at hm₁ hm₂
      obtain ⟨hh1, hh2⟩ := natAbs_sub_bounds (L := q / 2) hne (by omega) (by omega)
      simpa [Int.cast_sub] using
        distInt_int_mul_ge_one_div_two_mul (h := (m₁ : ℤ) - m₂) hq2 hcop hα hh1 (by omega)
    have hpt : ∀ m ∈ S, Real.expSumCap Y (m * α) ≤ capBound Y Y q (fracBucket q α m) := by
      intro m _
      by_cases hr0 : fracBucket q α m = 0
      · simp only [capBound, hr0, ↓reduceIte]
        exact Real.expSumCap_le_left Y (m * α)
      · by_cases hr1 : fracBucket q α m = 2 * q - 1
        · rw [hr1, capBound_top Y Y hq2]
          exact Real.expSumCap_le_left Y (m * α)
        · exact expSumCap_le_capBound_interior hq2 hr0 hr1
    calc ∑ m ∈ S, Real.expSumCap Y (m * α)
        ≤ ∑ m ∈ S, capBound Y Y q (fracBucket q α m) := Finset.sum_le_sum hpt
      _ = ∑ r ∈ S.image (fracBucket q α), capBound Y Y q r := (Finset.sum_image hinj).symm
      _ ≤ ∑ r ∈ Finset.range (2 * q), capBound Y Y q r := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun r _ _ ↦ capBound_nonneg hY hY q r)
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
          exact fracBucket_mem_range hq2 α m
      _ ≤ 2 * Y + 4 * q * (1 + Real.log q) := by
          linarith [sum_range_capBound_le (Y₀ := Y) (Y₁ := Y) hq2]

private lemma sum_Icc_shift_expSumCap_const_le {q K : ℕ} {a : ℤ} {α Y : ℝ}
    (hq : 1 ≤ q) (hK : 1 ≤ K) (hY : 0 ≤ Y) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Icc (m₀ + 1) (m₀ + K), Real.expSumCap Y (m * α) ≤
      (3 * (K : ℝ) / q + 1) * (2 * Y + 4 * q * (1 + Real.log q)) := by
  set L : ℕ := max 1 (q / 2)
  have hL_pos : 1 ≤ L := le_max_left 1 (q / 2)
  have hq3L : q ≤ 3 * L := by dsimp [L]; omega
  set B : ℕ := (K - 1) / L + 1
  have hcov : Finset.Icc (m₀ + 1) (m₀ + K) ⊆
      (Finset.range B).biUnion (fun b ↦ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_biUnion]
    set b : ℕ := (m - (m₀ + 1)) / L
    refine ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    rw [Finset.mem_Ico]
    have hdiv_le : b * L ≤ m - (m₀ + 1) := Nat.div_mul_le_self _ L
    have hlt_succ : m - (m₀ + 1) < (b + 1) * L := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hL_pos
    omega
  have hB_le : (B : ℝ) ≤ 3 * (K : ℝ) / q + 1 := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have hdiv_mul : (((K - 1) / L : ℕ) : ℝ) * L ≤ K := by
      exact_mod_cast (Nat.div_mul_le_self (K - 1) L).trans (by omega : K - 1 ≤ K)
    have hdiv_le : (((K - 1) / L : ℕ) : ℝ) ≤ (K : ℝ) / L := (le_div_iff₀ hL_posR).mpr hdiv_mul
    have hL_ge : (K : ℝ) / L ≤ 3 * (K : ℝ) / q := by
      rw [div_le_div_iff₀ hL_posR hq_pos]
      nlinarith [show (q : ℝ) ≤ 3 * L by exact_mod_cast hq3L]
    have hB_cast : (B : ℝ) = (((K - 1) / L : ℕ) : ℝ) + 1 := by dsimp [B]; push_cast; rfl
    linarith
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hblock_nonneg : 0 ≤ 2 * Y + 4 * q * (1 + Real.log q) := by positivity
  calc ∑ m ∈ Finset.Icc (m₀ + 1) (m₀ + K), Real.expSumCap Y (m * α)
      ≤ ∑ m ∈ (Finset.range B).biUnion
          (fun b ↦ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L)),
          Real.expSumCap Y (m * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          (fun m _ _ ↦ Real.expSumCap_nonneg hY (m * α))
    _ ≤ ∑ b ∈ Finset.range B,
          ∑ m ∈ Finset.Ico (m₀ + 1 + b * L) (m₀ + 1 + (b + 1) * L),
            Real.expSumCap Y (m * α) :=
        sum_biUnion_le_of_nonneg _ _ _ (fun m ↦ Real.expSumCap_nonneg hY (m * α))
    _ ≤ ∑ _b ∈ Finset.range B, (2 * Y + 4 * q * (1 + Real.log q)) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [show m₀ + 1 + (b + 1) * L = (m₀ + 1 + b * L) + L by ring]
        exact sum_Ico_block_expSumCap_le hq hY hcop hα (m₀ + 1 + b * L)
    _ = (B : ℝ) * (2 * Y + 4 * q * (1 + Real.log q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * (K : ℝ) / q + 1) * (2 * Y + 4 * q * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_right hB_le hblock_nonneg

/-- Constant-cap rational-approximation reciprocal sum bound: if $\gcd(a, q) = 1$ and
$|\alpha - a/q| \le q^{-2}$, then for $M \ge 1$ and $Y \ge 0$,
$\sum_{m=1}^{M} \kappa(Y, m\alpha) \le (3M/q + 1)(2Y + 4q(1 + \log q))$. -/
theorem sum_Icc_expSumCap_const_le {q M : ℕ} {a : ℤ} {α Y : ℝ}
    (hq : 1 ≤ q) (hM : 1 ≤ M) (hY : 0 ≤ Y) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, Real.expSumCap Y (m * α) ≤
      (3 * (M : ℝ) / q + 1) * (2 * Y + 4 * q * (1 + Real.log q)) := by
  simpa using sum_Icc_shift_expSumCap_const_le hq hM hY hcop hα 0

private lemma sum_Icc_init_expSumCap_le {q K : ℕ} {a : ℤ} {α N : ℝ}
    (hq : 2 ≤ q) (hK : K ≤ q / 2) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 K, Real.expSumCap (N / m) (m * α) ≤ 6 * q * (1 + Real.log q) := by
  set S : Finset ℕ := Finset.Icc 1 K
  have hinj : Set.InjOn (fracBucket q α) S := by
    refine fracBucket_injOn hq fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
    rw [Finset.mem_Icc] at hm₁ hm₂
    obtain ⟨hh1, hh2⟩ := natAbs_sub_bounds (L := K) hne (by omega) (by omega)
    simpa [Int.cast_sub] using
      distInt_int_mul_ge_one_div_two_mul (h := (m₁ : ℤ) - m₂) hq hcop hα hh1 (by omega)
  have hpt : ∀ m ∈ S, Real.expSumCap (N / m) (m * α) ≤ capBound 0 (2 * q) q (fracBucket q α m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lb : 1 / (2 * (q : ℝ)) ≤ Real.distInt ((m : ℝ) * α) := by
      simpa using distInt_int_mul_ge_one_div_two_mul (h := (m : ℤ)) hq hcop hα
        (by omega) (by omega)
    have hr_ne0 : fracBucket q α m ≠ 0 := by
      intro hr0
      have h2q : (0 : ℝ) < 2 * q := by positivity
      have hu_hi : Int.fract ((m : ℝ) * α) < 1 / (2 * (q : ℝ)) := by
        have hlt := (lt_div_iff₀ h2q).mpr
          (Nat.lt_floor_add_one (Int.fract ((m : ℝ) * α) * (2 * q)))
        rw [show ⌊Int.fract ((m : ℝ) * α) * (2 * q)⌋₊ = 0 from hr0] at hlt
        simpa using hlt
      have hdist_le : Real.distInt ((m : ℝ) * α) ≤ Int.fract ((m : ℝ) * α) := by
        rw [Real.distInt_def, abs_sub_round_eq_min]
        exact min_le_left _ _
      linarith
    by_cases hr_top : fracBucket q α m = 2 * q - 1
    · have hpos : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
      have hcap := Real.expSumCap_le_inv_distInt (Y := N / m) (hpos.trans_le hm_lb)
      have hinv : (Real.distInt ((m : ℝ) * α))⁻¹ ≤ 2 * (q : ℝ) := by
        rw [← one_div]
        simpa using one_div_le_one_div_of_le hpos hm_lb
      rw [hr_top, capBound_top 0 (2 * q) hq]
      exact hcap.trans hinv
    · exact expSumCap_le_capBound_interior hq hr_ne0 hr_top
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  calc ∑ m ∈ S, Real.expSumCap (N / m) (m * α)
      ≤ ∑ m ∈ S, capBound 0 (2 * q) q (fracBucket q α m) := Finset.sum_le_sum hpt
    _ = ∑ r ∈ S.image (fracBucket q α), capBound 0 (2 * q) q r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ Finset.range (2 * q), capBound 0 (2 * q) q r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun r _ _ ↦ capBound_nonneg le_rfl (by positivity) q r)
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
        exact fracBucket_mem_range hq α m
    _ ≤ 0 + 2 * (q : ℝ) + 4 * q * (1 + Real.log q) := sum_range_capBound_le hq
    _ ≤ 6 * q * (1 + Real.log q) := by nlinarith

private lemma sum_range_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, show (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J by ring]
    linarith

private lemma sum_range_inv_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j =
      (((2 : ℝ)⁻¹) ^ (J + 1) - 1) / ((2 : ℝ)⁻¹ - 1) := geom_sum_eq (by norm_num) (J + 1)
  have hconv : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j)⁻¹ =
      ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow]
  have hpow_nonneg : 0 ≤ ((2 : ℝ)⁻¹) ^ (J + 1) := by positivity
  have hval : (((2 : ℝ)⁻¹) ^ (J + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
      2 - 2 * ((2 : ℝ)⁻¹) ^ (J + 1) := by ring
  rw [hconv, hgeom, hval]
  linarith

/-- Hyperbolic rational-approximation reciprocal sum bound: if $\gcd(a, q) = 1$ and
$|\alpha - a/q| \le q^{-2}$, then for $M \ge 1$ and $N \ge 1$,
$\sum_{m=1}^{M} \kappa(N/m, m\alpha) \le (20 N / q + 24 M + 14 q)(1 + \log M)(1 + \log q)$. -/
theorem sum_Icc_expSumCap_div_le {q M : ℕ} {a : ℤ} {α N : ℝ}
    (hq : 1 ≤ q) (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, Real.expSumCap (N / m) (m * α) ≤
      (20 * N / q + 24 * M + 14 * q) * (1 + Real.log M) * (1 + Real.log q) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_M : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  set M₀ : ℕ := if q = 1 then 1 else q / 2 + 1
  have hM₀_pos : 1 ≤ M₀ := by dsimp [M₀]; split_ifs <;> omega
  have hq_lt_2M₀ : q < 2 * M₀ := by dsimp [M₀]; split_ifs <;> omega
  have hsplit_eq : Finset.Icc 1 M =
      Finset.Icc 1 (min M (M₀ - 1)) ∪ Finset.Icc M₀ M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min M (M₀ - 1))) (Finset.Icc M₀ M) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  have hinit : ∑ m ∈ Finset.Icc 1 (min M (M₀ - 1)), Real.expSumCap (N / m) (m * α) ≤
      6 * q * (1 + Real.log q) := by
    by_cases hq1 : q = 1
    · subst hq1
      simp only [M₀, ↓reduceIte, tsub_self, min_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.sum_empty]
      positivity
    · have hq2 : 2 ≤ q := by omega
      have hmin_le : min M (M₀ - 1) ≤ q / 2 := by
        have hM₀_eq : M₀ = q / 2 + 1 := by simp [M₀, hq1]
        omega
      exact sum_Icc_init_expSumCap_le hq2 hmin_le hcop hα
  have hdyadic : ∑ m ∈ Finset.Icc M₀ M, Real.expSumCap (N / m) (m * α) ≤
      (20 * (N / q)) * (1 + Real.log M) + 24 * M * (1 + Real.log q) +
        8 * q * (1 + Real.log M) * (1 + Real.log q) := by
    by_cases hM₀M : M₀ ≤ M
    · set J : ℕ := Nat.log 2 (M / M₀)
      have hdiv_ne0 : M / M₀ ≠ 0 := (Nat.div_pos hM₀M hM₀_pos).ne'
      have hpowJ_le : 2 ^ J * M₀ ≤ M :=
        (Nat.mul_le_mul_right M₀ (Nat.pow_log_le_self 2 hdiv_ne0)).trans (Nat.div_mul_le_self M M₀)
      have hJ_bound : (J + 1 : ℝ) ≤ 2 * (1 + Real.log M) := by
        have hpow_le_M : (2 : ℝ) ^ J ≤ M := by
          exact_mod_cast (Nat.le_mul_of_pos_right (2 ^ J) hM₀_pos).trans hpowJ_le
        have hlog_pow : (J : ℝ) * Real.log 2 ≤ Real.log M := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow_le_M
        nlinarith [Real.log_two_gt_d9]
      have hcov_dyad : Finset.Icc M₀ M ⊆
          (Finset.range (J + 1)).biUnion
            (fun j ↦ Finset.Icc (2 ^ j * M₀) (min M (2 ^ (j + 1) * M₀ - 1))) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_biUnion]
        set j : ℕ := Nat.log 2 (m / M₀)
        refine ⟨j, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_div_right hm.2))), ?_⟩
        rw [Finset.mem_Icc]
        have hm_div_ne0 : m / M₀ ≠ 0 := (Nat.div_pos hm.1 hM₀_pos).ne'
        have hlo : 2 ^ j * M₀ ≤ m :=
          (Nat.mul_le_mul_right M₀ (Nat.pow_log_le_self 2 hm_div_ne0)).trans
            (Nat.div_mul_le_self m M₀)
        have hhi : m < 2 ^ (j + 1) * M₀ := by
          by_contra! hge
          exact not_lt_of_ge ((Nat.le_div_iff_mul_le hM₀_pos).mpr hge)
            (Nat.lt_pow_succ_log_self (by norm_num) (m / M₀))
        exact ⟨hlo, le_min hm.2 (by omega)⟩
      have hblock_j : ∀ j ∈ Finset.range (J + 1),
          ∑ m ∈ Finset.Icc (2 ^ j * M₀) (min M (2 ^ (j + 1) * M₀ - 1)),
              Real.expSumCap (N / m) (m * α) ≤
            6 * (N / q) + (2 * N / M₀) * ((2 : ℝ) ^ j)⁻¹ +
              12 * (M₀ : ℝ) * (1 + Real.log q) * (2 : ℝ) ^ j +
              4 * q * (1 + Real.log q) := by
        intro j hj
        rw [Finset.mem_range] at hj
        set X : ℕ := 2 ^ j * M₀
        have hX_pos : 1 ≤ X := Nat.mul_pos (by positivity) hM₀_pos
        have hX_le_M : X ≤ M :=
          (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hpowJ_le
        have h2X : 2 ^ (j + 1) * M₀ = 2 * X := by dsimp [X]; ring
        set K_j : ℕ := min M (2 * X - 1) - X + 1
        have hKj_pos : 1 ≤ K_j := by omega
        have hKj_R : (K_j : ℝ) ≤ X := by exact_mod_cast (show K_j ≤ X by omega)
        have hIcc_eq : Finset.Icc X (min M (2 ^ (j + 1) * M₀ - 1)) =
            Finset.Icc ((X - 1) + 1) ((X - 1) + K_j) := by rw [h2X]; congr 1 <;> omega
        have hmono_sum :
            ∑ m ∈ Finset.Icc X (min M (2 ^ (j + 1) * M₀ - 1)),
                Real.expSumCap (N / m) (m * α) ≤
              ∑ m ∈ Finset.Icc ((X - 1) + 1) ((X - 1) + K_j),
                Real.expSumCap (N / X) (m * α) := by
          rw [← hIcc_eq]
          refine Finset.sum_le_sum fun m hm ↦ Real.expSumCap_mono_left
            (div_le_div_of_nonneg_left hN0 (Nat.cast_pos.mpr hX_pos)
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)) (m * α)
        have hshift := sum_Icc_shift_expSumCap_const_le hq hKj_pos
          (div_nonneg hN0 (Nat.cast_nonneg X)) hcop hα (X - 1)
        calc ∑ m ∈ Finset.Icc X (min M (2 ^ (j + 1) * M₀ - 1)),
                Real.expSumCap (N / m) (m * α)
            ≤ (3 * (K_j : ℝ) / q + 1) * (2 * (N / X) + 4 * q * (1 + Real.log q)) :=
              hmono_sum.trans hshift
          _ ≤ (3 * (X : ℝ) / q + 1) * (2 * (N / X) + 4 * q * (1 + Real.log q)) := by gcongr
          _ = 6 * (N / q) + (2 * N / M₀) * ((2 : ℝ) ^ j)⁻¹ +
                12 * (M₀ : ℝ) * (1 + Real.log q) * (2 : ℝ) ^ j +
                4 * q * (1 + Real.log q) := by
              rw [show (X : ℝ) = (2 : ℝ) ^ j * M₀ by dsimp [X]; push_cast; rfl]
              have hM₀_ne : (M₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₀_pos).ne'
              have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
              have hpow_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp
              ring
      calc ∑ m ∈ Finset.Icc M₀ M, Real.expSumCap (N / m) (m * α)
          ≤ ∑ m ∈ (Finset.range (J + 1)).biUnion
              (fun j ↦ Finset.Icc (2 ^ j * M₀) (min M (2 ^ (j + 1) * M₀ - 1))),
              Real.expSumCap (N / m) (m * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_dyad
              (fun m _ _ ↦ Real.expSumCap_nonneg (div_nonneg hN0 (Nat.cast_nonneg m)) (m * α))
        _ ≤ ∑ j ∈ Finset.range (J + 1),
              ∑ m ∈ Finset.Icc (2 ^ j * M₀) (min M (2 ^ (j + 1) * M₀ - 1)),
                Real.expSumCap (N / m) (m * α) :=
            sum_biUnion_le_of_nonneg _ _ _
              (fun m ↦ Real.expSumCap_nonneg (div_nonneg hN0 (Nat.cast_nonneg m)) (m * α))
        _ ≤ ∑ j ∈ Finset.range (J + 1),
              (6 * (N / q) + (2 * N / M₀) * ((2 : ℝ) ^ j)⁻¹ +
                12 * (M₀ : ℝ) * (1 + Real.log q) * (2 : ℝ) ^ j +
                4 * q * (1 + Real.log q)) :=
            Finset.sum_le_sum hblock_j
        _ = (J + 1 : ℝ) * (6 * (N / q)) +
              (2 * N / M₀) * (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j)⁻¹) +
              12 * (M₀ : ℝ) * (1 + Real.log q) * (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) +
              (J + 1 : ℝ) * (4 * q * (1 + Real.log q)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
        _ ≤ (20 * (N / q)) * (1 + Real.log M) + 24 * M * (1 + Real.log q) +
              8 * q * (1 + Real.log M) * (1 + Real.log q) := by
            have hNq_nn : 0 ≤ N / q := div_nonneg hN0 hq_pos.le
            have h1 : (J + 1 : ℝ) * (6 * (N / q)) ≤ 12 * (N / q) * (1 + Real.log M) := by
              nlinarith
            have h2 : (2 * N / M₀) * (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j)⁻¹) ≤
                8 * (N / q) * (1 + Real.log M) := by
              have hM₀_posR : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_pos
              have hq_ltR : (q : ℝ) ≤ 2 * M₀ := by exact_mod_cast hq_lt_2M₀.le
              have hdiv_M₀ : 4 * N / M₀ ≤ 8 * (N / q) := by
                rw [show 8 * (N / (q : ℝ)) = (8 * N) / q by ring, div_le_div_iff₀ hM₀_posR hq_pos]
                nlinarith
              calc (2 * N / M₀) * (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j)⁻¹)
                  ≤ (2 * N / M₀) * 2 :=
                    mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_le J) (by positivity)
                _ = 4 * N / M₀ := by ring
                _ ≤ 8 * (N / q) := hdiv_M₀
                _ ≤ 8 * (N / q) * (1 + Real.log M) :=
                    le_mul_of_one_le_right (by positivity) (by linarith)
            have h3 : 12 * (M₀ : ℝ) * (1 + Real.log q) *
                (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) ≤ 24 * M * (1 + Real.log q) := by
              have hpowJ_leR : (2 : ℝ) ^ J * M₀ ≤ M := by exact_mod_cast hpowJ_le
              calc 12 * (M₀ : ℝ) * (1 + Real.log q) *
                      (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j)
                  ≤ 12 * (M₀ : ℝ) * (1 + Real.log q) * (2 * (2 : ℝ) ^ J) :=
                    mul_le_mul_of_nonneg_left (sum_range_two_pow_le J) (by positivity)
                _ = 24 * ((2 : ℝ) ^ J * M₀) * (1 + Real.log q) := by ring
                _ ≤ 24 * M * (1 + Real.log q) := by gcongr
            have h4 : (J + 1 : ℝ) * (4 * q * (1 + Real.log q)) ≤
                8 * q * (1 + Real.log M) * (1 + Real.log q) := by
              have hfac : 0 ≤ 4 * (q : ℝ) * (1 + Real.log q) := by positivity
              have := mul_le_mul_of_nonneg_right hJ_bound hfac
              linarith
            linarith
    · rw [Finset.Icc_eq_empty hM₀M, Finset.sum_empty]
      positivity
  rw [hsplit_eq, Finset.sum_union hdisj]
  have hcomb := add_le_add hinit hdyadic
  refine hcomb.trans ?_
  have hNq_nn : 0 ≤ N / q := div_nonneg hN0 hq_pos.le
  rw [show 20 * N / (q : ℝ) = 20 * (N / q) by ring]
  nlinarith [mul_nonneg hNq_nn hlog_M, mul_nonneg hlog_M hlog_q]

end CircleMethod
