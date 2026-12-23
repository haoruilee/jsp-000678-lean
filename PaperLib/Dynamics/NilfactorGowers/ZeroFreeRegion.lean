module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# Classical Zero-Free Regions and Vertical-Strip Log-Derivative Bounds

This module proves the 3–4–1 and quadratic `1 + χ` logarithmic-derivative inequalities, deduces
the classical de la Vallée Poussin zero-free regions for `riemannZeta` and nonprincipal Dirichlet
`L`-functions (for all non-quadratic characters and all non-real zeros of quadratic characters),
and derives uniform logarithmic-derivative bounds on zero-free vertical strips.

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.threeFourOne_neg_re_logDeriv_nonneg`: the 3–4–1
  inequality for `-Re(L'/L)`.
- `MeasureTheory.PolynomialSiegelWalfisz.one_add_quad_neg_re_logDeriv_nonneg`: the `1 + χ`
  inequality for real `σ > 1` and quadratic `χ`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region`: classical
  zero-free region for `riemannZeta`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region`: classical
  zero-free region for nonprincipal Dirichlet `L`-functions (away from real zeros of quadratic
  characters).
- `MeasureTheory.PolynomialSiegelWalfisz.exists_logDeriv_LFunction_bound_of_zeroFree` and
  `MeasureTheory.PolynomialSiegelWalfisz.exists_logDeriv_riemannZeta₁_bound_of_zeroFree`:
  uniform logarithmic-derivative bounds on zero-free strips.
-/

public section

open Complex ComplexConjugate Finset Filter Metric Real Set Topology

namespace MeasureTheory.PolynomialSiegelWalfisz

/-! ### Part 1: The 3–4–1 and Quadratic `1 + χ` Inequalities -/

section ThreeFourOne

open scoped LSeries.notation

/-- The classical 3–4–1 inequality for logarithmic derivatives of Dirichlet `L`-functions:
for every `σ > 1` and `t : ℝ`,
`0 ≤ 3 * (-Re ζ'/ζ(σ)) + 4 * (-Re L'/L(σ + i t, χ)) + (-Re L'/L(σ + 2 i t, χ²))`. -/
theorem threeFourOne_neg_re_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta σ).re +
      4 * (-logDeriv χ.LFunction ((σ : ℂ) + t * I)).re +
      (-logDeriv (χ ^ 2).LFunction ((σ : ℂ) + (2 * t : ℝ) * I)).re := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h3 : 1 < ((σ : ℂ) + (2 * t : ℝ) * I).re := by simpa using hσ
  have hsζ : -logDeriv riemannZeta σ =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ :=
    neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt h1
  have hsχ : -logDeriv χ.LFunction ((σ : ℂ) + t * I) =
      LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + t * I) := by
    rw [χ.logDeriv_LFunction_eq_neg_LSeries h2, neg_neg]
  have hsχ2 : -logDeriv (χ ^ 2).LFunction ((σ : ℂ) + (2 * t : ℝ) * I) =
      LSeries (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + (2 * t : ℝ) * I) := by
    rw [(χ ^ 2).logDeriv_LFunction_eq_neg_LSeries h3, neg_neg]
  rw [hsζ, hsχ, hsχ2]
  have hs_vM : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt h1
  have hχ_sum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h2
  have hχ2_sum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) h3
  have hsum1 : Summable fun n ↦
      (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ n).re :=
    (Complex.hasSum_re hs_vM.hasSum).summable
  have hsum2 : Summable fun n ↦
      (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + t * I) n).re :=
    (Complex.hasSum_re hχ_sum.hasSum).summable
  have hsum3 : Summable fun n ↦
      (LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
        ((σ : ℂ) + (2 * t : ℝ) * I) n).re :=
    (Complex.hasSum_re hχ2_sum.hasSum).summable
  rw [LSeries, LSeries, LSeries,
    Complex.re_tsum hs_vM, Complex.re_tsum hχ_sum, Complex.re_tsum hχ2_sum,
    ← tsum_mul_left, ← tsum_mul_left,
    ← (hsum1.mul_left 3).tsum_add (hsum2.mul_left 4),
    ← ((hsum1.mul_left 3).add (hsum2.mul_left 4)).tsum_add hsum3]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    let z : ℂ := χ n * (n : ℂ) ^ (-(t * I))
    have hz_norm : ‖z‖ ≤ 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        neg_zero, Real.rpow_zero, mul_one]
      exact χ.norm_le_one n
    have hpow_σ : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    have ht1 : (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ n).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
      rw [LSeries.term_of_ne_zero hn0, hpow_σ, Complex.div_ofReal_re, Complex.ofReal_re]
    have ht2 : (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + t * I) n).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * z.re := by
      rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, Complex.cpow_add _ _ hnc, hpow_σ]
      have heq : χ n * (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((((n : ℝ) ^ σ : ℝ) : ℂ) * (n : ℂ) ^ (t * I)) =
          (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z := by
        dsimp only [z]
        rw [Complex.cpow_neg, Complex.ofReal_div]
        ring
      rw [heq, Complex.re_ofReal_mul]
    have ht3 : (LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt)
          ((σ : ℂ) + (2 * t : ℝ) * I) n).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * (z ^ 2).re := by
      rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, Complex.cpow_add _ _ hnc, hpow_σ]
      have hχ2 : (χ ^ 2) (n : ZMod q) = (χ (n : ZMod q)) ^ 2 :=
        MulChar.pow_apply' χ two_ne_zero (n : ZMod q)
      have hcp2 : (n : ℂ) ^ (-((2 * t : ℝ) * I)) = ((n : ℂ) ^ (-(t * I))) ^ 2 := by
        rw [← Complex.cpow_nat_mul]
        congr 1
        push_cast
        ring
      have heq : (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((((n : ℝ) ^ σ : ℝ) : ℂ) * (n : ℂ) ^ ((2 * t : ℝ) * I)) =
          (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z ^ 2 := by
        dsimp only [z]
        rw [hχ2, mul_pow, ← hcp2, Complex.cpow_neg, Complex.ofReal_div]
        ring
      rw [heq, Complex.re_ofReal_mul]
    rw [ht1, ht2, ht3]
    have hcomb : 3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
        4 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * z.re) +
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * (z ^ 2).re =
        (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
          TauCeti.LSeries.threeFourOneCombination z := by
      rw [TauCeti.LSeries.threeFourOneCombination_def]
      ring
    rw [hcomb]
    exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (TauCeti.LSeries.threeFourOneCombination_nonneg hz_norm)

/-- For a quadratic character `χ` and real `σ > 1`,
`0 ≤ (-Re ζ'/ζ(σ)) + (-Re L'/L(σ, χ))`. -/
theorem one_add_quad_neg_re_logDeriv_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv riemannZeta σ).re + (-logDeriv χ.LFunction σ).re := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hsζ : -logDeriv riemannZeta σ =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ :=
    neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt h1
  have hsχ : -logDeriv χ.LFunction σ = LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) σ := by
    rw [χ.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  rw [hsζ, hsχ]
  have hs_vM : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt h1
  have hχ_sum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h1
  have hsum1 : Summable fun n ↦
      (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ n).re :=
    (Complex.hasSum_re hs_vM.hasSum).summable
  have hsum2 : Summable fun n ↦
      (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) σ n).re :=
    (Complex.hasSum_re hχ_sum.hasSum).summable
  rw [LSeries, LSeries, Complex.re_tsum hs_vM, Complex.re_tsum hχ_sum, ← hsum1.tsum_add hsum2]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow_σ : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, Pi.mul_apply, hpow_σ,
      Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.ofReal_re, Complex.re_mul_ofReal]
    have hχnn : 0 ≤ 1 + (χ n).re := by
      rcases hχ n with h | h | h <;> simp [h]
    have heq : ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ +
        (χ n).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ =
        (1 + (χ n).re) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by ring
    rw [heq]
    exact mul_nonneg hχnn (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))

end ThreeFourOne

/-! ### Part 2: Classical Zero-Free Regions -/

private lemma re_inv_of_re_im (a b : ℝ) :
    (((a : ℂ) + (b : ℂ) * I)⁻¹).re = a / (a ^ 2 + b ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  ring

private lemma log_twenty_le_three : Real.log 20 ≤ 3 := by
  have he := Real.exp_one_gt_d9
  have h3 : (2.718 : ℝ) ^ 3 ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num])

private lemma log_twelve_le_three : Real.log 12 ≤ 3 :=
  (Real.log_le_log (by norm_num) (by norm_num)).trans log_twenty_le_three

private lemma log_ten_le_three : Real.log 10 ≤ 3 :=
  (Real.log_le_log (by norm_num) (by norm_num)).trans log_twenty_le_three

private lemma LFunctionTrivChar₁_one_eq :
    DirichletCharacter.LFunctionTrivChar₁ 1 = riemannZeta₁ := by
  funext z
  by_cases hz : z = 1
  · subst hz; simp [DirichletCharacter.LFunctionTrivChar₁]
  · simp only [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar,
      Function.update_of_ne hz, DirichletCharacter.LFunction_modOne_eq,
      riemannZeta_eq_inv_sub_mul hz]
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

private lemma contradiction_of_quad_linear {α β γ K lg : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hK : 1 ≤ K) (hlg : 1 ≤ lg)
    (hK_big : (β + γ) / α < K)
    (hmain : 0 ≤ -α * (K ^ 2 * lg) + β * lg + γ * K) : False := by
  have h1 : α * K ^ 2 * lg ≤ β * lg + γ * K := by linarith
  have h2diff : (β + γ) * (K * lg) - (β * lg + γ * K) =
      β * lg * (K - 1) + γ * K * (lg - 1) := by ring
  have h2nn : 0 ≤ β * lg * (K - 1) + γ * K * (lg - 1) := by
    have hK1 : 0 ≤ K - 1 := by linarith
    have hlg1 : 0 ≤ lg - 1 := by linarith
    positivity
  have h2 : β * lg + γ * K ≤ (β + γ) * (K * lg) := by linarith
  have hlt : β + γ < α * K := by
    have h := (div_lt_iff₀ hα).mp hK_big
    linarith
  have hpos : 0 < K * lg := by positivity
  have h3 : (β + γ) * (K * lg) < α * K ^ 2 * lg := by
    have := mul_lt_mul_of_pos_right hlt hpos
    linarith
  linarith

private lemma neg_re_logDeriv_riemannZeta_le_of_zero {η t : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall ((1 + η : ℝ) + t * I) (1 / 4) ∧ riemannZeta₁ ρ = 0) :
    (-logDeriv riemannZeta ((1 + η : ℝ) + t * I)).re ≤
      (((η : ℂ) + (t : ℂ) * I)⁻¹).re +
        200 * Real.log (6 * (|t| + 4) / η) -
        ∑ ρ ∈ T, ((((1 + η : ℝ) + t * I) - ρ)⁻¹).re := by
  let s₀ : ℂ := (1 + η : ℝ) + t * I
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
  have hs₀_ζne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀_gt1
  have hζ₁_s₀_ne : riemannZeta₁ s₀ ≠ 0 := by
    intro h0
    have := riemannZeta_eq_inv_sub_mul hs₀_ne1
    rw [h0, mul_zero] at this
    exact hs₀_ζne this
  have hsub1 : s₀ - 1 = (η : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [s₀]
  have hnorm_s₀_sub1 : η ≤ ‖s₀ - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s₀ - 1)
    have hre : (s₀ - 1).re = η := by rw [hsub1]; simp
    rw [hre] at h1
    exact (le_abs_self η).trans h1
  have hinv_s₀ : ‖(riemannZeta₁ s₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    have heq : (riemannZeta₁ s₀)⁻¹ = (s₀ - 1)⁻¹ * (riemannZeta s₀)⁻¹ := by
      have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
      have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul]
      rw [h1, mul_inv]
    rw [heq, norm_mul, norm_inv]
    have h1 : ‖s₀ - 1‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη0 hnorm_s₀_sub1
    have h2 : ‖(riemannZeta s₀)⁻¹‖ ≤ 2 / η := by
      have hbd := norm_inv_riemannZeta_le hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at hbd
      have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
      calc
        ‖(riemannZeta s₀)⁻¹‖ ≤ η⁻¹ + 2 := hbd
        _ ≤ η⁻¹ + η⁻¹ := by linarith
        _ = 2 / η := by ring
    calc
      ‖s₀ - 1‖⁻¹ * ‖(riemannZeta s₀)⁻¹‖ ≤ η⁻¹ * (2 / η) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 / η ^ 2 := by ring
  let M : ℝ := 2 * Real.log (6 * (|t| + 4) / η)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have hgt1 : 1 < 6 * (|t| + 4) / η := by rw [one_lt_div hη0]; linarith [abs_nonneg t]
    exact mul_pos two_pos (Real.log_pos hgt1)
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ s₀‖ := by
    intro z hz
    have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).1]
    have hz_re_hi : z.re ≤ 2 := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).2]
    have hz_im : |z.im| ≤ |t| + 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_im, hs₀_im] at this
      linarith [abs_sub_abs_le_abs_sub z.im t]
    have hzn : ‖z‖ ≤ |t| + 3 := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 2 + (|t| + 1 / 2) := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ |t| + 3 := by linarith
    have hz1n : ‖z - 1‖ ≤ |t| + 2 := by
      calc
        ‖z - 1‖ ≤ |z.re - 1| + |z.im| := by
          simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (z - 1)
        _ ≤ 1 + (|t| + 1 / 2) := by
          have : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        _ ≤ |t| + 2 := by linarith
    have hζ1_le : ‖riemannZeta₁ z‖ ≤ 18 * (|t| + 4) ^ 2 := by
      have h0 := norm_riemannZeta₁_le (by linarith : 0 < z.re)
      have hdiv : ‖z‖ / z.re ≤ 2 * (|t| + 3) := by
        rw [div_le_iff₀ (by linarith : 0 < z.re)]
        nlinarith [abs_nonneg t]
      have h1 : 1 + ‖z‖ / z.re ≤ 2 * |t| + 7 := by linarith
      have h2 : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (|t| + 2) * (2 * |t| + 7) :=
        mul_le_mul hz1n h1 (by positivity) (by positivity)
      nlinarith [abs_nonneg t]
    have hM_exp : Real.exp M = (6 * (|t| + 4) / η) ^ 2 := by
      dsimp only [M]
      rw [show (2 : ℝ) * Real.log (6 * (|t| + 4) / η) =
          ((2 : ℕ) : ℝ) * Real.log (6 * (|t| + 4) / η) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hM_exp]
    have hpos_s₀ : 0 < ‖riemannZeta₁ s₀‖ := norm_pos_iff.mpr hζ₁_s₀_ne
    rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
    calc
      ‖riemannZeta₁ z‖ * ‖(riemannZeta₁ s₀)⁻¹‖
        ≤ (18 * (|t| + 4) ^ 2) * (2 / η ^ 2) :=
          mul_le_mul hζ1_le hinv_s₀ (norm_nonneg _) (by positivity)
      _ = (6 * (|t| + 4) / η) ^ 2 := by ring
  have hre_zeros : ∀ ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2), riemannZeta₁ ρ = 0 → ρ.re ≤ s₀.re := by
    intro ρ _ hρ0
    by_contra hgt
    push Not at hgt
    have h1lt : 1 < ρ.re := hs₀_gt1.trans hgt
    have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1lt
    have := riemannZeta_eq_inv_sub_mul hne1
    rw [hρ0, mul_zero] at this
    exact riemannZeta_ne_zero_of_one_lt_re h1lt this
  have hT' : ∀ ρ ∈ T, ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2) ∧ riemannZeta₁ ρ = 0 := by
    intro ρ hρ
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    exact hT ρ hρ
  have hlandau := neg_re_logDeriv_le_sub_sum_of_re_le (R := 1 / 2) (by norm_num) hM_pos
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _))
    hζ₁_s₀_ne hbd hre_zeros T hT'
  have hld_rel : -logDeriv riemannZeta s₀ = (s₀ - 1)⁻¹ - logDeriv riemannZeta₁ s₀ := by
    have h1 := TauCeti.logDeriv_riemannZeta_add_inv_sub_one hs₀_ne1 hs₀_ζne
    rw [LFunctionTrivChar₁_one_eq] at h1
    linear_combination -h1
  rw [hld_rel, Complex.sub_re, hsub1]
  have h50 : 50 * M / (1 / 2) = 200 * Real.log (6 * (|t| + 4) / η) := by
    dsimp only [M]; ring
  rw [h50] at hlandau
  linarith

private lemma neg_re_logDeriv_LFunction_le_of_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η t : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall ((1 + η : ℝ) + t * I) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) + t * I)).re ≤
      100 * Real.log (4 * (q : ℝ) * (|t| + 3) / η) -
        ∑ ρ ∈ T, ((((1 + η : ℝ) + t * I) - ρ)⁻¹).re := by
  let s₀ : ℂ := (1 + η : ℝ) + t * I
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
    have hbd := norm_inv_LFunction_le χ hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd
    have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
    calc
      ‖(χ.LFunction s₀)⁻¹‖ ≤ η⁻¹ + 2 := hbd
      _ ≤ η⁻¹ + η⁻¹ := by linarith
      _ = 2 / η := by ring
  let M : ℝ := Real.log (4 * (q : ℝ) * (|t| + 3) / η)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hgt1 : 1 < 4 * (q : ℝ) * (|t| + 3) / η := by
      rw [one_lt_div hη0]; nlinarith [abs_nonneg t]
    exact Real.log_pos hgt1
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro z hz
    have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).1]
    have hz_re_hi : z.re ≤ 2 := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this
      linarith [(abs_le.mp this).2]
    have hz_im : |z.im| ≤ |t| + 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_im, hs₀_im] at this
      linarith [abs_sub_abs_le_abs_sub z.im t]
    have hzn : ‖z‖ ≤ |t| + 3 := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 2 + (|t| + 1 / 2) := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ |t| + 3 := by linarith
    have hL_le : ‖χ.LFunction z‖ ≤ 2 * (q : ℝ) * (|t| + 3) := by
      have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < z.re)
      refine h1.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < z.re)]
      have hqzn : (q : ℝ) * ‖z‖ ≤ (q : ℝ) * (|t| + 3) :=
        mul_le_mul_of_nonneg_left hzn hq_pos.le
      have hmul : (q : ℝ) * (|t| + 3) ≤ 2 * (q : ℝ) * (|t| + 3) * z.re := by
        have hnn : 0 ≤ (q : ℝ) * (|t| + 3) := by positivity
        nlinarith
      linarith
    have hM_exp : Real.exp M = 4 * (q : ℝ) * (|t| + 3) / η := Real.exp_log (by positivity)
    rw [hM_exp]
    have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
    rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
    calc
      ‖χ.LFunction z‖ * ‖(χ.LFunction s₀)⁻¹‖
        ≤ (2 * (q : ℝ) * (|t| + 3)) * (2 / η) :=
          mul_le_mul hL_le hinv_s₀ (norm_nonneg _) (by positivity)
      _ = 4 * (q : ℝ) * (|t| + 3) / η := by ring
  have hre_zeros : ∀ ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2), χ.LFunction ρ = 0 → ρ.re ≤ s₀.re := by
    intro ρ _ hρ0
    by_contra hgt
    push Not at hgt
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (hs₀_gt1.trans hgt).le hρ0
  have hT' : ∀ ρ ∈ T, ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2) ∧ χ.LFunction ρ = 0 := by
    intro ρ hρ
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    exact hT ρ hρ
  have hlandau := neg_re_logDeriv_le_sub_sum_of_re_le (R := 1 / 2) (by norm_num) hM_pos
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (subset_univ _))
    hs₀_ne hbd hre_zeros T hT'
  have h50 : 50 * M / (1 / 2) = 100 * Real.log (4 * (q : ℝ) * (|t| + 3) / η) := by
    dsimp only [M]; ring
  rw [h50] at hlandau
  simpa [s₀] using hlandau

private lemma log_ratio_le_three_lg_add_two_K {a B K : ℝ}
    (ha0 : 0 < a) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hale : a ≤ 12 * B) :
    Real.log (a / (1 / (K ^ 2 * (Real.log B + 2)))) ≤ 3 * (Real.log B + 2) + 2 * K := by
  let lg : ℝ := Real.log B + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log B := Real.log_nonneg hB
    dsimp only [lg]; linarith
  have hlg_log : Real.log lg ≤ lg := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hK_log : Real.log (K ^ 2) ≤ 2 * K := by
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < K)]
  have hle : a / (1 / (K ^ 2 * lg)) ≤ ((12 * B) * K ^ 2) * lg := by
    rw [div_div_eq_mul_div, div_one]
    have hmul : a * (K ^ 2 * lg) ≤ (12 * B) * (K ^ 2 * lg) :=
      mul_le_mul_of_nonneg_right hale (by positivity)
    linarith
  calc
    Real.log (a / (1 / (K ^ 2 * lg)))
      ≤ Real.log (((12 * B) * K ^ 2) * lg) := Real.log_le_log (by positivity) hle
    _ = Real.log 12 + Real.log B + Real.log (K ^ 2) + Real.log lg := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    _ ≤ 3 + (lg - 2) + 2 * K + lg := by linarith [log_twelve_le_three]
    _ ≤ 3 * lg + 2 * K := by linarith

/-- **Classical de la Vallée Poussin zero-free region for `riemannZeta`.** -/
theorem exists_riemannZeta_zeroFree_region :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp riemannZeta₁_ne_zero_of_near_one
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let M₀ : ℝ := max Cζ 0
  let K : ℝ := max (max (100000 + 20 * M₀) (8 / r₀)) 16
  have hK_ge16 : 16 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  let c : ℝ := 1 / (10 * K ^ 2)
  refine ⟨c, by positivity, fun s hs hζ0 ↦ ?_⟩
  by_cases hre1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hre1 hζ0
  push Not at hre1
  let lg : ℝ := Real.log (|s.im| + 3) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    dsimp only [lg]; linarith
  let η : ℝ := 1 / (K ^ 2 * lg)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 16 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1sub_le : 1 - s.re ≤ η / 10 := by
    have : c / lg = η / 10 := by dsimp only [c, η]; field_simp
    linarith
  have hne1 : s ≠ 1 := fun h ↦ by simp [h] at hre1
  have hζ1_0 : riemannZeta₁ s = 0 := by
    have h := riemannZeta_eq_inv_sub_mul hne1
    rw [hζ0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
  by_cases hsmall : |s.im| ≤ 4 * η
  · refine hr₀ (y := s) ?_ hζ1_0
    rw [dist_eq_norm]
    have h8r : 8 / r₀ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    have hη_r : 5 * η < r₀ := by
      have h1 : 1 / K ≤ r₀ / 8 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num)]
        have := (div_le_iff₀ hr₀_pos).mp h8r
        linarith
      have h2 : η ≤ 1 / K := by
        dsimp only [η]
        rw [div_le_div_iff₀ (by positivity) hK_pos]
        nlinarith
      linarith
    calc
      ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (s - 1)
      _ = (1 - s.re) + |s.im| := by rw [abs_of_neg (by linarith)]; ring
      _ ≤ η / 10 + 4 * η := by linarith
      _ < r₀ := by linarith
  push Not at hsmall
  have h341 := threeFourOne_neg_re_logDeriv_nonneg (1 : DirichletCharacter ℂ 1)
    (by linarith : 1 < 1 + η) s.im
  simp only [one_pow, DirichletCharacter.LFunction_modOne_eq] at h341
  have hterm1 : (-logDeriv riemannZeta (1 + η : ℝ)).re ≤ η⁻¹ + M₀ := by
    have hbd := hCζ η hη_pos (by linarith)
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hcast : ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) := by push_cast; ring
    rw [hcast]
    linarith [le_abs_self ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹), le_max_left Cζ 0]
  have hs_ball : s ∈ closedBall ((1 + η : ℝ) + s.im * I) (1 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : s - ((1 + η : ℝ) + s.im * I) = (((s.re - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hterm2 := neg_re_logDeriv_riemannZeta_le_of_zero hη_pos hη_le {s}
    (fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; exact ⟨hs_ball, hζ1_0⟩)
  simp only [Finset.sum_singleton] at hterm2
  have hterm3 := neg_re_logDeriv_riemannZeta_le_of_zero (t := 2 * s.im) hη_pos hη_le ∅ (by simp)
  simp only [Finset.sum_empty, sub_zero] at hterm3
  have hsq : 16 * η ^ 2 ≤ s.im ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg s.im]) hsmall.le
    rw [sq_abs] at this
    nlinarith
  have hpole1 : (((η : ℂ) + (s.im : ℂ) * I)⁻¹).re ≤ 1 / (17 * η) := by
    rw [re_inv_of_re_im, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpole2 : (((η : ℂ) + ((2 * s.im : ℝ) : ℂ) * I)⁻¹).re ≤ 1 / (65 * η) := by
    rw [re_inv_of_re_im, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hzero_pole : ((((1 + η : ℝ) + s.im * I) - s)⁻¹).re = (η + (1 - s.re))⁻¹ := by
    have heq : ((1 + η : ℝ) + s.im * I) - s = (((η + (1 - s.re) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp; ring
    rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hzero_pole] at hterm2
  have hzero_ge : 40 / (11 * η) ≤ 4 * (η + (1 - s.re))⁻¹ := by
    have hpos : 0 < η + (1 - s.re) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ hpos).mpr (by linarith : (10 / 11 : ℝ) * (η + (1 - s.re)) ≤ η)
    have : 40 / 11 ≤ 4 * (η / (η + (1 - s.re))) := by linarith
    calc
      40 ≤ 4 * (η / (η + (1 - s.re))) * 11 := by linarith
      _ = 4 * (η + (1 - s.re))⁻¹ * (11 * η) := by ring
  have hlog1 : Real.log (6 * (|s.im| + 4) / η) ≤ 3 * lg + 2 * K :=
    log_ratio_le_three_lg_add_two_K (by positivity) (by linarith [abs_nonneg s.im])
      (by linarith) (by linarith [abs_nonneg s.im])
  have hlog2 : Real.log (6 * (|2 * s.im| + 4) / η) ≤ 3 * lg + 2 * K := by
    refine log_ratio_le_three_lg_add_two_K (by positivity) (by linarith [abs_nonneg s.im])
      (by linarith) ?_
    rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_nonneg s.im]
  have hinv_eq : η⁻¹ = K ^ 2 * lg := by dsimp only [η]; simp
  have hmain : 0 ≤ -(1 / 3 : ℝ) * (K ^ 2 * lg) + (3000 + 3 * M₀) * lg + 2000 * K := by
    have hcomb : 0 ≤ 3 * (η⁻¹ + M₀) +
        4 * (1 / (17 * η) + 200 * (3 * lg + 2 * K) - (η + (1 - s.re))⁻¹) +
        (1 / (65 * η) + 200 * (3 * lg + 2 * K)) := by
      linarith [h341, hterm1, hterm2, hterm3, hpole1, hpole2, hlog1, hlog2]
    have h4eq : 4 * (1 / (17 * η)) = 4 / (17 * η) := by ring
    have h4 : 4 * (1 / (17 * η) + 200 * (3 * lg + 2 * K) - (η + (1 - s.re))⁻¹) ≤
        4 / (17 * η) + 800 * (3 * lg + 2 * K) - 40 / (11 * η) := by
      linarith only [hzero_ge, h4eq]
    have hring : 3 * (η⁻¹ + M₀) + (4 / (17 * η) + 800 * (3 * lg + 2 * K) - 40 / (11 * η)) +
        (1 / (65 * η) + 200 * (3 * lg + 2 * K)) =
        (3 + 4 / 17 + 1 / 65 - 40 / 11) * η⁻¹ + 3 * M₀ + 3000 * lg + 2000 * K := by
      field_simp; ring
    have hcoeff : (3 + 4 / 17 + 1 / 65 - 40 / 11 : ℝ) ≤ -(1 / 3 : ℝ) := by norm_num
    have hterm_le : (3 + 4 / 17 + 1 / 65 - 40 / 11) * η⁻¹ ≤ -(1 / 3 : ℝ) * η⁻¹ :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hM0_le : 3 * M₀ ≤ 3 * M₀ * lg :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) (le_max_right _ _)) (by linarith)
    rw [← hinv_eq]
    linarith only [hcomb, h4, hring, hterm_le, hM0_le]
  have hK_big : (3000 + 3 * M₀ + 2000) / (1 / 3 : ℝ) < K := by
    have h1 : 100000 + 20 * M₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM0_nn : 0 ≤ M₀ := le_max_right _ _
    linarith
  exact contradiction_of_quad_linear (by norm_num) (by positivity) (by norm_num)
    (by linarith) (by linarith) hK_big hmain

private lemma LFunction_zeroFree_quad_small_contra {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hquad : χ.IsQuadratic)
    {s : ℂ} (hL0 : χ.LFunction s = 0) (hre1 : s.re < 1) (him_ne : s.im ≠ 0)
    {M₀ K : ℝ} (hM0_nn : 0 ≤ M₀) (hK_ge64 : 64 ≤ K) (hK_big0 : 100000 + 20 * M₀ ≤ K)
    (hζ_term : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (-logDeriv riemannZeta (1 + u : ℝ)).re ≤ u⁻¹ + M₀)
    {η : ℝ} (hη_def : η = 1 / (K ^ 2 * (Real.log ((q : ℝ) * (|s.im| + 3)) + 2)))
    (h1sub_le : 1 - s.re ≤ η / 10) (him_lt : |s.im| < 2 * η) : False := by
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hB_ge1 : 1 ≤ (q : ℝ) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
  let lg : ℝ := Real.log ((q : ℝ) * (|s.im| + 3)) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log ((q : ℝ) * (|s.im| + 3)) := Real.log_nonneg hB_ge1
    dsimp only [lg]; linarith
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have h4η_le : 4 * η ≤ 1 / 16 := by
    rw [hη_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinv_eq : η⁻¹ = K ^ 2 * lg := by rw [hη_def]; simp [lg]
  have hconj_ne : conj s ≠ s := fun h ↦ him_ne (Complex.conj_eq_iff_im.mp h)
  have hconj_0 : χ.LFunction (conj s) = 0 :=
    (DirichletCharacter.LFunction_conj_eq_zero_iff_of_isQuadratic hquad s).mpr hL0
  have hpair_pos := one_add_quad_neg_re_logDeriv_nonneg hquad (by linarith : 1 < 1 + 4 * η)
  have hζ1 := hζ_term (4 * η) (by positivity) (by linarith)
  have hs_ball : s ∈ closedBall (((1 + 4 * η : ℝ) : ℂ) + (0 : ℝ) * I) (1 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    simp only [ofReal_zero, zero_mul, add_zero]
    calc
      ‖s - ((1 + 4 * η : ℝ) : ℂ)‖ ≤ |s.re - (1 + 4 * η)| + |s.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using
          Complex.norm_le_abs_re_add_abs_im (s - ((1 + 4 * η : ℝ) : ℂ))
      _ = (4 * η + (1 - s.re)) + |s.im| := by rw [abs_of_neg (by linarith)]; ring
      _ ≤ 1 / 4 := by linarith
  have hcs_ball : conj s ∈ closedBall (((1 + 4 * η : ℝ) : ℂ) + (0 : ℝ) * I) (1 / 4) := by
    rw [mem_closedBall, dist_eq_norm] at hs_ball ⊢
    simp only [ofReal_zero, zero_mul, add_zero] at hs_ball ⊢
    have heq : conj s - ((1 + 4 * η : ℝ) : ℂ) = conj (s - ((1 + 4 * η : ℝ) : ℂ)) := by
      rw [map_sub, Complex.conj_ofReal]
    rwa [heq, Complex.norm_conj]
  have hLbd := neg_re_logDeriv_LFunction_le_of_zero hχ (η := 4 * η) (t := 0)
    (by positivity) h4η_le {s, conj s} (fun ρ hρ ↦ by
      rcases Finset.mem_insert.mp hρ with rfl | hρ'
      · exact ⟨hs_ball, hL0⟩
      · rw [Finset.mem_singleton.mp hρ']; exact ⟨hcs_ball, hconj_0⟩)
  simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_pair hconj_ne.symm] at hLbd
  have hre1_eq : ((((1 + 4 * η : ℝ) : ℂ) - s)⁻¹).re =
      (4 * η + (1 - s.re)) / ((4 * η + (1 - s.re)) ^ 2 + s.im ^ 2) := by
    have heq : ((1 + 4 * η : ℝ) : ℂ) - s =
        ((4 * η + (1 - s.re) : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp; ring
    rw [heq, re_inv_of_re_im, neg_sq]
  have hre2_eq : ((((1 + 4 * η : ℝ) : ℂ) - conj s)⁻¹).re =
      (4 * η + (1 - s.re)) / ((4 * η + (1 - s.re)) ^ 2 + s.im ^ 2) := by
    have heq : ((1 + 4 * η : ℝ) : ℂ) - conj s =
        ((4 * η + (1 - s.re) : ℝ) : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp; ring
    rw [heq, re_inv_of_re_im]
  rw [hre1_eq, hre2_eq] at hLbd
  have hpoles_ge : 8 / (21 * η) ≤
      2 * ((4 * η + (1 - s.re)) / ((4 * η + (1 - s.re)) ^ 2 + s.im ^ 2)) := by
    have him_sq : s.im ^ 2 ≤ 4 * η ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg s.im]) him_lt.le
      rw [sq_abs] at this
      nlinarith
    have hden_le : (4 * η + (1 - s.re)) ^ 2 + s.im ^ 2 ≤ 21 * η ^ 2 := by nlinarith
    have hden_pos : 0 < (4 * η + (1 - s.re)) ^ 2 + s.im ^ 2 := by positivity
    calc
      8 / (21 * η) = 2 * ((4 * η) / (21 * η ^ 2)) := by field_simp; ring
      _ ≤ 2 * ((4 * η + (1 - s.re)) / ((4 * η + (1 - s.re)) ^ 2 + s.im ^ 2)) := by gcongr; linarith
  have hlog4 : Real.log (4 * (q : ℝ) * (|(0 : ℝ)| + 3) / (4 * η)) ≤ 3 * lg + 2 * K := by
    have hsimpl : 4 * (q : ℝ) * (|(0 : ℝ)| + 3) / (4 * η) = (3 * (q : ℝ)) / η := by
      simp; ring
    rw [hsimpl, hη_def]
    exact log_ratio_le_three_lg_add_two_K (by positivity) hB_ge1 (by linarith)
      (by nlinarith [abs_nonneg s.im])
  have hmain : 0 ≤ -(1 / 10 : ℝ) * (K ^ 2 * lg) + (300 + M₀) * lg + 200 * K := by
    have h1 : (4 * η)⁻¹ = 1 / 4 * η⁻¹ := by ring
    have h2 : 8 / (21 * η) = 8 / 21 * η⁻¹ := by ring
    have hcoeff : (1 / 4 - 8 / 21 : ℝ) ≤ -(1 / 10 : ℝ) := by norm_num
    have hterm_le : (1 / 4 - 8 / 21) * η⁻¹ ≤ -(1 / 10 : ℝ) * η⁻¹ :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hM0_le : M₀ ≤ M₀ * lg := le_mul_of_one_le_right hM0_nn (by linarith)
    rw [← hinv_eq]
    linarith only [hpair_pos, hζ1, hLbd, hpoles_ge, hlog4, h1, h2, hterm_le, hM0_le]
  have hK_big : (300 + M₀ + 200) / (1 / 10 : ℝ) < K := by linarith
  exact contradiction_of_quad_linear (by norm_num) (by positivity) (by norm_num)
    (by linarith) (by linarith) hK_big hmain

private lemma LFunction_zeroFree_threeFourOne_contra {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hL0 : χ.LFunction s = 0) (hre1 : s.re < 1)
    {M₀ K : ℝ} (hM0_nn : 0 ≤ M₀) (hK_ge64 : 64 ≤ K) (hK_big0 : 100000 + 20 * M₀ ≤ K)
    (hζ_term : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (-logDeriv riemannZeta (1 + u : ℝ)).re ≤ u⁻¹ + M₀)
    {η : ℝ} (hη_def : η = 1 / (K ^ 2 * (Real.log ((q : ℝ) * (|s.im| + 3)) + 2)))
    (h1sub_le : 1 - s.re ≤ η / 10)
    (hnot_qs : ¬ (χ.IsQuadratic ∧ |s.im| < 2 * η)) : False := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hB_ge1 : 1 ≤ (q : ℝ) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
  let lg : ℝ := Real.log ((q : ℝ) * (|s.im| + 3)) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 0 ≤ Real.log ((q : ℝ) * (|s.im| + 3)) := Real.log_nonneg hB_ge1
    dsimp only [lg]; linarith
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hη_le : η ≤ 1 / 16 := by
    rw [hη_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinv_eq : η⁻¹ = K ^ 2 * lg := by rw [hη_def]; simp [lg]
  have h341 := threeFourOne_neg_re_logDeriv_nonneg χ (by linarith : 1 < 1 + η) s.im
  have hζ1 := hζ_term η hη_pos (by linarith)
  have hs_ball : s ∈ closedBall ((1 + η : ℝ) + s.im * I) (1 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : s - ((1 + η : ℝ) + s.im * I) = (((s.re - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hL2 := neg_re_logDeriv_LFunction_le_of_zero hχ hη_pos hη_le {s}
    (fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; exact ⟨hs_ball, hL0⟩)
  simp only [Finset.sum_singleton] at hL2
  have hzero_pole : ((((1 + η : ℝ) + s.im * I) - s)⁻¹).re = (η + (1 - s.re))⁻¹ := by
    have heq : ((1 + η : ℝ) + s.im * I) - s = (((η + (1 - s.re) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp; ring
    rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hzero_pole] at hL2
  have hzero_ge : 40 / (11 * η) ≤ 4 * (η + (1 - s.re))⁻¹ := by
    have hpos : 0 < η + (1 - s.re) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ hpos).mpr (by linarith : (10 / 11 : ℝ) * (η + (1 - s.re)) ≤ η)
    have : 40 / 11 ≤ 4 * (η / (η + (1 - s.re))) := by linarith
    calc
      40 ≤ 4 * (η / (η + (1 - s.re))) * 11 := by linarith
      _ = 4 * (η + (1 - s.re))⁻¹ * (11 * η) := by ring
  have hlog2 : Real.log (4 * (q : ℝ) * (|s.im| + 3) / η) ≤ 3 * lg + 2 * K := by
    rw [hη_def]
    exact log_ratio_le_three_lg_add_two_K (by positivity) hB_ge1 (by linarith)
      (by nlinarith [abs_nonneg s.im])
  have hL3 : (-logDeriv (χ ^ 2).LFunction ((1 + η : ℝ) + (2 * s.im : ℝ) * I)).re ≤
      1 / (17 * η) + 200 * (3 * lg + 2 * K) + lg := by
    by_cases hsq : χ ^ 2 = 1
    · have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
      have him_ge : 2 * η ≤ |s.im| := not_lt.mp fun hlt ↦ hnot_qs ⟨hquad, hlt⟩
      rw [hsq]
      have hdiff := (Complex.abs_re_le_norm _).trans
        (norm_logDeriv_trivChar_sub_riemannZeta_le (q := q)
          (s := ((1 + η : ℝ) + (2 * s.im : ℝ) * I)) (by simpa using hη_pos))
      have hζ2 := neg_re_logDeriv_riemannZeta_le_of_zero (t := 2 * s.im) hη_pos hη_le ∅ (by simp)
      simp only [Finset.sum_empty, sub_zero] at hζ2
      have hpole : (((η : ℂ) + ((2 * s.im : ℝ) : ℂ) * I)⁻¹).re ≤ 1 / (17 * η) := by
        rw [re_inv_of_re_im, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq' : 4 * η ^ 2 ≤ s.im ^ 2 := by
          have h1 := sq_le_sq' (by linarith only [abs_nonneg s.im, hη_pos, him_ge]) him_ge
          rw [sq_abs] at h1
          nlinarith only [h1]
        nlinarith only [hsq', hη_pos]
      have hlog3 : Real.log (6 * (|2 * s.im| + 4) / η) ≤ 3 * lg + 2 * K := by
        rw [hη_def]
        refine log_ratio_le_three_lg_add_two_K (by positivity) hB_ge1
          (by linarith only [hK_ge64]) ?_
        rw [abs_mul, abs_of_pos two_pos]
        nlinarith only [h1q, abs_nonneg s.im]
      have hlogq : Real.log q ≤ lg := by
        dsimp only [lg]
        have hle : (q : ℝ) ≤ (q : ℝ) * (|s.im| + 3) :=
          le_mul_of_one_le_right hq_pos.le (by linarith only [abs_nonneg s.im])
        linarith only [Real.log_le_log hq_pos hle]
      rw [Complex.sub_re] at hdiff
      have hre_triv : (-logDeriv (1 : DirichletCharacter ℂ q).LFunction
          ((1 + η : ℝ) + (2 * s.im : ℝ) * I)).re ≤
          (-logDeriv riemannZeta ((1 + η : ℝ) + (2 * s.im : ℝ) * I)).re + Real.log q := by
        simp only [Complex.neg_re]
        linarith only [(abs_le.mp hdiff).1]
      linarith only [hre_triv, hζ2, hpole, hlog3, hlogq]
    · have h3 := neg_re_logDeriv_LFunction_le_of_zero hsq (t := 2 * s.im) hη_pos hη_le ∅ (by simp)
      simp only [Finset.sum_empty, sub_zero] at h3
      have hlog3 : Real.log (4 * (q : ℝ) * (|2 * s.im| + 3) / η) ≤ 3 * lg + 2 * K := by
        rw [hη_def]
        refine log_ratio_le_three_lg_add_two_K (by positivity) hB_ge1
          (by linarith only [hK_ge64]) ?_
        rw [abs_mul, abs_of_pos two_pos]
        nlinarith only [h1q, abs_nonneg s.im]
      have h17_nn : 0 ≤ 1 / (17 * η) := by positivity
      linarith only [h3, hlog3, h17_nn, hlg_ge2, hK_ge64]
  have hmain : 0 ≤ -(1 / 2 : ℝ) * (K ^ 2 * lg) + (1801 + 3 * M₀) * lg + 1200 * K := by
    have hring : 3 * (η⁻¹ + M₀) +
        (400 * (3 * lg + 2 * K) - 40 / (11 * η)) +
        (1 / (17 * η) + 200 * (3 * lg + 2 * K) + lg) =
        (3 + 1 / 17 - 40 / 11) * η⁻¹ + 3 * M₀ + 1801 * lg + 1200 * K := by
      field_simp; ring
    have hcoeff : (3 + 1 / 17 - 40 / 11 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
    have hterm_le : (3 + 1 / 17 - 40 / 11) * η⁻¹ ≤ -(1 / 2 : ℝ) * η⁻¹ :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hM0_le : 3 * M₀ ≤ 3 * M₀ * lg :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hlg_ge2])
    rw [← hinv_eq]
    linarith only [h341, hζ1, hL2, hzero_ge, hlog2, hL3, hring, hterm_le, hM0_le]
  have hK_big : (1801 + 3 * M₀ + 1200) / (1 / 2 : ℝ) < K := by linarith only [hK_big0, hM0_nn]
  exact contradiction_of_quad_linear (by norm_num) (by positivity) (by norm_num)
    (by linarith only [hK_ge64]) (by linarith only [hlg_ge2]) hK_big hmain

/-- **Classical de la Vallée Poussin zero-free region for Dirichlet `L`-functions.**
Excludes all zeros of non-quadratic characters and all non-real zeros of quadratic characters
in `Re s ≥ 1 - c / (log (q * (|Im s| + 3)) + 2)`. -/
theorem exists_LFunction_zeroFree_region :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - c / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
        (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0 := by
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let M₀ : ℝ := max Cζ 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  let K : ℝ := max (100000 + 20 * M₀) 64
  have hK_ge64 : 64 ≤ K := le_max_right _ _
  have hK_big0 : 100000 + 20 * M₀ ≤ K := le_max_left _ _
  let c : ℝ := 1 / (10 * K ^ 2)
  refine ⟨c, by positivity, fun q _ χ hχ s hs hcond hL0 ↦ ?_⟩
  by_cases hre1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hre1 hL0
  push Not at hre1
  let lg : ℝ := Real.log ((q : ℝ) * (|s.im| + 3)) + 2
  let η : ℝ := 1 / (K ^ 2 * lg)
  have h1sub_le : 1 - s.re ≤ η / 10 := by
    have : c / lg = η / 10 := by dsimp only [c, η]; field_simp
    linarith
  have hζ_term : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (-logDeriv riemannZeta (1 + u : ℝ)).re ≤ u⁻¹ + M₀ := by
    intro u hu0 hu1
    have hbd := hCζ u hu0 hu1
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hcast : ((1 + u : ℝ) : ℂ) = 1 + (u : ℂ) := by push_cast; ring
    rw [hcast]
    linarith [le_abs_self ((-logDeriv riemannZeta (1 + (u : ℂ))).re - u⁻¹), le_max_left Cζ 0]
  by_cases hquad_small : χ.IsQuadratic ∧ |s.im| < 2 * η
  · exact LFunction_zeroFree_quad_small_contra hχ hquad_small.1 hL0 hre1
      (hcond.resolve_left (not_not.mpr hquad_small.1)) hM0_nn hK_ge64 hK_big0 hζ_term rfl
      h1sub_le hquad_small.2
  · exact LFunction_zeroFree_threeFourOne_contra hχ hL0 hre1 hM0_nn hK_ge64 hK_big0 hζ_term rfl
      h1sub_le hquad_small

/-! ### Part 3: Log-Derivative Bounds on Zero-Free Strips -/

/-- **Logarithmic derivative bound on a zero-free strip for nonprincipal `L(s, χ)`.**
If `χ.LFunction` has no zeros on `1 - 3 * r ≤ Re w, |Im w| ≤ T + 1` (`0 < r ≤ 1 / 20`, `1 ≤ T`),
then `‖logDeriv χ.LFunction z‖ ≤ C * (log (q * (T + 4) / r) + 1) / r` on
`1 - r ≤ Re z ≤ 2, |Im z| ≤ T`. -/
theorem exists_logDeriv_LFunction_bound_of_zeroFree :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
          ‖logDeriv χ.LFunction z‖ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_logDeriv_LFunction_le_inv_add
  let C : ℝ := max 30 (4 + C₁)
  refine ⟨C, by positivity, fun q _ χ hχ r T hr0 hr20 hT hzf z hz_lo hz_hi hz_im ↦ ?_⟩
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (T + 4) / r) :=
    Real.log_nonneg (by rw [one_le_div hr0]; nlinarith)
  by_cases hright : 1 + r / 4 ≤ z.re
  · have hbd := hC₁ q χ z (by linarith)
    have hinv : (z.re - 1)⁻¹ ≤ 4 / r := by
      calc
        (z.re - 1)⁻¹ ≤ (r / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = 4 / r := by ring
    have hC1_le : C₁ ≤ C₁ / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h4C : 4 + C₁ ≤ C := le_max_right _ _
    calc
      ‖logDeriv χ.LFunction z‖ ≤ (z.re - 1)⁻¹ + C₁ := hbd
      _ ≤ 4 / r + C₁ / r := by linarith
      _ = (4 + C₁) * 1 / r := by ring
      _ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by
        refine div_le_div_of_nonneg_right ?_ hr0.le
        exact mul_le_mul h4C (by linarith) zero_le_one (by positivity)
  · push Not at hright
    let s₀ : ℂ := ((1 + r / 4 : ℝ) : ℂ) + (z.im : ℂ) * I
    let R : ℝ := 5 * r
    have hR : 0 < R := by positivity
    have hs₀_re : s₀.re = 1 + r / 4 := by simp [s₀]
    have hs₀_im : s₀.im = z.im := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
    have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 5 / r := by
      have hbd := norm_inv_LFunction_le χ hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at hbd
      have h2le : (2 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
      calc
        ‖(χ.LFunction s₀)⁻¹‖ ≤ (r / 4)⁻¹ + 2 := hbd
        _ = 4 / r + 2 := by ring
        _ ≤ 4 / r + 1 / r := by linarith
        _ = 5 / r := by ring
    let M : ℝ := Real.log (10 * (q : ℝ) * (T + 4) / r)
    have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div hr0]; nlinarith)
    have hbd : ∀ w ∈ closedBall s₀ R, ‖χ.LFunction w‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
      intro w hw
      have hdw : ‖w - s₀‖ ≤ 5 * r := by simpa [mem_closedBall, dist_eq_norm, R] using hw
      have hw_re : 1 / 2 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).1]
      have hw_re_hi : w.re ≤ 2 := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).2]
      have hw_im : |w.im| ≤ T + 1 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      have hwn : ‖w‖ ≤ T + 4 := by
        calc
          ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 2 + (T + 1) := by rw [abs_of_nonneg (by linarith)]; linarith
          _ ≤ T + 4 := by linarith
      have hLw : ‖χ.LFunction w‖ ≤ 2 * (q : ℝ) * (T + 4) := by
        have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < w.re)
        refine h1.trans ?_
        rw [div_le_iff₀ (by linarith : 0 < w.re)]
        have hqwn : (q : ℝ) * ‖w‖ ≤ (q : ℝ) * (T + 4) :=
          mul_le_mul_of_nonneg_left hwn (by positivity)
        have hmul : (q : ℝ) * (T + 4) ≤ 2 * (q : ℝ) * (T + 4) * w.re := by
          have hnn : 0 ≤ (q : ℝ) * (T + 4) := by positivity
          nlinarith
        linarith
      rw [Real.exp_log (by positivity)]
      have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
      rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
      calc
        ‖χ.LFunction w‖ * ‖(χ.LFunction s₀)⁻¹‖
          ≤ (2 * (q : ℝ) * (T + 4)) * (5 / r) :=
            mul_le_mul hLw hinv_s₀ (norm_nonneg _) (by positivity)
        _ = 10 * (q : ℝ) * (T + 4) / r := by ring
    have hzf_ball : ∀ w ∈ closedBall s₀ (R / 2), χ.LFunction w ≠ 0 := by
      intro w hw
      have hdw : ‖w - s₀‖ ≤ 5 * r / 2 := by simpa [mem_closedBall, dist_eq_norm, R] using hw
      have hw_re : 1 - 3 * r ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).1]
      have hw_im : |w.im| ≤ T + 1 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      exact hzf w hw_re hw_im
    have hz_ball : z ∈ closedBall s₀ (R / 4) := by
      rw [mem_closedBall, dist_eq_norm]
      have heq : z - s₀ = (((z.re - (1 + r / 4) : ℝ) : ℂ)) := by
        apply Complex.ext <;> simp [s₀]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      dsimp only [R]; linarith
    have hld := norm_logDeriv_le_of_zeroFree hR hM_pos
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
        |>.mono (subset_univ _))
      hbd hzf_ball z hz_ball
    have hM_le : M ≤ Real.log ((q : ℝ) * (T + 4) / r) + 3 := by
      dsimp only [M]
      rw [show 10 * (q : ℝ) * (T + 4) / r = 10 * ((q : ℝ) * (T + 4) / r) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith [log_ten_le_three]
    have h30 : (30 : ℝ) ≤ C := le_max_left _ _
    calc
      ‖logDeriv χ.LFunction z‖ ≤ 50 * M / (5 * r) := hld
      _ = 10 * M / r := by ring
      _ ≤ 10 * (Real.log ((q : ℝ) * (T + 4) / r) + 3) / r := by gcongr
      _ ≤ 30 * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by
        refine div_le_div_of_nonneg_right ?_ hr0.le; linarith
      _ ≤ C * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := by gcongr

/-- **Logarithmic derivative bound on a zero-free strip for `riemannZeta₁`.**
If `riemannZeta₁` has no zeros on `1 - 3 * r ≤ Re w, |Im w| ≤ T + 1` (`0 < r ≤ 1 / 20`, `1 ≤ T`),
then `‖logDeriv riemannZeta₁ z‖ ≤ C * (log ((T + 4) / r) + 1) / r` on
`1 - r ≤ Re z ≤ 2, |Im z| ≤ T`. -/
theorem exists_logDeriv_riemannZeta₁_bound_of_zeroFree :
    ∃ C : ℝ, 0 < C ∧ ∀ (r T : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T →
      (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0) →
      ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
        ‖logDeriv riemannZeta₁ z‖ ≤ C * (Real.log ((T + 4) / r) + 1) / r := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_logDeriv_LFunction_le_inv_add
  let C : ℝ := max 60 (8 + C₁)
  refine ⟨C, by positivity, fun r T hr0 hr20 hT hzf z hz_lo hz_hi hz_im ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log ((T + 4) / r) :=
    Real.log_nonneg (by rw [one_le_div hr0]; linarith)
  by_cases hright : 1 + r / 4 ≤ z.re
  · have hz_gt1 : 1 < z.re := by linarith
    have hz_ne1 : z ≠ 1 := fun h ↦ by simp [h] at hz_gt1
    have hz_ζne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz_gt1
    have hrel : logDeriv riemannZeta₁ z = logDeriv riemannZeta z + (z - 1)⁻¹ := by
      rw [← LFunctionTrivChar₁_one_eq, TauCeti.logDeriv_riemannZeta_add_inv_sub_one hz_ne1 hz_ζne]
    rw [hrel]
    have hbd1 : ‖logDeriv riemannZeta z‖ ≤ (z.re - 1)⁻¹ + C₁ := by
      simpa [DirichletCharacter.LFunction_modOne_eq] using hC₁ 1 1 z hz_gt1
    have hbd2 : ‖(z - 1)⁻¹‖ ≤ (z.re - 1)⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ (by linarith) ?_
      have := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, one_re] at this
      exact (le_abs_self _).trans this
    have hinv : (z.re - 1)⁻¹ ≤ 4 / r := by
      calc
        (z.re - 1)⁻¹ ≤ (r / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = 4 / r := by ring
    have hC1_le : C₁ ≤ C₁ / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h8C : 8 + C₁ ≤ C := le_max_right _ _
    have h24 : 2 * (4 / r) = 8 / r := by ring
    calc
      ‖logDeriv riemannZeta z + (z - 1)⁻¹‖ ≤ ‖logDeriv riemannZeta z‖ + ‖(z - 1)⁻¹‖ :=
        norm_add_le _ _
      _ ≤ 2 * (z.re - 1)⁻¹ + C₁ := by linarith
      _ ≤ 8 / r + C₁ / r := by linarith [hinv, hC1_le, h24]
      _ = (8 + C₁) * 1 / r := by ring
      _ ≤ C * (Real.log ((T + 4) / r) + 1) / r := by
        refine div_le_div_of_nonneg_right ?_ hr0.le
        exact mul_le_mul h8C (by linarith) zero_le_one (by positivity)
  · push Not at hright
    let s₀ : ℂ := ((1 + r / 4 : ℝ) : ℂ) + (z.im : ℂ) * I
    let R : ℝ := 5 * r
    have hR : 0 < R := by positivity
    have hs₀_re : s₀.re = 1 + r / 4 := by simp [s₀]
    have hs₀_im : s₀.im = z.im := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
    have hs₀_ζne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀_gt1
    have hζ₁_s₀_ne : riemannZeta₁ s₀ ≠ 0 := by
      intro h0
      have := riemannZeta_eq_inv_sub_mul hs₀_ne1
      rw [h0, mul_zero] at this
      exact hs₀_ζne this
    have hinv_s₀ : ‖(riemannZeta₁ s₀)⁻¹‖ ≤ 20 / r ^ 2 := by
      have heq : (riemannZeta₁ s₀)⁻¹ = (s₀ - 1)⁻¹ * (riemannZeta s₀)⁻¹ := by
        have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
        have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
          rw [h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul]
        rw [h1, mul_inv]
      rw [heq, norm_mul, norm_inv]
      have h1 : ‖s₀ - 1‖⁻¹ ≤ 4 / r := by
        have hre : r / 4 ≤ ‖s₀ - 1‖ := by
          have := Complex.abs_re_le_norm (s₀ - 1)
          rw [Complex.sub_re, hs₀_re, one_re, add_sub_cancel_left] at this
          exact (le_abs_self _).trans this
        calc
          ‖s₀ - 1‖⁻¹ ≤ (r / 4)⁻¹ := inv_anti₀ (by positivity) hre
          _ = 4 / r := by ring
      have h2 : ‖(riemannZeta s₀)⁻¹‖ ≤ 5 / r := by
        have hbd := norm_inv_riemannZeta_le hs₀_gt1
        rw [hs₀_re, add_sub_cancel_left] at hbd
        have h2le : (2 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
        calc
          ‖(riemannZeta s₀)⁻¹‖ ≤ (r / 4)⁻¹ + 2 := hbd
          _ = 4 / r + 2 := by ring
          _ ≤ 4 / r + 1 / r := by linarith
          _ = 5 / r := by ring
      calc
        ‖s₀ - 1‖⁻¹ * ‖(riemannZeta s₀)⁻¹‖ ≤ (4 / r) * (5 / r) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 20 / r ^ 2 := by ring
    let M : ℝ := 2 * Real.log (20 * (T + 4) / r)
    have hM_pos : 0 < M := mul_pos two_pos (Real.log_pos (by rw [one_lt_div hr0]; linarith))
    have hbd : ∀ w ∈ closedBall s₀ R, ‖riemannZeta₁ w‖ ≤ Real.exp M * ‖riemannZeta₁ s₀‖ := by
      intro w hw
      have hdw : ‖w - s₀‖ ≤ 5 * r := by simpa [mem_closedBall, dist_eq_norm, R] using hw
      have hw_re : 1 / 2 ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).1]
      have hw_re_hi : w.re ≤ 2 := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).2]
      have hw_im : |w.im| ≤ T + 1 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      have hwn : ‖w‖ ≤ T + 4 := by
        calc
          ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 2 + (T + 1) := by rw [abs_of_nonneg (by linarith)]; linarith
          _ ≤ T + 4 := by linarith
      have hw1n : ‖w - 1‖ ≤ T + 2 := by
        calc
          ‖w - 1‖ ≤ |w.re - 1| + |w.im| := by
            simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (w - 1)
          _ ≤ 1 + (T + 1) := by
            have : |w.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          _ = T + 2 := by ring
      have hζ1w : ‖riemannZeta₁ w‖ ≤ 20 * (T + 4) ^ 2 := by
        have h0 := norm_riemannZeta₁_le (by linarith : 0 < w.re)
        have hdiv : ‖w‖ / w.re ≤ 2 * (T + 4) := by
          rw [div_le_iff₀ (by linarith : 0 < w.re)]; nlinarith
        have h1 : 1 + ‖w‖ / w.re ≤ 2 * T + 9 := by linarith
        have h2 : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ (T + 2) * (2 * T + 9) :=
          mul_le_mul hw1n h1 (by positivity) (by positivity)
        nlinarith
      have hM_exp : Real.exp M = (20 * (T + 4) / r) ^ 2 := by
        dsimp only [M]
        rw [show (2 : ℝ) * Real.log (20 * (T + 4) / r) =
            ((2 : ℕ) : ℝ) * Real.log (20 * (T + 4) / r) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [hM_exp]
      have hpos_s₀ : 0 < ‖riemannZeta₁ s₀‖ := norm_pos_iff.mpr hζ₁_s₀_ne
      rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
      calc
        ‖riemannZeta₁ w‖ * ‖(riemannZeta₁ s₀)⁻¹‖
          ≤ (20 * (T + 4) ^ 2) * (20 / r ^ 2) :=
            mul_le_mul hζ1w hinv_s₀ (norm_nonneg _) (by positivity)
        _ = (20 * (T + 4) / r) ^ 2 := by ring
    have hzf_ball : ∀ w ∈ closedBall s₀ (R / 2), riemannZeta₁ w ≠ 0 := by
      intro w hw
      have hdw : ‖w - s₀‖ ≤ 5 * r / 2 := by simpa [mem_closedBall, dist_eq_norm, R] using hw
      have hw_re : 1 - 3 * r ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_re, hs₀_re] at this
        linarith [(abs_le.mp this).1]
      have hw_im : |w.im| ≤ T + 1 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hdw
        rw [Complex.sub_im, hs₀_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im z.im]
      exact hzf w hw_re hw_im
    have hz_ball : z ∈ closedBall s₀ (R / 4) := by
      rw [mem_closedBall, dist_eq_norm]
      have heq : z - s₀ = (((z.re - (1 + r / 4) : ℝ) : ℂ)) := by
        apply Complex.ext <;> simp [s₀]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      dsimp only [R]; linarith
    have hζ₁_an : AnalyticOnNhd ℂ riemannZeta₁ (closedBall s₀ R) :=
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
    have hld := norm_logDeriv_le_of_zeroFree hR hM_pos hζ₁_an hbd hzf_ball z hz_ball
    have hM_le : M ≤ 2 * (Real.log ((T + 4) / r) + 3) := by
      dsimp only [M]
      rw [show 20 * (T + 4) / r = 20 * ((T + 4) / r) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith [log_twenty_le_three]
    have h60 : (60 : ℝ) ≤ C := le_max_left _ _
    calc
      ‖logDeriv riemannZeta₁ z‖ ≤ 50 * M / (5 * r) := hld
      _ = 10 * M / r := by ring
      _ ≤ 20 * (Real.log ((T + 4) / r) + 3) / r := by
        refine div_le_div_of_nonneg_right ?_ hr0.le; linarith
      _ ≤ 60 * (Real.log ((T + 4) / r) + 1) / r := by
        refine div_le_div_of_nonneg_right ?_ hr0.le; linarith
      _ ≤ C * (Real.log ((T + 4) / r) + 1) / r := by gcongr

end MeasureTheory.PolynomialSiegelWalfisz
