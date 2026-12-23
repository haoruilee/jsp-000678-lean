module

public import Mathlib.NumberTheory.LSeries.Nonvanishing

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.LSeries.Quadratic.Pair.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.Pair.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.ZetaMul

/-!
# Siegel's Theorem and Uniform Zero-Free Regions for Dirichlet `L`-Functions

This module proves Estermann's elementary proof of Siegel's theorem: for every `ε > 0`, there is
`C > 0` such that every nonprincipal quadratic Dirichlet character `χ` modulo `q` satisfies
`‖χ.LFunction 1‖ ≥ C * q ^ (-ε)` and has no real zeros in `[1 - C * q ^ (-ε), 1]`. Combining this
with the classical de la Vallée Poussin zero-free region yields a uniform zero-free region valid
for all nonprincipal characters (including real points for quadratic characters).

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.norm_deriv_LFunction_le_of_near_one`: uniform bound
  `‖deriv χ.LFunction σ‖ ≤ 24 * (log q + 2) ^ 2` near `σ = 1`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_lower_bound`: Siegel's lower bound
  `C * q ^ (-ε) ≤ ‖χ.LFunction 1‖` for nonprincipal quadratic characters.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_real_zero_gap`: Siegel's real-zero gap
  for nonprincipal quadratic characters.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel`: full zero-free
  region for all nonprincipal Dirichlet `L`-functions, incorporating Siegel's real-zero exclusion.
-/

public section

open Complex Finset Filter MeasureTheory Metric Real Set Topology
open scoped ComplexOrder

namespace MeasureTheory.PolynomialSiegelWalfisz

/-! ### Part 1: Near-One Value and Derivative Bounds for Nonprincipal `L(s, χ)` -/

private lemma norm_LFunction_le_log_near_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {z : ℂ}
    (hz_re : 1 - 1 / (2 * (Real.log q + 2)) ≤ z.re) (hz_norm : ‖z‖ ≤ 2) :
    ‖χ.LFunction z‖ ≤ 6 * (Real.log q + 2) := by
  have hq_ne1 : q ≠ 1 := fun h ↦ hχ (χ.level_one' h)
  have hq_ge2 : 2 ≤ q := by have := NeZero.pos q; omega
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg hq1.le
  have hre_ge : (3 : ℝ) / 4 ≤ z.re := by
    have h1 : 1 / (2 * (Real.log q + 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hre_pos : 0 < z.re := by linarith
  have hq_pow : (q : ℝ) ^ (1 - z.re) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hq0]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 - z.re ≤ 1 / (2 * (Real.log q + 2)) := by linarith
    have h2 : Real.log q * (1 - z.re) ≤ Real.log q * (1 / (2 * (Real.log q + 2))) :=
      mul_le_mul_of_nonneg_left h1 hlogq_nn
    have h3 : Real.log q * (1 / (2 * (Real.log q + 2))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have hexp_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [χ.LFunction_eq_mul_integral hχ hre_pos, norm_mul]
  let g₁ : ℝ → ℝ := (Set.Ioc 1 (q : ℝ)).indicator (fun t ↦ Real.exp 1 * t⁻¹)
  let g₂ : ℝ → ℝ := (Set.Ioi (q : ℝ)).indicator (fun t ↦ (q : ℝ) * t ^ (-(z.re + 1)))
  have hg₁_int : IntegrableOn g₁ (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * t⁻¹) (Set.Ioc 1 (q : ℝ)) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp 1 * t⁻¹) (Set.uIcc 1 (q : ℝ)) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦ by
          rw [Set.uIcc_of_le hq1.le] at ht; simp only [id_eq]; linarith [ht.1])
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1.le).mp hcont.intervalIntegrable
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr h1).integrableOn
  have hg₂_int : IntegrableOn g₂ (Set.Ioi (1 : ℝ)) := by
    have h2 : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-(z.re + 1))) (Set.Ioi (q : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hq0).const_mul (q : ℝ)
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr h2).integrableOn
  have hint_bd : ‖∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
      ∫ t in Set.Ioi (1 : ℝ), (g₁ t + g₂ t) := by
    refine norm_integral_le_of_norm_le (hg₁_int.add hg₂_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re]
    by_cases htq : t ≤ (q : ℝ)
    · have hmem : t ∈ Set.Ioc 1 (q : ℝ) := ⟨ht1, htq⟩
      have hnot : t ∉ Set.Ioi (q : ℝ) := not_lt.mpr htq
      simp only [g₁, g₂, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
      have hsum_le : ‖∑ k ∈ Icc 1 ⌊t⌋₊, χ k‖ ≤ t := by
        calc
          ‖∑ k ∈ Icc 1 ⌊t⌋₊, χ k‖ ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one k
          _ = (⌊t⌋₊ : ℝ) := by simp
          _ ≤ t := Nat.floor_le ht0.le
      have hmul_eq : t * t ^ (-(z.re + 1)) = t ^ (1 - z.re) * t⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
        congr 1; ring
      have ht_pow : t ^ (1 - z.re) ≤ Real.exp 1 := by
        by_cases hle1 : z.re ≤ 1
        · exact (Real.rpow_le_rpow ht0.le htq (by linarith)).trans hq_pow
        · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)).trans
            (Real.one_le_exp zero_le_one)
      calc
        ‖∑ k ∈ Icc 1 ⌊t⌋₊, χ k‖ * t ^ (-(z.re + 1))
          ≤ t * t ^ (-(z.re + 1)) := mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg ht0.le _)
        _ = t ^ (1 - z.re) * t⁻¹ := hmul_eq
        _ ≤ Real.exp 1 * t⁻¹ := mul_le_mul_of_nonneg_right ht_pow (by positivity)
    · push Not at htq
      have hnot : t ∉ Set.Ioc 1 (q : ℝ) := fun h ↦ not_le.mpr htq h.2
      simp only [g₁, g₂, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem (show t ∈ Set.Ioi (q : ℝ) from htq), zero_add]
      exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hχ ⌊t⌋₊) (Real.rpow_nonneg ht0.le _)
  have hg₁_val : ∫ t in Set.Ioi (1 : ℝ), g₁ t = Real.exp 1 * Real.log q := by
    dsimp only [g₁]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hq1.le, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one hq0, div_one]
  have hg₂_val : ∫ t in Set.Ioi (1 : ℝ), g₂ t = (q : ℝ) ^ (1 - z.re) / z.re := by
    dsimp only [g₂]
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hq1.le),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hq0]
    have hmul : (q : ℝ) * (q : ℝ) ^ (-z.re) = (q : ℝ) ^ (1 - z.re) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq0, ← sub_eq_add_neg]
    have hden : -(z.re + 1) + 1 = -z.re := by ring
    rw [hden, div_neg, neg_div, neg_neg, mul_div_assoc', hmul]
  have hint_le : ∫ t in Set.Ioi (1 : ℝ), (g₁ t + g₂ t) ≤ 3 * Real.log q + 6 := by
    rw [integral_add hg₁_int hg₂_int, hg₁_val, hg₂_val]
    have h1 : Real.exp 1 * Real.log q ≤ 3 * Real.log q :=
      mul_le_mul_of_nonneg_right hexp_le3 hlogq_nn
    have h2 : (q : ℝ) ^ (1 - z.re) / z.re ≤ 4 := by
      rw [div_le_iff₀ hre_pos]
      linarith
    linarith
  calc
    ‖z‖ * ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖
      ≤ 2 * (3 * Real.log q + 6) :=
        mul_le_mul hz_norm (hint_bd.trans hint_le) (norm_nonneg _) zero_le_two
    _ = 6 * (Real.log q + 2) := by ring

/-- Uniform derivative bound `‖deriv χ.LFunction σ‖ ≤ 24 * (Real.log q + 2) ^ 2` for nonprincipal
`χ` modulo `q` and real `σ ∈ [1 - 1 / (4 * (Real.log q + 2)), 1]`. -/
theorem norm_deriv_LFunction_le_of_near_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ}
    (hlo : 1 - 1 / (4 * (Real.log q + 2)) ≤ σ) (hhi : σ ≤ 1) :
    ‖deriv χ.LFunction (σ : ℂ)‖ ≤ 24 * (Real.log q + 2) ^ 2 := by
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg h1q
  let r : ℝ := 1 / (4 * (Real.log q + 2))
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 8 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbd : ∀ z ∈ sphere (σ : ℂ) r, ‖χ.LFunction z‖ ≤ 6 * (Real.log q + 2) := by
    intro z hz
    have hdz : ‖z - (σ : ℂ)‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    have hz_re : 1 - 1 / (2 * (Real.log q + 2)) ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - (σ : ℂ))).trans hdz.le
      rw [Complex.sub_re, ofReal_re] at h1
      have h2r : 2 * r = 1 / (2 * (Real.log q + 2)) := by dsimp only [r]; field_simp; ring
      linarith [(abs_le.mp h1).1]
    have hz_norm : ‖z‖ ≤ 2 := by
      have hσ_norm : ‖(σ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact hhi
      calc
        ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := add_le_add hdz.le hσ_norm
        _ ≤ 2 := by linarith
    exact norm_LFunction_le_log_near_one hχ hz_re hz_norm
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl hbd
  refine hcauchy.trans_eq ?_
  dsimp only [r]
  field_simp
  ring

/-! ### Part 2: Abstract Estermann Residue Lower Bound -/

private lemma iteratedDeriv_inv_one_sub (n : ℕ) :
    ∀ w : ℂ, w ≠ 1 →
      iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) w = (n.factorial : ℂ) * (1 - w) ^ (-(n + 1 : ℤ)) := by
  induction n with
  | zero =>
    intro w _
    simp
  | succ n ih =>
    intro w hw
    have hev : iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) =ᶠ[𝓝 w]
        fun z ↦ (n.factorial : ℂ) * (1 - z) ^ (-(n + 1 : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact ih z hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hd2 : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ (-(n + 1 : ℤ)))
        (((-(n + 1 : ℤ) : ℤ) : ℂ) * (1 - w) ^ (-(n + 1 : ℤ) - 1) * (-1)) w :=
      HasDerivAt.comp (h₂ := fun x : ℂ ↦ x ^ (-(n + 1 : ℤ))) (h := fun z : ℂ ↦ 1 - z) w
        (hasDerivAt_zpow (-(n + 1 : ℤ)) (1 - w) (Or.inl h1w)) hd1
    have hd3 := hd2.const_mul (n.factorial : ℂ)
    rw [hd3.deriv]
    have hexp : (-(n + 1 : ℤ) - 1 : ℤ) = -((n + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, Nat.factorial_succ]
    push_cast
    ring

private lemma logMul_iterate_eq (f : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] f) n = (Complex.log n) ^ m * f n := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, LSeries.logMul]
    ring

private lemma LSeries_logMul_iterate_two_nonneg {a : ℕ → ℂ}
    (ha_nn : ∀ n, (a n).im = 0 ∧ 0 ≤ (a n).re)
    (ha_sum : ∀ m : ℕ, LSeriesSummable (LSeries.logMul^[m] a) 2) (m : ℕ) :
    (LSeries (LSeries.logMul^[m] a) 2).im = 0 ∧ 0 ≤ (LSeries (LSeries.logMul^[m] a) 2).re := by
  have hterm : ∀ n : ℕ,
      (LSeries.term (LSeries.logMul^[m] a) 2 n).im = 0 ∧
        0 ≤ (LSeries.term (LSeries.logMul^[m] a) 2 n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, logMul_iterate_eq, ← Complex.natCast_log]
      have ha_eq : a n = ((a n).re : ℂ) := Complex.ext rfl (by simp [(ha_nn n).1])
      have hden : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
      rw [ha_eq, hden]
      have hcast : (((Real.log n : ℂ) ^ m * ((a n).re : ℂ)) / (((n : ℝ) ^ 2 : ℝ) : ℂ)) =
          (((Real.log n ^ m * (a n).re / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, div_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) m) (ha_nn n).2)
        (sq_nonneg _)⟩
  have him : (LSeries (LSeries.logMul^[m] a) 2).im = 0 := by
    rw [LSeries, Complex.im_tsum (ha_sum m)]
    simp [fun n ↦ (hterm n).1]
  have hre : 0 ≤ (LSeries (LSeries.logMul^[m] a) 2).re := by
    rw [LSeries, Complex.re_tsum (ha_sum m)]
    exact tsum_nonneg fun n ↦ (hterm n).2
  exact ⟨him, hre⟩

/-- **Abstract Estermann residue lower bound.**
If `P` is entire, `ζ(s) P(s) = LSeries a s` on `Re s > 1` with real nonnegative coefficients
`a n ≥ 0`, `a 1 = 1`, `‖P s‖ ≤ B₀` (`1 ≤ B₀`) on `closedBall 2 (3 / 2)`, and
`(ζ(β) P(β)).re ≤ 0` for some `β ∈ [1 - δ, 1)` (`0 < δ ≤ 1 / 16`), then
`(1 - β) / (2 * exp (2 * δ) * (120 * B₀) ^ (4 * δ)) ≤ (P 1).re`. -/
private lemma estermann_residue_lower_bound {P : ℂ → ℂ} {a : ℕ → ℂ} {B₀ δ β : ℝ}
    (hP_diff : Differentiable ℂ P)
    (ha_nn : ∀ n, (a n).im = 0 ∧ 0 ≤ (a n).re)
    (ha1 : a 1 = 1)
    (ha_sum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (riemannZeta s * P s))
    (hB₀ : 1 ≤ B₀)
    (hP_bd : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖P s‖ ≤ B₀)
    (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hβ_lo : 1 - δ ≤ β) (hβ_lt : β < 1)
    (hneg : (riemannZeta (β : ℂ) * P (β : ℂ)).re ≤ 0) :
    (1 - β) / (2 * Real.exp (2 * δ) * (120 * B₀) ^ (4 * δ)) ≤ (P 1).re := by
  let G : ℂ → ℂ := fun s ↦ dslope P 1 s + riemannZeta₀ s * P s
  have hG_diff : Differentiable ℂ G := by
    have hdsl : Differentiable ℂ (dslope P 1) :=
      fun z ↦ ((hP_diff.analyticAt z).dslope 1).differentiableAt
    exact hdsl.add (differentiable_riemannZeta₀.mul hP_diff)
  let g : ℂ → ℂ := fun w ↦ G (2 - w)
  have hg_diff : Differentiable ℂ g :=
    hG_diff.comp ((differentiable_const (2 : ℂ)).sub differentiable_id)
  have hFG : ∀ s : ℂ, s ≠ 1 → riemannZeta s * P s = G s + P 1 / (s - 1) := by
    intro s hs1
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [G]
    rw [dslope_of_ne P hs1, slope_def_field, riemannZeta_eq_inv_sub_add hs1]
    field_simp
    ring
  let B : ℝ := 15 * B₀
  have hB_pos : 0 < B := by positivity
  have hg_sphere : ∀ w ∈ sphere (0 : ℂ) (3 / 2), ‖g w‖ ≤ B := by
    intro w hw
    have hw_norm : ‖w‖ = 3 / 2 := by simpa [mem_sphere, dist_zero_right] using hw
    let s : ℂ := 2 - w
    have hs_ball : s ∈ closedBall (2 : ℂ) (3 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      have : s - 2 = -w := by dsimp only [s]; ring
      rw [this, norm_neg, hw_norm]
    have hP_s : ‖P s‖ ≤ B₀ := hP_bd s hs_ball
    have hP_1 : ‖P 1‖ ≤ B₀ := hP_bd 1 (by rw [mem_closedBall, dist_eq_norm]; norm_num)
    have hs_sub1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have heq : s - 1 = 1 - w := by dsimp only [s]; ring
      rw [heq]
      have htri := norm_sub_norm_le w 1
      rw [norm_sub_rev, hw_norm, norm_one] at htri
      linarith
    have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hs_sub1; linarith
    have hs_re : (1 / 2 : ℝ) ≤ s.re := by
      have h1 := (Complex.abs_re_le_norm w).trans hw_norm.le
      have hre : s.re = 2 - w.re := by simp [s]
      linarith [(abs_le.mp h1).2]
    have hs_norm : ‖s‖ ≤ 7 / 2 := by
      calc
        ‖s‖ = ‖(2 : ℂ) - w‖ := rfl
        _ ≤ ‖(2 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = 7 / 2 := by norm_num [hw_norm]
    have hζ₀ : ‖riemannZeta₀ s‖ ≤ 8 := by
      have h0 := norm_riemannZeta₀_le (by linarith : 0 < s.re)
      have hdiv : ‖s‖ / s.re ≤ 7 := by
        rw [div_le_iff₀ (by linarith : 0 < s.re)]; linarith
      linarith
    have hdsl : ‖dslope P 1 s‖ ≤ 4 * B₀ := by
      rw [dslope_of_ne P hs_ne1, slope_def_field, norm_div]
      calc
        ‖P s - P 1‖ / ‖s - 1‖ ≤ (‖P s‖ + ‖P 1‖) / (1 / 2) :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs_sub1
        _ ≤ (B₀ + B₀) / (1 / 2) := by gcongr
        _ = 4 * B₀ := by ring
    change ‖dslope P 1 s + riemannZeta₀ s * P s‖ ≤ B
    calc
      ‖dslope P 1 s + riemannZeta₀ s * P s‖ ≤ ‖dslope P 1 s‖ + ‖riemannZeta₀ s‖ * ‖P s‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 4 * B₀ + 8 * B₀ := add_le_add hdsl (mul_le_mul hζ₀ hP_s (norm_nonneg _) (by norm_num))
      _ ≤ B := by dsimp only [B]; linarith
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  have hb_norm : ∀ n : ℕ, ‖b n‖ ≤ B * (2 / 3 : ℝ) ^ n := by
    intro n
    have hci := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0 : ℝ) < 3 / 2) hg_diff.diffContOnCl hg_sphere
    dsimp only [b]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n g 0‖
        ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * B / (3 / 2) ^ n) :=
          mul_le_mul_of_nonneg_left hci (by positivity)
      _ = B * (2 / 3 : ℝ) ^ n := by
          rw [← mul_div_assoc, inv_mul_cancel_left₀ hfac.ne', div_eq_mul_inv, ← inv_pow]
          norm_num
  have ha_absc : LSeries.abscissaOfAbsConv a ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦ ?_
    exact (ha_sum (x : ℂ) (by simpa using hx)).LSeriesSummable
  have ha_lt2 : LSeries.abscissaOfAbsConv a < (2 : ℂ).re :=
    ha_absc.trans_lt (by norm_cast)
  have hsum_m : ∀ m : ℕ, LSeriesSummable (LSeries.logMul^[m] a) 2 := fun m ↦
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (by rw [LSeries.abscissaOfAbsConv_logPowMul]; exact ha_lt2)
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[n] a) 2
  have hc_nn : ∀ n : ℕ, (c n).im = 0 ∧ 0 ≤ (c n).re := by
    intro n
    obtain ⟨him, hre⟩ := LSeries_logMul_iterate_two_nonneg ha_nn hsum_m n
    dsimp only [c]
    rw [show (n.factorial : ℂ)⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul, him, mul_zero]
    exact ⟨rfl, mul_nonneg (by positivity) hre⟩
  have hc0_ge1 : 1 ≤ (c 0).re := by
    dsimp only [c]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id_eq]
    have hsum0 : LSeriesSummable a 2 := by simpa using hsum_m 0
    rw [LSeries, Complex.re_tsum hsum0]
    have hsum_re : Summable fun n : ℕ ↦ (LSeries.term a 2 n).re :=
      (Complex.hasSum_re hsum0.hasSum).summable
    have hterm_nn : ∀ n : ℕ, 0 ≤ (LSeries.term a 2 n).re := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0]
        have ha_eq : a n = ((a n).re : ℂ) := Complex.ext rfl (by simp [(ha_nn n).1])
        have hden : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_cast
        rw [ha_eq, hden, Complex.div_ofReal_re, Complex.ofReal_re]
        exact div_nonneg (ha_nn n).2 (sq_nonneg _)
    have h1 : (LSeries.term a 2 1).re ≤ ∑' n, (LSeries.term a 2 n).re :=
      hsum_re.le_tsum 1 fun n _ ↦ hterm_nn n
    have ht1 : (LSeries.term a 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    linarith
  have hb_eq : ∀ n : ℕ, b n = c n - P 1 := by
    intro n
    have hev : g =ᶠ[𝓝 (0 : ℂ)] fun w ↦ LSeries a (2 - w) - P 1 * (1 - w)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)]
        with w hw
      have hw_norm : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
      have hre1 : 1 < (2 - w).re := by
        have := (Complex.abs_re_le_norm w).trans_lt hw_norm
        simp only [sub_re, re_ofNat]
        linarith [(abs_lt.mp this).2]
      have hne1 : 2 - w ≠ 1 := fun h ↦ by simp [h] at hre1
      have hLS : LSeries a (2 - w) = riemannZeta (2 - w) * P (2 - w) :=
        (ha_sum (2 - w) hre1).LSeries_eq
      have hfg := hFG (2 - w) hne1
      have h2w : 2 - w - 1 = 1 - w := by ring
      dsimp only [g]
      rw [hLS, hfg, h2w, div_eq_mul_inv]
      ring
    have hderiv_eq : iteratedDeriv n g 0 =
        iteratedDeriv n (fun w ↦ LSeries a (2 - w)) 0 -
          iteratedDeriv n (fun w ↦ P 1 * (1 - w)⁻¹) 0 := by
      rw [hev.iteratedDeriv_eq n]
      have h1 : ContDiffAt ℂ n (fun w ↦ LSeries a (2 - w)) 0 := by
        have hd : DifferentiableOn ℂ (fun w ↦ LSeries a (2 - w)) (ball 0 1) := fun w hw ↦ by
          have hw' : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
          have hre1 : 1 < (2 - w).re := by
            have := (Complex.abs_re_le_norm w).trans_lt hw'
            simp only [sub_re, re_ofNat]; linarith [(abs_lt.mp this).2]
          have hlt : LSeries.abscissaOfAbsConv a < (2 - w).re :=
            ha_absc.trans_lt (EReal.coe_lt_coe_iff.mpr hre1)
          exact ((LSeries_hasDerivAt hlt).differentiableAt.comp w
            ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id)).differentiableWithinAt
        exact (hd.contDiffOn isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      have h2 : ContDiffAt ℂ n (fun w ↦ P 1 * (1 - w)⁻¹) 0 := by
        have hd : DifferentiableOn ℂ (fun w ↦ P 1 * (1 - w)⁻¹) (ball 0 1) := fun w hw ↦ by
          have hw' : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
          have h1w : 1 - w ≠ 0 := by
            intro h; have : w = 1 := (sub_eq_zero.mp h).symm; simp [this] at hw'
          exact ((differentiableAt_const (P 1)).mul
            (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv
              h1w)).differentiableWithinAt
        exact (hd.contDiffOn isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      exact iteratedDeriv_fun_sub h1 h2
    have hfirst : iteratedDeriv n (fun w ↦ LSeries a (2 - w)) 0 =
        LSeries (LSeries.logMul^[n] a) 2 := by
      rw [iteratedDeriv_comp_const_sub]
      dsimp only
      rw [sub_zero, smul_eq_mul, LSeries_iteratedDeriv n ha_lt2, ← mul_assoc, ← mul_pow]
      norm_num
    have hsecond : iteratedDeriv n (fun w ↦ P 1 * (1 - w)⁻¹) 0 = P 1 * (n.factorial : ℂ) := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_one_sub n 0 zero_ne_one]
      simp
    dsimp only [b, c]
    rw [hderiv_eq, hfirst, hsecond, mul_sub]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [mul_left_comm, inv_mul_cancel₀ hfac, mul_one]
  let w₁ : ℝ := 2 - β
  have hw₁_gt1 : 1 < w₁ := by dsimp only [w₁]; linarith
  have hw₁_le : w₁ ≤ 17 / 16 := by dsimp only [w₁]; linarith
  have hgw₁ : g (w₁ : ℂ) = riemannZeta (β : ℂ) * P (β : ℂ) + P 1 / ((1 - β : ℝ) : ℂ) := by
    have h2w : (2 : ℂ) - (w₁ : ℂ) = (β : ℂ) := by dsimp only [w₁]; push_cast; ring
    have hβ_ne1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt.ne
    have hfg := hFG (β : ℂ) hβ_ne1
    dsimp only [g]
    rw [h2w]
    have hsub : ((β : ℂ) - 1) = -((1 - β : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, div_neg] at hfg
    linear_combination -hfg
  have hhasSum : HasSum (fun n : ℕ ↦ b n * (w₁ : ℂ) ^ n) (g (w₁ : ℂ)) := by
    have h := Complex.hasSum_taylorSeries_of_entire hg_diff 0 (w₁ : ℂ)
    refine h.congr_fun fun n ↦ ?_
    dsimp only [b]
    simp only [sub_zero, smul_eq_mul]
    ring
  let N : ℕ := Nat.ceil (4 * Real.log (8 * B)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have htail_norm : ‖∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k)‖ ≤ 1 / 2 := by
    have hgeom : Summable fun k : ℕ ↦ (B * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbound_k : ∀ k : ℕ,
        ‖b (N + k) * (w₁ : ℂ) ^ (N + k)‖ ≤ (B * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k := by
      intro k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hw23 : (2 / 3 : ℝ) * w₁ ≤ 3 / 4 := by linarith
      calc
        ‖b (N + k)‖ * w₁ ^ (N + k)
          ≤ (B * (2 / 3 : ℝ) ^ (N + k)) * w₁ ^ (N + k) :=
            mul_le_mul_of_nonneg_right (hb_norm (N + k)) (by positivity)
        _ = B * ((2 / 3 : ℝ) * w₁) ^ (N + k) := by rw [mul_pow]; ring
        _ ≤ B * (3 / 4 : ℝ) ^ (N + k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw23 _) hB_pos.le
        _ = (B * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k := by rw [pow_add]; ring
    have htsum_bd : ‖∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k)‖ ≤ 4 * B * (3 / 4 : ℝ) ^ N := by
      calc
        ‖∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k)‖
          ≤ ∑' k : ℕ, (B * (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ k :=
            tsum_of_norm_bounded hgeom.hasSum hbound_k
        _ = (B * (3 / 4 : ℝ) ^ N) * (1 - 3 / 4 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 4 * B * (3 / 4 : ℝ) ^ N := by ring
    refine htsum_bd.trans ?_
    have h43_exp : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h1 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      have h2 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (by linarith)
    have h4log_le : 4 * Real.log (8 * B) ≤ (N : ℝ) := by
      dsimp only [N]
      have h1 : 4 * Real.log (8 * B) ≤ (Nat.ceil (4 * Real.log (8 * B)) : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have h8B_le : 8 * B ≤ (4 / 3 : ℝ) ^ N := by
      calc
        8 * B = Real.exp (Real.log (8 * B)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((N : ℝ) * (1 / 4)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (1 / 4 : ℝ)) ^ N := Real.exp_nat_mul _ N
        _ ≤ (4 / 3 : ℝ) ^ N := pow_le_pow_left₀ (Real.exp_pos _).le h43_exp N
    have hprod : (3 / 4 : ℝ) ^ N * (4 / 3 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hpos43 : 0 < (4 / 3 : ℝ) ^ N := by positivity
    rw [show (3 / 4 : ℝ) ^ N = ((4 / 3 : ℝ) ^ N)⁻¹ from eq_inv_of_mul_eq_one_left hprod,
      ← div_eq_mul_inv, div_le_iff₀ hpos43]
    linarith
  have hsplit : g (w₁ : ℂ) =
      (∑ n ∈ range N, b n * (w₁ : ℂ) ^ n) + ∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k) := by
    simpa [add_comm] using (hhasSum.tsum_eq ▸ hhasSum.summable.sum_add_tsum_nat_add N).symm
  have hgeom_sum : ∑ n ∈ range N, (w₁ : ℂ) ^ n = ((w₁ : ℂ) ^ N - 1) / ((1 - β : ℝ) : ℂ) := by
    have hne : (w₁ : ℂ) ≠ 1 := by exact_mod_cast hw₁_gt1.ne'
    have hwsub : (w₁ : ℂ) - 1 = ((1 - β : ℝ) : ℂ) := by dsimp only [w₁]; push_cast; ring
    rw [geom_sum_eq hne, hwsub]
  have hsum_b : ∑ n ∈ range N, b n * (w₁ : ℂ) ^ n =
      (∑ n ∈ range N, c n * (w₁ : ℂ) ^ n) - P 1 * (((w₁ : ℂ) ^ N - 1) / ((1 - β : ℝ) : ℂ)) := by
    simp only [hb_eq, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom_sum]
  have hident : riemannZeta (β : ℂ) * P (β : ℂ) + P 1 * (w₁ : ℂ) ^ N / ((1 - β : ℝ) : ℂ) =
      (∑ n ∈ range N, c n * (w₁ : ℂ) ^ n) + ∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k) := by
    have h1β : ((1 - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [hsum_b, hgw₁] at hsplit
    have hcomb : P 1 / ((1 - β : ℝ) : ℂ) + P 1 * (((w₁ : ℂ) ^ N - 1) / ((1 - β : ℝ) : ℂ)) =
        P 1 * (w₁ : ℂ) ^ N / ((1 - β : ℝ) : ℂ) := by
      field_simp; ring
    linear_combination hsplit - hcomb
  have hsum_c_ge1 : 1 ≤ (∑ n ∈ range N, c n * (w₁ : ℂ) ^ n).re := by
    rw [Complex.re_sum]
    have h0mem : 0 ∈ range N := Finset.mem_range.mpr hN_pos
    have hterm_nn : ∀ n ∈ range N, 0 ≤ (c n * (w₁ : ℂ) ^ n).re := by
      intro n _
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
      exact mul_nonneg (hc_nn n).2 (by positivity)
    have hle := Finset.single_le_sum hterm_nn h0mem
    simp only [pow_zero, mul_one] at hle
    exact hc0_ge1.trans hle
  have htail_re : -((1 : ℝ) / 2) ≤ (∑' k : ℕ, b (N + k) * (w₁ : ℂ) ^ (N + k)).re := by
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_norm)).1
  have hP1_re : (1 / 2 : ℝ) * (1 - β) / w₁ ^ N ≤ (P 1).re := by
    have hre := congrArg Complex.re hident
    rw [Complex.add_re, Complex.add_re, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      Complex.re_mul_ofReal] at hre
    have hge : (1 : ℝ) / 2 ≤ (P 1).re * w₁ ^ N / (1 - β) := by linarith
    have h1β_pos : 0 < 1 - β := by linarith
    have hwN_pos : 0 < w₁ ^ N := by positivity
    rw [le_div_iff₀ h1β_pos] at hge
    rw [div_le_iff₀ hwN_pos]
    linarith
  have hN_le : (N : ℝ) ≤ 4 * Real.log (8 * B) + 2 := by
    dsimp only [N]
    have h1 : (Nat.ceil (4 * Real.log (8 * B)) : ℝ) < 4 * Real.log (8 * B) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg (by dsimp only [B]; linarith)))
    push_cast; linarith
  have hwN_le : w₁ ^ N ≤ Real.exp (2 * δ) * (120 * B₀) ^ (4 * δ) := by
    have hw₁_exp : w₁ ≤ Real.exp δ := by
      have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      dsimp only [w₁]; linarith
    calc
      w₁ ^ N ≤ (Real.exp δ) ^ N := pow_le_pow_left₀ (by linarith) hw₁_exp N
      _ = Real.exp ((N : ℝ) * δ) := (Real.exp_nat_mul δ N).symm
      _ ≤ Real.exp ((4 * Real.log (8 * B) + 2) * δ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_le hδ0.le)
      _ = Real.exp (2 * δ) * Real.exp (4 * δ * Real.log (8 * B)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (2 * δ) * (8 * B) ^ (4 * δ) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm (4 * δ)]
      _ = Real.exp (2 * δ) * (120 * B₀) ^ (4 * δ) := by dsimp only [B]; congr 2; ring
  refine le_trans ?_ hP1_re
  have h1 : (1 - β) / (2 * Real.exp (2 * δ) * (120 * B₀) ^ (4 * δ)) =
      ((1 / 2 : ℝ) * (1 - β)) / (Real.exp (2 * δ) * (120 * B₀) ^ (4 * δ)) := by ring
  rw [h1]
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) hwN_le

/-! ### Part 3: Siegel's Lower Bound and Real-Zero Gap -/

private lemma mul_ne_one_of_isPrimitive_lt {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive)
    (hquad₁ : χ₁.IsQuadratic) (hlt : q₁ < q₂) :
    χ₁.mul χ₂ ≠ 1 := by
  intro h1
  have hmul : DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ = 1 := h1
  have hsq : DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ = 1 := by
    rw [← sq]
    exact (hquad₁.changeLevel (Nat.dvd_lcm_left q₁ q₂)).sq_eq_one
  have heq : DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ := by
    calc
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂
        = 1 * DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ := (one_mul _).symm
      _ = (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
            DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁) *
            DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ := by rw [hsq]
      _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ * 1 := by rw [mul_assoc, hmul]
      _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ := mul_one _
  have hc := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def χ₁).mp hprim₁,
    (DirichletCharacter.isPrimitive_def χ₂).mp hprim₂] at hc
  omega

private lemma exists_pos_forall_norm_LFunction_one_ge (Q : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q], q ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → c₀ ≤ ‖χ.LFunction 1‖ := by
  classical
  induction Q with
  | zero => exact ⟨1, zero_lt_one, fun q _ hq ↦ absurd hq (not_le.mpr (NeZero.pos q))⟩
  | succ Q ih =>
    obtain ⟨c₁, hc₁_pos, hc₁⟩ := ih
    let S : Finset (DirichletCharacter ℂ (Q + 1)) := Finset.univ.filter (· ≠ 1)
    have hstep : ∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ (χ : DirichletCharacter ℂ (Q + 1)), χ ≠ 1 → c₂ ≤ ‖χ.LFunction 1‖ := by
      by_cases hS : S.Nonempty
      · obtain ⟨χ₀, hχ₀S, hmin⟩ := S.exists_min_image (fun χ ↦ ‖χ.LFunction 1‖) hS
        have hχ₀ne : χ₀ ≠ 1 := (Finset.mem_filter.mp hχ₀S).2
        have hpos : 0 < ‖χ₀.LFunction 1‖ :=
          norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hχ₀ne)
        exact ⟨‖χ₀.LFunction 1‖, hpos, fun χ hχ ↦
          hmin χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩)⟩
      · refine ⟨1, zero_lt_one, fun χ hχ ↦ ?_⟩
        exact (hS ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩).elim
    obtain ⟨c₂, hc₂_pos, hc₂⟩ := hstep
    refine ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun q _ hq χ hχ ↦ ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact (min_le_right c₁ c₂).trans (hc₂ χ hχ)
    · exact (min_le_left c₁ c₂).trans (hc₁ q (Nat.lt_succ_iff.mp hlt) χ hχ)

private lemma log_le_rpow_div (η : ℝ) (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ η / η := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : η * Real.log x ≤ Real.exp (η * Real.log x) :=
    (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (η * Real.log x))).le
  rw [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
  exact (le_div_iff₀ hη).mpr (by linarith)

private lemma exists_siegel_primitive_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic → C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  let δ : ℝ := min (ε / 16) (1 / 16)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  have h8δ : 8 * δ ≤ ε / 2 := by have : δ ≤ ε / 16 := min_le_left _ _; linarith
  by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β₁ : ℝ),
      χ₁.IsPrimitive ∧ χ₁ ≠ 1 ∧ χ₁.IsQuadratic ∧
      1 - δ ≤ β₁ ∧ β₁ < 1 ∧ χ₁.LFunction (β₁ : ℂ) = 0
  · obtain ⟨q₁, hnq₁, χ₁, β₁, hprim₁, hχ₁, hquad₁, hβ₁_lo, hβ₁_lt, hzero₁⟩ := hex
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_forall_norm_LFunction_one_ge q₁
    have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (NeZero.pos q₁)
    have h1q₁ : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
    have hlog1_pos : 0 < 2 + Real.log q₁ := by linarith [Real.log_nonneg h1q₁]
    let K₁ : ℝ := 2 * Real.exp (2 * δ) * (41160 * (q₁ : ℝ) ^ 2) ^ (4 * δ) * (2 + Real.log q₁)
    have hK₁_pos : 0 < K₁ := by positivity
    let K₂ : ℝ := 2 + Real.log q₁ + 2 / ε
    have hK₂_pos : 0 < K₂ := by positivity
    let C : ℝ := min c₀ ((1 - β₁) / (K₁ * K₂))
    refine ⟨C, lt_min hc₀_pos (by positivity), fun q _ χ hprim hχ hquad ↦ ?_⟩
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq_pos : (0 : ℝ) < q := by positivity
    by_cases hle : q ≤ q₁
    · have hpow_le : (q : ℝ) ^ (-ε) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1q (by linarith)
      calc
        C * (q : ℝ) ^ (-ε) ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C := mul_one C
        _ ≤ c₀ := min_le_left _ _
        _ ≤ ‖χ.LFunction 1‖ := hc₀ q hle χ hχ
    · push Not at hle
      have hχ₁₂ : χ₁.mul χ ≠ 1 := mul_ne_one_of_isPrimitive_lt hprim₁ hprim hquad₁ hle
      let P : ℂ → ℂ := fun s ↦ χ₁.LFunction s * χ.LFunction s * (χ₁.mul χ).LFunction s
      have hP_diff : Differentiable ℂ P :=
        ((DirichletCharacter.differentiable_LFunction hχ₁).mul
          (DirichletCharacter.differentiable_LFunction hχ)).mul
          (DirichletCharacter.differentiable_LFunction hχ₁₂)
      have ha_nn : ∀ n : ℕ, (χ₁.zetaMulPairCoeffs χ n).im = 0 ∧
          0 ≤ (χ₁.zetaMulPairCoeffs χ n).re := fun n ↦ by
        have h := DirichletCharacter.zetaMulPairCoeffs_nonneg hquad₁ hquad n
        exact ⟨(Complex.le_def.mp h).2.symm, (Complex.le_def.mp h).1⟩
      have hP_bd : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖P s‖ ≤ 343 * ((q₁ : ℝ) * q) ^ 2 :=
        fun s hs ↦ DirichletCharacter.norm_LFunction_mul_mul_le_of_mem_closedBall χ₁ χ hχ₁ hχ
          hχ₁₂ hs
      have hneg : (riemannZeta (β₁ : ℂ) * P (β₁ : ℂ)).re ≤ 0 := by
        dsimp only [P]
        rw [hzero₁, zero_mul, zero_mul, mul_zero, zero_re]
      have hB0_ge1 : (1 : ℝ) ≤ 343 * ((q₁ : ℝ) * q) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (q₁ : ℝ) * q := by nlinarith
        nlinarith
      have hres := estermann_residue_lower_bound hP_diff ha_nn
        (DirichletCharacter.zetaMulPairCoeffs_one χ₁ χ)
        (fun s hs ↦ by
          simpa [P, mul_assoc] using DirichletCharacter.LSeriesHasSum_zetaMulPairCoeffs χ₁ χ hs)
        hB0_ge1 hP_bd hδ0 hδ16 hβ₁_lo hβ₁_lt hneg
      have hpow_split : (120 * (343 * ((q₁ : ℝ) * q) ^ 2)) ^ (4 * δ) =
          (41160 * (q₁ : ℝ) ^ 2) ^ (4 * δ) * (q : ℝ) ^ (8 * δ) := by
        have h1 : 120 * (343 * ((q₁ : ℝ) * q) ^ 2) = (41160 * (q₁ : ℝ) ^ 2) * (q : ℝ) ^ 2 := by
          ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le]
        congr 2; push_cast; ring
      rw [hpow_split] at hres
      have hP1_le : (P 1).re ≤ (2 + Real.log q₁) * (2 + Real.log ((q₁ : ℝ) * q)) *
          ‖χ.LFunction 1‖ := by
        have h1 : (P 1).re ≤ ‖P 1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have h2 : ‖χ₁.LFunction 1‖ ≤ 2 + Real.log q₁ := by
          linarith [DirichletCharacter.norm_LFunction_one_le_one_add_log χ₁ hχ₁]
        have h3 : ‖(χ₁.mul χ).LFunction 1‖ ≤ 2 + Real.log ((q₁ : ℝ) * q) := by
          have h0 := DirichletCharacter.norm_LFunction_one_le_one_add_log (χ₁.mul χ) hχ₁₂
          have hlcm_pos : (0 : ℝ) < Nat.lcm q₁ q :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q)))
          have hlcm_le : (Nat.lcm q₁ q : ℝ) ≤ (q₁ : ℝ) * q := by
            exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q))
              (Nat.lcm_dvd_mul q₁ q)
          linarith [Real.log_le_log hlcm_pos hlcm_le]
        have hprod : ‖P 1‖ = (‖χ₁.LFunction 1‖ * ‖(χ₁.mul χ).LFunction 1‖) * ‖χ.LFunction 1‖ := by
          simp only [P, norm_mul]; ring
        rw [hprod] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul h2 h3 (norm_nonneg _) hlog1_pos.le) (norm_nonneg _))
      have hlog_bd : 2 + Real.log ((q₁ : ℝ) * q) ≤ K₂ * (q : ℝ) ^ (ε / 2) := by
        rw [Real.log_mul hq₁_pos.ne' hq_pos.ne']
        have hqpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (ε / 2) := Real.one_le_rpow h1q (by positivity)
        have hlogq := log_le_rpow_div (ε / 2) (by positivity) h1q
        have hdiv_eq : (q : ℝ) ^ (ε / 2) / (ε / 2) = (2 / ε) * (q : ℝ) ^ (ε / 2) := by ring
        rw [hdiv_eq] at hlogq
        have h21 : 2 + Real.log q₁ ≤ (2 + Real.log q₁) * (q : ℝ) ^ (ε / 2) :=
          le_mul_of_one_le_right hlog1_pos.le hqpow1
        dsimp only [K₂]; linarith
      have hlog12_pos : 0 < 2 + Real.log ((q₁ : ℝ) * q) := by
        have : 1 ≤ (q₁ : ℝ) * q := by nlinarith
        linarith [Real.log_nonneg this]
      have hpow_le : (q : ℝ) ^ (-ε) ≤ ((q : ℝ) ^ (8 * δ) * (q : ℝ) ^ (ε / 2))⁻¹ := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le h1q (by linarith)
      have hC_le : C ≤ (1 - β₁) / (K₁ * K₂) := min_le_right _ _
      have hlow : C * (q : ℝ) ^ (-ε) ≤
          (1 - β₁) / (2 * Real.exp (2 * δ) *
            ((41160 * (q₁ : ℝ) ^ 2) ^ (4 * δ) * (q : ℝ) ^ (8 * δ))) /
            ((2 + Real.log q₁) * (2 + Real.log ((q₁ : ℝ) * q))) := by
        calc
          C * (q : ℝ) ^ (-ε)
            ≤ ((1 - β₁) / (K₁ * K₂)) * ((q : ℝ) ^ (8 * δ) * (q : ℝ) ^ (ε / 2))⁻¹ :=
              mul_le_mul hC_le hpow_le (by positivity) (by positivity)
          _ = (1 - β₁) / (K₁ * (q : ℝ) ^ (8 * δ) * (K₂ * (q : ℝ) ^ (ε / 2))) := by field_simp
          _ ≤ (1 - β₁) / (K₁ * (q : ℝ) ^ (8 * δ) * (2 + Real.log ((q₁ : ℝ) * q))) := by
              exact div_le_div_of_nonneg_left (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
          _ = (1 - β₁) / (2 * Real.exp (2 * δ) *
                ((41160 * (q₁ : ℝ) ^ 2) ^ (4 * δ) * (q : ℝ) ^ (8 * δ))) /
                ((2 + Real.log q₁) * (2 + Real.log ((q₁ : ℝ) * q))) := by
              dsimp only [K₁]; field_simp
      exact hlow.trans ((div_le_iff₀ (mul_pos hlog1_pos hlog12_pos)).mpr
        (by linarith [hres, hP1_le]))
  · -- Case A: no primitive quadratic character has a real zero in `[1 - δ, 1)`.
    let C : ℝ := δ / (2 * Real.exp (2 * δ) * (840 : ℝ) ^ (4 * δ))
    refine ⟨C, by positivity, fun q _ χ hprim hχ hquad ↦ ?_⟩
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq_pos : (0 : ℝ) < q := by positivity
    have hnozero : ∀ σ ∈ Set.Ico (1 - δ) 1, χ.LFunction (σ : ℂ) ≠ 0 := by
      intro σ hσ h0
      exact hex ⟨q, inferInstance, χ, σ, hprim, hχ, hquad, hσ.1, hσ.2, h0⟩
    have hLpos : (0 : ℂ) < χ.LFunction ((1 - δ : ℝ) : ℂ) :=
      DirichletCharacter.LFunction_pos_of_forall_ne_zero hquad hχ hnozero
    have hζneg : riemannZeta ((1 - δ : ℝ) : ℂ) < 0 :=
      TauCeti.riemannZeta_lt_zero (by linarith) (by linarith)
    have hneg : (riemannZeta ((1 - δ : ℝ) : ℂ) * χ.LFunction ((1 - δ : ℝ) : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta ((1 - δ : ℝ) : ℂ) * χ.LFunction ((1 - δ : ℝ) : ℂ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hζneg.le hLpos.le
      exact (Complex.le_def.mp hmul).1
    have hP_bd : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) := by
      intro s hs
      have hdist : ‖s - 2‖ ≤ 3 / 2 := mem_closedBall_iff_norm.mp hs
      have hre : (1 / 2 : ℝ) ≤ s.re := by
        have h1 := (Complex.abs_re_le_norm (s - 2)).trans hdist
        simp only [sub_re, re_ofNat] at h1
        linarith [(abs_le.mp h1).1]
      have hnorm : ‖s‖ ≤ 7 / 2 := by
        calc
          ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
          _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ 3 / 2 + 2 := by norm_num; linarith
          _ = 7 / 2 := by ring
      have hb := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < s.re)
      refine hb.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < s.re)]
      nlinarith
    have ha_nn : ∀ n : ℕ, (χ.zetaMul n).im = 0 ∧ 0 ≤ (χ.zetaMul n).re := fun n ↦ by
      have h := DirichletCharacter.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hquad) n
      exact ⟨(Complex.le_def.mp h).2.symm, (Complex.le_def.mp h).1⟩
    have hres := estermann_residue_lower_bound (DirichletCharacter.differentiable_LFunction hχ)
      ha_nn χ.isMultiplicative_zetaMul.map_one
      (fun s hs ↦ DirichletCharacter.LSeriesHasSum_zetaMul χ hs)
      (by linarith : (1 : ℝ) ≤ 7 * q) hP_bd hδ0 hδ16 le_rfl (by linarith) hneg
    have h1sub : 1 - (1 - δ) = δ := by ring
    have h120 : (120 * (7 * (q : ℝ))) ^ (4 * δ) = (840 : ℝ) ^ (4 * δ) * (q : ℝ) ^ (4 * δ) := by
      rw [show 120 * (7 * (q : ℝ)) = 840 * (q : ℝ) by ring,
        Real.mul_rpow (by norm_num) hq_pos.le]
    rw [h1sub, h120] at hres
    have hpow_le : (q : ℝ) ^ (-ε) ≤ (q : ℝ) ^ (-(4 * δ)) :=
      Real.rpow_le_rpow_of_exponent_le h1q (by linarith)
    calc
      C * (q : ℝ) ^ (-ε) ≤ C * (q : ℝ) ^ (-(4 * δ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = δ / (2 * Real.exp (2 * δ) * ((840 : ℝ) ^ (4 * δ) * (q : ℝ) ^ (4 * δ))) := by
          dsimp only [C]; rw [Real.rpow_neg hq_pos.le]; field_simp
      _ ≤ (χ.LFunction 1).re := hres
      _ ≤ ‖χ.LFunction 1‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- **Siegel's lower bound for `L(1, χ)`.**
For every `ε > 0`, there is `C > 0` such that every nonprincipal quadratic Dirichlet character
`χ` modulo `q` (primitive or imprimitive) satisfies `C * q ^ (-ε) ≤ ‖χ.LFunction 1‖`. -/
theorem exists_siegel_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.IsQuadratic → C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_siegel_primitive_lower_bound (ε := ε / 2) (by positivity)
  obtain ⟨A, hA_pos, hA⟩ :=
    DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow (δ := 1) (ε := ε / 2)
      zero_lt_one (by positivity)
  refine ⟨C₀ / A, div_pos hC₀_pos hA_pos, fun q _ χ hχ hquad ↦ ?_⟩
  let hnc : NeZero χ.conductor :=
    ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) χ.conductor_dvd_level⟩
  let χ₀ := χ.primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne : χ₀ ≠ 1 := by
    intro h1
    dsimp only [χ₀] at h1
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
  have hχ₀_quad : χ₀.IsQuadratic := by
    rw [← DirichletCharacter.isQuadratic_changeLevel_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
    exact hquad
  have hlow0 := @hC₀ χ.conductor hnc χ₀ hprim hχ₀_ne hχ₀_quad
  have hcomp := (@hA χ.conductor q hnc _ χ₀ χ.conductor_dvd_level 1 (by simp) (Or.inl hχ₀_ne)).2
  rw [χ.changeLevel_primitiveCharacter] at hcomp
  have hcond_pos : (0 : ℝ) < χ.conductor := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnc.out)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hcond_le : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hq_pow : (q : ℝ) ^ (-(ε / 2)) ≤ (χ.conductor : ℝ) ^ (-(ε / 2)) :=
    Real.rpow_le_rpow_of_nonpos hcond_pos hcond_le (by linarith)
  have hstep1 : C₀ * (q : ℝ) ^ (-(ε / 2)) ≤ ‖χ.LFunction 1‖ * (A * (q : ℝ) ^ (ε / 2)) := by
    rw [mul_comm ‖χ.LFunction 1‖]
    exact (mul_le_mul_of_nonneg_left hq_pow hC₀_pos.le).trans (hlow0.trans hcomp)
  have hmul_pow : (q : ℝ) ^ (-ε) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hdiv : (C₀ / A) * (q : ℝ) ^ (-ε) * (A * (q : ℝ) ^ (ε / 2)) =
      C₀ * (q : ℝ) ^ (-(ε / 2)) := by
    rw [← hmul_pow]; field_simp
  have hpos_fac : 0 < A * (q : ℝ) ^ (ε / 2) := by positivity
  exact le_of_mul_le_mul_right (hdiv.symm ▸ hstep1) hpos_fac

/-- **Siegel's real-zero gap.**
For every `ε > 0`, there is `C > 0` such that no nonprincipal quadratic Dirichlet character `χ`
modulo `q` vanishes at any real point `σ ≥ 1 - C * q ^ (-ε)`. -/
theorem exists_siegel_real_zero_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.IsQuadratic → ∀ σ : ℝ, 1 - C * (q : ℝ) ^ (-ε) ≤ σ →
        χ.LFunction (σ : ℂ) ≠ 0 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_siegel_lower_bound (ε := ε / 2) (by positivity)
  let K : ℝ := 2 + 4 / ε
  have hK_pos : 0 < K := by positivity
  let C : ℝ := min (1 / (4 * K)) (C₁ / (48 * K ^ 2))
  refine ⟨C, lt_min (by positivity) (by positivity), fun q _ χ hχ hquad σ hσ h0 ↦ ?_⟩
  by_cases hge1 : 1 ≤ σ
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hge1) h0
  push Not at hge1
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_le : Real.log q + 2 ≤ K * (q : ℝ) ^ (ε / 4) := by
    have h1 := log_le_rpow_div (ε / 4) (by positivity) h1q
    have hdiv_eq : (q : ℝ) ^ (ε / 4) / (ε / 4) = (4 / ε) * (q : ℝ) ^ (ε / 4) := by ring
    rw [hdiv_eq] at h1
    have h2 : (2 : ℝ) ≤ 2 * (q : ℝ) ^ (ε / 4) :=
      le_mul_of_one_le_right zero_le_two (Real.one_le_rpow h1q (by positivity))
    dsimp only [K]; linarith
  have hσ_lo : 1 - 1 / (4 * (Real.log q + 2)) ≤ σ := by
    have hC_le : C ≤ 1 / (4 * K) := min_le_left _ _
    have hpow_le : (q : ℝ) ^ (-ε) ≤ (q : ℝ) ^ (-(ε / 4)) :=
      Real.rpow_le_rpow_of_exponent_le h1q (by linarith)
    have hstep : C * (q : ℝ) ^ (-ε) ≤ 1 / (4 * (Real.log q + 2)) := by
      calc
        C * (q : ℝ) ^ (-ε) ≤ (1 / (4 * K)) * (q : ℝ) ^ (-(ε / 4)) :=
          mul_le_mul hC_le hpow_le (by positivity) (by positivity)
        _ = 1 / (4 * (K * (q : ℝ) ^ (ε / 4))) := by
            rw [Real.rpow_neg hq_pos.le]; field_simp
        _ ≤ 1 / (4 * (Real.log q + 2)) := by
            refine div_le_div_of_nonneg_left zero_le_one (by linarith [Real.log_nonneg h1q]) ?_
            linarith
    linarith
  let f : ℝ → ℂ := fun t ↦ χ.LFunction (t : ℂ)
  have hf_diff : ∀ t ∈ Set.Icc σ 1, HasDerivAt f (deriv χ.LFunction (t : ℂ)) t := fun t _ ↦ by
    have hd := (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt
    simpa [f] using hd.comp_ofReal
  have hf_bd : ∀ t ∈ Set.Icc σ 1, ‖deriv χ.LFunction (t : ℂ)‖ ≤ 24 * (Real.log q + 2) ^ 2 := by
    intro t ht
    exact norm_deriv_LFunction_le_of_near_one hχ (hσ_lo.trans ht.1) ht.2
  have hmvt : ‖f 1 - f σ‖ ≤ (24 * (Real.log q + 2) ^ 2) * ‖(1 : ℝ) - σ‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun t ↦ deriv χ.LFunction (t : ℂ))
      (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf_bd (convex_Icc σ 1)
      (Set.left_mem_Icc.mpr hge1.le) (Set.right_mem_Icc.mpr hge1.le)
  have hf_norm : ‖χ.LFunction 1‖ ≤ (24 * (Real.log q + 2) ^ 2) * (1 - σ) := by
    simpa [f, h0, Real.norm_of_nonneg (sub_pos.mpr hge1).le] using hmvt
  have hL1_low := hC₁ q χ hχ hquad
  have hlog_sq : (Real.log q + 2) ^ 2 ≤ K ^ 2 * (q : ℝ) ^ (ε / 2) := by
    calc
      (Real.log q + 2) ^ 2 ≤ (K * (q : ℝ) ^ (ε / 4)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg h1q]) hlog_le 2
      _ = K ^ 2 * ((q : ℝ) ^ (ε / 4)) ^ 2 := by ring
      _ = K ^ 2 * (q : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hq_pos.le]
          push_cast; ring_nf
  have h1sub : 1 - σ ≤ C * (q : ℝ) ^ (-ε) := by linarith
  have hC_le : C ≤ C₁ / (48 * K ^ 2) := min_le_right _ _
  have hpow_mul : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (-ε) = (q : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hupper : ‖χ.LFunction 1‖ ≤ (C₁ / 2) * (q : ℝ) ^ (-(ε / 2)) := by
    calc
      ‖χ.LFunction 1‖ ≤ (24 * (Real.log q + 2) ^ 2) * (1 - σ) := hf_norm
      _ ≤ (24 * (K ^ 2 * (q : ℝ) ^ (ε / 2))) * (C * (q : ℝ) ^ (-ε)) :=
          mul_le_mul (by linarith) h1sub (by linarith) (by positivity)
      _ ≤ (24 * (K ^ 2 * (q : ℝ) ^ (ε / 2))) * ((C₁ / (48 * K ^ 2)) * (q : ℝ) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (by positivity))
            (by positivity)
      _ = (C₁ / 2) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (-ε)) := by field_simp; ring
      _ = (C₁ / 2) * (q : ℝ) ^ (-(ε / 2)) := by rw [hpow_mul]
  have hpos_rhs : 0 < C₁ * (q : ℝ) ^ (-(ε / 2)) := by positivity
  linarith

/-- **Full zero-free region for Dirichlet `L`-functions (de la Vallée Poussin + Siegel).**
For every `ε > 0`, there is `c > 0` such that every nonprincipal Dirichlet character `χ` modulo `q`
has no zeros in `Re s ≥ 1 - min (c / (log (q * (|Im s| + 3)) + 2)) (c * q ^ (-ε))`. -/
theorem exists_LFunction_zeroFree_region_siegel {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - min (c / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2)) (c * (q : ℝ) ^ (-ε)) ≤ s.re →
        χ.LFunction s ≠ 0 := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_LFunction_zeroFree_region
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_siegel_real_zero_gap hε
  let c : ℝ := min c₁ c₂
  refine ⟨c, lt_min hc₁_pos hc₂_pos, fun q _ χ hχ s hs ↦ ?_⟩
  by_cases hcond : ¬ χ.IsQuadratic ∨ s.im ≠ 0
  · refine hc₁ q χ hχ s ?_ hcond
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hlog_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 3)) + 2 := by
      have : 1 ≤ (q : ℝ) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
      linarith [Real.log_nonneg this]
    have hc_le : c / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤
        c₁ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlog_pos.le
    linarith [min_le_left (c / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2)) (c * (q : ℝ) ^ (-ε))]
  · push Not at hcond
    obtain ⟨hquad, him0⟩ := hcond
    have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hs_eq]
    refine hc₂ q χ hχ hquad s.re ?_
    have hc_le : c * (q : ℝ) ^ (-ε) ≤ c₂ * (q : ℝ) ^ (-ε) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith [min_le_right (c / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2))
      (c * (q : ℝ) ^ (-ε))]

end MeasureTheory.PolynomialSiegelWalfisz
