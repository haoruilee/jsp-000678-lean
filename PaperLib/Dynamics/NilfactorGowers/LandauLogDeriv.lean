module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# Landau's Local Log-Derivative Bound and Elementary Zeta/L-Function Bounds

This module establishes Landau's local logarithmic-derivative estimate via Blaschke products,
Borel–Carathéodory, Cauchy's derivative estimate, and Jensen's inequality, together with
elementary polynomial growth bounds for `riemannZeta₀` and `riemannZeta₁`, reciprocal bounds
for `L(s, χ)` and `ζ(s)` on `Re s > 1`, and logarithmic-derivative bounds in the half-plane
of absolute convergence.

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound`: Landau's local log-derivative
  decomposition on `closedBall s₀ (R / 4)` with explicit error `50 * M / R`.
- `MeasureTheory.PolynomialSiegelWalfisz.norm_logDeriv_le_of_zeroFree`: uniform log-derivative
  bound on zero-free subdisks.
- `MeasureTheory.PolynomialSiegelWalfisz.neg_re_logDeriv_le_sub_sum_of_re_le`: real-part
  upper bound retaining any finite subset of zeros in `closedBall s₀ (R / 2)`.
- `MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le` and
  `MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le`: explicit polynomial bounds on
  `0 < s.re`.
- `MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le` and
  `MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le`: reciprocal bounds on
  `1 < s.re`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add` and
  `MeasureTheory.PolynomialSiegelWalfisz.norm_logDeriv_trivChar_sub_riemannZeta_le`:
  logarithmic derivative bounds on `1 < s.re`.
-/

public section

open Complex ComplexConjugate Finset Filter MeasureTheory Metric Real Set Topology

namespace MeasureTheory.PolynomialSiegelWalfisz

/-! ### Part 1: Blaschke Factors and Landau's Local Log-Derivative Bound -/

private noncomputable def blaschkeFactor (s₀ ρ : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))

private lemma blaschke_denom_norm_ge {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) :
    R ^ 2 / 2 ≤ ‖(R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)‖ := by
  have hρ' : ‖ρ - s₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hρ
  have hz' : ‖z - s₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hmul : ‖conj (ρ - s₀) * (z - s₀)‖ ≤ R ^ 2 / 2 := by
    rw [norm_mul, Complex.norm_conj]
    calc
      ‖ρ - s₀‖ * ‖z - s₀‖ ≤ (R / 2) * R := mul_le_mul hρ' hz' (norm_nonneg _) (by positivity)
      _ = R ^ 2 / 2 := by ring
  have htri := norm_sub_norm_le ((R : ℂ) ^ 2) (conj (ρ - s₀) * (z - s₀))
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at htri
  linarith

private lemma blaschke_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) :
    (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have hle := blaschke_denom_norm_ge hR hρ hz
  rw [h0, norm_zero] at hle
  nlinarith [sq_pos_of_pos hR]

private lemma analyticAt_blaschkeFactor {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) :
    AnalyticAt ℂ (blaschkeFactor s₀ ρ R) z := by
  unfold blaschkeFactor
  refine (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div ?_
    (blaschke_denom_ne_zero hR hρ hz)
  exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

private lemma norm_blaschkeFactor_eq_one_of_mem_sphere {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ sphere s₀ R) :
    ‖blaschkeFactor s₀ ρ R z‖ = 1 := by
  have hz' : ‖z - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have hden := blaschke_denom_ne_zero hR hρ (sphere_subset_closedBall hz)
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set w : ℂ := z - s₀
    set a : ℂ := ρ - s₀
    have hzr : z - ρ = w - a := by simp only [w, a]; ring
    rw [hzr]
    have hmul_conj : w * conj w = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz']
      norm_cast
    have h1 : Complex.normSq ((R : ℂ) * (w - a)) =
        (((R : ℂ) * (w - a)) * conj ((R : ℂ) * (w - a))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - conj a * w) =
        (((R : ℂ) ^ 2 - conj a * w) * conj ((R : ℂ) ^ 2 - conj a * w)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [h1, h2]
    congr 1
    simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    linear_combination ((R : ℂ) ^ 2 - a * conj a) * hmul_conj
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_blaschkeFactor_center_le_one {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) :
    ‖blaschkeFactor s₀ ρ R s₀‖ ≤ 1 := by
  have hρ' : ‖ρ - s₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hρ
  unfold blaschkeFactor
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hR.le, norm_sub_rev s₀ ρ]
  rw [div_le_one (sq_pos_of_pos hR)]
  nlinarith

private lemma blaschkeFactor_eq_zero_iff {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) :
    blaschkeFactor s₀ ρ R z = 0 ↔ z = ρ := by
  have hden := blaschke_denom_ne_zero hR hρ hz
  unfold blaschkeFactor
  simp only [div_eq_zero_iff, hden, or_false, mul_eq_zero, Complex.ofReal_eq_zero, hR.ne',
    false_or, sub_eq_zero]

private lemma meromorphicOrderAt_blaschkeFactor {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) :
    meromorphicOrderAt (blaschkeFactor s₀ ρ R) z = if z = ρ then (1 : ℤ) else (0 : ℤ) := by
  have hden_ne : (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀) ≠ 0 := blaschke_denom_ne_zero hR hρ hz
  have hden_an : AnalyticAt ℂ (fun w ↦ (R : ℂ) ^ 2 - conj (ρ - s₀) * (w - s₀)) z :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  split_ifs with hzr
  · subst hzr
    have hq_an : AnalyticAt ℂ (fun w ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj (z - s₀) * (w - s₀))) z :=
      analyticAt_const.div hden_an hden_ne
    have hq_ne : (R : ℂ) / ((R : ℂ) ^ 2 - conj (z - s₀) * (z - s₀)) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hden_ne
    refine (meromorphicOrderAt_eq_int_iff (analyticAt_blaschkeFactor hR hρ hz).meromorphicAt).mpr ?_
    refine ⟨fun w ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj (z - s₀) * (w - s₀)), hq_an, hq_ne, ?_⟩
    filter_upwards with w
    simp only [blaschkeFactor, zpow_one, smul_eq_mul]
    ring
  · exact (analyticAt_blaschkeFactor hR hρ hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      ((blaschkeFactor_eq_zero_iff hR hρ hz).not.mpr hzr)

private lemma logDeriv_blaschkeFactor {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ R) (hzρ : z ≠ ρ) :
    logDeriv (blaschkeFactor s₀ ρ R) z =
      (z - ρ)⁻¹ + conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)) := by
  have hden_ne := blaschke_denom_ne_zero hR hρ hz
  have hnum_ne : (R : ℂ) * (z - ρ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hzρ)
  have hnum_d : HasDerivAt (fun w ↦ (R : ℂ) * (w - ρ)) (R : ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const ρ).const_mul (R : ℂ)
  have hden_d : HasDerivAt (fun w ↦ (R : ℂ) ^ 2 - conj (ρ - s₀) * (w - s₀))
      (-conj (ρ - s₀)) z := by
    have h1 : HasDerivAt (fun w ↦ conj (ρ - s₀) * (w - s₀)) (conj (ρ - s₀) * 1) z :=
      ((hasDerivAt_id z).sub_const s₀).const_mul (conj (ρ - s₀))
    have h2 : HasDerivAt (fun w ↦ (R : ℂ) ^ 2 - conj (ρ - s₀) * (w - s₀))
        (0 - conj (ρ - s₀) * 1) z := (hasDerivAt_const z ((R : ℂ) ^ 2)).fun_sub h1
    simpa using h2
  have hlog : logDeriv (blaschkeFactor s₀ ρ R) z =
      logDeriv (fun w ↦ (R : ℂ) * (w - ρ)) z -
        logDeriv (fun w ↦ (R : ℂ) ^ 2 - conj (ρ - s₀) * (w - s₀)) z :=
    logDeriv_div z hnum_ne hden_ne hnum_d.differentiableAt hden_d.differentiableAt
  rw [hlog, logDeriv_apply, logDeriv_apply, hnum_d.deriv, hden_d.deriv]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp
  ring

private lemma norm_blaschke_error_term_le {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ closedBall s₀ (R / 2)) (hz : z ∈ closedBall s₀ (R / 4)) :
    ‖conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))‖ ≤ 1 / R := by
  have hρ' : ‖ρ - s₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hρ
  have hzR : z ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hz
  have hden := blaschke_denom_norm_ge hR hρ hzR
  rw [norm_div, Complex.norm_conj]
  calc
    ‖ρ - s₀‖ / ‖(R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)‖
      ≤ (R / 2) / (R ^ 2 / 2) := div_le_div₀ (by positivity) hρ' (by positivity) hden
    _ = 1 / R := by field_simp

private lemma one_half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma logDeriv_eq_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    logDeriv f z = logDeriv g z := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-- **Landau's local logarithmic-derivative bound.** Let `f` be analytic on `closedBall s₀ R`
(`R > 0`), with `f s₀ ≠ 0` and `‖f z‖ ≤ exp M * ‖f s₀‖` on `closedBall s₀ R` (`M > 0`).
Then at every `z ∈ closedBall s₀ (R / 4)` with `f z ≠ 0`, subtracting the pole sum over the
zeros of `f` in `closedBall s₀ (R / 2)` (counted with multiplicity) leaves norm at most
`50 * M / R`. -/
theorem landau_logDeriv_bound {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall s₀ R))
    (hfs₀ : f s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    ∀ z ∈ closedBall s₀ (R / 4), f z ≠ 0 →
      ‖logDeriv f z -
        ∑ᶠ ρ, (MeromorphicOn.divisor f (closedBall s₀ (R / 2)) ρ : ℂ) / (z - ρ)‖ ≤
          50 * M / R := by
  classical
  let D := MeromorphicOn.divisor f (closedBall s₀ (R / 2))
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (R / 2))
  let S : Finset ℂ := hD_fin.toFinset
  have hhalf_sub : closedBall s₀ (R / 2) ⊆ closedBall s₀ R :=
    closedBall_subset_closedBall (by linarith)
  have hf_half : AnalyticOnNhd ℂ f (closedBall s₀ (R / 2)) := hf.mono hhalf_sub
  have hD_nonneg : ∀ ρ, 0 ≤ D ρ := fun ρ ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_half ρ
  have hS_mem : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (R / 2) := fun ρ hρ ↦
    D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρ)
  have hD_nat : ∀ ρ ∈ S, ((D ρ).toNat : ℤ) = D ρ := fun ρ _ ↦ Int.toNat_of_nonneg (hD_nonneg ρ)
  let B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (blaschkeFactor s₀ ρ R z) ^ (D ρ).toNat
  have hB_an : AnalyticOnNhd ℂ B (closedBall s₀ R) := fun z hz ↦ by
    refine Finset.analyticAt_fun_prod S fun ρ hρ ↦ ?_
    exact (analyticAt_blaschkeFactor hR (hS_mem ρ hρ) hz).pow _
  have hB_order : ∀ z ∈ closedBall s₀ R,
      meromorphicOrderAt B z = (if z ∈ closedBall s₀ (R / 2) then D z else 0 : ℤ) := by
    intro z hz
    have hprod : meromorphicOrderAt B z =
        ∑ ρ ∈ S, meromorphicOrderAt (fun w ↦ (blaschkeFactor s₀ ρ R w) ^ (D ρ).toNat) z := by
      refine meromorphicOrderAt_fun_prod fun ρ hρ ↦
        ((analyticAt_blaschkeFactor hR (hS_mem ρ hρ) hz).pow _).meromorphicAt
    rw [hprod]
    have hterm : ∀ ρ ∈ S,
        meromorphicOrderAt (fun w ↦ (blaschkeFactor s₀ ρ R w) ^ (D ρ).toNat) z =
          if z = ρ then (D ρ : ℤ) else (0 : ℤ) := by
      intro ρ hρ
      have hpow_eq : (fun w ↦ (blaschkeFactor s₀ ρ R w) ^ (D ρ).toNat) =
          (blaschkeFactor s₀ ρ R) ^ (D ρ).toNat := rfl
      rw [hpow_eq,
        meromorphicOrderAt_pow (analyticAt_blaschkeFactor hR (hS_mem ρ hρ) hz).meromorphicAt,
        meromorphicOrderAt_blaschkeFactor hR (hS_mem ρ hρ) hz]
      split_ifs with hzr
      · rw [WithTop.coe_one, mul_one]
        exact_mod_cast hD_nat ρ hρ
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hzS : z ∈ S
    · have hz_half : z ∈ closedBall s₀ (R / 2) := hS_mem z hzS
      simp only [hz_half, ↓reduceIte]
      rw [Finset.sum_eq_single z]
      · simp
      · intro ρ _ hρz
        simp [Ne.symm hρz]
      · intro h; exact (h hzS).elim
    · have hDz0 : D z = 0 := by
        by_contra hne
        exact hzS ((Set.Finite.mem_toFinset hD_fin).mpr hne)
      rw [Finset.sum_eq_zero]
      · split_ifs <;> simp [hDz0]
      · intro ρ hρ
        have hne : z ≠ ρ := fun heq ↦ hzS (heq ▸ hρ)
        simp [hne]
  have hf_ne_top : ∀ z ∈ closedBall s₀ R, meromorphicOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_closedBall s₀ R).isConnected (nonempty_closedBall.mpr hR.le))
      ⟨s₀, mem_closedBall_self hR.le, hfs₀⟩ hz
  -- Factor `f = B * h` on `closedBall s₀ R`, with `h` analytic on `closedBall s₀ R` and
  -- zero-free on `closedBall s₀ (R / 2)`.
  let h : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ f z / B z) (closedBall s₀ R)
  have hqm : MeromorphicOn (fun z ↦ f z / B z) (closedBall s₀ R) :=
    hf.meromorphicOn.div hB_an.meromorphicOn
  have hhnf : MeromorphicNFOn h (closedBall s₀ R) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hh_order : ∀ z ∈ closedBall s₀ R,
      0 ≤ meromorphicOrderAt h z ∧ (z ∈ closedBall s₀ (R / 2) → meromorphicOrderAt h z = 0) := by
    intro z hz
    have hord_eq : meromorphicOrderAt h z = meromorphicOrderAt f z - meromorphicOrderAt B z := by
      dsimp only [h]
      rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz,
        fun_meromorphicOrderAt_div (hf z hz).meromorphicAt (hB_an z hz).meromorphicAt]
    rw [hord_eq, hB_order z hz]
    by_cases hzh : z ∈ closedBall s₀ (R / 2)
    · have hDf : (D z : WithTop ℤ) = meromorphicOrderAt f z := by
        rw [hf_half.meromorphicOn.divisor_apply hzh, WithTop.coe_untop₀_of_ne_top (hf_ne_top z hz)]
      simp only [hzh, ↓reduceIte, hDf]
      lift meromorphicOrderAt f z to ℤ using (hf_ne_top z hz) with n hn
      simp
    · simp only [hzh, ↓reduceIte, WithTop.coe_zero, sub_zero]
      exact ⟨(hf z hz).meromorphicOrderAt_nonneg, False.elim⟩
  have hh_an : AnalyticOnNhd ℂ h (closedBall s₀ R) := fun z hz ↦
    (hhnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hh_order z hz).1
  have hh_ne_half : ∀ z ∈ closedBall s₀ (R / 2), h z ≠ 0 := fun z hz ↦
    (hhnf (hhalf_sub hz)).meromorphicOrderAt_eq_zero_iff.mp ((hh_order z (hhalf_sub hz)).2 hz)
  have hf_eq_Bh : ∀ z ∈ closedBall s₀ R, f z = B z * h z := by
    intro z hz
    have hB_nt : meromorphicOrderAt B z ≠ ⊤ := by
      rw [hB_order z hz]; exact WithTop.coe_ne_top
    have hge : f =ᶠ[𝓝[≠] z] fun w ↦ B w * h w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hB_an z hz).meromorphicAt).mp hB_nt]
        with w hqw hBw
      have hqw' : h w = f w / B w := hqw
      rw [mul_comm (B w), hqw', div_mul_cancel₀ _ hBw]
    exact (((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hB_an z hz).mul (hh_an z hz)).continuousAt).mp hge).eq_of_nhds
  -- Bound `‖h z‖ ≤ exp M * ‖h s₀‖` on `closedBall s₀ R` via maximum modulus.
  have hB_sphere : ∀ z ∈ sphere s₀ R, ‖B z‖ = 1 := by
    intro z hz
    dsimp only [B]
    rw [norm_prod]
    exact Finset.prod_eq_one fun ρ hρ ↦ by
      rw [norm_pow, norm_blaschkeFactor_eq_one_of_mem_sphere hR (hS_mem ρ hρ) hz, one_pow]
  have hB_s₀_le : ‖B s₀‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_blaschkeFactor_center_le_one hR (hS_mem ρ hρ))
  have hh_s₀_ne : h s₀ ≠ 0 := hh_ne_half s₀ (mem_closedBall_self (by positivity))
  have hfs₀_le_hs₀ : ‖f s₀‖ ≤ ‖h s₀‖ := by
    rw [hf_eq_Bh s₀ (mem_closedBall_self hR.le), norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hB_s₀_le
  have hh_sphere : ∀ z ∈ sphere s₀ R, ‖h z‖ ≤ Real.exp M * ‖h s₀‖ := by
    intro z hz
    have hfz := hbound z (sphere_subset_closedBall hz)
    rw [hf_eq_Bh z (sphere_subset_closedBall hz), norm_mul, hB_sphere z hz, one_mul] at hfz
    exact hfz.trans (mul_le_mul_of_nonneg_left hfs₀_le_hs₀ (Real.exp_pos M).le)
  have hh_closedBall : ∀ z ∈ closedBall s₀ R, ‖h z‖ ≤ Real.exp M * ‖h s₀‖ := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨(hh_an.mono ball_subset_closedBall).differentiableOn,
        hh_an.continuousOn.mono closure_ball_subset_closedBall⟩
      (fun w hw ↦ hh_sphere w (frontier_ball_subset_sphere hw)) ?_
    rwa [closure_ball s₀ hR.ne']
  -- Construct a holomorphic logarithm `G` of `h / h s₀` on `ball s₀ (R / 2)` with `G s₀ = 0`.
  have hhalf_pos : 0 < R / 2 := half_pos hR
  have hsc : IsSimplyConnected (ball s₀ (R / 2)) := by
    have : ContractibleSpace (ball s₀ (R / 2)) := Metric.contractibleSpace_ball hhalf_pos
    exact SimplyConnectedSpace.ofContractible _
  have hdiv_diff : DifferentiableOn ℂ (fun z ↦ h z / h s₀) (ball s₀ (R / 2)) :=
    ((hh_an.mono (ball_subset_closedBall.trans hhalf_sub)).differentiableOn).div_const _
  have hdiv_ne : (0 : ℂ) ∉ (fun z ↦ h z / h s₀) '' ball s₀ (R / 2) := by
    rintro ⟨w, hw, hw0⟩
    exact hh_ne_half w (ball_subset_closedBall hw) ((div_eq_zero_iff.mp hw0).resolve_right hh_s₀_ne)
  obtain ⟨logBr, hLd, hLexp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hdiv_diff hdiv_ne
  let G : ℂ → ℂ := fun z ↦ logBr z - logBr s₀
  have hGd : DifferentiableOn ℂ G (ball s₀ (R / 2)) := hLd.sub_const _
  have hG0 : G s₀ = 0 := sub_self _
  have hGexp : ∀ z ∈ ball s₀ (R / 2), Complex.exp (G z) = h z / h s₀ := by
    intro z hz
    have hL0 : Complex.exp (logBr s₀) = 1 := by
      simpa [div_self hh_s₀_ne] using hLexp (mem_ball_self hhalf_pos)
    dsimp only [G]
    rw [Complex.exp_sub, hL0, div_one]
    exact hLexp hz
  have hGre : ∀ z ∈ ball s₀ (R / 2), (G z).re ≤ M := by
    intro z hz
    have hne : ‖Complex.exp (G z)‖ ≤ Real.exp M := by
      rw [hGexp z hz, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hh_s₀_ne)).mpr
        (hh_closedBall z (hhalf_sub (ball_subset_closedBall hz)))
    rw [Complex.norm_exp] at hne
    exact Real.exp_le_exp.mp hne
  -- Borel–Carathéodory on `ball s₀ (R / 2)` gives `‖G w‖ ≤ 6 * M` on `closedBall s₀ (3 * R / 8)`.
  have hG_norm : ∀ w ∈ closedBall s₀ (3 * R / 8), ‖G w‖ ≤ 6 * M := by
    intro w hw
    have hw_norm : ‖w - s₀‖ ≤ 3 * R / 8 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hshift_diff : DifferentiableOn ℂ (fun u ↦ G (s₀ + u)) (ball 0 (R / 2)) := by
      intro u hu
      have hu' : s₀ + u ∈ ball s₀ (R / 2) := by simpa [mem_ball, dist_eq_norm] using hu
      exact ((hGd.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun u ↦ G (s₀ + u)) (ball 0 (R / 2)) {z | z.re ≤ M} := by
      intro u hu
      have hu' : s₀ + u ∈ ball s₀ (R / 2) := by simpa [mem_ball, dist_eq_norm] using hu
      exact hGre (s₀ + u) hu'
    have hmem : w - s₀ ∈ ball (0 : ℂ) (R / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hM hshift_diff hmaps hhalf_pos hmem
      (by simpa using hG0)
    simp only [add_sub_cancel] at hbc
    refine hbc.trans ?_
    have hden_pos : 0 < R / 2 - ‖w - s₀‖ := by linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  -- Cauchy's derivative estimate gives `‖deriv G z‖ ≤ 48 * M / R` on `closedBall s₀ (R / 4)`.
  have hG_deriv : ∀ z ∈ closedBall s₀ (R / 4), ‖deriv G z‖ ≤ 48 * M / R := by
    intro z hz
    have hsub : closedBall z (R / 8) ⊆ closedBall s₀ (3 * R / 8) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hz hw ⊢
      calc
        ‖w - s₀‖ = ‖(w - z) + (z - s₀)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - s₀‖ := norm_add_le _ _
        _ ≤ R / 8 + R / 4 := add_le_add hw hz
        _ = 3 * R / 8 := by ring
    have hball_sub : closedBall z (R / 8) ⊆ ball s₀ (R / 2) :=
      hsub.trans (closedBall_subset_ball (by linarith))
    have hdiff_cl : DiffContOnCl ℂ G (ball z (R / 8)) := by
      refine ⟨hGd.mono (ball_subset_closedBall.trans hball_sub), ?_⟩
      exact hGd.continuousOn.mono (closure_ball_subset_closedBall.trans hball_sub)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 8)
      hdiff_cl fun w hw ↦ hG_norm w (hsub (sphere_subset_closedBall hw))
    exact hcauchy.trans_eq (by ring)
  -- Jensen's inequality bounds the zero count `∑ ρ ∈ S, D ρ ≤ 2 * M`.
  have hcount : (∑ ρ ∈ S, ((D ρ).toNat : ℝ)) ≤ 2 * M := by
    have hf_div_an : AnalyticOnNhd ℂ (fun z ↦ f z / f s₀) (closedBall s₀ |R|) := by
      rw [abs_of_pos hR]
      exact fun z hz ↦ (hf z hz).div_const
    have hjen := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := R / 2) (R := R) (M := Real.exp M)
      (by rw [abs_of_pos hhalf_pos]; exact hhalf_pos)
      (by rw [abs_of_pos hhalf_pos, abs_of_pos hR]; linarith)
      (Real.one_le_exp hM.le) hf_div_an (div_self hfs₀ ▸ one_ne_zero)
      (fun z hz ↦ by
        rw [abs_of_pos hR] at hz
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hfs₀)]
        exact hbound z (sphere_subset_closedBall hz))
    rw [abs_of_pos hhalf_pos] at hjen
    have hdiv_eq : MeromorphicOn.divisor (fun z ↦ f z / f s₀) (closedBall s₀ (R / 2)) = D := by
      ext w
      by_cases hw : w ∈ closedBall s₀ (R / 2)
      · have hdiv_m : MeromorphicOn (fun z ↦ f z / f s₀) (closedBall s₀ (R / 2)) :=
          fun z hz ↦ ((hf_half z hz).div_const).meromorphicAt
        rw [MeromorphicOn.divisor_apply hdiv_m hw,
          MeromorphicOn.divisor_apply hf_half.meromorphicOn hw]
        have hconst : meromorphicOrderAt (fun _ : ℂ ↦ (f s₀)⁻¹) w = 0 :=
          analyticAt_const.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (inv_ne_zero hfs₀)
        have hmul : (fun z ↦ f z / f s₀) = fun z ↦ f z * (f s₀)⁻¹ := by
          funext z; rw [div_eq_mul_inv]
        rw [hmul, fun_meromorphicOrderAt_mul (hf_half w hw).meromorphicAt
          analyticAt_const.meromorphicAt, hconst, add_zero]
      · simp [D, hw]
    rw [hdiv_eq, div_self hfs₀, norm_one, div_one, Real.log_exp] at hjen
    have hRdiv : R / (R / 2) = 2 := by field_simp
    rw [hRdiv] at hjen
    have hsum_eq : (∑ ρ ∈ S, ((D ρ).toNat : ℝ)) = ((∑ᶠ ρ, D ρ : ℤ) : ℝ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S)
        (fun x hx ↦ (Set.Finite.mem_toFinset hD_fin).mpr hx)]
      push_cast
      exact Finset.sum_congr rfl fun ρ hρ ↦ by exact_mod_cast hD_nat ρ hρ
    rw [hsum_eq]
    refine hjen.trans ?_
    rw [div_le_iff₀ (by linarith [one_half_lt_log_two])]
    nlinarith [one_half_lt_log_two]
  -- Assemble the bound on `logDeriv f z` at `z ∈ closedBall s₀ (R / 4)` with `f z ≠ 0`.
  intro z hz hfz
  have hz_half : z ∈ ball s₀ (R / 2) := closedBall_subset_ball (by linarith) hz
  have hz_R : z ∈ closedBall s₀ R := hhalf_sub (ball_subset_closedBall hz_half)
  have hBz : B z ≠ 0 := by
    intro h0
    exact hfz (by rw [hf_eq_Bh z hz_R, h0, zero_mul])
  have hhz : h z ≠ 0 := hh_ne_half z (ball_subset_closedBall hz_half)
  have hlogf_eq : logDeriv f z = logDeriv B z + logDeriv h z := by
    have hev : f =ᶠ[𝓝 z] fun w ↦ B w * h w := by
      filter_upwards [isOpen_ball.mem_nhds hz_half] with w hw
      exact hf_eq_Bh w (hhalf_sub (ball_subset_closedBall hw))
    rw [logDeriv_eq_of_eventuallyEq hev, logDeriv_fun_mul z hBz hhz (hB_an z hz_R).differentiableAt
      (hh_an z hz_R).differentiableAt]
  have hlogh_eq : logDeriv h z = deriv G z := by
    have hev : (fun w ↦ Complex.exp (G w)) =ᶠ[𝓝 z] fun w ↦ h w / h s₀ := by
      filter_upwards [isOpen_ball.mem_nhds hz_half] with w hw
      exact hGexp w hw
    have h1 : logDeriv (fun w ↦ Complex.exp (G w)) z = deriv G z := by
      have hd : HasDerivAt (fun w ↦ Complex.exp (G w)) (Complex.exp (G z) * deriv G z) z :=
        (Complex.hasDerivAt_exp (G z)).comp z
          (hGd.differentiableAt (isOpen_ball.mem_nhds hz_half)).hasDerivAt
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have h2 : logDeriv (fun w ↦ h w / h s₀) z = logDeriv h z := by
      have hm : (fun w ↦ h w / h s₀) = fun w ↦ (h s₀)⁻¹ * h w := by
        funext w; rw [div_eq_inv_mul]
      rw [hm, logDeriv_const_mul _ _ (inv_ne_zero hh_s₀_ne)]
    rw [← h2, ← logDeriv_eq_of_eventuallyEq hev, h1]
  have hlogB_eq : logDeriv B z =
      ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) +
        ∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
          (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) := by
    have hne_fac : ∀ ρ ∈ S, blaschkeFactor s₀ ρ R z ≠ 0 := by
      intro ρ hρ h0
      apply hBz
      dsimp only [B]
      have hpos : 0 < (D ρ).toNat := by
        have hne : D ρ ≠ 0 := (Set.Finite.mem_toFinset hD_fin).mp hρ
        have hlt : 0 < D ρ := lt_of_le_of_ne (hD_nonneg ρ) (Ne.symm hne)
        have hnat := hD_nat ρ hρ
        omega
      exact Finset.prod_eq_zero hρ (by rw [h0, zero_pow hpos.ne'])
    have hprod_ld : logDeriv B z =
        ∑ ρ ∈ S, logDeriv (fun w ↦ (blaschkeFactor s₀ ρ R w) ^ (D ρ).toNat) z := by
      refine logDeriv_fun_prod (fun ρ hρ ↦ pow_ne_zero _ (hne_fac ρ hρ))
        (fun ρ hρ ↦ ((analyticAt_blaschkeFactor hR (hS_mem ρ hρ) hz_R).pow _).differentiableAt)
    rw [hprod_ld, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hzρ : z ≠ ρ := (blaschkeFactor_eq_zero_iff hR (hS_mem ρ hρ) hz_R).not.mp (hne_fac ρ hρ)
    rw [logDeriv_fun_pow (analyticAt_blaschkeFactor hR (hS_mem ρ hρ) hz_R).differentiableAt
        (D ρ).toNat, logDeriv_blaschkeFactor hR (hS_mem ρ hρ) hz_R hzρ]
    have hcast : ((D ρ).toNat : ℂ) = (D ρ : ℂ) := by exact_mod_cast hD_nat ρ hρ
    rw [mul_add, hcast]
    ring
  have hfinsum_eq : ∑ᶠ ρ, (D ρ : ℂ) / (z - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) := by
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ ?_
    rw [Function.mem_support] at hρ
    have hDρ : D ρ ≠ 0 := fun h0 ↦ hρ (by simp [h0])
    exact (Set.Finite.mem_toFinset hD_fin).mpr hDρ
  rw [hlogf_eq, hlogh_eq, hlogB_eq, hfinsum_eq]
  have hsimpl :
      (∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) +
          ∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
            (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) + deriv G z) -
        ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) =
      ∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
          (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) + deriv G z := by ring
  rw [hsimpl]
  have herr_sum : ‖∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
      (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ ≤ 2 * M / R := by
    calc
      ‖∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
          (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖
        ≤ ∑ ρ ∈ S, ‖((D ρ).toNat : ℂ) *
            (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, ((D ρ).toNat : ℝ) * (1 / R) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (norm_blaschke_error_term_le hR (hS_mem ρ hρ) hz) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ S, ((D ρ).toNat : ℝ)) * (1 / R) := (Finset.sum_mul ..).symm
      _ ≤ (2 * M) * (1 / R) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = 2 * M / R := by ring
  calc
    ‖∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
        (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))) + deriv G z‖
      ≤ ‖∑ ρ ∈ S, ((D ρ).toNat : ℂ) *
          (conj (ρ - s₀) / ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ + ‖deriv G z‖ :=
        norm_add_le _ _
    _ ≤ 2 * M / R + 48 * M / R := add_le_add herr_sum (hG_deriv z hz)
    _ = 50 * M / R := by ring

/-- **Zero-free corollary of Landau's bound.** If `f` has no zeros in `closedBall s₀ (R / 2)`,
then `‖logDeriv f z‖ ≤ 50 * M / R` throughout `closedBall s₀ (R / 4)`. -/
theorem norm_logDeriv_le_of_zeroFree {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall s₀ R))
    (hbound : ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ Real.exp M * ‖f s₀‖)
    (hzf : ∀ w ∈ closedBall s₀ (R / 2), f w ≠ 0) :
    ∀ z ∈ closedBall s₀ (R / 4), ‖logDeriv f z‖ ≤ 50 * M / R := by
  have hfs₀ : f s₀ ≠ 0 := hzf s₀ (mem_closedBall_self (by positivity))
  have hf_half : AnalyticOnNhd ℂ f (closedBall s₀ (R / 2)) :=
    hf.mono (closedBall_subset_closedBall (by linarith))
  have hD0 : ∀ ρ, MeromorphicOn.divisor f (closedBall s₀ (R / 2)) ρ = 0 := by
    intro ρ
    by_cases hρ : ρ ∈ closedBall s₀ (R / 2)
    · rw [hf_half.meromorphicOn.divisor_apply hρ,
        (hf_half ρ hρ).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hzf ρ hρ)]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hρ
  intro z hz
  have h := landau_logDeriv_bound hR hM hf hfs₀ hbound z hz
    (hzf z (closedBall_subset_closedBall (by linarith) hz))
  simpa [hD0] using h

/-- **Real-part corollary of Landau's bound.** Retaining any finite set `T` of zeros of `f` in
`closedBall s₀ (R / 2)` when all zeros there satisfy `ρ.re ≤ s₀.re` yields
`-Re(f'/f(s₀)) ≤ 50 * M / R - ∑ ρ ∈ T, Re((s₀ - ρ)⁻¹)`. -/
theorem neg_re_logDeriv_le_sub_sum_of_re_le {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall s₀ R))
    (hfs₀ : f s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ Real.exp M * ‖f s₀‖)
    (hre : ∀ ρ ∈ closedBall s₀ (R / 2), f ρ = 0 → ρ.re ≤ s₀.re)
    (T : Finset ℂ) (hT : ∀ ρ ∈ T, ρ ∈ closedBall s₀ (R / 2) ∧ f ρ = 0) :
    -(logDeriv f s₀).re ≤ 50 * M / R - ∑ ρ ∈ T, ((s₀ - ρ)⁻¹).re := by
  classical
  let D := MeromorphicOn.divisor f (closedBall s₀ (R / 2))
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (R / 2))
  let S : Finset ℂ := hD_fin.toFinset
  have hf_half : AnalyticOnNhd ℂ f (closedBall s₀ (R / 2)) :=
    hf.mono (closedBall_subset_closedBall (by linarith))
  have hf_ne_top : ∀ z ∈ closedBall s₀ R, meromorphicOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_closedBall s₀ R).isConnected (nonempty_closedBall.mpr hR.le))
      ⟨s₀, mem_closedBall_self hR.le, hfs₀⟩ hz
  have hTS : T ⊆ S := by
    intro ρ hρT
    obtain ⟨hρB, hρ0⟩ := hT ρ hρT
    have hρR : ρ ∈ closedBall s₀ R := closedBall_subset_closedBall (by linarith) hρB
    have hord_ne0 : meromorphicOrderAt f ρ ≠ 0 :=
      (hf ρ hρR).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr (not_not.mpr hρ0)
    have hDne0 : D ρ ≠ 0 := by
      rw [hf_half.meromorphicOn.divisor_apply hρB]
      intro h0
      have := WithTop.coe_untop₀_of_ne_top (hf_ne_top ρ hρR)
      rw [h0] at this
      exact hord_ne0 this.symm
    exact (Set.Finite.mem_toFinset hD_fin).mpr hDne0
  have h1 : ‖logDeriv f s₀ - ∑ᶠ ρ, (D ρ : ℂ) / (s₀ - ρ)‖ ≤ 50 * M / R :=
    landau_logDeriv_bound hR hM hf hfs₀ hbound s₀ (mem_closedBall_self (by positivity)) hfs₀
  have hre_bound : -((logDeriv f s₀ - ∑ᶠ ρ, (D ρ : ℂ) / (s₀ - ρ)).re) ≤ 50 * M / R :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h1)
  have hfinsum_eq : ∑ᶠ ρ, (D ρ : ℂ) / (s₀ - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (s₀ - ρ) := by
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ ?_
    rw [Function.mem_support] at hρ
    have hDρ : D ρ ≠ 0 := fun h0 ↦ hρ (by simp [h0])
    exact (Set.Finite.mem_toFinset hD_fin).mpr hDρ
  rw [hfinsum_eq, Complex.sub_re, Complex.re_sum] at hre_bound
  have hinv_re : ∀ ρ : ℂ, ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / Complex.normSq (s₀ - ρ) := by
    intro ρ
    rw [Complex.inv_re, Complex.sub_re]
  have hterm_nn : ∀ ρ ∈ S, 0 ≤ ((D ρ : ℂ) / (s₀ - ρ)).re := by
    intro ρ hρS
    have hρB : ρ ∈ closedBall s₀ (R / 2) :=
      D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρS)
    have hDpos : 0 < D ρ :=
      lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_half ρ)
        (Ne.symm ((Set.Finite.mem_toFinset hD_fin).mp hρS))
    have hρ0 : f ρ = 0 := by
      by_contra hne
      have h0 : D ρ = 0 := by
        rw [hf_half.meromorphicOn.divisor_apply hρB,
          (hf_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]
        rfl
      exact hDpos.ne' h0
    rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul,
      hinv_re]
    exact mul_nonneg (by exact_mod_cast hDpos.le)
      (div_nonneg (sub_nonneg.mpr (hre ρ hρB hρ0)) (Complex.normSq_nonneg _))
  have hsum_ge : ∑ ρ ∈ T, ((s₀ - ρ)⁻¹).re ≤ ∑ ρ ∈ S, ((D ρ : ℂ) / (s₀ - ρ)).re := by
    calc
      ∑ ρ ∈ T, ((s₀ - ρ)⁻¹).re
        ≤ ∑ ρ ∈ T, ((D ρ : ℂ) / (s₀ - ρ)).re := by
          refine Finset.sum_le_sum fun ρ hρT ↦ ?_
          obtain ⟨hρB, hρ0⟩ := hT ρ hρT
          have hDpos : 0 < D ρ :=
            lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_half ρ)
              (Ne.symm ((Set.Finite.mem_toFinset hD_fin).mp (hTS hρT)))
          have hDge1 : (1 : ℝ) ≤ (D ρ : ℝ) := by
            exact_mod_cast Int.add_one_le_of_lt hDpos
          rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast,
            Complex.re_ofReal_mul]
          have hinv_nn : 0 ≤ ((s₀ - ρ)⁻¹).re := by
            rw [hinv_re]
            exact div_nonneg (sub_nonneg.mpr (hre ρ hρB hρ0)) (Complex.normSq_nonneg _)
          nlinarith
      _ ≤ ∑ ρ ∈ S, ((D ρ : ℂ) / (s₀ - ρ)).re :=
          Finset.sum_le_sum_of_subset_of_nonneg hTS fun ρ hρS _ ↦ hterm_nn ρ hρS
  linarith

/-! ### Part 2: Elementary Bounds for `riemannZeta₀`, `riemannZeta₁`, and Dirichlet `L`-Functions -/

private lemma integral_Ioi_cpow_neg_eq {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = (s - 1)⁻¹ := by
  have hs1 : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re] at this
    linarith
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s))
        ((1 - s) * (t : ℂ) ^ (1 - s - 1)) t := by
      have hcp := HasDerivAt.cpow_const (f := fun z : ℂ ↦ z) (hasDerivAt_id (t : ℂ))
        (c := 1 - s) (Or.inl (by simpa using ht0))
      simpa using hcp.comp_ofReal
    have h2 := h1.div_const (1 - s)
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hs1, sub_sub_cancel_left]
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi 1) := by
    have hnorm : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hnorm.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (-s)) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).cpow_const
          (Or.inl (by simpa using zero_lt_one.trans ht))).continuousAt
      exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
  have htend : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (1 - s) / (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun u : ℝ ↦ u ^ (1 - s.re) / ‖1 - s‖) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re))).div_const ‖1 - s‖
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hftc, zero_sub, Complex.ofReal_one, Complex.one_cpow]
  have hs1' : s - 1 ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
  field_simp
  ring

private lemma riemannZeta₀_eq_one_add_mul_integral {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s =
      1 + s * ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let g : ℝ → ℂ := fun t ↦ if 1 ≤ t then (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) else 0
  have hg_norm : ∀ t : ℝ, ‖g t‖ ≤ 1 := by
    intro t
    dsimp only [g]
    split_ifs with ht
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
      have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp
  have hg_meas : Measurable g := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_from_top.comp Nat.measurable_floor).sub measurable_id)
  have hg_loc : LocallyIntegrableOn g (Set.Ioi 0) volume := by
    have hli : LocallyIntegrable g volume :=
      (locallyIntegrable_const (1 : ℝ)).mono hg_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by simpa using hg_norm t)
    exact hli.locallyIntegrableOn _
  have hg_top : g =O[atTop] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun t ↦ by simpa using hg_norm t⟩
  have hg_zero : ∀ b : ℝ, g =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ b := by
    intro b
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hnt : ¬ 1 ≤ t := not_le.mpr ht.2
    simp [g, hnt]
  have hmellin_eq : ∀ z : ℂ,
      mellin g (-z) =
        ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    intro z
    have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • g t)
        ((Set.Ici (1 : ℝ)).indicator
          fun t ↦ (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 0) := by
      intro t _
      dsimp only [g]
      by_cases h1 : 1 ≤ t
      · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h1), ite_eq_left h1, smul_eq_mul,
          mul_comm, neg_add']
      · simp only [Set.indicator_of_notMem (show t ∉ Set.Ici (1 : ℝ) from h1), ite_eq_right h1,
          smul_zero]
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
      setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr zero_lt_one), integral_Ici_eq_integral_Ioi]
  let F : ℂ → ℂ := fun z ↦ 1 + z * mellin g (-z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z hz
    have hm : DifferentiableAt ℂ (fun w ↦ mellin g (-w)) z :=
      (mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re - 1) hg_loc
        (by simpa using hg_top) (by simpa using hz) (hg_zero _)
        (sub_one_lt (-z).re)).comp z differentiableAt_id.neg
    exact ((differentiableAt_id.mul hm).const_add 1).differentiableWithinAt
  have heq_nhds : riemannZeta₀ =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
      Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ by simp⟩
    have hζ_int : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      simpa using h
    have hint1 : IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      have h := TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (1 : ℕ → ℂ) hO1 hz
      simpa using h
    have hint2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      have hnorm : IntegrableOn (fun t : ℝ ↦ t ^ (-z.re)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hnorm.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        have hcp : ContinuousAt (fun w : ℂ ↦ w ^ (-(z + 1))) (t : ℂ) :=
          ((hasDerivAt_id (t : ℂ)).cpow_const
            (Or.inl (by simpa using zero_lt_one.trans ht))).continuousAt
        exact (Complex.continuous_ofReal.continuousAt.mul
          (hcp.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re,
          ← Real.rpow_one_add' ht0.le (by linarith)]
        ring_nf
        exact le_rfl
    have hmul_eq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-(z + 1)))
        (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi 1) := by
      intro t ht
      dsimp only
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    have hint_sub : ∫ t in Set.Ioi (1 : ℝ),
        (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) -
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [sub_mul]
    have h2val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (z - 1)⁻¹ := by
      rw [setIntegral_congr_fun measurableSet_Ioi hmul_eq]
      exact integral_Ioi_cpow_neg_eq hz
    dsimp only [F]
    rw [hmellin_eq z, hint_sub, mul_sub, ← hζ_int, h2val, riemannZeta_eq_inv_sub_add hz1]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp
    ring
  have hζ₀_an : AnalyticOnNhd ℂ riemannZeta₀ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hopen
  have hEqOn := hζ₀_an.eqOn_of_preconnected_of_eventuallyEq
    (hF_diff.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq_nhds hs
  simpa [F, hmellin_eq s] using hEqOn

/-- Explicit bound `‖riemannZeta₀ s‖ ≤ 1 + ‖s‖ / s.re` on the right half-plane `0 < s.re`. -/
theorem norm_riemannZeta₀_le {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₀ s‖ ≤ 1 + ‖s‖ / s.re := by
  rw [riemannZeta₀_eq_one_add_mul_integral hs]
  have hint : ‖∫ t in Set.Ioi (1 : ℝ),
      (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
    calc
      ‖∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
          refine norm_integral_le_of_norm_le
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re]
          have hfl : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
            have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
            have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
            rw [abs_of_nonpos (by linarith)]
            linarith
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hfl
      _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          ring
  calc
    ‖1 + s * ∫ t in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖(1 : ℂ)‖ + ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ),
          (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 1 + ‖s‖ * (1 / s.re) := by rw [norm_one]; gcongr
    _ = 1 + ‖s‖ / s.re := by ring

/-- Explicit polynomial bound for `riemannZeta₁ s = (s - 1) ζ(s)` on `0 < s.re`. -/
theorem norm_riemannZeta₁_le {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by
  rw [riemannZeta₁]
  calc
    ‖1 + (s - 1) * riemannZeta₀ s‖ ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * riemannZeta₀ s‖ := norm_add_le _ _
    _ = 1 + ‖s - 1‖ * ‖riemannZeta₀ s‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by gcongr; exact norm_riemannZeta₀_le hs

/-- On `1 < s.re`, the reciprocal of any Dirichlet `L`-function satisfies
`‖(χ.LFunction s)⁻¹‖ ≤ (s.re - 1)⁻¹ + 2`. -/
theorem norm_inv_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(χ.LFunction s)⁻¹‖ ≤ (s.re - 1)⁻¹ + 2 := by
  let g : ℕ → ℂ := fun n ↦ χ n * (ArithmeticFunction.moebius n : ℂ)
  have hg_le : ∀ n : ℕ, ‖g n‖ ≤ 1 := by
    intro n
    dsimp only [g]
    rw [norm_mul, Complex.norm_intCast]
    have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc
      ‖χ n‖ * |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 * 1 :=
        mul_le_mul (χ.norm_le_one n) hμ (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg_sum : LSeriesSummable g s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hg_le n) hs
  have hχ_sum : LSeriesSummable (fun n ↦ χ n) s := χ.LSeriesSummable_of_one_lt_re hs
  have hconv : LSeries.convolution g (fun n ↦ χ n) = LSeries.delta := by
    funext n
    rw [LSeries.convolution_def]
    dsimp only
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.delta]
    · have hsum : ∑ p ∈ n.divisorsAntidiagonal, g p.1 * χ p.2 =
          χ n * ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        dsimp only [g]
        rw [← hmul, Nat.cast_mul, map_mul]
        ring
      rw [hsum]
      have hμζ : ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) =
          if n = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f n : ℂ))
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply] at h
        push_cast at h
        have hsum_eq : ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) =
            ∑ p ∈ n.divisorsAntidiagonal,
              (ArithmeticFunction.moebius p.1 : ℂ) * ((ArithmeticFunction.zeta p.2 : ℕ) : ℂ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp2 : p.2 ≠ 0 := by
            intro h0
            have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
            rw [h0, mul_zero] at hmul
            exact hn0 hmul.symm
          simp [ArithmeticFunction.zeta_apply, hp2]
        rw [hsum_eq]
        simpa [ArithmeticFunction.one_apply] using h
      rw [hμζ]
      split_ifs with hn1
      · subst hn1; simp [LSeries.delta]
      · simp [LSeries.delta, hn1]
  have hprod : LSeries g s * χ.LFunction s = 1 := by
    rw [χ.LFunction_eq_LSeries hs, ← LSeries_convolution' hg_sum hχ_sum, hconv]
    simp [LSeries_delta]
  have hinv : (χ.LFunction s)⁻¹ = LSeries g s :=
    inv_eq_of_mul_eq_one_left hprod
  rw [hinv, LSeries]
  have hre_sum := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs
  have hnorm_le : ‖∑' n, LSeries.term g s n‖ ≤ (riemannZeta s.re).re := by
    refine tsum_of_norm_bounded hre_sum fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · rw [LSeries.norm_term_eq, ite_eq_right hn0, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right (hg_le n) (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
  refine hnorm_le.trans ?_
  have hs1 : (s.re : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  rw [riemannZeta_eq_inv_sub_add hs1, Complex.add_re]
  have hinv_re : (((s.re : ℂ) - 1)⁻¹).re = (s.re - 1)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hinv_re]
  have hζ0 := (Complex.abs_re_le_norm (riemannZeta₀ s.re)).trans
    (norm_riemannZeta₀_le (by simpa using zero_lt_one.trans hs))
  have hs_re : ‖(s.re : ℂ)‖ / (s.re : ℂ).re = 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hs).le, Complex.ofReal_re,
      div_self (zero_lt_one.trans hs).ne']
  rw [hs_re] at hζ0
  linarith [le_abs_self (riemannZeta₀ s.re).re]

/-- On `1 < s.re`, the reciprocal of `riemannZeta` satisfies
`‖(riemannZeta s)⁻¹‖ ≤ (s.re - 1)⁻¹ + 2`. -/
theorem norm_inv_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ (s.re - 1)⁻¹ + 2 := by
  have h := norm_inv_LFunction_le (1 : DirichletCharacter ℂ 1) hs
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

/-- On `1 < s.re`, `-logDeriv riemannZeta s` equals the Dirichlet series of `vonMangoldt`. -/
theorem neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have h1 := (1 : DirichletCharacter ℂ 1).logDeriv_LFunction_eq_neg_LSeries hs
  rw [DirichletCharacter.LFunction_modOne_eq] at h1
  rw [h1, neg_neg]
  refine LSeries_congr (s := s) fun {n} _ ↦ ?_
  simp [MulChar.one_apply (isUnit_of_subsingleton _)]

/-- On `1 < σ`, the real von Mangoldt Dirichlet series sums to `(-logDeriv riemannZeta σ).re`. -/
theorem hasSum_re_vonMangoldt {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ)
      (-logDeriv riemannZeta σ).re := by
  rw [neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt (by simpa using hσ)]
  have hhas := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa)).hasSum
  refine (Complex.hasSum_re hhas).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.div_ofReal_re, Complex.ofReal_re]

/-- Uniform upper bound on `‖logDeriv χ.LFunction s‖` in the half-plane `1 < s.re`. -/
theorem exists_norm_logDeriv_LFunction_le_inv_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 < s.re → ‖logDeriv χ.LFunction s‖ ≤ (s.re - 1)⁻¹ + C := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let C : ℝ := max (max C₀ 0) ‖-logDeriv riemannZeta 2‖
  refine ⟨C, le_trans (le_max_right C₀ 0) (le_max_left _ _), fun q _ χ s hs ↦ ?_⟩
  have htsum : ‖logDeriv χ.LFunction s‖ ≤ (-logDeriv riemannZeta s.re).re := by
    rw [χ.logDeriv_LFunction_eq_neg_LSeries hs, norm_neg, LSeries]
    refine tsum_of_norm_bounded (hasSum_re_vonMangoldt hs) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn0, Pi.mul_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
  refine htsum.trans ?_
  by_cases hle2 : s.re ≤ 2
  · have hη0 : 0 < s.re - 1 := sub_pos.mpr hs
    have hη1 : s.re - 1 ≤ 1 := by linarith
    have hbd := hC₀ (s.re - 1) hη0 hη1
    have hadd : (1 : ℂ) + ((s.re - 1 : ℝ) : ℂ) = (s.re : ℂ) := by push_cast; ring
    rw [hadd] at hbd
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hC0le : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith [le_abs_self ((-logDeriv riemannZeta s.re).re - (s.re - 1)⁻¹)]
  · push Not at hle2
    have hmono : (-logDeriv riemannZeta s.re).re ≤ (-logDeriv riemannZeta (2 : ℝ)).re := by
      have hs1 := hasSum_re_vonMangoldt hs
      have hs2 := hasSum_re_vonMangoldt (by norm_num : (1 : ℝ) < 2)
      rw [← hs1.tsum_eq, ← hs2.tsum_eq]
      refine hs1.summable.tsum_le_tsum (fun n ↦ ?_) hs2.summable
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) ?_
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
          hle2.le
    have h2le : (-logDeriv riemannZeta (2 : ℝ)).re ≤ C := by
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_cast
      rw [hcast]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (le_max_right _ _))
    have hinv_nn : 0 ≤ (s.re - 1)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hs).le
    linarith

/-- On `1 < s.re`, the logarithmic derivative of the principal character modulo `q` differs from
`logDeriv riemannZeta s` by at most `Real.log q`. -/
theorem norm_logDeriv_trivChar_sub_riemannZeta_le {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (1 : DirichletCharacter ℂ q).LFunction s - logDeriv riemannZeta s‖ ≤
      Real.log q := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_prime.one_lt) (by linarith)
    exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hprod_ne : (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfac_ne
  have hev : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[𝓝 s]
      fun z ↦ (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-z))) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz1
  have hprod_diff :
      DifferentiableAt ℂ (fun z ↦ ∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-z))) s := by
    refine (Finset.analyticAt_fun_prod q.primeFactors fun p hp ↦ ?_).differentiableAt
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hdiff_on : Differentiable ℂ (fun z : ℂ ↦ (1 : ℂ) - (p : ℂ) ^ (-z)) := fun z ↦
      (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))
    exact hdiff_on.analyticAt s
  have hld : logDeriv (1 : DirichletCharacter ℂ q).LFunction s =
      ∑ p ∈ q.primeFactors, logDeriv (fun z ↦ (1 : ℂ) - (p : ℂ) ^ (-z)) s +
        logDeriv riemannZeta s := by
    rw [logDeriv_eq_of_eventuallyEq hev,
      logDeriv_fun_mul s hprod_ne hζ_ne hprod_diff (differentiableAt_riemannZeta hs1)]
    congr 1
    refine logDeriv_fun_prod hfac_ne fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))
  rw [hld, add_sub_cancel_right]
  calc
    ‖∑ p ∈ q.primeFactors, logDeriv (fun z ↦ (1 : ℂ) - (p : ℂ) ^ (-z)) s‖
      ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (fun z ↦ (1 : ℂ) - (p : ℂ) ^ (-z)) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hd : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - (p : ℂ) ^ (-z))
            ((Real.log p : ℂ) * (p : ℂ) ^ (-s)) s := by
          have h1 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z))
              ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
            (hasDerivAt_id s).neg.const_cpow (Or.inl hp0)
          have h2 := (hasDerivAt_const s (1 : ℂ)).fun_sub h1
          refine h2.congr_deriv ?_
          rw [Complex.natCast_log]
          ring
        rw [logDeriv_apply, hd.deriv, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_natCast_nonneg p),
          Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hpow_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (p : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hden_ge : 1 - (p : ℝ)⁻¹ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
          rw [norm_one, Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re] at htri
          linarith
        have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ zero_lt_two hp2
        have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
        have hrat : (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) ≤ 1 := by
          rw [div_le_one hden_pos]
          linarith
        calc
          Real.log p * (p : ℝ) ^ (-s.re) / ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
            ≤ Real.log p * (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hpow_le (Real.log_natCast_nonneg p)) hden_pos hden_ge
          _ = Real.log p * ((p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹)) := by ring
          _ ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left hrat (Real.log_natCast_nonneg p)
          _ = Real.log p := mul_one _
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        refine (Real.log_prod fun p hp ↦ ?_).symm
        exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log q := by
        have hprod_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) :=
          Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
        have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hdvd
        exact Real.log_le_log hprod_pos hle

end MeasureTheory.PolynomialSiegelWalfisz
