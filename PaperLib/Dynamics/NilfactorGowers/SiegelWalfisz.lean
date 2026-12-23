module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.Analytic.PolyaVinogradov

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# The Prime Number Theorem and Siegel–Walfisz Theorem

This module proves the classical Prime Number Theorem with de la Vallée Poussin error term and the
classical Siegel–Walfisz theorem for primes in arithmetic progressions from the zero-free regions
and log-derivative bounds in `LandauLogDeriv`, `ZeroFreeRegion`, and `SiegelTheorem`, combined
with the Perron contour shift infrastructure in `PerronContour`.

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound`: uniform exponential saving
  `‖Chebyshev.psiTwist χ x‖ ≤ C * x * exp (-c * √(log x))` for nonprincipal `χ` modulo
  `q ≤ (log x) ^ A`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_exp_error`: Prime Number Theorem
  `|Chebyshev.psi x - x| ≤ C * x * exp (-c * √(log x))` for `x ≥ 3`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error`: polynomial-log PNT error
  `|Chebyshev.psi x - x| ≤ C * x / (log x) ^ A`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error`: exponential-saving
  Siegel–Walfisz theorem `|Chebyshev.psiMod q a x - x / q.totient| ≤ C * x * exp (-c * √(log x))`
  for `1 ≤ q ≤ (log x) ^ A` and `IsUnit a`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_psiMod`: polynomial-log
  Siegel–Walfisz theorem for `Chebyshev.psiMod`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap`: classical polynomial-log
  Siegel–Walfisz theorem for `∑_{1 ≤ n ≤ N, n % q = a % q} Λ(n) - N / φ(q)`.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped LSeries.notation

namespace MeasureTheory.PolynomialSiegelWalfisz

private lemma riemannZeta₁_eq_mul_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

private lemma one_le_mul_exp_neg_sqrt {x c : ℝ} (hx : 3 ≤ x) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlog1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
    have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hx_ge : Real.exp (c * Real.sqrt (Real.log x)) ≤ x :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
  calc
    (1 : ℝ) = Real.exp (c * Real.sqrt (Real.log x)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
    _ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le

private lemma log_div_r_mul_inv_r_le {C_r M c₀ u K : ℝ}
    (hC_r : 0 < C_r) (hM : 0 < M) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hu4 : 4 ≤ u) (hK : 4 ≤ K)
    (hlogM : Real.log M + 2 ≤ 2 * c₀ * Real.sqrt u) :
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u) ≤
      (C_r * K / c₀ ^ 2) * u ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < c₀ / Real.sqrt u := div_pos hc₀ hsqrt_pos
  have hsq_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlog_bd : Real.log (M / (c₀ / Real.sqrt u)) + 1 ≤ K * u / c₀ := by
    rw [Real.log_div hM.ne' hr_pos.ne']
    have hlogr := neg_log_div_sqrt_le hc₀ hc₀_le hu4
    have hM_le : Real.log M + 2 ≤ 2 * u :=
      hlogM.trans (mul_le_mul (by linarith : 2 * c₀ ≤ 2) hsq_le hsqrt_pos.le zero_le_two)
    have h2u_le : 2 * u ≤ 2 * u / c₀ := le_div_self (by linarith) hc₀ hc₀_le
    have hadd : 2 * u / c₀ + 2 * u / c₀ = 4 * u / c₀ := by ring
    have h4 : (4 : ℝ) * u / c₀ ≤ K * u / c₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) hc₀.le
    linarith
  have hsq_mul : u * Real.sqrt u ≤ u ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsq_le (by linarith)
  calc
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u)
      ≤ C_r * (K * u / c₀) / (c₀ / Real.sqrt u) := by gcongr
    _ = (C_r * K / c₀ ^ 2) * (u * Real.sqrt u) := by field_simp
    _ ≤ (C_r * K / c₀ ^ 2) * u ^ 2 := mul_le_mul_of_nonneg_left hsq_mul (by positivity)

private lemma logDeriv_riemannZeta₁_eq {z : ℂ} (hz1 : z ≠ 1) (hz0 : riemannZeta z ≠ 0) :
    logDeriv riemannZeta₁ z = (z - 1)⁻¹ + logDeriv riemannZeta z := by
  have hev : riemannZeta₁ =ᶠ[𝓝 z] ((fun w : ℂ ↦ w - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
    exact riemannZeta₁_eq_mul_of_ne_one hw
  have h1 : logDeriv riemannZeta₁ z = logDeriv ((fun w : ℂ ↦ w - 1) * riemannZeta) z := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have h2 := logDeriv_mul (f := fun w : ℂ ↦ w - 1) (g := riemannZeta) z (sub_ne_zero.mpr hz1) hz0
    (differentiableAt_id.sub (differentiableAt_const 1)) (differentiableAt_riemannZeta hz1)
  have h3 : logDeriv (fun w : ℂ ↦ w - 1) z = (z - 1)⁻¹ := by
    rw [logDeriv_apply, show deriv (fun w : ℂ ↦ w - 1) z = 1 from
      ((hasDerivAt_id z).sub_const 1).deriv, one_div]
  rw [h1, h2, h3]

private lemma exists_logDeriv_riemannZeta_rect_bound :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ (r T : ℝ), 0 < r → r ≤ 1 / 20 → 2 ≤ T →
      (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta w ≠ 0) →
      ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T → r ≤ ‖z - 1‖ →
        ‖logDeriv riemannZeta z‖ ≤ C_r * (Real.log ((T + 4) / r) + 1) / r := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_logDeriv_riemannZeta₁_bound_of_zeroFree
  refine ⟨C₁ + 1, by positivity, fun r T hr hr20 hT hzf z hz_lo hz_hi hz_im hz_dist ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log ((T + 4) / r) :=
    Real.log_nonneg ((one_le_div hr).mpr (by linarith))
  have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hz_dist; linarith
  have hzf₁ : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0 := by
    intro w hw_re hw_im
    by_cases hw1 : w = 1
    · rw [hw1, riemannZeta₁_one]; exact one_ne_zero
    · rw [riemannZeta₁_eq_mul_of_ne_one hw1]
      exact mul_ne_zero (sub_ne_zero.mpr hw1) (hzf w hw_re hw_im)
  have hld1 := hC₁ r T hr hr20 (by linarith) hzf₁ z hz_lo hz_hi hz_im
  have hrel : logDeriv riemannZeta z = logDeriv riemannZeta₁ z - (z - 1)⁻¹ := by
    have hz0 : riemannZeta z ≠ 0 := hzf z (by linarith) (by linarith)
    rw [logDeriv_riemannZeta₁_eq hz_ne1 hz0]; ring
  have hinv : ‖(z - 1)⁻¹‖ ≤ 1 / r := by rw [norm_inv, one_div]; exact inv_anti₀ hr hz_dist
  rw [hrel]
  calc
    ‖logDeriv riemannZeta₁ z - (z - 1)⁻¹‖ ≤ ‖logDeriv riemannZeta₁ z‖ + ‖(z - 1)⁻¹‖ :=
      norm_sub_le _ _
    _ ≤ C₁ * (Real.log ((T + 4) / r) + 1) / r + 1 / r := add_le_add hld1 hinv
    _ ≤ (C₁ + 1) * (Real.log ((T + 4) / r) + 1) / r := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hr.le

/-- Uniform exponential saving for twisted Chebyshev sums `Chebyshev.psiTwist χ x`
over all nonprincipal characters `χ` modulo `q ≤ (log x) ^ A`. -/
theorem exists_psiTwist_exp_bound (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let ε : ℝ := 1 / (4 * max A 1)
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ := exists_LFunction_zeroFree_region_siegel (ε := ε) (by positivity)
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r_pos, hrect⟩ := exists_logDeriv_LFunction_bound_of_zeroFree
  let c₀ : ℝ := min (c_zf / 12) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_zf : 12 * c₀ ≤ c_zf := by have : c₀ ≤ c_zf / 12 := min_le_left _ _; linarith
  let M_u : ℝ := (4 * A + 10) / c₀
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1)) (2 * (M_u ^ 4 + 1)))
  have hu₀_ge8 : 8 ≤ u₀ := le_max_left _ _
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  let M_coef : ℝ := C_r * (A + 10) / c₀ ^ 2
  let C_big : ℝ := 2 * (C_p + 20 * M_coef) * K_abs
  let C_small : ℝ := u₀ * Real.exp (c₀ / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c₀ / 4, lt_max_of_lt_left (by positivity), by positivity,
    fun x hx q _ hq_le χ hχ ↦ ?_⟩
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  by_cases hsmall : Real.log x ≤ u₀
  · have htriv : ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := by
      rw [Chebyshev.psiTwist_def]
      calc
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
          ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
        _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := Finset.sum_le_sum fun n hn ↦ by
            have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
            have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans
              (Nat.floor_le (by linarith))
            exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnx)
        _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
            (by linarith)
    have hexp_ge : 1 ≤ Real.exp (c₀ / 4 * Real.sqrt u₀) *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc
      ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := htriv
      _ ≤ x * u₀ := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ ≤ (x * u₀) * (Real.exp (c₀ / 4 * Real.sqrt u₀) *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    let N : ℕ := ⌊x⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    let y : ℝ := (N : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp only [y]; linarith
    let u : ℝ := Real.log y
    have hlogx_le_2u : Real.log x ≤ 2 * u := by
      have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      have h2 : Real.log 2 ≤ u := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hu4 : 4 ≤ u := by linarith
    have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt hu4
    have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
    have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
      have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
      exact h2
    let r : ℝ := c₀ / Real.sqrt u
    let T : ℝ := Real.exp (c₀ * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hr_pos : 0 < r := by positivity
    have hr20 : r ≤ 1 / 20 := (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
    have hT2 : 2 ≤ T := by
      have hu_T : (Real.log 2 / c₀) ^ 2 ≤ u := by
        have : 2 * ((Real.log 2 / c₀) ^ 2 + 1) ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hsq : Real.log 2 / c₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc₀_pos.le)]
        exact Real.sqrt_le_sqrt hu_T
      have hlog2 : Real.log 2 ≤ c₀ * Real.sqrt u := by
        rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr hlog2
    have hq_le_2u : (q : ℝ) ≤ (2 * u) ^ A :=
      hq_le.trans (Real.rpow_le_rpow (by linarith) hlogx_le_2u hA.le)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hlog_qT : Real.log ((q : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      have hlog1 : Real.log ((q : ℝ) * (T + 4)) ≤
          A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
        calc
          Real.log ((q : ℝ) * (T + 4)) ≤ Real.log ((2 * u) ^ A * (3 * T)) :=
            Real.log_le_log (by positivity)
              (mul_le_mul hq_le_2u (by linarith) (by positivity) (by positivity))
          _ = Real.log ((2 * u) ^ A) + Real.log (3 * T) :=
              Real.log_mul (by positivity) (by positivity)
          _ = A * Real.log (2 * u) + (Real.log 3 + Real.log T) := by
              rw [Real.log_rpow (by positivity),
                Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)]
          _ = A * Real.log (2 * u) + c₀ * Real.sqrt u + Real.log 3 := by
              dsimp only [T]; rw [Real.log_exp]; ring
      have hlog2u : Real.log (2 * u) ≤ 4 * u ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        have hexp := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log u)
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp
        linarith [Real.log_two_lt_d9]
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3
      have hM_le : M_u ≤ u ^ (1 / 4 : ℝ) := by
        have hu_M : M_u ^ 4 ≤ u := by
          have : 2 * (M_u ^ 4 + 1) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
          linarith
        have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by linarith)
      have hsq_eq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
        rw [← Real.rpow_add (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      have h1le : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hkey : A * Real.log (2 * u) + Real.log 3 + 2 ≤ c₀ * Real.sqrt u := by
        calc
          A * Real.log (2 * u) + Real.log 3 + 2
            ≤ (4 * A + 10) * u ^ (1 / 4 : ℝ) := by nlinarith
          _ = c₀ * M_u * u ^ (1 / 4 : ℝ) := by dsimp only [M_u]; field_simp
          _ ≤ c₀ * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by gcongr
          _ = c₀ * Real.sqrt u := by rw [mul_assoc, hsq_eq]
      linarith
    have hzf_rect : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0 := by
      intro w hw_re hw_im
      refine hzf q χ hχ w ?_
      have h1 : 3 * r ≤ c_zf / (Real.log ((q : ℝ) * (|w.im| + 3)) + 2) := by
        have hlog_w : Real.log ((q : ℝ) * (|w.im| + 3)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
          have : Real.log ((q : ℝ) * (|w.im| + 3)) ≤ Real.log ((q : ℝ) * (T + 4)) :=
            Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
          linarith
        have hlog_w_pos : 0 < Real.log ((q : ℝ) * (|w.im| + 3)) + 2 := by
          have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
          linarith [Real.log_nonneg (by nlinarith [abs_nonneg w.im] : 1 ≤ (q : ℝ) * (|w.im| + 3))]
        have hstep : 3 * r ≤ c_zf / (2 * c₀ * Real.sqrt u) := by
          dsimp only [r]; rw [mul_div_assoc', div_le_div_iff₀ hsqrt_u_pos (by positivity)]
          have hc₀_le1 : c₀ ≤ 1 := by linarith
          nlinarith [hc₀_zf]
        exact hstep.trans (div_le_div_of_nonneg_left hc_zf_pos.le hlog_w_pos hlog_w)
      have h2 : 3 * r ≤ c_zf * (q : ℝ) ^ (-ε) := by
        have hAε : A * ε ≤ 1 / 4 := by
          dsimp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [le_max_left A 1]
        have hq_neg : (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (q : ℝ) ^ (-ε) := by
          calc
            (2 * u) ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(A * ε)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = ((2 * u) ^ A) ^ (-ε) := by rw [← Real.rpow_mul (by linarith)]; congr 1; ring
            _ ≤ (q : ℝ) ^ (-ε) :=
                Real.rpow_le_rpow_of_nonpos hq_pos hq_le_2u (neg_nonpos.mpr (by positivity))
        have h2pow : (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) ≤ (2 * u) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.mul_rpow zero_le_two (by linarith)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity)
            ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
              (Real.rpow_one 2))
        have hu_pow : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hr_eq : r = c₀ * u ^ (-(1 / 2 : ℝ)) := by
          dsimp only [r]; rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), div_eq_mul_inv]
        rw [hr_eq, ← mul_assoc]
        calc
          3 * c₀ * u ^ (-(1 / 2 : ℝ)) ≤ (c_zf / 2) * u ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul (by linarith) hu_pow (by positivity) (by positivity)
          _ = c_zf * ((1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ c_zf * (q : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_left (h2pow.trans hq_neg) hc_zf_pos.le
      have hmin := le_min h1 h2
      linarith
    have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
        ‖-logDeriv χ.LFunction z‖ ≤ M_coef * u ^ 2 := by
      intro z hz_lo hz_hi hz_im _
      have hc2 : c ≤ 2 := by
        have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        dsimp only [c]; linarith
      rw [norm_neg]
      refine (hrect q χ hχ r T hr_pos hr20 (by linarith) hzf_rect z hz_lo (hz_hi.trans hc2)
        hz_im).trans ?_
      exact log_div_r_mul_inv_r_le hC_r_pos (by positivity) hc₀_pos (by linarith) hu4
        (by linarith) hlog_qT
    have hH_diff : DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s))
        (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
      intro z hz
      have hc1 : 1 - r ≤ c := by
        have : 0 < 1 / u := div_pos zero_lt_one (by linarith)
        dsimp only [c]; linarith
      have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
      have him : -T ≤ z.im ∧ z.im ≤ T := by
        simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
      have hne0 : χ.LFunction z ≠ 0 :=
        hzf_rect z (by linarith) ((abs_le.mpr him).trans (by linarith))
      have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
      have hd_ld : DifferentiableAt ℂ (fun w ↦ -logDeriv χ.LFunction w) z := by
        change DifferentiableAt ℂ (fun w ↦ -(deriv χ.LFunction w / χ.LFunction w)) z
        have hd_deriv := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).deriv
        exact (hd_deriv.differentiableAt.div
          (DirichletCharacter.differentiable_LFunction hχ z) hne0).neg
      have hd_pow : DifferentiableAt ℂ (fun w ↦ (y : ℂ) ^ w / w) z :=
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
          differentiableAt_id hz0
      exact (hd_ld.mul hd_pow).differentiableWithinAt
    have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗Λ) n‖ ≤ vonMangoldt n := fun n ↦ by
      simp only [Pi.mul_apply, norm_mul]
      rw [show ‖(↗Λ : ℕ → ℂ) n‖ = vonMangoldt n by
        simp [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (by
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using χ.norm_le_one 0
        · simpa using χ.norm_le_one n)
    have hmain := perron_rect_shift_error hC_p_pos hperron hN3 (rfl : y = _) (rfl : u = _)
      (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀_pos hc₀_20 (by positivity) hu4 hT2 hf_bd
      (F := fun s ↦ -logDeriv χ.LFunction s) (R := 0)
      (fun t ↦ by
        have hre : 1 < ((c : ℂ) + t * I).re := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
        rw [χ.logDeriv_LFunction_eq_neg_LSeries hre, neg_neg])
      hH_diff (fun s _ _ ↦ by simp only [zero_mul, sub_zero]) hF_bd
    have hsum_eq : ∑ n ∈ Icc 1 N, (↗χ * ↗Λ) n = Chebyshev.psiTwist χ x := by
      rw [Chebyshev.psiTwist_def, show Icc 1 N = Ioc 0 N by ext n; simp [mem_Icc, mem_Ioc]; omega]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
    rw [hsum_eq, sub_zero] at hmain
    have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
      simpa [u, Real.rpow_natCast] using hK_abs y hy3
    have hexp_split : Real.exp (-c₀ * Real.sqrt u) =
        Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x : Real.exp (-(c₀ / 2) * Real.sqrt u) ≤
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hsqrt_rel])
    have hstep1 : ‖Chebyshev.psiTwist χ x‖ ≤
        (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [hexp_split] at hmain
      exact hmain.trans_eq (by ring)
    calc
      ‖Chebyshev.psiTwist χ x‖
        ≤ (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
            Real.exp (-(c₀ / 2) * Real.sqrt u) := hstep1
      _ ≤ (C_p + 20 * M_coef) * (2 * x) * K_abs *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by gcongr
      _ = C_big * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_big]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _

/-- **Prime Number Theorem with classical de la Vallée Poussin error term.**
There exist constants `C, c > 0` such that `|Chebyshev.psi x - x| ≤ C * x * exp (-c * √(log x))`
for all `x ≥ 3`. -/
theorem exists_pnt_psi_exp_error :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℝ, 3 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ := exists_riemannZeta_zeroFree_region
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r_pos, hrect⟩ := exists_logDeriv_riemannZeta_rect_bound
  let c₀ : ℝ := min (c_zf / 12) (1 / 20)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_zf : 12 * c₀ ≤ c_zf := by have : c₀ ≤ c_zf / 12 := min_le_left _ _; linarith
  let u₀ : ℝ := max 8 (max (2 * ((Real.log 2 / c₀) ^ 2 + 1)) (2 * ((4 / c₀) ^ 2 + 1)))
  have hu₀_ge8 : 8 ≤ u₀ := le_max_left _ _
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  let M_coef : ℝ := C_r * 10 / c₀ ^ 2
  let C_big : ℝ := 2 * (C_p + 20 * M_coef) * K_abs + 1
  let C_small : ℝ := (u₀ + 1) * Real.exp (c₀ / 4 * Real.sqrt u₀)
  refine ⟨max C_big C_small, c₀ / 4, lt_max_of_lt_left (by positivity), by positivity,
    fun x hx ↦ ?_⟩
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  by_cases hsmall : Real.log x ≤ u₀
  · have hpsi_le : Chebyshev.psi x ≤ x * Real.log x := by
      rw [Chebyshev.psi]
      calc
        ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n
          ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := Finset.sum_le_sum fun n hn ↦ by
            have hn1 : 1 ≤ n := (mem_Ioc.mp hn).1
            have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans
              (Nat.floor_le (by linarith))
            exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnx)
        _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
            (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := by
      rw [Chebyshev.psi]; exact Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    have habs_le : |Chebyshev.psi x - x| ≤ (u₀ + 1) * x := by
      rw [abs_le]; constructor <;> nlinarith
    have hexp_ge : 1 ≤ Real.exp (c₀ / 4 * Real.sqrt u₀) *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    calc
      |Chebyshev.psi x - x| ≤ (u₀ + 1) * x := habs_le
      _ ≤ ((u₀ + 1) * x) * (Real.exp (c₀ / 4 * Real.sqrt u₀) *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    let N : ℕ := ⌊x⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
    let y : ℝ := (N : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp only [y]; linarith
    have hyx_diff : |y - x| ≤ 1 := by
      have h1 : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [abs_le]; dsimp only [y]; constructor <;> linarith
    let u : ℝ := Real.log y
    have hlogx_le_2u : Real.log x ≤ 2 * u := by
      have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ y)]
    have hu4 : 4 ≤ u := by linarith
    have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt hu4
    have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
    have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
      have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
      exact h2
    let r : ℝ := c₀ / Real.sqrt u
    let T : ℝ := Real.exp (c₀ * Real.sqrt u)
    let c : ℝ := 1 + 1 / u
    have hr_pos : 0 < r := by positivity
    have hr20 : r ≤ 1 / 20 := (div_le_self hc₀_pos.le (by linarith)).trans hc₀_20
    have hT2 : 2 ≤ T := by
      have hu_T : (Real.log 2 / c₀) ^ 2 ≤ u := by
        have : 2 * ((Real.log 2 / c₀) ^ 2 + 1) ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hsq : Real.log 2 / c₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hc₀_pos.le)]
        exact Real.sqrt_le_sqrt hu_T
      have hlog2 : Real.log 2 ≤ c₀ * Real.sqrt u := by
        rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr hlog2
    have hlog_T4 : Real.log (T + 4) + 2 ≤ 2 * c₀ * Real.sqrt u := by
      have h1 : Real.log (T + 4) ≤ c₀ * Real.sqrt u + Real.log 3 := by
        calc
          Real.log (T + 4) ≤ Real.log (3 * T) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by positivity)
          _ = c₀ * Real.sqrt u + Real.log 3 := by dsimp only [T]; rw [Real.log_exp]; ring
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3
      have h4_le : 4 ≤ c₀ * Real.sqrt u := by
        have hu_4 : (4 / c₀) ^ 2 ≤ u := by
          have : 2 * ((4 / c₀) ^ 2 + 1) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
          linarith
        have hsq : 4 / c₀ ≤ Real.sqrt u := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / c₀)]
          exact Real.sqrt_le_sqrt hu_4
        rwa [div_le_iff₀ hc₀_pos, mul_comm] at hsq
      linarith
    have hzf_rect : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta w ≠ 0 := by
      intro w hw_re hw_im
      refine hzf w ?_
      have hlog_w : Real.log (|w.im| + 3) + 2 ≤ 2 * c₀ * Real.sqrt u := by
        have : Real.log (|w.im| + 3) ≤ Real.log (T + 4) :=
          Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
        linarith
      have hlog_w_pos : 0 < Real.log (|w.im| + 3) + 2 := by
        linarith [Real.log_nonneg (by linarith [abs_nonneg w.im] : 1 ≤ |w.im| + 3)]
      have hstep : 3 * r ≤ c_zf / (2 * c₀ * Real.sqrt u) := by
        dsimp only [r]; rw [mul_div_assoc', div_le_div_iff₀ hsqrt_u_pos (by positivity)]
        have hc₀_le1 : c₀ ≤ 1 := by linarith
        nlinarith [hc₀_zf]
      have hle := hstep.trans (div_le_div_of_nonneg_left hc_zf_pos.le hlog_w_pos hlog_w)
      linarith
    have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
        ‖-logDeriv riemannZeta z‖ ≤ M_coef * u ^ 2 := by
      intro z hz_lo hz_hi hz_im hz_dist
      have hc2 : c ≤ 2 := by
        have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        dsimp only [c]; linarith
      rw [norm_neg]
      refine (hrect r T hr_pos hr20 hT2 hzf_rect z hz_lo (hz_hi.trans hc2) hz_im hz_dist).trans ?_
      exact log_div_r_mul_inv_r_le hC_r_pos (by positivity) hc₀_pos (by linarith) hu4
        (by norm_num) hlog_T4
    let W : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / s
    let G : ℂ → ℂ := fun s ↦ dslope W 1 s - logDeriv riemannZeta₁ s * W s
    have hW_diff : DifferentiableOn ℂ W {z : ℂ | 0 < z.re} := fun z hz ↦
      ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).div
        differentiableAt_id (Complex.ne_zero_of_re_pos hz)).differentiableWithinAt
    have hc1 : 1 - r ≤ c := by
      have : 0 < 1 / u := div_pos zero_lt_one (by linarith)
      dsimp only [c]; linarith
    have hG_diff : DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
      intro z hz
      have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hz.1
      have him : -T ≤ z.im ∧ z.im ≤ T := by
        simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
      have hz_re_pos : (0 : ℝ) < z.re := by linarith
      have hW_ana : AnalyticAt ℂ W z :=
        (hW_diff.analyticOnNhd (isOpen_lt continuous_const continuous_re)) z hz_re_pos
      have hd1 : DifferentiableAt ℂ (dslope W 1) z := (hW_ana.dslope 1).differentiableAt
      have hζ₁_ne : riemannZeta₁ z ≠ 0 := by
        by_cases hz1 : z = 1
        · rw [hz1, riemannZeta₁_one]; exact one_ne_zero
        · rw [riemannZeta₁_eq_mul_of_ne_one hz1]
          exact mul_ne_zero (sub_ne_zero.mpr hz1)
            (hzf_rect z (by linarith) ((abs_le.mpr him).trans (by linarith)))
      have hd_ld : DifferentiableAt ℂ (logDeriv riemannZeta₁) z := by
        change DifferentiableAt ℂ (fun w ↦ deriv riemannZeta₁ w / riemannZeta₁ w) z
        exact ((differentiable_riemannZeta₁.analyticAt z).deriv.differentiableAt).div
          (differentiable_riemannZeta₁ z) hζ₁_ne
      exact (hd1.sub (hd_ld.mul hW_ana.differentiableAt)).differentiableWithinAt
    have hHG : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ 1 →
        G s = (-logDeriv riemannZeta s) * ((y : ℂ) ^ s / s) - (y : ℂ) * (s - 1)⁻¹ := by
      intro s hs hs1
      have hre : 1 - r ≤ s.re ∧ s.re ≤ c := by simpa [Set.uIcc_of_le hc1] using hs.1
      have him : -T ≤ s.im ∧ s.im ≤ T := by
        simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hs.2
      have hζ0 : riemannZeta s ≠ 0 :=
        hzf_rect s (by linarith) ((abs_le.mpr him).trans (by linarith))
      have hlog_rel := logDeriv_riemannZeta₁_eq hs1 hζ0
      have hW1 : W 1 = (y : ℂ) := by simp [W]
      dsimp only [G]
      rw [dslope_of_ne W hs1, slope_def_field, hW1, hlog_rel]
      field_simp [sub_ne_zero.mpr hs1]
      ring
    have hmain := perron_rect_shift_error hC_p_pos hperron hN3 (rfl : y = _) (rfl : u = _)
      (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀_pos hc₀_20 (by positivity) hu4 hT2 (f := ↗Λ)
      (fun n ↦ by simp [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg])
      (F := fun s ↦ -logDeriv riemannZeta s) (R := (y : ℂ))
      (fun t ↦ by
        have hre : 1 < ((c : ℂ) + t * I).re := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
          logDeriv_apply, neg_div])
      hG_diff hHG hF_bd
    have hsum_eq : ∑ n ∈ Icc 1 N, (↗Λ : ℕ → ℂ) n = (Chebyshev.psi x : ℂ) := by
      rw [Chebyshev.psi, Complex.ofReal_sum,
        show Icc 1 N = Ioc 0 N by ext n; simp [mem_Icc, mem_Ioc]; omega]
    rw [hsum_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmain
    have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
      simpa [u, Real.rpow_natCast] using hK_abs y hy3
    have hexp_split : Real.exp (-c₀ * Real.sqrt u) =
        Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x : Real.exp (-(c₀ / 2) * Real.sqrt u) ≤
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hsqrt_rel (by positivity : 0 ≤ c₀ / 2)
        linarith)
    have h1_le : (1 : ℝ) ≤ x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) :=
      one_le_mul_exp_neg_sqrt hx (by positivity) (by linarith)
    have hfinal : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x - y| + |y - x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (Chebyshev.psi x - y) (y - x)
    have hstep1 : |Chebyshev.psi x - y| ≤
        (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-(c₀ / 2) * Real.sqrt u) := by
      rw [hexp_split] at hmain
      exact hmain.trans_eq (by ring)
    have hstep2 : |Chebyshev.psi x - y| ≤
        (C_p + 20 * M_coef) * (2 * x) * K_abs * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
      have hcoef_nn : 0 ≤ C_p + 20 * M_coef := by positivity
      have hprod1 : (C_p + 20 * M_coef) * y ≤ (C_p + 20 * M_coef) * (2 * x) :=
        mul_le_mul_of_nonneg_left hy_le_2x hcoef_nn
      have hprod2 : (C_p + 20 * M_coef) * y * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) ≤
          (C_p + 20 * M_coef) * (2 * x) * K_abs :=
        mul_le_mul hprod1 habs (by positivity) (by positivity)
      exact hstep1.trans (mul_le_mul hprod2 hexp_x (Real.exp_pos _).le (by positivity))
    calc
      |Chebyshev.psi x - x| ≤ |Chebyshev.psi x - y| + 1 :=
          hfinal.trans (add_le_add_right hyx_diff _)
      _ ≤ (C_p + 20 * M_coef) * (2 * x) * K_abs *
            Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) +
            x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := add_le_add hstep2 h1_le
      _ = C_big * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          dsimp only [C_big]; ring
      _ ≤ max C_big C_small * x * Real.exp (-(c₀ / 4) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _

/-! ### Character Orthogonality and Final Siegel–Walfisz Theorems -/

/-- Polynomial-log error form of the Prime Number Theorem. -/
theorem exists_pnt_psi_poly_error (A : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, hPNT⟩ := exists_pnt_psi_exp_error
  obtain ⟨K, hK_pos, hK⟩ := rpow_log_mul_exp_neg_sqrt_le c₁ A hc₁_pos
  refine ⟨C₁ * K, mul_pos hC₁_pos hK_pos, fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
  calc
    |Chebyshev.psi x - x| * (Real.log x) ^ A
      ≤ (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) * (Real.log x) ^ A :=
        mul_le_mul_of_nonneg_right (hPNT x hx) (by positivity)
    _ = C₁ * x * ((Real.log x) ^ A * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
    _ ≤ C₁ * x * K := mul_le_mul_of_nonneg_left (hK x hx) (by positivity)
    _ = C₁ * K * x := by ring

private lemma sum_Icc_vonMangoldt_not_coprime_le (N q : ℕ) [NeZero q] :
    (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) ≤
      2 * Real.log q * Real.log N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Finset.Icc_eq_empty_of_lt]
  have hsub : (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop, hΛ⟩
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hΛ
    have hp_dvd_q : p ∣ q := by
      by_contra hndvd
      exact hncop ((hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_q, NeZero.ne q⟩,
      Finset.mem_filter.mpr ⟨hnI, dvd_pow_self p hk_pos.ne'⟩⟩
  have heq : (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      calc
        2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hbiUnion_le : ∀ (S : Finset ℕ),
      (∑ n ∈ S.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n) ≤
        ∑ p ∈ S, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := (Icc 1 N).filter (fun n ↦ a ∣ n))
        (s₂ := s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n))) (f := vonMangoldt)
      have h2 : 0 ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ a ∣ n) ∩
          s.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
      linarith
  rw [heq]
  calc
    (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q ∧ vonMangoldt n ≠ 0), vonMangoldt n)
      ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ n)), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n :=
        hbiUnion_le q.primeFactors
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        Finset.sum_le_sum fun p hp ↦
          Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
    _ = (q.primeFactors.card : ℝ) * Real.log N := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log q * Real.log N :=
        mul_le_mul_of_nonneg_right hcard_le (Real.log_natCast_nonneg N)

/-- **Exponential-saving Siegel–Walfisz theorem.**
For every `A > 0`, there exist `C, c > 0` such that for all `x ≥ 3`, `1 ≤ q ≤ (log x) ^ A`,
and every unit residue class `a : ZMod q`,
`|Chebyshev.psiMod q a x - x / q.totient| ≤ C * x * exp (-c * √(log x))`. -/
theorem exists_siegel_walfisz_exp_error (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ZMod q), IsUnit a →
        |Chebyshev.psiMod q a x - x / q.totient| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, htwist⟩ := exists_psiTwist_exp_bound A hA
  obtain ⟨C₂, c₂, hC₂_pos, hc₂_pos, hPNT⟩ := exists_pnt_psi_exp_error
  let c : ℝ := min c₁ (min c₂ (1 / 4))
  have hc_pos : 0 < c := lt_min hc₁_pos (lt_min hc₂_pos (by norm_num))
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := rpow_log_mul_exp_neg_sqrt_le c 2 hc_pos
  refine ⟨C₁ + C₂ + 2 * A * K₂ + 1, c, by positivity, hc_pos, fun x hx q _ hq_le a ha ↦ ?_⟩
  let N : ℕ := ⌊x⌋₊
  have hIoc_eq : Ioc 0 N = Icc 1 N := by ext n; simp [mem_Ioc, mem_Icc]; omega
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have horth := Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist ha x
  let nonprinc : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (· ≠ 1)
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ q, star (χ a) * Chebyshev.psiTwist χ x) =
      Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x +
        ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x := by
    have h1mem : (1 : DirichletCharacter ℂ q) ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
      Finset.mem_univ 1
    rw [← Finset.add_sum_erase _ _ h1mem, MulChar.one_apply ha, star_one, one_mul]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext χ; simp [nonprinc]
  have hone_sum : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q) x =
      (Chebyshev.psi x : ℂ) -
        ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) := by
    rw [Chebyshev.psiTwist_def, Chebyshev.psi, Complex.ofReal_sum, hIoc_eq,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [hcop, MulChar.map_nonunit _ hnu]
  have hdiff_c : ((Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        (-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, horth, hsplit_chi,
      hone_sum]
    ring
  have hnorm_diff : |Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient| ≤
      (q.totient : ℝ)⁻¹ *
        ((∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) +
          ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖) := by
    have hn := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hn
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖-(∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)) +
          ∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖
        ≤ ‖∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), (vonMangoldt n : ℂ)‖ +
            ‖∑ χ ∈ nonprinc, star (χ a) * Chebyshev.psiTwist χ x‖ :=
          (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) +
            ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ := by
          refine add_le_add ?_ ?_
          · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
            rw [norm_mul, norm_star]
            exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)
  have hcard_le : (nonprinc.card : ℝ) ≤ q.totient := by
    have h1 : nonprinc.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast h1.trans_eq h2
  have hexp_c1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₁ := min_le_left _ _
      nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hexp_c2 : Real.exp (-c₂ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by
      have : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [Real.sqrt_nonneg (Real.log x)])
  have htwist_sum : (q.totient : ℝ)⁻¹ * ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ ≤
      C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hsum_le : ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖ ≤
        (nonprinc.card : ℝ) * (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      calc
        ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖
          ≤ ∑ _χ ∈ nonprinc, (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            Finset.sum_le_sum fun χ hχ ↦ (htwist x hx q hq_le χ (Finset.mem_filter.mp hχ).2).trans
              (mul_le_mul_of_nonneg_left hexp_c1 (by positivity))
        _ = (nonprinc.card : ℝ) * (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x))) := by simp
    calc
      (q.totient : ℝ)⁻¹ * ∑ χ ∈ nonprinc, ‖Chebyshev.psiTwist χ x‖
        ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) *
            (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)))) := by
          refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := inv_mul_cancel_left₀ htot_pos.ne' _
  have hlog_defect : (q.totient : ℝ)⁻¹ *
      (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n) ≤
      (2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h1 := sum_Icc_vonMangoldt_not_coprime_le N q
    have hN_pos : 0 < N := Nat.floor_pos.mpr (by linarith)
    have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) (Nat.floor_le (by linarith))
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogq : Real.log (q : ℝ) ≤ A * Real.log (Real.log x) := by
      have h0 := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq_le
      rwa [Real.log_rpow hlogx_pos] at h0
    have hloglog : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log x := hlogx_pos.le
    have h2 : 2 * Real.log (q : ℝ) * Real.log (N : ℝ) ≤ 2 * A * (Real.log x) ^ 2 := by
      have hq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
      have hN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
      have hq_le' : Real.log (q : ℝ) ≤ A * Real.log x :=
        hlogq.trans (mul_le_mul_of_nonneg_left hloglog hA.le)
      calc
        2 * Real.log (q : ℝ) * Real.log (N : ℝ) ≤ 2 * (A * Real.log x) * Real.log x := by gcongr
        _ = 2 * A * (Real.log x) ^ 2 := by ring
    have hsq_exp : (Real.log x) ^ 2 ≤ K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hx_ge : Real.exp (2 * c * Real.sqrt (Real.log x)) ≤ x := by
        have hc4 : 2 * c ≤ 1 / 2 := by
          have : c ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hlog1 : 1 ≤ Real.log x := by
          have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
        have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
          have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq hlog_nn] at this
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
      have hK_x : (Real.log x) ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) ≤ K₂ := by
        simpa [Real.rpow_natCast] using hK₂ x hx
      calc
        (Real.log x) ^ 2
          = ((Real.log x) ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) *
              Real.exp (2 * c * Real.sqrt (Real.log x)) *
              Real.exp (-c * Real.sqrt (Real.log x)) := by
            rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            have : -c * Real.sqrt (Real.log x) +
                (2 * c * Real.sqrt (Real.log x) + -c * Real.sqrt (Real.log x)) = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        _ ≤ K₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
    have hinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htot1
    calc
      (q.totient : ℝ)⁻¹ *
          (∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q), vonMangoldt n)
        ≤ 1 * (2 * A * (Real.log x) ^ 2) :=
          mul_le_mul hinv1 (h1.trans h2)
            (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg) zero_le_one
      _ = 2 * A * (Real.log x) ^ 2 := one_mul _
      _ ≤ 2 * A * (K₂ * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hsq_exp (by positivity)
      _ = (2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have hpnt_div : |Chebyshev.psi x / q.totient - x / q.totient| ≤
      C₂ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← sub_div, abs_div, abs_of_pos htot_pos]
    exact (div_le_self (abs_nonneg _) htot1).trans
      ((hPNT x hx).trans (mul_le_mul_of_nonneg_left hexp_c2 (by positivity)))
  have htri : |Chebyshev.psiMod q a x - x / q.totient| ≤
      |Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient| +
        |Chebyshev.psi x / q.totient - x / q.totient| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Chebyshev.psiMod q a x - Chebyshev.psi x / q.totient)
        (Chebyshev.psi x / q.totient - x / q.totient)
  have hcomb : |Chebyshev.psiMod q a x - x / q.totient| ≤
      (C₁ + C₂ + 2 * A * K₂) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [mul_add] at hnorm_diff; linarith
  have : 0 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
  linarith

/-- **Classical Siegel–Walfisz theorem in polynomial-log form for `Chebyshev.psiMod`.** -/
theorem exists_siegel_walfisz_psiMod (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (x : ℝ), 3 ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ZMod q), IsUnit a →
        |Chebyshev.psiMod q a x - x / q.totient| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, hSW⟩ := exists_siegel_walfisz_exp_error A hA
  obtain ⟨K, hK_pos, hK⟩ := rpow_log_mul_exp_neg_sqrt_le c₁ A hc₁_pos
  refine ⟨C₁ * K, mul_pos hC₁_pos hK_pos, fun x hx q _ hq_le a ha ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
  calc
    |Chebyshev.psiMod q a x - x / q.totient| * (Real.log x) ^ A
      ≤ (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) * (Real.log x) ^ A :=
        mul_le_mul_of_nonneg_right (hSW x hx q hq_le a ha) (by positivity)
    _ = C₁ * x * ((Real.log x) ^ A * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
    _ ≤ C₁ * x * K := mul_le_mul_of_nonneg_left (hK x hx) (by positivity)
    _ = C₁ * K * x := by ring

/-- **Classical Siegel–Walfisz theorem for primes in arithmetic progressions.**
For every `A > 0`, there is `C > 0` such that for all `N ≥ 3`, `1 ≤ q ≤ (log N) ^ A`, and
`a` coprime to `q`,
`|∑_{1 ≤ n ≤ N, n % q = a % q} Λ(n) - N / φ(q)| ≤ C * N / (log N) ^ A`. -/
theorem exists_siegel_walfisz_prime_ap (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (N q a : ℕ), 3 ≤ N → 1 ≤ q →
      (q : ℝ) ≤ (Real.log N) ^ A → Nat.Coprime a q →
      |(∑ n ∈ (Icc 1 N).filter (fun n ↦ n % q = a % q), vonMangoldt n) - (N : ℝ) / q.totient| ≤
        C * (N : ℝ) / (Real.log N) ^ A := by
  obtain ⟨C, hC_pos, hSW⟩ := exists_siegel_walfisz_psiMod A hA
  refine ⟨C, hC_pos, fun N q a hN hq hq_le hcop ↦ ?_⟩
  let hnq : NeZero q := ⟨by omega⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hsum_eq : Chebyshev.psiMod q (a : ZMod q) (N : ℝ) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ n % q = a % q), vonMangoldt n := by
    rw [Chebyshev.psiMod_def, Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [mem_filter, mem_Ioc, mem_Icc, ZMod.natCast_eq_natCast_iff']
    omega
  rw [← hsum_eq]
  exact @hSW (N : ℝ) hN3 q hnq hq_le (a : ZMod q) ha_unit

end MeasureTheory.PolynomialSiegelWalfisz
