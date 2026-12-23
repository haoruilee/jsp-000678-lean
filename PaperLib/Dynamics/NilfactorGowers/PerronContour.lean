module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Truncated Perron Error Bounds and Rectangle Contour Shifts

This helper module provides the analytic Perron-inversion and contour-shifting infrastructure used
in `SiegelWalfisz.lean`:

- `MeasureTheory.PolynomialSiegelWalfisz.exists_perron_vonMangoldt_error`: truncated Perron
  truncation error `O(y (log y)² / T)` at half-integer abscissa `y = N + 1 / 2` for any
  arithmetic function bounded by `vonMangoldt`.
- `MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one`: rectangle
  contour shift across `[1 - r, c] × [-T, T]` extracting the residue at a simple pole `s = 1`
  (including the holomorphic case `R = 0`).
- `MeasureTheory.PolynomialSiegelWalfisz.perron_rect_shift_error`: combined Perron + rectangle
  contour shift estimate at `r = c₀ / √(log y)` and `T = exp (c₀ √(log y))`.
- `MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le` and
  `MeasureTheory.PolynomialSiegelWalfisz.neg_log_div_sqrt_le`: elementary log-exponential
  absorption bounds.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped LSeries.notation

namespace MeasureTheory.PolynomialSiegelWalfisz

/-! ### Part 1: Truncated Perron Error Bound for von Mangoldt–Dominated Series -/

private lemma abs_log_div_ge_of_near {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht_hi : t < 2 * y) :
    |t - y| / (2 * y) ≤ |Real.log (y / t)| := by
  by_cases hty : t ≤ y
  · have h1 : 1 - t / y ≤ Real.log (y / t) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy ht)
      rwa [inv_div] at this
    have hnn : 0 ≤ Real.log (y / t) := Real.log_nonneg ((one_le_div ht).mpr hty)
    rw [abs_of_nonneg hnn, abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    have h2 : (y - t) / (2 * y) ≤ (y - t) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    have h3 : (y - t) / y = 1 - t / y := by field_simp
    linarith
  · push Not at hty
    have h1 : 1 - y / t ≤ Real.log (t / y) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos ht hy)
      rwa [inv_div] at this
    have hlog_neg : Real.log (y / t) = -Real.log (t / y) := by
      rw [Real.log_div hy.ne' ht.ne', Real.log_div ht.ne' hy.ne']; ring
    have hpos : 0 ≤ Real.log (t / y) := Real.log_nonneg ((one_le_div hy).mpr hty.le)
    rw [hlog_neg, abs_neg, abs_of_nonneg hpos, abs_of_pos (sub_pos.mpr hty)]
    have h2 : (t - y) / (2 * y) ≤ (t - y) / t :=
      div_le_div_of_nonneg_left (by linarith) ht ht_hi.le
    have h3 : (t - y) / t = 1 - y / t := by field_simp
    linarith

private lemma sum_near_inv_sub_half_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Icc 1 (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hunion : Icc 1 (2 * N + 1) = Icc 1 N ∪ Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [mem_Icc, mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤ 2 * (harmonic N : ℝ) := by
    calc
      ∑ n ∈ Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Icc 1 N, (2 : ℝ) * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN := (mem_Icc.mp hn).2
          have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have hnle : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
          rw [abs_of_neg (by linarith), neg_sub, hcast,
            show (2 : ℝ) * ((N : ℝ) + 1 - n)⁻¹ = (((N : ℝ) + 1 - n) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Icc 1 N, ((N + 1 - n : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ N + 1 - n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, mem_Icc] at hk
            exact ⟨N + 1 - k, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hright : ∑ n ∈ Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      2 * (harmonic (N + 1) : ℝ) := by
    calc
      ∑ n ∈ Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Icc (N + 1) (2 * N + 1), (2 : ℝ) * ((n - N : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 := (mem_Icc.mp hn).1
          have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
          have hnge : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          rw [abs_of_pos (by linarith), hcast,
            show (2 : ℝ) * ((n : ℝ) - N)⁻¹ = (((n : ℝ) - N) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Icc (N + 1) (2 * N + 1), ((n - N : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Icc 1 (N + 1), (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ n - N) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, mem_Icc] at hk
            exact ⟨N + k, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic (N + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hh1 : (harmonic N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [harmonic_le_one_add_log N]
  have hh2 : (harmonic (N + 1) : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (N + 1)
  linarith

/-- Truncated Perron error bound at `y = N + 1 / 2` and `c = 1 + 1 / log y` for any arithmetic
function `f : ℕ → ℂ` dominated pointwise by the von Mangoldt function `Λ`. -/
theorem exists_perron_vonMangoldt_error :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ),
      3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤
        C_p * y * (Real.log y) ^ 2 / T := by
  obtain ⟨Cζ, hCζ_nn, hCζ⟩ := exists_norm_logDeriv_LFunction_le_inv_add
  refine ⟨2 * Cζ + 200, by linarith, fun N T f hN hT hf ↦ ?_⟩
  dsimp only
  let y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    have h2 : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  let c : ℝ := 1 + 1 / Real.log y
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogy_pos]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogy_gt1.le
    dsimp only [c]; linarith
  have hy_ne_nat : ∀ n : ℕ, y ≠ (n : ℝ) := by
    intro n hyn
    have h2 : (2 * N + 1 : ℕ) = 2 * n := by
      have : ((2 * N + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        push_cast; dsimp only [y] at hyn; linarith
      exact_mod_cast this
    omega
  have hceil : ⌈y⌉₊ = N + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N)]
    push_cast; dsimp only [y]; constructor <;> linarith
  have hIco_eq : Ico 1 ⌈y⌉₊ = Icc 1 N := by
    rw [hceil]; ext n; simp only [mem_Ico, mem_Icc]; omega
  have hsumΛ : LSeriesSummable (fun n ↦ (vonMangoldt n : ℂ)) (c : ℂ) :=
    LSeriesSummable_vonMangoldt (by simpa using hc_gt1)
  have hsumf : LSeriesSummable f (c : ℂ) := by
    refine Summable.of_norm_bounded (summable_norm_iff.mpr hsumΛ) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
        Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (T := T) hy_pos hc_pos
    (by linarith) (fun n _ ↦ hy_ne_nat n) hsumf
  rw [hIco_eq] at hperron
  refine hperron.trans ?_
  let near : Finset ℕ := (Icc 1 (2 * N + 1)).filter (fun n ↦ y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y)
  let gFar : ℕ → ℝ := fun n ↦
    (y ^ c / (π * T * Real.log 2)) * ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n‖
  let gNear : ℕ → ℝ := fun n ↦
    if n ∈ near then (16 * y * Real.log y / (π * T)) * |(n : ℝ) - y|⁻¹ else 0
  have hsum_gFar : Summable gFar := (summable_norm_iff.mpr hsumΛ).mul_left _
  have hsum_gNear : Summable gNear :=
    summable_of_ne_finset_zero (s := near) fun n hn ↦ by simp [gNear, hn]
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) ≤ gFar n + gNear n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · have hf0 : ‖f 0‖ = 0 := le_antisymm ((hf 0).trans (by simp)) (norm_nonneg _)
      rw [hf0, zero_mul]
      exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (by dsimp only [gNear]; split_ifs <;> positivity)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      by_cases hmem : n ∈ near
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_
        dsimp only [gNear]; simp only [hmem, ↓reduceIte]
        have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hmem
        have hΛ_le : vonMangoldt n ≤ 2 * Real.log y := by
          have h2 : Real.log (n : ℝ) ≤ Real.log (2 * y) := Real.log_le_log hn_pos hhi.le
          rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
          have h4 : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two (by linarith)
          linarith [vonMangoldt_le_log (n := n)]
        have hratio_le : (y / (n : ℝ)) ^ c ≤ 4 := by
          have h1 : y / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          calc
            (y / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
              Real.rpow_le_rpow (by positivity) h1 hc_pos.le
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
            _ = 4 := by norm_num
        have hlog_ge : |(n : ℝ) - y| / (2 * y) ≤ |Real.log (y / (n : ℝ))| :=
          abs_log_div_ge_of_near hy_pos hn_pos hhi
        have habs_pos : 0 < |(n : ℝ) - y| := abs_pos.mpr (sub_ne_zero.mpr (hy_ne_nat n).symm)
        have hden_le : (π * T * |Real.log (y / (n : ℝ))|)⁻¹ ≤
            (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        calc
          ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|))
            ≤ (2 * Real.log y) * (4 * (π * T * (|(n : ℝ) - y| / (2 * y)))⁻¹) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul ((hf n).trans hΛ_le)
                (mul_le_mul hratio_le hden_le (by positivity) (by norm_num))
                (by positivity) (by positivity)
          _ = (16 * y * Real.log y / (π * T)) * |(n : ℝ) - y|⁻¹ := by field_simp; ring
      · refine le_add_of_le_of_nonneg ?_ (by dsimp only [gNear]; simp [hmem])
        have hfar : (n : ℝ) ≤ y / 2 ∨ 2 * y ≤ (n : ℝ) := by
          by_contra hcon; push Not at hcon; apply hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩, hcon⟩
          have h2y : 2 * y = (2 * N + 1 : ℕ) := by dsimp only [y]; push_cast; ring
          exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (n : ℝ) < (2 * N + 1 : ℕ)))
        have hlog_ge : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
              (le_abs_self _)
          · rw [show Real.log (y / (n : ℝ)) = -Real.log ((n : ℝ) / y) by
              rw [Real.log_div hy_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hy_pos.ne']; ring,
              abs_neg]
            exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hy_pos).mpr (by linarith))).trans
              (le_abs_self _)
        have hnorm_term : ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n‖ =
            vonMangoldt n / (n : ℝ) ^ c := by
          rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
            Real.norm_of_nonneg vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        dsimp only [gFar]
        rw [hnorm_term, Real.div_rpow hy_pos.le hn_pos.le]
        have hstep1 : ‖f n‖ * (y ^ c / (n : ℝ) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) ≤
            vonMangoldt n * (y ^ c / (n : ℝ) ^ c / (π * T * Real.log 2)) := by
          refine mul_le_mul (hf n) ?_ (by positivity) vonMangoldt_nonneg
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        exact hstep1.trans_eq (by ring)
  have htsum_orig : Summable fun n : ℕ ↦
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_gFar.add hsum_gNear)
  have hsplit_le : (∑' n : ℕ, ‖f n‖ * ((y / (n : ℝ)) ^ c / (π * T * |Real.log (y / (n : ℝ))|))) ≤
      (∑' n : ℕ, gFar n) + ∑' n : ℕ, gNear n := by
    rw [← hsum_gFar.tsum_add hsum_gNear]
    exact htsum_orig.tsum_le_tsum hterm_le (hsum_gFar.add hsum_gNear)
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]
    rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne']
    nlinarith [Real.exp_one_lt_d9]
  have hLΛ_le : ∑' n : ℕ, ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n‖ ≤
      Real.log y + Cζ := by
    have hre_eq : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n‖ =
        (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n).re := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        have hden : (n : ℂ) ^ (c : ℂ) = (((n : ℝ) ^ c : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        rw [hden, Complex.div_ofReal_re, Complex.ofReal_re]
    simp_rw [hre_eq]
    rw [← Complex.re_tsum hsumΛ]
    have hLS : (∑' n : ℕ, LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n) =
        -logDeriv riemannZeta (c : ℂ) := by
      change LSeries (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) = -logDeriv riemannZeta (c : ℂ)
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hc_gt1),
        logDeriv_apply, neg_div]
    rw [hLS]
    have hbd := hCζ 1 (1 : DirichletCharacter ℂ 1) (c : ℂ) (by simpa using hc_gt1)
    rw [DirichletCharacter.LFunction_modOne_eq] at hbd
    have hsub : (c : ℂ).re - 1 = (Real.log y)⁻¹ := by simp [c]
    rw [hsub, inv_inv] at hbd
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (by rwa [norm_neg])
  have hpi_log2 : (2 : ℝ) ≤ π * Real.log 2 := by
    have h1 := Real.pi_gt_three
    have h2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hfar_bd : ∑' n : ℕ, gFar n ≤ (2 * Cζ + 2) * y * (Real.log y) ^ 2 / T := by
    dsimp only [gFar]; rw [tsum_mul_left]
    have h1 : y ^ c / (π * T * Real.log 2) ≤ (3 * y) / (2 * T) :=
      div_le_div₀ (by positivity) hyc_le (by positivity) (by nlinarith)
    calc
      y ^ c / (π * T * Real.log 2) *
          ∑' n : ℕ, ‖LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) (c : ℂ) n‖
        ≤ ((3 * y) / (2 * T)) * (Real.log y + Cζ) :=
          mul_le_mul h1 hLΛ_le (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ ≤ (2 * Cζ + 2) * y * (Real.log y) ^ 2 / T := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hly2 : Real.log y ≤ (Real.log y) ^ 2 := by nlinarith
          have h12 : 1 ≤ (Real.log y) ^ 2 := by nlinarith
          have hstep : 3 * (Real.log y + Cζ) ≤ 2 * (2 * Cζ + 2) * (Real.log y) ^ 2 := by nlinarith
          have hyT : 0 ≤ y * T := by positivity
          nlinarith
  have hnear_bd : ∑' n : ℕ, gNear n ≤ 198 * y * (Real.log y) ^ 2 / T := by
    rw [tsum_eq_sum (s := near) (fun n hn ↦ by simp [gNear, hn])]
    have hsum_eq : ∑ n ∈ near, gNear n =
        (16 * y * Real.log y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by simp [gNear, hn]
    rw [hsum_eq]
    have hsub_le : ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤ 4 * (1 + Real.log ((N : ℝ) + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans (sum_near_inv_sub_half_le N hN)
    have hlogN1 : 1 + Real.log ((N : ℝ) + 1) ≤ 3 * Real.log y := by
      have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * y) :=
        Real.log_le_log (by positivity) (by dsimp only [y]; linarith)
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
      have h3 : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hpi3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
    calc
      (16 * y * Real.log y / (π * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹
        ≤ (16 * y * Real.log y / (3 * T)) * (12 * Real.log y) := by
          refine mul_le_mul ?_ (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 64 * y * (Real.log y) ^ 2 / T := by ring
      _ ≤ 198 * y * (Real.log y) ^ 2 / T :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log y)]) (by positivity)
  exact hsplit_le.trans ((add_le_add hfar_bd hnear_bd).trans_eq (by dsimp only [y]; ring))

/-! ### Part 2: Rectangle Contour Shift (With or Without Simple Pole at `1`) -/

private lemma integral_inv_one_add_abs_eq (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, (1 + |t|)⁻¹ = 2 * Real.log (1 + T) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ (1 + |t|)⁻¹) volume a b := fun a b ↦
    ((continuous_const.add continuous_abs).continuousOn.inv₀
      (fun t _ ↦ by simp only [Pi.add_apply]; linarith [abs_nonneg t])).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T) 0) (hint 0 T)]
  have hpos : ∫ t in (0 : ℝ)..T, (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ (1 + |t|)⁻¹) (fun t : ℝ ↦ (t + 1)⁻¹) (Set.uIcc 0 T) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      dsimp only
      rw [abs_of_nonneg ht.1, add_comm]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ x⁻¹), zero_add, integral_inv_of_pos zero_lt_one (by linarith), div_one,
      add_comm]
  have hneg : ∫ t in (-T)..(0 : ℝ), (1 + |t|)⁻¹ = Real.log (1 + T) := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ (1 + |t|)⁻¹) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at h1
    linarith
  linarith

private lemma integral_inv_vertical_eq_two_arctan {b : ℝ} (hb : b ≠ 0) (T : ℝ) :
    ∫ t in (-T)..T, ((b : ℂ) + t * I)⁻¹ = 2 * (Real.arctan (T / b) : ℂ) := by
  have h := TauCeti.truncatedPerronKernel_one hb T
  rw [TauCeti.truncatedPerronKernel_def] at h
  have hint_eq : (∫ t in (-T)..T, TauCeti.perronIntegrand 1 b t) =
      ∫ t in (-T)..T, ((b : ℂ) + t * I)⁻¹ :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [TauCeti.perronIntegrand_one]
  rw [hint_eq] at h
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h' := congrArg (fun z : ℂ ↦ ((2 * π : ℝ) : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h'
  rw [h']
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private lemma integral_inv_horizontal_diff_eq {T : ℝ} (hT : T ≠ 0) (a b : ℝ) :
    (∫ σ in a..b, ((σ : ℂ) + (-T : ℝ) * I)⁻¹) - (∫ σ in a..b, ((σ : ℂ) + (T : ℝ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / T) : ℂ) - (Real.arctan (a / T) : ℂ)) := by
  have hne : ∀ u : ℝ, u ≠ 0 → ∀ σ : ℝ, ((σ : ℂ) + (u : ℂ) * I) ≠ 0 := fun u hu σ h ↦ by
    have := congrArg Complex.im h; simp [hu] at this
  have hcont : ∀ u : ℝ, u ≠ 0 →
      IntervalIntegrable (fun σ : ℝ ↦ ((σ : ℂ) + (u : ℂ) * I)⁻¹) volume a b := fun u hu ↦
    ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun σ _ ↦ hne u hu σ).intervalIntegrable
  have hcont_neg : IntervalIntegrable (fun σ : ℝ ↦ ((σ : ℂ) + (-T : ℝ) * I)⁻¹) volume a b := by
    simpa [Complex.ofReal_neg] using hcont (-T) (neg_ne_zero.mpr hT)
  have hcont_pos : IntervalIntegrable (fun σ : ℝ ↦ ((σ : ℂ) + (T : ℝ) * I)⁻¹) volume a b :=
    hcont T hT
  rw [← intervalIntegral.integral_sub hcont_neg hcont_pos]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * I * (Real.arctan (u / T) : ℂ))
      (((σ : ℂ) + (-T : ℝ) * I)⁻¹ - ((σ : ℂ) + (T : ℝ) * I)⁻¹) σ := by
    intro σ
    have harctan : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / T)) (T / (T ^ 2 + σ ^ 2)) σ := by
      have h := ((hasDerivAt_id σ).div_const T).arctan
      simp only [id_eq] at h
      refine h.congr_deriv ?_
      have hsq : T ^ 2 + σ ^ 2 ≠ 0 := by positivity
      field_simp
    refine (harctan.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
    have hne₁ : ((σ : ℂ) + -(T : ℂ) * I) ≠ 0 := by
      simpa [Complex.ofReal_neg] using hne (-T) (neg_ne_zero.mpr hT) σ
    have hne₂ : ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := hne T hT σ
    have hsq : ((T : ℂ) ^ 2 + (σ : ℂ) ^ 2) ≠ 0 := by
      have h : (0 : ℝ) < T ^ 2 + σ ^ 2 := by positivity
      exact_mod_cast h.ne'
    have key : ((σ : ℂ) + -(T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I) = (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by
      linear_combination (-(T : ℂ) ^ 2) * Complex.I_sq
    push_cast
    rw [inv_sub_inv hne₁ hne₂, key]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ)
    (hcont_neg.sub hcont_pos)]
  ring

private lemma integral_rect_inv_sub_one {r c T : ℝ} (hr : 0 < r) (hc : 1 < c) (hT : 0 < T) :
    ((∫ σ in (1 - r)..c, ((σ : ℂ) + (-T : ℝ) * I - 1)⁻¹) -
        ∫ σ in (1 - r)..c, ((σ : ℂ) + (T : ℝ) * I - 1)⁻¹) +
      I * (∫ t in (-T)..T, ((c : ℂ) + t * I - 1)⁻¹) -
      I * (∫ t in (-T)..T, (((1 - r : ℝ) : ℂ) + t * I - 1)⁻¹) = 2 * π * I := by
  have hshift_h : ∀ u : ℝ,
      ∫ σ in (1 - r)..c, ((σ : ℂ) + (u : ℂ) * I - 1)⁻¹ =
        ∫ σ in (-r)..(c - 1), ((σ : ℂ) + (u : ℂ) * I)⁻¹ := by
    intro u
    have h1 := intervalIntegral.integral_comp_sub_right
      (f := fun σ : ℝ ↦ ((σ : ℂ) + (u : ℂ) * I)⁻¹) (a := 1 - r) (b := c) (1 : ℝ)
    simp only [sub_sub_cancel_left, Complex.ofReal_sub, Complex.ofReal_one] at h1
    refine Eq.trans ?_ h1
    exact intervalIntegral.integral_congr fun σ _ ↦ by congr 1; ring
  have hbot : ∫ σ in (1 - r)..c, ((σ : ℂ) + (-T : ℝ) * I - 1)⁻¹ =
      ∫ σ in (-r)..(c - 1), ((σ : ℂ) + (-T : ℝ) * I)⁻¹ := by
    simpa [Complex.ofReal_neg] using hshift_h (-T)
  have htop : ∫ σ in (1 - r)..c, ((σ : ℂ) + (T : ℝ) * I - 1)⁻¹ =
      ∫ σ in (-r)..(c - 1), ((σ : ℂ) + (T : ℝ) * I)⁻¹ := hshift_h T
  have hright : ∫ t in (-T)..T, ((c : ℂ) + t * I - 1)⁻¹ =
      2 * (Real.arctan (T / (c - 1)) : ℂ) := by
    have heq : (fun t : ℝ ↦ ((c : ℂ) + t * I - 1)⁻¹) =
        fun t : ℝ ↦ (((c - 1 : ℝ) : ℂ) + t * I)⁻¹ := by ext t; congr 1; push_cast; ring
    rw [heq, integral_inv_vertical_eq_two_arctan (sub_pos.mpr hc).ne' T]
  have hleft : ∫ t in (-T)..T, (((1 - r : ℝ) : ℂ) + t * I - 1)⁻¹ =
      2 * (Real.arctan (T / -r) : ℂ) := by
    have heq : (fun t : ℝ ↦ (((1 - r : ℝ) : ℂ) + t * I - 1)⁻¹) =
        fun t : ℝ ↦ (((-r : ℝ) : ℂ) + t * I)⁻¹ := by ext t; congr 1; push_cast; ring
    rw [heq, integral_inv_vertical_eq_two_arctan (neg_ne_zero.mpr hr.ne') T]
  rw [hbot, htop, integral_inv_horizontal_diff_eq hT.ne' (-r) (c - 1), hright, hleft]
  exact TauCeti.arctan_corner_sum_eq_two_mul_pi_mul_I (sub_pos.mpr hc) hr hT

/-- Rectangle contour shift across `[1 - r, c] × [-T, T]` for a meromorphic integrand `H` whose
only pole inside the rectangle is a simple pole at `s = 1` with residue `R` (including `R = 0`). -/
theorem norm_vertical_integral_shift_simple_pole_one {H G : ℂ → ℂ} {R : ℂ}
    {r c T M_v M_h : ℝ} (hr : 0 < r) (hc : 1 < c) (hT : 0 < T)
    (hG : DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T))
    (hHG : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ 1 → G s = H s - R * (s - 1)⁻¹)
    (hleft : ∀ t ∈ Set.Icc (-T) T, ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ M_v / (1 + |t|))
    (htop : ∀ σ ∈ Set.Icc (1 - r) c, ‖H ((σ : ℂ) + (T : ℝ) * I)‖ ≤ M_h)
    (hbot : ∀ σ ∈ Set.Icc (1 - r) c, ‖H ((σ : ℂ) + (-T : ℝ) * I)‖ ≤ M_h) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R‖ ≤
      M_v * Real.log (1 + T) / π + M_h * (c - (1 - r)) / π := by
  have hac : 1 - r ≤ c := by linarith
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨1 - r, -T⟩ ⟨c, T⟩
    (by simpa using hG)
  simp only [smul_eq_mul] at hcauchy
  have hcont_G : ContinuousOn G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := hG.continuousOn
  have hsplit_seg : ∀ (γ : ℝ → ℂ) (u v : ℝ), Continuous γ →
      (∀ t ∈ Set.uIcc u v, γ t ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) →
      (∀ t ∈ Set.uIcc u v, γ t ≠ 1) →
      ∫ t in u..v, G (γ t) = (∫ t in u..v, H (γ t)) - R * ∫ t in u..v, (γ t - 1)⁻¹ := by
    intro γ u v hγ_cont hγ_mem hγ_ne
    have hG_int : IntervalIntegrable (fun t ↦ G (γ t)) volume u v :=
      (hcont_G.comp hγ_cont.continuousOn hγ_mem).intervalIntegrable
    have hinv_int : IntervalIntegrable (fun t ↦ R * (γ t - 1)⁻¹) volume u v :=
      (continuousOn_const.mul ((hγ_cont.continuousOn.sub continuousOn_const).inv₀
        fun t ht ↦ sub_ne_zero.mpr (hγ_ne t ht))).intervalIntegrable
    have hH_eq : Set.EqOn (fun t ↦ H (γ t)) (fun t ↦ G (γ t) + R * (γ t - 1)⁻¹) (Set.uIcc u v) := by
      intro t ht; dsimp only; rw [hHG (γ t) (hγ_mem t ht) (hγ_ne t ht)]; ring
    have hH_int : IntervalIntegrable (fun t ↦ H (γ t)) volume u v :=
      (hG_int.add hinv_int).congr fun t ht ↦ (hH_eq (Set.uIoc_subset_uIcc ht)).symm
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hH_int hinv_int]
    exact intervalIntegral.integral_congr fun t ht ↦ hHG (γ t) (hγ_mem t ht) (hγ_ne t ht)
  have hbot_eq := hsplit_seg (fun σ ↦ (σ : ℂ) + (-T : ℝ) * I) (1 - r) c
    (Complex.continuous_ofReal.add continuous_const)
    (fun σ hσ ↦ ⟨by simpa using hσ, by simp [hT.le]⟩)
    (fun σ _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
  have htop_eq := hsplit_seg (fun σ ↦ (σ : ℂ) + (T : ℝ) * I) (1 - r) c
    (Complex.continuous_ofReal.add continuous_const)
    (fun σ hσ ↦ ⟨by simpa using hσ, by simp [hT.le]⟩)
    (fun σ _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
  have hright_eq := hsplit_seg (fun t ↦ (c : ℂ) + t * I) (-T) T
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun t ht ↦ ⟨by simp [hac], by simpa using ht⟩)
    (fun t _ h ↦ by have := congrArg Complex.re h; simp [hc.ne'] at this)
  have hleft_eq := hsplit_seg (fun t ↦ ((1 - r : ℝ) : ℂ) + t * I) (-T) T
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun t ht ↦ ⟨by simp [hac], by simpa using ht⟩)
    (fun t _ h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hcauchy
  have hres := integral_rect_inv_sub_one hr hc hT
  have hsplit : I * ((∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R) =
      I * (∫ t in (-T)..T, H (((1 - r : ℝ) : ℂ) + t * I)) +
        (∫ σ in (1 - r)..c, H ((σ : ℂ) + (T : ℝ) * I)) -
        ∫ σ in (1 - r)..c, H ((σ : ℂ) + (-T : ℝ) * I) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination hcauchy + R * hres
  have hnorm_left : ‖∫ t in (-T)..T, H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
      2 * M_v * Real.log (1 + T) := by
    have hbd : ‖∫ t in (-T)..T, H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
        ∫ t in (-T)..T, M_v * (1 + |t|)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
      · refine Filter.Eventually.of_forall fun t ht ↦ ?_
        simpa [div_eq_mul_inv] using hleft t ⟨ht.1.le, ht.2⟩
      · exact ((continuous_const.add continuous_abs).continuousOn.inv₀
          (fun t _ ↦ by simp only [Pi.add_apply]; linarith [abs_nonneg t])).const_mul
            M_v |>.intervalIntegrable
    rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs_eq T hT.le] at hbd
    linarith
  have hnorm_top : ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (T : ℝ) * I)‖ ≤ M_h * (c - (1 - r)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - r) (b := c)
      (C := M_h) (f := fun σ : ℝ ↦ H ((σ : ℂ) + (T : ℝ) * I)) fun σ hσ ↦
        htop σ (by rw [Set.uIoc_of_le hac] at hσ; exact ⟨hσ.1.le, hσ.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hac)] at this
  have hnorm_bot : ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (-T : ℝ) * I)‖ ≤ M_h * (c - (1 - r)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - r) (b := c)
      (C := M_h) (f := fun σ : ℝ ↦ H ((σ : ℂ) + (-T : ℝ) * I)) fun σ hσ ↦
        hbot σ (by rw [Set.uIoc_of_le hac] at hσ; exact ⟨hσ.1.le, hσ.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hac)] at this
  have hnorm_I : ‖(∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R‖ ≤
      2 * M_v * Real.log (1 + T) + 2 * M_h * (c - (1 - r)) := by
    calc
      ‖(∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R‖
        = ‖I * ((∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R)‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖I * ∫ t in (-T)..T, H (((1 - r : ℝ) : ℂ) + t * I)‖ +
            ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (T : ℝ) * I)‖ +
            ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (-T : ℝ) * I)‖ := by
            rw [hsplit]
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
      _ = ‖∫ t in (-T)..T, H (((1 - r : ℝ) : ℂ) + t * I)‖ +
            ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (T : ℝ) * I)‖ +
            ‖∫ σ in (1 - r)..c, H ((σ : ℂ) + (-T : ℝ) * I)‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * M_v * Real.log (1 + T) + 2 * M_h * (c - (1 - r)) := by linarith
  have hfactor : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R =
      ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R) := by
    have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [mul_sub, inv_mul_cancel_left₀ hpi]
  rw [hfactor, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    (2 * π)⁻¹ * ‖(∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ((2 * π : ℝ) : ℂ) * R‖
      ≤ (2 * π)⁻¹ * (2 * M_v * Real.log (1 + T) + 2 * M_h * (c - (1 - r))) :=
        mul_le_mul_of_nonneg_left hnorm_I (by positivity)
    _ = M_v * Real.log (1 + T) / π + M_h * (c - (1 - r)) / π := by field_simp

/-! ### Part 3: Exponential-Sqrt-Log Bounds & Unified Perron–Contour Transfer -/

private lemma pow_mul_exp_neg_sqrt_le (α : ℝ) (hα : 0 < α) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-α * Real.sqrt u) ≤ K := by
  let K : ℝ := ((2 * k).factorial : ℝ) / α ^ (2 * k)
  refine ⟨K, by positivity, fun u hu ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (α * Real.sqrt u) (by positivity) (2 * k)
  have hpow : (α * Real.sqrt u) ^ (2 * k) = α ^ (2 * k) * u ^ k := by
    rw [mul_pow, pow_mul (Real.sqrt u), Real.sq_sqrt hu]
  rw [hpow] at h1
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : α ^ (2 * k) * u ^ k ≤ ((2 * k).factorial : ℝ) * Real.exp (α * Real.sqrt u) := by
    linarith [(div_le_iff₀ hfac_pos).mp h1]
  have h3 : u ^ k ≤ K * Real.exp (α * Real.sqrt u) := by
    dsimp only [K]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  calc
    u ^ k * Real.exp (-α * Real.sqrt u)
      ≤ (K * Real.exp (α * Real.sqrt u)) * Real.exp (-α * Real.sqrt u) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = K * Real.exp (α * Real.sqrt u + (-α * Real.sqrt u)) := by rw [mul_assoc, ← Real.exp_add]
    _ = K := by simp

/-- For every `α > 0` and real exponent `B`, `(log x) ^ B * exp (-α √(log x))` is uniformly bounded
for `x ≥ 3`. -/
theorem rpow_log_mul_exp_neg_sqrt_le (α B : ℝ) (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      (Real.log x) ^ B * Real.exp (-α * Real.sqrt (Real.log x)) ≤ K := by
  let k : ℕ := Nat.ceil (max B 0)
  obtain ⟨K, hK_pos, hK⟩ := pow_mul_exp_neg_sqrt_le α hα k
  refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hpow : (Real.log x) ^ B ≤ (Real.log x) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 ((le_max_left B 0).trans (Nat.le_ceil _))
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans (hK (Real.log x) (by linarith))

/-- Elementary bound `-log (c₀ / √u) ≤ 2 u / c₀` for `0 < c₀ ≤ 1` and `4 ≤ u`. -/
theorem neg_log_div_sqrt_le {c₀ u : ℝ} (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hu4 : 4 ≤ u) :
    -Real.log (c₀ / Real.sqrt u) ≤ 2 * u / c₀ := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  rw [Real.log_div hc₀.ne' hsqrt_pos.ne', neg_sub]
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have h2 : -Real.log c₀ ≤ 1 / c₀ := by
    rw [← Real.log_inv, one_div]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hc₀)).trans (by linarith)
  have hsq_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have h1c : 1 / c₀ ≤ u / c₀ := div_le_div_of_nonneg_right (by linarith) hc₀.le
  have huc : u ≤ u / c₀ := le_div_self (by linarith) hc₀ hc₀_le
  have hadd : u / c₀ + u / c₀ = 2 * u / c₀ := by ring
  linarith

private lemma norm_inv_le_two_div_one_add_abs {a t : ℝ} (ha : 3 / 4 ≤ a) :
    ‖((a : ℂ) + t * I)‖⁻¹ ≤ 2 / (1 + |t|) := by
  have h1 : (1 + |t|) / 2 ≤ ‖(a : ℂ) + t * I‖ := by
    have hsq : ((1 + |t|) / 2) ^ 2 ≤ a ^ 2 + t ^ 2 := by
      have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1), hsq_abs]
    have hnorm_sq : ‖(a : ℂ) + t * I‖ ^ 2 = a ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  rw [show (2 : ℝ) / (1 + |t|) = ((1 + |t|) / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) h1

/-- Unified Perron + rectangle contour shift estimate at `y = N + 1 / 2`, `u = log y`,
`r = c₀ / √u`, `T = exp (c₀ √u)`, `c = 1 + 1 / u`. -/
theorem perron_rect_shift_error {C_p : ℝ} (hC_p : 0 < C_p)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    {N : ℕ} (hN : 3 ≤ N) {y u r T c c₀ M_coef : ℝ}
    (hy_eq : y = (N : ℝ) + 1 / 2) (hu_eq : u = Real.log y)
    (hr_eq : r = c₀ / Real.sqrt u) (hT_eq : T = Real.exp (c₀ * Real.sqrt u))
    (hc_eq : c = 1 + 1 / u)
    (hc₀ : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20) (hM_coef : 0 < M_coef)
    (hu4 : 4 ≤ u) (hT2 : 2 ≤ T)
    {f : ℕ → ℂ} (hf_bd : ∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n)
    {F G : ℂ → ℂ} {R : ℂ}
    (hFL : ∀ t : ℝ, LSeries f ((c : ℂ) + t * I) = F ((c : ℂ) + t * I))
    (hG : DifferentiableOn ℂ G (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T))
    (hHG : ∀ s ∈ Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T, s ≠ 1 →
      G s = F s * ((y : ℂ) ^ s / s) - R * (s - 1)⁻¹)
    (hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
      ‖F z‖ ≤ M_coef * u ^ 2) :
    ‖(∑ n ∈ Icc 1 N, f n) - R‖ ≤
      (C_p + 20 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hy_pos : 0 < y := by linarith
  have hsqrt_u_ge2 : 2 ≤ Real.sqrt u := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt hu4
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr20 : r ≤ 1 / 20 := by rw [hr_eq]; exact (div_le_self hc₀.le (by linarith)).trans hc₀_20
  have hc_gt1 : 1 < c := by rw [hc_eq]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hc_le2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  let H : ℂ → ℂ := fun s ↦ F s * ((y : ℂ) ^ s / s)
  have hper : ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
      ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * u ^ 2 / T := by
    simpa [hy_eq, hu_eq, hc_eq] using hperron N T f hN hT2 hf_bd
  have hint_eq : ∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t =
      ∫ t in (-T)..T, H ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [H]; rw [TauCeti.perronIntegrand_def, hFL t]
  rw [hint_eq] at hper
  let M_ld : ℝ := M_coef * u ^ 2
  have hM_ld_pos : 0 < M_ld := by positivity
  have hleft_bd : ∀ t ∈ Set.Icc (-T) T,
      ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ (2 * M_ld * y ^ (1 - r)) / (1 + |t|) := by
    intro t ht
    let z : ℂ := ((1 - r : ℝ) : ℂ) + t * I
    have hz_re : z.re = 1 - r := by simp [z]
    have hz_im : z.im = t := by simp [z]
    have hdist : r ≤ ‖z - 1‖ := by
      have h1 := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, hz_re, one_re, show 1 - r - 1 = -r by ring, abs_neg,
        abs_of_pos hr_pos] at h1
      exact h1
    have hFz := hF_bd z (by linarith) (by linarith) (by rw [hz_im]; exact abs_le.mpr ht) hdist
    have hpow : ‖(y : ℂ) ^ z‖ = y ^ (1 - r) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re]
    have hinv : ‖z‖⁻¹ ≤ 2 / (1 + |t|) := norm_inv_le_two_div_one_add_abs (by linarith)
    dsimp only [H]
    rw [norm_mul, norm_div, hpow, div_eq_mul_inv]
    calc
      ‖F z‖ * (y ^ (1 - r) * ‖z‖⁻¹)
        ≤ M_ld * (y ^ (1 - r) * (2 / (1 + |t|))) :=
          mul_le_mul hFz (mul_le_mul_of_nonneg_left hinv (by positivity))
            (by positivity) hM_ld_pos.le
      _ = (2 * M_ld * y ^ (1 - r)) / (1 + |t|) := by ring
  have hhoriz_bd : ∀ (u_im : ℝ), |u_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (u_im : ℝ) * I)‖ ≤ 3 * M_ld * y / T := by
    intro u_im hu_im σ hσ
    let z : ℂ := (σ : ℂ) + (u_im : ℝ) * I
    have hz_re : z.re = σ := by simp [z]
    have hz_im : z.im = u_im := by simp [z]
    have hdist : r ≤ ‖z - 1‖ := by
      have h1 := Complex.abs_im_le_norm (z - 1)
      rw [Complex.sub_im, hz_im, one_im, sub_zero, hu_im] at h1
      linarith
    have hFz := hF_bd z (by linarith [hσ.1]) (by linarith [hσ.2]) (by rw [hz_im, hu_im]) hdist
    have hpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re]
      have h1 : y ^ σ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
      have h2 : y ^ c ≤ 3 * y := by
        rw [hc_eq, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos, ← hu_eq,
          mul_one_div_cancel (by linarith : u ≠ 0)]
        nlinarith [Real.exp_one_lt_d9]
      linarith
    have hnorm_z : T ≤ ‖z‖ := by rw [← hu_im, ← hz_im]; exact Complex.abs_im_le_norm z
    dsimp only [H]
    rw [norm_mul, norm_div]
    calc
      ‖F z‖ * (‖(y : ℂ) ^ z‖ / ‖z‖)
        ≤ M_ld * (3 * y / T) :=
          mul_le_mul hFz (div_le_div₀ (by positivity) hpow (by linarith) hnorm_z)
            (by positivity) hM_ld_pos.le
      _ = 3 * M_ld * y / T := by ring
  have hshift := norm_vertical_integral_shift_simple_pole_one (R := R) hr_pos hc_gt1
    (by linarith) hG hHG hleft_bd
    (hhoriz_bd T (abs_of_pos (by linarith)))
    (hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have hyr_eq : y ^ (1 - r) = y * Real.exp (-c₀ * Real.sqrt u) := by
    rw [Real.rpow_sub hy_pos, Real.rpow_one, div_eq_mul_inv,
      ← Real.rpow_neg hy_pos.le, Real.rpow_def_of_pos hy_pos, ← hu_eq, hr_eq]
    congr 2
    have hmul : u * -(c₀ / Real.sqrt u) = -c₀ * (u / Real.sqrt u) := by ring
    rw [hmul, Real.div_sqrt]
  have hTinv_eq : T⁻¹ = Real.exp (-c₀ * Real.sqrt u) := by
    rw [hT_eq, ← Real.exp_neg, neg_mul]
  have hlog1T : Real.log (1 + T) ≤ u := by
    have h2 : Real.log (1 + T) ≤ Real.log 2 + c₀ * Real.sqrt u := by
      calc
        Real.log (1 + T) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log T := Real.log_mul two_ne_zero (by positivity)
        _ = Real.log 2 + c₀ * Real.sqrt u := by rw [hT_eq, Real.log_exp]
    have hsq_le : Real.sqrt u ≤ u := by
      have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hca_le : c - (1 - r) ≤ 2 := by linarith
  have htri : ‖(∑ n ∈ Icc 1 N, f n) - R‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R‖ := by
    have := norm_sub_le
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - R)
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) - ∑ n ∈ Icc 1 N, f n)
    simpa [sub_sub_sub_cancel_left, add_comm] using this
  have hterm1 : C_p * y * u ^ 2 / T ≤ C_p * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rw [div_eq_mul_inv, hTinv_eq]
    have hCy : 0 ≤ C_p * y := by positivity
    have : u ^ 2 ≤ u ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hlog1T_nn : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hca_nn : 0 ≤ c - (1 - r) := by linarith
  have hterm2 : 2 * M_ld * y ^ (1 - r) * Real.log (1 + T) / π ≤
      (2 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rw [hyr_eq]
    have h1 : 2 * M_ld * (y * Real.exp (-c₀ * Real.sqrt u)) * Real.log (1 + T) / π ≤
        2 * M_ld * (y * Real.exp (-c₀ * Real.sqrt u)) * u :=
      (div_le_self (by positivity) hpi1).trans (by gcongr)
    refine h1.trans_eq ?_
    dsimp only [M_ld]; ring
  have hterm3 : (3 * M_ld * y / T) * (c - (1 - r)) / π ≤
      (18 * M_coef) * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by
    rw [div_eq_mul_inv (3 * M_ld * y) T, hTinv_eq]
    have h1 : (3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u)) * (c - (1 - r)) / π ≤
        6 * M_ld * y * Real.exp (-c₀ * Real.sqrt u) := by
      refine (div_le_self (by positivity) hpi1).trans ?_
      have := mul_le_mul_of_nonneg_left hca_le
        (by positivity : 0 ≤ 3 * M_ld * y * Real.exp (-c₀ * Real.sqrt u))
      linarith
    refine h1.trans ?_
    have hu23 : u ^ 2 ≤ u ^ 3 := by nlinarith
    have hnn : 0 ≤ M_coef * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by positivity
    dsimp only [M_ld]
    calc
      6 * (M_coef * u ^ 2) * y * Real.exp (-c₀ * Real.sqrt u)
        ≤ 6 * (M_coef * u ^ 3) * y * Real.exp (-c₀ * Real.sqrt u) := by gcongr
      _ ≤ 18 * M_coef * y * u ^ 3 * Real.exp (-c₀ * Real.sqrt u) := by linarith
  linarith

end MeasureTheory.PolynomialSiegelWalfisz
