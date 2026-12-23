module

public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion
public import PaperLib.NumberTheory.Sieve.CompositeConductorBV
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted Chebyshev Prime-Log Intervals and Weighted Selberg Bombieri–Vinogradov Bounds

This module develops two analytic-sieve inputs for prime tuples in arithmetic progressions under
standard Lean axioms:

1. **Shifted Chebyshev `[N, 4N)` prime-log interval lower bound**
   (`Nat.exists_theta_four_mul_sub_ge`): for every shift bound $B_0 \in \mathbb{N}$, there exists
   $N_0 \ge 2$ such that $\vartheta(4N + h - 1) - \vartheta(N + h - 1) \ge (\log 2)\, N$ uniformly
   for all $N \ge N_0$ and $0 \le h < B_0$.
2. **Trivial progression bound and squarefree divisor-power totient moments**
   (`Nat.totient_mul_maxThetaModError_le`,
   `Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le`): the elementary bound
   $\varphi(q)\, E_\vartheta(x; q) \le 4 x \log x$ for $1 \le q \le x$ ($x \ge 3$) and the
   inductive Landau moment bound
   $\sum_{1 \le M \le Q,\, \mu^2(M)=1} m^{\omega(M)} / \varphi(M) \le (4(1 + \log Q))^m$.
3. **Divisor-multiplicity Cauchy–Schwarz Bombieri–Vinogradov bound**
   (`Nat.exists_sum_selbergSupport_maxThetaModError_le`): grouping cross-coprime pairs
   $(v'_1, v'_2) \in \mathcal{D}_d(W, R)^2$ by the squarefree modulus
   $M = \prod_i \mathrm{lcm}(v'_{1,i}, v'_{2,i}) < R^2$ with fiber multiplicity $\le \tau(M)^{2d}$
   and applying Cauchy–Schwarz against the composite-modulus Bombieri–Vinogradov theorem yields an
   arbitrary logarithmic saving $O_{d, W, A}(x / (\log x)^A)$ whenever
   $W R^2 \le \sqrt{x} / (\log x)^B$.
4. **Concrete evaluation and sharpness witnesses** (`Nat.theta_seven_sub_theta_two_pos`,
   `Nat.theta_four_mul_two_add_sub_eq_zero`, `Nat.selbergSupportFinset_one_two_two`).

## Main declarations

- `Nat.exists_theta_four_mul_sub_ge`: uniform $(\log 2)\, N$ lower bound for shifted Chebyshev
  prime-log intervals $\vartheta(4N + h - 1) - \vartheta(N + h - 1)$.
- `Nat.totient_mul_maxThetaModError_le`: trivial pointwise progression bound
  $\varphi(q)\, E_\vartheta(x; q) \le 4 x \log x$ for $1 \le q \le x$ and $x \ge 3$.
- `Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le`: inductive squarefree moment bound
  $\sum_{1 \le M \le Q,\, \mu^2(M)=1} m^{\omega(M)} / \varphi(M) \le (4(1 + \log Q))^m$.
- `Nat.exists_sum_selbergSupport_maxThetaModError_le`: cross-coprime Selberg double-sum
  Bombieri–Vinogradov bound for `Chebyshev.maxThetaModError`.
- `Nat.theta_seven_sub_theta_two_pos`, `Nat.theta_four_mul_two_add_sub_eq_zero`,
  `Nat.selbergSupportFinset_one_two_two`: explicit evaluation and threshold-sharpness witnesses.
-/

public section

namespace Nat

/-! ### 1. Shifted Chebyshev `[N, 4N)` prime-log interval lower bound -/

private lemma fourth_root_pow_four {z : ℝ} (hz : 0 ≤ z) :
    (Real.sqrt (Real.sqrt z)) ^ 4 = z := by
  calc (Real.sqrt (Real.sqrt z)) ^ 4
      = ((Real.sqrt (Real.sqrt z)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt z) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg z)]
    _ = z := Real.sq_sqrt hz

private lemma one_le_fourth_root {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ Real.sqrt (Real.sqrt z) := by
  have h1 : 1 ≤ Real.sqrt z := by simpa using Real.sqrt_le_sqrt hz
  simpa using Real.sqrt_le_sqrt h1

private lemma log_le_four_mul_fourth_root {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ 4 * Real.sqrt (Real.sqrt z) := by
  set s : ℝ := Real.sqrt (Real.sqrt z)
  have hs1 : 1 ≤ s := one_le_fourth_root hz
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hz_eq : z = s ^ 4 := (fourth_root_pow_four (zero_le_one.trans hz)).symm
  have hs_log : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  rw [hz_eq, Real.log_pow]
  push_cast
  linarith

private lemma theta_four_mul_pred_err_le {B₀ N : ℕ} (hN : 2 ≤ N) :
    2 * Real.log 2 * (1 + (B₀ : ℝ)) +
      Real.log (((4 * N - 1 : ℕ) : ℝ) + 2) +
      2 * Real.sqrt ((4 * N - 1 : ℕ) : ℝ) * Real.log ((4 * N - 1 : ℕ) : ℝ) ≤
      (2 * (B₀ : ℝ) + 38) * (Real.sqrt (Real.sqrt (N : ℝ))) ^ 3 := by
  set x_N : ℝ := ((4 * N - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hN1_cast : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_eq : x_N = 4 * (N : ℝ) - 1 := by
    dsimp [x_N]; rw [Nat.cast_sub (by omega : 1 ≤ 4 * N)]; push_cast; rfl
  have hx_ge1 : 1 ≤ x_N := by linarith
  have hx_le : x_N ≤ 4 * (N : ℝ) := by linarith
  have hs1 : 1 ≤ s := one_le_fourth_root hN1_cast
  have hs_sq : s ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg (N : ℝ))
  have hs3_ge1 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have hs_le_s3 : s ≤ s ^ 3 := by nlinarith [sq_nonneg (s - 1)]
  have hlogN : Real.log (N : ℝ) ≤ 4 * s := log_le_four_mul_fourth_root hN1_cast
  have hl2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm1 : 2 * Real.log 2 * (1 + (B₀ : ℝ)) ≤ (2 + 2 * (B₀ : ℝ)) * s ^ 3 := by
    have h1 : 2 * Real.log 2 * (1 + (B₀ : ℝ)) ≤ 2 * (1 + (B₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (1 + (B₀ : ℝ))) hs3_ge1]
  have hterm2 : Real.log (x_N + 2) ≤ 8 * s ^ 3 := by
    have hlog5N : Real.log (x_N + 2) ≤ Real.log 5 + Real.log (N : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) (by linarith : x_N + 2 ≤ 5 * (N : ℝ))
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hsqrt_x : Real.sqrt x_N ≤ 2 * s ^ 2 := by
    calc Real.sqrt x_N ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hx_le
      _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]; norm_num
      _ = 2 * s ^ 2 := by rw [Real.sqrt_sq (by norm_num), hs_sq]
  have hlog_x : Real.log x_N ≤ 7 * s := by
    have hlog4N : Real.log x_N ≤ Real.log 4 + Real.log (N : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; exact Real.log_le_log (by linarith) hx_le
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hterm3 : 2 * Real.sqrt x_N * Real.log x_N ≤ 28 * s ^ 3 := by
    linarith [mul_le_mul hsqrt_x hlog_x (Real.log_nonneg hx_ge1) (by positivity)]
  linarith

/-- Uniform Chebyshev prime-log lower bound on shifted intervals $[N + h, 4N + h)$: for every
shift bound $B_0 \in \mathbb{N}$, there exists $N_0 \ge 2$ such that for all $N \ge N_0$ and
$h < B_0$, $\vartheta(4N + h - 1) - \vartheta(N + h - 1) \ge (\log 2)\, N$. -/
theorem exists_theta_four_mul_sub_ge (B₀ : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N h : ℕ}, N₀ ≤ N → h < B₀ →
      (Real.log 2) * (N : ℝ) ≤
        Chebyshev.theta ((4 * N + h - 1 : ℕ) : ℝ) -
          Chebyshev.theta ((N + h - 1 : ℕ) : ℝ) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₀ : ℕ := max 2 ⌈(2 * (B₀ : ℝ) + 38) / Real.log 2⌉₊
  let N₀ : ℕ := M₀ ^ 4
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hN₀_ge2 : 2 ≤ N₀ := by
    calc 2 ≤ 2 ^ 4 := by decide
      _ ≤ M₀ ^ 4 := Nat.pow_le_pow_left hM₀_ge2 4
  refine ⟨N₀, hN₀_ge2, fun {N h} hN hh ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀_ge2.trans hN
  set s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hM₀_le_s : (M₀ : ℝ) ≤ s := by
    have hpow4 : ((M₀ : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) := by
      calc ((M₀ : ℝ) ^ 2) ^ 2 = (M₀ : ℝ) ^ 4 := by ring
        _ = (N₀ : ℝ) := by dsimp [N₀]; push_cast; rfl
        _ ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow2 : (M₀ : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      simpa [Real.sqrt_sq (sq_nonneg (M₀ : ℝ))] using Real.sqrt_le_sqrt hpow4
    simpa [s, Real.sqrt_sq (Nat.cast_nonneg M₀)] using Real.sqrt_le_sqrt hpow2
  have herr_le_log2N :
      (2 * (B₀ : ℝ) + 38) * s ^ 3 ≤ Real.log 2 * (N : ℝ) := by
    have hdiv_le : (2 * (B₀ : ℝ) + 38) / Real.log 2 ≤ s :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right 2 _)).trans hM₀_le_s)
    have hlin : 2 * (B₀ : ℝ) + 38 ≤ Real.log 2 * s := by
      have := (div_le_iff₀ hl2_pos).mp hdiv_le
      linarith
    calc (2 * (B₀ : ℝ) + 38) * s ^ 3
        ≤ (Real.log 2 * s) * s ^ 3 := mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = Real.log 2 * s ^ 4 := by ring
      _ = Real.log 2 * (N : ℝ) := by rw [fourth_root_pow_four (Nat.cast_nonneg N)]
  let x_N : ℝ := ((4 * N - 1 : ℕ) : ℝ)
  let y_N : ℝ := ((N + B₀ : ℕ) : ℝ)
  have hx_eq : x_N = 4 * (N : ℝ) - 1 := by
    dsimp [x_N]; rw [Nat.cast_sub (by omega : 1 ≤ 4 * N)]; push_cast; rfl
  have hN2_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have htheta_lo := Chebyshev.theta_ge' (x := x_N) (by linarith)
  have htheta_hi : Chebyshev.theta y_N ≤ 2 * Real.log 2 * ((N : ℝ) + (B₀ : ℝ)) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    calc Chebyshev.theta y_N
        ≤ Real.log 4 * y_N := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ = 2 * Real.log 2 * ((N : ℝ) + (B₀ : ℝ)) := by
          dsimp [y_N]; rw [h4]; push_cast; ring
  have hbase_diff : Real.log 2 * (N : ℝ) ≤ Chebyshev.theta x_N - Chebyshev.theta y_N := by
    have herr : 2 * Real.log 2 * (1 + (B₀ : ℝ)) + Real.log (x_N + 2) +
        2 * Real.sqrt x_N * Real.log x_N ≤ Real.log 2 * (N : ℝ) :=
      (theta_four_mul_pred_err_le (B₀ := B₀) hN2).trans herr_le_log2N
    have hmain : (x_N - 1) * Real.log 2 - 2 * Real.log 2 * ((N : ℝ) + (B₀ : ℝ)) =
        2 * Real.log 2 * (N : ℝ) - 2 * Real.log 2 * (1 + (B₀ : ℝ)) := by
      rw [hx_eq]; ring
    linarith
  have hmono_hi : Chebyshev.theta x_N ≤ Chebyshev.theta ((4 * N + h - 1 : ℕ) : ℝ) :=
    Chebyshev.theta_mono (Nat.cast_le.mpr (by omega : 4 * N - 1 ≤ 4 * N + h - 1))
  have hmono_lo : Chebyshev.theta ((N + h - 1 : ℕ) : ℝ) ≤ Chebyshev.theta y_N :=
    Chebyshev.theta_mono (Nat.cast_le.mpr (by omega : N + h - 1 ≤ N + B₀))
  linarith

/-! ### 2. Trivial pointwise progression bound for `Chebyshev.maxThetaModError` -/

private lemma card_filter_modEq_le_div_add_one (K q a : ℕ) :
    (((Finset.Ioc 0 K).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card) ≤ K / q + 1 := by
  set S := (Finset.Ioc 0 K).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])
  have hinj : Set.InjOn (fun p : ℕ ↦ p / q) (S : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hdiv
    have hm₁ : p₁ % q = a % q :=
      Int.natCast_modEq_iff.mp (Finset.mem_filter.mp hp₁).2.2
    have hm₂ : p₂ % q = a % q :=
      Int.natCast_modEq_iff.mp (Finset.mem_filter.mp hp₂).2.2
    have hdiv' : p₁ / q = p₂ / q := hdiv
    calc p₁ = q * (p₁ / q) + p₁ % q := (Nat.div_add_mod p₁ q).symm
      _ = q * (p₂ / q) + p₂ % q := by rw [hdiv', hm₁, hm₂]
      _ = p₂ := Nat.div_add_mod p₂ q
  have hsub : S.image (fun p : ℕ ↦ p / q) ⊆ Finset.range (K / q + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hpK : p ≤ K := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpK))
  calc S.card
      = (S.image (fun p : ℕ ↦ p / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (K / q + 1)).card := Finset.card_le_card hsub
    _ = K / q + 1 := Finset.card_range _

private lemma totient_mul_thetaIntMod_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 3 ≤ x)
    (hqx : (q : ℝ) ≤ x) (a : ℕ) :
    (q.totient : ℝ) * Chebyshev.thetaIntMod x q a ≤ 2 * x * Real.log x := by
  have hx_nn : 0 ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set S := (Finset.Ioc 0 ⌊x⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])
  have hsum_le : Chebyshev.thetaIntMod x q a ≤ (S.card : ℝ) * Real.log x := by
    rw [Chebyshev.thetaIntMod_def]
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log x := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hp0, hpfl⟩
          exact Real.log_le_log (Nat.cast_pos.mpr hp0)
            ((Nat.cast_le.mpr hpfl).trans (Nat.floor_le hx_nn))
      _ = (S.card : ℝ) * Real.log x := by simp
  have hdiv_le : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    calc ((⌊x⌋₊ / q : ℕ) : ℝ) * (q : ℝ)
        = ((⌊x⌋₊ / q * q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ q)
      _ ≤ x := Nat.floor_le hx_nn
  have hcard_le : (S.card : ℝ) ≤ x / (q : ℝ) + 1 := by
    have hnat : (S.card : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_filter_modEq_le_div_add_one ⌊x⌋₊ q a)
    push_cast at hnat
    linarith
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  have htot_card : (q.totient : ℝ) * (S.card : ℝ) ≤ 2 * x := by
    have hratio : (q.totient : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr htot_le_q
    calc (q.totient : ℝ) * (S.card : ℝ)
        ≤ (q.totient : ℝ) * (x / (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
      _ = x * ((q.totient : ℝ) / (q : ℝ)) + (q.totient : ℝ) := by ring
      _ ≤ x * 1 + x := _root_.add_le_add (mul_le_mul_of_nonneg_left hratio hx_nn)
          (htot_le_q.trans hqx)
      _ = 2 * x := by ring
  calc (q.totient : ℝ) * Chebyshev.thetaIntMod x q a
      ≤ (q.totient : ℝ) * ((S.card : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = ((q.totient : ℝ) * (S.card : ℝ)) * Real.log x := by ring
    _ ≤ (2 * x) * Real.log x := mul_le_mul_of_nonneg_right htot_card hlog_nn
    _ = 2 * x * Real.log x := by ring

/-- Trivial pointwise progression bound for `Chebyshev.maxThetaModError`: for $1 \le q$,
$3 \le x$, and $q \le x$, $\varphi(q)\, E_\vartheta(x; q) \le 4 x \log x$. -/
theorem totient_mul_maxThetaModError_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 3 ≤ x)
    (hqx : (q : ℝ) ≤ x) :
    (q.totient : ℝ) * Chebyshev.maxThetaModError x q ≤ 4 * x * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans hx)
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htheta_le : Chebyshev.theta x ≤ 2 * x * Real.log x := by
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    calc Chebyshev.theta x
        ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx_pos.le
      _ ≤ 2 * x := mul_le_mul_of_nonneg_right hl4 hx_pos.le
      _ ≤ 2 * x * Real.log x := le_mul_of_one_le_right (by positivity) hlog1
  have hmax_le : Chebyshev.maxThetaModError x q ≤
      (4 * x * Real.log x) / (q.totient : ℝ) := by
    refine Chebyshev.maxThetaModError_le (by positivity) fun a _ ↦ ?_
    rw [le_div_iff₀ htot_pos]
    have hU_nn : 0 ≤ Chebyshev.thetaIntMod x q a := by
      rw [Chebyshev.thetaIntMod_def]
      exact Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
    have hV_nn : 0 ≤ Chebyshev.theta x / (q.totient : ℝ) :=
      div_nonneg (Chebyshev.theta_nonneg x) htot_pos.le
    have habs : |Chebyshev.thetaIntMod x q a - Chebyshev.theta x / (q.totient : ℝ)| ≤
        Chebyshev.thetaIntMod x q a + Chebyshev.theta x / (q.totient : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hU_hi := totient_mul_thetaIntMod_le hq hx hqx a
    calc |Chebyshev.thetaIntMod x q a - Chebyshev.theta x / (q.totient : ℝ)| *
          (q.totient : ℝ)
        ≤ (Chebyshev.thetaIntMod x q a + Chebyshev.theta x / (q.totient : ℝ)) *
            (q.totient : ℝ) := mul_le_mul_of_nonneg_right habs htot_pos.le
      _ = (q.totient : ℝ) * Chebyshev.thetaIntMod x q a + Chebyshev.theta x := by
          rw [add_mul, div_mul_cancel₀ _ htot_pos.ne', mul_comm]
      _ ≤ 2 * x * Real.log x + 2 * x * Real.log x := _root_.add_le_add hU_hi htheta_le
      _ = 4 * x * Real.log x := by ring
  calc (q.totient : ℝ) * Chebyshev.maxThetaModError x q
      ≤ (q.totient : ℝ) * ((4 * x * Real.log x) / (q.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hmax_le htot_pos.le
    _ = 4 * x * Real.log x := mul_div_cancel₀ _ htot_pos.ne'

/-! ### 3. Squarefree prime-factor moment and divisor-power totient bounds -/

private lemma pow_succ_card_primeFactors_eq_sum_divisors (m : ℕ) {M : ℕ}
    (hM : Squarefree M) :
    ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card =
      ∑ a ∈ M.divisors, (m : ℝ) ^ a.primeFactors.card := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun a ↦ if a = 0 then 0 else (m : ℝ) ^ a.primeFactors.card, rfl⟩
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [f]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [f]
    have hdisj : Disjoint a.primeFactors b.primeFactors :=
      Finset.disjoint_left.mpr fun p hpa hpb ↦
        (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
            (Nat.dvd_of_mem_primeFactors hpb))
    have hpf : (a * b).primeFactors.card =
        a.primeFactors.card + b.primeFactors.card := by
      rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hdisj]
    simp only [f, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0,
      ↓reduceIte, hpf, _root_.pow_add]
  have hprod : ∏ p ∈ M.primeFactors, (1 + f p) =
      ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card := by
    have hp_eq : ∀ p ∈ M.primeFactors, 1 + f p = ((m + 1 : ℕ) : ℝ) := fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [f, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
        hpp.primeFactors, Finset.card_singleton, pow_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.prod_congr rfl hp_eq, Finset.prod_const]
  rw [← hprod, hf_mult.prodPrimeFactors_one_add_of_squarefree hM]
  exact Finset.sum_congr rfl fun a ha ↦ by
    simp [f, (Nat.pos_of_mem_divisors ha).ne']

private lemma card_divisors_eq_two_pow_card_primeFactors {M : ℕ} (hM : Squarefree M) :
    (M.divisors.card : ℝ) = (2 : ℝ) ^ M.primeFactors.card := by
  have h := pow_succ_card_primeFactors_eq_sum_divisors 1 hM
  norm_num at h
  exact h.symm

/-- Inductive Landau moment bound over squarefree integers up to $Q \ge 1$: for every $m \in
\mathbb{N}$, $\sum_{1 \le M \le Q,\, \mu^2(M)=1} m^{\omega(M)} / \varphi(M) \le
(4(1 + \log Q))^m$. -/
theorem sum_Icc_squarefree_pow_card_primeFactors_div_totient_le (m : ℕ) {Q : ℕ}
    (hQ : 1 ≤ Q) :
    ∑ M ∈ (Finset.Icc 1 Q).filter Squarefree,
      (m : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) ≤
      (4 * (1 + Real.log (Q : ℝ))) ^ m := by
  set S_Q := (Finset.Icc 1 Q).filter Squarefree
  induction m with
  | zero =>
    rw [pow_zero]
    have h1_mem : 1 ∈ S_Q := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
    have hterm : ∀ M ∈ S_Q,
        ((0 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) =
          if M = 1 then 1 else 0 := by
      intro M hM
      rcases eq_or_ne M 1 with rfl | hne
      · simp
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hM0 : M ≠ 0 := (Finset.mem_filter.mp hM).2.ne_zero
        have hcard_ne : M.primeFactors.card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hM0⟩⟩
        simp [hne, zero_pow hcard_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S_Q 1 (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ (h h1_mem).elim]
  | succ m ih =>
    let f : ℕ → ℝ := fun a ↦ (m : ℝ) ^ a.primeFactors.card / (a.totient : ℝ)
    let g : ℕ → ℝ := fun b ↦ 1 / (b.totient : ℝ)
    have hexpand : ∀ M ∈ S_Q,
        ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) =
          ∑ a ∈ M.divisors, f a * g (M / a) := by
      intro M hM
      have hM_sq : Squarefree M := (Finset.mem_filter.mp hM).2
      rw [pow_succ_card_primeFactors_eq_sum_divisors m hM_sq, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdvd : a ∣ M := Nat.dvd_of_mem_divisors ha
      have hmul : a * (M / a) = M := Nat.mul_div_cancel' hdvd
      have hcop : a.Coprime (M / a) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hM_sq)).1
      have htot : (M.totient : ℝ) = (a.totient : ℝ) * ((M / a).totient : ℝ) := by
        conv_lhs => rw [← hmul]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      dsimp [f, g]; rw [htot]; ring
    let T := S_Q.sigma (fun M ↦ M.divisors)
    let ψ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 / p.2)
    have hψ_maps : ∀ p ∈ T, ψ p ∈ S_Q ×ˢ Finset.Icc 1 Q := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hM_mem, ha_div⟩
      rcases Finset.mem_filter.mp hM_mem with ⟨hM_Icc, hM_sq⟩
      rcases Finset.mem_Icc.mp hM_Icc with ⟨hM1, hMQ⟩
      have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors ha_div
      have ha_pos : 0 < p.2 := Nat.pos_of_mem_divisors ha_div
      have ha_le : p.2 ≤ p.1 := Nat.le_of_dvd hM1 hdvd
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le.trans hMQ⟩,
          hM_sq.squarefree_of_dvd hdvd⟩,
         Finset.mem_Icc.mpr ⟨Nat.div_pos ha_le ha_pos,
          (Nat.div_le_self p.1 p.2).trans hMQ⟩⟩
    have hψ_inj : Set.InjOn ψ (T : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : p₁.2 ∣ p₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).2
      have hd₂ : p₂.2 ∣ p₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).2
      have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hd₁, hq, h2, Nat.mul_div_cancel' hd₂]
      cases p₁; cases p₂; simp only at h1 h2; subst h1 h2; rfl
    have hconv : ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a) ≤
        (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := by
      calc ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a)
          = ∑ p ∈ T, f (ψ p).1 * g (ψ p).2 := by rw [Finset.sum_sigma']
        _ = ∑ q ∈ T.image ψ, f q.1 * g q.2 := by rw [Finset.sum_image hψ_inj]
        _ ≤ ∑ q ∈ S_Q ×ˢ Finset.Icc 1 Q, f q.1 * g q.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by
              dsimp [f, g]; positivity
            rintro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact hψ_maps p hp
        _ = (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := by
            rw [Finset.sum_product]; dsimp only
            rw [← Finset.sum_mul_sum, reciprocalTotientSum_def]
    have hrec_le : reciprocalTotientSum Q ≤ 4 * (1 + Real.log (Q : ℝ)) :=
      reciprocalTotientSum_le hQ
    have hbase_nn : 0 ≤ 4 * (1 + Real.log (Q : ℝ)) := by
      have := Real.log_natCast_nonneg Q; positivity
    calc ∑ M ∈ S_Q, ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)
        = ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a) :=
          Finset.sum_congr rfl hexpand
      _ ≤ (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := hconv
      _ ≤ (4 * (1 + Real.log (Q : ℝ))) ^ m * (4 * (1 + Real.log (Q : ℝ))) :=
          mul_le_mul ih hrec_le (reciprocalTotientSum_nonneg Q) (pow_nonneg hbase_nn m)
      _ = (4 * (1 + Real.log (Q : ℝ))) ^ (m + 1) := by ring

/-! ### 4. Cross-coprime Selberg double-sum Bombieri–Vinogradov bound -/

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)
  have hgb_dvd : g ∣ b := Nat.gcd_dvd_right a b
  have hb_mul : g * (b / g) = b := Nat.mul_div_cancel' hgb_dvd
  have hsq_b := Nat.squarefree_mul_iff.mp (hb_mul.symm ▸ hb)
  have hlcm_eq : Nat.lcm a b = a * (b / g) := by
    have h1 : g * Nat.lcm a b = g * (a * (b / g)) := by
      calc g * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
        _ = a * (g * (b / g)) := by rw [hb_mul]
        _ = g * (a * (b / g)) := by ring
    exact mul_left_cancel₀ hg_pos.ne' h1
  have hcop_aq : a.Coprime (b / g) := by
    refine Nat.coprime_of_dvd fun p hp hpa hpq ↦ ?_
    have hpb : p ∣ b := hpq.trans (Nat.div_dvd_of_dvd hgb_dvd)
    exact hp.not_dvd_one (hsq_b.1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpq)
  rw [hlcm_eq]
  exact Nat.squarefree_mul_iff.mpr ⟨hcop_aq, ha, hsq_b.2.2⟩

private lemma squarefree_finset_prod {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    (hsq : ∀ i ∈ s, Squarefree (u i))
    (hcop : (s : Set ι).Pairwise fun i j ↦ (u i).Coprime (u j)) :
    Squarefree (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact squarefree_one
  | @insert i₀ t hi₀ ih =>
    have hcop_i₀ : (u i₀).Coprime (∏ j ∈ t, u j) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self i₀ t) (Finset.mem_insert_of_mem hj)
          (fun h ↦ hi₀ (h ▸ hj))
    rw [Finset.prod_insert hi₀]
    exact Nat.squarefree_mul_iff.mpr
      ⟨hcop_i₀, hsq i₀ (Finset.mem_insert_self i₀ t),
       ih (fun j hj ↦ hsq j (Finset.mem_insert_of_mem hj))
         (hcop.mono (Finset.subset_insert i₀ t))⟩

private lemma pairwise_coprime_of_squarefree_univ_prod {d : ℕ} {v : Fin d → ℕ}
    (hsq : Squarefree (∏ i, v i)) : Pairwise fun i j ↦ (v i).Coprime (v j) := by
  intro i j hij
  exact Nat.coprime_of_dvd fun p hp hpi hpj ↦ by
    have hdvd_pair : v i * v j ∣ ∏ l, v l := by
      simpa [Finset.prod_pair hij] using
        Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin d)) Finset.univ v
          (Finset.subset_univ _)
    exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hdvd_pair))

private lemma prod_lcm_mem_sqfreeCoprimeFinset {d W R : ℕ} {v₁' v₂' : Fin d → ℕ}
    (hv₁ : v₁' ∈ selbergSupportFinset d W R)
    (hv₂ : v₂' ∈ selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ∈ sqfreeCoprimeFinset W (R ^ 2) := by
  rcases mem_selbergSupportFinset_iff.mp hv₁ with ⟨hlt₁, hsq₁, hcopW₁⟩
  rcases mem_selbergSupportFinset_iff.mp hv₂ with ⟨hlt₂, hsq₂, hcopW₂⟩
  have hpair₁ := pairwise_coprime_of_squarefree_univ_prod hsq₁
  have hpair₂ := pairwise_coprime_of_squarefree_univ_prod hsq₂
  let u : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hu_sq : ∀ i : Fin d, Squarefree (u i) := fun i ↦
    squarefree_lcm
      (hsq₁.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i)))
      (hsq₂.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i)))
  have hu_pair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      fun i₁ i₂ ↦ (u i₁).Coprime (u i₂) := by
    intro i₁ _ i₂ _ hne
    have hc11 : (v₁' i₁).Coprime (v₁' i₂) := hpair₁ hne
    have hc12 : (v₁' i₁).Coprime (v₂' i₂) := hcross i₁ i₂ hne
    have hc21 : (v₂' i₁).Coprime (v₁' i₂) := (hcross i₂ i₁ hne.symm).symm
    have hc22 : (v₂' i₁).Coprime (v₂' i₂) := hpair₂ hne
    have hmul_cop : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc11.mul_right hc12).mul_left (hc21.mul_right hc22)
    exact (hmul_cop.coprime_dvd_left (lcm_dvd_mul (v₁' i₁) (v₂' i₁))).coprime_dvd_right
      (lcm_dvd_mul (v₁' i₂) (v₂' i₂))
  have hM_sq : Squarefree (∏ i : Fin d, u i) :=
    squarefree_finset_prod (Finset.univ : Finset (Fin d)) u (fun i _ ↦ hu_sq i) hu_pair
  have hM_cop : (∏ i : Fin d, u i).Coprime W := by
    refine Nat.Coprime.prod_left fun i _ ↦ ?_
    have hc₁ : (v₁' i).Coprime W :=
      hcopW₁.coprime_dvd_left (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))
    have hc₂ : (v₂' i).Coprime W :=
      hcopW₂.coprime_dvd_left (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))
    exact (hc₁.mul_left hc₂).coprime_dvd_left (lcm_dvd_mul (v₁' i) (v₂' i))
  have hM_le : (∏ i : Fin d, u i) ≤ R ^ 2 := by
    have hu_le : ∀ i : Fin d, u i ≤ v₁' i * v₂' i := fun i ↦ by
      have hv₁_pos : 0 < v₁' i := Nat.pos_of_ne_zero
        (hsq₁.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))).ne_zero
      have hv₂_pos : 0 < v₂' i := Nat.pos_of_ne_zero
        (hsq₂.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))).ne_zero
      exact Nat.le_of_dvd (Nat.mul_pos hv₁_pos hv₂_pos) (lcm_dvd_mul (v₁' i) (v₂' i))
    calc ∏ i : Fin d, u i
        ≤ ∏ i : Fin d, (v₁' i * v₂' i) := Finset.prod_le_prod fun i _ ↦ hu_le i
      _ = (∏ i : Fin d, v₁' i) * (∏ i : Fin d, v₂' i) := Finset.prod_mul_distrib
      _ ≤ R * R := Nat.mul_le_mul hlt₁.le hlt₂.le
      _ = R ^ 2 := (sq R).symm
  exact mem_sqfreeCoprimeFinset_iff.mpr
    ⟨Nat.pos_of_ne_zero hM_sq.ne_zero, hM_le, hM_sq, hM_cop⟩

private lemma sum_selbergSupport_le_sum_sqfreeCoprimeFinset (d W R : ℕ) {f : ℕ → ℝ}
    (hf : ∀ M, 0 ≤ f M) :
    (∑ v₁' ∈ selbergSupportFinset d W R,
      ∑ v₂' ∈ selbergSupportFinset d W R,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          f (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        else 0) ≤
      ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2), ((M.divisors.card : ℝ) ^ (2 * d)) * f M := by
  set S := selbergSupportFinset d W R
  set P := (S ×ˢ S).filter (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (p.1 i₁).Coprime (p.2 i₂))
  let lcmProd : (Fin d → ℕ) × (Fin d → ℕ) → ℕ := fun p ↦ ∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)
  have hmaps : ∀ p ∈ P, lcmProd p ∈ sqfreeCoprimeFinset W (R ^ 2) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hcross⟩
    exact prod_lcm_mem_sqfreeCoprimeFinset (Finset.mem_product.mp hp_prod).1
      (Finset.mem_product.mp hp_prod).2 hcross
  have hfiber_eq :
      (∑ v₁' ∈ S, ∑ v₂' ∈ S,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          f (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        else 0) =
      ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2),
        ((P.filter (fun p ↦ lcmProd p = M)).card : ℝ) * f M := by
    rw [← Finset.sum_product', ← Finset.sum_filter,
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ f (lcmProd p))]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfiber_eq]
  refine Finset.sum_le_sum fun M hM ↦ ?_
  have hM0 : M ≠ 0 := (mem_sqfreeCoprimeFinset_iff.mp hM).2.2.1.ne_zero
  let D_pi := Fintype.piFinset (fun _ : Fin d ↦ M.divisors)
  have hsub : P.filter (fun p ↦ lcmProd p = M) ⊆ D_pi ×ˢ D_pi := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
  have hcard : (P.filter (fun p ↦ lcmProd p = M)).card ≤ M.divisors.card ^ (2 * d) := by
    calc (P.filter (fun p ↦ lcmProd p = M)).card
        ≤ (D_pi ×ˢ D_pi).card := Finset.card_le_card hsub
      _ = M.divisors.card ^ d * M.divisors.card ^ d := by
          simp [D_pi, Finset.card_product, Fintype.card_piFinset]
      _ = M.divisors.card ^ (2 * d) := by rw [← _root_.pow_add, two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf M)

private lemma sum_sqfreeCoprimeFinset_divisors_pow_div_totient_le {d W R : ℕ}
    (hW : 1 ≤ W) (hR : 2 ≤ R) {x : ℝ} (hx : 3 ≤ x)
    (hWR_sqrt : ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x) :
    ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2),
      (((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ))) ^ 2 ≤
      (4 : ℝ) ^ (2 ^ (4 * d)) * (Real.log x) ^ (2 ^ (4 * d)) := by
  have hx_pos : 0 < x := by linarith
  set K : ℕ := 2 ^ (4 * d)
  have hR2_ge4 : 4 ≤ R ^ 2 := by nlinarith
  have hR2_ge1 : 1 ≤ R ^ 2 := by omega
  have hsub : sqfreeCoprimeFinset W (R ^ 2) ⊆
      (Finset.Icc 1 (R ^ 2)).filter Squarefree := fun M hM ↦ by
    rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨h1, hle, hsq, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hsq⟩
  have hterm : ∀ M ∈ sqfreeCoprimeFinset W (R ^ 2),
      (((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ))) ^ 2 ≤
        (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) := fun M hM ↦ by
    rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, _, hM_sq, _⟩
    have hM_tot_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)
    have hWM_tot_ge : (M.totient : ℝ) ≤ ((W * M).totient : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left M.totient (Nat.totient_pos.mpr hW)).trans
        (totient_mul_le W M)
    have hnum_eq : (((M.divisors.card : ℝ) ^ (2 * d)) ^ 2) = (K : ℝ) ^ M.primeFactors.card := by
      rw [card_divisors_eq_two_pow_card_primeFactors hM_sq, ← pow_mul, ← pow_mul,
        show M.primeFactors.card * (2 * d * 2) = (4 * d) * M.primeFactors.card by ring, pow_mul]
      dsimp [K]; norm_cast
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) hM_tot_pos hWM_tot_ge
  have hlog_R2_ge1 : 1 ≤ Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast hR2_ge4
    exact (Real.le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
  have hR2_le_sqrt : ((R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (R ^ 2) hW)).trans hWR_sqrt
  have htwo_log_R2 : 2 * Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log x := by
    have hsq_le : (((R ^ 2 : ℕ) : ℝ) ^ 2) ≤ x :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hR2_le_sqrt 2).trans_eq (Real.sq_sqrt hx_pos.le)
    have hpow_log : Real.log ((((R ^ 2 : ℕ) : ℝ) ^ 2)) = 2 * Real.log ((R ^ 2 : ℕ) : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← hpow_log]
    exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hR2_ge1) 2) hsq_le
  have hbase_nn : 0 ≤ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) := by
    have := Real.log_natCast_nonneg (R ^ 2); positivity
  calc ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2),
        (((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ))) ^ 2
      ≤ ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2),
          (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ M ∈ (Finset.Icc 1 (R ^ 2)).filter Squarefree,
          (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ K :=
        sum_Icc_squarefree_pow_card_primeFactors_div_totient_le K hR2_ge1
    _ ≤ (4 * Real.log x) ^ K := pow_le_pow_left₀ hbase_nn (by linarith) K
    _ = (4 : ℝ) ^ K * (Real.log x) ^ K := mul_pow 4 (Real.log x) K

private lemma sum_sqfreeCoprimeFinset_maxThetaModError_le {W Q_sq : ℕ} (hW : 1 ≤ W) (x : ℝ) :
    ∑ M ∈ sqfreeCoprimeFinset W Q_sq,
      (Real.sqrt (Chebyshev.maxThetaModError x (W * M))) ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 (W * Q_sq), Chebyshev.maxThetaModError x q := by
  have hsq : ∀ M ∈ sqfreeCoprimeFinset W Q_sq,
      (Real.sqrt (Chebyshev.maxThetaModError x (W * M))) ^ 2 =
        Chebyshev.maxThetaModError x (W * M) :=
    fun M _ ↦ Real.sq_sqrt (Chebyshev.maxThetaModError_nonneg x (W * M))
  have hinj : Set.InjOn (fun M : ℕ ↦ W * M) (sqfreeCoprimeFinset W Q_sq : Set ℕ) :=
    fun _ _ _ _ h ↦ mul_right_injective₀ (by omega : W ≠ 0) h
  have hsub : (sqfreeCoprimeFinset W Q_sq).image (fun M : ℕ ↦ W * M) ⊆
      Finset.Icc 1 (W * Q_sq) := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨M, hM, rfl⟩
    rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hW hM1, Nat.mul_le_mul_left W hM_le⟩
  rw [Finset.sum_congr rfl hsq,
    ← Finset.sum_image (f := fun q ↦ Chebyshev.maxThetaModError x q) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    Chebyshev.maxThetaModError_nonneg x _

/-- Cross-coprime Selberg double-sum Bombieri–Vinogradov bound for
`Chebyshev.maxThetaModError`: for $1 \le d$, $1 \le W$, and $A > 0$, there exist $B, C > 0$ such
that whenever $2 \le R$, $3 \le x$, and $W R^2 \le \sqrt{x} / (\log x)^B$, the double sum of
`Chebyshev.maxThetaModError x (W * ∏ i, lcm (v₁' i) (v₂' i))` over cross-coprime pairs
$(v'_1, v'_2) \in \mathrm{selbergSupportFinset}\,d\,W\,R$ is at most $C x / (\log x)^A$. -/
theorem exists_sum_selbergSupport_maxThetaModError_le {d W : ℕ} (hd : 1 ≤ d) (hW : 1 ≤ W)
    (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ {R : ℕ} {x : ℝ}, 2 ≤ R → 3 ≤ x →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
      (∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C * x / (Real.log x) ^ A := by
  let K : ℕ := 2 ^ (4 * d)
  let K_hi : ℕ := 2 ^ (5 * d)
  let A_BV : ℝ := 2 * A + (K_hi : ℝ)
  have hA_BV_pos : 0 < A_BV := by dsimp [A_BV]; positivity
  obtain ⟨B, hB_pos, C_BV, hC_BV_pos, hBV⟩ :=
    Chebyshev.exists_sum_Icc_maxThetaModError_le A_BV hA_BV_pos
  let C : ℝ := Real.sqrt (4 * (4 : ℝ) ^ K * C_BV)
  refine ⟨B, C, hB_pos, Real.sqrt_pos.mpr (by positivity), fun {R x} hR hx hWR ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hWR_sqrt : ((W * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x :=
    hWR.trans (_root_.div_le_self (Real.sqrt_nonneg x) (Real.one_le_rpow hlog1 hB_pos.le))
  have hWR_le_x : ((W * R ^ 2 : ℕ) : ℝ) ≤ x :=
    hWR_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩)
  set S_M := sqfreeCoprimeFinset W (R ^ 2)
  let f : ℕ → ℝ := fun M ↦ ((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ))
  let g : ℕ → ℝ := fun M ↦ Real.sqrt (Chebyshev.maxThetaModError x (W * M))
  have hstep1 := sum_selbergSupport_le_sum_sqfreeCoprimeFinset d W R
    (f := fun M ↦ Chebyshev.maxThetaModError x (W * M))
    (fun M ↦ Chebyshev.maxThetaModError_nonneg x (W * M))
  have hptwise : ∀ M ∈ S_M,
      ((M.divisors.card : ℝ) ^ (2 * d)) * Chebyshev.maxThetaModError x (W * M) ≤
        Real.sqrt (4 * x * Real.log x) * (f M * g M) := fun M hM ↦ by
    rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
    have hWM1 : 1 ≤ W * M := Nat.mul_pos hW hM1
    have hWM_le_x : ((W * M : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left W hM_le)).trans hWR_le_x
    let φ_M : ℝ := ((W * M).totient : ℝ)
    let E_M : ℝ := Chebyshev.maxThetaModError x (W * M)
    have htot_pos : 0 < φ_M := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWM1)
    have hsqrt_tot_ne : Real.sqrt φ_M ≠ 0 := (Real.sqrt_pos.mpr htot_pos).ne'
    have hsqrt_triv : Real.sqrt (φ_M * E_M) ≤ Real.sqrt (4 * x * Real.log x) :=
      Real.sqrt_le_sqrt (totient_mul_maxThetaModError_le hWM1 hx hWM_le_x)
    have hsplit : ((M.divisors.card : ℝ) ^ (2 * d)) * E_M =
        Real.sqrt (φ_M * E_M) * (f M * g M) := by
      dsimp [f, g, φ_M, E_M]
      rw [Real.sqrt_mul htot_pos.le]
      calc ((M.divisors.card : ℝ) ^ (2 * d)) * Chebyshev.maxThetaModError x (W * M)
          = (((M.divisors.card : ℝ) ^ (2 * d)) * (Real.sqrt φ_M / Real.sqrt φ_M)) *
              (Real.sqrt E_M * Real.sqrt E_M) := by
            rw [div_self hsqrt_tot_ne, mul_one,
              Real.mul_self_sqrt (Chebyshev.maxThetaModError_nonneg x (W * M))]
        _ = Real.sqrt (((W * M).totient : ℝ)) * Real.sqrt (Chebyshev.maxThetaModError x (W * M)) *
              (((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ)) *
                Real.sqrt (Chebyshev.maxThetaModError x (W * M))) := by
            dsimp [φ_M, E_M]; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hsqrt_triv (by dsimp [f, g]; positivity)
  have hcs : ∑ M ∈ S_M, f M * g M ≤
      Real.sqrt ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) := by
    have hnn : 0 ≤ ∑ M ∈ S_M, f M * g M :=
      Finset.sum_nonneg fun M _ ↦ by dsimp [f, g]; positivity
    simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S_M f g)
  have hf_sum := sum_sqfreeCoprimeFinset_divisors_pow_div_totient_le (d := d) hW hR hx hWR_sqrt
  have hg_sum : ∑ M ∈ S_M, g M ^ 2 ≤ C_BV * x / (Real.log x) ^ A_BV :=
    (sum_sqfreeCoprimeFinset_maxThetaModError_le hW x).trans (hBV x hx (W * R ^ 2) hWR)
  have hK_exp : K + 1 ≤ K_hi := by
    dsimp [K, K_hi]
    have h1 : 1 ≤ 2 ^ (4 * d) := Nat.one_le_pow (4 * d) 2 Nat.two_pos
    have h2 : 2 ^ (4 * d) + 2 ^ (4 * d) = 2 ^ (4 * d + 1) := by ring
    have h3 : 2 ^ (4 * d + 1) ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have hlog_K : Real.log x * (Real.log x) ^ K ≤ (Real.log x) ^ K_hi := by
    rw [mul_comm, ← _root_.pow_succ]; exact pow_le_pow_right₀ hlog1 hK_exp
  have hA_BV_pow : (Real.log x) ^ A_BV = ((Real.log x) ^ A) ^ 2 * (Real.log x) ^ K_hi := by
    have h2A : (Real.log x) ^ (2 * A) = ((Real.log x) ^ A) ^ 2 := by
      rw [show (2 : ℝ) * A = A * ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hlog_pos.le, Real.rpow_natCast]
    dsimp only [A_BV]; rw [Real.rpow_add hlog_pos, Real.rpow_natCast, h2A]
  have hprod_inside :
      (4 * x * Real.log x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) ≤
        (4 * (4 : ℝ) ^ K * C_BV) * (x / (Real.log x) ^ A) ^ 2 := by
    have hprod_fg := mul_le_mul hf_sum hg_sum
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hL_A_ne : (Real.log x) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlog_pos A).ne'
    have hL_Khi_ne : (Real.log x) ^ K_hi ≠ 0 := pow_ne_zero K_hi hlog_pos.ne'
    calc (4 * x * Real.log x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2))
        ≤ (4 * x * Real.log x) *
            (((4 : ℝ) ^ K * (Real.log x) ^ K) * (C_BV * x / (Real.log x) ^ A_BV)) :=
          mul_le_mul_of_nonneg_left hprod_fg (by positivity)
      _ = (4 * (4 : ℝ) ^ K * C_BV * x ^ 2 / (Real.log x) ^ A_BV) *
            (Real.log x * (Real.log x) ^ K) := by ring
      _ ≤ (4 * (4 : ℝ) ^ K * C_BV * x ^ 2 / (Real.log x) ^ A_BV) * (Real.log x) ^ K_hi :=
          mul_le_mul_of_nonneg_left hlog_K (by positivity)
      _ = (4 * (4 : ℝ) ^ K * C_BV) * (x / (Real.log x) ^ A) ^ 2 := by
          rw [hA_BV_pow]; field_simp [hL_A_ne, hL_Khi_ne]
  calc (∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0)
      ≤ ∑ M ∈ S_M, ((M.divisors.card : ℝ) ^ (2 * d)) *
          Chebyshev.maxThetaModError x (W * M) := hstep1
    _ ≤ ∑ M ∈ S_M, Real.sqrt (4 * x * Real.log x) * (f M * g M) := Finset.sum_le_sum hptwise
    _ = Real.sqrt (4 * x * Real.log x) * ∑ M ∈ S_M, f M * g M := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt (4 * x * Real.log x) *
          Real.sqrt ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((4 * x * Real.log x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt ((4 * (4 : ℝ) ^ K * C_BV) * (x / (Real.log x) ^ A) ^ 2) :=
        Real.sqrt_le_sqrt hprod_inside
    _ = C * x / (Real.log x) ^ A := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; dsimp [C]; ring

/-! ### 5. Concrete evaluation and sharpness witnesses -/

/-- Explicit positivity witness for a Chebyshev prime-log interval difference:
$\vartheta(7) - \vartheta(2) = \log 3 + \log 5 + \log 7 > 0$. -/
theorem theta_seven_sub_theta_two_pos :
    0 < Chebyshev.theta 7 - Chebyshev.theta 2 := by
  have hfl7 : ⌊(7 : ℝ)⌋₊ = 7 := by norm_num
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hp7 : (Finset.Icc 0 7).filter Nat.Prime = {2, 3, 5, 7} := by decide
  have hp2 : (Finset.Icc 0 2).filter Nat.Prime = {2} := by decide
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, hfl7, hfl2, hp7, hp2,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  push_cast
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3),
    Real.log_pos (by norm_num : (1 : ℝ) < 5), Real.log_pos (by norm_num : (1 : ℝ) < 7)]

/-- Threshold-sharpness witness for `Nat.exists_theta_four_mul_sub_ge`: inside the prime-free
interval $(114, 120]$ following $113$, taking $N = 2$ and shift $h = 113$ yields
$\vartheta(4 \cdot 2 + 113 - 1) - \vartheta(2 + 113 - 1) = \vartheta(120) - \vartheta(114) = 0$,
showing that $N_0$ must grow with the shift bound $B_0$. -/
theorem theta_four_mul_two_add_sub_eq_zero :
    Chebyshev.theta ((4 * 2 + 113 - 1 : ℕ) : ℝ) -
      Chebyshev.theta ((2 + 113 - 1 : ℕ) : ℝ) = 0 := by
  have h1 : (4 * 2 + 113 - 1 : ℕ) = 120 := by decide
  have h2 : (2 + 113 - 1 : ℕ) = 114 := by decide
  have hprimes_eq : (Finset.Icc 0 120).filter Nat.Prime =
      (Finset.Icc 0 114).filter Nat.Prime := by decide
  rw [h1, h2, Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast, hprimes_eq, sub_self]

/-- Explicit evaluation witness for `Nat.selbergSupportFinset` at $k = 1$, $W = 2$, $R = 2$:
the unique $1$-tuple with squarefree odd product $< 2$ is `![1]`. -/
theorem selbergSupportFinset_one_two_two :
    selbergSupportFinset 1 2 2 = {![1]} := by
  ext v
  rw [mem_selbergSupportFinset_iff, Finset.mem_singleton, Fin.prod_univ_one]
  constructor
  · rintro ⟨hlt, hsq, _⟩
    have hv1 : v 0 = 1 := by have := Nat.pos_of_ne_zero hsq.ne_zero; omega
    ext i; rw [Fin.eq_zero i, hv1]; rfl
  · rintro rfl
    exact ⟨by decide, squarefree_one, by decide⟩

end Nat
