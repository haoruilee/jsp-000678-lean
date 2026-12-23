module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev--Mertens Prime Sums, Divisor Moments, and Divisor--Totient Second Moments

This module establishes unconditional analytic and multiplicative estimates for prime logarithmic
and reciprocal sums, squarefree-divisor Euler product expansions, general submultiplicativity and
logarithmic moments of the divisor function, explicit sub-polynomial divisor bounds, and the second
moment of the divisor--totient weight $\tau(d)\sqrt{d}/\varphi(d)$, following:
* telescoping upper bounds $\sum_{m=2}^M (m\sqrt{m})^{-1} \le 2$ and
  $\sum_{m=1}^M (m\sqrt{m})^{-1} \le 3$, together with elementary Chebyshev--Mertens upper bounds
  $\sum_{p \le M} (\log p)/p \le \log M + 2$ for $M \ge 1$ and
  $\sum_{p \le M} p^{-1} \le \log(\log M) + 6$ for $M \ge 2$ (and real cutoffs $z \ge 2$);
* exact expansion of finite Euler products $\prod_{p \mid d} (1 + c/p)$ over squarefree divisors
  $a \mid d$ as $\sum_{a \mid d,\, \mu^2(a)=1} c^{\omega(a)} / a$;
* Dirichlet hyperbola divisor-sum reindexing over $[1, M]$, unconditional submultiplicativity
  $\tau(a b) \le \tau(a)\tau(b)$ for all $a, b \in \mathbb{N}$, the harmonic bound
  $\sum_{m=1}^M m^{-1} \le \log M + 1$, and logarithmic moment bounds
  $\sum_{n=1}^M \tau(n)^k / n \le (\log M + 1)^{2^k}$;
* an explicit sub-polynomial divisor bound $\tau(n) \le C_\varepsilon n^\varepsilon$ with
  closed-form constant `Nat.divisorRpowBoundConst` strengthening
  `TauCeti.exists_pos_card_divisors_le_rpow`;
* Euler's prime-factor product for $d / \varphi(d)$, the squarefree-divisor bound
  $(d / \varphi(d))^2 \le \sum_{a \mid d} 8^{\omega(a)} / a$, the subset-product bound
  $2^{\omega(a)} \le \tau(a)$, and unconditional $O((\log(X + 2))^4)$ bounds on
  $\sum_{1 \le d \le \lfloor X \rfloor_+} \tau(d)^2 d / \varphi(d)^2$.

## Main declarations

- `Real.sum_Icc_two_inv_mul_sqrt_le`, `Real.sum_Icc_one_inv_mul_sqrt_le`: telescoping upper bounds
  on $\sum_{m=2}^M (m\sqrt{m})^{-1}$ and $\sum_{m=1}^M (m\sqrt{m})^{-1}$
- `Nat.sum_primesLE_log_div_le`, `Nat.sum_primesLE_inv_le`, `Nat.sum_primesLE_floor_inv_le`:
  elementary Chebyshev--Mertens upper bounds on prime logarithmic and reciprocal sums
- `Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree`: finite Euler product expansion over
  squarefree divisors
- `Nat.sum_Icc_sum_divisors`, `Nat.card_divisors_mul_le`, `Nat.sum_Icc_inv_le_log_add_one`,
  `Nat.sum_Icc_card_divisors_pow_div_le`: hyperbola divisor-sum reindexing, general
  submultiplicativity of $\tau$, and logarithmic divisor moment bounds
- `Nat.divisorRpowBoundConst`, `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`: explicit
  constant $C_\varepsilon > 0$ such that $\tau(n) \le C_\varepsilon n^\varepsilon$ for all
  $n \in \mathbb{N}$
- `Nat.div_totient_eq_prod_primeFactors`, `Nat.div_totient_sq_le_sum_divisors`,
  `Nat.two_pow_card_primeFactors_le_card_divisors`: totient ratio Euler product and squarefree
  divisor bounds
- `Nat.divisorTotientSecondMomentConst`,
  `Nat.sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat`,
  `Nat.sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le`,
  `Nat.exists_sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le`: unconditional explicit and
  existential $O((\log(X + 2))^4)$ bounds on the divisor--totient second moment
-/

@[expose] public section

/-! ### Telescoping $3/2$-Power Sums and Chebyshev--Mertens Prime Reciprocal Bounds -/

section ChebyshevMertensBounds

/-- Telescoping upper bound on the partial $3/2$-power reciprocal series from $2$ to $M$:
for every $M \in \mathbb{N}$, $\sum_{m=2}^M \frac{1}{m \sqrt{m}} \le 2$. -/
theorem Real.sum_Icc_two_inv_mul_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt m) ≤ 2 := by
  have hsub : Finset.Icc 2 M ⊆ (Finset.range M).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkM⟩
    exact Finset.mem_map.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_map _ _ (fun m : ℕ ↦ 1 / ((m : ℝ) * Real.sqrt m)))
  have h2 : ∑ j ∈ Finset.range M, 1 / (((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ≤
      2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_sub' (fun j ↦ 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) M]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a := Real.sqrt ((j + 1 : ℕ) : ℝ)
    set b := Real.sqrt ((j + 2 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (j + 1))
    have hb2 : b * b = ((j + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hdiff : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
      field_simp [ha.ne', hb.ne', (by positivity : 0 < b + a).ne']
      nlinarith
    have hj : j + 1 + 1 = j + 2 := by omega
    rw [hj, hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
  simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one] at h2
  have hnonneg : (0 : ℝ) ≤ 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
  linarith [h1.trans h2, hnonneg]

/-- Telescoping upper bound on the partial $3/2$-power reciprocal series from $1$ to $M$:
for every $M \in \mathbb{N}$, $\sum_{m=1}^M \frac{1}{m \sqrt{m}} \le 3$. -/
theorem Real.sum_Icc_one_inv_mul_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, 1 / ((m : ℝ) * Real.sqrt m) ≤ 3 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    linarith [Real.sum_Icc_two_inv_mul_sqrt_le M]

namespace Nat

/-- Helper identifying multiples of a positive integer $a$ in $[1, M]$ with the image of
$[1, M / a]$ under left multiplication by $a$. -/
private lemma filter_dvd_Icc_eq_image_mul {a : ℕ} (ha : 0 < a) (M : ℕ) :
    (Finset.Icc 1 M).filter (a ∣ ·) = (Finset.Icc 1 (M / a)).image (a * ·) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩
    have hj1 : 1 ≤ j := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp at hk1
      · omega
    exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le ha).mpr (mul_comm a j ▸ hkM)⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos ha hj1, mul_comm a j ▸ (Nat.le_div_iff_mul_le ha).mp hjM⟩,
      dvd_mul_right a j⟩

/-- Elementary Chebyshev--Mertens upper bound on the logarithmically weighted prime sum:
for every integer $M \ge 1$,
$\sum_{p \le M} \frac{\log p}{p} \le \log M + 2$. -/
theorem sum_primesLE_log_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (M : ℝ) + 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h_double : ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (M : ℝ) * Real.log (M : ℝ) := by
    have h_card : ∀ p ∈ Nat.primesLE M,
        (∑ k ∈ Finset.Icc 1 M, if p ∣ k then Real.log (p : ℝ) else 0) =
          ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [filter_dvd_Icc_eq_image_mul hp_pos M,
        Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne'),
        Nat.card_Icc, Nat.add_sub_cancel]
    rw [← Finset.sum_congr rfl h_card, Finset.sum_comm]
    calc
      ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ Nat.primesLE M, (if p ∣ k then Real.log (p : ℝ) else 0)
        ≤ ∑ _k ∈ Finset.Icc 1 M, Real.log (M : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
          rw [← Finset.sum_filter]
          have hpf : (Nat.primesLE M).filter (· ∣ k) = k.primeFactors := by
            ext p
            rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors_of_ne_zero (by omega)]
            exact ⟨fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd⟩,
              fun ⟨hp, hd⟩ ↦ ⟨⟨(Nat.le_of_dvd hk1 hd).trans hkM, hp⟩, hd⟩⟩
          rw [hpf, ← Real.log_prod (fun p hp ↦
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
          have hprod_pos : (0 : ℝ) < ∏ p ∈ k.primeFactors, (p : ℝ) :=
            Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hprod_le : ∏ p ∈ k.primeFactors, (p : ℝ) ≤ (M : ℝ) := by
            rw [← Nat.cast_prod]
            exact_mod_cast (Nat.le_of_dvd hk1 (Nat.prod_primeFactors_dvd k)).trans hkM
          exact Real.log_le_log hprod_pos hprod_le
      _ = (M : ℝ) * Real.log (M : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have h_lower : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) -
        Chebyshev.theta (M : ℝ) ≤
      ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hdiv_ge : (M : ℝ) / (p : ℝ) - 1 ≤ ((M / p : ℕ) : ℝ) := by
      have hmod : (M : ℝ) = (p : ℝ) * ((M / p : ℕ) : ℝ) + ((M % p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M p).symm
      have hlt : ((M % p : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast Nat.mod_lt M hp_prime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc
      (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((M : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_ge (Real.log_natCast_nonneg p)
  have htheta_le : Chebyshev.theta (M : ℝ) ≤ 2 * (M : ℝ) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos two_pos]
    exact (Chebyshev.theta_le_log4_mul_x hM_pos.le).trans
      (mul_le_mul_of_nonneg_right hlog4 hM_pos.le)
  have hmul_le : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hM_pos

/-- Elementary Mertens upper bound on the prime reciprocal sum up to $M \ge 2$:
$\sum_{p \le M} \frac{1}{p} \le \log(\log M) + 6$. -/
theorem sum_primesLE_inv_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ ≤ Real.log (Real.log (M : ℝ)) + 6 := by
  let a : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 2 n, a k
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
    intro n
    dsimp [S, a]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hpn⟩, hp⟩ ↦ ⟨hpn, hp⟩, fun ⟨hpn, hp⟩ ↦ ⟨⟨hp.two_le, hpn⟩, hp⟩⟩
  have h_sum_eq : ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 2 M, a k / Real.log (k : ℝ) := by
    have hflt : Nat.primesLE M = (Finset.Icc 2 M).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hpM, hp⟩ ↦ ⟨⟨hp.two_le, hpM⟩, hp⟩, fun ⟨⟨_, hpM⟩, hp⟩ ↦ ⟨hpM, hp⟩⟩
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [a]
    split_ifs with hp
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlog_ne]
    · simp
  have h_abel : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, a k / Real.log (k : ℝ) =
        S N / Real.log (N : ℝ) +
          ∑ n ∈ Finset.Ico 2 N,
            S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [S]
    | succ N hN ih =>
      have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hS_succ : S (N + 1) = S N + a (N + 1) := by
        dsimp [S]
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hS_succ]
      ring
  rw [h_sum_eq, h_abel M hM]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    hlog2_pos.trans_le (Real.log_le_log two_pos (by exact_mod_cast hM))
  have h_head : S M / Real.log (M : ℝ) ≤ 1 + 2 / Real.log (M : ℝ) := by
    rw [hS_eq M]
    calc
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) / Real.log (M : ℝ)
        ≤ (Real.log (M : ℝ) + 2) / Real.log (M : ℝ) :=
          div_le_div_of_nonneg_right (sum_primesLE_log_div_le (by omega)) hlogM_pos.le
      _ = 1 + 2 / Real.log (M : ℝ) := by
          rw [add_div, div_self hlogM_pos.ne']
  let g : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ)) - 2 / Real.log (n : ℝ)
  have h_step : ∀ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g (n + 1) - g n := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog_n : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le (Real.log_le_log two_pos hn_real)
    have hlog_n1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      hlog_n.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      _root_.sub_nonneg.mpr (one_div_le_one_div_of_le hlog_n
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)))
    have hSn_le : S n ≤ Real.log (n : ℝ) + 2 := by
      rw [hS_eq n]
      exact sum_primesLE_log_div_le (by omega)
    have h_alg : (Real.log (n : ℝ) + 2) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
          (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hlog_n.ne', hlog_n1.ne']
    have h_loglog :
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hlog_n hlog_n1)
      rw [Real.log_div hlog_n.ne' hlog_n1.ne'] at h1
      rw [sub_div, div_self hlog_n1.ne']
      linarith
    calc
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (Real.log (n : ℝ) + 2) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hSn_le hdiff_nn
      _ = (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
            (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := h_alg
      _ ≤ g (n + 1) - g n := by
          dsimp [g]
          linarith
  have h_tele : ∀ N : ℕ, 2 ≤ N → ∑ n ∈ Finset.Ico 2 N, (g (n + 1) - g n) = g N - g 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring
  have h_sum_le : ∑ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g M - g 2 :=
    (Finset.sum_le_sum h_step).trans_eq (h_tele M hM)
  have h_neg_loglog2 : -Real.log (Real.log 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    rw [Real.log_inv] at h
    have hinv : (Real.log 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' hlog2_pos).mpr (by linarith)
    linarith
  have h_two_log2 : 2 / Real.log 2 ≤ 4 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
  have hgM : g M = Real.log (Real.log (M : ℝ)) - 2 / Real.log (M : ℝ) := rfl
  have hg2 : g 2 = Real.log (Real.log 2) - 2 / Real.log 2 := by simp [g]
  rw [hgM, hg2] at h_sum_le
  linarith

/-- Real-threshold Mertens upper bound: for every real $z \ge 2$,
$\sum_{p \le \lfloor z \rfloor_+} \frac{1}{p} \le \log(\log z) + 6$. -/
theorem sum_primesLE_floor_inv_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ ≤ Real.log (Real.log z) + 6 := by
  have hfz2 : 2 ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hz)
  have hlog_fz_pos : 0 < Real.log (⌊z⌋₊ : ℝ) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hfz2))
  have hlog_le : Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z :=
    Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
  linarith [sum_primesLE_inv_le hfz2, Real.log_le_log hlog_fz_pos hlog_le]

end Nat

end ChebyshevMertensBounds

/-! ### Squarefree-Divisor Euler Product Expansion, Divisor Moments, and Sub-Polynomial Bounds -/

section DivisorMomentsAndRpowBounds

namespace Nat

/-- Finite Euler product expansion over squarefree divisors: for every $c \in \mathbb{R}$ and every
nonzero natural number $d$,
$\prod_{p \mid d} \bigl(1 + \frac{c}{p}\bigr)
  = \sum_{\substack{a \mid d \\ a \text{ squarefree}}} \frac{c^{\omega(a)}}{a}$. -/
theorem prod_primeFactors_one_add_div_eq_sum_filter_squarefree (c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (1 + c / (p : ℝ)) =
      ∑ a ∈ d.divisors.filter Squarefree, c ^ a.primeFactors.card / (a : ℝ) := by
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors d).toFinset = d.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, toFinset_factors]
  rw [Finset.prod_one_add, sum_divisors_filter_squarefree hd, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powerset] at hs
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ prime_of_mem_primeFactors (hs hp)
  rw [s.prod_val, Function.id_def, primeFactors_prod hs_prime]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]

/-- Dirichlet hyperbola divisor-sum reindexing on $[1, M]$: for any additive commutative monoid
$\beta$, natural number $M$, and kernel $F : \mathbb{N} \to \mathbb{N} \to \beta$,
$\sum_{d=1}^M \sum_{a \mid d} F(a, d / a)
  = \sum_{a=1}^M \sum_{q=1}^{\lfloor M / a \rfloor} F(a, q)$. -/
theorem sum_Icc_sum_divisors {β : Type*} [AddCommMonoid β] (M : ℕ) (F : ℕ → ℕ → β) :
    ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors, F a (d / a) =
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a), F a q := by
  have h1 : ∀ d ∈ Finset.Icc 1 M,
      ∑ a ∈ d.divisors, F a (d / a) =
        ∑ a ∈ Finset.Icc 1 M, if a ∣ d then F a (d / a) else 0 := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdM⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨had, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos had hd1, (Nat.le_of_dvd hd1 had).trans hdM⟩, had⟩,
      fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul ha_pos M,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha_pos.ne' h)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.mul_div_cancel_left q ha_pos]

open scoped Pointwise in
/-- Unconditional submultiplicativity of the divisor-counting function: for all
$a, b \in \mathbb{N}$, $\tau(a b) \le \tau(a) \tau(b)$. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- Elementary logarithmic upper bound on the harmonic sum: for every integer $M \ge 1$,
$\sum_{m=1}^M \frac{1}{m} \le \log M + 1$. -/
theorem sum_Icc_inv_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Logarithmic upper bound on the $k$-th divisor moment with harmonic weight: for every integer
$M \ge 1$ and every $k \in \mathbb{N}$,
$\sum_{n=1}^M \frac{\tau(n)^k}{n} \le (\log M + 1)^{2^k}$. -/
theorem sum_Icc_card_divisors_pow_div_le {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ k / (n : ℝ) ≤
      (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
  induction k generalizing M with
  | zero =>
    simpa [one_div] using sum_Icc_inv_le_log_add_one hM
  | succ k ih =>
    have hlog_nn : 0 ≤ Real.log (M : ℝ) + 1 :=
      add_nonneg (Real.log_natCast_nonneg M) zero_le_one
    have h1 : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ n.divisors,
          ((a * (n / a)).divisors.card : ℝ) ^ k / ((a * (n / a) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc
        (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ)
          = (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by ring
        _ = ∑ _a ∈ n.divisors, ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a ∈ n.divisors,
              ((a * (n / a)).divisors.card : ℝ) ^ k / ((a * (n / a) : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
    rw [h1, sum_Icc_sum_divisors M (fun a q ↦
      ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ))]
    calc
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
          ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
            ((a.divisors.card : ℝ) ^ k / (a : ℝ)) * ((q.divisors.card : ℝ) ^ k / (q : ℝ)) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have hsub : ((a * q).divisors.card : ℝ) ^ k ≤
              (a.divisors.card : ℝ) ^ k * (q.divisors.card : ℝ) ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast card_divisors_mul_le a q) k
          calc
            ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ)
              ≤ ((a.divisors.card : ℝ) ^ k * (q.divisors.card : ℝ) ^ k) /
                  ((a * q : ℕ) : ℝ) := by
                gcongr
            _ = ((a.divisors.card : ℝ) ^ k / (a : ℝ)) *
                  ((q.divisors.card : ℝ) ^ k / (q : ℝ)) := by
                push_cast
                ring
      _ ≤ (∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) ^ k / (a : ℝ)) *
            (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ k / (q : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a))
              fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (Real.log (M : ℝ) + 1) ^ (2 ^ k) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) :=
          mul_le_mul (ih hM) (ih hM) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (Real.log (M : ℝ) + 1) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, _root_.pow_succ, mul_two]

/-- Explicit constant
$C_\varepsilon := (2^\varepsilon / (2^\varepsilon - 1))^{\lfloor 2^{1/\varepsilon} \rfloor_+ + 1}$
in the sub-polynomial divisor bound $\tau(n) \le C_\varepsilon n^\varepsilon$. -/
noncomputable def divisorRpowBoundConst (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Explicit closed-form definition of `Nat.divisorRpowBoundConst`. -/
lemma divisorRpowBoundConst_def (ε : ℝ) :
    divisorRpowBoundConst ε =
      ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) :=
  rfl

/-- For every $\varepsilon > 0$, `Nat.divisorRpowBoundConst` at $\varepsilon$ is strictly
positive. -/
lemma divisorRpowBoundConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < divisorRpowBoundConst ε := by
  rw [divisorRpowBoundConst_def]
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hsub : 0 < (2 : ℝ) ^ ε - 1 := _root_.sub_pos.mpr hb
  positivity

/-- Prime-factor local inequality for the explicit sub-polynomial divisor bound, isolating a
constant factor only at primes strictly below the cutoff $P$. -/
private lemma prime_factor_divisor_count_le_explicit {ε : ℝ} (hε : 0 < ε) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p + 1 : ℝ) ≤
      (if p < P then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1) *
        ((p : ℝ) ^ ε) ^ n.factorization p := by
  let b : ℝ := (2 : ℝ) ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b - 1) (by linarith : -2 ≤ b - 1)
      (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow : 1 ≤ b ^ n.factorization p := one_le_pow₀ hb.le
    have hmul : (n.factorization p + 1 : ℝ) * (b - 1) ≤ b * b ^ n.factorization p := by
      nlinarith
    calc
      (n.factorization p + 1 : ℝ) ≤ b / (b - 1) * b ^ n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
      (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

/-- Explicit sub-polynomial bound on the divisor-counting function (strengthening
`TauCeti.exists_pos_card_divisors_le_rpow` with an explicit closed-form constant): for every
$\varepsilon > 0$ and every $n \in \mathbb{N}$ (including $n = 0$),
$\tau(n) \le C_\varepsilon n^\varepsilon$. -/
theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (n.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (n : ℝ) ^ ε := by
  let P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε := by
    intro p hp
    have hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp)
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hgt.le hε.le
  let A : ℝ := (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ n.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp
  rw [divisorRpowBoundConst_def]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le_explicit hε hP hp)
    _ = (∏ p ∈ n.primeFactors, (if p < P then A else 1)) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A ^ P * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

end Nat

end DivisorMomentsAndRpowBounds

/-! ### Totient Ratio Bounds and Second Moment of the Divisor--Totient Weight -/

section DivisorTotientSecondMoment

namespace Nat

/-- Euler's prime-factor product formula for the ratio $d / \varphi(d)$: for every nonzero
natural number $d$,
$\frac{d}{\varphi(d)} = \prod_{p \mid d} \frac{p}{p - 1}$. -/
theorem div_totient_eq_prod_primeFactors {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have htot_ne : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hprod_p1_ne : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have heq_nat := congr_arg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors d)
  simp only [Nat.cast_mul, Nat.cast_prod] at heq_nat
  have hp1_cast : ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simpa using Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_le
  rw [hp1_cast] at heq_nat
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hprod_p1_ne]
  linarith

/-- Squarefree-divisor upper bound on $(d / \varphi(d))^2$: for every nonzero natural number $d$,
$\left(\frac{d}{\varphi(d)}\right)^2 \le \sum_{a \mid d} \frac{8^{\omega(a)}}{a}$. -/
theorem div_totient_sq_le_sum_divisors {d : ℕ} (hd : d ≠ 0) :
    ((d : ℝ) / (d.totient : ℝ)) ^ 2 ≤
      ∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) := by
  rw [div_totient_eq_prod_primeFactors hd, ← Finset.prod_pow]
  calc
    ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
      ≤ ∏ p ∈ d.primeFactors, (1 + 8 / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ sq_nonneg ((p : ℝ) / ((p : ℝ) - 1)))
          fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_pow, one_add_div hp_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hp1_pos) hp_pos]
        nlinarith [sq_nonneg ((p : ℝ) - 2)]
    _ = ∑ a ∈ d.divisors.filter Squarefree, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        prod_primeFactors_one_add_div_eq_sum_filter_squarefree 8 hd
    _ ≤ ∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

/-- For every nonzero natural number $a$, the number of subsets of distinct prime factors of $a$
is bounded by the number of positive divisors of $a$: $2^{\omega(a)} \le \tau(a)$. -/
theorem two_pow_card_primeFactors_le_card_divisors {a : ℕ} (ha : a ≠ 0) :
    2 ^ a.primeFactors.card ≤ a.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s ↦ ∏ p ∈ s, p)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨(Finset.prod_dvd_prod_of_subset s a.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd a), ha⟩
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    dsimp only at h
    have h₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
    have h₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
    rw [← h₁, ← h₂, h]

/-- Explicit constant $C_\ast := 243\, C_{1/10}^5$ bounding
$\sum_{1 \le d \le \lfloor X \rfloor_+} \tau(d)^2 d / \varphi(d)^2$ by $C_\ast (\log(X + 2))^4$
for all $X \ge 1$. -/
noncomputable def divisorTotientSecondMomentConst : ℝ :=
  243 * (divisorRpowBoundConst (1 / 10)) ^ 5

/-- Explicit closed-form definition of `Nat.divisorTotientSecondMomentConst`. -/
lemma divisorTotientSecondMomentConst_def :
    divisorTotientSecondMomentConst = 243 * (divisorRpowBoundConst (1 / 10)) ^ 5 :=
  rfl

/-- The constant `Nat.divisorTotientSecondMomentConst` is strictly positive. -/
lemma divisorTotientSecondMomentConst_pos : 0 < divisorTotientSecondMomentConst := by
  rw [divisorTotientSecondMomentConst_def]
  have := divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 10)
  positivity

/-- Natural-endpoint bound on the second moment of $\tau(d) \sqrt{d} / \varphi(d)$: for every
integer $M \ge 1$,
$\sum_{d=1}^M \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le 3 C_{1/10}^5 (\log M + 1)^4$. -/
theorem sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (Real.log (M : ℝ) + 1) ^ 4 := by
  have h1 : ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors,
        ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
          (((a * (d / a)).divisors.card : ℝ) ^ 2 / ((a * (d / a) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hrewrite : ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 =
        ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) := by
      field_simp [hd_ne]
    rw [hrewrite]
    calc
      ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((d.divisors.card : ℝ) ^ 2 / (d : ℝ))
        ≤ (∑ a ∈ d.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
            ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_totient_sq_le_sum_divisors hd_pos.ne') (by positivity)
      _ = ∑ a ∈ d.divisors,
            ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
              (((a * (d / a)).divisors.card : ℝ) ^ 2 / ((a * (d / a) : ℕ) : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
  rw [sum_Icc_sum_divisors M (fun a q ↦ ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
    (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ)))] at h1
  let f : ℕ → ℝ :=
    fun a ↦ ((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2
  let g : ℕ → ℝ := fun q ↦ (q.divisors.card : ℝ) ^ 2 / (q : ℝ)
  have hf_nn : ∀ a, 0 ≤ f a := fun a ↦ by dsimp [f]; positivity
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦ by dsimp [g]; positivity
  have h2 : ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
      ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
        (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ)) ≤
      (∑ a ∈ Finset.Icc 1 M, f a) * (∑ q ∈ Finset.Icc 1 M, g q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc
      ∑ q ∈ Finset.Icc 1 (M / a), ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
          (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 (M / a), f a * g q := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp [f, g]
          have hsub : ((a * q).divisors.card : ℝ) ^ 2 ≤
              (a.divisors.card : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast card_divisors_mul_le a q) 2
          calc
            ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
                (((a * q).divisors.card : ℝ) ^ 2 / ((a * q : ℕ) : ℝ))
              ≤ ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
                  (((a.divisors.card : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2) /
                    ((a * q : ℕ) : ℝ)) := by
                gcongr
            _ = (((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2) *
                  ((q.divisors.card : ℝ) ^ 2 / (q : ℝ)) := by
                push_cast
                ring
      _ = f a * ∑ q ∈ Finset.Icc 1 (M / a), g q := (Finset.mul_sum _ _ _).symm
      _ ≤ f a * ∑ q ∈ Finset.Icc 1 M, g q :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a)) fun _ _ _ ↦ hg_nn _)
            (hf_nn a)
  set C := divisorRpowBoundConst (1 / 10)
  have hC_pos : 0 < C := divisorRpowBoundConst_pos (by norm_num)
  have hf_sum : ∑ a ∈ Finset.Icc 1 M, f a ≤ 3 * C ^ 5 := by
    calc
      ∑ a ∈ Finset.Icc 1 M, f a
        ≤ ∑ a ∈ Finset.Icc 1 M, C ^ 5 * (1 / ((a : ℝ) * Real.sqrt a)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have h8 : (8 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) ^ 3 := by
            have h2pow : (2 : ℝ) ^ a.primeFactors.card ≤ a.divisors.card := by
              exact_mod_cast two_pow_card_primeFactors_le_card_divisors (by omega)
            calc
              (8 : ℝ) ^ a.primeFactors.card = ((2 : ℝ) ^ a.primeFactors.card) ^ 3 := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
              _ ≤ (a.divisors.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2pow 3
          have hdiv5 : (a.divisors.card : ℝ) ^ 5 ≤ C ^ 5 * Real.sqrt a := by
            have htau := card_divisors_le_divisorRpowBoundConst_mul_rpow
              (by norm_num : (0 : ℝ) < 1 / 10) a
            have hpow5 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau 5
            rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 10 : ℝ)) 5,
              ← Real.rpow_mul ha_pos.le] at hpow5
            have hsqrt : (a : ℝ) ^ ((1 / 10 : ℝ) * (5 : ℕ)) = Real.sqrt a := by
              rw [Real.sqrt_eq_rpow]
              congr 1
              norm_num
            rwa [hsqrt] at hpow5
          dsimp [f]
          calc
            ((8 : ℝ) ^ a.primeFactors.card * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2
              ≤ ((a.divisors.card : ℝ) ^ 3 * (a.divisors.card : ℝ) ^ 2) / (a : ℝ) ^ 2 := by
                gcongr
            _ = (a.divisors.card : ℝ) ^ 5 / (a : ℝ) ^ 2 := by ring
            _ ≤ (C ^ 5 * Real.sqrt a) / (a : ℝ) ^ 2 := by gcongr
            _ = C ^ 5 * (1 / ((a : ℝ) * Real.sqrt a)) := by
                have hsp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
                field_simp [ha_pos.ne', hsp.ne']
                nlinarith [Real.mul_self_sqrt ha_pos.le]
      _ = C ^ 5 * ∑ a ∈ Finset.Icc 1 M, 1 / ((a : ℝ) * Real.sqrt a) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 5 * 3 :=
          mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le M) (by positivity)
      _ = 3 * C ^ 5 := by ring
  have hg_sum : ∑ q ∈ Finset.Icc 1 M, g q ≤ (Real.log (M : ℝ) + 1) ^ 4 := by
    simpa [g] using sum_Icc_card_divisors_pow_div_le hM 2
  exact h1.trans (h2.trans ((mul_le_mul hf_sum hg_sum
    (Finset.sum_nonneg fun _ _ ↦ hg_nn _) (by positivity)).trans_eq (by ring)))

/-- Unconditional upper bound on the divisor--totient second moment up to $X \ge 1$:
$\sum_{d=1}^{\lfloor X \rfloor_+} \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le C_\ast (\log(X + 2))^4$. -/
theorem sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
      divisorTotientSecondMomentConst * (Real.log (X + 2)) ^ 4 := by
  have hC_pos : 0 < divisorRpowBoundConst (1 / 10) := divisorRpowBoundConst_pos (by norm_num)
  have hfX1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX
  have hlog_ge : 1 / 2 ≤ Real.log (X + 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h12.trans (Real.log_le_log two_pos (by linarith))
  have hlog_fX : Real.log (⌊X⌋₊ : ℝ) + 1 ≤ 3 * Real.log (X + 2) := by
    have hle : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log (X + 2) :=
      Real.log_le_log (by positivity) ((Nat.floor_le (by linarith)).trans (by linarith))
    linarith
  have hpow4 : (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 ≤ 81 * (Real.log (X + 2)) ^ 4 := by
    calc
      (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 ≤ (3 * Real.log (X + 2)) ^ 4 :=
        pow_le_pow_left₀ (add_nonneg (Real.log_natCast_nonneg _) zero_le_one) hlog_fX 4
      _ = 81 * (Real.log (X + 2)) ^ 4 := by ring
  calc
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2
      ≤ 3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (Real.log (⌊X⌋₊ : ℝ) + 1) ^ 4 :=
        sum_Icc_card_divisors_sq_mul_div_totient_sq_le_of_nat hfX1
    _ ≤ 3 * (divisorRpowBoundConst (1 / 10)) ^ 5 * (81 * (Real.log (X + 2)) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = divisorTotientSecondMomentConst * (Real.log (X + 2)) ^ 4 := by
        rw [divisorTotientSecondMomentConst_def]
        ring

/-- Existential form of the divisor--totient second moment bound: there exists $C > 0$ such that
for all $X \ge 1$,
$\sum_{d=1}^{\lfloor X \rfloor_+} \frac{\tau(d)^2 d}{\varphi(d)^2}
  \le C (\log(X + 2))^4$. -/
theorem exists_sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ((d.divisors.card : ℝ) ^ 2 * (d : ℝ)) / (d.totient : ℝ) ^ 2 ≤
        C * (Real.log (X + 2)) ^ 4 :=
  ⟨divisorTotientSecondMomentConst, divisorTotientSecondMomentConst_pos,
    fun _ hX ↦ sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le hX⟩

end Nat

end DivisorTotientSecondMoment
