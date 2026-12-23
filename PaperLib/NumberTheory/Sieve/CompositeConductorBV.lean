module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Composite-Modulus Bombieri–Vinogradov Theorem

Generalizing `PaperLib.NumberTheory.Sieve.BombieriVinogradov` from prime moduli to arbitrary
composite moduli $1 \le q \le Q$, this module proves the unconditional Bombieri–Vinogradov
mean-value theorem for $\psi(x; q, a)$ and $\vartheta(x; q, a)$ up to $Q \le \sqrt{x} / (\log x)^B$
under standard Lean axioms.

## Main declarations

- `LargeSieve.compositeModulus_dyadicBlock_bilinear_le`,
  `LargeSieve.compositeModulus_globalBilinear_le`: dyadic-block and global hyperbolic bilinear
  Large Sieve bounds over all moduli $d \in (P_0, Q_0]$ weighted by $\varphi(d)^{-1}$.
- `DirichletCharacter.IsPrimitive.norm_vaughanTypeISum_le`: short Type I Pólya–Vinogradov bound for
  arbitrary nonprincipal primitive Dirichlet characters.
- `Chebyshev.sum_Ioc_primitive_psiTwist_le`: $\varphi(d)^{-1}$-weighted primitive
  `Chebyshev.psiTwist` bound over $d \in (P_0, Q_0]$ ($Q_0 \le \sqrt{x}$).
- `Chebyshev.maxPsiModError_le_sum_divisors_primitive`,
  `Chebyshev.sum_Icc_inv_totient_sum_divisors_erase_one_le`: conductor-factorization upper bound for
  `Chebyshev.maxPsiModError` over nontrivial divisors $d \mid q$ and its $\varphi(q)^{-1}$-weighted
  modulus-sum reduction up to $Q$.
- `Chebyshev.exists_sum_Icc_maxPsiModError_le`, `Chebyshev.exists_sum_Icc_maxThetaModError_le`:
  unconditional composite-modulus Bombieri–Vinogradov theorems for $\psi$ and $\vartheta$.
- `Chebyshev.maxPsiModError_three_four_pos`,
  `Chebyshev.exists_gt_sum_Icc_maxPsiModError_of_unbounded_level`: composite-modulus non-vacuity
  witness at $q = 4$ and sharpness of the level-of-distribution bound on $Q$.
-/

public section

open Finset DirichletCharacter ArithmeticFunction

namespace LargeSieve

/-! ### Composite-modulus global hyperbolic bilinear Large Sieve -/

private lemma sum_Ioc_norm_sq_le_of_le {γ : ℕ → ℂ} {B : ℝ}
    (h_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖γ m‖ ^ 2) ≤ B * M)
    {a b W : ℕ} (hW : 1 ≤ W) (hbW : b ≤ W) :
    (∑ m ∈ Ioc a b, ‖γ m‖ ^ 2) ≤ B * W :=
  (sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ mem_Icc.mpr
    ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2.trans hbW⟩)
    fun _ _ _ ↦ sq_nonneg _).trans (h_l2 W hW)

private lemma sqrt_sq_add_mul_le {D W' W B S : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hWW' : W' ≤ W)
    (hB : 0 ≤ B) (hS_nn : 0 ≤ S) (hS : S ≤ B * W) :
    Real.sqrt ((D ^ 2 + W') * S) ≤ Real.sqrt B * (D * Real.sqrt W + W) := by
  calc Real.sqrt ((D ^ 2 + W') * S)
      ≤ Real.sqrt ((D ^ 2 + W) * (B * W)) :=
        Real.sqrt_le_sqrt (mul_le_mul (by linarith) hS hS_nn (by positivity))
    _ = Real.sqrt B * Real.sqrt (D ^ 2 * W + W ^ 2) := by
        rw [show (D ^ 2 + W) * (B * W) = B * (D ^ 2 * W + W ^ 2) by ring, Real.sqrt_mul hB]
    _ ≤ Real.sqrt B * (D * Real.sqrt W + W) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hadd : Real.sqrt (D ^ 2 * W + W ^ 2) ≤
            Real.sqrt (D ^ 2 * W) + Real.sqrt (W ^ 2) := by
          simp only [Real.sqrt_eq_rpow]
          exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num)
            (by norm_num)
        exact hadd.trans_eq (by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD, Real.sqrt_sq hW])

private lemma ratio_mul_sqrt_mul_le {r u v X Y : ℝ} (hr : r ≤ 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : 0 ≤ X) (huv : u * v ≤ 2 * X) (hvY : v ≤ 2 * Y) :
    r * (Real.sqrt u * v) ≤ 4 * Real.sqrt (X * Y) := by
  rw [show Real.sqrt u * v = Real.sqrt ((u * v) * v) by
    rw [Real.sqrt_mul (mul_nonneg hu hv), Real.sqrt_mul hu, mul_assoc, Real.mul_self_sqrt hv]]
  have h2 : Real.sqrt ((u * v) * v) ≤ 2 * Real.sqrt (X * Y) :=
    (Real.sqrt_le_sqrt (mul_le_mul huv hvY hv (by positivity))).trans_eq
      (by rw [show (2 * X) * (2 * Y) = (2 : ℝ) ^ 2 * (X * Y) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)])
  exact (mul_le_mul hr h2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Single dyadic-block composite-modulus hyperbolic bilinear Large Sieve estimate on modulus shell
$(2^r P_0, \min(2^{r + 1} P_0, Q_0)]$ and rectangle
$(2^i M_{\min}, 2^{i + 1} M_{\min}] \times (E_j, E_{j + 1}]$ with Euler-totient weight
$\varphi(d)^{-1}$. -/
theorem compositeModulus_dyadicBlock_bilinear_le {N P₀ Q₀ M_min M_star : ℕ} (hP₀ : 1 ≤ P₀)
    (hMmin : 1 ≤ M_min) (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_hi : ∀ m, M_star < m → α m = 0) (hβ_hi : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K)
    (r i j : ℕ) :
    (∑ d ∈ Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) Q₀),
      ((d.totient : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
            (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
  let D₁ : ℕ := 2 ^ r * P₀; let D₂ : ℕ := min (2 ^ (r + 1) * P₀) Q₀
  by_cases hD_empty : D₂ ≤ D₁
  · rw [Ioc_eq_empty (not_lt.mpr hD_empty), sum_empty]; positivity
  have hD_lt : D₁ < D₂ := not_le.mp hD_empty
  have hD₁_ge : P₀ ≤ D₁ := Nat.le_mul_of_pos_left P₀ (pow_pos Nat.two_pos r)
  have hD₁_1 : 1 ≤ D₁ := hP₀.trans hD₁_ge
  have hD₂_2D₁ : D₂ ≤ 2 * D₁ := (min_le_left _ _).trans (by dsimp [D₁]; ring_nf; exact le_rfl)
  let M_i : ℕ := 2 ^ i * M_min; let W_j : ℕ := 2 ^ j
  have hMi_1 : 1 ≤ M_i := Nat.mul_pos (pow_pos Nat.two_pos i) hMmin
  have hWj_1 : 1 ≤ W_j := pow_pos Nat.two_pos j
  by_cases hact : ∃ m ∈ Ioc M_i (M_i + M_i),
      ∃ k ∈ (Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))).filter (fun k ↦ m * k ≤ N),
        α m ≠ 0 ∧ β k ≠ 0
  · obtain ⟨m₀, hm₀, k₀, hk₀, hα0, hβ0⟩ := hact
    rcases mem_filter.mp hk₀ with ⟨hk₀I, hm₀k₀⟩
    have hm₀_gt : M_i < m₀ := (mem_Ioc.mp hm₀).1
    have hm₀_star : m₀ ≤ M_star := by by_contra hc; exact hα0 (hα_hi m₀ (not_le.mp hc))
    have hk₀_star : k₀ ≤ M_star := by by_contra hc; exact hβ0 (hβ_hi k₀ (not_le.mp hc))
    have hMi_star : M_i ≤ M_star := hm₀_gt.le.trans hm₀_star
    have hWj_star : W_j ≤ 2 * M_star :=
      (pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint hk₀I).trans (Nat.mul_le_mul_left 2 hk₀_star)
    have hprod_2N : M_i * W_j ≤ 2 * N :=
      ((Nat.mul_le_mul hm₀_gt.le (pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint hk₀I)).trans_eq
        (by ring : m₀ * (2 * k₀) = 2 * (m₀ * k₀))).trans (Nat.mul_le_mul_left 2 hm₀k₀)
    rw [show Ioc D₁ D₂ = Icc (D₁ + 1) D₂ by ext d; simp only [mem_Ioc, mem_Icc]; omega]
    refine (hyperbolicBilinear_largeSieve_le (Nat.succ_pos D₁) hD_lt hMi_1 M_i
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N α β).trans ?_
    have hlog_le : (Nat.log 2 M_i : ℝ) + 2 ≤ ((Nat.log 2 M_star + 2 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (b := 2) hMi_star) 2
    have hα_sum : (∑ m ∈ Ioc M_i (M_i + M_i), ‖α m‖ ^ 2) ≤ B_α * (2 * (M_i : ℝ)) :=
      (sum_Ioc_norm_sq_le_of_le hα_l2 (W := 2 * M_i) (by omega) (by omega)).trans_eq
        (by push_cast; ring)
    have hβ_sum : (∑ k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1)), ‖β k‖ ^ 2) ≤ B_β * W_j :=
      sum_Ioc_norm_sq_le_of_le hβ_l2 hWj_1 (dyadicEndpoint_succ j).le
    have hsqrt_α : Real.sqrt (((D₂ : ℝ) ^ 2 + (2 * M_i : ℕ)) *
        ∑ m ∈ Ioc M_i (M_i + M_i), ‖α m‖ ^ 2) ≤
        2 * Real.sqrt B_α * ((D₂ : ℝ) * Real.sqrt M_i + M_i) := by
      refine (sqrt_sq_add_mul_le (Nat.cast_nonneg D₂) (by positivity) (by push_cast; linarith)
        hBα_nn (sum_nonneg fun _ _ ↦ sq_nonneg _) hα_sum).trans ?_
      have h2s : Real.sqrt (2 * (M_i : ℝ)) ≤ 2 * Real.sqrt M_i := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      have hlin : (D₂ : ℝ) * Real.sqrt (2 * (M_i : ℝ)) + 2 * (M_i : ℝ) ≤
          2 * ((D₂ : ℝ) * Real.sqrt M_i + M_i) := by
        linarith [mul_le_mul_of_nonneg_left h2s (Nat.cast_nonneg D₂)]
      exact (mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hsqrt_β : Real.sqrt (((D₂ : ℝ) ^ 2 +
        (dyadicEndpoint (j + 1) - dyadicEndpoint j : ℕ)) *
        ∑ k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1)), ‖β k‖ ^ 2) ≤
        Real.sqrt B_β * ((D₂ : ℝ) * Real.sqrt W_j + W_j) :=
      sqrt_sq_add_mul_le (Nat.cast_nonneg D₂) (Nat.cast_nonneg W_j)
        (by exact_mod_cast dyadicEndpoint_sub_le j) hBβ_nn (sum_nonneg fun _ _ ↦ sq_nonneg _) hβ_sum
    have hD₁_pos : (0 : ℝ) < D₁ := by exact_mod_cast hD₁_1
    have hD_ratio : (D₂ : ℝ) / D₁ ≤ 2 := (div_le_iff₀ hD₁_pos).mpr (by exact_mod_cast hD₂_2D₁)
    have hprod_real : (M_i : ℝ) * W_j ≤ 2 * N := by exact_mod_cast hprod_2N
    have hsqrt_prod : Real.sqrt M_i * Real.sqrt W_j ≤ 2 * Real.sqrt N := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg M_i), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h4terms : ((D₁ : ℝ)⁻¹) * ((D₂ : ℝ) * Real.sqrt M_i + M_i) *
        ((D₂ : ℝ) * Real.sqrt W_j + W_j) ≤
        8 * ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
      rw [show ((D₁ : ℝ)⁻¹) * ((D₂ : ℝ) * Real.sqrt M_i + M_i) *
          ((D₂ : ℝ) * Real.sqrt W_j + W_j) =
          ((D₂ : ℝ) / D₁) * (D₂ : ℝ) * (Real.sqrt M_i * Real.sqrt W_j) +
          ((D₂ : ℝ) / D₁) * (Real.sqrt M_i * W_j) +
          ((D₂ : ℝ) / D₁) * (M_i * Real.sqrt W_j) +
          ((M_i : ℝ) * W_j) / D₁ by field_simp; ring]
      have hD₂Q : (D₂ : ℝ) ≤ Q₀ := Nat.cast_le.mpr (min_le_right _ _)
      have ht1 : ((D₂ : ℝ) / D₁) * (D₂ : ℝ) * (Real.sqrt M_i * Real.sqrt W_j) ≤
          4 * (Q₀ : ℝ) * Real.sqrt N :=
        (mul_le_mul (mul_le_mul hD_ratio hD₂Q (Nat.cast_nonneg _) (by norm_num))
          hsqrt_prod (by positivity) (by positivity)).trans_eq (by ring)
      have ht2 := ratio_mul_sqrt_mul_le hD_ratio (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hprod_real (by exact_mod_cast hWj_star : (W_j : ℝ) ≤ 2 * M_star)
      have ht3 : ((D₂ : ℝ) / D₁) * ((M_i : ℝ) * Real.sqrt W_j) ≤
          4 * Real.sqrt ((N : ℝ) * M_star) := by
        rw [mul_comm (M_i : ℝ) (Real.sqrt W_j)]
        exact ratio_mul_sqrt_mul_le hD_ratio (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (mul_comm (W_j : ℝ) M_i ▸ hprod_real)
          (by linarith [Nat.cast_le (α := ℝ).mpr hMi_star, Nat.cast_nonneg (α := ℝ) M_star])
      have hP₀_pos : (0 : ℝ) < P₀ := Nat.cast_pos.mpr hP₀
      have hP₀_D₁ : (P₀ : ℝ) ≤ D₁ := Nat.cast_le.mpr hD₁_ge
      have ht4 : ((M_i : ℝ) * W_j) / D₁ ≤ 2 * ((N : ℝ) / P₀) :=
        ((div_le_div_of_nonneg_right hprod_real hD₁_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hP₀_pos hP₀_D₁)).trans_eq (by ring)
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) P₀),
        Real.sqrt_nonneg ((N : ℝ) * M_star),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) Q₀) (Real.sqrt_nonneg N)]
    have hc1 : 4 * ((Nat.log 2 M_i : ℝ) + 2) / ((D₁ + 1 : ℕ) : ℝ) ≤
        4 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) / (D₁ : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast Nat.le_succ D₁)).trans
        (div_le_div_of_nonneg_right (by linarith) hD₁_pos.le)
    have hstep := mul_le_mul (mul_le_mul hc1 hsqrt_α (Real.sqrt_nonneg _) (by positivity))
      hsqrt_β (Real.sqrt_nonneg _) (by positivity)
    have hrew : (4 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) / (D₁ : ℝ)) *
        (2 * Real.sqrt B_α * ((D₂ : ℝ) * Real.sqrt M_i + M_i)) *
        (Real.sqrt B_β * ((D₂ : ℝ) * Real.sqrt W_j + W_j)) =
        8 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
          (((D₁ : ℝ)⁻¹) * ((D₂ : ℝ) * Real.sqrt M_i + M_i) *
            ((D₂ : ℝ) * Real.sqrt W_j + W_j)) := by rw [Real.sqrt_mul hBα_nn]; ring
    exact (hstep.trans_eq hrew).trans
      ((mul_le_mul_of_nonneg_left h4terms (by positivity)).trans_eq (by ring))
  · have hzero : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
        hyperbolicBilinearSum α β M_i M_i (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ = 0 :=
      fun {d} χ ↦ by
        rw [hyperbolicBilinearSum_def]
        refine sum_eq_zero fun m hm ↦ sum_eq_zero fun k hk ↦ ?_
        by_cases hαz : α m = 0
        · simp [hαz]
        · have hβz : β k = 0 := by by_contra hc; exact hact ⟨m, hm, k, hk, hαz, hc⟩
          simp [hβz]
    rw [sum_eq_zero fun d _ ↦ by
      rw [sum_eq_zero fun χ _ ↦ by rw [hzero χ, norm_zero], mul_zero]]
    positivity

/-- **Global dyadic-shell composite-modulus hyperbolic bilinear Large Sieve**: for $P_0 \ge 1$,
$M_{\min} \ge 1$, and sequences $\alpha, \beta : \mathbb{N} \to \mathbb{C}$ with $\alpha_m = 0$
for $m \le M_{\min}$ or $m > M_*$, $\beta_k = 0$ for $k > M_*$, and linear cumulative
second-moment bounds $B_\alpha, B_\beta \ge 0$, summing over all moduli $d \in (P_0, Q_0]$ with
Euler-totient weight $\varphi(d)^{-1}$ yields an explicit bound proportional to
$\frac{N}{P_0} + 2\sqrt{N M_*} + Q_0\sqrt{N}$. -/
theorem compositeModulus_globalBilinear_le {N P₀ Q₀ M_min M_star : ℕ} (hP₀ : 1 ≤ P₀)
    (hMmin : 1 ≤ M_min) (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_supp : ∀ m, m ≤ M_min ∨ M_star < m → α m = 0) (hβ_supp : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K) :
    (∑ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖∑ m ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N),
          α m * β k * χ ((m * k : ℕ) : ZMod d)‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) *
        Real.sqrt (B_α * B_β) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
  let L_N : ℕ := Nat.log 2 N + 1; let L_Q : ℕ := Nat.log 2 Q₀ + 1
  let shell (r : ℕ) := Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) Q₀)
  have hQ_cov : Ioc P₀ Q₀ ⊆ (range L_Q).biUnion shell := fun d hd ↦ by
    rcases mem_Ioc.mp hd with ⟨hd_gt, hd_le⟩
    have hd_in : d ∈ Ioc P₀ (2 ^ L_Q * P₀) := mem_Ioc.mpr ⟨hd_gt, hd_le.trans
      ((Nat.lt_pow_succ_log_self one_lt_two Q₀).le.trans (Nat.le_mul_of_pos_right _ hP₀))⟩
    rw [← biUnion_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀), mem_biUnion] at hd_in
    rcases hd_in with ⟨r, hr, hdrI⟩
    exact mem_biUnion.mpr ⟨r, hr, mem_Ioc.mpr ⟨(mem_Ioc.mp hdrI).1,
      le_min (mem_Ioc.mp hdrI).2 hd_le⟩⟩
  let BlockBound : ℝ :=
    64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
      ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N)
  let blk (d i j : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
    ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖
  calc _ ≤ ∑ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk d i j χ :=
        sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ norm_sum_bilinear_le_sum_hyperbolicBilinearSum hMmin α β
            (fun m hm ↦ hα_supp m (Or.inl hm)) χ) (by positivity)
    _ ≤ ∑ r ∈ range L_Q, ∑ d ∈ shell r, ((d.totient : ℝ)⁻¹) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk d i j χ := by
        rw [← sum_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦
          (pairwiseDisjoint_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀) hr₁ hr₂ hne).mono
            (Ioc_subset_Ioc_right (min_le_left _ _)) (Ioc_subset_Ioc_right (min_le_left _ _)))]
        exact sum_le_sum_of_subset_of_nonneg hQ_cov fun _ _ _ ↦ mul_nonneg (by positivity)
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ∑ r ∈ range L_Q, ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1),
          ∑ d ∈ shell r, ((d.totient : ℝ)⁻¹) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, blk d i j χ := by
        refine sum_congr rfl fun r _ ↦ ?_
        have h1 : ∀ d ∈ shell r, ((d.totient : ℝ)⁻¹) *
            (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
              ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk d i j χ) =
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), ((d.totient : ℝ)⁻¹) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                blk d i j χ := fun d _ ↦ by
          rw [sum_comm]
          simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive),
            mul_sum]
        rw [sum_congr rfl h1, sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _ ∈ range L_Q, ∑ _ ∈ range L_N, ∑ _ ∈ range (L_N + 1), BlockBound :=
        sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          compositeModulus_dyadicBlock_bilinear_le hP₀ hMmin α β hBα_nn hBβ_nn
            (fun m hm ↦ hα_supp m (Or.inr hm)) hβ_supp hα_l2 hβ_l2 r i j
    _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        have hLN_le : (L_N : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
          dsimp [L_N]; push_cast; linarith
        have hLN1_eq : ((L_N + 1 : ℕ) : ℝ) = ((Nat.log 2 N + 2 : ℕ) : ℝ) := rfl
        rw [hLN1_eq]; dsimp [BlockBound, L_Q]
        have h1 : (L_N : ℝ) * ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hLN_le (Nat.cast_nonneg _)
        have hprod_cnt : ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ) *
            ((L_N : ℝ) * ((Nat.log 2 N + 2 : ℕ) : ℝ)) ≤
            ((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq (by ring)
        nlinarith [show 0 ≤ 64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
          ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) by positivity]

end LargeSieve

namespace DirichletCharacter

/-! ### Short Type I Pólya–Vinogradov bound for arbitrary primitive characters -/

private lemma three_le_of_ne_one {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) : 3 ≤ d := by
  by_contra hlt
  have hd0 : d ≠ 0 := NeZero.ne d
  have htot : d.totient = 1 := by
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl <;> decide
  have hcard : Fintype.card (DirichletCharacter ℂ d) = 1 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d, htot]
  exact hχ (Fintype.card_le_one_iff.mp hcard.le χ 1)

private lemma one_add_log_le_two_mul_log {d : ℕ} (hd : 3 ≤ d) :
    1 + Real.log d ≤ 2 * Real.log d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [(Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hd3)]

private lemma norm_sum_Icc_le_two_mul_sqrt_mul_log {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, χ (m : ZMod d)‖ ≤ 2 * Real.sqrt d * Real.log d := by
  have hd3 : 3 ≤ d := three_le_of_ne_one hχ
  have hbij : (∑ m ∈ Icc 1 M, χ (m : ZMod d)) = ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), χ n := by
    refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm; simp only [mem_Ioc]; omega
    · intro _ _ _ _ heq; exact Int.ofNat.inj heq
    · intro n hn; simp only [mem_coe, mem_Ioc] at hn
      exact ⟨n.toNat, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro _ _; simp
  rw [hbij]
  exact (hprim.norm_sum_Ioc_le_polyaVinogradov (by omega) 0 M).trans
    ((mul_le_mul_of_nonneg_left (one_add_log_le_two_mul_log hd3)
      (Real.sqrt_nonneg _)).trans_eq (by ring))

private lemma norm_sum_Icc_log_mul_le_two_mul_sqrt_mul_log {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
      2 * Real.sqrt d * Real.log d * Real.log M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp
  have hd3 : 3 ≤ d := three_le_of_ne_one hχ
  have hpv := hprim.norm_sum_Icc_log_mul_le_polyaVinogradov (by omega) (Y := (M : ℝ))
    (Nat.one_le_cast.mpr hM_pos)
  rw [Nat.floor_natCast] at hpv
  exact hpv.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_add_log_le_two_mul_log hd3) (Real.sqrt_nonneg _))
    (Real.log_natCast_nonneg M)).trans_eq (by ring))

/-- **Short Type I Pólya–Vinogradov bound for primitive characters**: for any nonzero modulus $d$,
any nonprincipal primitive character $\chi$ modulo $d$, and all $N, U, V \in \mathbb{N}$,
$\|S_{\mathrm{I}}(U, V, N; \chi)\| \le 2(V + U)(\log N)(\sqrt{d}\,\log d)$. -/
theorem IsPrimitive.norm_vaughanTypeISum_le {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (N U V : ℕ) :
    ‖vaughanTypeISum U V N χ‖ ≤
      2 * ((V : ℝ) + U) * Real.log N * (Real.sqrt d * Real.log d) := by
  rw [vaughanTypeISum_def]
  have hlogN_nn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hb1 : ‖∑ a ∈ Icc 1 (min N V), ((moebius a : ℤ) : ℂ) * χ (a : ZMod d) *
      ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod d)‖ ≤
      2 * (V : ℝ) * Real.log N * (Real.sqrt d * Real.log d) := by
    calc _ ≤ ∑ _a ∈ Icc 1 (min N V), (2 * Real.sqrt d * Real.log d * Real.log N) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hmu : ‖(moebius a : ℝ)‖ ≤ 1 := by
            rw [Real.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast abs_moebius_le_one
          have hcoef : ‖(moebius a : ℝ)‖ * ‖χ (a : ZMod d)‖ ≤ 1 :=
            (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans hmu
          have hpv := norm_sum_Icc_log_mul_le_two_mul_sqrt_mul_log hprim hχ (N / a)
          have hlog_div : Real.log (N / a : ℕ) ≤ Real.log N := by
            rcases Nat.eq_zero_or_pos (N / a) with h0 | hpos
            · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogN_nn
            · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (Nat.div_le_self N a))
          exact (mul_le_mul hcoef hpv (norm_nonneg _) zero_le_one).trans
            ((one_mul _).trans_le (mul_le_mul_of_nonneg_left hlog_div (by positivity)))
      _ ≤ (V : ℝ) * (2 * Real.sqrt d * Real.log d * Real.log N) := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N V)) (by positivity)
      _ = 2 * (V : ℝ) * Real.log N * (Real.sqrt d * Real.log d) := by ring
  have hb2 : ‖∑ b ∈ Icc 1 (min N U),
      (vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod d) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖ ≤
      2 * (U : ℝ) * Real.log N * (Real.sqrt d * Real.log d) := by
    calc _ ≤ ∑ _b ∈ Icc 1 (min N U), (Real.log N * (2 * Real.sqrt d * Real.log d)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb1_le : 1 ≤ b := (mem_Icc.mp hb).1
          have hc_le : |vaughanWeightA (U : ℝ) (V : ℝ) b| ≤ Real.log N :=
            (abs_vaughanWeightA_le_log (U : ℝ) (V : ℝ) hb1_le).trans
              (Real.log_le_log (Nat.cast_pos.mpr hb1_le)
                (Nat.cast_le.mpr ((mem_Icc.mp hb).2.trans (min_le_left _ _))))
          have hcoef : |vaughanWeightA (U : ℝ) (V : ℝ) b| * ‖χ (b : ZMod d)‖ ≤ Real.log N :=
            (mul_le_of_le_one_right (abs_nonneg _)
              (DirichletCharacter.norm_le_one χ _)).trans hc_le
          exact mul_le_mul hcoef (norm_sum_Icc_le_two_mul_sqrt_mul_log hprim hχ (N / b))
            (norm_nonneg _) hlogN_nn
      _ ≤ (U : ℝ) * (Real.log N * (2 * Real.sqrt d * Real.log d)) := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U)) (by positivity)
      _ = 2 * (U : ℝ) * Real.log N * (Real.sqrt d * Real.log d) := by ring
  exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

end DirichletCharacter

namespace Chebyshev

open LargeSieve

/-! ### Piecewise Vaughan character-sum bounds over composite conductors -/

private lemma sum_vaughanLongTypeI_composite_le {N P₀ Q₀ U : ℕ} (hP₀ : 1 ≤ P₀)
    (hU1 : 1 ≤ U) {L : ℝ} (hL : 0 ≤ L) (hlogN_le : Real.log N ≤ L) :
    (∑ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖∑ b ∈ Ioc U (min N (U ^ 2)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)‖) ≤
      64 * ((Nat.log 2 (max (U ^ 2) (N / U)) + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) * L *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * max (U ^ 2) (N / U)) +
          (Q₀ : ℝ) * Real.sqrt N) := by
  let M_star : ℕ := max (U ^ 2) (N / U)
  let α₃ : ℕ → ℂ := fun b ↦
    if U < b ∧ b ≤ min N (U ^ 2) then (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) else 0
  let β₃ : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ N / U then 1 else 0
  have hS3_eq : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
      (∑ b ∈ Ioc U (min N (U ^ 2)), (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)) =
      ∑ b ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m ↦ b * m ≤ N),
        α₃ b * β₃ m * χ ((b * m : ℕ) : ZMod d) := fun {d} χ ↦ by
    rw [show Ioc U (min N (U ^ 2)) = (Icc 1 N).filter (fun b ↦ U < b ∧ b ≤ min N (U ^ 2)) by
      ext b; simp only [mem_Ioc, mem_filter, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h2.trans (min_le_left _ _)⟩, h1, h2⟩,
        fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb_cond : U < b ∧ b ≤ min N (U ^ 2)
    · simp only [hb_cond, and_self, ↓reduceIte]
      have hb_pos : 0 < b := by omega
      rw [show Icc 1 (N / b) = (Icc 1 N).filter (fun m ↦ b * m ≤ N) by
        ext m; simp only [mem_Icc, mem_filter, Nat.le_div_iff_mul_le hb_pos, mul_comm m b]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Nat.le_mul_of_pos_left m hb_pos).trans h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩, Finset.mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      rcases mem_filter.mp hm with ⟨hmI, hbm⟩
      have hm_divU : m ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
        (mul_comm m U ▸ (Nat.mul_le_mul_right m hb_cond.1.le).trans hbm)
      simp only [α₃, β₃, hb_cond, and_self, ↓reduceIte, (mem_Icc.mp hmI).1, hm_divU,
        Nat.cast_mul, map_mul]; ring
    · simp only [hb_cond, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun m _ ↦ by
        dsimp only [α₃]; rw [ite_eq_right_iff.mpr fun h ↦ (hb_cond h).elim, zero_mul, zero_mul]
  simp_rw [hS3_eq]
  have hα_supp : ∀ b, b ≤ U ∨ M_star < b → α₃ b = 0 := fun b hb ↦ by
    simp only [α₃, ite_eq_right_iff]; rintro ⟨h1, h2⟩
    have : b ≤ M_star := (h2.trans (min_le_right _ _)).trans (le_max_left _ _)
    rcases hb with _ | _ <;> omega
  have hβ_supp : ∀ m, M_star < m → β₃ m = 0 := fun m hm ↦ by
    simp only [β₃, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; omega
  have hα_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₃ m‖ ^ 2) ≤ L ^ 2 * M := fun M _ ↦ by
    calc (∑ m ∈ Icc 1 M, ‖α₃ m‖ ^ 2) ≤ ∑ _m ∈ Icc 1 M, L ^ 2 := Finset.sum_le_sum fun m _ ↦ by
          dsimp [α₃]; split_ifs with hc
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_vaughanWeightA_le_log_nat (U : ℝ) (U : ℝ) m).trans
                ((Real.log_le_log (Nat.cast_pos.mpr (by omega))
                  (Nat.cast_le.mpr (hc.2.trans (min_le_left _ _)))).trans hlogN_le)) 2
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      _ = L ^ 2 * M := by simp [mul_comm]
  have hβ_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₃ k‖ ^ 2) ≤ 1 * (K : ℝ) := fun K _ ↦ by
    calc (∑ k ∈ Icc 1 K, ‖β₃ k‖ ^ 2) ≤ ∑ _k ∈ Icc 1 K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by dsimp [β₃]; split_ifs <;> simp
      _ = 1 * (K : ℝ) := by simp
  exact (compositeModulus_globalBilinear_le hP₀ hU1 α₃ β₃ (by positivity) (by norm_num)
    hα_supp hβ_supp hα_l2 hβ_l2).trans_eq (by rw [mul_one, Real.sqrt_sq hL])

private lemma sum_vaughanLongTypeII_composite_le {N P₀ Q₀ U : ℕ} (hP₀ : 1 ≤ P₀)
    (hU1 : 1 ≤ U) (hN1 : 1 ≤ N) {L : ℝ} (hL1 : 1 ≤ L) (hlogN_le : Real.log N ≤ L) :
    (∑ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)‖) ≤
      64 * ((Nat.log 2 (max (U ^ 2) (N / U)) + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) * (9 * L ^ 3) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * max (U ^ 2) (N / U)) +
          (Q₀ : ℝ) * Real.sqrt N) := by
  let M_star : ℕ := max (U ^ 2) (N / U)
  let α₄ : ℕ → ℂ := fun m ↦ if U < m ∧ m ≤ N / U then (vaughanWeightB (U : ℝ) m : ℂ) else 0
  let β₄ : ℕ → ℂ := fun r ↦ if U < r ∧ r ≤ N / U then (vonMangoldt r : ℂ) else 0
  have hS4_eq : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
      (∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)) =
      ∑ m ∈ Icc 1 N, ∑ r ∈ (Icc 1 N).filter (fun r ↦ m * r ≤ N),
        α₄ m * β₄ r * χ ((m * r : ℕ) : ZMod d) := fun {d} χ ↦ by
    have hm_dom : Ioc U N = (Icc 1 N).filter (fun m ↦ U < m) := by
      ext m; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
    nth_rw 1 [hm_dom]; rw [sum_filter]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hmU : U < m
    · simp only [hmU, ↓reduceIte]
      rw [show (Ioc U N).filter (fun r ↦ m * r ≤ N) =
          (Icc 1 N).filter (fun r ↦ m * r ≤ N ∧ U < r) by
        ext r; simp only [mem_filter, mem_Ioc, mem_Icc]; omega, ← Finset.filter_filter, sum_filter]
      refine sum_congr rfl fun r hr ↦ ?_
      have hmr : m * r ≤ N := (mem_filter.mp hr).2
      by_cases hrU : U < r
      · have hm_div : m ≤ N / U :=
          (Nat.le_div_iff_mul_le hU1).mpr ((Nat.mul_le_mul_left m hrU.le).trans hmr)
        have hr_div : r ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
          (mul_comm r U ▸ (Nat.mul_le_mul_right r hmU.le).trans hmr)
        simp [α₄, β₄, hmU, hrU, hm_div, hr_div]
      · simp [β₄, hrU]
    · simp only [hmU, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [α₄, hmU]
  simp_rw [hS4_eq]
  have h1log2N : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1))]
    linarith [Real.log_two_lt_d9]
  have hBα4_le : (1 + Real.log (2 * (N : ℝ))) ^ 3 ≤ 27 * L ^ 3 := by
    have hnn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      linarith [Real.log_nonneg (x := 2 * (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 2 * N))]
    exact (pow_le_pow_left₀ hnn h1log2N 3).trans_eq (by ring)
  have hα_supp : ∀ m, m ≤ U ∨ M_star < m → α₄ m = 0 := fun m hm ↦ by
    simp only [α₄, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; rcases hm with _ | _ <;> omega
  have hβ_supp : ∀ r, M_star < r → β₄ r = 0 := fun r hr ↦ by
    simp only [β₄, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; omega
  have hα_le_N : ∀ M, 1 ≤ M → M ≤ N → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * L ^ 3 * M :=
    fun M hM1 hMN ↦ by
      calc (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2)
          ≤ ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
              dsimp [α₄]; split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (abs_vaughanWeightB_le_card_divisors (U : ℝ) m) 2
              · simp
        _ ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 :=
            Nat.sum_Icc_card_divisors_sq_le_two_mul hM1
        _ ≤ (M : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 3 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (Nat.cast_nonneg _)
            · linarith [Real.log_nonneg (x := 2 * (M : ℝ))
                (by exact_mod_cast (by omega : 1 ≤ 2 * M))]
            · exact add_le_add_right (Real.log_le_log (by positivity)
                (by exact_mod_cast Nat.mul_le_mul_left 2 hMN)) 1
        _ ≤ 27 * L ^ 3 * M :=
            (mul_le_mul_of_nonneg_left hBα4_le (Nat.cast_nonneg M)).trans_eq (mul_comm _ _)
  have hα_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * L ^ 3 * M := fun M hM1 ↦ by
    by_cases hMN : M ≤ N
    · exact hα_le_N M hM1 hMN
    · rw [← Finset.sum_subset (Icc_subset_Icc_right (not_le.mp hMN).le) fun m hm1 hm2 ↦ by
        have h1 : ¬ m ≤ N / U := not_le.mpr ((Nat.div_le_self N U).trans_lt
          (by simp only [mem_Icc] at hm1 hm2; omega))
        simp [α₄, h1]]
      exact (hα_le_N N hN1 le_rfl).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_le.mp hMN).le) (by positivity))
  have hβ_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ L ^ 2 * K := fun K _ ↦ by
    calc (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ ∑ _k ∈ Icc 1 K, L ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          dsimp [β₄]; split_ifs with hc
          · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact pow_le_pow_left₀ vonMangoldt_nonneg (vonMangoldt_le_log.trans
              ((Real.log_le_log (Nat.cast_pos.mpr (by omega))
                (Nat.cast_le.mpr (hc.2.trans (Nat.div_le_self N U)))).trans hlogN_le)) 2
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      _ = L ^ 2 * K := by simp [mul_comm]
  refine (compositeModulus_globalBilinear_le hP₀ hU1 α₄ β₄ (by positivity) (by positivity)
    hα_supp hβ_supp hα_l2 hβ_l2).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  calc Real.sqrt (27 * L ^ 3 * L ^ 2)
      ≤ Real.sqrt ((9 * L ^ 3) ^ 2) := Real.sqrt_le_sqrt (by
        have h56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by decide)
        nlinarith [pow_nonneg (zero_le_one.trans hL1) 5])
    _ = 9 * L ^ 3 := Real.sqrt_sq (by positivity)

private lemma sum_vaughanShort_composite_le (N P₀ Q₀ U : ℕ) {x w : ℝ} (hw1 : 1 ≤ w)
    (hw20 : w ^ 20 = x) (hP₀ : 1 ≤ P₀) (hQ_w10 : (Q₀ : ℝ) ≤ w ^ 10) (hU_le : (U : ℝ) ≤ 2 * w ^ 4)
    (hlog3 : 1 ≤ Real.log x) (hlogN_le : Real.log N ≤ Real.log x) :
    (∑ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
          ‖vaughanTypeISum U U N χ‖)) ≤
      20 * w ^ 19 * (Real.log x) ^ 7 := by
  let prim (d : ℕ) := (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive
  have hper_d : ∀ d ∈ Ioc P₀ Q₀, ((d.totient : ℝ)⁻¹) *
      (∑ χ ∈ prim d, (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
        ‖vaughanTypeISum U U N χ‖)) ≤ 10 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := fun d hd ↦ by
    have hd2 : 2 ≤ d := by have := (mem_Ioc.mp hd).1; omega
    have : NeZero d := ⟨by omega⟩
    have hd_le_w10 : (d : ℝ) ≤ w ^ 10 := (Nat.cast_le.mpr (mem_Ioc.mp hd).2).trans hQ_w10
    have hsqrt_d : Real.sqrt d ≤ w ^ 5 := (Real.sqrt_le_sqrt hd_le_w10).trans_eq
      (by rw [show w ^ 10 = (w ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have hlogd_le : Real.log d ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (hd_le_w10.trans ((pow_le_pow_right₀ hw1 (by decide : 10 ≤ 20)).trans (by rw [hw20])))
    have hcard_prim : ((prim d).card : ℝ) ≤ d.totient := by
      have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d)) IsPrimitive
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d] at h1
      exact_mod_cast h1
    have hchi_bd : ∀ χ ∈ prim d,
        ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ +
          ‖vaughanTypeISum U U N χ‖ ≤ 10 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := fun χ hχ ↦ by
      have hprim : χ.IsPrimitive := (mem_filter.mp hχ).2
      have hχ_ne : χ ≠ 1 := fun h1 ↦ by
        have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
        rw [(DirichletCharacter.isPrimitive_def χ).mp hprim] at hc1; omega
      have hS1 : ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
          2 * w ^ 4 * Real.log x := by
        calc _ ≤ ∑ _n ∈ Icc 1 (min N U), Real.log x :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
                exact (mul_le_of_le_one_right vonMangoldt_nonneg
                  (DirichletCharacter.norm_le_one χ _)).trans (vonMangoldt_le_log.trans
                    ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
                      (Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans (min_le_left _ _)))).trans
                      hlogN_le)))
          _ ≤ 2 * w ^ 4 * Real.log x := by
              simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
              exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U))
                (by positivity)).trans (mul_le_mul_of_nonneg_right hU_le (by positivity))
      have h2U : 2 * ((U : ℝ) + U) ≤ 8 * w ^ 4 := by linarith only [hU_le]
      have hS2 : ‖vaughanTypeISum U U N χ‖ ≤ 8 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 :=
        (hprim.norm_vaughanTypeISum_le hχ_ne N U U).trans
          ((mul_le_mul (mul_le_mul h2U hlogN_le (Real.log_natCast_nonneg N) (by positivity))
            (mul_le_mul hsqrt_d hlogd_le (Real.log_natCast_nonneg d) (by positivity))
            (by positivity) (by positivity)).trans_eq (by ring))
      have h1L := mul_le_mul (one_le_pow₀ hw1 : 1 ≤ w ^ 5) hlog3 zero_le_one (by positivity)
      linarith only [hS1, hS2, mul_le_mul_of_nonneg_left h1L
        (by positivity : (0 : ℝ) ≤ 2 * w ^ 4 * Real.log x)]
    have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hns := Finset.sum_le_card_nsmul _ _ _ hchi_bd
    rw [nsmul_eq_mul] at hns
    exact (mul_le_mul_of_nonneg_left
      (hns.trans (mul_le_mul_of_nonneg_right hcard_prim (by positivity)))
      (inv_nonneg.mpr htot_pos.le)).trans_eq (inv_mul_cancel_left₀ htot_pos.ne' _)
  have hcard_Q : ((Ioc P₀ Q₀).card : ℝ) ≤ Q₀ :=
    Nat.cast_le.mpr ((Nat.card_Ioc P₀ Q₀).le.trans (Nat.sub_le _ _))
  have hns_d := Finset.sum_le_card_nsmul _ _ _ hper_d
  rw [nsmul_eq_mul] at hns_d
  calc _ ≤ (Q₀ : ℝ) * (10 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2) :=
        hns_d.trans (mul_le_mul_of_nonneg_right hcard_Q (by positivity))
    _ ≤ w ^ 10 * (10 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_right hQ_w10 (by positivity)
    _ = 10 * w ^ 19 * (Real.log x) ^ 2 := by ring
    _ ≤ 20 * w ^ 19 * (Real.log x) ^ 7 := by
        have hmul := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hlog3 (by decide : 2 ≤ 7)) (by positivity : (0 : ℝ) ≤ 10 * w ^ 19)
        linarith [hmul, show (0 : ℝ) ≤ w ^ 19 * (Real.log x) ^ 7 by positivity]

private lemma bilinear_piece_scale_le {P L_fac Core X : ℝ} (hP : P ≤ 288 * L_fac)
    (hL_nn : 0 ≤ L_fac) (hCore_nn : 0 ≤ Core) (hCore : Core ≤ 4 * X) {W : ℝ} (hW : 0 ≤ W) :
    64 * P * W * Core ≤ 73728 * X * (L_fac * W) :=
  (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hW)
    hCore hCore_nn (by positivity)).trans_eq (by ring)

/-- **Composite-conductor Vaughan character-sum bound**: for $x \ge 3$, $P_0 \ge 1$, and
$Q_0 \le \sqrt{x}$, the $\varphi(d)^{-1}$-weighted sum of $\|\psi(x, \chi)\|$ over primitive
characters modulo $d \in (P_0, Q_0]$ is bounded by
$2^{20} (x / P_0 + x^{19/20} + Q_0 \sqrt{x}) (\log x)^7$. -/
theorem sum_Ioc_primitive_psiTwist_le {x : ℝ} (hx : 3 ≤ x) {P₀ Q₀ : ℕ}
    (hP₀ : 1 ≤ P₀) (hQ₀ : (Q₀ : ℝ) ≤ Real.sqrt x) :
    (∑ d ∈ Finset.Ioc P₀ Q₀, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ‖Chebyshev.psiTwist χ x‖) ≤
      (2 ^ 20 : ℝ) * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) *
        (Real.log x) ^ 7 := by
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := by have : 3 ≤ N := Nat.le_floor hx; omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog3 : (1 : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  let w : ℝ := x ^ (1 / 20 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw20 : w ^ 20 = x := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw10 : w ^ 10 = Real.sqrt x := by
    rw [← show (w ^ 10) ^ 2 = x by rw [← pow_mul]; exact hw20, Real.sqrt_sq (by positivity)]
  have hw19 : w ^ 19 = x ^ (19 / 20 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  let U : ℕ := ⌊w ^ 4⌋₊ + 1
  have hU_le : (U : ℝ) ≤ 2 * w ^ 4 := by
    dsimp [U]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ w ^ 4), one_le_pow₀ hw1 (n := 4)]
  have hU1 : 1 ≤ U := Nat.succ_pos _
  let M_star : ℕ := max (U ^ 2) (N / U)
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hN1) hNx
  let prim (d : ℕ) := (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive
  have hshort_sum := sum_vaughanShort_composite_le N P₀ Q₀ U hw1 hw20 hP₀ (by rwa [hw10]) hU_le
    hlog3 hlogN_le
  let termA {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
    ∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod d)
  let termC {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
    ∑ b ∈ Ioc U (min N (U ^ 2)), (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod d) *
      ∑ m ∈ Icc 1 (N / b), χ (m : ZMod d)
  let termD {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
    ∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
      (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod d)
  have hIoc_eq : Ioc 0 N = Icc 1 N := by ext n; simp [mem_Ioc, mem_Icc]; omega
  have hvaughan_pt : ∀ d ∈ Ioc P₀ Q₀, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖psiTwist χ x‖ ≤
      (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, (‖termA χ‖ + ‖vaughanTypeISum U U N χ‖) +
      (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖termC χ‖ +
      (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖termD χ‖ := fun d _ ↦ by
    have hsum_chi : (∑ χ ∈ prim d, ‖psiTwist χ x‖) ≤
        (∑ χ ∈ prim d, (‖termA χ‖ + ‖vaughanTypeISum U U N χ‖)) +
        (∑ χ ∈ prim d, ‖termC χ‖) + (∑ χ ∈ prim d, ‖termD χ‖) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      rw [psiTwist_def, hIoc_eq, vonMangoldt_sum_eq_vaughan U U N χ, show U * U = U ^ 2 by ring]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hsum_chi (by positivity : 0 ≤ (d.totient : ℝ)⁻¹)]
  let X₀ : ℝ := x / P₀ + w ^ 19 + (Q₀ : ℝ) * Real.sqrt x
  have hfac1 : 0 ≤ X₀ := by dsimp [X₀]; positivity
  have hlog_prod4 := nat_log_vaughan_prod_le hx hQ₀
  have hsqrt_NM : Real.sqrt ((N : ℝ) * M_star) ≤ 2 * w ^ 19 := by
    rw [hw19]; exact sqrt_mul_vaughanMax_le hx
  have hcore_le :
      (N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N ≤ 4 * X₀ := by
    have h1 : (N : ℝ) / P₀ ≤ x / P₀ := div_le_div_of_nonneg_right hNx (Nat.cast_nonneg P₀)
    have h3 : (Q₀ : ℝ) * Real.sqrt N ≤ (Q₀ : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNx) (Nat.cast_nonneg Q₀)
    dsimp [X₀]
    linarith [h1, h3, hsqrt_NM, show 0 ≤ x / P₀ by positivity,
      show 0 ≤ (Q₀ : ℝ) * Real.sqrt x by positivity]
  have hS3_final : (∑ d ∈ Ioc P₀ Q₀, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖termC χ‖) ≤
      73728 * X₀ * (Real.log x) ^ 7 := by
    refine (sum_vaughanLongTypeI_composite_le (P₀ := P₀) (Q₀ := Q₀) hP₀ hU1
      (by positivity : 0 ≤ Real.log x) hlogN_le).trans ?_
    rw [mul_assoc (64 : ℝ)]
    refine (bilinear_piece_scale_le hlog_prod4 (by positivity) (by positivity) hcore_le
      (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (Real.log x) ^ 4 * Real.log x = (Real.log x) ^ 5 by ring]
    exact pow_le_pow_right₀ hlog3 (by decide)
  have hS4_final : (∑ d ∈ Ioc P₀ Q₀, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖termD χ‖) ≤
      663552 * X₀ * (Real.log x) ^ 7 := by
    refine (sum_vaughanLongTypeII_composite_le (P₀ := P₀) (Q₀ := Q₀) hP₀ hU1 hN1 hlog3
      hlogN_le).trans ?_
    rw [mul_assoc (64 : ℝ)]
    exact (bilinear_piece_scale_le hlog_prod4 (by positivity) (by positivity) hcore_le
      (by positivity)).trans_eq (by ring)
  have hsum_all := Finset.sum_le_sum hvaughan_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have htot := hsum_all.trans (add_le_add (add_le_add hshort_sum hS3_final) hS4_final)
  rw [← hw19]
  have hw_le : w ^ 19 ≤ X₀ := by
    dsimp [X₀]
    linarith [show 0 ≤ x / P₀ by positivity, show 0 ≤ (Q₀ : ℝ) * Real.sqrt x by positivity]
  have h12 : 20 * w ^ 19 * (Real.log x) ^ 7 ≤ 20 * X₀ * (Real.log x) ^ 7 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (by norm_num)) (by positivity)
  exact htot.trans ((by linarith only [h12] :
    20 * w ^ 19 * (Real.log x) ^ 7 + 73728 * X₀ * (Real.log x) ^ 7 +
      663552 * X₀ * (Real.log x) ^ 7 ≤ (20 + 73728 + 663552) * X₀ * (Real.log x) ^ 7).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (20 + 73728 + 663552 : ℝ) ≤ 2 ^ 20) hfac1)
      (by positivity)))

/-! ### Conductor-factorization reduction of `Chebyshev.maxPsiModError` -/

private lemma psiTwist_one_eq_psi {d : ℕ} (hd : d = 1) (x : ℝ) :
    psiTwist (1 : DirichletCharacter ℂ d) x = (Chebyshev.psi x : ℂ) := by
  subst hd; exact psiTwist_modOne x

/-- **Conductor-factorization upper bound for `Chebyshev.maxPsiModError`**: for $x \ge 2$ and any
modulus $q \ge 1$, reducing every Dirichlet character modulo $q$ to its primitive inducing
character modulo $d = \mathrm{cond}(\chi) \mid q$ yields
$E_\psi(x; q) \le 2 (\log q)(\log x) + \varphi(q)^{-1} \sum_{d \mid q,\, d \ne 1}
\sum_{\chi \bmod d}^* \|\psi(x, \chi)\|$. -/
theorem maxPsiModError_le_sum_divisors_primitive {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    Chebyshev.maxPsiModError x q ≤
      2 * Real.log q * Real.log x +
        (q.totient : ℝ)⁻¹ *
          ∑ d ∈ q.divisors.erase 1,
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ‖Chebyshev.psiTwist χ x‖ := by
  classical
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_c_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogq_nn : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  let S := (q.divisors.erase 1).sigma fun d ↦
    (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive
  refine maxPsiModError_le (add_nonneg (by positivity) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))) fun a ha ↦ ?_
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
  have horth : (psiIntMod x q a : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * psiTwist χ x := by
    rw [psiIntMod_eq_psiMod, Int.cast_natCast, psiMod_eq_inv_totient_mul_sum_psiTwist ha_unit x]
  have hsplit_prim : (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * psiTwist χ x) =
      (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * (psiTwist χ x - psiTwist χ.primitiveCharacter x)) +
      (Chebyshev.psi x : ℂ) +
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x) := by
    have h1 : (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * psiTwist χ x) =
        (∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) * (psiTwist χ x - psiTwist χ.primitiveCharacter x)) +
        (∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x) =
        (Chebyshev.psi x : ℂ) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x := by
      rw [← add_sum_erase univ _ (mem_univ (1 : DirichletCharacter ℂ q)),
        MulChar.one_apply ha_unit, star_one, one_mul, DirichletCharacter.primitiveCharacter_one,
        psiTwist_one_eq_psi DirichletCharacter.conductor_one x]
    rw [h1, h2, ← add_assoc]
  have hdiff_c : ((psiIntMod x q a - Chebyshev.psi x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) * (psiTwist χ x - psiTwist χ.primitiveCharacter x)) +
      (q.totient : ℂ)⁻¹ *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, horth, hsplit_prim]
    field_simp [htot_c_ne]; ring
  have hnorm := congr_arg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  rw [hnorm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    have hsum_err : ‖∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * (psiTwist χ x - psiTwist χ.primitiveCharacter x)‖ ≤
        (q.totient : ℝ) * (2 * Real.log q * Real.log x) := by
      calc ‖∑ χ : DirichletCharacter ℂ q,
            star (χ (a : ZMod q)) * (psiTwist χ x - psiTwist χ.primitiveCharacter x)‖
          ≤ ∑ _χ : DirichletCharacter ℂ q, (2 * Real.log q * Real.log x) :=
            (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ by
              rw [norm_mul, norm_star]
              exact (mul_le_of_le_one_left (norm_nonneg _)
                (DirichletCharacter.norm_le_one χ _)).trans
                (norm_psiTwist_sub_primitiveCharacter_le χ hx))
        _ = (q.totient : ℝ) * (2 * Real.log q * Real.log x) := by simp [hcard]
    exact (mul_le_mul_of_nonneg_left hsum_err (inv_nonneg.mpr htot_pos.le)).trans_eq
      (inv_mul_cancel_left₀ htot_pos.ne' _)
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr htot_pos.le)
    let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
      fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
    let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
      fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
    have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
      simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
        DirichletCharacter.changeLevel_primitiveCharacter]
    have hmap_sub : ((univ : Finset (DirichletCharacter ℂ q)).erase 1).image Φ ⊆ S := by
      rintro p hp
      obtain ⟨χ, hχ_mem, rfl⟩ := mem_image.mp hp
      have hcond_ne1 : χ.conductor ≠ 1 :=
        mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp hχ_mem).1
      exact mem_sigma.mpr ⟨mem_erase.mpr ⟨hcond_ne1,
        Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩,
        mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
    calc ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
            star (χ (a : ZMod q)) * psiTwist χ.primitiveCharacter x‖
        ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖psiTwist χ.primitiveCharacter x‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_star]
            exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _))
      _ = ∑ p ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).image Φ,
            ‖psiTwist p.2 x‖ :=
          (sum_image (f := fun p : Σ d : ℕ, DirichletCharacter ℂ d ↦ ‖psiTwist p.2 x‖)
            fun _ _ _ _ h ↦ hlift.injective h).symm
      _ ≤ ∑ p ∈ S, ‖psiTwist p.2 x‖ :=
          sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ d ∈ q.divisors.erase 1,
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
              ‖psiTwist χ x‖ := by rw [sum_sigma']

/-- For every integer $Q \ge 1$ and every nonnegative sequence $f : \mathbb{N} \to \mathbb{R}$,
reindexing nontrivial divisors $d \mid q$ across $1 \le q \le Q$ via Euler-totient
supermultiplicativity and Landau's reciprocal-totient bound yields
$\sum_{q=1}^Q \varphi(q)^{-1} \sum_{d \mid q,\, d \ne 1} f(d) \le
4 (1 + \log Q) \sum_{d=2}^Q \varphi(d)^{-1} f(d)$. -/
theorem sum_Icc_inv_totient_sum_divisors_erase_one_le {Q : ℕ} (hQ : 1 ≤ Q)
    {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d) ≤
      4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d := by
  classical
  let LHS_set := (Icc 1 Q).sigma fun q ↦ q.divisors.erase 1
  let RHS_set := (Icc 2 Q).sigma fun d ↦ Icc 1 (Q / d)
  let φ_div : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.2, p.1 / p.2⟩
  have hmaps : ∀ p ∈ LHS_set, φ_div p ∈ RHS_set := fun p hp ↦ by
    rcases mem_sigma.mp hp with ⟨hqI, hd_mem⟩
    rcases mem_Icc.mp hqI with ⟨hq1, hqQ⟩
    rcases mem_erase.mp hd_mem with ⟨hd_ne1, hd_div⟩
    have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 0 < p.2 := Nat.pos_of_mem_divisors hd_div
    have hd_le_q : p.2 ≤ p.1 := Nat.le_of_dvd hq1 hdvd
    simp only [RHS_set, φ_div, mem_sigma, mem_Icc]
    exact ⟨⟨by omega, hd_le_q.trans hqQ⟩,
      ⟨Nat.div_pos hd_le_q hd_pos, Nat.div_le_div_right hqQ⟩⟩
  have hinj : Set.InjOn φ_div (LHS_set : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ heq
    have hd1 : d₁ ∣ q₁ := Nat.dvd_of_mem_divisors (mem_erase.mp (mem_sigma.mp hp₁).2).2
    have hd2 : d₂ ∣ q₂ := Nat.dvd_of_mem_divisors (mem_erase.mp (mem_sigma.mp hp₂).2).2
    have h2 : d₁ = d₂ := congrArg Sigma.fst heq
    subst h2
    have hq_eq : q₁ / d₁ = q₂ / d₁ := eq_of_heq (Sigma.ext_iff.mp heq).2
    have h1 : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hd1, hq_eq, Nat.mul_div_cancel' hd2]
    subst h1; rfl
  have hpt_eq : ∀ p ∈ LHS_set, (p.1.totient : ℝ)⁻¹ * f p.2 =
      (((φ_div p).1 * (φ_div p).2).totient : ℝ)⁻¹ * f (φ_div p).1 := fun p hp ↦ by
    dsimp [φ_div]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_erase.mp (mem_sigma.mp hp).2).2)]
  calc (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d)
      = ∑ r ∈ LHS_set.image φ_div, (((r.1 * r.2).totient : ℝ)⁻¹ * f r.1) := by
        simp_rw [mul_sum]; rw [sum_sigma', sum_congr rfl hpt_eq, sum_image hinj]
    _ ≤ ∑ r ∈ RHS_set, (((r.1 * r.2).totient : ℝ)⁻¹ * f r.1) :=
        sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hr; exact hmaps p hp)
          fun r _ _ ↦ mul_nonneg (by positivity) (hf r.1)
    _ = ∑ d ∈ Icc 2 Q, ∑ m ∈ Icc 1 (Q / d), (((d * m).totient : ℝ)⁻¹ * f d) := by
        rw [sum_sigma']
    _ ≤ ∑ d ∈ Icc 2 Q, ((d.totient : ℝ)⁻¹ * f d) * (4 * (1 + Real.log (Q : ℝ))) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
        have hstep : ∀ m ∈ Icc 1 (Q / d),
            ((d * m).totient : ℝ)⁻¹ * f d ≤ ((d.totient : ℝ)⁻¹ * f d) * (1 / (m.totient : ℝ)) :=
          fun m hm ↦ by
            have hd_tot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
            have hm_tot : (0 : ℝ) < m.totient :=
              Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hm).1)
            have hinv : ((d * m).totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
              rw [← mul_inv]
              exact inv_anti₀ (mul_pos hd_tot hm_tot) (by exact_mod_cast Nat.totient_mul_le d m)
            exact (mul_le_mul_of_nonneg_right hinv (hf d)).trans_eq (by rw [one_div]; ring)
        refine ((sum_le_sum hstep).trans_eq (mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hf d)))
        rw [← Nat.reciprocalTotientSum_def]
        exact (Nat.reciprocalTotientSum_mono (Nat.div_le_self Q d)).trans
          (Nat.reciprocalTotientSum_le hQ)
    _ = 4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Icc 2 Q, (d.totient : ℝ)⁻¹ * f d := by
        rw [← sum_mul, mul_comm]

/-! ### Unconditional composite-modulus Bombieri–Vinogradov theorems -/

private lemma exists_rpow_log_mul_exp_neg_sqrt_le {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      (Real.log x) ^ R * Real.exp (-c * Real.sqrt (Real.log x)) ≤ K := by
  let k : ℕ := ⌈2 * max R 0⌉₊
  have hk_ge : 2 * R ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left R 0) zero_le_two).trans (Nat.le_ceil _)
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun x hx ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hrpow_le : (Real.log x) ^ R ≤ (Real.sqrt (Real.log x)) ^ k := by
    rw [show (Real.log x) ^ R = (Real.sqrt (Real.log x)) ^ (2 * R) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; ring_nf, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr hlog1) hk_ge
  have hexp := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x)) (by positivity) k
  rw [mul_pow] at hexp
  have hpow_le : (Real.sqrt (Real.log x)) ^ k ≤
      ((k.factorial : ℝ) / c ^ k) * Real.exp (c * Real.sqrt (Real.log x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc k), mul_comm]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right (hrpow_le.trans hpow_le) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; simp)

private lemma large_conductor_balance_le {A x : ℝ} (hx : 3 ≤ x) {P₀ Q : ℕ}
    (hP₀_eq : P₀ = max 1 ⌊(Real.log x) ^ (A + 9)⌋₊)
    (hQ_le : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (A + 9)) :
    (x / P₀ + x ^ (19 / 20 : ℝ) + (Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 8 ≤
      (3 + (20 : ℝ) ^ (⌈A + 8⌉₊ + 1) * ((⌈A + 8⌉₊ + 1).factorial : ℝ)) * x / (Real.log x) ^ A := by
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := by linarith
  let B₀ : ℝ := A + 9
  let m : ℕ := ⌈A + 8⌉₊ + 1
  have hm_ge : A + 8 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil (A + 8)]
  let C_mid : ℝ := (20 : ℝ) ^ m * (m.factorial : ℝ)
  have hP₀_1 : 1 ≤ P₀ := hP₀_eq ▸ le_max_left _ _
  have hP₀_ge : (Real.log x) ^ B₀ / 2 ≤ (P₀ : ℝ) := by
    have hfl_le : (⌊(Real.log x) ^ B₀⌋₊ : ℝ) ≤ P₀ := hP₀_eq ▸ Nat.cast_le.mpr (le_max_right _ _)
    linarith [Nat.lt_floor_add_one ((Real.log x) ^ B₀), hfl_le,
      show (1 : ℝ) ≤ P₀ from Nat.one_le_cast.mpr hP₀_1]
  have hB_split9 : (Real.log x) ^ B₀ = (Real.log x) ^ (A + 1) * (Real.log x) ^ 8 := by
    dsimp [B₀]; rw [show A + 9 = (A + 1) + 8 by ring, Real.rpow_add hlog_pos]; norm_cast
  have hlogA_le_A1 : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 1) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have ht1 : x / (P₀ : ℝ) * (Real.log x) ^ 8 ≤ 2 * x / (Real.log x) ^ A := by
    have hdiv : x / (P₀ : ℝ) ≤ 2 * x / (Real.log x) ^ B₀ :=
      (div_le_div_iff₀ (Nat.cast_pos.mpr hP₀_1)
        (Real.rpow_pos_of_pos hlog_pos B₀)).mpr (by nlinarith)
    calc x / (P₀ : ℝ) * (Real.log x) ^ 8
        ≤ (2 * x / (Real.log x) ^ B₀) * (Real.log x) ^ 8 :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 2 * x / (Real.log x) ^ (A + 1) := by rw [hB_split9]; field_simp
      _ ≤ 2 * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos A) hlogA_le_A1
  have ht2 : x ^ (19 / 20 : ℝ) * (Real.log x) ^ 8 ≤ C_mid * x / (Real.log x) ^ A := by
    have hB8_split : (Real.log x) ^ (A + 8) = (Real.log x) ^ A * (Real.log x) ^ 8 := by
      rw [Real.rpow_add hlog_pos]; norm_cast
    have hpow_le : (Real.log x) ^ (A + 8) ≤ (Real.log x) ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
    have hexp : ((Real.log x / 20) ^ m) / (m.factorial : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log x / 20) (by positivity) m
      rwa [show Real.exp (Real.log x / 20) = x ^ (1 / 20 : ℝ) by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring] at h1
    have hlog_m : (Real.log x) ^ m ≤ C_mid * x ^ (1 / 20 : ℝ) := by
      rw [div_pow] at hexp
      have h2 := (div_le_iff₀ (by positivity)).mp
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp)
      linarith [show x ^ (1 / 20 : ℝ) * (m.factorial : ℝ) * (20 : ℝ) ^ m =
        C_mid * x ^ (1 / 20 : ℝ) by dsimp [C_mid]; ring]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    calc x ^ (19 / 20 : ℝ) * (Real.log x) ^ 8 * (Real.log x) ^ A
        = x ^ (19 / 20 : ℝ) * (Real.log x) ^ (A + 8) := by rw [hB8_split]; ring
      _ ≤ x ^ (19 / 20 : ℝ) * (C_mid * x ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hlog_m) (by positivity)
      _ = C_mid * x := by rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
  have ht3 : (Q : ℝ) * Real.sqrt x * (Real.log x) ^ 8 ≤ x / (Real.log x) ^ A := by
    calc (Q : ℝ) * Real.sqrt x * (Real.log x) ^ 8
        ≤ (Real.sqrt x / (Real.log x) ^ B₀) * Real.sqrt x * (Real.log x) ^ 8 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQ_le (Real.sqrt_nonneg x)) (by positivity)
      _ = x / (Real.log x) ^ (A + 1) := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx_pos.le, hB_split9]; field_simp
      _ ≤ x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlog_pos A) hlogA_le_A1
  calc (x / P₀ + x ^ (19 / 20 : ℝ) + (Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 8
      = x / P₀ * (Real.log x) ^ 8 + x ^ (19 / 20 : ℝ) * (Real.log x) ^ 8 +
          (Q : ℝ) * Real.sqrt x * (Real.log x) ^ 8 := by ring
    _ ≤ 2 * x / (Real.log x) ^ A + C_mid * x / (Real.log x) ^ A + x / (Real.log x) ^ A :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (3 + C_mid) * x / (Real.log x) ^ A := by ring

private lemma small_conductor_siegelWalfisz_le {A B₀ C_sw c_sw K_sw x : ℝ}
    (hx : 3 ≤ x) (hC_sw : 0 < C_sw)
    (hSW : ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (Real.log x) ^ B₀ →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
        ‖psiTwist χ x‖ ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (hK_sw : (Real.log x) ^ (A + B₀ + 1) * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤ K_sw)
    {P₀ : ℕ} (hP₀_le : (P₀ : ℝ) ≤ (Real.log x) ^ B₀) :
    8 * Real.log x *
      (∑ d ∈ Icc 2 P₀, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ x‖) ≤
      (8 * C_sw * K_sw) * x / (Real.log x) ^ A := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hper_d : ∀ d ∈ Icc 2 P₀,
      (d.totient : ℝ)⁻¹ *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ x‖) ≤
        C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) := fun d hd ↦ by
    rcases mem_Icc.mp hd with ⟨hd2, hdP₀⟩
    have : NeZero d := ⟨by omega⟩
    have hd_rpow : (d : ℝ) ≤ (Real.log x) ^ B₀ := (Nat.cast_le.mpr hdP₀).trans hP₀_le
    have hchi : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖psiTwist χ x‖ ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) := fun χ hχ ↦ by
      have hprim : χ.IsPrimitive := (mem_filter.mp hχ).2
      have hχ_ne : χ ≠ 1 := fun h1 ↦ by
        have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
        rw [(DirichletCharacter.isPrimitive_def χ).mp hprim] at hc1; omega
      exact hSW d hd_rpow χ hχ_ne
    have hcard : (((univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive).card : ℝ) ≤
        d.totient := by
      have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d)) IsPrimitive
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d] at h1
      exact_mod_cast h1
    have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hns := sum_le_card_nsmul _ _ _ hchi
    rw [nsmul_eq_mul] at hns
    exact (mul_le_mul_of_nonneg_left
      (hns.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
      (inv_nonneg.mpr htot_pos.le)).trans_eq (inv_mul_cancel_left₀ htot_pos.ne' _)
  have hcard_P₀ : ((Icc 2 P₀).card : ℝ) ≤ (Real.log x) ^ B₀ :=
    (Nat.cast_le.mpr (by simp only [Nat.card_Icc]; omega : (Icc 2 P₀).card ≤ P₀)).trans hP₀_le
  have hns_P := sum_le_card_nsmul _ _ _ hper_d
  rw [nsmul_eq_mul] at hns_P
  have hsum_P := hns_P.trans (mul_le_mul_of_nonneg_right hcard_P₀ (by positivity))
  have hpow_eq : (Real.log x) ^ (A + B₀ + 1) =
      Real.log x * (Real.log x) ^ B₀ * (Real.log x) ^ A := by
    rw [show A + B₀ + 1 = (1 + B₀) + A by ring, Real.rpow_add hlog_pos, Real.rpow_add hlog_pos,
      Real.rpow_one]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
  calc 8 * Real.log x * (∑ d ∈ Icc 2 P₀, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ x‖) *
          (Real.log x) ^ A
      ≤ 8 * Real.log x *
          ((Real.log x) ^ B₀ * (C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))) *
          (Real.log x) ^ A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_P (by positivity))
          (by positivity)
    _ = 8 * C_sw * x *
          ((Real.log x) ^ (A + B₀ + 1) * Real.exp (-c_sw * Real.sqrt (Real.log x))) := by
        rw [hpow_eq]; ring
    _ ≤ 8 * C_sw * K_sw * x :=
        (mul_le_mul_of_nonneg_left hK_sw (by positivity)).trans_eq (by ring)

/-- **Unconditional composite-modulus Bombieri–Vinogradov theorem for `Chebyshev.maxPsiModError`**:
for every $A > 0$, there exist $B > 0$ and $C > 0$ such that for all $x \ge 3$ and all
$Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^Q E_\psi(x; q) \le C x / (\log x)^A$. -/
theorem exists_sum_Icc_maxPsiModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        (∑ q ∈ Finset.Icc 1 Q, Chebyshev.maxPsiModError x q) ≤ C * x / (Real.log x) ^ A := by
  let B₀ : ℝ := A + 9
  have hB₀_pos : 0 < B₀ := by positivity
  obtain ⟨C_sw, c_sw, hC_sw_pos, hc_sw_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound B₀ hB₀_pos
  obtain ⟨K_sw, hK_sw_pos, hK_sw⟩ :=
    exists_rpow_log_mul_exp_neg_sqrt_le hc_sw_pos (A + B₀ + 1)
  let C_mid : ℝ := (20 : ℝ) ^ (⌈A + 8⌉₊ + 1) * ((⌈A + 8⌉₊ + 1).factorial : ℝ)
  have hC_mid_pos : 0 < C_mid := by dsimp [C_mid]; positivity
  let C_tot : ℝ := 2 + 8 * C_sw * K_sw + 8 * (2 ^ 20 : ℝ) * (3 + C_mid)
  refine ⟨B₀, hB₀_pos, ⟨C_tot, by positivity, fun x hx Q hQ_le ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := by linarith
  rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
  · simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]; positivity
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B₀ := Real.one_le_rpow hlog1 hB₀_pos.le
  have hQ_sqrt : (Q : ℝ) ≤ Real.sqrt x :=
    hQ_le.trans (div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
  have hsqrt_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith [hx]⟩
  have hQ_x : (Q : ℝ) ≤ x := hQ_sqrt.trans hsqrt_le_x
  let f (d : ℕ) : ℝ :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ x‖
  have hf_nn : ∀ d, 0 ≤ f d := fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hstep1 : (∑ q ∈ Icc 1 Q, maxPsiModError x q) ≤
      (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) +
      8 * Real.log x * ∑ d ∈ Icc 2 Q, (d.totient : ℝ)⁻¹ * f d := by
    calc (∑ q ∈ Icc 1 Q, maxPsiModError x q)
        ≤ (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) +
            ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d := by
          rw [← sum_add_distrib]
          exact sum_le_sum fun q hq ↦
            maxPsiModError_le_sum_divisors_primitive (by linarith) (mem_Icc.mp hq).1
      _ ≤ (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) +
            8 * Real.log x * ∑ d ∈ Icc 2 Q, (d.totient : ℝ)⁻¹ * f d := by
          refine add_le_add le_rfl ((sum_Icc_inv_totient_sum_divisors_erase_one_le hQ_pos
            hf_nn).trans (mul_le_mul_of_nonneg_right ?_
            (sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (hf_nn d))))
          linarith [Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_x]
  have hterm_log : (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) ≤ 2 * x / (Real.log x) ^ A := by
    have hsum_q : (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) ≤
        (Q : ℝ) * (2 * (Real.log x) ^ 2) :=
      (sum_le_sum (g := fun _ ↦ 2 * (Real.log x) ^ 2) fun q hq ↦ by
        have hq_log : Real.log q ≤ Real.log x :=
          Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hq).1)
            ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ_x)
        nlinarith).trans_eq (by simp)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    calc (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) * (Real.log x) ^ A
        ≤ 2 * (Q : ℝ) * (Real.log x) ^ (A + 2) :=
          (mul_le_mul_of_nonneg_right hsum_q (by positivity)).trans_eq
            (by rw [Real.rpow_add hlog_pos, Real.rpow_two]; ring)
      _ ≤ 2 * (Q : ℝ) * (Real.log x) ^ B₀ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp [B₀]; linarith)) (by positivity)
      _ ≤ 2 * Real.sqrt x := by
          have := (le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B₀)).mp hQ_le; linarith
      _ ≤ 2 * x := by linarith
  let P₀ : ℕ := max 1 ⌊(Real.log x) ^ B₀⌋₊
  have hP₀_1 : 1 ≤ P₀ := le_max_left _ _
  have hP₀_le_rpow : (P₀ : ℝ) ≤ (Real.log x) ^ B₀ := by
    rw [show P₀ = ⌊(Real.log x) ^ B₀⌋₊ from max_eq_right (Nat.floor_pos.mpr hlogB_ge1)]
    exact Nat.floor_le (by positivity)
  have hsplit_d : (∑ d ∈ Icc 2 Q, (d.totient : ℝ)⁻¹ * f d) ≤
      (∑ d ∈ Icc 2 P₀, (d.totient : ℝ)⁻¹ * f d) +
      (∑ d ∈ Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) := by
    have hsub : Icc 2 Q ⊆ Icc 2 P₀ ∪ Ioc P₀ Q := fun d hd ↦ by
      simp only [mem_Icc, mem_union, mem_Ioc] at hd ⊢; omega
    exact (sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
      mul_nonneg (by positivity) (hf_nn d)).trans_eq
      (sum_union (disjoint_left.mpr fun d h1 h2 ↦ by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega))
  have hSW_part : 8 * Real.log x * (∑ d ∈ Icc 2 P₀, (d.totient : ℝ)⁻¹ * f d) ≤
      (8 * C_sw * K_sw) * x / (Real.log x) ^ A :=
    small_conductor_siegelWalfisz_le hx hC_sw_pos (fun d _ ↦ hSW x hx d) (hK_sw x hx) hP₀_le_rpow
  have hLS_part : 8 * Real.log x * (∑ d ∈ Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) ≤
      (8 * (2 ^ 20 : ℝ) * (3 + C_mid)) * x / (Real.log x) ^ A := by
    have hbv := sum_Ioc_primitive_psiTwist_le hx hP₀_1 hQ_sqrt
    calc 8 * Real.log x * (∑ d ∈ Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d)
        ≤ 8 * (2 ^ 20 : ℝ) *
            ((x / P₀ + x ^ (19 / 20 : ℝ) + (Q : ℝ) * Real.sqrt x) * (Real.log x) ^ 8) :=
          (mul_le_mul_of_nonneg_left hbv (by positivity)).trans_eq (by ring)
      _ ≤ 8 * (2 ^ 20 : ℝ) * ((3 + C_mid) * x / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left (large_conductor_balance_le hx rfl hQ_le) (by positivity)
      _ = (8 * (2 ^ 20 : ℝ) * (3 + C_mid)) * x / (Real.log x) ^ A := by ring
  calc (∑ q ∈ Icc 1 Q, maxPsiModError x q)
      ≤ (∑ q ∈ Icc 1 Q, 2 * Real.log q * Real.log x) +
          8 * Real.log x * (∑ d ∈ Icc 2 P₀, (d.totient : ℝ)⁻¹ * f d) +
          8 * Real.log x * (∑ d ∈ Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) :=
        (hstep1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsplit_d
          (by positivity)))).trans_eq (by ring)
    _ ≤ 2 * x / (Real.log x) ^ A + (8 * C_sw * K_sw) * x / (Real.log x) ^ A +
          (8 * (2 ^ 20 : ℝ) * (3 + C_mid)) * x / (Real.log x) ^ A :=
        add_le_add (add_le_add hterm_log hSW_part) hLS_part
    _ = C_tot * x / (Real.log x) ^ A := by dsimp [C_tot]; ring

/-- **Unconditional composite-modulus Bombieri–Vinogradov theorem for
`Chebyshev.maxThetaModError`**: for every $A > 0$, there exist $B > 0$ and $C > 0$ such that for
all $x \ge 3$ and all $Q \le \sqrt{x} / (\log x)^B$,
$\sum_{q=1}^Q E_\vartheta(x; q) \le C x / (\log x)^A$. -/
theorem exists_sum_Icc_maxThetaModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        (∑ q ∈ Finset.Icc 1 Q, Chebyshev.maxThetaModError x q) ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨B₁, hB₁_pos, C₁, hC₁_pos, hpsi⟩ := exists_sum_Icc_maxPsiModError_le A hA
  let B : ℝ := max B₁ (A + 1)
  refine ⟨B, lt_max_of_lt_left hB₁_pos, ⟨C₁ + 4, by positivity, fun x hx Q hQ_le ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := by linarith
  have hQ_B₁ : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B₁ :=
    hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
      (Real.rpow_pos_of_pos hlog_pos B₁) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)))
  have hQ_A1 : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (A + 1) :=
    hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
      (Real.rpow_pos_of_pos hlog_pos (A + 1))
      (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)))
  have htail : (Q : ℝ) * (4 * Real.sqrt x * Real.log x) ≤ 4 * x / (Real.log x) ^ A :=
    (mul_le_mul_of_nonneg_right hQ_A1 (by positivity)).trans_eq (by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp; nlinarith)
  calc (∑ q ∈ Icc 1 Q, maxThetaModError x q)
      ≤ ∑ q ∈ Icc 1 Q, (maxPsiModError x q + 4 * Real.sqrt x * Real.log x) :=
        sum_le_sum fun q hq ↦
          maxThetaModError_le_maxPsiModError_add (by linarith) (mem_Icc.mp hq).1
    _ = (∑ q ∈ Icc 1 Q, maxPsiModError x q) + (Q : ℝ) * (4 * Real.sqrt x * Real.log x) := by
        simp [sum_add_distrib]
    _ ≤ C₁ * x / (Real.log x) ^ A + 4 * x / (Real.log x) ^ A :=
        add_le_add (hpsi x hx Q hQ_B₁) htail
    _ = (C₁ + 4) * x / (Real.log x) ^ A := by ring

/-! ### Concrete composite-modulus non-vacuity and level-of-distribution sharpness -/

/-- Concrete composite-modulus non-vacuity witness: at threshold $x = 3$ and composite modulus
$q = 4$, $4$ is not prime while `Chebyshev.maxPsiModError 3 4` is strictly positive. -/
theorem maxPsiModError_three_four_pos :
    ¬ Nat.Prime 4 ∧ 0 < Chebyshev.maxPsiModError 3 4 := by
  refine ⟨by decide, ?_⟩
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have h1_zero : psiIntMod 3 4 1 = 0 := by
    rw [psiIntMod_def, hfl]
    have hfilt : (Ioc 0 3).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD ((4 : ℕ) : ℤ)]) = {1} := by
      decide
    rw [hfilt]; simp
  have hpsi_pos : 0 < Chebyshev.psi 3 := by
    rw [Chebyshev.psi_eq_sum_Icc, hfl]
    refine lt_of_lt_of_le (b := vonMangoldt 2) ?_
      (single_le_sum (f := fun n : ℕ ↦ vonMangoldt n) (fun _ _ ↦ vonMangoldt_nonneg)
        (by decide : (2 : ℕ) ∈ Icc 0 3))
    rw [vonMangoldt_apply_prime Nat.prime_two]; exact Real.log_pos one_lt_two
  have hle := abs_psiIntMod_sub_le_maxPsiModError 3 (by decide : 1 ≤ 4) isCoprime_one_left
  rw [h1_zero, zero_sub, abs_neg, abs_of_pos (div_pos hpsi_pos (by norm_num))] at hle
  exact lt_of_lt_of_le (div_pos hpsi_pos (by norm_num)) hle

/-- Hypothesis sharpness of the level-of-distribution bound $Q \le \sqrt{x} / (\log x)^B$: at
$x = 3$, for every $A, C \in \mathbb{R}$, omitting the upper bound on $Q$ allows
$\sum_{q=1}^Q E_\psi(3; q)$ to strictly exceed $C \cdot 3 / (\log 3)^A$. -/
theorem exists_gt_sum_Icc_maxPsiModError_of_unbounded_level (A C : ℝ) :
    ∃ Q : ℕ, C * 3 / (Real.log 3) ^ A < ∑ q ∈ Finset.Icc 1 Q, Chebyshev.maxPsiModError 3 q := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hlog3_1 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hpsi3_le : Chebyshev.psi 3 ≤ 3 * Real.log 3 := by
    rw [Chebyshev.psi_eq_sum_Icc, hfl, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le 3),
      ArithmeticFunction.map_zero, zero_add]
    exact (sum_le_sum (g := fun _ ↦ Real.log 3) fun n hn ↦
      vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hn).1)
        (Nat.cast_le.mpr (mem_Ioc.mp hn).2))).trans_eq (by simp)
  have hpow_lb : ∀ m : ℕ, 4 ≤ m → (1 / 2 : ℝ) ≤ maxPsiModError 3 (2 ^ m) := fun m hm ↦ by
    have hq16 : 16 ≤ 2 ^ m := Nat.pow_le_pow_right Nat.two_pos hm
    have hcop : IsCoprime (3 : ℤ) ((2 ^ m : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact IsCoprime.pow_right ⟨-1, 2, by norm_num⟩
    have hmod_eq : psiIntMod 3 (2 ^ m) 3 = Real.log 3 := by
      rw [psiIntMod_def, hfl]
      have hfilt : (Ioc 0 3).filter (fun n : ℕ ↦ (n : ℤ) ≡ 3 [ZMOD (2 ^ m : ℕ)]) = {3} := by
        ext n; simp only [mem_filter, mem_Ioc, mem_singleton, Int.modEq_iff_dvd]
        constructor
        · rintro ⟨⟨_, _⟩, k, hk⟩
          have : (16 : ℤ) ≤ (2 ^ m : ℕ) := by exact_mod_cast hq16
          have hk0 : k = 0 := by nlinarith
          rw [hk0, mul_zero] at hk; omega
        · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, 0, by simp⟩
      rw [hfilt, sum_singleton, vonMangoldt_apply_prime Nat.prime_three, Nat.cast_ofNat]
    have htot_ge : (8 : ℝ) ≤ (2 ^ m).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      exact_mod_cast (by simpa using Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ m - 1) :
        8 ≤ 2 ^ (m - 1) * (2 - 1))
    have hdiv_le : Chebyshev.psi 3 / (2 ^ m).totient ≤ (3 / 8 : ℝ) * Real.log 3 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) htot_ge).trans
        ((div_le_div_of_nonneg_right hpsi3_le (by norm_num)).trans_eq (by ring))
    have hle := abs_psiIntMod_sub_le_maxPsiModError 3 (by omega : 1 ≤ 2 ^ m) hcop
    rw [hmod_eq] at hle
    linarith [le_abs_self (Real.log 3 - Chebyshev.psi 3 / (2 ^ m).totient)]
  let target : ℝ := max (C * 3 / (Real.log 3) ^ A) 0
  let M : ℕ := ⌈2 * target⌉₊ + 1
  refine ⟨2 ^ (M + 3), ?_⟩
  have hsub : (Icc 4 (M + 3)).image (2 ^ ·) ⊆ Icc 1 (2 ^ (M + 3)) := fun q hq ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨Nat.one_le_pow m 2 Nat.two_pos,
      Nat.pow_le_pow_right Nat.two_pos (mem_Icc.mp hm).2⟩
  have hM_gt : C * 3 / (Real.log 3) ^ A < (M : ℝ) * (1 / 2) := by
    have h1 : 2 * target < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (2 * target)]
    linarith [le_max_left (C * 3 / (Real.log 3) ^ A) 0]
  calc C * 3 / (Real.log 3) ^ A
      < ∑ _m ∈ Icc 4 (M + 3), (1 / 2 : ℝ) := by
        rwa [sum_const, Nat.card_Icc, show M + 3 + 1 - 4 = M by omega, nsmul_eq_mul]
    _ ≤ ∑ q ∈ (Icc 4 (M + 3)).image (2 ^ ·), maxPsiModError 3 q :=
        (sum_le_sum fun m hm ↦ hpow_lb m (mem_Icc.mp hm).1).trans_eq
          (sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective le_rfl h).symm
    _ ≤ ∑ q ∈ Icc 1 (2 ^ (M + 3)), maxPsiModError 3 q :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ maxPsiModError_nonneg _ _

end Chebyshev
