module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality

/-!
# Bilinear and Hyperbolic Multiplicative Large Sieve Inequalities

This module formalizes rectangular and dyadic binary-tree hyperbolic bilinear multiplicative Large
Sieve inequalities over primitive Dirichlet characters (`LargeSieve.rectBilinear_largeSieve_le`,
`LargeSieve.hyperbolicBilinear_largeSieve_le`, `LargeSieve.primeModulus_hyperbolicBilinear_le`),
dyadic shell partitions (`LargeSieve.dyadicEndpoint`), and the global dyadic-shell prime-modulus
hyperbolic bilinear Large Sieve (`LargeSieve.primeModulus_globalBilinear_le`).

## Main declarations

- `LargeSieve.hyperbolicBilinearSum`, `LargeSieve.dyadicEndpoint`: local hyperbolic bilinear
  character sum and dyadic shell endpoints $E_0 = 0$, $E_{j + 1} = 2^j$.
- `LargeSieve.rectBilinear_largeSieve_le`, `LargeSieve.hyperbolicBilinear_largeSieve_le`,
  `LargeSieve.primeModulus_globalBilinear_le`: rectangular, binary-tree hyperbolic, and global
  dyadic-shell prime-modulus bilinear Large Sieve bounds.
-/

public section

open Finset DirichletCharacter

namespace LargeSieve

section HyperbolicBilinearSum

variable {R : Type*} [CommSemiring R]

/-- Local hyperbolic bilinear character sum
$\sum_{m \in (M_0, M_0 + N_M]} \sum_{k \in (K_1, K_2],\, m k \le X} a_m b_k \chi(m k)$ over a
commutative semiring $R$. -/
def hyperbolicBilinearSum (a b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) : R :=
  ∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ (Ioc K₁ K₂).filter (fun k ↦ m * k ≤ X),
    a m * b k * χ ((m * k : ℕ) : ZMod q)

/-- Definitional equality for `LargeSieve.hyperbolicBilinearSum`. -/
theorem hyperbolicBilinearSum_def (a b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ =
      ∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ (Ioc K₁ K₂).filter (fun k ↦ m * k ≤ X),
        a m * b k * χ ((m * k : ℕ) : ZMod q) := by rfl

/-- `LargeSieve.hyperbolicBilinearSum` vanishes when the left coefficient sequence is zero. -/
@[simp, grind =] theorem hyperbolicBilinearSum_zero_left (b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum 0 b M₀ N_M K₁ K₂ X χ = 0 := by simp [hyperbolicBilinearSum_def]

/-- `LargeSieve.hyperbolicBilinearSum` vanishes when the right coefficient sequence is zero. -/
@[simp, grind =] theorem hyperbolicBilinearSum_zero_right (a : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a 0 M₀ N_M K₁ K₂ X χ = 0 := by simp [hyperbolicBilinearSum_def]

/-- `LargeSieve.hyperbolicBilinearSum` vanishes when the outer interval width $N_M$ is zero. -/
@[simp, grind =] theorem hyperbolicBilinearSum_width_zero (a b : ℕ → R) (M₀ K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a b M₀ 0 K₁ K₂ X χ = 0 := by simp [hyperbolicBilinearSum_def]

/-- `LargeSieve.hyperbolicBilinearSum` vanishes when $K_2 \le K_1$. -/
theorem hyperbolicBilinearSum_eq_zero_of_le (a b : ℕ → R) (M₀ N_M : ℕ) {K₁ K₂ : ℕ}
    (hK : K₂ ≤ K₁) (X : ℕ) {q : ℕ} (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ = 0 := by
  rw [hyperbolicBilinearSum_def, Ioc_eq_empty (not_lt.mpr hK)]; simp

/-- Additivity of `LargeSieve.hyperbolicBilinearSum` in the left coefficient sequence. -/
@[simp, grind =]
theorem hyperbolicBilinearSum_add_left (a₁ a₂ b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum (a₁ + a₂) b M₀ N_M K₁ K₂ X χ =
      hyperbolicBilinearSum a₁ b M₀ N_M K₁ K₂ X χ +
        hyperbolicBilinearSum a₂ b M₀ N_M K₁ K₂ X χ := by
  simp only [hyperbolicBilinearSum_def, Pi.add_apply, right_distrib, sum_add_distrib]

/-- Additivity of `LargeSieve.hyperbolicBilinearSum` in the right coefficient sequence. -/
@[simp, grind =]
theorem hyperbolicBilinearSum_add_right (a b₁ b₂ : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a (b₁ + b₂) M₀ N_M K₁ K₂ X χ =
      hyperbolicBilinearSum a b₁ M₀ N_M K₁ K₂ X χ +
        hyperbolicBilinearSum a b₂ M₀ N_M K₁ K₂ X χ := by
  simp only [hyperbolicBilinearSum_def, Pi.add_apply, left_distrib, right_distrib, sum_add_distrib]

/-- Scalar homogeneity of `LargeSieve.hyperbolicBilinearSum` in the left coefficient sequence. -/
@[simp, grind =]
theorem hyperbolicBilinearSum_smul_left (c : R) (a b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum (c • a) b M₀ N_M K₁ K₂ X χ =
      c • hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ := by
  simp only [hyperbolicBilinearSum_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- Scalar homogeneity of `LargeSieve.hyperbolicBilinearSum` in the right coefficient sequence. -/
@[simp, grind =]
theorem hyperbolicBilinearSum_smul_right (c : R) (a b : ℕ → R) (M₀ N_M K₁ K₂ X : ℕ) {q : ℕ}
    (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a (c • b) M₀ N_M K₁ K₂ X χ =
      c • hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ := by
  simp only [hyperbolicBilinearSum_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Reduction of `LargeSieve.hyperbolicBilinearSum` to a Cartesian rectangle when $m k \le X$ holds
across $(M_0, M_0 + N_M] \times (K_1, K_2]$. -/
theorem hyperbolicBilinearSum_eq_rect_of_mul_le (a b : ℕ → R)
    {M₀ N_M K₁ K₂ X q : ℕ} (χ : DirichletCharacter R q)
    (hmk : ∀ m ∈ Ioc M₀ (M₀ + N_M), ∀ k ∈ Ioc K₁ K₂, m * k ≤ X) :
    hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ =
      ∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ Ioc K₁ K₂, a m * b k * χ ((m * k : ℕ) : ZMod q) := by
  rw [hyperbolicBilinearSum_def]
  exact sum_congr rfl fun m hm ↦ sum_congr (filter_eq_self.mpr (hmk m hm)) fun _ _ ↦ rfl

/-- Right-endpoint tightening of `LargeSieve.hyperbolicBilinearSum` when $m k \le X$ forces
$k \le K_2'$. -/
theorem hyperbolicBilinearSum_restrict_right (a b : ℕ → R)
    {M₀ N_M K₁ K₂ K₂' X q : ℕ} (χ : DirichletCharacter R q) (hK : K₂' ≤ K₂)
    (himp : ∀ m ∈ Ioc M₀ (M₀ + N_M), ∀ k ∈ Ioc K₁ K₂, m * k ≤ X → k ≤ K₂') :
    hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ =
      hyperbolicBilinearSum a b M₀ N_M K₁ K₂' X χ := by
  simp only [hyperbolicBilinearSum_def]
  refine sum_congr rfl fun m hm ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨hk1, hk2⟩, hx⟩ ↦ ⟨⟨hk1, himp m hm k (mem_Ioc.mpr ⟨hk1, hk2⟩) hx⟩, hx⟩,
    fun ⟨⟨hk1, hk2'⟩, hx⟩ ↦ ⟨⟨hk1, hk2'.trans hK⟩, hx⟩⟩

/-- Recursive binary-tree bisection of `LargeSieve.hyperbolicBilinearSum` at $m$-width $2^{l + 1}$
into one Cartesian rectangle on $(M_0, M_0 + 2^l] \times (K_1, K_{\mathrm{hi}}]$ plus two
half-width hyperbolic bilinear sums. -/
theorem hyperbolicBilinearSum_pow_two_succ (a b : ℕ → R) (l M₀ K₁ K₂ X : ℕ)
    {q : ℕ} (χ : DirichletCharacter R q) :
    hyperbolicBilinearSum a b M₀ (2 ^ (l + 1)) K₁ K₂ X χ =
      (∑ m ∈ Ioc M₀ (M₀ + 2 ^ l),
        ∑ k ∈ Ioc K₁ (min K₂ (max K₁ (X / (M₀ + 2 ^ l)))),
          a m * b k * χ ((m * k : ℕ) : ZMod q)) +
      hyperbolicBilinearSum a b M₀ (2 ^ l)
        (min K₂ (max K₁ (X / (M₀ + 2 ^ l)))) K₂ X χ +
      hyperbolicBilinearSum a b (M₀ + 2 ^ l) (2 ^ l) K₁
        (min K₂ (max K₁ (X / (M₀ + 2 ^ l)))) X χ := by
  let M_mid : ℕ := M₀ + 2 ^ l
  let K_mid : ℕ := min K₂ (max K₁ (X / M_mid))
  have hM_end : M_mid + 2 ^ l = M₀ + 2 ^ (l + 1) := by dsimp [M_mid]; ring
  have hm_pos : 0 < M_mid := by dsimp [M_mid]; positivity
  have hm_sp : Ioc M₀ (M₀ + 2 ^ (l + 1)) = Ioc M₀ M_mid ∪ Ioc M_mid (M_mid + 2 ^ l) := by
    rw [← hM_end]
    exact (Ioc_union_Ioc_eq_Ioc (Nat.le_add_right M₀ _) (Nat.le_add_right M_mid _)).symm
  have h1 : hyperbolicBilinearSum a b M₀ (2 ^ (l + 1)) K₁ K₂ X χ =
      hyperbolicBilinearSum a b M₀ (2 ^ l) K₁ K₂ X χ +
      hyperbolicBilinearSum a b M_mid (2 ^ l) K₁ K₂ X χ := by
    simp only [hyperbolicBilinearSum_def]
    rw [hm_sp, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hleft : hyperbolicBilinearSum a b M₀ (2 ^ l) K₁ K₂ X χ =
      hyperbolicBilinearSum a b M₀ (2 ^ l) K₁ K_mid X χ +
      hyperbolicBilinearSum a b M₀ (2 ^ l) K_mid K₂ X χ := by
    simp only [hyperbolicBilinearSum_def, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    have hk_sp : (Ioc K₁ K₂).filter (fun k ↦ m * k ≤ X) =
        (Ioc K₁ K_mid).filter (fun k ↦ m * k ≤ X) ∪
          (Ioc K_mid K₂).filter (fun k ↦ m * k ≤ X) := by
      ext k; simp only [mem_filter, mem_Ioc, mem_union]
      refine ⟨fun ⟨⟨hk1, hk2⟩, hmk⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hkm : k ≤ K_mid
        · exact Or.inl ⟨⟨hk1, hkm⟩, hmk⟩
        · exact Or.inr ⟨⟨not_le.mp hkm, hk2⟩, hmk⟩
      · rcases h with ⟨⟨hk1, hkm⟩, hmk⟩ | ⟨⟨hkm, hk2⟩, hmk⟩
        · exact ⟨⟨hk1, hkm.trans (min_le_left _ _)⟩, hmk⟩
        · exact ⟨⟨by dsimp [K_mid] at hkm; omega, hk2⟩, hmk⟩
    rw [hk_sp, sum_union (disjoint_left.mpr fun k h1 h2 ↦ by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2
      have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega)]
  have hrect : hyperbolicBilinearSum a b M₀ (2 ^ l) K₁ K_mid X χ =
      ∑ m ∈ Ioc M₀ (M₀ + 2 ^ l), ∑ k ∈ Ioc K₁ K_mid,
        a m * b k * χ ((m * k : ℕ) : ZMod q) :=
    hyperbolicBilinearSum_eq_rect_of_mul_le a b χ fun m hm k hk ↦ by
      rcases mem_Ioc.mp hk with ⟨hk1, hkm⟩
      have hk_div : k ≤ X / M_mid := by
        rcases le_max_iff.mp (hkm.trans (min_le_right _ _)) with hle1 | hled
        · omega
        · exact hled
      exact (Nat.mul_le_mul_right k (mem_Ioc.mp hm).2).trans
        ((mul_comm k M_mid) ▸ (Nat.le_div_iff_mul_le hm_pos).mp hk_div)
  have hright : hyperbolicBilinearSum a b M_mid (2 ^ l) K₁ K₂ X χ =
      hyperbolicBilinearSum a b M_mid (2 ^ l) K₁ K_mid X χ :=
    hyperbolicBilinearSum_restrict_right a b χ (min_le_left _ _) fun m hm k hk hmk ↦
      le_min (mem_Ioc.mp hk).2 (le_max_of_le_right ((Nat.le_div_iff_mul_le hm_pos).mpr
        ((mul_comm M_mid k) ▸ (Nat.mul_le_mul_right k (mem_Ioc.mp hm).1.le).trans hmk)))
  rw [h1, hleft, hrect, hright, add_assoc]

end HyperbolicBilinearSum

/-! ### Interval, rectangular, and binary-tree hyperbolic bilinear Large Sieve -/

private lemma sqrt_mul_sqrt_mono {u₁ u₂ a₁ a₂ v₁ v₂ b₁ b₂ : ℝ} (hu : u₁ ≤ u₂) (ha : a₁ ≤ a₂)
    (ha₁ : 0 ≤ a₁) (hu₂ : 0 ≤ u₂) (hv : v₁ ≤ v₂) (hb : b₁ ≤ b₂) (hb₁ : 0 ≤ b₁) (hv₂ : 0 ≤ v₂) :
    Real.sqrt (u₁ * a₁) * Real.sqrt (v₁ * b₁) ≤ Real.sqrt (u₂ * a₂) * Real.sqrt (v₂ * b₂) :=
  mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul hu ha ha₁ hu₂))
    (Real.sqrt_le_sqrt (mul_le_mul hv hb hb₁ hv₂))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s u v)

private lemma sum_Ioc_nat_eq_sum_Ioc_int {M : Type*} [AddCommMonoid M] {K K' : ℕ} (hK : K < K')
    (f : ℕ → M) (g : ℤ → M) (hfg : ∀ n ∈ Ioc K K', f n = g (n : ℤ)) :
    ∑ n ∈ Ioc K K', f n = ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), g m := by
  rw [show (K : ℤ) + (K' - K : ℕ) = (K' : ℤ) by omega]
  exact sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
    (fun n hn ↦ mem_Ioc.mpr ⟨by exact_mod_cast (mem_Ioc.mp hn).1,
      by exact_mod_cast (mem_Ioc.mp hn).2⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun m hm ↦ ⟨m.toNat, mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega,
      by have := (mem_Ioc.mp hm).2; omega⟩,
      Int.toNat_of_nonneg (by have := (mem_Ioc.mp hm).1; omega)⟩) hfg

/-- Multiplicative Large Sieve on any half-open natural-number interval $(K, K']$ with Gallagher
factor $Q^2 + \pi \max(K' - K, 0)$. -/
theorem largeSieve_Ioc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (K K' : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖∑ k ∈ Ioc K K', a k * χ (k : ZMod q)‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (K' - K : ℕ)) * ∑ k ∈ Ioc K K', ‖a k‖ ^ 2 := by
  by_cases hK : K < K'
  · let aZ : ℤ → ℂ := fun m ↦ if 0 ≤ m then a m.toNat else 0
    have hlhs : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
        (∑ k ∈ Ioc K K', a k * χ (k : ZMod q)) =
          ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), aZ m * χ m := fun {q} χ ↦
      sum_Ioc_nat_eq_sum_Ioc_int hK (fun k ↦ a k * χ (k : ZMod q)) (fun m ↦ aZ m * χ m)
        fun k _ ↦ by simp [aZ]
    have hrhs : (∑ k ∈ Ioc K K', ‖a k‖ ^ 2) =
        ∑ m ∈ Ioc (K : ℤ) ((K : ℤ) + (K' - K : ℕ)), ‖aZ m‖ ^ 2 :=
      sum_Ioc_nat_eq_sum_Ioc_int hK (fun k ↦ ‖a k‖ ^ 2) (fun m ↦ ‖aZ m‖ ^ 2) fun k _ ↦ by simp [aZ]
    simp_rw [hlhs, hrhs]
    exact multiplicative_large_sieve hQ aZ (K : ℤ) (Nat.sub_pos_of_lt hK)
  · rw [Ioc_eq_empty hK]; simp

/-- Multiplicative Large Sieve on any half-open natural-number interval $(K, K']$ with factor
$4(Q^2 + \max(K' - K, 0))$. -/
theorem largeSieve_Ioc_four_mul_le {Q : ℕ} (hQ : 1 ≤ Q) (K K' : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖∑ k ∈ Ioc K K', a k * χ (k : ZMod q)‖ ^ 2) ≤
      4 * ((Q : ℝ) ^ 2 + (K' - K : ℕ)) * ∑ k ∈ Ioc K K', ‖a k‖ ^ 2 := by
  refine (largeSieve_Ioc_gallagher_le hQ K K' a).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [Real.pi_le_four, sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) (K' - K)]

private lemma sum_sigma_sqrt_totient_sq_le {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : D₁ ≤ D₂)
    (K₁ K₂ : ℕ) (c : ℕ → ℂ) :
    (∑ p ∈ (Icc D₁ D₂).sigma (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive),
      (Real.sqrt ((p.1 : ℝ) / p.1.totient) *
        ‖∑ k ∈ Ioc K₁ K₂, c k * p.2 (k : ZMod p.1)‖) ^ 2) ≤
      4 * ((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖c k‖ ^ 2 := by
  rw [sum_sigma]
  calc (∑ q ∈ Icc D₁ D₂, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        (Real.sqrt ((q : ℝ) / q.totient) * ‖∑ k ∈ Ioc K₁ K₂, c k * χ (k : ZMod q)‖) ^ 2)
      = ∑ q ∈ Icc D₁ D₂, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ‖∑ k ∈ Ioc K₁ K₂, c k * χ (k : ZMod q)‖ ^ 2 := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ ∑ q ∈ Icc 1 D₂, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ‖∑ k ∈ Ioc K₁ K₂, c k * χ (k : ZMod q)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hD₁) fun _ _ _ ↦
          mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ _ := largeSieve_Ioc_four_mul_le (hD₁.trans hD₂) K₁ K₂ c

/-- **Rectangular bilinear multiplicative Large Sieve** over primitive Dirichlet characters modulo
$q \in [D_1, D_2]$ ($1 \le D_1 \le D_2$) on $(M_0, M_0 + N_M] \times (K_1, K_2]$. -/
theorem rectBilinear_largeSieve_le {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : D₁ ≤ D₂)
    (M₀ N_M K₁ K₂ : ℕ) (a b : ℕ → ℂ) :
    (∑ q ∈ Icc D₁ D₂, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ Ioc K₁ K₂,
          a m * b k * χ ((m * k : ℕ) : ZMod q)‖) ≤
      (4 / (D₁ : ℝ)) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + N_M) * ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2) := by
  have hD₁_pos : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have hfac : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ‖∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ Ioc K₁ K₂, a m * b k * χ ((m * k : ℕ) : ZMod q)‖ =
      ‖∑ m ∈ Ioc M₀ (M₀ + N_M), a m * χ (m : ZMod q)‖ *
        ‖∑ k ∈ Ioc K₁ K₂, b k * χ (k : ZMod q)‖ := fun {q} χ ↦ by
    rw [← norm_mul, sum_mul_sum]
    exact congr_arg norm (sum_congr rfl fun m _ ↦ sum_congr rfl fun k _ ↦ by
      rw [Nat.cast_mul, map_mul]; ring)
  let S := (Icc D₁ D₂).sigma (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive)
  let u : (q : ℕ) × DirichletCharacter ℂ q → ℝ := fun p ↦
    Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ m ∈ Ioc M₀ (M₀ + N_M), a m * p.2 (m : ZMod p.1)‖
  let v : (q : ℕ) × DirichletCharacter ℂ q → ℝ := fun p ↦
    Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ k ∈ Ioc K₁ K₂, b k * p.2 (k : ZMod p.1)‖
  have hstep1 : (∑ q ∈ Icc D₁ D₂, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ Ioc K₁ K₂, a m * b k * χ ((m * k : ℕ) : ZMod q)‖) ≤
      (D₁ : ℝ)⁻¹ * ∑ p ∈ S, u p * v p := by
    dsimp [S]; rw [mul_sum, sum_sigma]
    refine sum_le_sum fun q hq ↦ ?_
    rcases mem_Icc.mp hq with ⟨hq1, _⟩
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (hD₁.trans hq1)
    have hinv_le : ((q.totient : ℝ)⁻¹) ≤ (D₁ : ℝ)⁻¹ * ((q : ℝ) / q.totient) := by
      rw [show ((q.totient : ℝ)⁻¹) = (q : ℝ)⁻¹ * ((q : ℝ) / q.totient) by field_simp]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hD₁_pos (by exact_mod_cast hq1)) (by positivity)
    rw [← mul_sum]
    calc ((q.totient : ℝ)⁻¹) *
          (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            ‖∑ m ∈ Ioc M₀ (M₀ + N_M), ∑ k ∈ Ioc K₁ K₂, a m * b k * χ ((m * k : ℕ) : ZMod q)‖)
        ≤ ((D₁ : ℝ)⁻¹ * ((q : ℝ) / q.totient)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
              ‖∑ m ∈ Ioc M₀ (M₀ + N_M), a m * χ (m : ZMod q)‖ *
                ‖∑ k ∈ Ioc K₁ K₂, b k * χ (k : ZMod q)‖ := by
          simp_rw [← hfac]
          exact mul_le_mul_of_nonneg_right hinv_le (sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (D₁ : ℝ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
            u ⟨q, χ⟩ * v ⟨q, χ⟩ := by
          rw [mul_assoc, mul_sum]; congr 1
          refine sum_congr rfl fun χ _ ↦ ?_
          dsimp [u, v]
          have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (q : ℝ) / q.totient)
          linear_combination -hsq * (‖∑ m ∈ Ioc M₀ (M₀ + N_M), a m * χ (m : ZMod q)‖ *
            ‖∑ k ∈ Ioc K₁ K₂, b k * χ (k : ZMod q)‖)
  have hu_sum : (∑ p ∈ S, u p ^ 2) ≤
      4 * ((D₂ : ℝ) ^ 2 + N_M) * ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2 := by
    have h := sum_sigma_sqrt_totient_sq_le hD₁ hD₂ M₀ (M₀ + N_M) a
    rwa [Nat.add_sub_cancel_left] at h
  have hv_sum := sum_sigma_sqrt_totient_sq_le hD₁ hD₂ K₁ K₂ b
  calc _ ≤ (D₁ : ℝ)⁻¹ * (Real.sqrt (∑ p ∈ S, u p ^ 2) * Real.sqrt (∑ p ∈ S, v p ^ 2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt S u v) (by positivity))
    _ ≤ (D₁ : ℝ)⁻¹ *
          (Real.sqrt (4 * (((D₂ : ℝ) ^ 2 + N_M) * ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2)) *
            Real.sqrt (4 * (((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)
    _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

/-- **Binary-tree hyperbolic bilinear Large Sieve** at power-of-two width $2^l$ over primitive
Dirichlet characters modulo $q \in [D_1, D_2]$ ($1 \le D_1 \le D_2$), with factor
$\frac{4(l + 1)}{D_1}$. -/
theorem hyperbolicBilinear_largeSieve_pow_two_le {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁)
    (hD₂ : D₁ ≤ D₂) (l M₀ K₁ K₂ X : ℕ) (a b : ℕ → ℂ) :
    (∑ q ∈ Icc D₁ D₂, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖hyperbolicBilinearSum a b M₀ (2 ^ l) K₁ K₂ X χ‖) ≤
      (4 * ((l : ℝ) + 1) / (D₁ : ℝ)) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (2 ^ l : ℕ)) * ∑ m ∈ Ioc M₀ (M₀ + 2 ^ l), ‖a m‖ ^ 2) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2) := by
  induction l generalizing M₀ K₁ K₂ with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, Nat.cast_one]
    let K₂' : ℕ := min K₂ (X / (M₀ + 1))
    have hrect_eq : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
        hyperbolicBilinearSum a b M₀ 1 K₁ K₂ X χ =
          ∑ m ∈ Ioc M₀ (M₀ + 1), ∑ k ∈ Ioc K₁ K₂',
            a m * b k * χ ((m * k : ℕ) : ZMod q) := fun {q} χ ↦ by
      rw [hyperbolicBilinearSum_restrict_right a b χ (min_le_left K₂ (X / (M₀ + 1)))
        fun m hm k hk hmk ↦ le_min (mem_Ioc.mp hk).2
          ((Nat.le_div_iff_mul_le (Nat.succ_pos M₀)).mpr
            ((mul_comm (M₀ + 1) k) ▸ (Nat.mul_le_mul_right k (mem_Ioc.mp hm).1).trans hmk))]
      exact hyperbolicBilinearSum_eq_rect_of_mul_le a b χ fun m hm k hk ↦
        (Nat.mul_le_mul_right k (mem_Ioc.mp hm).2).trans
          ((mul_comm k (M₀ + 1)) ▸ (Nat.le_div_iff_mul_le (Nat.succ_pos M₀)).mp
            ((mem_Ioc.mp hk).2.trans (min_le_right _ _)))
    simp_rw [hrect_eq]
    refine (rectBilinear_largeSieve_le hD₁ hD₂ M₀ 1 K₁ K₂' a b).trans ?_
    simp only [Nat.cast_one]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
      (by gcongr; exact min_le_left _ _)
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (min_le_left _ _))
        fun _ _ _ ↦ sq_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))) (by positivity)
  | succ l ih =>
    let M_mid : ℕ := M₀ + 2 ^ l; let K_mid : ℕ := min K₂ (max K₁ (X / M_mid))
    have hM_end : M_mid + 2 ^ l = M₀ + 2 ^ (l + 1) := by dsimp [M_mid]; ring
    let psum (f : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
      ∑ q ∈ Icc D₁ D₂, ((q.totient : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, f q χ
    have htri : psum (fun _ χ ↦ ‖hyperbolicBilinearSum a b M₀ (2 ^ (l + 1)) K₁ K₂ X χ‖) ≤
        psum (fun q χ ↦ ‖∑ m ∈ Ioc M₀ (M₀ + 2 ^ l), ∑ k ∈ Ioc K₁ K_mid,
          a m * b k * χ ((m * k : ℕ) : ZMod q)‖) +
        psum (fun _ χ ↦ ‖hyperbolicBilinearSum a b M₀ (2 ^ l) K_mid K₂ X χ‖) +
        psum (fun _ χ ↦ ‖hyperbolicBilinearSum a b M_mid (2 ^ l) K₁ K_mid X χ‖) := by
      dsimp [psum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun q _ ↦ ?_
      rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ ?_) (by positivity)
      rw [hyperbolicBilinearSum_pow_two_succ]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    let A₁ : ℝ := ∑ m ∈ Ioc M₀ M_mid, ‖a m‖ ^ 2
    let A₂ : ℝ := ∑ m ∈ Ioc M_mid (M_mid + 2 ^ l), ‖a m‖ ^ 2
    let A : ℝ := ∑ m ∈ Ioc M₀ (M₀ + 2 ^ (l + 1)), ‖a m‖ ^ 2
    have hA_eq : A₁ + A₂ = A := by
      dsimp [A₁, A₂, A]
      rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (Nat.le_add_right M₀ _) (Nat.le_add_right M_mid _), hM_end]
    have hA₁_nn : 0 ≤ A₁ := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA₂_nn : 0 ≤ A₂ := sum_nonneg fun _ _ ↦ sq_nonneg _
    let B₁ : ℝ := ∑ k ∈ Ioc K₁ K_mid, ‖b k‖ ^ 2
    let B₂ : ℝ := ∑ k ∈ Ioc K_mid K₂, ‖b k‖ ^ 2
    let B : ℝ := ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2
    have hB_le : B₁ + B₂ ≤ B := by
      by_cases hK12 : K₁ ≤ K₂
      · dsimp [B₁, B₂, B]
        rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
          Ioc_union_Ioc_eq_Ioc (le_min hK12 (le_max_left _ _)) (min_le_left _ _)]
      · have hKm : K_mid = K₂ := min_eq_left ((not_le.mp hK12).le.trans (le_max_left _ _))
        dsimp [B₁, B₂, B]
        rw [hKm, Ioc_eq_empty fun hlt ↦ hK12 hlt.le, Ioc_eq_empty (not_lt.mpr le_rfl)]; simp
    have hB₁_nn : 0 ≤ B₁ := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB₂_nn : 0 ≤ B₂ := sum_nonneg fun _ _ ↦ sq_nonneg _
    let WM : ℝ := (D₂ : ℝ) ^ 2 + (2 ^ (l + 1) : ℕ); let WK : ℝ := (D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)
    have hWM_pos : 0 ≤ WM := by dsimp [WM]; positivity
    have hWK_pos : 0 ≤ WK := by dsimp [WK]; positivity
    have hWM_le : (D₂ : ℝ) ^ 2 + (2 ^ l : ℕ) ≤ WM := by
      have : ((2 ^ l : ℕ) : ℝ) ≤ (2 ^ (l + 1) : ℕ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ l))
      dsimp [WM]; linarith
    have hWK1_le : (D₂ : ℝ) ^ 2 + (K_mid - K₁ : ℕ) ≤ WK := by
      have : ((K_mid - K₁ : ℕ) : ℝ) ≤ (K₂ - K₁ : ℕ) :=
        Nat.cast_le.mpr (Nat.sub_le_sub_right (min_le_left _ _) K₁)
      dsimp [WK]; linarith
    have hWK2_le : (D₂ : ℝ) ^ 2 + (K₂ - K_mid : ℕ) ≤ WK := by
      dsimp [WK]
      by_cases hK12 : K₁ ≤ K₂
      · have : ((K₂ - K_mid : ℕ) : ℝ) ≤ (K₂ - K₁ : ℕ) :=
          Nat.cast_le.mpr (Nat.sub_le_sub_left (le_min hK12 (le_max_left _ _)) K₂)
        linarith
      · have hKm : K_mid = K₂ := min_eq_left ((not_le.mp hK12).le.trans (le_max_left _ _))
        rw [hKm, Nat.sub_self, Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) (K₂ - K₁)]
    have hrect_up : (4 / (D₁ : ℝ)) * Real.sqrt (((D₂ : ℝ) ^ 2 + (2 ^ l : ℕ)) * A₁) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (K_mid - K₁ : ℕ)) * B₁) ≤
        (4 / (D₁ : ℝ)) * Real.sqrt (WM * A) * Real.sqrt (WK * B) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sqrt_mul_sqrt_mono hWM_le (by linarith) hA₁_nn hWM_pos
          hWK1_le (by linarith) hB₁_nn hWK_pos) (by positivity)
    have hcs2 : Real.sqrt (WM * A₁) * Real.sqrt (WK * B₂) +
          Real.sqrt (WM * A₂) * Real.sqrt (WK * B₁) ≤ Real.sqrt (WM * A) * Real.sqrt (WK * B) := by
      have h2 := sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 2))
        ![Real.sqrt (WM * A₁), Real.sqrt (WM * A₂)] ![Real.sqrt (WK * B₂), Real.sqrt (WK * B₁)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [Real.sq_sqrt (mul_nonneg hWM_pos hA₁_nn), Real.sq_sqrt (mul_nonneg hWM_pos hA₂_nn),
        Real.sq_sqrt (mul_nonneg hWK_pos hB₂_nn), Real.sq_sqrt (mul_nonneg hWK_pos hB₁_nn),
        ← mul_add, ← mul_add, hA_eq] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hWK_pos)) (Real.sqrt_nonneg _))
    have hchildren_up : (4 * ((l : ℝ) + 1) / (D₁ : ℝ)) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (2 ^ l : ℕ)) * A₁) *
          Real.sqrt (((D₂ : ℝ) ^ 2 + (K₂ - K_mid : ℕ)) * B₂) +
        (4 * ((l : ℝ) + 1) / (D₁ : ℝ)) * Real.sqrt (((D₂ : ℝ) ^ 2 + (2 ^ l : ℕ)) * A₂) *
          Real.sqrt (((D₂ : ℝ) ^ 2 + (K_mid - K₁ : ℕ)) * B₁) ≤
        (4 * ((l : ℝ) + 1) / (D₁ : ℝ)) * Real.sqrt (WM * A) * Real.sqrt (WK * B) := by
      have h1 := sqrt_mul_sqrt_mono hWM_le le_rfl hA₁_nn hWM_pos hWK2_le le_rfl hB₂_nn hWK_pos
      have h2 := sqrt_mul_sqrt_mono hWM_le le_rfl hA₂_nn hWM_pos hWK1_le le_rfl hB₁_nn hWK_pos
      rw [mul_assoc, mul_assoc, ← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans hcs2) (by positivity)
    refine (htri.trans (add_le_add (add_le_add
      (rectBilinear_largeSieve_le hD₁ hD₂ M₀ (2 ^ l) K₁ K_mid a b) (ih M₀ K_mid K₂))
      (ih M_mid K₁ K_mid))).trans ?_
    rw [add_assoc]
    refine (add_le_add hrect_up hchildren_up).trans_eq ?_
    dsimp [WM, WK, A, B]; rw [Nat.cast_add, Nat.cast_one]; ring

/-- **General hyperbolic bilinear multiplicative Large Sieve** on
$(M_0, M_0 + N_M] \times (K_1, K_2]$ for any width $N_M \ge 1$ and $1 \le D_1 \le D_2$. -/
theorem hyperbolicBilinear_largeSieve_le {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁)
    (hD₂ : D₁ ≤ D₂) {N_M : ℕ} (hNM : 1 ≤ N_M) (M₀ K₁ K₂ X : ℕ) (a b : ℕ → ℂ) :
    (∑ q ∈ Icc D₁ D₂, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ‖) ≤
      (4 * ((Nat.log 2 N_M : ℝ) + 2) / (D₁ : ℝ)) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (2 * N_M : ℕ)) * ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2) := by
  let l : ℕ := Nat.log 2 N_M + 1
  have hNM_lt : N_M < 2 ^ l := Nat.lt_pow_succ_log_self one_lt_two N_M
  have h2l_le : 2 ^ l ≤ 2 * N_M := by
    dsimp [l]; rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hNM))
  have hsp : Ioc M₀ (M₀ + 2 ^ l) = Ioc M₀ (M₀ + N_M) ∪ Ioc (M₀ + N_M) (M₀ + 2 ^ l) :=
    (Ioc_union_Ioc_eq_Ioc (Nat.le_add_right M₀ N_M) (Nat.add_le_add_left hNM_lt.le M₀)).symm
  let a' : ℕ → ℂ := fun m ↦ if m ≤ M₀ + N_M then a m else 0
  have heq_char : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ =
        hyperbolicBilinearSum a' b M₀ (2 ^ l) K₁ K₂ X χ := fun {q} χ ↦ by
    simp only [hyperbolicBilinearSum_def]
    rw [hsp, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hr0 : (∑ m ∈ Ioc (M₀ + N_M) (M₀ + 2 ^ l),
        ∑ k ∈ (Ioc K₁ K₂).filter (fun k ↦ m * k ≤ X),
          a' m * b k * χ ((m * k : ℕ) : ZMod q)) = 0 :=
      sum_eq_zero fun m hm ↦ sum_eq_zero fun _ _ ↦ by simp [a', not_le.mpr (mem_Ioc.mp hm).1]
    rw [hr0, add_zero]
    exact sum_congr rfl fun m hm ↦ sum_congr rfl fun _ _ ↦ by simp [a', (mem_Ioc.mp hm).2]
  have heq_sq : (∑ m ∈ Ioc M₀ (M₀ + 2 ^ l), ‖a' m‖ ^ 2) = ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2 := by
    rw [hsp, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hr0 : (∑ m ∈ Ioc (M₀ + N_M) (M₀ + 2 ^ l), ‖a' m‖ ^ 2) = 0 :=
      sum_eq_zero fun m hm ↦ by simp [a', not_le.mpr (mem_Ioc.mp hm).1]
    rw [hr0, add_zero]; exact sum_congr rfl fun m hm ↦ by simp [a', (mem_Ioc.mp hm).2]
  simp_rw [heq_char]
  refine (hyperbolicBilinear_largeSieve_pow_two_le hD₁ hD₂ l M₀ K₁ K₂ X a' b).trans ?_
  rw [heq_sq, show ((l : ℝ) + 1) = (Nat.log 2 N_M : ℝ) + 2 by dsimp [l]; push_cast; ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by gcongr) (sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (by positivity)) (Real.sqrt_nonneg _)

/-- **Prime-modulus hyperbolic bilinear Large Sieve** over primes $p \in (D_1, D_2]$
($1 \le D_1 \le D_2$) with weight $(p - 1)^{-1} = \varphi(p)^{-1}$. -/
theorem primeModulus_hyperbolicBilinear_le {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁)
    (hD₂ : D₁ ≤ D₂) (a b : ℕ → ℂ) (M₀ : ℕ) {N_M : ℕ} (hNM : 1 ≤ N_M) (K₁ K₂ X : ℕ) :
    (∑ p ∈ (Ioc D₁ D₂).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
        ‖hyperbolicBilinearSum a b M₀ N_M K₁ K₂ X χ‖) ≤
      (4 * ((Nat.log 2 N_M : ℝ) + 2) / (D₁ : ℝ)) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (2 * N_M : ℕ)) * ∑ m ∈ Ioc M₀ (M₀ + N_M), ‖a m‖ ^ 2) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (K₂ - K₁ : ℕ)) * ∑ k ∈ Ioc K₁ K₂, ‖b k‖ ^ 2) := by
  have hsub : (Ioc D₁ D₂).filter Nat.Prime ⊆ Icc D₁ D₂ :=
    (filter_subset _ _).trans Ioc_subset_Icc_self
  refine (le_of_eq (sum_congr rfl fun p hp ↦ by
      rw [Nat.totient_prime (mem_filter.mp hp).2])).trans
    ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
      (hyperbolicBilinear_largeSieve_le hD₁ hD₂ hNM M₀ K₁ K₂ X a b))

/-! ### Dyadic shell endpoints and global prime-modulus bilinear Large Sieve -/

/-- Dyadic shell endpoint sequence $E_0 = 0$ and $E_j = 2^{j - 1}$ for $j \ge 1$ (so
$E_{j + 1} = 2^j$), partitioning $(0, 2^L]$ into $(E_j, E_{j + 1}]$ for $0 \le j \le L$. -/
def dyadicEndpoint (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ (j - 1)

/-- Definitional equality for `LargeSieve.dyadicEndpoint`. -/
theorem dyadicEndpoint_def (j : ℕ) : dyadicEndpoint j = if j = 0 then 0 else 2 ^ (j - 1) := by rfl

/-- Base evaluation `dyadicEndpoint 0 = 0`. -/
@[simp, grind =] theorem dyadicEndpoint_zero : dyadicEndpoint 0 = 0 := by rfl

/-- Successor evaluation `dyadicEndpoint (j + 1) = 2 ^ j`. -/
@[simp, grind =]
theorem dyadicEndpoint_succ (j : ℕ) : dyadicEndpoint (j + 1) = 2 ^ j := by
  simp [dyadicEndpoint_def]

/-- Monotonicity of `LargeSieve.dyadicEndpoint`. -/
theorem dyadicEndpoint_mono : Monotone dyadicEndpoint :=
  monotone_nat_of_le_succ fun j ↦ by
    rcases j with _ | j
    · simp
    · simp only [dyadicEndpoint_succ]; exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ j)

/-- Stepwise inequality `dyadicEndpoint j ≤ dyadicEndpoint (j + 1)`. -/
theorem dyadicEndpoint_le_succ (j : ℕ) : dyadicEndpoint j ≤ dyadicEndpoint (j + 1) :=
  dyadicEndpoint_mono (Nat.le_succ j)

/-- Shell length bound `dyadicEndpoint (j + 1) - dyadicEndpoint j ≤ 2 ^ j`. -/
theorem dyadicEndpoint_sub_le (j : ℕ) : dyadicEndpoint (j + 1) - dyadicEndpoint j ≤ 2 ^ j := by
  simpa only [dyadicEndpoint_succ] using Nat.sub_le (dyadicEndpoint (j + 1)) (dyadicEndpoint j)

/-- Upper dyadic shell bound $k \le 2^j$ for $k \in (E_j, E_{j + 1}]$. -/
theorem le_pow_two_of_mem_Ioc_dyadicEndpoint {j k : ℕ}
    (hk : k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))) : k ≤ 2 ^ j := by
  have hhi := (mem_Ioc.mp hk).2; rwa [dyadicEndpoint_succ] at hhi

/-- Lower dyadic shell bound $2^j \le 2 k$ for $k \in (E_j, E_{j + 1}]$. -/
theorem pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint {j k : ℕ}
    (hk : k ∈ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))) : 2 ^ j ≤ 2 * k := by
  have hlo := (mem_Ioc.mp hk).1
  rcases j with _ | j
  · simp at hlo; omega
  · rw [dyadicEndpoint_succ] at hlo; rw [pow_succ']; omega

/-- Union identity $\bigcup_{j=0}^L (E_j, E_{j + 1}] = (0, 2^L]$. -/
theorem biUnion_Ioc_dyadicEndpoint (L : ℕ) :
    (range (L + 1)).biUnion (fun j ↦ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))) =
      Ioc 0 (2 ^ L) := by
  induction L with
  | zero => simp [range_one]
  | succ L ih =>
    rw [range_add_one, biUnion_insert, ih, union_comm, dyadicEndpoint_succ, dyadicEndpoint_succ]
    exact Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ L))

/-- Pairwise disjointness of the dyadic shells $(E_j, E_{j + 1}]$. -/
theorem pairwiseDisjoint_Ioc_dyadicEndpoint (L : ℕ) :
    ((range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))) := by
  intro i _ j _ hij; dsimp [Function.onFun]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Ioc_disjoint_Ioc_of_le (dyadicEndpoint_mono hlt)
  · exact (Ioc_disjoint_Ioc_of_le (dyadicEndpoint_mono hgt)).symm

/-- Union identity $\bigcup_{i=0}^L (2^i M_0, 2^{i + 1} M_0] = (M_0, 2^{L + 1} M_0]$. -/
theorem biUnion_Ioc_pow_two_mul (M₀ L : ℕ) :
    (range (L + 1)).biUnion (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) =
      Ioc M₀ (2 ^ (L + 1) * M₀) := by
  induction L with
  | zero => simp [range_one]
  | succ L ih =>
    rw [range_add_one, biUnion_insert, ih, union_comm]
    exact Ioc_union_Ioc_eq_Ioc (Nat.le_mul_of_pos_left M₀ (pow_pos Nat.two_pos (L + 1)))
      (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ (L + 1))))

/-- Pairwise disjointness of the scaled dyadic shells $(2^i M_0, 2^{i + 1} M_0]$. -/
theorem pairwiseDisjoint_Ioc_pow_two_mul (M₀ L : ℕ) :
    ((range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) := by
  intro i _ j _ hij; dsimp [Function.onFun]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Ioc_disjoint_Ioc_of_le (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right Nat.two_pos hlt))
  · exact (Ioc_disjoint_Ioc_of_le
      (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right Nat.two_pos hgt))).symm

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
  have h1 : Real.sqrt u * v = Real.sqrt ((u * v) * v) := by
    rw [Real.sqrt_mul (mul_nonneg hu hv), Real.sqrt_mul hu, mul_assoc, Real.mul_self_sqrt hv]
  have h2 : Real.sqrt ((u * v) * v) ≤ 2 * Real.sqrt (X * Y) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul huv hvY hv (by positivity))).trans_eq ?_
    rw [show (2 * X) * (2 * Y) = (2 : ℝ) ^ 2 * (X * Y) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact (mul_le_mul hr h2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Dyadic rectangle decomposition of a global hyperbolic bilinear character sum on $[1, N]^2$ with
$m k \le N$ when $M_{\min} \ge 1$ and $\alpha_m = 0$ for $m \le M_{\min}$. -/
theorem norm_sum_bilinear_le_sum_hyperbolicBilinearSum {N M_min q : ℕ}
    (hMmin : 1 ≤ M_min) (α β : ℕ → ℂ) (hα_low : ∀ m, m ≤ M_min → α m = 0)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ m ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N),
      α m * β k * χ ((m * k : ℕ) : ZMod q)‖ ≤
      ∑ i ∈ range (Nat.log 2 N + 1), ∑ j ∈ range (Nat.log 2 N + 2),
        ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
          (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖ := by
  let L_N : ℕ := Nat.log 2 N + 1
  have hpow_N : N < 2 ^ L_N := Nat.lt_pow_succ_log_self one_lt_two N
  have hm_eq : (∑ m ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N),
      α m * β k * χ ((m * k : ℕ) : ZMod q)) =
      ∑ m ∈ Ioc M_min (2 ^ L_N * M_min), ∑ k ∈ (Ioc 0 (2 ^ L_N)).filter (fun k ↦ m * k ≤ N),
        α m * β k * χ ((m * k : ℕ) : ZMod q) := by
    have hk_ext : ∀ m ∈ Icc 1 N,
        (∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N), α m * β k * χ ((m * k : ℕ) : ZMod q)) =
        ∑ k ∈ (Ioc 0 (2 ^ L_N)).filter (fun k ↦ m * k ≤ N),
          α m * β k * χ ((m * k : ℕ) : ZMod q) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      congr 1; ext k; simp only [mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨⟨hk1, hkN⟩, hmk⟩ ↦ ⟨⟨by omega, hkN.trans hpow_N.le⟩, hmk⟩,
        fun ⟨⟨hk0, _⟩, hmk⟩ ↦ ⟨⟨by omega, (Nat.le_mul_of_pos_left k hm1).trans hmk⟩, hmk⟩⟩
    rw [sum_congr rfl hk_ext]
    let g : ℕ → ℂ := fun m ↦ ∑ k ∈ (Ioc 0 (2 ^ L_N)).filter (fun k ↦ m * k ≤ N),
      α m * β k * χ ((m * k : ℕ) : ZMod q)
    have hg_zero : ∀ m, (m ≤ M_min ∨ N < m) → g m = 0 := fun m hm ↦ by
      rcases hm with hle | hgt
      · exact sum_eq_zero fun k _ ↦ by rw [hα_low m hle, zero_mul, zero_mul]
      · refine sum_eq_zero fun k hk ↦ ?_
        rcases mem_filter.mp hk with ⟨hkI, hmk⟩
        have := (Nat.le_mul_of_pos_right m (mem_Ioc.mp hkI).1).trans hmk; omega
    symm
    calc (∑ m ∈ Ioc M_min (2 ^ L_N * M_min), g m)
        = ∑ m ∈ (Ioc M_min (2 ^ L_N * M_min)).filter (fun m ↦ m ≤ N), g m := by
          rw [sum_filter]
          exact sum_congr rfl fun m _ ↦ by
            split_ifs with h <;> [rfl; exact hg_zero m (Or.inr (not_le.mp h))]
      _ = ∑ m ∈ (Icc 1 N).filter (fun m ↦ M_min < m), g m := by
          congr 1; ext m; simp only [mem_filter, mem_Ioc, mem_Icc]
          have hN_top : N ≤ 2 ^ L_N * M_min := hpow_N.le.trans (Nat.le_mul_of_pos_right _ hMmin)
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨by omega, h2⟩, h1⟩,
            fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨⟨h1, h2.trans hN_top⟩, h2⟩⟩
      _ = ∑ m ∈ Icc 1 N, g m := by
          rw [sum_filter]
          exact sum_congr rfl fun m _ ↦ by
            split_ifs with h <;> [rfl; exact (hg_zero m (Or.inl (not_lt.mp h))).symm]
  rw [hm_eq, (biUnion_Ioc_pow_two_mul M_min (Nat.log 2 N)).symm,
    sum_biUnion (pairwiseDisjoint_Ioc_pow_two_mul M_min (Nat.log 2 N))]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hbi_k := (biUnion_Ioc_dyadicEndpoint L_N).symm
  have hdisj_k := pairwiseDisjoint_Ioc_dyadicEndpoint L_N
  have hinner : (∑ m ∈ Ioc (2 ^ i * M_min) (2 ^ (i + 1) * M_min),
      ∑ k ∈ (Ioc 0 (2 ^ L_N)).filter (fun k ↦ m * k ≤ N),
        α m * β k * χ ((m * k : ℕ) : ZMod q)) =
      ∑ j ∈ range (L_N + 1),
        hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
          (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ := by
    rw [show 2 ^ (i + 1) * M_min = 2 ^ i * M_min + 2 ^ i * M_min by ring]
    have hswap : ∀ m ∈ Ioc (2 ^ i * M_min) (2 ^ i * M_min + 2 ^ i * M_min),
        (∑ k ∈ (Ioc 0 (2 ^ L_N)).filter (fun k ↦ m * k ≤ N),
          α m * β k * χ ((m * k : ℕ) : ZMod q)) =
        ∑ j ∈ range (L_N + 1),
          ∑ k ∈ (Ioc (dyadicEndpoint j) (dyadicEndpoint (j + 1))).filter (fun k ↦ m * k ≤ N),
            α m * β k * χ ((m * k : ℕ) : ZMod q) := fun m _ ↦ by
      rw [hbi_k, filter_biUnion]
      exact sum_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦
        (hdisj_k hj₁ hj₂ hne).mono (filter_subset _ _) (filter_subset _ _)
    rw [sum_congr rfl hswap, sum_comm]; rfl
  rw [hinner]; exact norm_sum_le _ _

private lemma sum_Ioc_norm_sq_le_of_le {γ : ℕ → ℂ} {B : ℝ}
    (h_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖γ m‖ ^ 2) ≤ B * M)
    {a b W : ℕ} (hW : 1 ≤ W) (hbW : b ≤ W) :
    (∑ m ∈ Ioc a b, ‖γ m‖ ^ 2) ≤ B * W := by
  have hsub : Ioc a b ⊆ Icc 1 W := fun m hm ↦
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2.trans hbW⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (h_l2 W hW)

/-- Single dyadic-block prime-modulus hyperbolic bilinear Large Sieve estimate on modulus shell
$(2^r P_0, \min(2^{r + 1} P_0, Q_0)]$ and rectangle
$(2^i M_{\min}, 2^{i + 1} M_{\min}] \times (E_j, E_{j + 1}]$. -/
theorem primeModulus_dyadicBlock_bilinear_le {N P₀ Q₀ M_min M_star : ℕ} (hP₀ : 1 ≤ P₀)
    (hMmin : 1 ≤ M_min) (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_hi : ∀ m, M_star < m → α m = 0) (hβ_hi : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K)
    (r i j : ℕ) :
    (∑ p ∈ (Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) Q₀)).filter Nat.Prime,
      (((p - 1 : ℕ) : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
          ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
            (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
  let D₁ : ℕ := 2 ^ r * P₀; let D₂ : ℕ := min (2 ^ (r + 1) * P₀) Q₀
  by_cases hD_empty : D₂ ≤ D₁
  · rw [Ioc_eq_empty (not_lt.mpr hD_empty), filter_empty, sum_empty]; positivity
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
    have hprod_2N : M_i * W_j ≤ 2 * N := by
      exact ((Nat.mul_le_mul hm₀_gt.le (pow_two_le_two_mul_of_mem_Ioc_dyadicEndpoint hk₀I)).trans_eq
      (by ring : m₀ * (2 * k₀) = 2 * (m₀ * k₀))).trans (Nat.mul_le_mul_left 2 hm₀k₀)
    refine (primeModulus_hyperbolicBilinear_le hD₁_1 hD_lt.le α β M_i hMi_1
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N).trans ?_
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
      have hD₂Q : (D₂ : ℝ) ≤ Q₀ := by exact_mod_cast min_le_right _ _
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
      have hP₀_pos : (0 : ℝ) < P₀ := by exact_mod_cast hP₀
      have hP₀_D₁ : (P₀ : ℝ) ≤ D₁ := by exact_mod_cast hD₁_ge
      have ht4 : ((M_i : ℝ) * W_j) / D₁ ≤ 2 * ((N : ℝ) / P₀) :=
        ((div_le_div_of_nonneg_right hprod_real hD₁_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hP₀_pos hP₀_D₁)).trans_eq (by ring)
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) P₀),
        Real.sqrt_nonneg ((N : ℝ) * M_star),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) Q₀) (Real.sqrt_nonneg N)]
    have hc1 : 4 * ((Nat.log 2 M_i : ℝ) + 2) / (D₁ : ℝ) ≤
        4 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) / (D₁ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hD₁_pos.le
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
  · have hzero : ∀ {p : ℕ} (χ : DirichletCharacter ℂ p),
        hyperbolicBilinearSum α β M_i M_i (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ = 0 :=
      fun {p} χ ↦ by
        rw [hyperbolicBilinearSum_def]
        refine sum_eq_zero fun m hm ↦ sum_eq_zero fun k hk ↦ ?_
        by_cases hαz : α m = 0
        · simp [hαz]
        · have hβz : β k = 0 := by by_contra hc; exact hact ⟨m, hm, k, hk, hαz, hc⟩
          simp [hβz]
    rw [sum_eq_zero fun p _ ↦ by
      rw [sum_eq_zero fun χ _ ↦ by rw [hzero χ, norm_zero], mul_zero]]
    positivity

/-- **Global dyadic-shell prime-modulus hyperbolic bilinear Large Sieve**: for $P_0 \ge 1$,
$M_{\min} \ge 1$, and sequences $\alpha, \beta : \mathbb{N} \to \mathbb{C}$ with $\alpha_m = 0$
for $m \le M_{\min}$ or $m > M_*$, $\beta_k = 0$ for $k > M_*$, and linear cumulative
second-moment bounds $B_\alpha, B_\beta \ge 0$, summing over prime moduli $p \in (P_0, Q_0]$ yields
an explicit bound proportional to $\frac{N}{P_0} + 2\sqrt{N M_*} + Q_0\sqrt{N}$. -/
theorem primeModulus_globalBilinear_le {N P₀ Q₀ M_min M_star : ℕ} (hP₀ : 1 ≤ P₀)
    (hMmin : 1 ≤ M_min) (α β : ℕ → ℂ) {B_α B_β : ℝ} (hBα_nn : 0 ≤ B_α) (hBβ_nn : 0 ≤ B_β)
    (hα_supp : ∀ m, m ≤ M_min ∨ M_star < m → α m = 0) (hβ_supp : ∀ k, M_star < k → β k = 0)
    (hα_l2 : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α m‖ ^ 2) ≤ B_α * M)
    (hβ_l2 : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β k‖ ^ 2) ≤ B_β * K) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
        ‖∑ m ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k ↦ m * k ≤ N),
          α m * β k * χ ((m * k : ℕ) : ZMod p)‖) ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) *
        Real.sqrt (B_α * B_β) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
  let L_N : ℕ := Nat.log 2 N + 1; let L_Q : ℕ := Nat.log 2 Q₀ + 1
  let shell (r : ℕ) := (Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) Q₀)).filter Nat.Prime
  have hQ_cov : (Ioc P₀ Q₀).filter Nat.Prime ⊆ (range L_Q).biUnion shell := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases mem_Ioc.mp hpI with ⟨hp_gt, hp_le⟩
    have hpowQ : Q₀ < 2 ^ L_Q := Nat.lt_pow_succ_log_self one_lt_two Q₀
    have hp_in : p ∈ Ioc P₀ (2 ^ L_Q * P₀) := mem_Ioc.mpr
      ⟨hp_gt, hp_le.trans (hpowQ.le.trans (Nat.le_mul_of_pos_right _ hP₀))⟩
    rw [← biUnion_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀), mem_biUnion] at hp_in
    rcases hp_in with ⟨r, hr, hprI⟩
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hprI).1, le_min (mem_Ioc.mp hprI).2 hp_le⟩, hpr⟩⟩
  let BlockBound : ℝ :=
    64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
      ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N)
  let blk (p i j : ℕ) (χ : DirichletCharacter ℂ p) : ℝ :=
    ‖hyperbolicBilinearSum α β (2 ^ i * M_min) (2 ^ i * M_min)
      (dyadicEndpoint j) (dyadicEndpoint (j + 1)) N χ‖
  calc _ ≤ ∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk p i j χ :=
        sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ norm_sum_bilinear_le_sum_hyperbolicBilinearSum hMmin α β
            (fun m hm ↦ hα_supp m (Or.inl hm)) χ) (by positivity)
    _ ≤ ∑ r ∈ range L_Q, ∑ p ∈ shell r, (((p - 1 : ℕ) : ℝ)⁻¹) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk p i j χ := by
        have hdisj_shell : ((range L_Q : Finset ℕ) : Set ℕ).PairwiseDisjoint shell :=
          fun r₁ hr₁ r₂ hr₂ hne ↦
            (pairwiseDisjoint_Ioc_pow_two_mul P₀ (Nat.log 2 Q₀) hr₁ hr₂ hne).mono
              ((filter_subset _ _).trans (Ioc_subset_Ioc_right (min_le_left _ _)))
              ((filter_subset _ _).trans (Ioc_subset_Ioc_right (min_le_left _ _)))
        rw [← sum_biUnion hdisj_shell]
        exact sum_le_sum_of_subset_of_nonneg hQ_cov fun _ _ _ ↦ mul_nonneg (by positivity)
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ∑ r ∈ range L_Q, ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1),
          ∑ p ∈ shell r, (((p - 1 : ℕ) : ℝ)⁻¹) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive, blk p i j χ := by
        refine sum_congr rfl fun r _ ↦ ?_
        have h1 : ∀ p ∈ shell r, (((p - 1 : ℕ) : ℝ)⁻¹) *
            (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
              ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), blk p i j χ) =
            ∑ i ∈ range L_N, ∑ j ∈ range (L_N + 1), (((p - 1 : ℕ) : ℝ)⁻¹) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
                blk p i j χ := fun p _ ↦ by
          rw [sum_comm]
          simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive),
            mul_sum]
        rw [sum_congr rfl h1, sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _ ∈ range L_Q, ∑ _ ∈ range L_N, ∑ _ ∈ range (L_N + 1), BlockBound :=
        sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          primeModulus_dyadicBlock_bilinear_le hP₀ hMmin α β hBα_nn hBβ_nn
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
        have hrem_nn : 0 ≤ 64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) * Real.sqrt (B_α * B_β) *
            ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N) := by
          positivity
        nlinarith

end LargeSieve
