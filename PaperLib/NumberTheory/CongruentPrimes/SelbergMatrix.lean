module

public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion

/-!
# Unified GCD-Matrix Diagonalization of Multidimensional Selberg Quadratic Forms

This module diagonalizes the $(d + 1)$-dimensional $S_1$ and $d$-dimensional $S_2$ cross-coprime
Selberg sieve quadratic forms via unified $r \times r$ gcd-matrix parametrization and prime-tail
Euler-product bounds under standard Lean axioms:

1. **Unified $r \times r$ gcd-matrix identity**: expanding the cross-coprime indicator
   $\prod_{i_1 \ne i_2} \sum_{s \mid \gcd(v_{1, i_1}, v_{2, i_2})} \mu(s)$ together with the
   diagonal least-common-multiple identities expresses both quadratic forms as sums over matrices
   $M : \mathrm{Fin}\,r \times \mathrm{Fin}\,r \to \mathbb{N}$ in $\mathcal{U}_W(R)^{r \times r}$
   having squarefree entry product, weighted by row-product and column-product evaluations of
   `Nat.selbergS1LinearForm` and `Nat.selbergS2LinearForm`.
2. **Upper bound for the $S_1$ quadratic form** (`Nat.selbergS1QuadForm_le`): splitting matrices
   into diagonal and off-diagonal contributions bounds the $S_1$ form above by
   $\sum_u y(u)^2 / \prod_i \varphi(u_i) + C_1 (B_0 - 1)^{-1} S_W(R)^{d + 1}$ when all primes
   $p \le B_0$ ($B_0 \ge 9$) divide $W$.
3. **Lower bound for the $S_2$ quadratic form** (`Nat.selbergS2QuadForm_ge`): isolating the
   $m' = (1, \dots, 1)$ main term on diagonal matrices and bounding both the diagonal cross-term
   and off-diagonal matrices via prime-tail Euler-product moments bounds the $S_2$ form below by
   $\sum_{u'} (\prod_i \varphi(u'_i))^{-1} (\sum_{r_0} y(u', r_0)/\varphi(r_0))^2
   - C_2 (B_0 - 1)^{-1} S_W(R)^{d + 2}$ for $d \ge 1$.

## Main declarations

- `Nat.selbergS1QuadForm_le`: quantitative upper bound for the $(d + 1)$-dimensional cross-coprime
  $S_1$ Selberg quadratic form.
- `Nat.selbergS2QuadForm_ge`: quantitative lower bound for the $d$-dimensional cross-coprime $S_2$
  Selberg quadratic form when $d \ge 1$.
- `Nat.selbergSupportFinset_two_two_four`, `Nat.selbergS1LinearForm_one_two_four`: explicit
  two-dimensional support and linear-form evaluation witnesses.
-/

public section

namespace Nat

open scoped ArithmeticFunction.Moebius

/-! ### 1. Unified $r \times r$ gcd-matrix expansion and off-diagonal majorant -/

private lemma mem_sqfreeCoprimeFinset_of_prod {ι : Type*} [Fintype ι] {W R : ℕ} {v : ι → ℕ}
    (hlt : (∏ i, v i) < R) (hsq : Squarefree (∏ i, v i)) (hcop : (∏ i, v i).Coprime W)
    (i : ι) : v i ∈ sqfreeCoprimeFinset W R := by
  have hdvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hpos : 1 ≤ ∏ j, v j := Nat.pos_of_ne_zero hsq.ne_zero
  have hvi_sq : Squarefree (v i) := hsq.squarefree_of_dvd hdvd
  exact mem_sqfreeCoprimeFinset_iff.mpr
    ⟨Nat.pos_of_ne_zero hvi_sq.ne_zero, (Nat.le_of_dvd hpos hdvd).trans hlt.le,
      hvi_sq, hcop.coprime_dvd_left hdvd⟩

private lemma pairwise_coprime_of_squarefree_prod {ι : Type*} [Fintype ι] {v : ι → ℕ}
    (hsq : Squarefree (∏ i, v i)) : Pairwise fun i j ↦ (v i).Coprime (v j) := by
  classical
  intro i j hij
  exact Nat.coprime_of_dvd fun p hp hpi hpj ↦ by
    have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hdvd_pair : v i * v j ∣ ∏ l, v l := by
      simpa [Finset.prod_pair hij] using Finset.prod_dvd_prod_of_subset _ _ v hsub
    exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hdvd_pair))

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ (v i).Coprime (v j)) :
    (∏ i ∈ s, v i).totient = ∏ i ∈ s, (v i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_at : (v a).Coprime (∏ i ∈ t, v i) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_at, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hcop : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one_dvd n
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_at : (f a).Coprime (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (hcop.mono (Finset.subset_insert a t))
        fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb))

private lemma sum_divisors_moebius (q : ℕ) :
    ∑ t ∈ q.divisors, (μ t : ℝ) = if q = 1 then 1 else 0 := by
  have h1 : (∑ t ∈ q.divisors, (μ t : ℝ)) =
      ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℝ) q) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
  rw [h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma moebius_sq_of_squarefree {u : ℕ} (hu : Squarefree u) :
    (μ u : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hu, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x hx ↦
          hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
      linarith
    linarith [ih fun i hi x hx ↦ hf i (Finset.mem_insert_of_mem hi) x hx]

private def matRowProd {r : ℕ} (M : Fin r × Fin r → ℕ) (i₁ : Fin r) : ℕ :=
  ∏ i₂ : Fin r, M (i₁, i₂)

private def matColProd {r : ℕ} (M : Fin r × Fin r → ℕ) (i₂ : Fin r) : ℕ :=
  ∏ i₁ : Fin r, M (i₁, i₂)

private def selbergMatFinset (r W R : ℕ) : Finset (Fin r × Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r × Fin r ↦ sqfreeCoprimeFinset W R)).filter
    (fun M ↦ Squarefree (∏ p : Fin r × Fin r, M p))

private def matEntryWt {r : ℕ} (diagWt : ℕ → ℝ) (p : Fin r × Fin r) (m : ℕ) : ℝ :=
  if p.1 = p.2 then diagWt m else (μ m : ℝ)

private lemma mem_selbergMatFinset_and_row_col_dvd_iff {r W R : ℕ}
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset r W R)
    (hv₂ : v₂ ∈ selbergSupportFinset r W R) (M : Fin r × Fin r → ℕ) :
    (M ∈ selbergMatFinset r W R ∧
      (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂)) ↔
      ∀ p : Fin r × Fin r, M p ∣ Nat.gcd (v₁ p.1) (v₂ p.2) := by
  have hv₁_iff := mem_selbergSupportFinset_iff.mp hv₁
  have hv₂_iff := mem_selbergSupportFinset_iff.mp hv₂
  have hv₂_pair : Pairwise fun j₁ j₂ ↦ (v₂ j₁).Coprime (v₂ j₂) :=
    pairwise_coprime_of_squarefree_prod hv₂_iff.2.1
  constructor
  · rintro ⟨_, hrow, hcol⟩ ⟨i₁, i₂⟩
    exact Nat.dvd_gcd
      ((Finset.dvd_prod_of_mem (fun j ↦ M (i₁, j)) (Finset.mem_univ i₂)).trans (hrow i₁))
      ((Finset.dvd_prod_of_mem (fun j ↦ M (j, i₂)) (Finset.mem_univ i₁)).trans (hcol i₂))
  · intro hdvd
    have hrow_dvd : ∀ i₁ : Fin r, matRowProd M i₁ ∣ v₁ i₁ := fun i₁ ↦ by
      unfold matRowProd
      refine prod_dvd_of_pairwise_coprime Finset.univ (fun i₂ ↦ M (i₁, i₂))
        (fun j₁ _ j₂ _ hne ↦ ?_)
        (fun i₂ _ ↦ (hdvd (i₁, i₂)).trans (Nat.gcd_dvd_left _ _))
      exact ((hv₂_pair hne).coprime_dvd_left
        ((hdvd (i₁, j₁)).trans (Nat.gcd_dvd_right _ _))).coprime_dvd_right
        ((hdvd (i₁, j₂)).trans (Nat.gcd_dvd_right _ _))
    have hprod_eq : (∏ p : Fin r × Fin r, M p) = ∏ i₁ : Fin r, matRowProd M i₁ := by
      rw [Fintype.prod_prod_type]; rfl
    have hprod_dvd : (∏ p : Fin r × Fin r, M p) ∣ ∏ i₁ : Fin r, v₁ i₁ := by
      rw [hprod_eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i₁ _ ↦ hrow_dvd i₁
    have hM_sq : Squarefree (∏ p : Fin r × Fin r, M p) :=
      hv₁_iff.2.1.squarefree_of_dvd hprod_dvd
    have hM_lt : (∏ p : Fin r × Fin r, M p) < R :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hv₁_iff.2.1.ne_zero) hprod_dvd).trans_lt hv₁_iff.1
    have hM_cop : (∏ p : Fin r × Fin r, M p).Coprime W :=
      hv₁_iff.2.2.coprime_dvd_left hprod_dvd
    have hM_mem : M ∈ selbergMatFinset r W R := by
      rw [selbergMatFinset, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun p ↦ mem_sqfreeCoprimeFinset_of_prod hM_lt hM_sq hM_cop p, hM_sq⟩
    have hM_pair : Pairwise fun p₁ p₂ ↦ (M p₁).Coprime (M p₂) :=
      pairwise_coprime_of_squarefree_prod hM_sq
    have hcol_dvd : ∀ i₂ : Fin r, matColProd M i₂ ∣ v₂ i₂ := fun i₂ ↦ by
      unfold matColProd
      exact prod_dvd_of_pairwise_coprime Finset.univ (fun i₁ ↦ M (i₁, i₂))
        (fun j₁ _ j₂ _ hne ↦ @hM_pair (j₁, i₂) (j₂, i₂) (fun h ↦ hne (congr_arg Prod.fst h)))
        (fun i₁ _ ↦ (hdvd (i₁, i₂)).trans (Nat.gcd_dvd_right _ _))
    exact ⟨hM_mem, hrow_dvd, hcol_dvd⟩

private lemma selbergQuadForm_eq_sum_mat {r W R : ℕ}
    (wt : (Fin r → ℕ) → ℝ) (den : ℕ → ℝ) (lcmKer : ℕ → ℕ → ℝ) (diagWt : ℕ → ℝ)
    (hlcm : ∀ {a b : ℕ}, a ∈ sqfreeCoprimeFinset W R → b ∈ sqfreeCoprimeFinset W R →
      lcmKer a b = (den a)⁻¹ * (den b)⁻¹ * ∑ u ∈ (Nat.gcd a b).divisors, diagWt u) :
    (∑ v₁ ∈ selbergSupportFinset r W R,
      ∑ v₂ ∈ selbergSupportFinset r W R,
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          wt v₁ * wt v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i)
        else 0) =
    ∑ M ∈ selbergMatFinset r W R,
      (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
        (∑ v₁ ∈ selbergSupportFinset r W R,
          if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt v₁ / ∏ i, den (v₁ i) else 0) *
        (∑ v₂ ∈ selbergSupportFinset r W R,
          if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt v₂ / ∏ i, den (v₂ i) else 0) := by
  have hpair_term : ∀ v₁ ∈ selbergSupportFinset r W R, ∀ v₂ ∈ selbergSupportFinset r W R,
      (if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
        wt v₁ * wt v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i)
      else 0) =
      ∑ M ∈ selbergMatFinset r W R,
        (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
          (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt v₁ / ∏ i, den (v₁ i) else 0) *
          (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt v₂ / ∏ i, den (v₂ i) else 0) := by
    intro v₁ hv₁ v₂ hv₂
    have hv₁_iff := mem_selbergSupportFinset_iff.mp hv₁
    have hv₂_iff := mem_selbergSupportFinset_iff.mp hv₂
    have hv₁_pi : ∀ i, v₁ i ∈ sqfreeCoprimeFinset W R :=
      fun i ↦ mem_sqfreeCoprimeFinset_of_prod hv₁_iff.1 hv₁_iff.2.1 hv₁_iff.2.2 i
    have hv₂_pi : ∀ i, v₂ i ∈ sqfreeCoprimeFinset W R :=
      fun i ↦ mem_sqfreeCoprimeFinset_of_prod hv₂_iff.1 hv₂_iff.2.1 hv₂_iff.2.2 i
    have hgcd_ne : ∀ p : Fin r × Fin r, Nat.gcd (v₁ p.1) (v₂ p.2) ≠ 0 := fun p ↦
      Nat.gcd_ne_zero_left (mem_sqfreeCoprimeFinset_iff.mp (hv₁_pi p.1)).2.2.1.ne_zero
    have hrhs_filter :
        (∑ M ∈ selbergMatFinset r W R,
          (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
            (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt v₁ / ∏ i, den (v₁ i) else 0) *
            (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt v₂ / ∏ i, den (v₂ i) else 0)) =
        (wt v₁ / ∏ i, den (v₁ i)) * (wt v₂ / ∏ i, den (v₂ i)) *
          ∑ M ∈ Fintype.piFinset (fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors),
            ∏ p : Fin r × Fin r, matEntryWt diagWt p (M p) := by
      have hite_combine : ∀ M ∈ selbergMatFinset r W R,
          (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
            (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt v₁ / ∏ i, den (v₁ i) else 0) *
            (if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt v₂ / ∏ i, den (v₂ i) else 0) =
          if (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂) then
            ((wt v₁ / ∏ i, den (v₁ i)) * (wt v₂ / ∏ i, den (v₂ i))) *
              ∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)
          else 0 := fun M _ ↦ by
        by_cases h1 : ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ <;>
          by_cases h2 : ∀ i₂, matColProd M i₂ ∣ v₂ i₂ <;> simp [h1, h2]; ring
      rw [Finset.sum_congr rfl hite_combine, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      have hset_eq : (selbergMatFinset r W R).filter
          (fun M ↦ (∀ i₁, matRowProd M i₁ ∣ v₁ i₁) ∧ (∀ i₂, matColProd M i₂ ∣ v₂ i₂)) =
          Fintype.piFinset (fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors) := by
        ext M
        rw [Finset.mem_filter, mem_selbergMatFinset_and_row_col_dvd_iff hv₁ hv₂ M,
          Fintype.mem_piFinset]
        exact forall_congr' fun p ↦ (Nat.mem_divisors.trans (and_iff_left (hgcd_ne p))).symm
      rw [hset_eq]
    rw [hrhs_filter,
      ← Finset.prod_univ_sum (t := fun p : Fin r × Fin r ↦ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors)
          (f := fun (p : Fin r × Fin r) (m : ℕ) ↦ matEntryWt diagWt p m)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin r × Fin r ↦ p.1 = p.2)]
    have hdiag_prod :
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2),
          ∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
        ∏ i : Fin r, ∑ u ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, diagWt u := by
      symm
      refine Finset.prod_nbij' (fun i ↦ (i, i)) Prod.fst
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
        (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2)
        (fun i _ ↦ by simp [matEntryWt])
    have hoff_prod :
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
          ∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then 1 else 0 := by
      have hoff_term : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
          (∑ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors, matEntryWt diagWt p m) =
            if (v₁ p.1).Coprime (v₂ p.2) then 1 else 0 := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hm_eq : ∀ m ∈ (Nat.gcd (v₁ p.1) (v₂ p.2)).divisors,
            matEntryWt diagWt p m = (μ m : ℝ) := fun m _ ↦ ite_eq_right hne
        rw [Finset.sum_congr rfl hm_eq, sum_divisors_moebius]
      rw [Finset.prod_congr rfl hoff_term]
      by_cases hcop : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
      · rw [ite_eq_left hcop]
        exact Finset.prod_eq_one fun p hp ↦ ite_eq_left (hcop p.1 p.2 (Finset.mem_filter.mp hp).2)
      · rw [ite_eq_right hcop]
        push Not at hcop
        rcases hcop with ⟨i₁, i₂, hne, hncop⟩
        exact Finset.prod_eq_zero
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩) (ite_eq_right hncop)
    rw [hdiag_prod, hoff_prod]
    by_cases hcop : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
    · rw [ite_eq_left hcop, ite_eq_left hcop, mul_one]
      have hlcm_prod : (∏ i : Fin r, lcmKer (v₁ i) (v₂ i)) =
          (∏ i : Fin r, (den (v₁ i))⁻¹) * (∏ i : Fin r, (den (v₂ i))⁻¹) *
            ∏ i : Fin r, ∑ u ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, diagWt u := by
        have hlcm_i : ∀ i ∈ (Finset.univ : Finset (Fin r)), lcmKer (v₁ i) (v₂ i) =
            ((den (v₁ i))⁻¹ * (den (v₂ i))⁻¹) *
              ∑ u ∈ (Nat.gcd (v₁ i) (v₂ i)).divisors, diagWt u :=
          fun i _ ↦ hlcm (hv₁_pi i) (hv₂_pi i)
        rw [Finset.prod_congr rfl hlcm_i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rw [hlcm_prod, div_eq_mul_inv, div_eq_mul_inv, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib]
      ring
    · simp [hcop]
  have hsum_v1 : ∀ v₁ ∈ selbergSupportFinset r W R,
      (∑ v₂ ∈ selbergSupportFinset r W R,
        if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          wt v₁ * wt v₂ * ∏ i : Fin r, lcmKer (v₁ i) (v₂ i)
        else 0) =
      ∑ M ∈ selbergMatFinset r W R,
        (∏ p : Fin r × Fin r, matEntryWt diagWt p (M p)) *
          (if ∀ i₁, matRowProd M i₁ ∣ v₁ i₁ then wt v₁ / ∏ i, den (v₁ i) else 0) *
          (∑ v₂ ∈ selbergSupportFinset r W R,
            if ∀ i₂, matColProd M i₂ ∣ v₂ i₂ then wt v₂ / ∏ i, den (v₂ i) else 0) := by
    intro v₁ hv₁
    rw [Finset.sum_congr rfl (hpair_term v₁ hv₁), Finset.sum_comm]
    exact Finset.sum_congr rfl fun M _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hsum_v1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]

private def isDiagMat {r : ℕ} (M : Fin r × Fin r → ℕ) : Prop :=
  ∀ p : Fin r × Fin r, p.1 ≠ p.2 → M p = 1

private instance instDecidableIsDiagMat {r : ℕ} (M : Fin r × Fin r → ℕ) :
    Decidable (isDiagMat M) := by
  unfold isDiagMat; infer_instance

private def tupleToDiagMat {r : ℕ} (u : Fin r → ℕ) (p : Fin r × Fin r) : ℕ :=
  if p.1 = p.2 then u p.1 else 1

private lemma tupleToDiagMat_rowProd {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    matRowProd (tupleToDiagMat u) i = u i := by
  unfold matRowProd tupleToDiagMat
  rw [Finset.prod_eq_single i (fun j _ hji ↦ ite_eq_right hji.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]

private lemma tupleToDiagMat_colProd {r : ℕ} (u : Fin r → ℕ) (i : Fin r) :
    matColProd (tupleToDiagMat u) i = u i := by
  unfold matColProd tupleToDiagMat
  rw [Finset.prod_eq_single i (fun j _ hji ↦ ite_eq_right hji)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]

private lemma tupleToDiagMat_prod_entryWt {r : ℕ} (diagWt : ℕ → ℝ) (u : Fin r → ℕ) :
    (∏ p : Fin r × Fin r, matEntryWt diagWt p (tupleToDiagMat u p)) =
      ∏ i : Fin r, diagWt (u i) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin r × Fin r ↦ p.1 = p.2)]
  have hoff : (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ ¬ p.1 = p.2),
      matEntryWt diagWt p (tupleToDiagMat u p)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      simp [matEntryWt, tupleToDiagMat, hne]
  rw [hoff, mul_one]
  symm
  exact Finset.prod_nbij' (fun i ↦ (i, i)) Prod.fst
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
    (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2)
    (fun _ _ ↦ by simp [matEntryWt, tupleToDiagMat])

private lemma sum_diag_selbergMatFinset {r W R : ℕ} (hR : 1 ≤ R)
    (term : (Fin r × Fin r → ℕ) → ℝ) :
    (∑ M ∈ (selbergMatFinset r W R).filter isDiagMat, term M) =
      ∑ u ∈ (Fintype.piFinset (fun _ : Fin r ↦ sqfreeCoprimeFinset W R)).filter
        (fun u ↦ Squarefree (∏ i, u i)), term (tupleToDiagMat u) := by
  have hprod_diag : ∀ u : Fin r → ℕ,
      (∏ p : Fin r × Fin r, tupleToDiagMat u p) = ∏ i : Fin r, u i := fun u ↦ by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ tupleToDiagMat_rowProd u i
  have hleft : ∀ M ∈ (selbergMatFinset r W R).filter isDiagMat,
      tupleToDiagMat (fun i ↦ M (i, i)) = M := by
    intro M hM
    have hdiag := (Finset.mem_filter.mp hM).2
    ext p
    by_cases hp : p.1 = p.2
    · rcases p with ⟨i, j⟩; dsimp at hp; subst hp; simp [tupleToDiagMat]
    · simp [tupleToDiagMat, hp, hdiag p hp]
  refine Finset.sum_nbij' (fun M i ↦ M (i, i)) tupleToDiagMat ?_ ?_ hleft
    (fun u _ ↦ by ext i; simp [tupleToDiagMat]) (fun M hM ↦ by rw [hleft M hM])
  · intro M hM
    have heq := hleft M hM
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hM).1 with ⟨hM_pi, hM_sq⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i ↦ Fintype.mem_piFinset.mp hM_pi (i, i), by rwa [← hprod_diag, heq]⟩
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_pi, hu_sq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦ ?_,
      by rwa [hprod_diag]⟩, fun p hp ↦ ite_eq_right hp⟩
    by_cases hp : p.1 = p.2
    · rw [tupleToDiagMat, ite_eq_left hp]; exact Fintype.mem_piFinset.mp hu_pi p.1
    · rw [tupleToDiagMat, ite_eq_right hp]; exact one_mem_sqfreeCoprimeFinset hR

private lemma card_diag_fin_prod (r : ℕ) :
    (Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2)).card = r := by
  refine (Finset.card_nbij' Prod.fst (fun i ↦ (i, i))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2) (fun _ _ ↦ rfl)).trans ?_
  simp

private lemma sum_offDiag_selbergMatFinset_abs_le {r W R : ℕ}
    {term : (Fin r × Fin r → ℕ) → ℝ} {dMaj oMaj : ℕ → ℝ} {K D_bd O_bd E_bd : ℝ}
    (hK : 0 ≤ K) (hD_nn : 0 ≤ D_bd) (hO_one : 1 ≤ O_bd) (hE_nn : 0 ≤ E_bd)
    (hd_nn : ∀ s ∈ sqfreeCoprimeFinset W R, 0 ≤ dMaj s)
    (ho_nn : ∀ s ∈ sqfreeCoprimeFinset W R, 0 ≤ oMaj s)
    (hD : ∑ u ∈ sqfreeCoprimeFinset W R, dMaj u ≤ D_bd)
    (hO : ∑ s ∈ sqfreeCoprimeFinset W R, oMaj s ≤ O_bd)
    (hE : ∑ s ∈ (sqfreeCoprimeFinset W R).erase 1, oMaj s ≤ E_bd)
    (hterm : ∀ M ∈ selbergMatFinset r W R,
      |term M| ≤ K * ∏ p : Fin r × Fin r, if p.1 = p.2 then dMaj (M p) else oMaj (M p)) :
    (∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), |term M|) ≤
      ((r : ℝ) ^ 2) * K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
  classical
  set S := sqfreeCoprimeFinset W R
  let maj : (Fin r × Fin r → ℕ) → ℝ :=
    fun M ↦ K * ∏ p : Fin r × Fin r, if p.1 = p.2 then dMaj (M p) else oMaj (M p)
  let boxAt (p₀ : Fin r × Fin r) : Finset (Fin r × Fin r → ℕ) :=
    if p₀.1 ≠ p₀.2 then
      Fintype.piFinset (fun p ↦ if p = p₀ then S.erase 1 else S)
    else ∅
  have hsub : (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M) ⊆
      Finset.univ.biUnion boxAt := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hM_mem, hnot⟩
    have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM_mem).1
    unfold isDiagMat at hnot
    push Not at hnot
    rcases hnot with ⟨p₀, hp₀_ne, hMp₀⟩
    refine Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, ?_⟩
    dsimp [boxAt]; rw [ite_eq_left hp₀_ne, Fintype.mem_piFinset]
    intro p
    by_cases hp : p = p₀
    · subst hp; rw [ite_eq_left rfl]; exact Finset.mem_erase.mpr ⟨hMp₀, hM_pi p⟩
    · rw [ite_eq_right hp]; exact hM_pi p
  have hmaj_nn : ∀ p₀ ∈ (Finset.univ : Finset (Fin r × Fin r)), ∀ M ∈ boxAt p₀, 0 ≤ maj M := by
    intro p₀ _ M hM
    dsimp [boxAt] at hM
    by_cases hp₀ : p₀.1 ≠ p₀.2
    · rw [ite_eq_left hp₀, Fintype.mem_piFinset] at hM
      refine mul_nonneg hK (Finset.prod_nonneg fun p _ ↦ ?_)
      have hMpS : M p ∈ S := by
        have hp_mem := hM p
        by_cases hp : p = p₀
        · subst hp; exact (Finset.mem_erase.mp (by simpa using hp_mem)).2
        · simpa [hp] using hp_mem
      by_cases hdiag : p.1 = p.2
      · rw [ite_eq_left hdiag]; exact hd_nn _ hMpS
      · rw [ite_eq_right hdiag]; exact ho_nn _ hMpS
    · simp [hp₀] at hM
  have hbox_le : ∀ p₀ ∈ (Finset.univ : Finset (Fin r × Fin r)),
      ∑ M ∈ boxAt p₀, maj M ≤ K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
    intro p₀ _
    dsimp [boxAt]
    by_cases hp₀ : p₀.1 ≠ p₀.2
    · rw [ite_eq_left hp₀]
      dsimp [maj]
      rw [← Finset.mul_sum,
        ← Finset.prod_univ_sum
          (t := fun p : Fin r × Fin r ↦ if p = p₀ then S.erase 1 else S)
          (f := fun (p : Fin r × Fin r) (m : ℕ) ↦ if p.1 = p.2 then dMaj m else oMaj m)]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ p₀)]
      have hp₀_val : (∑ m ∈ (if p₀ = p₀ then S.erase 1 else S),
          if p₀.1 = p₀.2 then dMaj m else oMaj m) = ∑ m ∈ S.erase 1, oMaj m := by
        simp [hp₀]
      rw [hp₀_val]
      set Rest := (Finset.univ : Finset (Fin r × Fin r)).erase p₀
      rw [← Finset.prod_filter_mul_prod_filter_not Rest (fun p ↦ p.1 = p.2)]
      have hRest_diag :
          (∏ p ∈ Rest.filter (fun p ↦ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = (∑ u ∈ S, dMaj u) ^ r := by
        have hflt : Rest.filter (fun p ↦ p.1 = p.2) =
            Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2) := by
          ext p
          simp only [Rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hp₀ (heq ▸ h), h⟩⟩
        have hcongr : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 = p.2),
            (∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = ∑ u ∈ S, dMaj u := by
          intro p hp
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          have hne_p₀ : p ≠ p₀ := fun h ↦ hp₀ (by rw [← h]; exact heq)
          simp [heq, hne_p₀]
        rw [hflt, Finset.prod_congr rfl hcongr, Finset.prod_const, card_diag_fin_prod]
      have hRest_off :
          (∏ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) ≤ O_bd ^ (r * r) := by
        have hcongr : ∀ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            (∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) = ∑ s ∈ S, oMaj s := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpR, hne⟩
          simp [hne, (Finset.mem_erase.mp hpR).1]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        have hcard_le : (Rest.filter (fun p ↦ ¬ p.1 = p.2)).card ≤ r * r :=
          (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
        exact (pow_le_pow_left₀ (Finset.sum_nonneg fun s hs ↦ ho_nn s hs) hO _).trans
          (pow_le_pow_right₀ hO_one hcard_le)
      have hD_pow : (∑ u ∈ S, dMaj u) ^ r ≤ D_bd ^ r :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun u hu ↦ hd_nn u hu) hD r
      have h2_nn : 0 ≤ ∏ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
          ∑ m ∈ (if p = p₀ then S.erase 1 else S),
            if p.1 = p.2 then dMaj m else oMaj m :=
        Finset.prod_nonneg fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpR, hne⟩
          rw [ite_eq_right (Finset.mem_erase.mp hpR).1]
          exact Finset.sum_nonneg fun s hs ↦ by rw [ite_eq_right hne]; exact ho_nn s hs
      have h3_nn : 0 ≤ ∑ m ∈ S.erase 1, oMaj m :=
        Finset.sum_nonneg fun s hs ↦ ho_nn s (Finset.mem_erase.mp hs).2
      rw [hRest_diag]
      have hO_pow_nn : 0 ≤ O_bd ^ (r * r) := pow_nonneg (zero_le_one.trans hO_one) _
      have hprod3 : ((∑ u ∈ S, dMaj u) ^ r *
          ∏ p ∈ Rest.filter (fun p ↦ ¬ p.1 = p.2),
            ∑ m ∈ (if p = p₀ then S.erase 1 else S),
              if p.1 = p.2 then dMaj m else oMaj m) *
          (∑ m ∈ S.erase 1, oMaj m) ≤ (D_bd ^ r * O_bd ^ (r * r)) * E_bd :=
        mul_le_mul (mul_le_mul hD_pow hRest_off h2_nn (pow_nonneg hD_nn r)) hE h3_nn
          (mul_nonneg (pow_nonneg hD_nn r) hO_pow_nn)
      calc K * (((∑ u ∈ S, dMaj u) ^ r * _) * ∑ m ∈ S.erase 1, oMaj m)
          ≤ K * ((D_bd ^ r * O_bd ^ (r * r)) * E_bd) := mul_le_mul_of_nonneg_left hprod3 hK
        _ = K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by ring
    · rw [ite_eq_right hp₀, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK hE_nn) (pow_nonneg hD_nn r))
        (pow_nonneg (zero_le_one.trans hO_one) _)
  calc ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), |term M|
      ≤ ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), maj M :=
        Finset.sum_le_sum fun M hM ↦ hterm M (Finset.mem_filter.mp hM).1
    _ ≤ ∑ M ∈ Finset.univ.biUnion boxAt, maj M :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun M hM _ ↦ by
          rcases Finset.mem_biUnion.mp hM with ⟨p₀, hp₀, hMp₀⟩
          exact hmaj_nn p₀ hp₀ M hMp₀
    _ ≤ ∑ p₀ : Fin r × Fin r, ∑ M ∈ boxAt p₀, maj M :=
        sum_biUnion_le_sum_of_nonneg Finset.univ boxAt hmaj_nn
    _ ≤ ∑ _p₀ : Fin r × Fin r, (K * E_bd * D_bd ^ r * O_bd ^ (r * r)) :=
        Finset.sum_le_sum hbox_le
    _ = ((r : ℝ) ^ 2) * K * E_bd * D_bd ^ r * O_bd ^ (r * r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

private lemma mat_row_col_totient_eq {r W R : ℕ} {M : Fin r × Fin r → ℕ}
    (hM : M ∈ selbergMatFinset r W R) :
    (∀ i₁, (matRowProd M i₁).totient = ∏ i₂, (M (i₁, i₂)).totient) ∧
      (∀ i₂, (matColProd M i₂).totient = ∏ i₁, (M (i₁, i₂)).totient) := by
  have hM_pair := pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hM).2
  refine ⟨fun i₁ ↦ totient_finset_prod_of_pairwise_coprime Finset.univ (fun i₂ ↦ M (i₁, i₂))
      fun j₁ _ j₂ _ hne ↦ @hM_pair (i₁, j₁) (i₁, j₂) (fun h ↦ hne (congr_arg Prod.snd h)),
    fun i₂ ↦ totient_finset_prod_of_pairwise_coprime Finset.univ (fun i₁ ↦ M (i₁, i₂))
      fun j₁ _ j₂ _ hne ↦ @hM_pair (j₁, i₂) (j₂, i₂) (fun h ↦ hne (congr_arg Prod.fst h))⟩

private lemma mat_row_col_pos {r W R : ℕ} {M : Fin r × Fin r → ℕ}
    (hM : M ∈ selbergMatFinset r W R) :
    (∀ i₁, 1 ≤ matRowProd M i₁) ∧ (∀ i₂, 1 ≤ matColProd M i₂) := by
  have hM_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1
  have hpos : ∀ p, 1 ≤ M p := fun p ↦ (mem_sqfreeCoprimeFinset_iff.mp (hM_pi p)).1
  exact ⟨fun i₁ ↦ Finset.one_le_prod fun i₂ _ ↦ hpos (i₁, i₂),
    fun i₂ ↦ Finset.one_le_prod fun i₁ _ ↦ hpos (i₁, i₂)⟩

private lemma two_dvd_of_two_le_and_primes {B₀ W : ℕ} (hB₀ : 9 ≤ B₀) (hW : 2 ≤ W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) : 2 ∣ W :=
  Nat.dvd_of_mem_primeFactors
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hW_primes 2 Nat.prime_two (by omega), by omega⟩)

/-! ### 2. Upper bound for the $S_1$ quadratic form -/

private noncomputable def s1MatTerm (r W R : ℕ) (y : (Fin r → ℕ) → ℝ)
    (M : Fin r × Fin r → ℕ) : ℝ :=
  (∏ p : Fin r × Fin r, matEntryWt (fun u ↦ (u.totient : ℝ)) p (M p)) *
    selbergS1LinearForm W R y (matRowProd M) *
    selbergS1LinearForm W R y (matColProd M)

private lemma s1MatTerm_abs_le {r W R : ℕ} {y : (Fin r → ℕ) → ℝ}
    (hy_supp : ∀ a, y a ≠ 0 → (∏ i, a i) < R ∧ Squarefree (∏ i, a i) ∧ (∏ i, a i).Coprime W)
    (hy_bounds : ∀ a, 0 ≤ y a ∧ y a ≤ 1) {M : Fin r × Fin r → ℕ}
    (hM : M ∈ selbergMatFinset r W R) :
    |s1MatTerm r W R y M| ≤ 1 * ∏ p : Fin r × Fin r,
      if p.1 = p.2 then ((M p).totient : ℝ)⁻¹ else (((M p).totient : ℝ)⁻¹) ^ 2 := by
  obtain ⟨hrow_tot, hcol_tot⟩ := mat_row_col_totient_eq hM
  obtain ⟨hrow_pos, hcol_pos⟩ := mat_row_col_pos hM
  have hlin_le : ∀ {a : Fin r → ℕ}, (∀ i, 1 ≤ a i) →
      |selbergS1LinearForm W R y a| ≤ ∏ i : Fin r, ((a i).totient : ℝ)⁻¹ := fun {a} ha_pos ↦ by
    have hy_abs : |y a| ≤ 1 := abs_le.mpr ⟨by linarith [(hy_bounds a).1], (hy_bounds a).2⟩
    rw [selbergS1LinearForm_eq hy_supp ha_pos, abs_mul, Finset.abs_prod]
    calc (∏ i : Fin r, |(μ (a i) : ℝ) / ((a i).totient : ℝ)|) * |y a|
        ≤ (∏ i : Fin r, |(μ (a i) : ℝ) / ((a i).totient : ℝ)|) * 1 :=
          mul_le_mul_of_nonneg_left hy_abs (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ ∏ i : Fin r, ((a i).totient : ℝ)⁻¹ := by
          rw [mul_one]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
          have htot_nn : |((a i).totient : ℝ)| = ((a i).totient : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_div, htot_nn, div_eq_mul_inv]
          have hm1 : |(μ (a i) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
            (one_mul _)
  have hrow_prod : (∏ i₁ : Fin r, ((matRowProd M i₁).totient : ℝ)⁻¹) =
      ∏ p : Fin r × Fin r, ((M p).totient : ℝ)⁻¹ := by
    simp_rw [hrow_tot, Nat.cast_prod, ← Finset.prod_inv_distrib]
    rw [Fintype.prod_prod_type]
  have hcol_prod : (∏ i₂ : Fin r, ((matColProd M i₂).totient : ℝ)⁻¹) =
      ∏ p : Fin r × Fin r, ((M p).totient : ℝ)⁻¹ := by
    simp_rw [hcol_tot, Nat.cast_prod, ← Finset.prod_inv_distrib]
    rw [Fintype.prod_prod_type_right]
  unfold s1MatTerm
  rw [one_mul, abs_mul, abs_mul, Finset.abs_prod]
  have hr_le := (hlin_le hrow_pos).trans_eq hrow_prod
  have hc_le := (hlin_le hcol_pos).trans_eq hcol_prod
  have hprod_nn : 0 ≤ ∏ p : Fin r × Fin r, ((M p).totient : ℝ)⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  calc (∏ p : Fin r × Fin r, |matEntryWt (fun u ↦ (u.totient : ℝ)) p (M p)|) *
        |selbergS1LinearForm W R y (matRowProd M)| *
        |selbergS1LinearForm W R y (matColProd M)|
      ≤ (∏ p : Fin r × Fin r, |matEntryWt (fun u ↦ (u.totient : ℝ)) p (M p)|) *
          (∏ p : Fin r × Fin r, ((M p).totient : ℝ)⁻¹) *
          (∏ p : Fin r × Fin r, ((M p).totient : ℝ)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_le
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hc_le (abs_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hprod_nn)
    _ = ∏ p : Fin r × Fin r,
          |matEntryWt (fun u ↦ (u.totient : ℝ)) p (M p)| *
            ((M p).totient : ℝ)⁻¹ * ((M p).totient : ℝ)⁻¹ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p : Fin r × Fin r,
          if p.1 = p.2 then ((M p).totient : ℝ)⁻¹ else (((M p).totient : ℝ)⁻¹) ^ 2 := by
        refine Finset.prod_le_prod₀
          (fun _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
          fun p _ ↦ ?_
        have hMp := mem_sqfreeCoprimeFinset_iff.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1 p)
        have htot_ne : ((M p).totient : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hMp.1).ne'
        by_cases hp : p.1 = p.2
        · have htot_abs : |((M p).totient : ℝ)| = ((M p).totient : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          simp only [matEntryWt, hp, ↓reduceIte, htot_abs]
          rw [mul_inv_cancel₀ htot_ne, one_mul]
        · simp only [matEntryWt, hp, ↓reduceIte]
          have hm1 : |(μ (M p) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hinv_nn : 0 ≤ ((M p).totient : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          nlinarith [sq_nonneg (((M p).totient : ℝ)⁻¹)]

/-- Upper bound on the $(d + 1)$-dimensional cross-coprime $S_1$ Selberg quadratic form:
diagonalization via $(d + 1) \times (d + 1)$ gcd matrices yields the main diagonal form plus an
$O_d((B_0 - 1)^{-1} S_W(R)^{d + 1})$ off-diagonal remainder. -/
theorem selbergS1QuadForm_le (d : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {B₀ W R : ℕ}, 9 ≤ B₀ → 2 ≤ W → 1 ≤ R →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∀ {y : (Fin (d + 1) → ℕ) → ℝ},
          (∀ r, y r ≠ 0 →
            (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
          (∀ r, 0 ≤ y r ∧ y r ≤ 1) →
          (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
            ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
              if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
                selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
                  ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
              else 0) ≤
            (∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ sqfreeCoprimeFinset W R),
              (y u) ^ 2 / ∏ i : Fin (d + 1), ((u i).totient : ℝ)) +
              C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) := by
  let r := d + 1
  have hr_pos : 0 < (r : ℝ) := by positivity
  refine ⟨2 * ((r : ℝ) ^ 2) * (3 : ℝ) ^ (r * r),
    mul_pos (mul_pos (by norm_num) (pow_pos hr_pos 2)) (pow_pos (by norm_num) _),
    fun {B₀ W R} hB₀ hW hR hW_primes {y} hy_supp hy_bounds ↦ ?_⟩
  have h2W : 2 ∣ W := two_dvd_of_two_le_and_primes hB₀ hW hW_primes
  have hlhs_rw :
      (∑ v₁ ∈ selbergSupportFinset r W R,
        ∑ v₂ ∈ selbergSupportFinset r W R,
          if ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
            selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
              ∏ i : Fin r, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
          else 0) =
      ∑ M ∈ selbergMatFinset r W R, s1MatTerm r W R y M := by
    have hdiv : ∀ v₁ v₂ : Fin r → ℕ,
        selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
          (∏ i : Fin r, (Nat.lcm (v₁ i) (v₂ i) : ℝ)) =
        selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
          ∏ i : Fin r, ((Nat.lcm (v₁ i) (v₂ i) : ℝ))⁻¹ := fun v₁ v₂ ↦ by
      rw [div_eq_mul_inv, Finset.prod_inv_distrib]
    simp_rw [hdiv]
    rw [selbergQuadForm_eq_sum_mat (r := r) (W := W) (R := R)
      (selbergTupleLambda W R y) (fun n ↦ (n : ℝ))
      (fun a b ↦ ((Nat.lcm a b : ℕ) : ℝ)⁻¹) (fun u ↦ (u.totient : ℝ))
      (fun ha hb ↦ inv_lcm_eq_sum_dvd_gcd
        (mem_sqfreeCoprimeFinset_iff.mp ha).2.2.1.ne_zero
        (mem_sqfreeCoprimeFinset_iff.mp hb).2.2.1.ne_zero)]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [s1MatTerm, selbergS1LinearForm_def, selbergS1LinearForm_def]
  rw [hlhs_rw, ← Finset.sum_filter_add_sum_filter_not (selbergMatFinset r W R) isDiagMat]
  have hdiag_le : ∑ M ∈ (selbergMatFinset r W R).filter isDiagMat, s1MatTerm r W R y M ≤
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r ↦ sqfreeCoprimeFinset W R),
        (y u) ^ 2 / ∏ i : Fin r, ((u i).totient : ℝ) := by
    rw [sum_diag_selbergMatFinset hR (s1MatTerm r W R y)]
    have hcongr : ∀ u ∈ (Fintype.piFinset (fun _ : Fin r ↦ sqfreeCoprimeFinset W R)).filter
        (fun u ↦ Squarefree (∏ i, u i)),
        s1MatTerm r W R y (tupleToDiagMat u) =
          (y u) ^ 2 / ∏ i : Fin r, ((u i).totient : ℝ) := by
      intro u hu
      have hu_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
      unfold s1MatTerm
      rw [tupleToDiagMat_prod_entryWt,
        show matRowProd (tupleToDiagMat u) = u from funext (tupleToDiagMat_rowProd u),
        show matColProd (tupleToDiagMat u) = u from funext (tupleToDiagMat_colProd u),
        selbergS1LinearForm_eq hy_supp (fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).1)]
      have hprod_ne : (∏ i : Fin r, ((u i).totient : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr
          (Nat.totient_pos.mpr (mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).1).ne'
      have hmu_sq : (∏ i : Fin r, (μ (u i) : ℝ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun i _ ↦
          moebius_sq_of_squarefree (mem_sqfreeCoprimeFinset_iff.mp (hu_pi i)).2.2.1
      rw [Finset.prod_div_distrib]
      calc (∏ i : Fin r, ((u i).totient : ℝ)) *
            (((∏ i, (μ (u i) : ℝ)) / ∏ i, ((u i).totient : ℝ)) * y u) *
            (((∏ i, (μ (u i) : ℝ)) / ∏ i, ((u i).totient : ℝ)) * y u)
          = ((∏ i : Fin r, (μ (u i) : ℝ)) ^ 2 * (y u) ^ 2) *
              ((∏ i, ((u i).totient : ℝ)) / (∏ i, ((u i).totient : ℝ)) ^ 2) := by ring
        _ = (y u) ^ 2 / ∏ i : Fin r, ((u i).totient : ℝ) := by
            rw [hmu_sq, one_mul]; field_simp [hprod_ne]
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
      div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hoff_le :
      ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), s1MatTerm r W R y M ≤
        (2 * ((r : ℝ) ^ 2) * (3 : ℝ) ^ (r * r)) / ((B₀ : ℝ) - 1) *
          (sqfreeTotientSum W (R : ℝ)) ^ r := by
    have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
    have hG_eq : ∑ u ∈ sqfreeCoprimeFinset W R, ((u.totient : ℝ)⁻¹) =
        sqfreeTotientSum W (R : ℝ) := by rw [sqfreeTotientSum_def, Nat.floor_natCast]
    calc ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), s1MatTerm r W R y M
        ≤ ∑ M ∈ (selbergMatFinset r W R).filter (fun M ↦ ¬ isDiagMat M), |s1MatTerm r W R y M| :=
          Finset.sum_le_sum fun M _ ↦ le_abs_self _
      _ ≤ ((r : ℝ) ^ 2) * 1 * (2 / ((B₀ : ℝ) - 1)) *
            (sqfreeTotientSum W (R : ℝ)) ^ r * (3 : ℝ) ^ (r * r) :=
          sum_offDiag_selbergMatFinset_abs_le zero_le_one (sqfreeTotientSum_nonneg W _)
            (by norm_num) (div_nonneg (by norm_num) (by linarith))
            (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ _ ↦ sq_nonneg _)
            hG_eq.le (sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W)
            (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (by omega) hW_primes)
            (fun M hM ↦ s1MatTerm_abs_le hy_supp hy_bounds hM)
      _ = (2 * ((r : ℝ) ^ 2) * (3 : ℝ) ^ (r * r)) / ((B₀ : ℝ) - 1) *
            (sqfreeTotientSum W (R : ℝ)) ^ r := by ring
  dsimp only [r] at hdiag_le hoff_le ⊢
  linarith

/-! ### 3. Lower bound for the $S_2$ quadratic form -/

private noncomputable def s2MatTerm {d : ℕ} (W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (j : Fin (d + 1)) (M : Fin d × Fin d → ℕ) : ℝ :=
  (∏ p : Fin d × Fin d, matEntryWt (fun u ↦ (totientShiftTwo u : ℝ)) p (M p)) *
    selbergS2LinearForm W R y j (matRowProd M) *
    selbergS2LinearForm W R y j (matColProd M)

private lemma abs_sum_snoc_div_totient_le {d W R : ℕ} {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1) (v : Fin d → ℕ) :
    |∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc v r₀) / (r₀.totient : ℝ)| ≤
      sqfreeTotientSum W (R : ℝ) := by
  have hnn : 0 ≤ ∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc v r₀) / (r₀.totient : ℝ) :=
    Finset.sum_nonneg fun r₀ _ ↦ div_nonneg (hy_bounds _).1 (Nat.cast_nonneg _)
  rw [abs_of_nonneg hnn, sqfreeTotientSum_def, Nat.floor_natCast]
  refine Finset.sum_le_sum fun r₀ _ ↦ ?_
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (hy_bounds _).2 (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (one_mul _)

private lemma abs_selbergS2LinearForm_le {d W R : ℕ} (h2W : 2 ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1)
    (hy_symm : ∀ (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ),
      y (j.insertNth r₀ u') = y (Fin.snoc u' r₀))
    (j : Fin (d + 1)) {a' : Fin d → ℕ} (ha'_pos : ∀ i, 1 ≤ a' i) :
    |selbergS2LinearForm W R y j a'| ≤
      ((3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ)) *
        ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 := by
  rw [selbergS2LinearForm_eq hy_supp hy_symm j ha'_pos, abs_mul, Finset.abs_prod]
  have ha_le : (∏ i : Fin d, |(μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2|) ≤
      ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have ha_nn : |(a' i : ℝ)| = (a' i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hden_nn : |((a' i).totient : ℝ) ^ 2| = ((a' i).totient : ℝ) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_div, abs_mul, ha_nn, hden_nn]
    have hm1 : |(μ (a' i) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _)).trans_eq (one_mul _)) (sq_nonneg _)
  have hm_le :
      |∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
        (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ sqfreeCoprimeFinset W R,
            y (Fin.snoc (fun i ↦ a' i * m' i) r₀) / (r₀.totient : ℝ)| ≤
      (3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
        |(∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ sqfreeCoprimeFinset W R,
            y (Fin.snoc (fun i ↦ a' i * m' i) r₀) / (r₀.totient : ℝ)| ≤
        (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * sqfreeTotientSum W (R : ℝ) := by
      intro m' _
      rw [abs_mul, Finset.abs_prod]
      have hp_le : (∏ i : Fin d, |(μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2|) ≤
          ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have hden_nn : |((m' i).totient : ℝ) ^ 2| = ((m' i).totient : ℝ) ^ 2 :=
          abs_of_nonneg (sq_nonneg _)
        rw [abs_div, hden_nn, inv_pow, div_eq_mul_inv]
        have hm1 : |(μ (m' i) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (sq_nonneg _))).trans_eq (one_mul _)
      exact mul_le_mul hp_le (abs_sum_snoc_div_totient_le hy_bounds _) (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R), _
        ≤ ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
            (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * sqfreeTotientSum W (R : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ s ∈ sqfreeCoprimeFinset W R, ((s.totient : ℝ)⁻¹) ^ 2) ^ d *
            sqfreeTotientSum W (R : ℝ) := by
          rw [← Finset.sum_mul,
            Finset.sum_prod_piFinset (sqfreeCoprimeFinset W R)
              (fun (_ : Fin d) (s : ℕ) ↦ ((s.totient : ℝ)⁻¹) ^ 2),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W) d)
            (sqfreeTotientSum_nonneg W _)
  calc (∏ i : Fin d, |(μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2|) * _
      ≤ (∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
          ((3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ)) :=
        mul_le_mul ha_le hm_le (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = ((3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ)) *
          ∏ i : Fin d, (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2 := mul_comm _ _

private lemma s2MatTerm_abs_le {d W R : ℕ} (h2W : 2 ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1)
    (hy_symm : ∀ (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ),
      y (j.insertNth r₀ u') = y (Fin.snoc u' r₀))
    (j : Fin (d + 1)) {M : Fin d × Fin d → ℕ} (hM : M ∈ selbergMatFinset d W R) :
    |s2MatTerm W R y j M| ≤
      ((9 : ℝ) ^ d * (sqfreeTotientSum W (R : ℝ)) ^ 2) *
        ∏ p : Fin d × Fin d,
          if p.1 = p.2 then (totientShiftTwo (M p) : ℝ) * (M p : ℝ) ^ 2 / ((M p).totient : ℝ) ^ 4
          else (M p : ℝ) ^ 2 / ((M p).totient : ℝ) ^ 4 := by
  obtain ⟨hrow_tot, hcol_tot⟩ := mat_row_col_totient_eq hM
  obtain ⟨hrow_pos, hcol_pos⟩ := mat_row_col_pos hM
  have hrow_eq : (∏ i₁ : Fin d, (matRowProd M i₁ : ℝ) / ((matRowProd M i₁).totient : ℝ) ^ 2) =
      ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2 := by
    have h1 : ∀ i₁ : Fin d, (matRowProd M i₁ : ℝ) / ((matRowProd M i₁).totient : ℝ) ^ 2 =
        ∏ i₂ : Fin d, (M (i₁, i₂) : ℝ) / ((M (i₁, i₂)).totient : ℝ) ^ 2 := fun i₁ ↦ by
      rw [hrow_tot i₁]; unfold matRowProd
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_div_distrib]
    simp_rw [h1]; rw [Fintype.prod_prod_type]
  have hcol_eq : (∏ i₂ : Fin d, (matColProd M i₂ : ℝ) / ((matColProd M i₂).totient : ℝ) ^ 2) =
      ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2 := by
    have h1 : ∀ i₂ : Fin d, (matColProd M i₂ : ℝ) / ((matColProd M i₂).totient : ℝ) ^ 2 =
        ∏ i₁ : Fin d, (M (i₁, i₂) : ℝ) / ((M (i₁, i₂)).totient : ℝ) ^ 2 := fun i₂ ↦ by
      rw [hcol_tot i₂]; unfold matColProd
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_div_distrib]
    simp_rw [h1]; rw [Fintype.prod_prod_type_right]
  set C := (3 : ℝ) ^ d * sqfreeTotientSum W (R : ℝ)
  have hC_nn : 0 ≤ C := mul_nonneg (pow_nonneg (by norm_num) d) (sqfreeTotientSum_nonneg W _)
  have hr_le : |selbergS2LinearForm W R y j (matRowProd M)| ≤
      C * ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2 :=
    (abs_selbergS2LinearForm_le h2W hy_supp hy_bounds hy_symm j hrow_pos).trans_eq
      (by rw [hrow_eq])
  have hc_le : |selbergS2LinearForm W R y j (matColProd M)| ≤
      C * ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2 :=
    (abs_selbergS2LinearForm_le h2W hy_supp hy_bounds hy_symm j hcol_pos).trans_eq
      (by rw [hcol_eq])
  have hP_nn : 0 ≤ ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  unfold s2MatTerm
  rw [abs_mul, abs_mul, Finset.abs_prod]
  have hC2 : C * C = (9 : ℝ) ^ d * (sqfreeTotientSum W (R : ℝ)) ^ 2 := by
    dsimp [C]
    rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
    ring
  calc (∏ p : Fin d × Fin d, |matEntryWt (fun u ↦ (totientShiftTwo u : ℝ)) p (M p)|) *
        |selbergS2LinearForm W R y j (matRowProd M)| *
        |selbergS2LinearForm W R y j (matColProd M)|
      ≤ (∏ p : Fin d × Fin d, |matEntryWt (fun u ↦ (totientShiftTwo u : ℝ)) p (M p)|) *
          (C * ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2) *
          (C * ∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_le
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hc_le (abs_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hC_nn hP_nn))
    _ = (C * C) * ((∏ p : Fin d × Fin d,
          |matEntryWt (fun u ↦ (totientShiftTwo u : ℝ)) p (M p)|) *
          (∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2) *
          (∏ p : Fin d × Fin d, (M p : ℝ) / ((M p).totient : ℝ) ^ 2)) := by ring
    _ = (C * C) * ∏ p : Fin d × Fin d,
          |matEntryWt (fun u ↦ (totientShiftTwo u : ℝ)) p (M p)| *
            ((M p : ℝ) / ((M p).totient : ℝ) ^ 2) *
            ((M p : ℝ) / ((M p).totient : ℝ) ^ 2) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≤ ((9 : ℝ) ^ d * (sqfreeTotientSum W (R : ℝ)) ^ 2) *
          ∏ p : Fin d × Fin d,
            if p.1 = p.2 then
              (totientShiftTwo (M p) : ℝ) * (M p : ℝ) ^ 2 / ((M p).totient : ℝ) ^ 4
            else (M p : ℝ) ^ 2 / ((M p).totient : ℝ) ^ 4 := by
        rw [hC2]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦
          mul_nonneg (mul_nonneg (abs_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
            (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) fun p _ ↦ ?_)
          (mul_nonneg (pow_nonneg (by norm_num) d) (sq_nonneg _))
        by_cases hp : p.1 = p.2
        · have ht_nn : |(totientShiftTwo (M p) : ℝ)| = (totientShiftTwo (M p) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          simp only [matEntryWt, hp, ↓reduceIte, ht_nn]
          exact le_of_eq (by ring)
        · simp only [matEntryWt, hp, ↓reduceIte]
          have hm1 : |(μ (M p) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hq : ((M p : ℝ) / ((M p).totient : ℝ) ^ 2) *
              ((M p : ℝ) / ((M p).totient : ℝ) ^ 2) =
              (M p : ℝ) ^ 2 / ((M p).totient : ℝ) ^ 4 := by ring
          rw [mul_assoc, hq]
          exact (mul_le_mul_of_nonneg_right hm1
            (div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))).trans_eq (one_mul _)

private lemma sum_piFinset_erase_oneTuple_inv_totient_sq_le {d B₀ W R : ℕ}
    (hB₀ : 3 ≤ B₀) (h2W : 2 ∣ W) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ m' ∈ (Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R)).erase (fun _ ↦ 1),
      ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) ≤
      (2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
  classical
  set S := sqfreeCoprimeFinset W R
  let boxAt (i₀ : Fin d) : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun i ↦ if i = i₀ then S.erase 1 else S)
  have hsub : (Fintype.piFinset (fun _ : Fin d ↦ S)).erase (fun _ ↦ 1) ⊆
      Finset.univ.biUnion boxAt := by
    intro m' hm'
    rcases Finset.mem_erase.mp hm' with ⟨hne, hm_pi⟩
    have hex : ∃ i₀ : Fin d, m' i₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; rw [ite_eq_left rfl]
      exact Finset.mem_erase.mpr ⟨hi₀, Fintype.mem_piFinset.mp hm_pi i⟩
    · rw [ite_eq_right hi]; exact Fintype.mem_piFinset.mp hm_pi i
  have hbox_le : ∀ i₀ ∈ (Finset.univ : Finset (Fin d)),
      (∑ m' ∈ boxAt i₀, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) ≤
        (2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d := by
    intro i₀ _
    dsimp [boxAt]
    rw [← Finset.prod_univ_sum (t := fun i : Fin d ↦ if i = i₀ then S.erase 1 else S)
          (f := fun (_ : Fin d) (s : ℕ) ↦ ((s.totient : ℝ)⁻¹) ^ 2),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest : (∏ x ∈ Finset.univ.erase i₀,
        ∑ b ∈ (if x = i₀ then S.erase 1 else S), ((b.totient : ℝ)⁻¹) ^ 2) ≤ (3 : ℝ) ^ d := by
      have hc : ∀ x ∈ (Finset.univ : Finset (Fin d)).erase i₀,
          (∑ b ∈ (if x = i₀ then S.erase 1 else S), ((b.totient : ℝ)⁻¹) ^ 2) =
            ∑ b ∈ S, ((b.totient : ℝ)⁻¹) ^ 2 := fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sum_sqfreeCoprimeFinset_inv_totient_sq_le h2W) _).trans
        (pow_le_pow_right₀ (by norm_num) ((Finset.card_le_univ _).trans_eq (by simp)))
    have herase := sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (N := R) hB₀ hW_primes
    have hB₀R : (3 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
    calc (∏ x ∈ Finset.univ.erase i₀, _) * (∑ b ∈ S.erase 1, ((b.totient : ℝ)⁻¹) ^ 2)
        ≤ (3 : ℝ) ^ d * (2 / ((B₀ : ℝ) - 1)) :=
          mul_le_mul hrest herase (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (pow_nonneg (by norm_num) d)
      _ = (2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d := mul_comm _ _
  calc ∑ m' ∈ (Fintype.piFinset (fun _ : Fin d ↦ S)).erase (fun _ ↦ 1),
        ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2
      ≤ ∑ m' ∈ Finset.univ.biUnion boxAt, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    _ ≤ ∑ i₀ : Fin d, ∑ m' ∈ boxAt i₀, ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 :=
        sum_biUnion_le_sum_of_nonneg Finset.univ boxAt
          (fun _ _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑ _i₀ : Fin d, ((2 / ((B₀ : ℝ) - 1)) * (3 : ℝ) ^ d) := Finset.sum_le_sum hbox_le
    _ = (2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Lower bound on the $d$-dimensional ($d \ge 1$) cross-coprime $S_2$ Selberg quadratic form:
diagonalization via $d \times d$ gcd matrices and shifted-totient comparison yields the main
diagonal form minus an $O_d((B_0 - 1)^{-1} S_W(R)^{d + 2})$ remainder. -/
theorem selbergS2QuadForm_ge {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {B₀ W R : ℕ}, 9 ≤ B₀ → 2 ≤ W → 1 ≤ R →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∀ {y : (Fin (d + 1) → ℕ) → ℝ},
          (∀ r, y r ≠ 0 →
            (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
          (∀ r, 0 ≤ y r ∧ y r ≤ 1) →
          (∀ (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ),
            y (j.insertNth r₀ u') = y (Fin.snoc u' r₀)) →
          ∀ j : Fin (d + 1),
            (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
              (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
                (∑ r₀ ∈ sqfreeCoprimeFinset W R,
                  y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2) -
              C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) ≤
            ∑ v₁' ∈ selbergSupportFinset d W R,
              ∑ v₂' ∈ selbergSupportFinset d W R,
                if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                  selbergTupleLambda W R y (j.insertNth 1 v₁') *
                    selbergTupleLambda W R y (j.insertNth 1 v₂') /
                    ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
                else 0 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let C_diag : ℝ := 4 * (d : ℝ) * (12 : ℝ) ^ d
  let C_off : ℝ := 8 * ((d : ℝ) ^ 2) * (36 : ℝ) ^ d * (2 : ℝ) ^ (d * d)
  have hCd_pos : 0 < C_diag :=
    mul_pos (mul_pos (by norm_num) hd_pos) (pow_pos (by norm_num) d)
  have hCo_pos : 0 < C_off := mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd_pos 2))
    (pow_pos (by norm_num) d)) (pow_pos (by norm_num) _)
  refine ⟨C_diag + C_off, add_pos hCd_pos hCo_pos,
    fun {B₀ W R} hB₀ hW hR hW_primes {y} hy_supp hy_bounds hy_symm j ↦ ?_⟩
  have h2W : 2 ∣ W := two_dvd_of_two_le_and_primes hB₀ hW hW_primes
  have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  set G := sqfreeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := sqfreeTotientSum_nonneg W (R : ℝ)
  have hrhs_rw :
      (∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0) =
      ∑ M ∈ selbergMatFinset d W R, s2MatTerm W R y j M := by
    have hdiv : ∀ v₁' v₂' : Fin d → ℕ,
        selbergTupleLambda W R y (j.insertNth 1 v₁') *
          selbergTupleLambda W R y (j.insertNth 1 v₂') /
          (∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) =
        selbergTupleLambda W R y (j.insertNth 1 v₁') *
          selbergTupleLambda W R y (j.insertNth 1 v₂') *
          ∏ i : Fin d, (((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ))⁻¹ := fun _ _ ↦ by
      rw [div_eq_mul_inv, Finset.prod_inv_distrib]
    simp_rw [hdiv]
    rw [selbergQuadForm_eq_sum_mat (r := d) (W := W) (R := R)
      (fun v' ↦ selbergTupleLambda W R y (j.insertNth 1 v'))
      (fun n ↦ (n.totient : ℝ)) (fun a b ↦ ((Nat.lcm a b).totient : ℝ)⁻¹)
      (fun u ↦ (totientShiftTwo u : ℝ))
      (fun ha hb ↦ inv_totient_lcm_eq_sum_dvd_gcd
        (mem_sqfreeCoprimeFinset_iff.mp ha).2.2.1
        ((mem_sqfreeCoprimeFinset_iff.mp ha).2.2.2.coprime_dvd_right h2W)
        (mem_sqfreeCoprimeFinset_iff.mp hb).2.2.1.ne_zero)]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [s2MatTerm, selbergS2LinearForm_def, selbergS2LinearForm_def]
  rw [hrhs_rw, ← Finset.sum_filter_add_sum_filter_not (selbergMatFinset d W R) isDiagMat]
  have hoff_abs :
      (∑ M ∈ (selbergMatFinset d W R).filter (fun M ↦ ¬ isDiagMat M), |s2MatTerm W R y j M|) ≤
        C_off / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
    calc ∑ M ∈ (selbergMatFinset d W R).filter (fun M ↦ ¬ isDiagMat M), |s2MatTerm W R y j M|
        ≤ ((d : ℝ) ^ 2) * ((9 : ℝ) ^ d * G ^ 2) * (8 / ((B₀ : ℝ) - 1)) *
            (4 * G) ^ d * (2 : ℝ) ^ (d * d) :=
          sum_offDiag_selbergMatFinset_abs_le
            (mul_nonneg (pow_nonneg (by norm_num) d) (sq_nonneg G))
            (mul_nonneg (by norm_num) hG_nn) (by norm_num)
            (div_nonneg (by norm_num) (by linarith))
            (fun _ _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
              (pow_nonneg (Nat.cast_nonneg _) 4))
            (fun _ _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
            (sum_sqfreeCoprimeFinset_totientShiftTwo_le h2W)
            (sum_sqfreeCoprimeFinset_sq_div_totient_pow_four_le hB₀ hW_primes)
            (sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le hB₀ hW_primes)
            (fun M hM ↦ s2MatTerm_abs_le h2W hy_supp hy_bounds hy_symm j hM)
      _ = C_off / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
          dsimp [C_off]
          rw [mul_pow, show (36 : ℝ) = 9 * 4 by norm_num, mul_pow]
          ring
  set Box_d := Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R)
  set DiagU := Box_d.filter (fun u' ↦ Squarefree (∏ i, u' i))
  let S₀ (u' : Fin d → ℕ) : ℝ :=
    ∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)
  let W_diag (u' : Fin d → ℕ) : ℝ :=
    ∏ i : Fin d, (totientShiftTwo (u' i) : ℝ) * (u' i : ℝ) ^ 2 / ((u' i).totient : ℝ) ^ 4
  have hdiag_ge :
      (∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₀ u') ^ 2) -
        C_diag / ((B₀ : ℝ) - 1) * G ^ (d + 2) ≤
      ∑ M ∈ (selbergMatFinset d W R).filter isDiagMat, s2MatTerm W R y j M := by
    classical
    rw [sum_diag_selbergMatFinset hR (s2MatTerm W R y j)]
    have hone_mem : (fun _ : Fin d ↦ 1) ∈ Box_d :=
      Fintype.mem_piFinset.mpr fun _ ↦ one_mem_sqfreeCoprimeFinset hR
    set remCoeff : ℝ := ((4 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1)) * G ^ 2
    have hpt_ge : ∀ u' ∈ DiagU,
        W_diag u' * (S₀ u') ^ 2 - W_diag u' * remCoeff ≤
          s2MatTerm W R y j (tupleToDiagMat u') := by
      intro u' hu'
      have hu'_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu').1
      unfold s2MatTerm
      rw [tupleToDiagMat_prod_entryWt,
        show matRowProd (tupleToDiagMat u') = u' from funext (tupleToDiagMat_rowProd u'),
        show matColProd (tupleToDiagMat u') = u' from funext (tupleToDiagMat_colProd u'),
        selbergS2LinearForm_eq hy_supp hy_symm j
          (fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)).1),
        ← Finset.add_sum_erase Box_d _ hone_mem]
      have hone_term : (∏ i : Fin d, (μ (1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) ^ 2) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R,
            y (Fin.snoc (fun i ↦ u' i * 1) r₀) / (r₀.totient : ℝ)) = S₀ u' := by
        simp [S₀]
      rw [hone_term]
      set R₀ := ∑ m' ∈ Box_d.erase (fun _ ↦ 1),
        (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
          ∑ r₀ ∈ sqfreeCoprimeFinset W R,
            y (Fin.snoc (fun i ↦ u' i * m' i) r₀) / (r₀.totient : ℝ)
      set A := ∏ i : Fin d, (μ (u' i) : ℝ) * (u' i : ℝ) / ((u' i).totient : ℝ) ^ 2
      have hWA : (∏ i : Fin d, (totientShiftTwo (u' i) : ℝ)) * (A * (S₀ u' + R₀)) *
          (A * (S₀ u' + R₀)) = W_diag u' * (S₀ u' + R₀) ^ 2 := by
        have hAsq : (∏ i : Fin d, (totientShiftTwo (u' i) : ℝ)) * A ^ 2 = W_diag u' := by
          dsimp [A, W_diag]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hmu2 := moebius_sq_of_squarefree
            (mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)).2.2.1
          calc (totientShiftTwo (u' i) : ℝ) *
                ((μ (u' i) : ℝ) * (u' i : ℝ) / ((u' i).totient : ℝ) ^ 2) ^ 2
              = (μ (u' i) : ℝ) ^ 2 *
                  ((totientShiftTwo (u' i) : ℝ) * (u' i : ℝ) ^ 2 / ((u' i).totient : ℝ) ^ 4) := by
                ring
            _ = (totientShiftTwo (u' i) : ℝ) * (u' i : ℝ) ^ 2 / ((u' i).totient : ℝ) ^ 4 := by
                rw [hmu2, one_mul]
        calc (∏ i : Fin d, (totientShiftTwo (u' i) : ℝ)) * (A * (S₀ u' + R₀)) *
              (A * (S₀ u' + R₀))
            = ((∏ i : Fin d, (totientShiftTwo (u' i) : ℝ)) * A ^ 2) * (S₀ u' + R₀) ^ 2 := by ring
          _ = W_diag u' * (S₀ u' + R₀) ^ 2 := by rw [hAsq]
      rw [hWA]
      have hS₀_nn : 0 ≤ S₀ u' :=
        Finset.sum_nonneg fun r₀ _ ↦ div_nonneg (hy_bounds _).1 (Nat.cast_nonneg _)
      have hS₀_le : S₀ u' ≤ G := by
        have := abs_sum_snoc_div_totient_le (W := W) (R := R) hy_bounds u'
        rwa [abs_of_nonneg hS₀_nn] at this
      have hR₀_abs : |R₀| ≤ ((2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1)) * G := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hrt : ∀ m' ∈ Box_d.erase (fun _ ↦ 1),
            |(∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
              ∑ r₀ ∈ sqfreeCoprimeFinset W R,
                y (Fin.snoc (fun i ↦ u' i * m' i) r₀) / (r₀.totient : ℝ)| ≤
            (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * G := by
          intro m' _
          rw [abs_mul, Finset.abs_prod]
          have hp_le : (∏ i : Fin d, |(μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2|) ≤
              ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2 := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
            have hden_nn : |((m' i).totient : ℝ) ^ 2| = ((m' i).totient : ℝ) ^ 2 :=
              abs_of_nonneg (sq_nonneg _)
            rw [abs_div, hden_nn, inv_pow, div_eq_mul_inv]
            have hm1 : |(μ (m' i) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            exact (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr (sq_nonneg _))).trans_eq
              (one_mul _)
          exact mul_le_mul hp_le (abs_sum_snoc_div_totient_le hy_bounds _) (abs_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        calc ∑ m' ∈ Box_d.erase (fun _ ↦ 1), _
            ≤ ∑ m' ∈ Box_d.erase (fun _ ↦ 1),
                (∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * G := Finset.sum_le_sum hrt
          _ = (∑ m' ∈ Box_d.erase (fun _ ↦ 1),
                ∏ i : Fin d, (((m' i).totient : ℝ)⁻¹) ^ 2) * G := (Finset.sum_mul _ _ _).symm
          _ ≤ ((2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1)) * G :=
              mul_le_mul_of_nonneg_right
                (sum_piFinset_erase_oneTuple_inv_totient_sq_le (by omega) h2W hW_primes) hG_nn
      have hcross : 2 * S₀ u' * |R₀| ≤ remCoeff := by
        calc 2 * S₀ u' * |R₀|
            ≤ 2 * G * (((2 * (d : ℝ) * (3 : ℝ) ^ d) / ((B₀ : ℝ) - 1)) * G) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hS₀_le (by norm_num)) hR₀_abs
                (abs_nonneg _) (mul_nonneg (by norm_num) hG_nn)
          _ = remCoeff := by dsimp [remCoeff]; ring
      have hsq_ge : (S₀ u') ^ 2 - remCoeff ≤ (S₀ u' + R₀) ^ 2 := by
        nlinarith [neg_abs_le R₀, sq_nonneg R₀]
      have hW_nn : 0 ≤ W_diag u' :=
        Finset.prod_nonneg fun _ _ ↦
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            (pow_nonneg (Nat.cast_nonneg _) 4)
      have := mul_le_mul_of_nonneg_left hsq_ge hW_nn
      linarith
    have hmain_ge :
        ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₀ u') ^ 2 ≤
          ∑ u' ∈ DiagU, W_diag u' * (S₀ u') ^ 2 := by
      have hbox_eq : ∑ u' ∈ Box_d, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₀ u') ^ 2 =
          ∑ u' ∈ DiagU, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (S₀ u') ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u' hu' hnot ↦ ?_
        have hnsq : ¬ Squarefree (∏ i, u' i) := fun hsq ↦
          hnot (Finset.mem_filter.mpr ⟨hu', hsq⟩)
        have hS0_zero : S₀ u' = 0 := Finset.sum_eq_zero fun r₀ _ ↦ by
          have hy0 : y (Fin.snoc u' r₀) = 0 := by
            by_contra hne
            have hsnoc := hy_supp _ hne
            have hdvd : (∏ i, u' i) ∣ ∏ l, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ l := by
              rw [Fin.prod_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact dvd_mul_right _ _
            exact hnsq (hsnoc.2.1.squarefree_of_dvd hdvd)
          simp [hy0]
        simp [hS0_zero]
      rw [hbox_eq]
      refine Finset.sum_le_sum fun u' hu' ↦ ?_
      have hu'_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu').1
      have hinv_le : 1 / ∏ i : Fin d, ((u' i).totient : ℝ) ≤ W_diag u' := by
        rw [one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun i _ ↦ by
          have hui := mem_sqfreeCoprimeFinset_iff.mp (hu'_pi i)
          exact inv_totient_le_totientShiftTwo_mul_sq_div_pow_four hui.2.2.1
            (hui.2.2.2.coprime_dvd_right h2W)
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    have hrem_le : ∑ u' ∈ DiagU, W_diag u' * remCoeff ≤
        C_diag / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
      have hrem_nn : 0 ≤ remCoeff :=
        mul_nonneg (div_nonneg (by positivity) (by linarith)) (sq_nonneg G)
      calc ∑ u' ∈ DiagU, W_diag u' * remCoeff
          ≤ ∑ u' ∈ Box_d, W_diag u' * remCoeff :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (Finset.prod_nonneg fun _ _ ↦
                div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                  (pow_nonneg (Nat.cast_nonneg _) 4)) hrem_nn
        _ = (∑ u' ∈ Box_d, W_diag u') * remCoeff := (Finset.sum_mul _ _ _).symm
        _ = (∑ u ∈ sqfreeCoprimeFinset W R,
              (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4) ^ d * remCoeff := by
            rw [Finset.sum_prod_piFinset (sqfreeCoprimeFinset W R)
              (fun (_ : Fin d) (u : ℕ) ↦
                (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (4 * G) ^ d * remCoeff :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
                div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                  (pow_nonneg (Nat.cast_nonneg _) 4))
                (sum_sqfreeCoprimeFinset_totientShiftTwo_le h2W) d) hrem_nn
        _ = C_diag / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by
            dsimp [C_diag, remCoeff]
            rw [mul_pow, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
            ring
    have hsum_pt := Finset.sum_le_sum hpt_ge
    rw [Finset.sum_sub_distrib] at hsum_pt
    linarith
  have hoff_neg_ge :
      -(C_off / ((B₀ : ℝ) - 1) * G ^ (d + 2)) ≤
        ∑ M ∈ (selbergMatFinset d W R).filter (fun M ↦ ¬ isDiagMat M), s2MatTerm W R y j M := by
    have hneg : -(∑ M ∈ (selbergMatFinset d W R).filter (fun M ↦ ¬ isDiagMat M),
        |s2MatTerm W R y j M|) ≤
        ∑ M ∈ (selbergMatFinset d W R).filter (fun M ↦ ¬ isDiagMat M), s2MatTerm W R y j M := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun M _ ↦ neg_abs_le _
    linarith
  have hsplit_C : (C_diag + C_off) / ((B₀ : ℝ) - 1) * G ^ (d + 2) =
      C_diag / ((B₀ : ℝ) - 1) * G ^ (d + 2) + C_off / ((B₀ : ℝ) - 1) * G ^ (d + 2) := by ring
  linarith

/-! ### 4. Concrete evaluation witnesses -/

/-- Explicit evaluation witness: the $2$-tuples in `Nat.selbergSupportFinset 2 2 4` are
`![1, 1]`, `![1, 3]`, and `![3, 1]`. -/
theorem selbergSupportFinset_two_two_four :
    selbergSupportFinset 2 2 4 = {![1, 1], ![1, 3], ![3, 1]} := by
  ext v
  rw [mem_selbergSupportFinset_iff]
  simp only [Fin.prod_univ_two, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hsq, hcop⟩
    have hpos : 1 ≤ v 0 * v 1 := Nat.pos_of_ne_zero hsq.ne_zero
    have hodd : (v 0 * v 1) % 2 = 1 := by
      by_contra h; have h0 : (v 0 * v 1) % 2 = 0 := by omega
      have h2 : 2 ∣ Nat.gcd (v 0 * v 1) 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hcop.gcd_eq_one] at h2; omega
    have hprod_cases : v 0 * v 1 = 1 ∨ v 0 * v 1 = 3 := by omega
    rcases hprod_cases with h1 | h3
    · obtain ⟨hv0, hv1⟩ := mul_eq_one.mp h1
      left; ext i; fin_cases i <;> simp [hv0, hv1]
    · have hv0_cases : v 0 = 1 ∨ v 0 = 3 :=
        (by decide : Nat.Prime 3).eq_one_or_self_of_dvd (v 0) ⟨v 1, h3.symm⟩
      rcases hv0_cases with hv0 | hv0
      · right; left; rw [hv0] at h3; have hv1 : v 1 = 3 := by omega
        ext i; fin_cases i <;> simp [hv0, hv1]
      · right; right; rw [hv0] at h3; have hv1 : v 1 = 1 := by omega
        ext i; fin_cases i <;> simp [hv0, hv1]
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, squarefree_one, by decide⟩
    · exact ⟨by decide, (by decide : Nat.Prime 3).squarefree, by decide⟩
    · exact ⟨by decide, (by decide : Nat.Prime 3).squarefree, by decide⟩

/-- Explicit evaluation witness: for $y$ supported on `Nat.selbergSupportFinset 1 2 4` with
$y(![3]) = 1$, `Nat.selbergS1LinearForm` at `![3]` evaluates to $\mu(3)/\varphi(3) = -1/2$. -/
theorem selbergS1LinearForm_one_two_four :
    selbergS1LinearForm 2 4
      (fun r : Fin 1 → ℕ ↦ if r ∈ selbergSupportFinset 1 2 4 then (1 : ℝ) else 0) ![3] =
      -1 / 2 := by
  have hy_supp : ∀ r : Fin 1 → ℕ,
      (if r ∈ selbergSupportFinset 1 2 4 then (1 : ℝ) else 0) ≠ 0 →
        (∏ i, r i) < 4 ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime 2 := by
    intro r hr
    by_cases hm : r ∈ selbergSupportFinset 1 2 4
    · exact mem_selbergSupportFinset_iff.mp hm
    · simp [hm] at hr
  have hmem3 : (![3] : Fin 1 → ℕ) ∈ selbergSupportFinset 1 2 4 := by
    rw [selbergSupportFinset_one_two_four]; simp
  rw [selbergS1LinearForm_eq hy_supp (a := ![3]) (fun i ↦ by fin_cases i; decide),
    ite_eq_left hmem3, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, mul_one]
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have htot3 : (3 : ℕ).totient = 2 := by decide
  rw [hmu3, htot3]
  norm_num

end Nat
