module

public import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient

/-!
# Multidimensional Selberg Sieve Weights and Divisor-Tuple Möbius Inversion

This module develops multidimensional Selberg sieve weights on squarefree $W$-coprime tuples and
proves exact divisor-tuple Möbius inversion formulas for the $S_1$ and $S_2$ linear forms under
standard Lean axioms:

1. **Support finsets and cardinality bounds** (`Nat.selbergSupportFinset`,
   `Nat.mem_selbergSupportFinset_iff`, `Nat.card_selbergSupportFinset_le`): the finite set of
   $k$-tuples $v : \mathrm{Fin}\,k \to \mathbb{N}$ whose coordinate product satisfies
   $\prod_i v_i < R$, is squarefree, and is coprime to $W$, bounded in size by
   $R (1 + \log R)^k$ for $R \ge 1$.
2. **Multidimensional Selberg weights** (`Nat.selbergTupleLambda`,
   `Nat.abs_selbergTupleLambda_le`, `Nat.sum_selbergTupleLambda_of_prime`): pointwise Landau-type
   upper bound $(4(1 + \log R))^{2k}$ when $|y| \le 1$, and prime-coordinate dimension reduction
   when $n_j \ge R$ is prime.
3. **Divisor-tuple Möbius inversions** (`Nat.selbergS1LinearForm`, `Nat.selbergS1LinearForm_eq`,
   `Nat.selbergS2LinearForm`, `Nat.selbergS2LinearForm_eq`): exact evaluation of the divisor sums
   $\sum_{a \mid v} \lambda_v / \prod_i v_i$ and
   $\sum_{a' \mid v'} \lambda_{j.\mathrm{insertNth}\,1\,v'} / \prod_i \varphi(v'_i)$ together with
   explicit evaluation witnesses.

## Main declarations

- `Nat.selbergSupportFinset`, `Nat.mem_selbergSupportFinset_iff`,
  `Nat.card_selbergSupportFinset_le`: support finset of squarefree $W$-coprime $k$-tuples and
  divisor-hyperbola cardinality bound.
- `Nat.selbergTupleLambda`, `Nat.abs_selbergTupleLambda_le`,
  `Nat.sum_selbergTupleLambda_of_prime`: multidimensional Selberg sieve weights, pointwise bound,
  and prime-coordinate dimension reduction.
- `Nat.selbergS1LinearForm`, `Nat.selbergS1LinearForm_eq`, `Nat.selbergS2LinearForm`,
  `Nat.selbergS2LinearForm_eq`: exact Möbius inversions of the $S_1$ and $S_2$ linear forms.
- `Nat.selbergSupportFinset_one_two_four`, `Nat.selbergTupleLambda_one_two_four_one`: explicit
  evaluation witnesses.
-/

public section

namespace Nat

open scoped ArithmeticFunction.Moebius

/-! ### 1. Support finset and cardinality bound -/

/-- Support finset of $k$-tuples $v : \mathrm{Fin}\,k \to \mathbb{N}$ of squarefree $W$-coprime
integers whose coordinate product satisfies $\prod_i v_i < R$ and is squarefree. -/
def selbergSupportFinset (k W R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k ↦ sqfreeCoprimeFinset W R)).filter
    (fun v ↦ (∏ i, v i) < R ∧ Squarefree (∏ i, v i))

/-- Definitional unfolding of `Nat.selbergSupportFinset`. -/
theorem selbergSupportFinset_def (k W R : ℕ) :
    selbergSupportFinset k W R =
      (Fintype.piFinset (fun _ : Fin k ↦ sqfreeCoprimeFinset W R)).filter
        (fun v ↦ (∏ i, v i) < R ∧ Squarefree (∏ i, v i)) := by
  rfl

private lemma mem_sqfreeCoprimeFinset_of_prod {ι : Type*} [Fintype ι] {W R : ℕ} {v : ι → ℕ}
    (hlt : (∏ i, v i) < R) (hsq : Squarefree (∏ i, v i)) (hcop : (∏ i, v i).Coprime W)
    (i : ι) : v i ∈ sqfreeCoprimeFinset W R := by
  have hdvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hpos : 1 ≤ ∏ j, v j := Nat.pos_of_ne_zero hsq.ne_zero
  have hvi_sq : Squarefree (v i) := hsq.squarefree_of_dvd hdvd
  exact mem_sqfreeCoprimeFinset_iff.mpr
    ⟨Nat.pos_of_ne_zero hvi_sq.ne_zero, (Nat.le_of_dvd hpos hdvd).trans hlt.le,
      hvi_sq, hcop.coprime_dvd_left hdvd⟩

/-- Membership characterization for `Nat.selbergSupportFinset`. -/
@[simp, grind =]
theorem mem_selbergSupportFinset_iff {k W R : ℕ} {v : Fin k → ℕ} :
    v ∈ selbergSupportFinset k W R ↔
      (∏ i, v i) < R ∧ Squarefree (∏ i, v i) ∧ (∏ i, v i).Coprime W := by
  rw [selbergSupportFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hpi, hlt, hsq⟩ ↦ ⟨hlt, hsq,
    Nat.Coprime.prod_left fun i _ ↦ (mem_sqfreeCoprimeFinset_iff.mp (hpi i)).2.2.2⟩,
    fun ⟨hlt, hsq, hcop⟩ ↦
      ⟨fun i ↦ mem_sqfreeCoprimeFinset_of_prod hlt hsq hcop i, hlt, hsq⟩⟩

private def prodBoundedTuples (k M : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M)).filter (fun v ↦ (∏ i, v i) ≤ M)

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hm_pos hm1_pos)
    have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ)⁻¹) := by
      push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [Real.log_div hm_pos.ne' hm1_pos.ne', hsub] at hlog
    linarith

private lemma card_prodBoundedTuples_le :
    ∀ (k : ℕ) {M : ℕ}, 1 ≤ M →
      ((prodBoundedTuples k M).card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ k
  | 0, M, hM => by
    have hcard : (prodBoundedTuples 0 M).card ≤ 1 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simpa using (by exact_mod_cast hcard : ((prodBoundedTuples 0 M).card : ℝ) ≤ 1).trans h1
  | k + 1, M, hM => by
    let consMap : (a : ℕ) × (Fin k → ℕ) → (Fin (k + 1) → ℕ) := fun p ↦ Fin.cons p.1 p.2
    let S := (Finset.Icc 1 M).sigma (fun a ↦ prodBoundedTuples k (M / a))
    have hsub : prodBoundedTuples (k + 1) M ⊆ S.image consMap := by
      intro v hv
      simp only [prodBoundedTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hv
      rcases hv with ⟨hv_mem, hv_prod⟩
      rw [Fin.prod_univ_succ] at hv_prod
      have hv0_pos : 0 < v 0 := (hv_mem 0).1
      refine Finset.mem_image.mpr ⟨⟨v 0, Fin.tail v⟩, ?_, Fin.cons_self_tail v⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, prodBoundedTuples, Finset.mem_filter,
        Fintype.mem_piFinset, Fin.tail]
      refine ⟨hv_mem 0, fun i ↦ ⟨(hv_mem i.succ).1, ?_⟩, ?_⟩
      · have hdvd : v i.succ ∣ ∏ j : Fin k, v j.succ :=
          Finset.dvd_prod_of_mem (fun j : Fin k ↦ v j.succ) (Finset.mem_univ i)
        have htpos : 0 < ∏ j : Fin k, v j.succ :=
          Finset.prod_pos fun (j : Fin k) _ ↦ (hv_mem j.succ).1
        exact (Nat.le_of_dvd htpos hdvd).trans ((Nat.le_div_iff_mul_le hv0_pos).mpr
          (by simpa [mul_comm] using hv_prod))
      · exact (Nat.le_div_iff_mul_le hv0_pos).mpr (by simpa [mul_comm] using hv_prod)
    have hcard_le : ((prodBoundedTuples (k + 1) M).card : ℝ) ≤
        ∑ a ∈ Finset.Icc 1 M, ((prodBoundedTuples k (M / a)).card : ℝ) := by
      have hnat : (prodBoundedTuples (k + 1) M).card ≤
          ∑ a ∈ Finset.Icc 1 M, (prodBoundedTuples k (M / a)).card :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_sigma _ _))
      exact_mod_cast hnat
    have hterm : ∀ a ∈ Finset.Icc 1 M,
        ((prodBoundedTuples k (M / a)).card : ℝ) ≤
          ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ k) * (a : ℝ)⁻¹ := by
      intro a ha
      rcases Finset.mem_Icc.mp ha with ⟨ha1, haM⟩
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
      have hdiv1 : 1 ≤ M / a := Nat.div_pos haM ha1
      have hdiv_le : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self M a
      have hdiv_le_M : (M / a : ℕ) ≤ M := Nat.div_le_self M a
      have hlog_le : 1 + Real.log ((M / a : ℕ) : ℝ) ≤ 1 + Real.log (M : ℝ) :=
        add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hdiv1) (by exact_mod_cast hdiv_le_M)) 1
      have hlog_nn : 0 ≤ 1 + Real.log ((M / a : ℕ) : ℝ) :=
        add_nonneg zero_le_one (Real.log_natCast_nonneg _)
      calc ((prodBoundedTuples k (M / a)).card : ℝ)
          ≤ ((M / a : ℕ) : ℝ) * (1 + Real.log ((M / a : ℕ) : ℝ)) ^ k :=
            card_prodBoundedTuples_le k hdiv1
        _ ≤ ((M : ℝ) / (a : ℝ)) * (1 + Real.log (M : ℝ)) ^ k :=
            mul_le_mul hdiv_le (pow_le_pow_left₀ hlog_nn hlog_le k) (by positivity) (by positivity)
        _ = ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ k) * (a : ℝ)⁻¹ := by ring
    have hfac_nn : 0 ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ k :=
      mul_nonneg (by positivity) (pow_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg M)) k)
    calc ((prodBoundedTuples (k + 1) M).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 M, ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ k) * (a : ℝ)⁻¹ :=
          hcard_le.trans (Finset.sum_le_sum hterm)
      _ = ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ k) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ k) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hM) hfac_nn
      _ = (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (k + 1) := by ring

/-- Divisor-hyperbola upper bound on the cardinality of `Nat.selbergSupportFinset`:
for $1 \le R$, `#(selbergSupportFinset k W R) ≤ R * (1 + log R) ^ k`. -/
theorem card_selbergSupportFinset_le (k W : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((selbergSupportFinset k W R).card : ℝ) ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  have hsub : selbergSupportFinset k W R ⊆ prodBoundedTuples k R := by
    intro v hv
    rw [mem_selbergSupportFinset_iff] at hv
    simp only [prodBoundedTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i ↦ ?_, hv.1.le⟩
    have hm := mem_sqfreeCoprimeFinset_of_prod hv.1 hv.2.1 hv.2.2 i
    exact ⟨(mem_sqfreeCoprimeFinset_iff.mp hm).1, (mem_sqfreeCoprimeFinset_iff.mp hm).2.1⟩
  have hcard : ((selbergSupportFinset k W R).card : ℝ) ≤ ((prodBoundedTuples k R).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (card_prodBoundedTuples_le k hR)

/-! ### 2. Multidimensional Selberg sieve weights -/

/-- Multidimensional Selberg sieve weight $\lambda_v$ attached to a parameter function
$y : (\mathrm{Fin}\,k \to \mathbb{N}) \to \mathbb{R}$ on `Nat.selbergSupportFinset k W R`. -/
noncomputable def selbergTupleLambda {k : ℕ} (W R : ℕ) (y : (Fin k → ℕ) → ℝ)
    (v : Fin k → ℕ) : ℝ :=
  if v ∈ selbergSupportFinset k W R then
    (∏ i, (ArithmeticFunction.moebius (v i) : ℝ) * (v i : ℝ)) *
      ∑ r ∈ selbergSupportFinset k W R,
        if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0
  else 0

/-- Definitional unfolding of `Nat.selbergTupleLambda`. -/
theorem selbergTupleLambda_def {k : ℕ} (W R : ℕ) (y : (Fin k → ℕ) → ℝ) (v : Fin k → ℕ) :
    selbergTupleLambda W R y v =
      if v ∈ selbergSupportFinset k W R then
        (∏ i, (ArithmeticFunction.moebius (v i) : ℝ) * (v i : ℝ)) *
          ∑ r ∈ selbergSupportFinset k W R,
            if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0
      else 0 := by
  rfl

/-- Outside `Nat.selbergSupportFinset k W R`, `Nat.selbergTupleLambda` vanishes. -/
theorem selbergTupleLambda_eq_zero_of_notMem {k W R : ℕ} {y : (Fin k → ℕ) → ℝ}
    {v : Fin k → ℕ} (hv : v ∉ selbergSupportFinset k W R) :
    selbergTupleLambda W R y v = 0 := by
  rw [selbergTupleLambda_def, ite_eq_right hv]

private lemma sqfree_div_totient_eq_sum_divisors_inv_totient {D : ℕ} (hD : Squarefree D) :
    (D : ℝ) / (D.totient : ℝ) = ∑ d ∈ D.divisors, (d.totient : ℝ)⁻¹ := by
  have hD0 : D ≠ 0 := hD.ne_zero
  have htot_eq : (D : ℝ) / (D.totient : ℝ) =
      ∏ p ∈ D.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) := by
    have h1 : (D.totient * ∏ p ∈ D.primeFactors, p : ℕ) =
        D * ∏ p ∈ D.primeFactors, (p - 1) := by
      simp [Nat.totient_mul_prod_primeFactors]
    have h1R : ((D.totient * ∏ p ∈ D.primeFactors, p : ℕ) : ℝ) =
        ((D * ∏ p ∈ D.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    have htot_ne : (D.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hD0)).ne'
    have hden_ne : (∏ p ∈ D.primeFactors, ((p - 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        Nat.cast_ne_zero.mpr (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
    have hquot : (D : ℝ) / (D.totient : ℝ) =
        ∏ p ∈ D.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hden_ne]; linarith
    rw [hquot]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpp.two_le; omega)
    rw [show (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]; ring]
    field_simp [hp1_ne]
  let invTot : ArithmeticFunction ℝ := ⟨fun d ↦ if d = 0 then 0 else (d.totient : ℝ)⁻¹, rfl⟩
  have hmult : invTot.IsMultiplicative := by
    refine ⟨by simp [invTot], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [invTot]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [invTot]
    simp [invTot, ha0, hb0, mul_ne_zero ha0 hb0, Nat.totient_mul hab, Nat.cast_mul, mul_comm]
  rw [htot_eq]
  have hp_eq : ∀ p ∈ D.primeFactors, (1 : ℝ) + ((p - 1 : ℕ) : ℝ)⁻¹ = 1 + invTot p := by
    intro p hp; have hpp := Nat.prime_of_mem_primeFactors hp
    simp [invTot, hpp.ne_zero, totient_prime hpp]
  rw [Finset.prod_congr rfl hp_eq, hmult.prodPrimeFactors_one_add_of_squarefree hD]
  exact Finset.sum_congr rfl fun d hd ↦ by simp [invTot, (Nat.pos_of_mem_divisors hd).ne']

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

private lemma totient_prod_of_squarefree_prod {ι : Type*} [Fintype ι] {v : ι → ℕ}
    (hsq : Squarefree (∏ i, v i)) :
    (∏ i, v i).totient = ∏ i, (v i).totient := by
  have hpair := pairwise_coprime_of_squarefree_prod hsq
  exact totient_finset_prod_of_pairwise_coprime Finset.univ v fun _ _ _ _ hij ↦ hpair hij

/-- Pointwise bound on `Nat.selbergTupleLambda`: when $1 \le k$, $1 \le R$, and $|y(r)| \le 1$
everywhere, $|\lambda_v| \le (4(1 + \log R))^{2k}$. -/
theorem abs_selbergTupleLambda_le {k W R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    {y : (Fin k → ℕ) → ℝ} (hy : ∀ r, |y r| ≤ 1) (v : Fin k → ℕ) :
    |selbergTupleLambda W R y v| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * k) := by
  have hbase_ge_one : (1 : ℝ) ≤ 4 * (1 + Real.log (R : ℝ)) := by
    have := Real.log_natCast_nonneg R; linarith
  by_cases hv : v ∈ selbergSupportFinset k W R
  · rw [selbergTupleLambda_def, ite_eq_left hv, abs_mul, Finset.abs_prod]
    have hv_iff := mem_selbergSupportFinset_iff.mp hv
    have hv_mem : ∀ i, v i ∈ sqfreeCoprimeFinset W R :=
      fun i ↦ mem_sqfreeCoprimeFinset_of_prod hv_iff.1 hv_iff.2.1 hv_iff.2.2 i
    have hv_abs : ∏ i : Fin k, |(ArithmeticFunction.moebius (v i) : ℝ) * (v i : ℝ)| ≤
        ∏ i : Fin k, (v i : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      have hv_nn : |(v i : ℝ)| = (v i : ℝ) := abs_of_nonneg (Nat.cast_nonneg (v i))
      rw [abs_mul, hv_nn]
      have hm1 : |(ArithmeticFunction.moebius (v i) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      exact (mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    set S_v := (selbergSupportFinset k W R).filter (fun r ↦ ∀ i, v i ∣ r i)
    have hsum_abs : |∑ r ∈ selbergSupportFinset k W R,
          if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0| ≤
        (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) * (reciprocalTotientSum R) ^ k := by
      rw [← Finset.sum_filter]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ r ∈ S_v, |y r / ∏ i, ((r i).totient : ℝ)| ≤
          (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
            ∏ i : Fin k, (((r i / v i).totient : ℝ)⁻¹) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
        have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
        have hr_pi : ∀ i, r i ∈ sqfreeCoprimeFinset W R :=
          fun i ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 i
        have htot_split : ∀ i : Fin k, (r i).totient = (v i).totient * (r i / v i).totient := by
          intro i
          have hri_sq : Squarefree (r i) := (mem_sqfreeCoprimeFinset_iff.mp (hr_pi i)).2.2.1
          have hmul_eq : v i * (r i / v i) = r i := Nat.mul_div_cancel' (hdvd i)
          have hcop_i : (v i).Coprime (r i / v i) :=
            (Nat.squarefree_mul_iff.mp (hmul_eq.symm ▸ hri_sq)).1
          conv_lhs => rw [← hmul_eq]
          exact Nat.totient_mul hcop_i
        have hprod_pos : 0 < ∏ i : Fin k, ((r i).totient : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr
            (Nat.totient_pos.mpr (mem_sqfreeCoprimeFinset_iff.mp (hr_pi i)).1)
        rw [abs_div, abs_of_pos hprod_pos]
        calc |y r| / ∏ i : Fin k, ((r i).totient : ℝ)
            ≤ 1 / ∏ i : Fin k, ((r i).totient : ℝ) :=
              div_le_div_of_nonneg_right (hy r) hprod_pos.le
          _ = ∏ i : Fin k, ((v i).totient : ℝ)⁻¹ * (((r i / v i).totient : ℝ)⁻¹) := by
              rw [one_div, ← Finset.prod_inv_distrib]
              exact Finset.prod_congr rfl fun i _ ↦ by
                rw [htot_split i, Nat.cast_mul, mul_inv]
          _ = (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
                ∏ i : Fin k, (((r i / v i).totient : ℝ)⁻¹) := Finset.prod_mul_distrib
      let qMap : (Fin k → ℕ) → (Fin k → ℕ) := fun r i ↦ r i / v i
      have hq_inj : Set.InjOn qMap (S_v : Set (Fin k → ℕ)) := by
        intro r₁ hr₁ r₂ hr₂ hq
        funext i
        have hd₁ := (Finset.mem_filter.mp hr₁).2 i
        have hd₂ := (Finset.mem_filter.mp hr₂).2 i
        have hqi : r₁ i / v i = r₂ i / v i := congr_fun hq i
        rw [← Nat.mul_div_cancel' hd₁, hqi, Nat.mul_div_cancel' hd₂]
      have hq_mem : S_v.image qMap ⊆ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 R) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
        have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
        rw [Fintype.mem_piFinset]
        intro i
        have hri := mem_sqfreeCoprimeFinset_iff.mp
          (mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 i)
        have hvi_pos : 1 ≤ v i := (mem_sqfreeCoprimeFinset_iff.mp (hv_mem i)).1
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hri.1 (hdvd i)) hvi_pos,
            (Nat.div_le_self (r i) (v i)).trans hri.2.1⟩
      calc ∑ r ∈ S_v, |y r / ∏ i, ((r i).totient : ℝ)|
          ≤ ∑ r ∈ S_v, (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
              ∏ i : Fin k, (((r i / v i).totient : ℝ)⁻¹) := Finset.sum_le_sum hterm_le
        _ = (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
              ∑ r ∈ S_v, ∏ i : Fin k, (((qMap r i).totient : ℝ)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ = (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
              ∑ m ∈ S_v.image qMap, ∏ i : Fin k, (((m i).totient : ℝ)⁻¹) := by
            rw [Finset.sum_image hq_inj]
        _ ≤ (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) *
              ∑ m ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 R),
                ∏ i : Fin k, (((m i).totient : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hq_mem fun _ _ _ ↦ by positivity)
              (by positivity)
        _ = (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) * (reciprocalTotientSum R) ^ k := by
            rw [Finset.sum_prod_piFinset (Finset.Icc 1 R)
              (fun (_ : Fin k) (m : ℕ) ↦ ((m.totient : ℝ)⁻¹)),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 2
            rw [reciprocalTotientSum_def]
            exact Finset.sum_congr rfl fun _ _ ↦ (one_div _).symm
    set D := ∏ i : Fin k, v i
    have hD_quot : (∏ i : Fin k, (v i : ℝ)) * (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) ≤
        reciprocalTotientSum R := by
      have hprod_eq : (∏ i : Fin k, (v i : ℝ)) * (∏ i : Fin k, ((v i).totient : ℝ)⁻¹) =
          (D : ℝ) / (D.totient : ℝ) := by
        rw [← Nat.cast_prod, Finset.prod_inv_distrib, ← Nat.cast_prod,
          ← totient_prod_of_squarefree_prod hv_iff.2.1, div_eq_mul_inv]
      rw [hprod_eq, sqfree_div_totient_eq_sum_divisors_inv_totient hv_iff.2.1,
        reciprocalTotientSum_def]
      have hsub : D.divisors ⊆ Finset.Icc 1 R := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hv_iff.2.1.ne_zero)
            (Nat.dvd_of_mem_divisors hd)).trans hv_iff.1.le⟩
      exact (Finset.sum_congr rfl fun d _ ↦ (one_div _).symm).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    have hrec_le : reciprocalTotientSum R ≤ 4 * (1 + Real.log (R : ℝ)) :=
      reciprocalTotientSum_le hR
    have hrec_nn : 0 ≤ reciprocalTotientSum R := reciprocalTotientSum_nonneg R
    calc (∏ i : Fin k, |(ArithmeticFunction.moebius (v i) : ℝ) * (v i : ℝ)|) *
          |∑ r ∈ selbergSupportFinset k W R,
            if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0|
        ≤ (∏ i : Fin k, (v i : ℝ)) *
            ((∏ i : Fin k, ((v i).totient : ℝ)⁻¹) * (reciprocalTotientSum R) ^ k) :=
          mul_le_mul hv_abs hsum_abs (abs_nonneg _) (by positivity)
      _ = ((∏ i : Fin k, (v i : ℝ)) * (∏ i : Fin k, ((v i).totient : ℝ)⁻¹)) *
            (reciprocalTotientSum R) ^ k := (mul_assoc _ _ _).symm
      _ ≤ (reciprocalTotientSum R) * (reciprocalTotientSum R) ^ k :=
          mul_le_mul_of_nonneg_right hD_quot (pow_nonneg hrec_nn k)
      _ = (reciprocalTotientSum R) ^ (k + 1) := by rw [_root_.pow_succ']
      _ ≤ (4 * (1 + Real.log (R : ℝ))) ^ (k + 1) := pow_le_pow_left₀ hrec_nn hrec_le (k + 1)
      _ ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * k) :=
          pow_le_pow_right₀ hbase_ge_one (by omega)
  · rw [selbergTupleLambda_eq_zero_of_notMem hv, abs_zero]
    positivity

/-- Prime-coordinate dimension reduction for `Nat.selbergTupleLambda`: if $n_j \ge R$ is prime,
any $v \in \mathrm{selbergSupportFinset}\,(d + 1)\,W\,R$ dividing $n$ coordinatewise has $v_j = 1$,
reducing the divisor sum from $\mathrm{Fin}\,(d + 1)$ to $\mathrm{Fin}\,d$ via `Fin.insertNth`. -/
theorem sum_selbergTupleLambda_of_prime {d W R : ℕ} (y : (Fin (d + 1) → ℕ) → ℝ)
    (j : Fin (d + 1)) {n : Fin (d + 1) → ℕ} (hn_pos : ∀ l, 1 ≤ n l)
    (hp : (n j).Prime) (hR_le : R ≤ n j) :
    (∑ v ∈ selbergSupportFinset (d + 1) W R,
      if ∀ l, v l ∣ n l then selbergTupleLambda W R y v else 0) =
    ∑ v' ∈ selbergSupportFinset d W R,
      if ∀ i, v' i ∣ n (j.succAbove i) then selbergTupleLambda W R y (j.insertNth 1 v') else 0 := by
  have hdiv_iff : ∀ (l : Fin (d + 1)) (m : ℕ), m ∣ n l ↔ m ∈ (n l).divisors :=
    fun l m ↦ ⟨fun hm ↦ Nat.mem_divisors.mpr ⟨hm, Nat.ne_of_gt (hn_pos l)⟩,
      Nat.dvd_of_mem_divisors⟩
  simp_rw [hdiv_iff]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hv_eq : ∀ v ∈ (selbergSupportFinset (d + 1) W R).filter
      (fun v ↦ ∀ l, v l ∈ (n l).divisors),
      j.insertNth 1 (fun i ↦ v (j.succAbove i)) = v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_mem, hdvd⟩
    rw [mem_selbergSupportFinset_iff] at hv_mem
    have hvj_one : v j = 1 := by
      rcases hp.eq_one_or_self_of_dvd (v j) (Nat.dvd_of_mem_divisors (hdvd j)) with h1 | hnj
      · exact h1
      · exfalso
        have hle : v j ≤ ∏ l, v l := Nat.le_of_dvd (Nat.pos_of_ne_zero hv_mem.2.1.ne_zero)
          (Finset.dvd_prod_of_mem v (Finset.mem_univ j))
        omega
    refine funext (j.succAboveCases ?_ ?_)
    · rw [j.insertNth_apply_same, hvj_one]
    · intro i
      simp only [Fin.insertNth_apply_succAbove]
  refine Finset.sum_nbij' (fun v i ↦ v (j.succAbove i)) (fun v' ↦ j.insertNth 1 v')
    ?_ ?_ hv_eq (fun v' _ ↦ funext fun i ↦ by simp only [Fin.insertNth_apply_succAbove])
    (fun v hv ↦ by rw [hv_eq v hv])
  · intro v hv
    have heq := hv_eq v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_mem, hdvd⟩
    rw [mem_selbergSupportFinset_iff] at hv_mem
    have hprod_eq : (∏ i : Fin d, v (j.succAbove i)) = ∏ l : Fin (d + 1), v l := by
      conv_rhs => rw [← heq, Fin.prod_univ_succAbove _ j]
      rw [j.insertNth_apply_same, one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.insertNth_apply_succAbove]
    exact Finset.mem_filter.mpr
      ⟨mem_selbergSupportFinset_iff.mpr ⟨hprod_eq ▸ hv_mem.1, hprod_eq ▸ hv_mem.2.1,
        hprod_eq ▸ hv_mem.2.2⟩, fun i ↦ hdvd (j.succAbove i)⟩
  · intro v' hv'
    rcases Finset.mem_filter.mp hv' with ⟨hv'_mem, hdvd'⟩
    rw [mem_selbergSupportFinset_iff] at hv'_mem
    have hprod_eq : (∏ l : Fin (d + 1), j.insertNth 1 v' l) = ∏ i : Fin d, v' i := by
      rw [Fin.prod_univ_succAbove (j.insertNth 1 v') j, j.insertNth_apply_same, one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.insertNth_apply_succAbove]
    refine Finset.mem_filter.mpr
      ⟨mem_selbergSupportFinset_iff.mpr ⟨hprod_eq ▸ hv'_mem.1, hprod_eq ▸ hv'_mem.2.1,
        hprod_eq ▸ hv'_mem.2.2⟩, j.succAboveCases ?_ ?_⟩
    · rw [j.insertNth_apply_same]
      exact Nat.one_mem_divisors.mpr (Nat.ne_of_gt (hn_pos j))
    · intro i
      simp only [Fin.insertNth_apply_succAbove]
      exact hdvd' i

/-! ### 3. Divisor-tuple Möbius inversions for $S_1$ and $S_2$ -/

private lemma sum_divisors_moebius (q : ℕ) :
    ∑ t ∈ q.divisors, (μ t : ℝ) = if q = 1 then 1 else 0 := by
  have h1 : (∑ t ∈ q.divisors, (μ t : ℝ)) =
      ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℝ) q) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
  rw [h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma sum_divisors_moebius_mul_div_totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    ∑ t ∈ q.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
      (μ q : ℝ) / (q.totient : ℝ) := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun t ↦ if t = 0 then 0 else (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ), rfl⟩
  have hg_mult : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [g]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [g]
    have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    simp only [g, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0, ↓reduceIte,
      hmu, Nat.totient_mul hab, Nat.cast_mul]
    ring
  have hsum : ∑ t ∈ q.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
      ∑ t ∈ q.divisors, g t :=
    Finset.sum_congr rfl fun t ht ↦ by simp [g, (Nat.pos_of_mem_divisors ht).ne']
  rw [hsum, ← hg_mult.prodPrimeFactors_one_add_of_squarefree hq]
  let h : ArithmeticFunction ℝ :=
    ⟨fun t ↦ if t = 0 then 0 else (μ t : ℝ) / (t.totient : ℝ), rfl⟩
  have hh_mult : h.IsMultiplicative := by
    refine ⟨by simp [h], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [h]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [h]
    have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    simp only [h, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0, ↓reduceIte,
      hmu, Nat.totient_mul hab, Nat.cast_mul]
    ring
  have hprod_q : ∏ p ∈ q.primeFactors, h p = h q := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact (hh_mult.map_prod id q.primeFactors fun p hp p' hp' hne ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hp')).mpr hne).symm
  have hhq : h q = (μ q : ℝ) / (q.totient : ℝ) := by simp [h, hq.ne_zero]
  rw [← hhq, ← hprod_q]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpp.two_le; omega)
  simp only [g, h, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
    ArithmeticFunction.moebius_apply_prime hpp, Int.cast_neg, Int.cast_one, totient_prime hpp]
  rw [show (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]; ring]
  field_simp [hp1_ne]
  ring

private lemma divisors_filter_dvd_eq_image {r a : ℕ} (hr0 : r ≠ 0) (har : a ∣ r) :
    r.divisors.filter (a ∣ ·) = (r / a).divisors.image (a * ·) := by
  have ha0 : a ≠ 0 := fun h ↦ hr0 (by simpa [h] using har)
  have hq0 : r / a ≠ 0 := fun h ↦ hr0 (by rw [← Nat.mul_div_cancel' har, h, mul_zero])
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, hr0, hq0, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩⟩
    refine ⟨t, ?_, rfl⟩
    have hmul : a * t ∣ a * (r / a) := by rwa [Nat.mul_div_cancel' har]
    exact (mul_dvd_mul_iff_left ha0).mp hmul
  · rintro ⟨t, htd, rfl⟩
    refine ⟨?_, dvd_mul_right a t⟩
    calc a * t ∣ a * (r / a) := mul_dvd_mul_left a htd
      _ = r := Nat.mul_div_cancel' har

private lemma sum_divisors_filter_dvd_moebius_of_squarefree {r a : ℕ}
    (hr : Squarefree r) (har : a ∣ r) :
    ∑ d ∈ r.divisors.filter (a ∣ ·), (μ d : ℝ) = if a = r then (μ r : ℝ) else 0 := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have ha0 : a ≠ 0 := fun h ↦ hr0 (by simpa [h] using har)
  set q := r / a
  have hmul : a * q = r := Nat.mul_div_cancel' har
  have hsq_aq := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr)
  rw [divisors_filter_dvd_eq_image hr0 har,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha0 h)]
  have hterm : ∀ t ∈ q.divisors, (μ (a * t) : ℝ) = (μ a : ℝ) * (μ t : ℝ) := fun t ht ↦ by
    have hcop_at : a.Coprime t := hsq_aq.1.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_at
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_divisors_moebius q]
  by_cases hq1 : q = 1
  · have har_eq : a = r := by rw [← hmul, hq1, mul_one]
    simp [hq1, har_eq]
  · have har_ne : a ≠ r := fun h ↦ hq1 (by
      have : a * q = a * 1 := by rw [hmul, mul_one, h]
      exact mul_left_cancel₀ ha0 this)
    simp [hq1, har_ne]

private lemma sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree {r a : ℕ}
    (hr : Squarefree r) (har : a ∣ r) :
    ∑ d ∈ r.divisors.filter (a ∣ ·), (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
      (μ r : ℝ) * (a : ℝ) / (r.totient : ℝ) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have ha0 : a ≠ 0 := fun h ↦ hr0 (by simpa [h] using har)
  set q := r / a
  have hmul : a * q = r := Nat.mul_div_cancel' har
  have hsq_aq := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr)
  rw [divisors_filter_dvd_eq_image hr0 har,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha0 h)]
  have hterm : ∀ t ∈ q.divisors,
      (μ (a * t) : ℝ) * ((a * t : ℕ) : ℝ) / ((a * t).totient : ℝ) =
        ((μ a : ℝ) * (a : ℝ) / (a.totient : ℝ)) *
          ((μ t : ℝ) * (t : ℝ) / (t.totient : ℝ)) := fun t ht ↦ by
    have hcop_at : a.Coprime t := hsq_aq.1.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
    have hmu : (μ (a * t) : ℝ) = (μ a : ℝ) * (μ t : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_at
    rw [hmu, Nat.totient_mul hcop_at, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_divisors_moebius_mul_div_totient_of_squarefree hsq_aq.2.2]
  have hmu_r : (μ r : ℝ) = (μ a : ℝ) * (μ q : ℝ) := by
    rw [← hmul]
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hsq_aq.1
  have htot_r : (r.totient : ℝ) = (a.totient : ℝ) * (q.totient : ℝ) := by
    rw [← hmul, Nat.totient_mul hsq_aq.1, Nat.cast_mul]
  rw [hmu_r, htot_r]
  ring

private lemma mem_selbergSupportFinset_of_dvd {k W R : ℕ} {a v : Fin k → ℕ}
    (hv : v ∈ selbergSupportFinset k W R) (hdvd : ∀ i, a i ∣ v i) :
    a ∈ selbergSupportFinset k W R := by
  rw [mem_selbergSupportFinset_iff] at hv ⊢
  have hprod_dvd : (∏ i, a i) ∣ (∏ i, v i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdvd i
  have hv_pos : 1 ≤ ∏ i, v i := Nat.pos_of_ne_zero hv.2.1.ne_zero
  exact ⟨(Nat.le_of_dvd hv_pos hprod_dvd).trans_lt hv.1,
    hv.2.1.squarefree_of_dvd hprod_dvd, hv.2.2.coprime_dvd_left hprod_dvd⟩

/-- Divisor-sum linear form $\sum_{v : a \mid v} \lambda_v / \prod_i v_i$ appearing in the
diagonalization of the $S_1$ Selberg quadratic form. -/
noncomputable def selbergS1LinearForm {k : ℕ} (W R : ℕ) (y : (Fin k → ℕ) → ℝ)
    (a : Fin k → ℕ) : ℝ :=
  ∑ v ∈ selbergSupportFinset k W R,
    if ∀ i, a i ∣ v i then selbergTupleLambda W R y v / ∏ i, (v i : ℝ) else 0

/-- Definitional unfolding of `Nat.selbergS1LinearForm`. -/
theorem selbergS1LinearForm_def {k : ℕ} (W R : ℕ) (y : (Fin k → ℕ) → ℝ) (a : Fin k → ℕ) :
    selbergS1LinearForm W R y a =
      ∑ v ∈ selbergSupportFinset k W R,
        if ∀ i, a i ∣ v i then selbergTupleLambda W R y v / ∏ i, (v i : ℝ) else 0 := by
  rfl

/-- Exact Möbius inversion of `Nat.selbergS1LinearForm`: when $y$ is supported on
`Nat.selbergSupportFinset k W R`, `selbergS1LinearForm W R y a` equals
$(\prod_i \mu(a_i) / \varphi(a_i)) \, y(a)$ for every $a : \mathrm{Fin}\,k \to \mathbb{N}$ with
positive coordinates $1 \le a_i$. -/
theorem selbergS1LinearForm_eq {k W R : ℕ} {y : (Fin k → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    {a : Fin k → ℕ} (ha_pos : ∀ i, 1 ≤ a i) :
    selbergS1LinearForm W R y a =
      (∏ i, (μ (a i) : ℝ) / ((a i).totient : ℝ)) * y a := by
  by_cases ha : a ∈ selbergSupportFinset k W R
  · rw [selbergS1LinearForm_def]
    have hterm : ∀ v ∈ selbergSupportFinset k W R,
        (if ∀ i, a i ∣ v i then selbergTupleLambda W R y v / ∏ i, (v i : ℝ) else 0) =
          ∑ r ∈ selbergSupportFinset k W R,
            if (∀ i, a i ∣ v i) ∧ (∀ i, v i ∣ r i) then
              (∏ i, (μ (v i) : ℝ)) * (y r / ∏ i, ((r i).totient : ℝ))
            else 0 := by
      intro v hv
      have hv_iff := mem_selbergSupportFinset_iff.mp hv
      have hv_ne : (∏ i : Fin k, (v i : ℝ)) ≠ 0 := by
        rw [← Nat.cast_prod]; exact Nat.cast_ne_zero.mpr hv_iff.2.1.ne_zero
      by_cases hav : ∀ i, a i ∣ v i
      · rw [ite_eq_left hav, selbergTupleLambda_def, ite_eq_left hv]
        have hcancel : ((∏ i, (μ (v i) : ℝ) * (v i : ℝ)) *
            ∑ r ∈ selbergSupportFinset k W R,
              if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0) /
            (∏ i, (v i : ℝ)) =
            (∏ i, (μ (v i) : ℝ)) *
              ∑ r ∈ selbergSupportFinset k W R,
                if ∀ i, v i ∣ r i then y r / ∏ i, ((r i).totient : ℝ) else 0 := by
          rw [Finset.prod_mul_distrib, mul_right_comm, mul_div_cancel_right₀ _ hv_ne]
        rw [hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hvr : ∀ i, v i ∣ r i <;> simp [hav, hvr]
      · simp [hav]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hr_eval : ∀ r ∈ selbergSupportFinset k W R,
        (∑ v ∈ selbergSupportFinset k W R,
          if (∀ i, a i ∣ v i) ∧ (∀ i, v i ∣ r i) then
            (∏ i, (μ (v i) : ℝ)) * (y r / ∏ i, ((r i).totient : ℝ))
          else 0) =
          if a = r then (∏ i, (μ (r i) : ℝ) / ((r i).totient : ℝ)) * y r else 0 := by
      intro r hr
      have hr_iff := mem_selbergSupportFinset_iff.mp hr
      have hr_pi : ∀ i, r i ∈ sqfreeCoprimeFinset W R :=
        fun i ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 i
      by_cases har : ∀ i, a i ∣ r i
      · have hfilter_eq : (selbergSupportFinset k W R).filter
            (fun v ↦ (∀ i, a i ∣ v i) ∧ (∀ i, v i ∣ r i)) =
            Fintype.piFinset (fun i : Fin k ↦ (r i).divisors.filter (a i ∣ ·)) := by
          ext v
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          refine ⟨fun ⟨_, hav, hvr⟩ i ↦ ⟨⟨hvr i,
            (mem_sqfreeCoprimeFinset_iff.mp (hr_pi i)).2.2.1.ne_zero⟩, hav i⟩,
            fun h ↦ ⟨mem_selbergSupportFinset_of_dvd hr (fun i ↦ (h i).1.1),
              fun i ↦ (h i).2, fun i ↦ (h i).1.1⟩⟩
        rw [← Finset.sum_filter, hfilter_eq, ← Finset.sum_mul,
          ← Finset.prod_univ_sum (t := fun i : Fin k ↦ (r i).divisors.filter (a i ∣ ·))
              (f := fun (_ : Fin k) (d : ℕ) ↦ (μ d : ℝ))]
        have hprod_moeb : (∏ i : Fin k, ∑ d ∈ (r i).divisors.filter (a i ∣ ·), (μ d : ℝ)) =
            if a = r then ∏ i : Fin k, (μ (r i) : ℝ) else 0 := by
          have h1d : ∀ i : Fin k, ∑ d ∈ (r i).divisors.filter (a i ∣ ·), (μ d : ℝ) =
              if a i = r i then (μ (r i) : ℝ) else 0 := fun i ↦
            sum_divisors_filter_dvd_moebius_of_squarefree
              (mem_sqfreeCoprimeFinset_iff.mp (hr_pi i)).2.2.1 (har i)
          simp_rw [h1d]
          by_cases heq : a = r
          · subst heq; simp
          · have hnot : ∃ i, a i ≠ r i := by
              by_contra hall; push Not at hall; exact heq (funext hall)
            rcases hnot with ⟨i₀, hi₀⟩
            rw [ite_eq_right heq]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
        rw [hprod_moeb]
        by_cases heq : a = r
        · subst heq
          have htot_ne : (∏ i : Fin k, ((a i).totient : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦
              Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (ha_pos i)).ne'
          simp only [↓reduceIte, Finset.prod_div_distrib]
          field_simp [htot_ne]
        · simp [heq]
      · have hne : a ≠ r := fun h ↦ har (h ▸ fun _ ↦ dvd_rfl)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun ⟨hav, hvr⟩ ↦
          har fun i ↦ (hav i).trans (hvr i)
    rw [Finset.sum_congr rfl hr_eval, Finset.sum_ite_eq, ite_eq_left ha]
  · have hya : y a = 0 := by
      by_contra hne
      exact ha (mem_selbergSupportFinset_iff.mpr (hy_supp a hne))
    rw [hya, mul_zero, selbergS1LinearForm_def]
    exact Finset.sum_eq_zero fun v hv ↦
      ite_eq_right fun hdvd ↦ ha (mem_selbergSupportFinset_of_dvd hv hdvd)

/-- Divisor-sum linear form
$\sum_{v' : a' \mid v'} \lambda_{j.\mathrm{insertNth}\,1\,v'} / \prod_i \varphi(v'_i)$ appearing
in the diagonalization of the $S_2$ Selberg quadratic form. -/
noncomputable def selbergS2LinearForm {d : ℕ} (W R : ℕ)
    (y : (Fin (d + 1) → ℕ) → ℝ) (j : Fin (d + 1)) (a' : Fin d → ℕ) : ℝ :=
  ∑ v' ∈ selbergSupportFinset d W R,
    if ∀ i, a' i ∣ v' i then
      selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ)
    else 0

/-- Definitional unfolding of `Nat.selbergS2LinearForm`. -/
theorem selbergS2LinearForm_def {d : ℕ} (W R : ℕ)
    (y : (Fin (d + 1) → ℕ) → ℝ) (j : Fin (d + 1)) (a' : Fin d → ℕ) :
    selbergS2LinearForm W R y j a' =
      ∑ v' ∈ selbergSupportFinset d W R,
        if ∀ i, a' i ∣ v' i then
          selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ)
        else 0 := by
  rfl

private lemma insertNth_one_mem_selbergSupportFinset_iff {d W R : ℕ} (j : Fin (d + 1))
    (v' : Fin d → ℕ) :
    j.insertNth 1 v' ∈ selbergSupportFinset (d + 1) W R ↔
      v' ∈ selbergSupportFinset d W R := by
  have hprod : (∏ l : Fin (d + 1), j.insertNth 1 v' l) = ∏ i : Fin d, v' i := by
    rw [Fin.prod_univ_succAbove (j.insertNth 1 v') j, j.insertNth_apply_same, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.insertNth_apply_succAbove]
  simp only [mem_selbergSupportFinset_iff, hprod]

/-- Exact Möbius inversion of `Nat.selbergS2LinearForm` when $y$ is supported on
`Nat.selbergSupportFinset (d + 1) W R`, satisfies insertion-snoc symmetry, and $1 \le a'_i$ for
all $i$. -/
theorem selbergS2LinearForm_eq {d W R : ℕ} {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (hy_symm : ∀ (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ),
      y (j.insertNth r₀ u') = y (Fin.snoc u' r₀))
    (j : Fin (d + 1)) {a' : Fin d → ℕ} (ha'_pos : ∀ i, 1 ≤ a' i) :
    selbergS2LinearForm W R y j a' =
      (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
        ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ sqfreeCoprimeFinset W R,
              y (Fin.snoc (fun i ↦ a' i * m' i) r₀) / (r₀.totient : ℝ) := by
  by_cases ha' : a' ∈ selbergSupportFinset d W R
  · rw [selbergS2LinearForm_def]
    have hterm : ∀ v' ∈ selbergSupportFinset d W R,
        (if ∀ i, a' i ∣ v' i then
          selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ) else 0) =
          ∑ r ∈ selbergSupportFinset (d + 1) W R,
            if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
              (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
                (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
            else 0 := by
      intro v' hv'
      have hv_ins : j.insertNth 1 v' ∈ selbergSupportFinset (d + 1) W R :=
        (insertNth_one_mem_selbergSupportFinset_iff j v').mpr hv'
      have hprod_mu :
          (∏ l : Fin (d + 1),
            (μ (j.insertNth (α := fun _ ↦ ℕ) 1 v' l) : ℝ) *
              ((j.insertNth (α := fun _ ↦ ℕ) 1 v' l : ℕ) : ℝ)) =
          ∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) := by
        rw [Fin.prod_univ_succAbove _ j, j.insertNth_apply_same]
        simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one,
          one_mul, Fin.insertNth_apply_succAbove]
      have hdvd_ins : ∀ r : Fin (d + 1) → ℕ,
          (∀ l, j.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ r l) ↔
            ∀ i, v' i ∣ r (j.succAbove i) := fun r ↦ by
        refine ⟨fun h i ↦ by simpa only [Fin.insertNth_apply_succAbove] using h (j.succAbove i),
          fun h ↦ j.succAboveCases (by rw [j.insertNth_apply_same]; exact one_dvd _) fun i ↦ by
            simpa only [Fin.insertNth_apply_succAbove] using h i⟩
      by_cases hav : ∀ i, a' i ∣ v' i
      · rw [ite_eq_left hav, selbergTupleLambda_def, ite_eq_left hv_ins, hprod_mu,
          mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hvr : ∀ i, v' i ∣ r (j.succAbove i) <;> simp [hdvd_ins r, hav, hvr]
      · simp [hav]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hr_eval : ∀ r ∈ selbergSupportFinset (d + 1) W R,
        (∑ v' ∈ selbergSupportFinset d W R,
          if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
            (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
              (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
          else 0) =
          if ∀ i, a' i ∣ r (j.succAbove i) then
            (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
              ((r (j.succAbove i)).totient : ℝ) ^ 2) * (y r / ((r j).totient : ℝ))
          else 0 := by
      intro r hr
      have hr_iff := mem_selbergSupportFinset_iff.mp hr
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      let r' : Fin d → ℕ := fun i ↦ r (j.succAbove i)
      have hr'_mem : r' ∈ selbergSupportFinset d W R := by
        rw [mem_selbergSupportFinset_iff]
        have hprod_dvd : (∏ i : Fin d, r' i) ∣ ∏ l : Fin (d + 1), r l := by
          rw [Fin.prod_univ_succAbove r j]; exact dvd_mul_left _ _
        exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hr_iff.2.1.ne_zero) hprod_dvd).trans_lt hr_iff.1,
          hr_iff.2.1.squarefree_of_dvd hprod_dvd, hr_iff.2.2.coprime_dvd_left hprod_dvd⟩
      by_cases har' : ∀ i, a' i ∣ r' i
      · have hfilter_eq : (selbergSupportFinset d W R).filter
            (fun v' ↦ (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r' i)) =
            Fintype.piFinset (fun i : Fin d ↦ (r' i).divisors.filter (a' i ∣ ·)) := by
          ext v'
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          refine ⟨fun ⟨_, hav, hvr⟩ i ↦ ⟨⟨hvr i,
            (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1.ne_zero⟩, hav i⟩,
            fun h ↦ ⟨mem_selbergSupportFinset_of_dvd hr'_mem (fun i ↦ (h i).1.1),
              fun i ↦ (h i).2, fun i ↦ (h i).1.1⟩⟩
        rw [ite_eq_left har', ← Finset.sum_filter, hfilter_eq, ← Finset.sum_mul,
          ← Finset.prod_univ_sum (t := fun i : Fin d ↦ (r' i).divisors.filter (a' i ∣ ·))
              (f := fun (_ : Fin d) (t : ℕ) ↦ (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ))]
        have h1d : ∀ i : Fin d,
            ∑ t ∈ (r' i).divisors.filter (a' i ∣ ·), (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
              (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ) := fun i ↦
          sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree
            (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1 (har' i)
        simp_rw [h1d]
        rw [Fin.prod_univ_succAbove (fun l ↦ ((r l).totient : ℝ)) j]
        have hprod_sq : (∏ i : Fin d, (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ)) *
            (y r / (((r j).totient : ℝ) * ∏ i : Fin d, ((r' i).totient : ℝ))) =
            (∏ i : Fin d, (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ) ^ 2) *
              (y r / ((r j).totient : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
          ring
        exact hprod_sq
      · rw [ite_eq_right har']
        exact Finset.sum_eq_zero fun v' _ ↦ ite_eq_right fun ⟨hav, hvr⟩ ↦
          har' fun i ↦ (hav i).trans (hvr i)
    rw [Finset.sum_congr rfl hr_eval, ← Finset.sum_filter]
    set Box := Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R) ×ˢ
      sqfreeCoprimeFinset W R
    have hbox_rhs : (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
        (∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ sqfreeCoprimeFinset W R,
              y (Fin.snoc (fun i ↦ a' i * m' i) r₀) / (r₀.totient : ℝ)) =
        ∑ p ∈ Box,
          (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ((∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
              (y (Fin.snoc (fun i ↦ a' i * p.1 i) p.2) / (p.2.totient : ℝ))) := by
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
    rw [hbox_rhs]
    let fwd : (Fin (d + 1) → ℕ) → (Fin d → ℕ) × ℕ :=
      fun r ↦ (fun i ↦ r (j.succAbove i) / a' i, r j)
    let bwd : ((Fin d → ℕ) × ℕ) → (Fin (d + 1) → ℕ) :=
      fun p ↦ j.insertNth p.2 (fun i ↦ a' i * p.1 i)
    have hsub_img : ((selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i))).image fwd ⊆ Box := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, har⟩
      have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hr_pi j⟩
      have hri := mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))
      have hdiv_dvd : r (j.succAbove i) / a' i ∣ r (j.succAbove i) :=
        Nat.div_dvd_of_dvd (har i)
      exact mem_sqfreeCoprimeFinset_iff.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hri.1 (har i)) (ha'_pos i),
          (Nat.div_le_self _ _).trans hri.2.1,
          hri.2.2.1.squarefree_of_dvd hdiv_dvd,
          hri.2.2.2.coprime_dvd_left hdiv_dvd⟩
    have hfwd_inj : Set.InjOn fwd
        (((selbergSupportFinset (d + 1) W R).filter
          (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i)) : Finset _) : Set _) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have h1 := congr_arg Prod.fst hfeq
      have h2 : r₁ j = r₂ j := congr_arg Prod.snd hfeq
      refine funext (j.succAboveCases h2 fun i ↦ ?_)
      have hd₁ := (Finset.mem_filter.mp hr₁).2 i
      have hd₂ := (Finset.mem_filter.mp hr₂).2 i
      have hqi : r₁ (j.succAbove i) / a' i = r₂ (j.succAbove i) / a' i := congr_fun h1 i
      rw [← Nat.mul_div_cancel' hd₁, hqi, Nat.mul_div_cancel' hd₂]
    have hterm_eq : ∀ r ∈ (selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i)),
        (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
          ((r (j.succAbove i)).totient : ℝ) ^ 2) * (y r / ((r j).totient : ℝ)) =
        (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
          ((∏ i : Fin d, (μ ((fwd r).1 i) : ℝ) / (((fwd r).1 i).totient : ℝ) ^ 2) *
            (y (Fin.snoc (fun i ↦ a' i * (fwd r).1 i) (fwd r).2) / ((fwd r).2.totient : ℝ))) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, har⟩
      have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      have hr_recons : j.insertNth (r j) (fun i ↦ a' i * (r (j.succAbove i) / a' i)) = r := by
        refine funext (j.succAboveCases (j.insertNth_apply_same _ _) fun i ↦ ?_)
        simp only [Fin.insertNth_apply_succAbove, Nat.mul_div_cancel' (har i)]
      have hy_eq : y r = y (Fin.snoc (fun i ↦ a' i * (fwd r).1 i) (fwd r).2) := by
        conv_lhs => rw [← hr_recons]
        exact hy_symm j (r j) _
      have hprod_split : (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
          ((r (j.succAbove i)).totient : ℝ) ^ 2) =
          (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ∏ i : Fin d, (μ ((fwd r).1 i) : ℝ) / (((fwd r).1 i).totient : ℝ) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hri_sq : Squarefree (r (j.succAbove i)) :=
          (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1
        have hmul_i : a' i * (r (j.succAbove i) / a' i) = r (j.succAbove i) :=
          Nat.mul_div_cancel' (har i)
        have hcop_i : (a' i).Coprime (r (j.succAbove i) / a' i) :=
          (Nat.squarefree_mul_iff.mp (hmul_i.symm ▸ hri_sq)).1
        have hmu_i : (μ (r (j.succAbove i)) : ℝ) =
            (μ (a' i) : ℝ) * (μ (r (j.succAbove i) / a' i) : ℝ) := by
          conv_lhs => rw [← hmul_i]
          exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_i
        have htot_i : ((r (j.succAbove i)).totient : ℝ) =
            ((a' i).totient : ℝ) * ((r (j.succAbove i) / a' i).totient : ℝ) := by
          conv_lhs => rw [← hmul_i]
          rw [Nat.totient_mul hcop_i, Nat.cast_mul]
        dsimp [fwd]
        rw [hmu_i, htot_i]
        ring
      rw [hprod_split, hy_eq, mul_assoc]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image
      (f := fun p : (Fin d → ℕ) × ℕ ↦
        (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
          ((∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
            (y (Fin.snoc (fun i ↦ a' i * p.1 i) p.2) / (p.2.totient : ℝ)))) hfwd_inj]
    refine Finset.sum_subset hsub_img fun p _ hp_not ↦ ?_
    have hy0 : y (Fin.snoc (fun i ↦ a' i * p.1 i) p.2) = 0 := by
      by_contra hne
      have hsnoc := hy_supp _ hne
      let r := bwd p
      have hprod_eq : (∏ l : Fin (d + 1), r l) =
          ∏ l : Fin (d + 1), Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ a' i * p.1 i) p.2 l := by
        dsimp [r, bwd]
        rw [Fin.prod_univ_succAbove _ j, j.insertNth_apply_same, Fin.prod_univ_castSucc]
        simp only [Fin.insertNth_apply_succAbove, Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      have hr_mem : r ∈ selbergSupportFinset (d + 1) W R :=
        mem_selbergSupportFinset_iff.mpr ⟨hprod_eq ▸ hsnoc.1, hprod_eq ▸ hsnoc.2.1,
          hprod_eq ▸ hsnoc.2.2⟩
      have har : ∀ i, a' i ∣ r (j.succAbove i) := fun i ↦ by
        dsimp [r, bwd]; simp only [Fin.insertNth_apply_succAbove]; exact dvd_mul_right _ _
      have hfp : fwd r = p := by
        rcases p with ⟨m', r₀⟩
        dsimp [fwd, r, bwd]
        refine Prod.ext (funext fun i ↦ ?_) (by simp only [Fin.insertNth_apply_same])
        simp only [Fin.insertNth_apply_succAbove]
        exact Nat.mul_div_right (m' i) (ha'_pos i)
      exact hp_not (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr_mem, har⟩, hfp⟩)
    simp [hy0]
  · have hlhs : selbergS2LinearForm W R y j a' = 0 := by
      rw [selbergS2LinearForm_def]
      exact Finset.sum_eq_zero fun v' hv' ↦
        ite_eq_right fun hdvd ↦ ha' (mem_selbergSupportFinset_of_dvd hv' hdvd)
    rw [hlhs]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' _ ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun r₀ _ ↦ ?_))
    have hy0 : y (Fin.snoc (fun i ↦ a' i * m' i) r₀) = 0 := by
      by_contra hne
      have hsnoc := hy_supp _ hne
      have hdvd_prod : (∏ i : Fin d, a' i) ∣
          ∏ l : Fin (d + 1), Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ a' i * m' i) r₀ l := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_mul_distrib, mul_assoc]
        exact dvd_mul_right _ _
      have hpos : 1 ≤ ∏ l : Fin (d + 1),
          Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ a' i * m' i) r₀ l :=
        Nat.pos_of_ne_zero hsnoc.2.1.ne_zero
      exact ha' (mem_selbergSupportFinset_iff.mpr
        ⟨(Nat.le_of_dvd hpos hdvd_prod).trans_lt hsnoc.1,
          hsnoc.2.1.squarefree_of_dvd hdvd_prod,
          hsnoc.2.2.coprime_dvd_left hdvd_prod⟩)
    simp [hy0]

/-! ### 4. Concrete evaluation witnesses -/

/-- Explicit evaluation witness: the $1$-tuples in `Nat.selbergSupportFinset 1 2 4` are
`![1]` and `![3]`. -/
theorem selbergSupportFinset_one_two_four :
    selbergSupportFinset 1 2 4 = {![1], ![3]} := by
  ext v
  rw [mem_selbergSupportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  have hprod : (∏ i : Fin 1, v i) = v 0 := Fin.prod_univ_one v
  rw [hprod]
  constructor
  · rintro ⟨hlt, hsq, hcop⟩
    have hv0_pos : 1 ≤ v 0 := Nat.pos_of_ne_zero hsq.ne_zero
    have hodd : v 0 % 2 = 1 := by
      by_contra h; have h0 : v 0 % 2 = 0 := by omega
      have h2 : 2 ∣ Nat.gcd (v 0) 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hcop.gcd_eq_one] at h2; omega
    have hv0_cases : v 0 = 1 ∨ v 0 = 3 := by omega
    rcases hv0_cases with h1 | h3
    · left; ext i; rw [Fin.eq_zero i, h1]; rfl
    · right; ext i; rw [Fin.eq_zero i, h3]; rfl
  · rintro (rfl | rfl)
    · exact ⟨by decide, squarefree_one, by decide⟩
    · exact ⟨by decide, (by decide : Nat.Prime 3).squarefree, by decide⟩

/-- Explicit evaluation witness: for constant weight $y \equiv 1$ on
`Nat.selbergSupportFinset 1 2 4`, $\lambda_{![1]} = 1 + 1/2 = 3/2$. -/
theorem selbergTupleLambda_one_two_four_one :
    selbergTupleLambda 2 4 (fun _ : Fin 1 → ℕ ↦ (1 : ℝ)) ![1] = 3 / 2 := by
  have hmem : (![1] : Fin 1 → ℕ) ∈ selbergSupportFinset 1 2 4 := by
    rw [selbergSupportFinset_one_two_four]; simp
  have hne : (![1] : Fin 1 → ℕ) ≠ ![3] := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  rw [selbergTupleLambda_def, ite_eq_left hmem, selbergSupportFinset_one_two_four,
    Finset.sum_pair hne]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, mul_one, one_mul, Fin.forall_fin_one, one_dvd, ↓reduceIte,
    totient_one]
  have htot3 : (3 : ℕ).totient = 2 := by decide
  rw [htot3]
  norm_num

end Nat
