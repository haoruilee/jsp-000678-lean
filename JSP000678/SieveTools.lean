/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import TauCeti.NumberTheory.Chebyshev.Mertens

/-!
# Sieve, Mertens, and Arithmetic-Progression Tools for JSP-000678 (Erdős Problem #822)

Wrappers around the vendored Apache-2.0 `PaperLib` / `TauCeti` slice providing all analytic
inputs for Gabdullin–Iudelevich–Luca (2024), Section 5.1:

1. Explicit Brun–Titchmarsh on `Finset.Ioc` and dyadic reciprocal-prime upper bounds.
2. 2D linear-equation prime-pair upper bound (`#{p₁ ≤ X₁, p₂ ≤ X₂ : a p₁ - b p₂ = c}`) via
   `LargeSieve.montgomery_arithmetic_large_sieve` and an elementary `u`-coprime/`v`-unrestricted
   lower bound on `largeSieveDenom`.
3. Smooth part `smoothPart m y`, `y`-rough reciprocal sum `∑_{t ≤ T, P⁻(t) > y} 1/t ≪ log T / log y`,
   and Mertens sum/product bounds.
4. Brun's pure sieve upper bound for integers divisible by at most one prime from a finite set,
   plus uniform Siegel–Walfisz lower bound on `∑_{p ∈ (y₁, z], p ≡ 1 [MOD t]} 1/p`.
5. Dyadic prime-counting lower bound `π(2N) - π(N) ≥ N / (4 log(2N))` for large `N`.
-/

public section

namespace JSP000678

open Finset Nat

/-! ### 0. Elementary harmonic, quadratic-tail, and factorization helpers -/

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_insert_le_nonneg {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; linarith [hf a]
  · rw [Finset.sum_insert ha]

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

private lemma prod_le_prod_real {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a u))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a u)).trans (hfg a (Finset.mem_insert_self a u)))

private lemma prod_le_prod_of_subset_one_le_real {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hst : s ⊆ t) (hf1 : ∀ x ∈ t, x ∉ s → 1 ≤ f x) (hf0 : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hsd : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [hsd, Finset.prod_union Finset.disjoint_sdiff]
  have hge1 : ∀ u : Finset α, (∀ x ∈ u, 1 ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u; induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a w ha ih =>
      intro h; rw [Finset.prod_insert ha]
      have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a w)
      have h2 : 1 ≤ ∏ x ∈ w, f x := ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
      nlinarith
  have hpr1 : 1 ≤ ∏ x ∈ t \ s, f x := hge1 _ fun x hx ↦
    hf1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  exact le_mul_of_one_le_right (Finset.prod_nonneg hf0) hpr1

private lemma nat_factorization_prod_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
      n.factorization.prod (fun p e ↦ p ^ e) := by
    simp [Finsupp.prod, Nat.support_factorization]
  rw [heq]
  exact Nat.factorization_prod_pow_eq_self (f := n.factorization) (fun p hp ↦
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)) |> fun _ ↦
    Nat.prod_factorization_pow_eq_self hn

theorem log_succ_le_sum_Icc_inv (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
    have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm1_pos.ne']; ring
    linarith

theorem sum_Icc_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm1_pos.ne']; ring
    linarith

theorem sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ r hr ih =>
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext x; simp; omega,
          Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith
    exact (htele K (Nat.pos_of_ne_zero hK)).trans
      (by linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity])

theorem sum_Ioc_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  · push Not at hab
    have htele : ∀ n : ℕ, a ≤ n →
        ∑ k ∈ Finset.Ioc a n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [show Finset.Ioc a (r + 1) = insert (r + 1) (Finset.Ioc a r) by ext x; simp; omega,
          Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith
    exact (htele b hab.le).trans (by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity])

theorem prime_dvd_finset_prod_nat {ι : Type*} {q : ℕ} (hq : q.Prime) (s : Finset ι) (f : ι → ℕ)
    (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hq.not_isUnit
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x t, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

theorem exists_sq_mul_sqfree {n : ℕ} (hn : 0 < n) :
    ∃ s a : ℕ, 0 < s ∧ 0 < a ∧ Squarefree a ∧ n = s ^ 2 * a := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨1, m, zero_lt_one, hn, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, q, hq⟩ := hsq
      have hq_pos : 0 < q := by
        by_contra h0; push Not at h0
        have : q = 0 := by omega
        subst this; simp at hq; omega
      have hq_lt : q < m := by
        have hp2 : 2 ≤ p * p := by have := hp.two_le; nlinarith
        nlinarith
      obtain ⟨s, a, hs, ha, hsqa, heq⟩ := ih q hq_lt hq_pos
      exact ⟨p * s, a, Nat.mul_pos hp.pos hs, ha, hsqa, by rw [hq, heq]; ring⟩

theorem split_by_prime_pred (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (hn : 0 < n) :
    ∃ d r : ℕ, 0 < d ∧ 0 < r ∧
      (∀ p : ℕ, p.Prime → p ∣ d → P p) ∧
      (∀ p : ℕ, p.Prime → p ∣ r → ¬ P p) ∧
      n = d * r := by
  let d := ∏ p ∈ n.primeFactors.filter P, p ^ (n.factorization p)
  let r := ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p), p ^ (n.factorization p)
  have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hr_pos : 0 < r := Finset.prod_pos fun p hp ↦
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprod : d * r = n := by
    dsimp [d, r]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact nat_factorization_prod_pow_eq_self hn.ne'
  refine ⟨d, r, hd_pos, hr_pos, ?_, ?_, hprod.symm⟩
  · intro q hq hqd
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod_nat hq _ _ hqd
    have heq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).mp
        (hq.dvd_of_dvd_pow hqp)
    exact heq ▸ (Finset.mem_filter.mp hp).2
  · intro q hq hqr
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod_nat hq _ _ hqr
    have heq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).mp
        (hq.dvd_of_dvd_pow hqp)
    exact heq ▸ (Finset.mem_filter.mp hp).2

/-- `div / φ(M)` product equality: `∏_{p ∣ M} (p / (p - 1)) = M / φ(M)`. -/
theorem prod_primeFactors_div_sub_one_eq_div_totient {M : ℕ} (hM : 1 ≤ M) :
    ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) = (M : ℝ) / (M.totient : ℝ) := by
  have hnat := Nat.totient_mul_prod_primeFactors M
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hsub_ne : ∀ p ∈ M.primeFactors, ((p : ℝ) - 1) ≠ 0 := fun p hp ↦ by
    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hprod_sub : (∏ p ∈ M.primeFactors, ((p : ℝ) - 1)) =
      ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos, Nat.cast_one]
  have hprod_p_ne : (∏ p ∈ M.primeFactors, (p : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).pos.ne'
  have hprod_sub_ne : (∏ p ∈ M.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsub_ne
  rw [Finset.prod_div_distrib, div_eq_div_iff hprod_sub_ne hphi_pos.ne', hprod_sub]
  have hreal : (M.totient : ℝ) * ((∏ p ∈ M.primeFactors, p : ℕ) : ℝ) =
      (M : ℝ) * ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_prod] at hreal
  linarith

/-- `M / φ(M) ≤ 2 * ∏_{p ∣ M} (1 + 1 / p)` for every `M ≥ 1`. -/
theorem div_totient_le_two_mul_prod_one_add_inv {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) / (M.totient : ℝ) ≤ 2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) := by
  rw [← prod_primeFactors_div_sub_one_eq_div_totient hM]
  have hsplit : ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      (∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ))) *
        ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]; ring
  rw [hsplit]
  have hbound : ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) ^ 2 - 1)) ≤ 2 := by
    let Pmax := M.primeFactors.sup id + 2
    calc ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) ^ 2 - 1))
        ≤ ∏ k ∈ Finset.Icc 2 Pmax, (1 + 1 / ((k : ℝ) ^ 2 - 1)) := by
          have hsub : M.primeFactors ⊆ Finset.Icc 2 Pmax := fun p hp ↦
            Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
              (Finset.le_sup (f := id) hp).trans (Nat.le_add_right _ 2)⟩
          refine prod_le_prod_of_subset_one_le_real hsub (fun k hk _ ↦ ?_) (fun p hp ↦ ?_)
          · have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
            linarith [div_nonneg (zero_le_one (α := ℝ)) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
          · have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
            linarith [div_nonneg (zero_le_one (α := ℝ)) (by nlinarith : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1)]
      _ ≤ 2 := by
          have htele : ∀ n : ℕ, 2 ≤ n →
              ∏ k ∈ Finset.Icc 2 n, (1 + 1 / ((k : ℝ) ^ 2 - 1)) =
                2 * ((n : ℝ) / ((n : ℝ) + 1)) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ r hr ih =>
              rw [show Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) by
                  ext x; simp; omega, Finset.prod_insert (by simp), ih]
              have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
              push_cast
              field_simp [show (r : ℝ) + 1 ≠ 0 by linarith,
                show (r : ℝ) + 1 + 1 ≠ 0 by linarith,
                show ((r : ℝ) + 1) ^ 2 - 1 ≠ 0 by nlinarith]
              ring
          rw [htele Pmax (by dsimp [Pmax]; omega)]
          have hpos : (0 : ℝ) < (Pmax : ℝ) + 1 := by positivity
          have : (Pmax : ℝ) / ((Pmax : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
          linarith
  have hprod_nn : 0 ≤ ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ ↦ by positivity
  calc (∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ))) * ∏ p ∈ M.primeFactors, (1 + 1 / ((p : ℝ) ^ 2 - 1))
      ≤ (∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left hbound hprod_nn
    _ = 2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) := by ring

private lemma finset_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {n : ℕ}
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cop : a.Coprime (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hp) (fun h ↦ ha (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t)))
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp)))

open Classical in
/-- Sum of `1 / d` over all `M`-smooth integers `d ≤ R` is at most `M / φ(M)`. -/
theorem sum_smooth_inv_le_div_totient {M R : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M), (1 : ℝ) / d) ≤
      (M : ℝ) / (M.totient : ℝ) := by
  rw [← prod_primeFactors_div_sub_one_eq_div_totient hM]
  have hgen : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      (∑ d ∈ (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ S), (1 : ℝ) / d) ≤
        ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    intro S hSp
    induction S using Finset.induction_on with
    | empty =>
      have hsub : (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ (∅ : Finset ℕ)) ⊆
          {1} := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hdp⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
        refine Finset.mem_singleton.mpr ?_
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact Finset.notMem_empty p (hdp p hp hpd)
      calc _ ≤ ∑ d ∈ ({1} : Finset ℕ), (1 : ℝ) / d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = 1 := by simp
    | @insert q T hq ih =>
      have hq_pr : q.Prime := hSp q (Finset.mem_insert_self q T)
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp ↦ hSp p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert hq]
      let A := (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ insert q T)
      let B := (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ T)
      have hmap : A ⊆ ((Finset.range (R + 1)) ×ˢ B).image (fun ea ↦ q ^ ea.1 * ea.2) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hdp⟩
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
        have hd_le : d ≤ R := (Finset.mem_Icc.mp hdI).2
        let e := d.factorization q
        let a := d / q ^ e
        have hqe_dvd : q ^ e ∣ d := Nat.ordProj_dvd d q
        have hprod : q ^ e * a = d := Nat.mul_div_cancel' hqe_dvd
        have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
        have ha_le : a ≤ R := (Nat.le_of_dvd hd_pos ⟨q ^ e, by linarith⟩).trans hd_le
        have he_le : e < R + 1 := by
          have : e < 2 ^ e := Nat.lt_two_pow_self
          have : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq_pr.two_le e
          have : q ^ e ≤ d := Nat.le_of_dvd hd_pos hqe_dvd
          omega
        have ha_T : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ T := by
          intro p hp hpa
          have hmem := hdp p hp (hpa.trans ⟨q ^ e, by linarith⟩)
          rcases Finset.mem_insert.mp hmem with rfl | hpT
          · exfalso
            exact absurd (Nat.dvd_trans (mul_dvd_mul_left (p ^ e) hpa) (by rw [hprod]))
              (by rw [← pow_succ]; exact Nat.pow_succ_factorization_not_dvd hd_pos.ne' hq_pr)
          · exact hpT
        exact Finset.mem_image.mpr ⟨(e, a),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_le,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_T⟩⟩, hprod⟩
      have hgeom : ∑ e ∈ Finset.range (R + 1), (1 : ℝ) / (q : ℝ) ^ e ≤
          (q : ℝ) / ((q : ℝ) - 1) := by
        have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq_pr.two_le
        have hinv_lt : (1 : ℝ) / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hsum_eq : ∑ e ∈ Finset.range (R + 1), (1 : ℝ) / (q : ℝ) ^ e =
            (1 - ((1 : ℝ) / q) ^ (R + 1)) / (1 - (1 : ℝ) / q) := by
          have hg := geom_sum_eq hinv_lt.ne (R + 1)
          have hcongr : ∑ e ∈ Finset.range (R + 1), (1 : ℝ) / (q : ℝ) ^ e =
              ∑ e ∈ Finset.range (R + 1), ((1 : ℝ) / q) ^ e :=
            Finset.sum_congr rfl fun e _ ↦ by rw [one_div_pow]
          rw [hcongr, hg]
          have hne : (1 : ℝ) / q - 1 ≠ 0 := by linarith
          have hne2 : 1 - (1 : ℝ) / q ≠ 0 := by linarith
          rw [show (1 - ((1 : ℝ) / q) ^ (R + 1)) = -(((1 : ℝ) / q) ^ (R + 1) - 1) by ring,
            show (1 - (1 : ℝ) / q) = -((1 : ℝ) / q - 1) by ring, neg_div_neg_eq]
        rw [hsum_eq]
        have hnum : 1 - ((1 : ℝ) / q) ^ (R + 1) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ ((1 : ℝ) / q) ^ (R + 1) by positivity]
        have hden : 1 - (1 : ℝ) / q = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [show (q : ℝ) ≠ 0 by linarith]
        rw [hden]
        calc (1 - ((1 : ℝ) / q) ^ (R + 1)) / (((q : ℝ) - 1) / (q : ℝ))
            ≤ 1 / (((q : ℝ) - 1) / (q : ℝ)) :=
              div_le_div_of_nonneg_right hnum (div_nonneg (by linarith) (by linarith))
          _ = (q : ℝ) / ((q : ℝ) - 1) := by field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]
      calc ∑ d ∈ A, (1 : ℝ) / d
          ≤ ∑ d ∈ ((Finset.range (R + 1)) ×ˢ B).image (fun ea ↦ q ^ ea.1 * ea.2), (1 : ℝ) / d :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ ea ∈ (Finset.range (R + 1)) ×ˢ B, (1 : ℝ) / ((q ^ ea.1 * ea.2 : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = (∑ e ∈ Finset.range (R + 1), (1 : ℝ) / (q : ℝ) ^ e) * (∑ a ∈ B, (1 : ℝ) / a) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            push_cast; ring
        _ ≤ ((q : ℝ) / ((q : ℝ) - 1)) * ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) :=
            mul_le_mul hgeom (ih hT_pr) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (div_nonneg (by positivity) (by
                have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq_pr.two_le; linarith))
  refine (le_trans (le_of_eq ?_) (hgen M.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp))
  have hM0 : M ≠ 0 := by omega
  refine Finset.sum_congr (by
    ext d; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ forall_congr' fun p ↦ forall_congr' fun hp ↦
      forall_congr' fun _ ↦ ?_
    exact ⟨fun h ↦ Nat.mem_primeFactors.mpr ⟨hp, h, hM0⟩,
      fun h ↦ (Nat.mem_primeFactors.mp h).2.1⟩) fun _ _ ↦ rfl

/-! ### 1. Brun–Titchmarsh on `Finset.Ioc` and dyadic reciprocal bounds -/

/-- Explicit Brun–Titchmarsh bound on `(lo, hi]` for primes `p ≡ a [MOD k]` with `a.Coprime k`
and `2 * k ≤ hi - lo`. -/
theorem brun_titchmarsh_Ioc {k a lo hi : ℕ} (hk : 1 ≤ k) (ha : a.Coprime k)
    (hlen : 2 * k ≤ hi - lo) :
    (((Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      14 * ((hi - lo : ℕ) : ℝ) / ((k.totient : ℝ) * Real.log (((hi - lo : ℕ) : ℝ) / (k : ℝ))) := by
  have : NeZero k := ⟨by omega⟩
  have hunit : IsUnit (a : ZMod k) := (ZMod.isUnit_iff_coprime a k).mpr ha
  have hBT := LargeSieve.brun_titchmarsh_bound (k := k) hunit
    (x := (lo : ℝ)) (y := ((hi - lo : ℕ) : ℝ))
    (Nat.cast_nonneg lo) (by exact_mod_cast hlen)
  have hsum_eq : (lo : ℝ) + ((hi - lo : ℕ) : ℝ) = (hi : ℝ) := by
    have h := congr_arg (Nat.cast : ℕ → ℝ) (Nat.add_sub_of_le (by omega : lo ≤ hi))
    simpa [Nat.cast_add] using h
  rw [hsum_eq] at hBT
  have hcard_eq : (LargeSieve.primeCountMod k (a : ZMod k) (hi : ℝ) : ℝ) -
      (LargeSieve.primeCountMod k (a : ZMod k) (lo : ℝ) : ℝ) =
      (((Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD k])).card : ℝ) := by
    rw [LargeSieve.primeCountMod_def, LargeSieve.primeCountMod_def,
      Nat.floor_natCast hi, Nat.floor_natCast lo]
    have hsplit : (Finset.Icc 1 hi).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod k) = (a : ZMod k)) =
        (Finset.Icc 1 lo).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod k) = (a : ZMod k)) ∪
          (Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD k]) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc,
        ZMod.natCast_eq_natCast_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ lo
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 lo).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod k) = (a : ZMod k)))
        ((Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD k])) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]; ring
  rw [← hcard_eq]
  have hpi : 3 * Real.pi + 4 ≤ 14 := by linarith [Real.pi_lt_d2]
  have hlog_pos : 0 < Real.log (((hi - lo : ℕ) : ℝ) / (k : ℝ)) := by
    refine Real.log_pos ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [one_lt_div hk_pos]
    have : (2 : ℝ) * k ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hlen
    linarith
  have hden_nn : 0 ≤ (k.totient : ℝ) * Real.log (((hi - lo : ℕ) : ℝ) / (k : ℝ)) := by positivity
  exact hBT.le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hden_nn)

/-- Dyadic upper bound for `∑_{p ∈ (lo, hi], p prime, p ≡ a [MOD k]} 1 / p` when `2 * k ≤ lo`
and `lo ≤ hi`, given `L ≤ log (lo / k)`. -/
theorem sum_prime_inv_Ioc_modEq_le_of_log_ge {k a lo hi : ℕ} {L : ℝ}
    (hk : 1 ≤ k) (ha : a.Coprime k) (hlo : 2 * k ≤ lo) (hlohi : lo ≤ hi)
    (hL_pos : 0 < L) (hL : L ≤ Real.log ((lo : ℝ) / (k : ℝ))) :
    (∑ p ∈ (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p) ≤
      (14 / ((k.totient : ℝ) * L)) * (1 + Real.log ((hi : ℝ) / (lo : ℝ)) / Real.log 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlo_pos : (0 : ℝ) < lo := Nat.cast_pos.mpr (by omega)
  have htot_pos : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  let J : ℕ := ⌊Real.log ((hi : ℝ) / (lo : ℝ)) / Real.log 2⌋₊ + 1
  have hcov : (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]) ⊆
      (Finset.range J).biUnion fun j ↦
        (Finset.Ioc (lo * 2 ^ j) (lo * 2 ^ (j + 1))).filter
          (fun p ↦ p.Prime ∧ p ≡ a [MOD k]) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_I, hp_pr⟩
    rcases Finset.mem_Ioc.mp hp_I with ⟨hlo_p, hp_hi⟩
    let j : ℕ := Nat.log 2 ((p - 1) / lo)
    have hq_pos : 1 ≤ (p - 1) / lo := Nat.div_pos (by omega) (by omega)
    have hpow_le : 2 ^ j ≤ (p - 1) / lo := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : (p - 1) / lo < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlo_j : lo * 2 ^ j < p := by
      have h1 := Nat.mul_le_mul_left lo hpow_le
      have h2 := Nat.mul_div_le (p - 1) lo
      omega
    have hp_j1 : p ≤ lo * 2 ^ (j + 1) := by
      have h1 := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < lo)
      have h2 := Nat.mul_le_mul_left lo (show (p - 1) / lo + 1 ≤ 2 ^ (j + 1) from hlt_pow)
      omega
    have hj_lt : j < J := by
      have h2j_le : (2 : ℝ) ^ j ≤ (hi : ℝ) / (lo : ℝ) := by
        rw [le_div_iff₀ hlo_pos]
        have : lo * 2 ^ j ≤ hi := hlo_j.le.trans hp_hi
        exact_mod_cast (by linarith : 2 ^ j * lo ≤ hi)
      have hlog_le : (j : ℝ) * Real.log 2 ≤ Real.log ((hi : ℝ) / (lo : ℝ)) := by
        have := Real.log_le_log (by positivity) h2j_le
        rwa [Real.log_pow] at this
      have hj_fl : j ≤ ⌊Real.log ((hi : ℝ) / (lo : ℝ)) / Real.log 2⌋₊ :=
        Nat.le_floor ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_le)
      dsimp [J]; omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_j, hp_j1⟩, hp_pr⟩⟩
  have hpiece : ∀ j : ℕ,
      (∑ p ∈ (Finset.Ioc (lo * 2 ^ j) (lo * 2 ^ (j + 1))).filter
        (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p) ≤
      14 / ((k.totient : ℝ) * L) := by
    intro j
    let u := lo * 2 ^ j
    have hu_ge : lo ≤ u := Nat.le_mul_of_pos_right lo (by positivity)
    have hdiff : lo * 2 ^ (j + 1) - u = u := by dsimp [u]; ring_nf; omega
    have hBT := brun_titchmarsh_Ioc hk ha (by rw [hdiff]; omega : 2 * k ≤ lo * 2 ^ (j + 1) - u)
    rw [hdiff] at hBT
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
    have hlog_ge : L ≤ Real.log ((u : ℝ) / (k : ℝ)) :=
      hL.trans (Real.log_le_log (div_pos hlo_pos hk_pos)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu_ge) hk_pos.le))
    calc ∑ p ∈ (Finset.Ioc u (lo * 2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]),
            (1 : ℝ) / p
        ≤ ∑ _p ∈ (Finset.Ioc u (lo * 2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]),
            (1 : ℝ) / u :=
          Finset.sum_le_sum fun p hp ↦
            one_div_le_one_div_of_le hu_pos
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
      _ = (((Finset.Ioc u (lo * 2 ^ (j + 1))).filter
            (fun p ↦ p.Prime ∧ p ≡ a [MOD k])).card : ℝ) * ((1 : ℝ) / u) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (14 * (u : ℝ) / ((k.totient : ℝ) * Real.log ((u : ℝ) / (k : ℝ)))) * ((1 : ℝ) / u) :=
          mul_le_mul_of_nonneg_right hBT (by positivity)
      _ = 14 / ((k.totient : ℝ) * Real.log ((u : ℝ) / (k : ℝ))) := by field_simp [hu_pos.ne']
      _ ≤ 14 / ((k.totient : ℝ) * L) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos htot_pos hL_pos)
            (mul_le_mul_of_nonneg_left hlog_ge htot_pos.le)
  calc ∑ p ∈ (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p
      ≤ ∑ p ∈ (Finset.range J).biUnion (fun j ↦
          (Finset.Ioc (lo * 2 ^ j) (lo * 2 ^ (j + 1))).filter
            (fun p ↦ p.Prime ∧ p ≡ a [MOD k])), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ j ∈ Finset.range J, ∑ p ∈ (Finset.Ioc (lo * 2 ^ j) (lo * 2 ^ (j + 1))).filter
          (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p :=
        sum_biUnion_le_nonneg _ _ (fun p : ℕ ↦ (1 : ℝ) / p) (fun _ ↦ by positivity)
    _ ≤ ∑ _j ∈ Finset.range J, (14 / ((k.totient : ℝ) * L)) :=
        Finset.sum_le_sum fun j _ ↦ hpiece j
    _ = (J : ℝ) * (14 / ((k.totient : ℝ) * L)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + Real.log ((hi : ℝ) / (lo : ℝ)) / Real.log 2) * (14 / ((k.totient : ℝ) * L)) := by
        have hfl := Nat.floor_le
          (div_nonneg (Real.log_nonneg ((one_le_div hlo_pos).mpr (Nat.cast_le.mpr hlohi)))
            (Real.log_pos one_lt_two).le)
        exact mul_le_mul_of_nonneg_right (by dsimp [J]; push_cast; linarith) (by positivity)
    _ = (14 / ((k.totient : ℝ) * L)) * (1 + Real.log ((hi : ℝ) / (lo : ℝ)) / Real.log 2) := by ring

/-- Doubling-of-log upper bound for `∑_{p ∈ (lo, hi], p prime, p ≡ a [MOD k]} 1 / p`
(`2 * k ≤ lo ≤ hi`), giving `O((1 + log(log(hi/k) + 2)) / φ(k))`. -/
theorem sum_prime_inv_Ioc_modEq_le_log_log {k a lo hi : ℕ}
    (hk : 1 ≤ k) (ha : a.Coprime k) (hlo : 2 * k ≤ lo) (hlohi : lo ≤ hi) :
    (∑ p ∈ (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p) ≤
      (120 / (k.totient : ℝ)) * (1 + Real.log (Real.log ((hi : ℝ) / (k : ℝ)) + 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htot_pos : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let logU : ℝ := Real.log ((hi : ℝ) / (k : ℝ))
  have hlogU_ge : Real.log 2 ≤ logU :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hk_pos).mpr (by exact_mod_cast (by omega : 2 * k ≤ hi)))
  let S : ℕ := ⌊Real.log (logU / Real.log 2) / Real.log 2⌋₊ + 1
  let lo_s (s : ℕ) : ℕ := max (2 * k) (2 ^ (2 ^ s) * k)
  let hi_s (s : ℕ) : ℕ := 2 ^ (2 ^ (s + 1)) * k
  have hcov : (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]) ⊆
      (Finset.range S).biUnion fun s ↦
        (Finset.Ioc (lo_s s - 1) (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_I, hp_pr⟩
    rcases Finset.mem_Ioc.mp hp_I with ⟨hlo_p, hp_hi⟩
    let m := Nat.log 2 (p / k)
    have hpk2 : 2 ≤ p / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hm1 : 1 ≤ m := by
      have h1 : 2 ^ 1 ≤ p / k := by simpa using hpk2
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h1
    let s := Nat.log 2 m
    have hs_pow : 2 ^ s ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : m < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hp_lo_s : 2 ^ (2 ^ s) * k ≤ p :=
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) hs_pow)).trans
        ((Nat.mul_le_mul_right k (Nat.pow_log_le_self 2 (by omega))).trans (Nat.div_mul_le_self p k))
    have hp_hi_s : p ≤ hi_s s := by
      have h1 : p / k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have h3 : 2 ^ (m + 1) ≤ 2 ^ (2 ^ (s + 1)) := Nat.pow_le_pow_right (by decide) hm_lt
      have h4 : p < k * (p / k + 1) := by
        have := Nat.div_add_mod p k; have := Nat.mod_lt p hk; nlinarith
      have h5 : k * (p / k + 1) ≤ k * 2 ^ (2 ^ (s + 1)) :=
        Nat.mul_le_mul_left k ((by omega : p / k + 1 ≤ 2 ^ (m + 1)).trans h3)
      dsimp [hi_s]; linarith
    have hs_lt : s < S := by
      have h2s_le : (2 : ℝ) ^ s * Real.log 2 ≤ logU := by
        have h1 : ((2 ^ (2 ^ s) : ℕ) : ℝ) ≤ (hi : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast (hp_lo_s.trans hp_hi)
        have h2 := Real.log_le_log (by positivity) h1
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
        simpa [Nat.cast_pow, Nat.cast_ofNat] using h2
      have hlog_le : (s : ℝ) * Real.log 2 ≤ Real.log (logU / Real.log 2) := by
        have := Real.log_le_log (by positivity) ((le_div_iff₀ hlog2_pos).mpr h2s_le)
        rwa [Real.log_pow] at this
      have hs_fl := Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr hlog_le)
      dsimp [S]; omega
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by
        have : lo_s s ≤ p := max_le (by omega) hp_lo_s; omega, hp_hi_s⟩, hp_pr⟩⟩
  have hshell : ∀ s : ℕ,
      (∑ p ∈ (Finset.Ioc (lo_s s - 1) (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]),
        (1 : ℝ) / p) ≤ 60 / (k.totient : ℝ) := by
    intro s
    let A := lo_s s
    have hA_eq : A = 2 ^ (2 ^ s) * k := by
      dsimp [A, lo_s]
      exact max_eq_right (Nat.mul_le_mul_right k (by
        have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by decide) this))
    have hA_ge : 2 * k ≤ A := by dsimp [A, lo_s]; exact le_max_left _ _
    have hA_le_hi : A ≤ hi_s s := by
      rw [hA_eq]; dsimp [hi_s]
      exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ s)))
    have hlogA : (2 : ℝ) ^ s * Real.log 2 ≤ Real.log ((A : ℝ) / (k : ℝ)) := by
      have : ((A : ℝ) / (k : ℝ)) = (2 : ℝ) ^ (2 ^ s) := by
        rw [hA_eq]; push_cast; field_simp [hk_pos.ne']
      rw [this, Real.log_pow]; push_cast; rfl
    have hlog_ratio : Real.log ((hi_s s : ℝ) / (A : ℝ)) / Real.log 2 = (2 : ℝ) ^ s := by
      have hrat : (hi_s s : ℝ) / (A : ℝ) = (2 : ℝ) ^ (2 ^ s) := by
        rw [hA_eq]; dsimp [hi_s]; push_cast
        have : (2 : ℝ) ^ (2 ^ (s + 1)) = (2 : ℝ) ^ (2 ^ s) * (2 : ℝ) ^ (2 ^ s) := by
          rw [← _root_.pow_add]; congr 1; ring
        rw [this]; field_simp [hk_pos.ne']
      rw [hrat, Real.log_pow]; push_cast; field_simp [hlog2_pos.ne']
    have hmain := sum_prime_inv_Ioc_modEq_le_of_log_ge hk ha hA_ge hA_le_hi
      (by positivity : 0 < (2 : ℝ) ^ s * Real.log 2) hlogA
    rw [hlog_ratio] at hmain
    -- Handle possible single endpoint `p = A` (which contributes ≤ 1 / (2k) ≤ 1 / φ(k))
    have hsplit : (Finset.Ioc (A - 1) (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]) ⊆
        insert A ((Finset.Ioc A (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k])) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Ioc.mp hpI with ⟨hp1, hp2⟩
      by_cases heq : p = A
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp2⟩, hpr⟩))
    have hA_inv : (1 : ℝ) / (A : ℝ) ≤ 1 / (k.totient : ℝ) := by
      refine one_div_le_one_div_of_le htot_pos ?_
      have : k.totient ≤ k := Nat.totient_le k
      exact_mod_cast (by omega : k.totient ≤ A)
    have h2s_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have hbound_main : (14 / ((k.totient : ℝ) * ((2 : ℝ) ^ s * Real.log 2))) * (1 + (2 : ℝ) ^ s) ≤
        56 / (k.totient : ℝ) := by
      have h1 : (1 + (2 : ℝ) ^ s) / ((2 : ℝ) ^ s * Real.log 2) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc (14 / ((k.totient : ℝ) * ((2 : ℝ) ^ s * Real.log 2))) * (1 + (2 : ℝ) ^ s)
          = (14 / (k.totient : ℝ)) * ((1 + (2 : ℝ) ^ s) / ((2 : ℝ) ^ s * Real.log 2)) := by ring
        _ ≤ (14 / (k.totient : ℝ)) * 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 56 / (k.totient : ℝ) := by ring
    calc ∑ p ∈ (Finset.Ioc (A - 1) (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p
        ≤ ∑ p ∈ insert A ((Finset.Ioc A (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k])), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ ↦ by positivity)
      _ ≤ (1 : ℝ) / (A : ℝ) + ∑ p ∈ (Finset.Ioc A (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p :=
          sum_insert_le_nonneg _ _ (fun p : ℕ ↦ (1 : ℝ) / p) (fun _ ↦ by positivity)
      _ ≤ 1 / (k.totient : ℝ) + 56 / (k.totient : ℝ) := add_le_add hA_inv (hmain.trans hbound_main)
      _ = 57 / (k.totient : ℝ) := by ring
      _ ≤ 60 / (k.totient : ℝ) := div_le_div_of_nonneg_right (by norm_num) htot_pos.le
  have hS_le : (S : ℝ) ≤ 2 * (1 + Real.log (logU + 2)) := by
    have hfl : (⌊Real.log (logU / Real.log 2) / Real.log 2⌋₊ : ℝ) ≤
        Real.log (logU / Real.log 2) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by
        rw [one_le_div hlog2_pos]; exact hlogU_ge)) hlog2_pos.le)
    have h1 : logU / Real.log 2 ≤ 2 * logU := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    have h3 : Real.log (logU / Real.log 2) ≤ Real.log (2 * logU) :=
      Real.log_le_log (div_pos (by linarith) hlog2_pos) h1
    have h5 : Real.log (2 * logU) ≤ Real.log (logU + 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hdiv : Real.log (logU / Real.log 2) / Real.log 2 ≤ 2 * Real.log (logU + 2) + 1 := by
      rw [div_le_iff₀ hlog2_pos]
      have hlog_nn : 0 ≤ Real.log (logU + 2) := Real.log_nonneg (by linarith)
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [h3, h5, hlog2_ge, hlog2_le1]
    dsimp [S]; push_cast; linarith
  calc ∑ p ∈ (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p
      ≤ ∑ p ∈ (Finset.range S).biUnion (fun s ↦
          (Finset.Ioc (lo_s s - 1) (hi_s s)).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD k])), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ s ∈ Finset.range S, ∑ p ∈ (Finset.Ioc (lo_s s - 1) (hi_s s)).filter
          (fun p ↦ p.Prime ∧ p ≡ a [MOD k]), (1 : ℝ) / p :=
        sum_biUnion_le_nonneg _ _ (fun p : ℕ ↦ (1 : ℝ) / p) (fun _ ↦ by positivity)
    _ ≤ ∑ _s ∈ Finset.range S, (60 / (k.totient : ℝ)) := Finset.sum_le_sum fun s _ ↦ hshell s
    _ = (60 / (k.totient : ℝ)) * (S : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (60 / (k.totient : ℝ)) * (2 * (1 + Real.log (logU + 2))) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = (120 / (k.totient : ℝ)) * (1 + Real.log (logU + 2)) := by ring

/-! ### 2. 2D linear prime-pair bound via Montgomery's arithmetic large sieve -/

private lemma largeSieveDenom_linear_pair_ge {Q M : ℕ} (hQ : 4 ≤ Q) (hM : 1 ≤ M) (h2M : 2 ∣ M) :
    ((M.totient : ℝ) / (M : ℝ)) * (Real.log (Q : ℝ)) ^ 2 / 128 ≤
      LargeSieve.largeSieveDenom Q (fun p ↦ if p ∣ M then 1 else 2) := by
  let ω : ℕ → ℕ := fun p ↦ if p ∣ M then 1 else 2
  let g (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)
  have hω_lt : ∀ p : ℕ, p.Prime → ω p < p := fun p hpr ↦ by
    dsimp [ω]; split_ifs with hd
    · exact hpr.one_lt
    · have : p ≠ 2 := fun h2 ↦ hd (h2 ▸ h2M)
      have := hpr.two_le; omega
  let R := ⌊Real.sqrt (Q : ℝ)⌋₊
  have hR2 : 2 ≤ R := Nat.le_floor (by
    rw [show ((2 : ℕ) : ℝ) = Real.sqrt (2 ^ 2) by rw [Nat.cast_ofNat, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hQ))
  have hR_sq : R * R ≤ Q := by
    have h := Nat.floor_le (Real.sqrt_nonneg (Q : ℝ))
    have h2 : ((R * R : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      calc (R : ℝ) * (R : ℝ) ≤ Real.sqrt Q * Real.sqrt Q := mul_le_mul h h (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = Q := Real.mul_self_sqrt (Nat.cast_nonneg Q)
    exact_mod_cast h2
  let U := (Finset.Icc 1 R).filter (fun u ↦ u.Coprime M)
  let V := Finset.Icc 1 R
  let sqFreeQ := (Finset.Icc 1 Q).filter Squarefree
  -- Key elementary bound: `(∑_{u ∈ U} 1/u) * (∑_{v ∈ V} 1/v) ≤ 8 * largeSieveDenom Q ω`
  have hprod_le : (∑ u ∈ U, (1 : ℝ) / u) * (∑ v ∈ V, (1 : ℝ) / v) ≤
      8 * LargeSieve.largeSieveDenom Q ω := by
    -- Helper: for each `q ∈ sqFreeQ`, sum over `(a₁, d₂)` with `a₁ ∣ q_R`, `rad(d₂) = q_M`, `d₂ ≤ Q`
    let fiber (q : ℕ) : Finset (ℕ × ℕ) :=
      (q.divisors.filter (fun a₁ ↦ a₁.Coprime M)) ×ˢ
        ((Finset.Icc 1 Q).filter (fun d₂ ↦
          d₂.primeFactors = q.primeFactors.filter (· ∣ M)))
    have hfiber_le : ∀ q ∈ sqFreeQ,
        (∑ ad ∈ fiber q, (1 : ℝ) /
          ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ)) ≤ g q := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hq_sq⟩
      have hq_pos : 0 < q := (Finset.mem_Icc.mp hqI).1
      let qR := ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p
      let qM := ∏ p ∈ q.primeFactors.filter (· ∣ M), p
      have hq_eq : q = qM * qR := by
        dsimp [qM, qR]
        rw [Finset.prod_filter_mul_prod_filter_not]
        exact (Nat.prod_primeFactors_of_squarefree hq_sq).symm
      have hqM_qR_cop : qM.Coprime qR :=
        Nat.coprime_of_dvd fun p hp hpM hpR ↦ by
          obtain ⟨r₁, hr₁, hpr₁⟩ := prime_dvd_finset_prod_nat hp _ _ hpM
          obtain ⟨r₂, hr₂, hpr₂⟩ := prime_dvd_finset_prod_nat hp _ _ hpR
          have e1 := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₁).1)).mp hpr₁
          have e2 := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₂).1)).mp hpr₂
          exact (Finset.mem_filter.mp hr₂).2 (e2 ▸ e1.symm ▸ (Finset.mem_filter.mp hr₁).2)
      -- Count `a₁`: `q.divisors.filter (Coprime M) = qR.divisors`, card = `2^{|qR.primeFactors|}`
      have hdiv_eq : q.divisors.filter (fun a₁ ↦ a₁.Coprime M) = qR.divisors := by
        ext a₁; simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hcop⟩
          have hcop_qM : a₁.Coprime qM := Nat.coprime_of_dvd fun p hp hpa hpqM ↦ by
            obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hpqM
            have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hpr
            exact hp.not_isUnit (isUnit_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (e ▸ (Finset.mem_filter.mp hr).2)))
          refine ⟨hcop_qM.dvd_of_dvd_mul_left (hq_eq ▸ hdvd),
            (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).ne'⟩
        · rintro ⟨hdvd, hne⟩
          refine ⟨⟨hdvd.trans (hq_eq ▸ dvd_mul_left qR qM), hq_pos.ne'⟩,
            Nat.coprime_of_dvd fun p hp hpa hpM ↦ ?_⟩
          obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ (hpa.trans hdvd)
          have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hpr
          exact (Finset.mem_filter.mp hr).2 (e ▸ hpM)
      have hcard_a₁ : ((q.divisors.filter (fun a₁ ↦ a₁.Coprime M)).card : ℝ) =
          ∏ _p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), (2 : ℝ) := by
        rw [hdiv_eq]
        have hsq_R : Squarefree qR := hq_sq.squarefree_of_dvd (hq_eq ▸ dvd_mul_left qR qM)
        have hpf_R : qR.primeFactors = q.primeFactors.filter (fun p ↦ ¬ p ∣ M) := by
          ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hdvd, _⟩
            obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hdvd
            rcases Finset.mem_filter.mp hr with ⟨hr_pf, hr_nM⟩
            have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr_pf)).mp hpr
            subst e
            exact ⟨hr_pf |> fun h ↦ by
              exact ⟨hp, Nat.dvd_of_mem_primeFactors h, (Nat.mem_primeFactors.mp h).2.2⟩, hr_nM⟩
          · rintro ⟨hp_pf, hp_nM⟩
            have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr hp_pf
            exact ⟨hp_pf.1,
              Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp_mem, hp_nM⟩),
              (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne'⟩
        have hcard : qR.divisors.card = 2 ^ qR.primeFactors.card := by
          rw [Nat.card_divisors (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne']
          have h1 : ∀ p ∈ qR.primeFactors, qR.factorization p + 1 = 2 := fun p hp ↦ by
            have hqR_ne : qR ≠ 0 := (Finset.prod_pos fun r hr ↦
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne'
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hlt : qR.factorization p < 2 := by
              by_contra h2; push Not at h2
              have hd : p * p ∣ qR := by
                rw [← sq]; exact (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd qR p)
              exact hpr.not_isUnit (hsq_R p hd)
            have hge : 1 ≤ qR.factorization p :=
              (hpr.dvd_iff_one_le_factorization hqR_ne).mp (Nat.dvd_of_mem_primeFactors hp)
            omega
          rw [Finset.prod_congr rfl h1, Finset.prod_const]
        rw [hcard, hpf_R, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const]
      -- Bound `∑_{d₂ ≤ Q : d₂.primeFactors = T} 1/d₂ ≤ ∏_{p ∈ T} 1 / (p - 1)`
      have hd₂_bound : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
          (∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ ↦ d₂.primeFactors = T), (1 : ℝ) / d₂) ≤
            ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := by
        intro T hTp
        induction T using Finset.induction_on with
        | empty =>
          have hsub : (Finset.Icc 1 Q).filter (fun d₂ ↦ d₂.primeFactors = ∅) ⊆ {1} := by
            intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hdI, hpf⟩
            exact Finset.mem_singleton.mpr (by
              by_contra hne
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
              have := Nat.mem_primeFactors.mpr ⟨hp, hpd, (by have := (Finset.mem_Icc.mp hdI).1; omega)⟩
              rw [hpf] at this; exact Finset.notMem_empty p this)
          calc _ ≤ ∑ d ∈ ({1} : Finset ℕ), (1 : ℝ) / d :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
            _ = 1 := by simp
        | @insert p T' hpT' ih =>
          have hp_pr : p.Prime := hTp p (Finset.mem_insert_self p T')
          have hT'_pr : ∀ r ∈ T', r.Prime := fun r hr ↦ hTp r (Finset.mem_insert_of_mem hr)
          rw [Finset.prod_insert hpT']
          let S_ins := (Finset.Icc 1 Q).filter (fun d₂ ↦ d₂.primeFactors = insert p T')
          let S_T := (Finset.Icc 1 Q).filter (fun d₂ ↦ d₂.primeFactors = T')
          have hmap : S_ins ⊆ ((Finset.Icc 1 Q) ×ˢ S_T).image (fun ea ↦ p ^ ea.1 * ea.2) := by
            intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hdI, hpf⟩
            have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
            have hd_le : d ≤ Q := (Finset.mem_Icc.mp hdI).2
            let e := d.factorization p
            let a := d / p ^ e
            have he1 : 1 ≤ e := (hp_pr.dvd_iff_one_le_factorization hd_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors (hpf ▸ Finset.mem_insert_self p T'))
            have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
            have hprod : p ^ e * a = d := Nat.mul_div_cancel' hpe_dvd
            have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
            have ha_le : a ≤ Q := (Nat.le_of_dvd hd_pos ⟨p ^ e, by linarith⟩).trans hd_le
            have he_le : e ≤ Q :=
              (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp_pr.two_le e)).trans
                ((Nat.le_of_dvd hd_pos hpe_dvd).trans hd_le)
            have ha_pf : a.primeFactors = T' := by
              ext r; simp only [Nat.mem_primeFactors, ne_eq, ha_pos.ne', not_false_eq_true, and_true]
              constructor
              · rintro ⟨hr, hra⟩
                have hrm : r ∈ d.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hr, hra.trans ⟨p ^ e, by linarith⟩, hd_pos.ne'⟩
                rw [hpf] at hrm
                rcases Finset.mem_insert.mp hrm with rfl | hrT
                · exfalso
                  have hbad : r ^ (d.factorization r + 1) ∣ d := by
                    rw [show d.factorization r = e from rfl, pow_succ, ← hprod]
                    exact mul_dvd_mul_left (r ^ e) hra
                  exact Nat.pow_succ_factorization_not_dvd hd_pos.ne' hp_pr hbad
                · exact hrT
              · intro hrT
                have hrm : r ∈ insert p T' := Finset.mem_insert_of_mem hrT
                rw [← hpf] at hrm
                have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrm
                have hrd : r ∣ p ^ e * a := hprod ▸ Nat.dvd_of_mem_primeFactors hrm
                rcases hr_pr.dvd_mul.mp hrd with hrp | hra
                · exfalso
                  have := (Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp (hr_pr.dvd_of_dvd_pow hrp)
                  exact hpT' (this ▸ hrT)
                · exact ⟨hr_pr, hra⟩
            exact Finset.mem_image.mpr ⟨(e, a), Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨he1, he_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_pf⟩⟩, hprod⟩
          have hgeom : ∑ e ∈ Finset.Icc 1 Q, (1 : ℝ) / (p : ℝ) ^ e ≤
              (1 : ℝ) / ((p : ℝ) - 1) := by
            have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_pr.two_le
            have hinv_lt : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            have hshift : ∑ e ∈ Finset.Icc 1 Q, (1 : ℝ) / (p : ℝ) ^ e =
                ((1 : ℝ) / p) * ∑ e ∈ Finset.range Q, (1 : ℝ) / (p : ℝ) ^ e := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun e _ ↦ e - 1)
                (fun e he ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
                (fun e₁ h₁ e₂ h₂ heq ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
                (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
                (fun e he ↦ by
                  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
                  have hpe : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
                    conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
                  rw [hpe]; ring)
            rw [hshift]
            have hsum_eq : ∑ e ∈ Finset.range Q, (1 : ℝ) / (p : ℝ) ^ e =
                (1 - ((1 : ℝ) / p) ^ Q) / (1 - (1 : ℝ) / p) := by
              have hg := geom_sum_eq hinv_lt.ne Q
              have hcongr : ∑ e ∈ Finset.range Q, (1 : ℝ) / (p : ℝ) ^ e =
                  ∑ e ∈ Finset.range Q, ((1 : ℝ) / p) ^ e :=
                Finset.sum_congr rfl fun e _ ↦ by rw [one_div_pow]
              rw [hcongr, hg]
              have hne : (1 : ℝ) / p - 1 ≠ 0 := by linarith
              have hne2 : 1 - (1 : ℝ) / p ≠ 0 := by linarith
              rw [show (1 - ((1 : ℝ) / p) ^ Q) = -(((1 : ℝ) / p) ^ Q - 1) by ring,
                show (1 - (1 : ℝ) / p) = -((1 : ℝ) / p - 1) by ring, neg_div_neg_eq]
            rw [hsum_eq]
            have hnum : 1 - ((1 : ℝ) / p) ^ Q ≤ 1 := by
              linarith [show (0 : ℝ) ≤ ((1 : ℝ) / p) ^ Q by positivity]
            have hden : 1 - (1 : ℝ) / p = ((p : ℝ) - 1) / (p : ℝ) := by
              field_simp [show (p : ℝ) ≠ 0 by linarith]
            rw [hden]
            calc ((1 : ℝ) / p) * ((1 - ((1 : ℝ) / p) ^ Q) / (((p : ℝ) - 1) / (p : ℝ)))
                ≤ ((1 : ℝ) / p) * (1 / (((p : ℝ) - 1) / (p : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right hnum (div_nonneg (by linarith) (by linarith)))
                    (by positivity)
              _ = 1 / ((p : ℝ) - 1) := by
                  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
          calc ∑ d ∈ S_ins, (1 : ℝ) / d
              ≤ ∑ d ∈ ((Finset.Icc 1 Q) ×ˢ S_T).image (fun ea ↦ p ^ ea.1 * ea.2), (1 : ℝ) / d :=
                Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ by positivity)
            _ ≤ ∑ ea ∈ (Finset.Icc 1 Q) ×ˢ S_T, (1 : ℝ) / ((p ^ ea.1 * ea.2 : ℕ) : ℝ) :=
                Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
            _ = (∑ e ∈ Finset.Icc 1 Q, (1 : ℝ) / (p : ℝ) ^ e) * (∑ a ∈ S_T, (1 : ℝ) / a) := by
                rw [Finset.sum_product, Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
                push_cast; ring
            _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ r ∈ T', (1 : ℝ) / ((r : ℝ) - 1) :=
                mul_le_mul hgeom (ih hT'_pr) (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (div_nonneg zero_le_one (by
                    have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_pr.two_le; linarith))
      -- Combine `a₁` count and `d₂` bound into `g q`
      calc ∑ ad ∈ fiber q, (1 : ℝ) / ((qR : ℝ) * ad.2)
          = ((q.divisors.filter (fun a₁ ↦ a₁.Coprime M)).card : ℝ) * ((1 : ℝ) / qR) *
              ∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ ↦
                d₂.primeFactors = q.primeFactors.filter (· ∣ M)), (1 : ℝ) / d₂ := by
              dsimp [fiber]; rw [Finset.sum_product]
              have hcongr : ∀ a₁ ∈ q.divisors.filter (fun a₁ ↦ a₁.Coprime M),
                  ∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ ↦
                    d₂.primeFactors = q.primeFactors.filter (· ∣ M)),
                    (1 : ℝ) / ((qR : ℝ) * d₂) =
                  ((1 : ℝ) / qR) * ∑ d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ ↦
                    d₂.primeFactors = q.primeFactors.filter (· ∣ M)), (1 : ℝ) / d₂ := by
                intro _ _; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
              ring
        _ ≤ ((∏ _p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), (2 : ℝ)) * ((1 : ℝ) / qR)) *
              ∏ p ∈ q.primeFactors.filter (· ∣ M), (1 : ℝ) / ((p : ℝ) - 1) := by
              rw [hcard_a₁]
              exact mul_le_mul_of_nonneg_left
                (hd₂_bound _ fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
                (by positivity)
        _ = (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), (2 : ℝ) / (p : ℝ)) *
              ∏ p ∈ q.primeFactors.filter (· ∣ M), (1 : ℝ) / ((p : ℝ) - 1) := by
              congr 1; dsimp [qR]; rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib,
                ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun p _ ↦ by ring
        _ ≤ (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), (ω p : ℝ) / ((p : ℝ) - ω p)) *
              ∏ p ∈ q.primeFactors.filter (· ∣ M), (ω p : ℝ) / ((p : ℝ) - ω p) := by
              refine mul_le_mul ?_ ?_
                (Finset.prod_nonneg fun p hp ↦ div_nonneg zero_le_one (by
                  have : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
                  linarith))
                (Finset.prod_nonneg fun p hp ↦ by
                  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
                  have hlt : (ω p : ℝ) < p := Nat.cast_lt.mpr (hω_lt p hpr)
                  exact div_nonneg (Nat.cast_nonneg _) (by linarith))
              · refine prod_le_prod_real _ (fun p _ ↦ by positivity) fun p hp ↦ ?_
                rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_nM⟩
                have hpr := Nat.prime_of_mem_primeFactors hp_pf
                have hne2 : p ≠ 2 := fun h2 ↦ hp_nM (h2 ▸ h2M)
                have hp3_n : 3 ≤ p := by have := hpr.two_le; omega
                have hp3 : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp3_n
                rw [show ω p = 2 by dsimp [ω]; exact ite_eq_right hp_nM, Nat.cast_ofNat]
                exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              · refine le_of_eq (Finset.prod_congr rfl fun p hp ↦ ?_)
                rw [show ω p = 1 by dsimp [ω]; exact ite_eq_left (Finset.mem_filter.mp hp).2, Nat.cast_one]
        _ = g q := by
              dsimp [g]; rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    -- Map `U × V` into `(Icc 1 R)^3 × sqFreeQ.sigma fiber`!
    let Big := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)) ×ˢ
      (sqFreeQ.sigma fiber)
    let toUV : ((ℕ × ℕ × ℕ) × (q : ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun x ↦
      let k := x.1.1; let s₁ := x.1.2.1; let s₂ := x.1.2.2
      let q := x.2.1; let a₁ := x.2.2.1; let d₂ := x.2.2.2
      let qR := ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p
      (k * s₁ ^ 2 * a₁, k * s₂ ^ 2 * (qR / a₁) * d₂)
    have hsub_UV : U ×ˢ V ⊆ Big.image toUV := by
      intro uv huv
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      rcases Finset.mem_filter.mp hu with ⟨huI, hu_cop⟩
      have hu_pos : 0 < uv.1 := (Finset.mem_Icc.mp huI).1
      have hv_pos : 0 < uv.2 := (Finset.mem_Icc.mp hv).1
      have hu_le : uv.1 ≤ R := (Finset.mem_Icc.mp huI).2
      have hv_le : uv.2 ≤ R := (Finset.mem_Icc.mp hv).2
      let k := Nat.gcd uv.1 uv.2
      have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left uv.2 hu_pos
      let u' := uv.1 / k; let v' := uv.2 / k
      have hku : k * u' = uv.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hkv : k * v' = uv.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hu'_pos : 0 < u' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hku; omega
      have hv'_pos : 0 < v' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hkv; omega
      have hu'v'_cop : u'.Coprime v' := Nat.coprime_div_gcd_div_gcd hk_pos
      have hu'_cop : u'.Coprime M := hu_cop.coprime_dvd_left ⟨k, by linarith⟩
      obtain ⟨s₁, a₁, hs₁, ha₁, ha₁_sq, hu'_eq⟩ := exists_sq_mul_sqfree hu'_pos
      obtain ⟨d₂, r₂, hd₂, hr₂, hd₂_M, hr₂_nM, hv'_eq⟩ := split_by_prime_pred (· ∣ M) hv'_pos
      obtain ⟨s₂, a₂, hs₂, ha₂, ha₂_sq, hr₂_eq⟩ := exists_sq_mul_sqfree hr₂
      let qM := ∏ p ∈ d₂.primeFactors, p
      let q := qM * (a₁ * a₂)
      have ha₁_cop_M : a₁.Coprime M := hu'_cop.coprime_dvd_left ⟨s₁ ^ 2, by linarith⟩
      have ha₂_cop_M : a₂.Coprime M :=
        Nat.coprime_of_dvd fun p hp hpa hpM ↦ hr₂_nM p hp (hpa.trans ⟨s₂ ^ 2, by linarith⟩) hpM
      have ha₁_cop_a₂ : a₁.Coprime a₂ :=
        (hu'v'_cop.coprime_dvd_left ⟨s₁ ^ 2, by linarith⟩).coprime_dvd_right
          ⟨d₂ * s₂ ^ 2, by rw [hv'_eq, hr₂_eq]; ring⟩
      have hqM_cop_M' : ∀ p : ℕ, p.Prime → p ∣ qM → p ∣ M := fun p hp hpd ↦ by
        obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hpd
        exact hd₂_M p hp ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hpr ▸
          Nat.dvd_of_mem_primeFactors hr)
      have hqM_cop_a12 : qM.Coprime (a₁ * a₂) :=
        Nat.coprime_of_dvd fun p hp hpqM hpa12 ↦
          hp.not_isUnit (isUnit_of_dvd_one ((ha₁_cop_M.mul_left ha₂_cop_M).gcd_eq_one ▸
            Nat.dvd_gcd hpa12 (hqM_cop_M' p hp hpqM)))
      have hqM_sq : Squarefree qM := by
        refine (Nat.squarefree_iff_prime_squarefree).mpr fun p hp hpp ↦ ?_
        have hnodup := d₂.primeFactors.nodup
        have h1 : p ∈ d₂.primeFactors := by
          obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ (dvd_trans (dvd_mul_right p p) hpp)
          exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hpr ▸ hr
        have heq_p : qM = p * ∏ r ∈ d₂.primeFactors.erase p, r :=
          (Finset.mul_prod_erase d₂.primeFactors id h1).symm
        rw [heq_p] at hpp
        have hpdvd := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
        obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hpdvd
        have hr_eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))).mp hpr
        exact (Finset.notMem_erase p d₂.primeFactors) (hr_eq ▸ hr)
      have hq_sq : Squarefree q :=
        (Nat.squarefree_mul hqM_cop_a12).mpr ⟨hqM_sq, (Nat.squarefree_mul ha₁_cop_a₂).mpr ⟨ha₁_sq, ha₂_sq⟩⟩
      have hqM_le_d₂ : qM ≤ d₂ := Nat.le_of_dvd hd₂
        (finset_prod_dvd_of_pairwise_coprime
          (fun p₁ h₁ p₂ h₂ hne ↦
            (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁)
              (Nat.prime_of_mem_primeFactors h₂)).mpr hne)
          (fun p hp ↦ Nat.dvd_of_mem_primeFactors hp))
      have hq_pos : 0 < q := Nat.mul_pos (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
        (Nat.mul_pos ha₁ ha₂)
      have hq_le_Q : q ≤ Q := by
        have h1 : q ≤ u' * v' := by
          have : qM ≤ d₂ := hqM_le_d₂
          have : a₁ ≤ u' := by rw [hu'_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
          have : a₂ ≤ r₂ := by rw [hr₂_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
          have : qM * a₂ ≤ v' := by rw [hv'_eq]; exact Nat.mul_le_mul hqM_le_d₂ this
          calc q = a₁ * (qM * a₂) := by dsimp [q]; ring
            _ ≤ u' * v' := Nat.mul_le_mul ‹a₁ ≤ u'› this
        have h2 : u' * v' ≤ uv.1 * uv.2 := Nat.mul_le_mul (by rw [← hku]; exact Nat.le_mul_of_pos_left _ hk_pos)
          (by rw [← hkv]; exact Nat.le_mul_of_pos_left _ hk_pos)
        exact h1.trans (h2.trans ((Nat.mul_le_mul hu_le hv_le).trans hR_sq))
      have hd₂_le_Q : d₂ ≤ Q :=
        (by rw [hv'_eq]; exact Nat.le_mul_of_pos_right _ hr₂ : d₂ ≤ v').trans
          ((by rw [← hkv]; exact Nat.le_mul_of_pos_left _ hk_pos : v' ≤ uv.2).trans
            (hv_le.trans (by nlinarith : R ≤ Q)))
      have hqR_eq : (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p) = a₁ * a₂ := by
        have hpf : q.primeFactors.filter (fun p ↦ ¬ p ∣ M) = (a₁ * a₂).primeFactors := by
          ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hq_pos.ne',
            (Nat.mul_pos ha₁ ha₂).ne', not_false_eq_true, and_true]
          constructor
          · rintro ⟨⟨hp, hdvd⟩, hpnM⟩
            rcases hp.dvd_mul.mp hdvd with h1 | h2
            · exact absurd (hqM_cop_M' p hp h1) hpnM
            · exact ⟨hp, h2⟩
          · rintro ⟨hp, h2⟩
            refine ⟨⟨hp, h2.trans (dvd_mul_left _ _)⟩, fun hpM ↦ ?_⟩
            exact hp.not_isUnit (isUnit_of_dvd_one ((ha₁_cop_M.mul_left ha₂_cop_M).gcd_eq_one ▸
              Nat.dvd_gcd h2 hpM))
        rw [hpf, Nat.prod_primeFactors_of_squarefree ((Nat.squarefree_mul ha₁_cop_a₂).mpr ⟨ha₁_sq, ha₂_sq⟩)]
      have hd₂_pf_eq : d₂.primeFactors = q.primeFactors.filter (· ∣ M) := by
        ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hq_pos.ne', hd₂.ne',
          not_false_eq_true, and_true]
        constructor
        · intro ⟨hp, hpd₂⟩
          have hpM : p ∣ M := hd₂_M p hp hpd₂
          have hpqM : p ∣ qM := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpd₂, hd₂.ne'⟩)
          exact ⟨⟨hp, hpqM.trans (dvd_mul_right _ _)⟩, hpM⟩
        · rintro ⟨⟨hp, hpq⟩, hpM⟩
          rcases hp.dvd_mul.mp hpq with hpqM | hpa12
          · obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hpqM
            exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr)).mp hpr ▸
              ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩
          · exact absurd (isUnit_of_dvd_one ((ha₁_cop_M.mul_left ha₂_cop_M).gcd_eq_one ▸
              Nat.dvd_gcd hpa12 hpM)) hp.not_isUnit
      have hk_le : k ≤ R := (Nat.le_of_dvd hu_pos (Nat.gcd_dvd_left _ _)).trans hu_le
      have hs₁_le : s₁ ≤ R :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) s₁).trans
          ((by rw [hu'_eq]; exact Nat.le_mul_of_pos_right _ ha₁ : s₁ ^ 2 ≤ u').trans
            ((by rw [← hku]; exact Nat.le_mul_of_pos_left _ hk_pos : u' ≤ uv.1).trans hu_le))
      have hs₂_le : s₂ ≤ R :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) s₂).trans
          ((by rw [hv'_eq, hr₂_eq]
               calc s₂ ^ 2 = s₂ ^ 2 * 1 := by ring
                 _ ≤ s₂ ^ 2 * (d₂ * a₂) := Nat.mul_le_mul_left _ (Nat.mul_pos hd₂ ha₂)
                 _ = d₂ * (s₂ ^ 2 * a₂) := by ring : s₂ ^ 2 ≤ v').trans
            ((by rw [← hkv]; exact Nat.le_mul_of_pos_left _ hk_pos : v' ≤ uv.2).trans hv_le))
      have hmem_k : (k, s₁, s₂) ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs₁, hs₁_le⟩, Finset.mem_Icc.mpr ⟨hs₂, hs₂_le⟩⟩⟩
      have hmem_q : q ∈ sqFreeQ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le_Q⟩, hq_sq⟩
      have hmem_a₁ : a₁ ∈ q.divisors.filter (fun a₁ ↦ a₁.Coprime M) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨qM * a₂, by dsimp [q]; ring⟩, hq_pos.ne'⟩, ha₁_cop_M⟩
      have hmem_d₂ : d₂ ∈ (Finset.Icc 1 Q).filter (fun d₂ ↦
          d₂.primeFactors = q.primeFactors.filter (· ∣ M)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₂, hd₂_le_Q⟩, hd₂_pf_eq⟩
      have hmem_big : ((k, s₁, s₂), (⟨q, (a₁, d₂)⟩ : (q : ℕ) × (ℕ × ℕ))) ∈ Big :=
        Finset.mem_product.mpr ⟨hmem_k,
          Finset.mem_sigma.mpr ⟨hmem_q, Finset.mem_product.mpr ⟨hmem_a₁, hmem_d₂⟩⟩⟩
      have hval_uv : toUV ((k, s₁, s₂), ⟨q, (a₁, d₂)⟩) = uv := by
        change (k * s₁ ^ 2 * a₁,
          k * s₂ ^ 2 * ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p) / a₁) * d₂) = uv
        rw [hqR_eq, Nat.mul_div_cancel_left a₂ ha₁]
        refine Prod.ext ?_ ?_
        · calc k * s₁ ^ 2 * a₁ = k * (s₁ ^ 2 * a₁) := by ring
            _ = k * u' := by rw [← hu'_eq]
            _ = uv.1 := hku
        · calc k * s₂ ^ 2 * a₂ * d₂ = k * (d₂ * (s₂ ^ 2 * a₂)) := by ring
            _ = k * (d₂ * r₂) := by rw [← hr₂_eq]
            _ = k * v' := by rw [← hv'_eq]
            _ = uv.2 := hkv
      exact Finset.mem_image.mpr ⟨((k, s₁, s₂), ⟨q, (a₁, d₂)⟩), hmem_big, hval_uv⟩
    have hsum_eq : (∑ u ∈ U, (1 : ℝ) / u) * (∑ v ∈ V, (1 : ℝ) / v) =
        ∑ uv ∈ U ×ˢ V, (1 : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun uv _ ↦ by ring
    rw [hsum_eq]
    have hsum_big : ∑ x ∈ Big, (1 : ℝ) / (((toUV x).1 : ℝ) * ((toUV x).2 : ℝ)) ≤
        (∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2) *
          (∑ s₁ ∈ Finset.Icc 1 R, (1 : ℝ) / (s₁ : ℝ) ^ 2) *
          (∑ s₂ ∈ Finset.Icc 1 R, (1 : ℝ) / (s₂ : ℝ) ^ 2) *
          ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q,
            (1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ) := by
      have hterm_eq : ∀ (k s₁ s₂ q : ℕ) (ad : ℕ × ℕ), q ∈ sqFreeQ → ad ∈ fiber q →
          (1 : ℝ) / (((toUV ((k, s₁, s₂), ⟨q, ad⟩)).1 : ℝ) * ((toUV ((k, s₁, s₂), ⟨q, ad⟩)).2 : ℝ)) =
          ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (s₁ : ℝ) ^ 2) * ((1 : ℝ) / (s₂ : ℝ) ^ 2) *
            ((1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ)) := by
        intro k s₁ s₂ q ad hq had
        let qR := ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p
        rcases Finset.mem_filter.mp hq with ⟨_, hq_sq⟩
        have hqR_eq_mul : ad.1 * (qR / ad.1) = qR := by
          have ha1_cop_M := (Finset.mem_filter.mp (Finset.mem_product.mp had).1).2
          have ha1_dvd_q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp had).1).1
          have hq_eq : q = (∏ p ∈ q.primeFactors.filter (· ∣ M), p) * qR := by
            dsimp [qR]; rw [Finset.prod_filter_mul_prod_filter_not]
            exact (Nat.prod_primeFactors_of_squarefree hq_sq).symm
          have hcop : ad.1.Coprime (∏ p ∈ q.primeFactors.filter (· ∣ M), p) :=
            Nat.coprime_of_dvd fun p hp hpa hpqM ↦ by
              obtain ⟨r, hr, hpr⟩ := prime_dvd_finset_prod_nat hp _ _ hpqM
              have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hpr
              exact hp.not_isUnit (isUnit_of_dvd_one (ha1_cop_M.gcd_eq_one ▸
                Nat.dvd_gcd hpa (e ▸ (Finset.mem_filter.mp hr).2)))
          exact Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left (hq_eq ▸ ha1_dvd_q))
        dsimp [toUV]
        have hEq : ((k * s₁ ^ 2 * ad.1 : ℕ) : ℝ) * ((k * s₂ ^ 2 * (qR / ad.1) * ad.2 : ℕ) : ℝ) =
            (k : ℝ) ^ 2 * (s₁ : ℝ) ^ 2 * (s₂ : ℝ) ^ 2 * ((qR : ℝ) * ad.2) := by
          have hcast : ((ad.1 * (qR / ad.1) : ℕ) : ℝ) = (qR : ℝ) := by exact_mod_cast hqR_eq_mul
          push_cast at hcast ⊢
          calc (k : ℝ) * (s₁ : ℝ) ^ 2 * ad.1 * ((k : ℝ) * (s₂ : ℝ) ^ 2 * (qR / ad.1 : ℕ) * ad.2)
              = (k : ℝ) ^ 2 * (s₁ : ℝ) ^ 2 * (s₂ : ℝ) ^ 2 * (((ad.1 : ℝ) * (qR / ad.1 : ℕ)) * ad.2) := by ring
            _ = (k : ℝ) ^ 2 * (s₁ : ℝ) ^ 2 * (s₂ : ℝ) ^ 2 * ((qR : ℝ) * ad.2) := by rw [hcast]
        rw [hEq]; ring
      let S1 := ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2
      let S2 := ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q,
        (1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ)
      have hfactor : ∑ x ∈ Big, (1 : ℝ) / (((toUV x).1 : ℝ) * ((toUV x).2 : ℝ)) =
          (∑ a ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R),
            ((1 : ℝ) / (a.1 : ℝ) ^ 2) * ((1 : ℝ) / (a.2.1 : ℝ) ^ 2) * ((1 : ℝ) / (a.2.2 : ℝ) ^ 2)) * S2 := by
        dsimp [Big, S2]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ad had ↦ hterm_eq a.1 a.2.1 a.2.2 q ad hq had
      have hcube : (∑ a ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R),
          ((1 : ℝ) / (a.1 : ℝ) ^ 2) * ((1 : ℝ) / (a.2.1 : ℝ) ^ 2) * ((1 : ℝ) / (a.2.2 : ℝ) ^ 2)) =
          S1 * S1 * S1 := by
        rw [Finset.sum_product]
        calc ∑ k ∈ Finset.Icc 1 R, ∑ s ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R),
              ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (s.1 : ℝ) ^ 2) * ((1 : ℝ) / (s.2 : ℝ) ^ 2)
            = ∑ k ∈ Finset.Icc 1 R, ((1 : ℝ) / (k : ℝ) ^ 2) * (S1 * S1) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_product, show S1 * S1 = ∑ s₁ ∈ Finset.Icc 1 R, ∑ s₂ ∈ Finset.Icc 1 R,
                ((1 : ℝ) / (s₁ : ℝ) ^ 2) * ((1 : ℝ) / (s₂ : ℝ) ^ 2) from Finset.sum_mul_sum _ _ _ _]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ by ring
          _ = S1 * (S1 * S1) := (Finset.sum_mul _ _ _).symm
          _ = S1 * S1 * S1 := by ring
      rw [hfactor, hcube]
    calc ∑ uv ∈ U ×ˢ V, (1 : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ))
        ≤ ∑ uv ∈ Big.image toUV, (1 : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_UV (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ x ∈ Big, (1 : ℝ) / (((toUV x).1 : ℝ) * ((toUV x).2 : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ ≤ (∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2) *
            (∑ s₁ ∈ Finset.Icc 1 R, (1 : ℝ) / (s₁ : ℝ) ^ 2) *
            (∑ s₂ ∈ Finset.Icc 1 R, (1 : ℝ) / (s₂ : ℝ) ^ 2) *
            ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q,
              (1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ) := hsum_big
      _ ≤ 2 * 2 * 2 * LargeSieve.largeSieveDenom Q ω := by
          rw [LargeSieve.largeSieveDenom_def]
          have h1 := sum_Icc_inv_sq_le_two R
          have hS_le : ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q,
              (1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ) ≤
              ∑ q ∈ sqFreeQ, g q := Finset.sum_le_sum hfiber_le
          have hnn_k : 0 ≤ ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hnn_f : 0 ≤ ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q,
              (1 : ℝ) / ((∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ M), p : ℕ) * ad.2 : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
          calc _ ≤ (2 * 2 * 2) * ∑ q ∈ sqFreeQ, ∑ ad ∈ fiber q, _ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul h1 h1 hnn_k (by norm_num)) h1 hnn_k (by norm_num)) hnn_f
            _ ≤ (2 * 2 * 2) * ∑ q ∈ sqFreeQ, g q :=
                mul_le_mul_of_nonneg_left hS_le (by norm_num)
      _ = 8 * LargeSieve.largeSieveDenom Q ω := by ring
  -- Lower bound `∑_{v ∈ V} 1/v ≥ log R` and `∑_{u ∈ U} 1/u ≥ (φ(M)/M) * log R`
  have hV_ge : Real.log (R : ℝ) ≤ ∑ v ∈ V, (1 : ℝ) / v :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ R))).trans
      (log_succ_le_sum_Icc_inv R)
  have hU_ge : ((M.totient : ℝ) / (M : ℝ)) * Real.log (R : ℝ) ≤ ∑ u ∈ U, (1 : ℝ) / u := by
    classical
    let Sm := (Finset.Icc 1 R).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M)
    have hcov : V ⊆ (Sm ×ˢ U).image (fun du ↦ du.1 * du.2) := by
      intro v hv
      have hv_pos : 0 < v := (Finset.mem_Icc.mp hv).1
      have hv_le : v ≤ R := (Finset.mem_Icc.mp hv).2
      obtain ⟨d, u, hd, hu, hdM, hu_nM, rfl⟩ := split_by_prime_pred (· ∣ M) hv_pos
      have hd_le : d ≤ R := (Nat.le_mul_of_pos_right d hu).trans hv_le
      have hu_le : u ≤ R := (Nat.le_mul_of_pos_left u hd).trans hv_le
      have hu_cop : u.Coprime M := Nat.coprime_of_dvd fun p hp hpu hpM ↦ hu_nM p hp hpu hpM
      exact Finset.mem_image.mpr ⟨(d, u), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, hd_le⟩, hdM⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, hu_le⟩, hu_cop⟩⟩, rfl⟩
    have hV_le : (∑ v ∈ V, (1 : ℝ) / v) ≤ ((M : ℝ) / (M.totient : ℝ)) * ∑ u ∈ U, (1 : ℝ) / u := by
      calc ∑ v ∈ V, (1 : ℝ) / v
          ≤ ∑ v ∈ (Sm ×ˢ U).image (fun du ↦ du.1 * du.2), (1 : ℝ) / v :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ du ∈ Sm ×ˢ U, (1 : ℝ) / ((du.1 * du.2 : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = (∑ d ∈ Sm, (1 : ℝ) / d) * ∑ u ∈ U, (1 : ℝ) / u := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun u _ ↦ by push_cast; ring
        _ ≤ ((M : ℝ) / (M.totient : ℝ)) * ∑ u ∈ U, (1 : ℝ) / u := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact sum_smooth_inv_le_div_totient (R := R) hM
    have hphi_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hmul := mul_le_mul_of_nonneg_left (hV_ge.trans hV_le) (div_nonneg hphi_pos.le hM_pos.le)
    have hcancel : ((M.totient : ℝ) / (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) = 1 := by
      field_simp [hphi_pos.ne', hM_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  -- `log R ≥ log Q / 4` (since `Q ≥ 4` implies `R = ⌊√Q⌋₊ ≥ √Q / 2 ≥ Q^{1/4}`)
  have hlogR_ge : Real.log (Q : ℝ) / 4 ≤ Real.log (R : ℝ) := by
    have hQ4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hs2 : 2 ≤ Real.sqrt (Q : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hQ)
    have hR_ge : Real.sqrt (Q : ℝ) / 2 ≤ (R : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.sqrt (Q : ℝ)); linarith
    have hR_q4 : (Q : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) := by
      have hR4 : (Q : ℝ) ≤ (R : ℝ) ^ 4 := by
        have : (Real.sqrt (Q : ℝ) / 2) ^ 4 = (Q : ℝ) ^ 2 / 16 := by
          have := Real.sq_sqrt (Nat.cast_nonneg Q)
          calc (Real.sqrt (Q : ℝ) / 2) ^ 4 = ((Real.sqrt (Q : ℝ)) ^ 2) ^ 2 / 16 := by ring
            _ = (Q : ℝ) ^ 2 / 16 := by rw [this]
        by_cases h16 : (16 : ℝ) ≤ (Q : ℝ)
        · calc (Q : ℝ) ≤ (Q : ℝ) ^ 2 / 16 := by nlinarith
            _ = (Real.sqrt (Q : ℝ) / 2) ^ 4 := this.symm
            _ ≤ (R : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hR_ge 4
        · have : (16 : ℝ) ≤ (R : ℝ) ^ 4 := by
            have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
            nlinarith [sq_nonneg ((R : ℝ) - 2)]
          linarith
      have hlog := Real.log_le_log (by positivity : 0 < (Q : ℝ)) hR4
      rw [Real.log_pow] at hlog; push_cast at hlog
      have := Real.exp_le_exp.mpr (show Real.log (Q : ℝ) * ((1 : ℝ) / 4) ≤ Real.log (R : ℝ) by linarith)
      rw [← Real.rpow_def_of_pos (by linarith), Real.exp_log (by exact_mod_cast (by omega : 0 < R))] at this
      exact this
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hR_q4
    rw [Real.log_rpow (by linarith)] at hlog; linarith
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
  have hphi_M_nn : 0 ≤ (M.totient : ℝ) / (M : ℝ) := by positivity
  calc ((M.totient : ℝ) / (M : ℝ)) * (Real.log (Q : ℝ)) ^ 2 / 128
      = (1 / 8 : ℝ) * (((M.totient : ℝ) / (M : ℝ)) * (Real.log (Q : ℝ) / 4) *
          (Real.log (Q : ℝ) / 4)) := by ring
    _ ≤ (1 / 8 : ℝ) * ((∑ u ∈ U, (1 : ℝ) / u) * (∑ v ∈ V, (1 : ℝ) / v)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by norm_num)
        · exact (mul_le_mul_of_nonneg_left hlogR_ge hphi_M_nn).trans hU_ge
        · exact hlogR_ge.trans hV_ge
    _ ≤ (1 / 8 : ℝ) * (8 * LargeSieve.largeSieveDenom Q ω) :=
        mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    _ = LargeSieve.largeSieveDenom Q ω := by ring

open Classical in
/-- **2D linear-equation prime-pair upper bound (`[GIL24]`, eq. `(5.11)`)**:
for `1 ≤ a, b`, `a.Coprime b`, `(a * b).Coprime c.natAbs`, `c ≠ 0`, `2 ∣ a * b * c.natAbs`,
`4 ≤ Q`, and `Q < lo`, the number of prime pairs `(p₁, p₂)` with `lo < p₁ ≤ hi`, `p₂ > Q`,
and `a * p₁ - b * p₂ = c` is at most
`256 * ((Q^2 + π * ((hi - lo) / b + 2)) / (log Q)^2) * ∏_{p ∣ a * b * |c|} (1 + 1 / p)`. -/
theorem linear_prime_pair_count_le {a b lo hi Q : ℕ} {c : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (hc : c ≠ 0)
    (habc : (a * b).Coprime c.natAbs) (h2M : 2 ∣ a * b * c.natAbs)
    (hQ : 4 ≤ Q) (hlo_Q : Q < lo) (hlohi : lo ≤ hi) :
    (((Finset.Ioc lo hi).filter (fun p₁ : ℕ ↦ p₁.Prime ∧
      ∃ p₂ : ℕ, Q < p₂ ∧ p₂.Prime ∧ (a : ℤ) * p₁ - (b : ℤ) * p₂ = c)).card : ℝ) ≤
      (256 * ((Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2)) /
        (Real.log (Q : ℝ)) ^ 2) *
        ∏ p ∈ (a * b * c.natAbs).primeFactors, (1 + 1 / (p : ℝ)) := by
  classical
  let _ := habc
  let M : ℕ := a * b * c.natAbs
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.mul_pos ha hb) (Int.natAbs_pos.mpr hc)
  let ω : ℕ → ℕ := fun p ↦ if p ∣ M then 1 else 2
  -- Parametrize solutions via Bezout: pick one `(u₀, v₀)` with `a * u₀ - b * v₀ = c`.
  let u₀ : ℤ := c * Nat.gcdA a b
  let v₀ : ℤ := -(c * Nat.gcdB a b)
  have hbez : (a : ℤ) * u₀ - (b : ℤ) * v₀ = c := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at h; push_cast at h
    dsimp [u₀, v₀]
    calc (a : ℤ) * (c * Nat.gcdA a b) - (b : ℤ) * -(c * Nat.gcdB a b)
        = c * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
      _ = c * 1 := by rw [← h]
      _ = c := mul_one c
  let S_p : Finset ℕ := (Finset.Ioc lo hi).filter (fun p₁ : ℕ ↦ p₁.Prime ∧
    ∃ p₂ : ℕ, Q < p₂ ∧ p₂.Prime ∧ (a : ℤ) * p₁ - (b : ℤ) * p₂ = c)
  let t0 : ℤ := ⌈(((lo : ℤ) - u₀) : ℝ) / (b : ℝ)⌉ - 1
  let N : ℕ := (hi - lo) / b + 2
  let tOf (p₁ : ℕ) : ℤ := ((p₁ : ℤ) - u₀) / (b : ℤ)
  let A : Finset ℤ := S_p.image tOf
  have hcard_eq : S_p.card = A.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₁' hp₁' heq
    have h1 : (b : ℤ) ∣ (p₁ : ℤ) - u₀ := by
      obtain ⟨p₂, _, _, hlin⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.2
      have : (a : ℤ) * ((p₁ : ℤ) - u₀) = (b : ℤ) * ((p₂ : ℤ) - v₀) := by linarith
      exact (Nat.isCoprime_iff_coprime.mpr hab).symm.dvd_of_dvd_mul_left ⟨(p₂ : ℤ) - v₀, this⟩
    have h2 : (b : ℤ) ∣ (p₁' : ℤ) - u₀ := by
      obtain ⟨p₂', _, _, hlin⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁')).2.2
      have : (a : ℤ) * ((p₁' : ℤ) - u₀) = (b : ℤ) * ((p₂' : ℤ) - v₀) := by linarith
      exact (Nat.isCoprime_iff_coprime.mpr hab).symm.dvd_of_dvd_mul_left ⟨(p₂' : ℤ) - v₀, this⟩
    have hd1 := Int.mul_ediv_cancel' h1
    have hd2 := Int.mul_ediv_cancel' h2
    have hdiff : (p₁ : ℤ) - u₀ = (p₁' : ℤ) - u₀ := by
      rw [← hd1, ← hd2]; exact congrArg ((b : ℤ) * ·) heq
    exact_mod_cast (by linarith : (p₁ : ℤ) = p₁')
  have hlin_from_t : ∀ t ∈ A, ∃ p₁ p₂ : ℕ, Q < p₁ ∧ p₁.Prime ∧ Q < p₂ ∧ p₂.Prime ∧
      (p₁ : ℤ) = u₀ + (b : ℤ) * t ∧ (p₂ : ℤ) = v₀ + (a : ℤ) * t ∧ lo < p₁ ∧ p₁ ≤ hi := by
    intro t ht
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_filter.mp hp₁ with ⟨hpI, hp₁_pr, p₂, hp₂_Q, hp₂_pr, hlin⟩
    have hb_dvd : (b : ℤ) ∣ (p₁ : ℤ) - u₀ := by
      have : (a : ℤ) * ((p₁ : ℤ) - u₀) = (b : ℤ) * ((p₂ : ℤ) - v₀) := by linarith
      exact (Nat.isCoprime_iff_coprime.mpr hab).symm.dvd_of_dvd_mul_left ⟨(p₂ : ℤ) - v₀, this⟩
    have hp1_eq : (p₁ : ℤ) = u₀ + (b : ℤ) * tOf p₁ := by
      dsimp [tOf]; linarith [Int.mul_ediv_cancel' hb_dvd]
    have hp2_eq : (p₂ : ℤ) = v₀ + (a : ℤ) * tOf p₁ := by
      have : (b : ℤ) * ((p₂ : ℤ) - (v₀ + (a : ℤ) * tOf p₁)) = 0 := by
        linear_combination -hlin + hbez + (a : ℤ) * hp1_eq
      have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (by omega : b ≠ 0))
      linarith
    rcases Finset.mem_Ioc.mp hpI with ⟨hlo_p₁, hp₁_hi⟩
    exact ⟨p₁, p₂, hlo_Q.trans hlo_p₁, hp₁_pr, hp₂_Q, hp₂_pr, hp1_eq, hp2_eq, hlo_p₁, hp₁_hi⟩
  -- Verify `IsSiftedUpTo t0 N Q ω A`
  have hSift : LargeSieve.IsSiftedUpTo t0 N Q ω A := by
    rw [LargeSieve.isSiftedUpTo_iff]
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨p₁, _, _, _, _, _, hp1_eq, _, hlo_p₁, hp₁_hi⟩ := hlin_from_t t ht
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      have ht_lo : t0 < t := by
        have h1 : (((lo : ℤ) - u₀ : ℤ) : ℝ) < (t : ℝ) * (b : ℝ) := by
          have : (lo : ℤ) - u₀ < (b : ℤ) * t := by linarith
          exact_mod_cast (by linarith : (lo : ℤ) - u₀ < t * (b : ℤ))
        have h2 : (((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ) < (t : ℝ) := (div_lt_iff₀ hb_pos).mpr h1
        have h3 : ⌈(((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ)⌉ ≤ t := Int.ceil_le.mpr h2.le
        have ht0_eq : t0 = ⌈(((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ)⌉ - 1 := by
          dsimp [t0]; congr 2; push_cast; rfl
        omega
      have ht_hi : t ≤ t0 + N := by
        have hlo_t0 : ((lo : ℤ) - u₀ : ℤ) ≤ (b : ℤ) * (t0 + 1) := by
          have h1 : (((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ) ≤ (⌈(((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ)⌉ : ℝ) :=
            Int.le_ceil _
          have ht0_eq : t0 + 1 = ⌈(((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ)⌉ := by
            dsimp [t0]; rw [sub_add_cancel]; congr 2; push_cast; rfl
          have h2 : (((lo : ℤ) - u₀ : ℤ) : ℝ) ≤ (b : ℝ) * (t0 + 1 : ℤ) := by
            rw [show ((t0 + 1 : ℤ) : ℝ) = (⌈(((lo : ℤ) - u₀ : ℤ) : ℝ) / (b : ℝ)⌉ : ℝ) by
              exact_mod_cast ht0_eq]
            linarith [(div_le_iff₀ hb_pos).mp h1]
          exact_mod_cast h2
        have hbt : (b : ℤ) * (t - (t0 + 1)) ≤ (hi - lo : ℕ) := by
          have : (b : ℤ) * t ≤ (hi : ℤ) - u₀ := by linarith
          have hcast : ((hi - lo : ℕ) : ℤ) = (hi : ℤ) - lo := by exact Nat.cast_sub hlohi
          rw [hcast]; linarith
        have hdiv : t - (t0 + 1) ≤ ((hi - lo) / b : ℕ) := by
          by_cases hnn : 0 ≤ t - (t0 + 1)
          · have hnat : (t - (t0 + 1)).toNat * b ≤ hi - lo := by
              have hz : ((t - (t0 + 1)).toNat : ℤ) * b ≤ (hi - lo : ℕ) := by
                rw [Int.toNat_of_nonneg hnn]; linarith
              exact_mod_cast hz
            have : (t - (t0 + 1)).toNat ≤ (hi - lo) / b := (Nat.le_div_iff_mul_le hb).mpr hnat
            omega
          · omega
        dsimp [N]; omega
      exact Finset.mem_Ioc.mpr ⟨ht_lo, ht_hi⟩
    · intro p hpQ hp_pr
      have : Fact p.Prime := ⟨hp_pr⟩
      have hω_lt : ω p < p := by
        dsimp [ω]; split_ifs with hd
        · exact hp_pr.one_lt
        · have : p ≠ 2 := fun h2 ↦ hd (h2 ▸ h2M)
          have := hp_pr.two_le; omega
      refine ⟨hω_lt, ?_⟩
      -- Every `t ∈ A` satisfies `u₀ + b * t ≠ 0` and `v₀ + a * t ≠ 0` in `ZMod p`!
      have havoid1 : ∀ t ∈ A, (u₀ : ZMod p) + (b : ZMod p) * (t : ZMod p) ≠ 0 := by
        intro t ht hzero
        obtain ⟨p₁, _, hp₁_Q, hp₁_pr, _, _, hp1_eq, _, _, _⟩ := hlin_from_t t ht
        have hp_dvd : (p : ℤ) ∣ (p₁ : ℤ) := by
          rw [hp1_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hzero
        have heq : p = p₁ := (Nat.prime_dvd_prime_iff_eq hp_pr hp₁_pr).mp (Int.natCast_dvd_natCast.mp hp_dvd)
        omega
      have havoid2 : ∀ t ∈ A, (v₀ : ZMod p) + (a : ZMod p) * (t : ZMod p) ≠ 0 := by
        intro t ht hzero
        obtain ⟨_, p₂, _, _, hp₂_Q, hp₂_pr, _, hp2_eq, _, _⟩ := hlin_from_t t ht
        have hp_dvd : (p : ℤ) ∣ (p₂ : ℤ) := by
          rw [hp2_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hzero
        have heq : p = p₂ := (Nat.prime_dvd_prime_iff_eq hp_pr hp₂_pr).mp (Int.natCast_dvd_natCast.mp hp_dvd)
        omega
      let F := {h : ZMod p // ∀ t ∈ A, (t : ZMod p) ≠ h}
      change ω p ≤ Nat.card F
      rw [Nat.card_eq_fintype_card]
      by_cases hpa : (a : ZMod p) = 0
      · -- `p ∣ a` ⇒ `p ∣ M`, `ω p = 1`, `b ≠ 0 mod p` gives root `h₁ = -u₀ / b`
        have hpM : p ∣ M := (ZMod.natCast_eq_zero_iff a p).mp hpa |>.trans
          ((dvd_mul_right a b).trans (dvd_mul_right _ _))
        have hpb_ne : (b : ZMod p) ≠ 0 := fun hpb ↦ by
          have : p ∣ a.gcd b := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp hpa)
            ((ZMod.natCast_eq_zero_iff b p).mp hpb)
          exact hp_pr.not_isUnit (isUnit_of_dvd_one (hab.gcd_eq_one ▸ this))
        let h₁ : ZMod p := -(u₀ : ZMod p) * (b : ZMod p)⁻¹
        have hh₁ : ∀ t ∈ A, (t : ZMod p) ≠ h₁ := fun t ht heq ↦
          havoid1 t ht (by rw [heq]; dsimp [h₁]; field_simp [hpb_ne]; ring)
        simp only [ω, hpM, ↓reduceIte]
        exact Fintype.card_pos_iff.mpr ⟨⟨h₁, hh₁⟩⟩
      · by_cases hpb : (b : ZMod p) = 0
        · have hpM : p ∣ M := (ZMod.natCast_eq_zero_iff b p).mp hpb |>.trans
            ((dvd_mul_left b a).trans (dvd_mul_right _ _))
          let h₂ : ZMod p := -(v₀ : ZMod p) * (a : ZMod p)⁻¹
          have hh₂ : ∀ t ∈ A, (t : ZMod p) ≠ h₂ := fun t ht heq ↦
            havoid2 t ht (by rw [heq]; dsimp [h₂]; field_simp [hpa]; ring)
          simp only [ω, hpM, ↓reduceIte]
          exact Fintype.card_pos_iff.mpr ⟨⟨h₂, hh₂⟩⟩
        · let h₁ : ZMod p := -(u₀ : ZMod p) * (b : ZMod p)⁻¹
          let h₂ : ZMod p := -(v₀ : ZMod p) * (a : ZMod p)⁻¹
          have hh₁ : ∀ t ∈ A, (t : ZMod p) ≠ h₁ := fun t ht heq ↦
            havoid1 t ht (by rw [heq]; dsimp [h₁]; field_simp [hpb]; ring)
          have hh₂ : ∀ t ∈ A, (t : ZMod p) ≠ h₂ := fun t ht heq ↦
            havoid2 t ht (by rw [heq]; dsimp [h₂]; field_simp [hpa]; ring)
          by_cases hpM : p ∣ M
          · simp only [ω, hpM, ↓reduceIte]
            exact Fintype.card_pos_iff.mpr ⟨⟨h₁, hh₁⟩⟩
          · simp only [ω, hpM, ↓reduceIte]
            have hne : h₁ ≠ h₂ := by
              intro heq
              have hdiff : (a : ZMod p) * (u₀ : ZMod p) - (b : ZMod p) * (v₀ : ZMod p) = 0 := by
                have := congrArg (fun z : ZMod p ↦ (a : ZMod p) * (b : ZMod p) * z) heq
                dsimp [h₁, h₂] at this
                have hL : (a : ZMod p) * (b : ZMod p) * (-(u₀ : ZMod p) * (b : ZMod p)⁻¹) =
                    -(a : ZMod p) * (u₀ : ZMod p) := by field_simp [hpb]
                have hR : (a : ZMod p) * (b : ZMod p) * (-(v₀ : ZMod p) * (a : ZMod p)⁻¹) =
                    -(b : ZMod p) * (v₀ : ZMod p) := by field_simp [hpa]
                rw [hL, hR] at this
                linear_combination -this
              have hc0 : (c : ZMod p) = 0 := by
                have hbz := congrArg (Int.cast : ℤ → ZMod p) hbez
                push_cast at hbz
                exact hbz.symm.trans hdiff
              have hpc : p ∣ c.natAbs := Int.natCast_dvd_natCast.mp
                (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0))
              exact hpM (hpc.trans (dvd_mul_left _ _))
            have hpair : (({⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩} : Finset F).card) = 2 :=
              Finset.card_pair (fun h ↦ hne (congrArg Subtype.val h))
            exact hpair ▸ Finset.card_le_univ _
  have hLS := LargeSieve.montgomery_arithmetic_large_sieve (by dsimp [N]; exact Nat.succ_pos _ : 1 ≤ N)
    (show 1 ≤ Q by omega) hSift
  have hL_ge := largeSieveDenom_linear_pair_ge hQ hM1 h2M
  have hL_pos : 0 < ((M.totient : ℝ) / (M : ℝ)) * (Real.log (Q : ℝ)) ^ 2 / 128 := by
    have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
    have hphi_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)
    positivity
  have hN_le : (N : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2 := by
    dsimp [N]; push_cast
    have : (((hi - lo) / b : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self (hi - lo) b
    linarith
  have hM_phi : (M : ℝ) / (M.totient : ℝ) ≤ 2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) :=
    div_totient_le_two_mul_prod_one_add_inv hM1
  rw [hcard_eq]
  calc (A.card : ℝ)
      ≤ ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) / LargeSieve.largeSieveDenom Q ω := hLS
    _ ≤ ((Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2)) /
          (((M.totient : ℝ) / (M : ℝ)) * (Real.log (Q : ℝ)) ^ 2 / 128) :=
        div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) hL_pos hL_ge
    _ = (128 * ((Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2)) /
          (Real.log (Q : ℝ)) ^ 2) * ((M : ℝ) / (M.totient : ℝ)) := by
        have hphi_ne : (M.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hM1).ne'
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlog_ne : Real.log (Q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < Q))).ne'
        field_simp [hphi_ne, hM_ne, hlog_ne]
    _ ≤ (128 * ((Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2)) /
          (Real.log (Q : ℝ)) ^ 2) * (2 * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hM_phi (by positivity)
    _ = (256 * ((Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2)) /
          (Real.log (Q : ℝ)) ^ 2) * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) := by ring

/-! ### 3. Smooth part, Mertens bounds, and `y`-rough reciprocal sums -/

/-- The `y`-smooth part `D(m, y)` of `m`. -/
@[expose] def smoothPart (m y : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ≤ y), p ^ (m.factorization p)

theorem smoothPart_pos (m y : ℕ) : 0 < smoothPart m y :=
  Finset.prod_pos fun _ hp ↦ Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem smoothPart_dvd (m y : ℕ) : smoothPart m y ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  · dsimp [smoothPart]
    have hprod := Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ y)
      (fun p ↦ p ^ (m.factorization p))
    rw [nat_factorization_prod_pow_eq_self hm] at hprod
    exact ⟨_, hprod.symm⟩

theorem prime_le_of_dvd_smoothPart {m y p : ℕ} (hp : p.Prime) (hd : p ∣ smoothPart m y) :
    p ≤ y := by
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod_nat hp _ _ hd
  have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp
    (hp.dvd_of_dvd_pow hpq)
  exact heq ▸ (Finset.mem_filter.mp hq).2

theorem prime_gt_of_dvd_div_smoothPart {m y p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hd : p ∣ m / smoothPart m y) : y < p := by
  have hprod := Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ y)
    (fun q ↦ q ^ (m.factorization q))
  rw [nat_factorization_prod_pow_eq_self hm.ne'] at hprod
  have hdiv : m / smoothPart m y = ∏ q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ y), q ^ (m.factorization q) := by
    exact Nat.eq_of_mul_eq_mul_left (smoothPart_pos m y)
      (by rw [Nat.mul_div_cancel' (smoothPart_dvd m y)]; dsimp [smoothPart]; exact hprod.symm)
  rw [hdiv] at hd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod_nat hp _ _ hd
  have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp
    (hp.dvd_of_dvd_pow hpq)
  have hgt : ¬ q ≤ y := (Finset.mem_filter.mp hq).2
  omega

/-- Mertens second theorem packaged cleanly: `∃ B : ℝ, ∀ x ≥ 2, |∑_{p ≤ x} 1/p - log log x - B| ≤ 12 / log x`. -/
theorem exists_mertens_sum_inv_primes :
    ∃ B : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) - Real.log (Real.log x) - B| ≤
        12 / Real.log x := by
  obtain ⟨B, hB⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  refine ⟨B, fun x hx ↦ (hB x hx).trans ?_⟩
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by linarith)).le

/-- `∏_{p ∈ s} (1 + 1/p) ≤ exp (∑_{p ∈ s} 1/p)` (1-line wrapper). -/
theorem prod_one_add_inv_le_exp {s : Finset ℕ} :
    ∏ p ∈ s, (1 + 1 / (p : ℝ)) ≤ Real.exp (∑ p ∈ s, (1 : ℝ) / (p : ℝ)) := by
  rw [Real.exp_sum]
  exact prod_le_prod_real s (fun _ _ ↦ by positivity) fun p _ ↦ by
    linarith [Real.add_one_le_exp ((1 : ℝ) / p)]

/-- Upper bound `∏_{p ≤ y} p / (p - 1) ≤ C * log y` for `y ≥ 2`. -/
theorem exists_mertens_prod_div_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 2 ≤ y →
      ∏ p ∈ Nat.primesLE y, (p : ℝ) / ((p : ℝ) - 1) ≤ C * Real.log (y : ℝ) := by
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  refine ⟨2 * Real.exp (B + 12 / Real.log 2), by positivity, fun y hy ↦ ?_⟩
  have hsplit : ∏ p ∈ Nat.primesLE y, (p : ℝ) / ((p : ℝ) - 1) =
      (∏ p ∈ Nat.primesLE y, (1 + 1 / (p : ℝ))) *
        ∏ p ∈ Nat.primesLE y, (1 + 1 / ((p : ℝ) ^ 2 - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith,
      show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring
  have h2 : ∏ p ∈ Nat.primesLE y, (1 + 1 / ((p : ℝ) ^ 2 - 1)) ≤ 2 := by
    have hM := div_totient_le_two_mul_prod_one_add_inv (M := ∏ p ∈ Nat.primesLE y, p)
      (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos)
    have htele : ∀ n : ℕ, 2 ≤ n →
        ∏ k ∈ Finset.Icc 2 n, (1 + 1 / ((k : ℝ) ^ 2 - 1)) =
          2 * ((n : ℝ) / ((n : ℝ) + 1)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ r hr ih =>
        rw [show Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) by ext x; simp; omega,
          Finset.prod_insert (by simp), ih]
        have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
        push_cast
        field_simp [show (r : ℝ) + 1 ≠ 0 by linarith,
          show (r : ℝ) + 1 + 1 ≠ 0 by linarith,
          show ((r : ℝ) + 1) ^ 2 - 1 ≠ 0 by nlinarith]; ring
    have hsub : Nat.primesLE y ⊆ Finset.Icc 2 y := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
    calc ∏ p ∈ Nat.primesLE y, (1 + 1 / ((p : ℝ) ^ 2 - 1))
        ≤ ∏ k ∈ Finset.Icc 2 y, (1 + 1 / ((k : ℝ) ^ 2 - 1)) :=
          prod_le_prod_of_subset_one_le_real hsub (fun k hk _ ↦ by
            have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
            linarith [div_nonneg (zero_le_one (α := ℝ)) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)])
            (fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
              linarith [div_nonneg (zero_le_one (α := ℝ)) (by nlinarith : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1)])
      _ = 2 * ((y : ℝ) / ((y : ℝ) + 1)) := htele y hy
      _ ≤ 2 := by
          have : (y : ℝ) / ((y : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith
  have h1 : ∏ p ∈ Nat.primesLE y, (1 + 1 / (p : ℝ)) ≤
      Real.exp (B + 12 / Real.log 2) * Real.log (y : ℝ) := by
    have hlog2 : Real.log 2 ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hy)
    have hsum_le : ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p ≤
        Real.log (Real.log (y : ℝ)) + B + 12 / Real.log 2 := by
      have hm := hB (y : ℝ) (by exact_mod_cast hy)
      rw [Nat.floor_natCast] at hm
      have hdiv : 12 / Real.log (y : ℝ) ≤ 12 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two) hlog2
      linarith [(abs_le.mp hm).2]
    calc ∏ p ∈ Nat.primesLE y, (1 + 1 / (p : ℝ))
        ≤ Real.exp (∑ p ∈ Nat.primesLE y, (1 : ℝ) / p) := prod_one_add_inv_le_exp
      _ ≤ Real.exp (Real.log (Real.log (y : ℝ)) + (B + 12 / Real.log 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (B + 12 / Real.log 2) * Real.log (y : ℝ) := by
          rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2)]; ring
  rw [hsplit]
  calc _ ≤ (Real.exp (B + 12 / Real.log 2) * Real.log (y : ℝ)) * 2 :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
          linarith [div_nonneg (zero_le_one (α := ℝ)) (by nlinarith : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 1)])
          (by positivity)
    _ = 2 * Real.exp (B + 12 / Real.log 2) * Real.log (y : ℝ) := by ring

open Classical in
/-- Reciprocal sum over `y`-rough integers `t ≤ T`:
`∃ C > 0, ∀ y T, 2 ≤ y → y ≤ T → ∑_{1 ≤ t ≤ T, ∀ p ∣ t, p > y} 1/t ≤ C * log T / log y`. -/
theorem exists_sum_rough_inv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {y T : ℕ}, 2 ≤ y → y ≤ T →
      (∑ t ∈ (Finset.Icc 1 T).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p), (1 : ℝ) / t) ≤
        C * Real.log (T : ℝ) / Real.log (y : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  -- First, counting `y`-rough integers in `(0, u]` via Montgomery's large sieve (`Q = y`).
  have hcount : ∀ {y u : ℕ}, 2 ≤ y → y ^ 4 ≤ u →
      (((Finset.Icc 1 u).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)).card : ℝ) ≤
        32 * (u : ℝ) / Real.log (y : ℝ) := by
    intro y u hy hy4
    let Q := y
    let A : Finset ℤ := ((Finset.Icc 1 u).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)).image Nat.cast
    let ω : ℕ → ℕ := fun _ ↦ 1
    have hSift : LargeSieve.IsSiftedUpTo 0 u Q ω A := by
      rw [LargeSieve.isSiftedUpTo_iff]
      refine ⟨fun z hz ↦ ?_, fun p hpQ hp_pr ↦ ⟨hp_pr.one_lt, ?_⟩⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · have : Fact p.Prime := ⟨hp_pr⟩
        have h0 : ∀ z ∈ A, (z : ZMod p) ≠ 0 := by
          intro z hz hzero
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          have hdvd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp (by simpa using hzero)
          have hgt := (Finset.mem_filter.mp ht).2 p hp_pr hdvd
          omega
        change 1 ≤ Nat.card {h : ZMod p // ∀ z ∈ A, (z : ZMod p) ≠ h}
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨0, h0⟩⟩
    have hL_ge : Real.log (y : ℝ) / 2 ≤ LargeSieve.largeSieveDenom Q ω := by
      rw [LargeSieve.largeSieveDenom_def]
      have hterm : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          (1 : ℝ) / (q : ℝ) ≤ ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) := by
        intro q hq
        have hq_sq := (Finset.mem_filter.mp hq).2
        have hq_prod : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq_sq).symm
        have hlhs_eq : (1 : ℝ) / (q : ℝ) = ∏ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) := by
          conv_lhs => rw [hq_prod]
          rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm
        rw [hlhs_eq]
        exact prod_le_prod_real q.primeFactors (fun _ _ ↦ by positivity) fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
          dsimp only [ω]; rw [Nat.cast_one]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have hsum_sqf : Real.log (y : ℝ) / 2 ≤
          ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q : ℝ) := by
        have hcov : Finset.Icc 1 y ⊆
            ((Finset.Icc 1 y) ×ˢ ((Finset.Icc 1 Q).filter Squarefree)).image (fun sq ↦ sq.1 ^ 2 * sq.2) := by
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hny⟩
          obtain ⟨s, q, hs, hq, hq_sq, rfl⟩ := exists_sq_mul_sqfree hn1
          have hs_le : s ≤ y := (by nlinarith : s ≤ s ^ 2).trans
            ((Nat.le_mul_of_pos_right _ hq).trans hny)
          have hq_le : q ≤ Q := (Nat.le_mul_of_pos_left _ (by positivity)).trans hny
          exact Finset.mem_image.mpr ⟨(s, q), Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hs, hs_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hq_le⟩, hq_sq⟩⟩, rfl⟩
        have hharm : Real.log (y : ℝ) ≤ ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) :=
          (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ y))).trans
            (log_succ_le_sum_Icc_inv y)
        have hmul : ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) ≤
            2 * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q : ℝ) := by
          calc ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ)
              ≤ ∑ n ∈ ((Finset.Icc 1 y) ×ˢ ((Finset.Icc 1 Q).filter Squarefree)).image
                  (fun sq : ℕ × ℕ ↦ sq.1 ^ 2 * sq.2), (1 : ℝ) / (n : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
            _ ≤ ∑ sq ∈ (Finset.Icc 1 y) ×ˢ ((Finset.Icc 1 Q).filter Squarefree),
                  (1 : ℝ) / ((sq.1 ^ 2 * sq.2 : ℕ) : ℝ) :=
                Finset.sum_image_le_of_nonneg (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) fun _ _ ↦ by positivity
            _ = (∑ s ∈ Finset.Icc 1 y, (1 : ℝ) / (s : ℝ) ^ 2) *
                  ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q : ℝ) := by
                rw [Finset.sum_product, Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
            _ ≤ 2 * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / (q : ℝ) :=
                mul_le_mul_of_nonneg_right (sum_Icc_inv_sq_le_two y)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity)
        linarith
      exact hsum_sqf.trans (Finset.sum_le_sum hterm)
    have hLS := LargeSieve.montgomery_arithmetic_large_sieve (by
      have : 1 ≤ y ^ 4 := Nat.one_le_pow 4 y (by omega); omega : 1 ≤ u) (by omega : 1 ≤ Q) hSift
    have hcard_A : A.card = ((Finset.Icc 1 u).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)).card :=
      Finset.card_image_of_injective _ Nat.cast_injective
    have hy2_le_u : (y : ℝ) ^ 2 ≤ (u : ℝ) := by
      have : y ^ 2 ≤ y ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
      exact_mod_cast (this.trans hy4)
    have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    rw [← hcard_A]
    calc (A.card : ℝ)
        ≤ ((Q : ℝ) ^ 2 + Real.pi * (u : ℝ)) / LargeSieve.largeSieveDenom Q ω := hLS
      _ ≤ (16 * (u : ℝ)) / (Real.log (y : ℝ) / 2) :=
          div_le_div₀ (by positivity) (by nlinarith [Real.pi_lt_d2]) (by linarith) hL_ge
      _ = 32 * (u : ℝ) / Real.log (y : ℝ) := by ring
  -- For `t ≤ y^4`, `t` has at most 3 prime factors all `> y`!
  -- Actually let's use a single clean constant `C_all` from Mertens + dyadic split above `y^4`.
  let C_low : ℝ := 1 + Real.exp (Real.log 4 + 24 / Real.log 2) +
    Real.exp (Real.log 4 + 24 / Real.log 2) ^ 2 + Real.exp (Real.log 4 + 24 / Real.log 2) ^ 3
  refine ⟨C_low / Real.log 2 + 128, by positivity, fun {y T} hy hyT ↦ ?_⟩
  let S_yT := (Finset.Icc 1 T).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)
  let S_lo := (Finset.Icc 1 (min T (y ^ 4))).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)
  let S_hi := (Finset.Ioc (y ^ 4) T).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)
  have hcov : S_yT ⊆ S_lo ∪ S_hi := fun t ht ↦ by
    rcases Finset.mem_filter.mp ht with ⟨htI, htp⟩
    rcases Finset.mem_Icc.mp htI with ⟨ht1, htT⟩
    by_cases hle : t ≤ y ^ 4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, le_min htT hle⟩, htp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, htT⟩, htp⟩)
  -- Bound `∑_{t ∈ S_lo} 1/t ≤ C_low` using `S_p = ∑_{y < p ≤ y^4} 1/p ≤ log 4 + 24 / log 2`
  have hlo_bound : ∑ t ∈ S_lo, (1 : ℝ) / t ≤ C_low := by
    let P := (Finset.Ioc y (y ^ 4)).filter Nat.Prime
    have hP_sum : ∑ p ∈ P, (1 : ℝ) / p ≤ Real.log 4 + 24 / Real.log 2 := by
      have hy4_ge2 : (2 : ℝ) ≤ (y : ℝ) ^ 4 := by
        have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ (y : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hy2 4
      have h1 := hB ((y : ℝ) ^ 4) hy4_ge2
      have h2 := hB (y : ℝ) (by exact_mod_cast hy)
      have hfl4 : ⌊(y : ℝ) ^ 4⌋₊ = y ^ 4 := by
        rw [← Nat.cast_pow]; exact Nat.floor_natCast _
      have hfl1 : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast _
      rw [hfl4] at h1; rw [hfl1] at h2
      have hy_le_y4 : y ≤ y ^ 4 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < y) (by decide : 1 ≤ 4)
      have hdiff : ∑ p ∈ P, (1 : ℝ) / p =
          (∑ p ∈ Nat.primesLE (y ^ 4), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p := by
        have hsp : Nat.primesLE (y ^ 4) = Nat.primesLE y ∪ P := by
          ext p; simp only [Nat.mem_primesLE, Finset.mem_union, P, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨hle, hp⟩
            by_cases hly : p ≤ y
            · exact Or.inl ⟨hly, hp⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
          · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> exact ⟨by omega, hp⟩
        have hdisj : Disjoint (Nat.primesLE y) P := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          have := Nat.le_of_mem_primesLE h1
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
        rw [hsp, Finset.sum_union hdisj]; ring
      have hlog_eq : Real.log (Real.log ((y : ℝ) ^ 4)) - Real.log (Real.log (y : ℝ)) = Real.log 4 := by
        have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
        rw [Real.log_pow]; push_cast; rw [Real.log_mul (by norm_num) hly.ne']; ring
      have hlog_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hy)
      have hlog4_ge : Real.log 2 ≤ Real.log ((y : ℝ) ^ 4) :=
        hlog_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hy_le_y4))
      have hd1 : 12 / Real.log ((y : ℝ) ^ 4) ≤ 12 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two) hlog4_ge
      have hd2 : 12 / Real.log (y : ℝ) ≤ 12 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two) hlog_ge
      rw [hdiff]
      have h1r := (abs_le.mp h1).2
      have h2l := (abs_le.mp h2).1
      linarith [show 12 / Real.log 2 + 12 / Real.log 2 = 24 / Real.log 2 by ring]
    -- Every `t ∈ S_lo` is `1`, `p₁`, `p₁ p₂`, or `p₁ p₂ p₃` with `pᵢ ∈ P`!
    let Sp := ∑ p ∈ P, (1 : ℝ) / p
    have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hSp_le : Sp ≤ Real.exp (Real.log 4 + 24 / Real.log 2) :=
      hP_sum.trans (by linarith [Real.add_one_le_exp (Real.log 4 + 24 / Real.log 2)])
    let T_lo : Finset ℕ := {1} ∪ P ∪ (P ×ˢ P).image (fun ab ↦ ab.1 * ab.2) ∪
        (P ×ˢ P ×ˢ P).image (fun abc ↦ abc.1 * abc.2.1 * abc.2.2)
    have hS_sub : S_lo ⊆ T_lo := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI, htp⟩
      rcases Finset.mem_Icc.mp htI with ⟨ht1, ht_hi⟩
      have ht_y4 : t ≤ y ^ 4 := ht_hi.trans (min_le_right _ _)
      have hpr_mem : ∀ p : ℕ, p.Prime → p ∣ t → p ∈ P := fun p hp hpd ↦
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨htp p hp hpd, (Nat.le_of_dvd ht1 hpd).trans ht_y4⟩, hp⟩
      rcases eq_or_ne t 1 with rfl | ht_ne1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 1)))
      · obtain ⟨p₁, hp₁, hp₁t⟩ := Nat.exists_prime_and_dvd ht_ne1
        let t₁ := t / p₁
        have ht₁_eq : p₁ * t₁ = t := Nat.mul_div_cancel' hp₁t
        have ht₁_pos : 0 < t₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht₁_eq; omega
        rcases eq_or_ne t₁ 1 with ht₁1 | ht₁_ne1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (by rw [← ht₁_eq, ht₁1, mul_one]; exact hpr_mem p₁ hp₁ hp₁t)))
        · obtain ⟨p₂, hp₂, hp₂t₁⟩ := Nat.exists_prime_and_dvd ht₁_ne1
          let t₂ := t₁ / p₂
          have ht₂_eq : p₂ * t₂ = t₁ := Nat.mul_div_cancel' hp₂t₁
          have ht₂_pos : 0 < t₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht₂_eq; omega
          rcases eq_or_ne t₂ 1 with ht₂1 | ht₂_ne1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr
                ⟨hpr_mem p₁ hp₁ hp₁t, hpr_mem p₂ hp₂ (hp₂t₁.trans ⟨p₁, by linarith⟩)⟩,
                by rw [← ht₁_eq, ← ht₂_eq, ht₂1, mul_one]⟩))
          · obtain ⟨p₃, hp₃, hp₃t₂⟩ := Nat.exists_prime_and_dvd ht₂_ne1
            let t₃ := t₂ / p₃
            have ht₃_eq : p₃ * t₃ = t₂ := Nat.mul_div_cancel' hp₃t₂
            have ht₃_pos : 0 < t₃ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht₃_eq; omega
            have ht₃1 : t₃ = 1 := by
              by_contra hne
              obtain ⟨p₄, hp₄, hp₄t₃⟩ := Nat.exists_prime_and_dvd hne
              have h1 : y < p₁ := htp p₁ hp₁ hp₁t
              have h2 : y < p₂ := htp p₂ hp₂ (hp₂t₁.trans ⟨p₁, by linarith⟩)
              have h3 : y < p₃ := htp p₃ hp₃ (hp₃t₂.trans ⟨p₁ * p₂, by rw [← ht₁_eq, ← ht₂_eq]; ring⟩)
              have h4 : y < p₄ := htp p₄ hp₄ (hp₄t₃.trans ⟨p₁ * p₂ * p₃, by rw [← ht₁_eq, ← ht₂_eq, ← ht₃_eq]; ring⟩)
              have hp₄_le : p₄ ≤ t₃ := Nat.le_of_dvd ht₃_pos hp₄t₃
              have h12 : y * y < p₁ * p₂ := Nat.mul_lt_mul_of_lt_of_lt h1 h2
              have h123 : y * y * y < p₁ * p₂ * p₃ := Nat.mul_lt_mul_of_lt_of_lt h12 h3
              have h1234 : y * y * y * y < p₁ * p₂ * p₃ * p₄ := Nat.mul_lt_mul_of_lt_of_lt h123 h4
              have hprod : p₁ * p₂ * p₃ * p₄ ≤ t := by
                have := Nat.mul_le_mul_left (p₁ * p₂ * p₃) hp₄_le
                have he : p₁ * p₂ * p₃ * t₃ = t := by
                  calc p₁ * p₂ * p₃ * t₃ = p₁ * (p₂ * (p₃ * t₃)) := by ring
                    _ = p₁ * (p₂ * t₂) := by rw [ht₃_eq]
                    _ = p₁ * t₁ := by rw [ht₂_eq]
                    _ = t := ht₁_eq
                linarith
              have hy4_eq : y ^ 4 = y * y * y * y := by ring
              omega
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p₁, p₂, p₃), Finset.mem_product.mpr
                ⟨hpr_mem p₁ hp₁ hp₁t, Finset.mem_product.mpr
                  ⟨hpr_mem p₂ hp₂ (hp₂t₁.trans ⟨p₁, by linarith⟩),
                    hpr_mem p₃ hp₃ (hp₃t₂.trans ⟨p₁ * p₂, by rw [← ht₁_eq, ← ht₂_eq]; ring⟩)⟩⟩,
                by rw [← ht₁_eq, ← ht₂_eq, ← ht₃_eq, ht₃1, mul_one]; ring⟩)
    calc ∑ t ∈ S_lo, (1 : ℝ) / t
        ≤ ∑ t ∈ T_lo, (1 : ℝ) / t := Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ by positivity)
      _ ≤ (1 : ℝ) + Sp + Sp ^ 2 + Sp ^ 3 := by
          have hu1 := sum_union_le_nonneg (({1} : Finset ℕ) ∪ P ∪ (P ×ˢ P).image (fun ab ↦ ab.1 * ab.2))
            ((P ×ˢ P ×ˢ P).image (fun abc ↦ abc.1 * abc.2.1 * abc.2.2)) (fun t : ℕ ↦ (1 : ℝ) / t)
            (fun _ ↦ by positivity)
          have hu2 := sum_union_le_nonneg (({1} : Finset ℕ) ∪ P)
            ((P ×ˢ P).image (fun ab ↦ ab.1 * ab.2)) (fun t : ℕ ↦ (1 : ℝ) / t)
            (fun _ ↦ by positivity)
          have hu3 := sum_union_le_nonneg ({1} : Finset ℕ) P
            (fun t : ℕ ↦ (1 : ℝ) / t) (fun _ ↦ by positivity)
          have h2 : ∑ t ∈ (P ×ˢ P).image (fun ab ↦ ab.1 * ab.2), (1 : ℝ) / t ≤ Sp ^ 2 :=
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans_eq (by
              rw [Finset.sum_product, sq, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring)
          have h3 : ∑ t ∈ (P ×ˢ P ×ˢ P).image (fun abc ↦ abc.1 * abc.2.1 * abc.2.2), (1 : ℝ) / t ≤ Sp ^ 3 :=
            (Finset.sum_image_le_of_nonneg (f := fun t : ℕ ↦ (1 : ℝ) / t) fun _ _ ↦ by positivity).trans_eq (by
              rw [Finset.sum_product]
              have : ∀ a ∈ P, ∑ bc ∈ P ×ˢ P, (1 : ℝ) / ((a * bc.1 * bc.2 : ℕ) : ℝ) =
                  ((1 : ℝ) / a) * (Sp * Sp) := fun a _ ↦ by
                rw [Finset.sum_product, show Sp * Sp = ∑ b ∈ P, ∑ c ∈ P, ((1 : ℝ) / b) * ((1 : ℝ) / c)
                  from Finset.sum_mul_sum _ _ _ _]
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by push_cast; ring
              calc ∑ a ∈ P, ∑ bc ∈ P ×ˢ P, (1 : ℝ) / ((a * bc.1 * bc.2 : ℕ) : ℝ)
                  = ∑ a ∈ P, ((1 : ℝ) / a) * (Sp * Sp) := Finset.sum_congr rfl this
                _ = Sp * (Sp * Sp) := (Finset.sum_mul _ _ _).symm
                _ = Sp ^ 3 := by ring)
          have h1 : ∑ t ∈ ({1} : Finset ℕ), (1 : ℝ) / t = 1 := by simp
          linarith
      _ ≤ C_low := by
          dsimp [C_low]
          have hs2 := pow_le_pow_left₀ hSp_nn hSp_le 2
          have hs3 := pow_le_pow_left₀ hSp_nn hSp_le 3
          linarith
  -- Bound `∑_{t ∈ S_hi} 1/t ≤ 128 * log T / log y` via dyadic intervals above `y^4`
  have hhi_bound : ∑ t ∈ S_hi, (1 : ℝ) / t ≤ 128 * Real.log (T : ℝ) / Real.log (y : ℝ) := by
    by_cases hT_le : T ≤ y ^ 4
    · have : S_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
        have := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1; omega
      rw [this, Finset.sum_empty]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < y))).le
    · push Not at hT_le
      let J : ℕ := ⌊Real.log ((T : ℝ) / ((y ^ 4 : ℕ) : ℝ)) / Real.log 2⌋₊ + 1
      have hcov_hi : S_hi ⊆ (Finset.range J).biUnion fun j ↦
          (Finset.Ioc (y ^ 4 * 2 ^ j) (y ^ 4 * 2 ^ (j + 1))).filter
            (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htI, htp⟩
        rcases Finset.mem_Ioc.mp htI with ⟨ht_lo, ht_hi⟩
        let j := Nat.log 2 ((t - 1) / y ^ 4)
        have hq_pos : 1 ≤ (t - 1) / y ^ 4 := Nat.div_pos (by omega) (by positivity)
        have hlo_j : y ^ 4 * 2 ^ j < t :=
          calc y ^ 4 * 2 ^ j
              ≤ y ^ 4 * ((t - 1) / y ^ 4) := Nat.mul_le_mul_left (y ^ 4) (Nat.pow_log_le_self 2 (by omega))
            _ ≤ t - 1 := Nat.mul_div_le (t - 1) (y ^ 4)
            _ < t := Nat.sub_lt (by omega) (by decide)
        have ht_j1 : t ≤ y ^ 4 * 2 ^ (j + 1) := by
          have h1 : t - 1 < y ^ 4 * ((t - 1) / y ^ 4 + 1) := Nat.lt_mul_div_succ (t - 1) (by positivity : 0 < y ^ 4)
          have h2 : (t - 1) / y ^ 4 + 1 ≤ 2 ^ (j + 1) :=
            Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((t - 1) / y ^ 4)
          have h3 := Nat.mul_le_mul_left (y ^ 4) h2
          omega
        have hj_lt : j < J := by
          have h2j_le : (2 : ℝ) ^ j ≤ (T : ℝ) / ((y ^ 4 : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast (by linarith [hlo_j.le.trans ht_hi] : 2 ^ j * y ^ 4 ≤ T)
          have hlog_le : (j : ℝ) * Real.log 2 ≤ Real.log ((T : ℝ) / ((y ^ 4 : ℕ) : ℝ)) := by
            have := Real.log_le_log (by positivity) h2j_le; rwa [Real.log_pow] at this
          have := Nat.le_floor ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_le)
          dsimp [J]; omega
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_j, ht_j1⟩, htp⟩⟩
      have hshell : ∀ j : ℕ,
          (∑ t ∈ (Finset.Ioc (y ^ 4 * 2 ^ j) (y ^ 4 * 2 ^ (j + 1))).filter
            (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p), (1 : ℝ) / t) ≤
          64 / Real.log (y : ℝ) := by
        intro j
        let u := y ^ 4 * 2 ^ j
        have hu_pos : (0 : ℝ) < u := by positivity
        have hsub : (Finset.Ioc u (y ^ 4 * 2 ^ (j + 1))).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p) ⊆
            (Finset.Icc 1 (2 * u)).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p) := fun t ht ↦ by
          rcases Finset.mem_filter.mp ht with ⟨htI, htp⟩
          rcases Finset.mem_Ioc.mp htI with ⟨h1, h2⟩
          have h2u : y ^ 4 * 2 ^ (j + 1) = 2 * u := by dsimp [u]; ring
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htp⟩
        have hc := hcount hy (by
          calc y ^ 4 ≤ u := Nat.le_mul_of_pos_right _ (by positivity)
            _ ≤ 2 * u := by omega : y ^ 4 ≤ 2 * u)
        set Sj := (Finset.Ioc u (y ^ 4 * 2 ^ (j + 1))).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)
        calc ∑ t ∈ Sj, (1 : ℝ) / (t : ℝ)
            ≤ ∑ _t ∈ Sj, (1 : ℝ) / (u : ℝ) :=
              Finset.sum_le_sum fun t ht ↦
                one_div_le_one_div_of_le hu_pos (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1.le)
          _ = (Sj.card : ℝ) * ((1 : ℝ) / (u : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (32 * ((2 * u : ℕ) : ℝ) / Real.log (y : ℝ)) * ((1 : ℝ) / (u : ℝ)) :=
              mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc) (by positivity)
          _ = 64 / Real.log (y : ℝ) := by push_cast; field_simp [hu_pos.ne']; ring
      have hJ_le : (J : ℝ) ≤ 2 * Real.log (T : ℝ) := by
        have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr
          (Nat.cast_le.mpr hT_le.le))) (Real.log_pos one_lt_two).le)
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog_sub : Real.log ((T : ℝ) / ((y ^ 4 : ℕ) : ℝ)) ≤ Real.log (T : ℝ) - 4 * Real.log 2 := by
          have hy4_ge : (2 : ℝ) ^ 4 ≤ ((y ^ 4 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hy 4
          have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Real.log_div hT_ne (by positivity)]
          have : 4 * Real.log 2 ≤ Real.log ((y ^ 4 : ℕ) : ℝ) := by
            have := Real.log_le_log (by norm_num) hy4_ge
            rw [Real.log_pow] at this; rw [Nat.cast_pow]; push_cast at this; linarith
          linarith
        have hlogT_ge : 4 * Real.log 2 ≤ Real.log (T : ℝ) := by
          have : (2 : ℝ) ^ 4 ≤ (T : ℝ) := by
            have : 2 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hy 4
            exact_mod_cast (this.trans hT_le.le)
          have := Real.log_le_log (by norm_num) this; rw [Real.log_pow] at this; push_cast at this; linarith
        dsimp [J]; rw [Nat.cast_add, Nat.cast_one]
        have hdiv_le : Real.log ((T : ℝ) / ((y ^ 4 : ℕ) : ℝ)) / Real.log 2 ≤
            2 * Real.log (T : ℝ) - 4 := by
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
        have : 2 * Real.log (T : ℝ) - 4 + 1 ≤ 2 * Real.log (T : ℝ) := by linarith
        linarith
      calc ∑ t ∈ S_hi, (1 : ℝ) / t
          ≤ ∑ t ∈ (Finset.range J).biUnion (fun j ↦
              (Finset.Ioc (y ^ 4 * 2 ^ j) (y ^ 4 * 2 ^ (j + 1))).filter
                (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p)), (1 : ℝ) / t :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_hi (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ j ∈ Finset.range J, ∑ t ∈ (Finset.Ioc (y ^ 4 * 2 ^ j) (y ^ 4 * 2 ^ (j + 1))).filter
              (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → y < p), (1 : ℝ) / t :=
            sum_biUnion_le_nonneg _ _ (fun t : ℕ ↦ (1 : ℝ) / t) (fun _ ↦ by positivity)
        _ ≤ ∑ _j ∈ Finset.range J, (64 / Real.log (y : ℝ)) := Finset.sum_le_sum fun j _ ↦ hshell j
        _ = (J : ℝ) * (64 / Real.log (y : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * Real.log (T : ℝ)) * (64 / Real.log (y : ℝ)) :=
            mul_le_mul_of_nonneg_right hJ_le (div_nonneg (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < y))).le)
        _ = 128 * Real.log (T : ℝ) / Real.log (y : ℝ) := by ring
  have hlog_ratio_ge : 1 ≤ Real.log (T : ℝ) / Real.log (y : ℝ) :=
    (one_le_div (Real.log_pos (by exact_mod_cast (by omega : 1 < y)))).mpr
      (Real.log_le_log (by positivity) (by exact_mod_cast hyT))
  have hlog_y_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hC_low_step : C_low ≤ (C_low / Real.log 2) * (Real.log (T : ℝ) / Real.log (y : ℝ)) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h1 : C_low ≤ C_low / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by nlinarith [show 0 ≤ C_low by dsimp [C_low]; positivity])
    exact h1.trans (le_mul_of_one_le_right (by dsimp [C_low]; positivity) hlog_ratio_ge)
  calc ∑ t ∈ S_yT, (1 : ℝ) / t
      ≤ ∑ t ∈ S_lo ∪ S_hi, (1 : ℝ) / t :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
    _ ≤ (∑ t ∈ S_lo, (1 : ℝ) / t) + ∑ t ∈ S_hi, (1 : ℝ) / t :=
        sum_union_le_nonneg S_lo S_hi (fun t : ℕ ↦ (1 : ℝ) / t) (fun _ ↦ by positivity)
    _ ≤ C_low + 128 * Real.log (T : ℝ) / Real.log (y : ℝ) := add_le_add hlo_bound hhi_bound
    _ ≤ (C_low / Real.log 2 + 128) * Real.log (T : ℝ) / Real.log (y : ℝ) := by
        have heq : (C_low / Real.log 2 + 128) * Real.log (T : ℝ) / Real.log (y : ℝ) =
            (C_low / Real.log 2) * (Real.log (T : ℝ) / Real.log (y : ℝ)) +
              128 * Real.log (T : ℝ) / Real.log (y : ℝ) := by ring
        linarith

/-! ### 4. Brun's pure sieve and uniform Siegel–Walfisz reciprocal lower bound -/

private lemma alt_sum_choose_eq (r M : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (2 * M + 1), (-1 : ℤ) ^ j * (Nat.choose r j : ℤ)) =
      (Nat.choose (r - 1) (2 * M) : ℤ) := by
  have hgen : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose r j : ℤ)) =
        (-1 : ℤ) ^ k * (Nat.choose (r - 1) k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpascal : (Nat.choose r (k + 1) : ℤ) =
          (Nat.choose (r - 1) k : ℤ) + (Nat.choose (r - 1) (k + 1) : ℤ) := by
        have := Nat.choose_succ_succ (r - 1) k
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at this
        exact_mod_cast this
      rw [hpascal, pow_succ]; ring
  rw [hgen (2 * M), pow_mul]; norm_num

/-- Brun's pure sieve upper bound for integers `m ∈ [1, x]` divisible by **no** prime in `P`. -/
theorem brun_pure_sieve_card_zero_le {x M : ℕ} {P : Finset ℕ}
    (hP_pr : ∀ p ∈ P, p.Prime) :
    let S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    (((Finset.Icc 1 x).filter (fun m ↦ ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) ≤
      (x : ℝ) * (Real.exp (-S) + S ^ (2 * M) / ((2 * M).factorial : ℝ)) +
        ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
  intro S
  have hpoint : ∀ m ∈ Finset.Icc 1 x,
      (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) ≤
        ∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
          if (∏ p ∈ s, p) ∣ m then (-1 : ℝ) ^ s.card else 0 := by
    intro m _
    let D := P.filter (fun p ↦ p ∣ m)
    have hsum_eq : (∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
        if (∏ p ∈ s, p) ∣ m then (-1 : ℝ) ^ s.card else 0) =
        ∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (Nat.choose D.card j : ℝ) := by
      have hflt : (P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).filter (fun s ↦ (∏ p ∈ s, p) ∣ m) =
          D.powerset.filter (fun s ↦ s.card ≤ 2 * M) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powerset, D]
        constructor
        · rintro ⟨⟨hsP, hcard⟩, hprod⟩
          refine ⟨fun p hp ↦ Finset.mem_filter.mpr ⟨hsP hp,
            (Finset.dvd_prod_of_mem id hp).trans hprod⟩, hcard⟩
        · rintro ⟨hsD, hcard⟩
          refine ⟨⟨fun p hp ↦ (Finset.mem_filter.mp (hsD hp)).1, hcard⟩, ?_⟩
          refine finset_prod_dvd_of_pairwise_coprime
            (fun p₁ h₁ p₂ h₂ hne ↦
              (Nat.coprime_primes (hP_pr p₁ (Finset.mem_filter.mp (hsD h₁)).1)
                (hP_pr p₂ (Finset.mem_filter.mp (hsD h₂)).1)).mpr hne)
            (fun p hp ↦ (Finset.mem_filter.mp (hsD hp)).2)
      rw [← Finset.sum_filter, hflt]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (2 * M + 1))
        (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * M := by have := Finset.mem_range.mp hj; omega
      have hinner : ((D.powerset.filter (fun s ↦ s.card ≤ 2 * M)).filter (fun s ↦ s.card = j)) =
          D.powersetCard j := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hs, _⟩, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs, hc ▸ hj_le⟩, hc⟩⟩
      rw [hinner, Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]),
        Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    by_cases h0 : D.card = 0
    · have hall : ∀ p ∈ P, ¬ p ∣ m := fun p hp hpm ↦ by
        have hpos : 0 < D.card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpm⟩⟩
        omega
      rw [ite_eq_left hall, h0, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      · intro h; simp at h
    · have hnot : ¬ ∀ p ∈ P, ¬ p ∣ m := by
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpm⟩
        exact fun hall ↦ hall p hpP hpm
      rw [ite_eq_right hnot]
      have h := congrArg (Int.cast : ℤ → ℝ) (alt_sum_choose_eq D.card M (Nat.pos_of_ne_zero h0))
      push_cast at h; rw [h]; positivity
  -- Sum over `m ∈ Icc 1 x` and bound `∑_{|s|≤2M} (-1)^{|s|} / ∏ s ≤ ∏ (1 - 1/p) + S^{2M}/(2M)!`
  have hsum_card : (((Finset.Icc 1 x).filter (fun m ↦ ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) ≤
      (x : ℝ) * (∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
        (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) +
        ((P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).card : ℝ) := by
    have h1 := Finset.sum_le_sum hpoint
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.sum_comm] at h1
    refine h1.trans ?_
    have hinner : ∀ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
        (∑ m ∈ Finset.Icc 1 x, if (∏ p ∈ s, p) ∣ m then (-1 : ℝ) ^ s.card else 0) ≤
          (x : ℝ) * ((-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) + 1 := by
      intro s hs
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      let d := ∏ p ∈ s, p
      have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦
        (hP_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).pos
      have hcnt : ((Finset.Icc 1 x).filter (fun m ↦ d ∣ m)).card = x / d := by
        have hbij : (Finset.Icc 1 x).filter (fun m ↦ d ∣ m) = (Finset.Icc 1 (x / d)).image (d * ·) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm1; exact absurd hm1 (by omega)
            exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
          · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
            exact ⟨⟨Nat.mul_pos hd_pos hk1, by
              have := (Nat.le_div_iff_mul_le hd_pos).mp hkx; linarith⟩, dvd_mul_right d k⟩
        rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h),
          Nat.card_Icc]; exact Nat.add_sub_cancel (x / d) 1
      rw [hcnt]
      have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hdiv_le : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_real]; exact_mod_cast Nat.div_mul_le_self x d
      have hdiv_ge : (x : ℝ) / (d : ℝ) - 1 ≤ ((x / d : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hd_real]
        have := Nat.div_add_mod x d; have := Nat.mod_lt x hd_pos
        exact_mod_cast (by nlinarith : x ≤ (x / d + 1) * d)
      have hd_cast : (d : ℝ) = ∏ p ∈ s, (p : ℝ) := Nat.cast_prod _ _
      rw [← hd_cast]
      have hparity : (-1 : ℝ) ^ s.card = 1 ∨ (-1 : ℝ) ^ s.card = -1 := by
        rcases Nat.even_or_odd s.card with he | ho
        · exact Or.inl he.neg_one_pow
        · exact Or.inr ho.neg_one_pow
      rcases hparity with hp1 | hm1
      · rw [hp1, mul_one, one_div]
        rw [div_eq_mul_inv] at hdiv_le; linarith
      · rw [hm1, mul_neg_one]
        have heq : (x : ℝ) * (-1 / (d : ℝ)) = -((x : ℝ) / (d : ℝ)) := by ring
        rw [heq]; linarith [hdiv_ge]
    calc _ ≤ ∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
              ((x : ℝ) * ((-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) + 1) :=
          Finset.sum_le_sum hinner
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_one]
  -- Bonferroni upper bound on the truncated alternating sum using `alt_sum_choose_eq`
  have hbonf : (∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
      (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) ≤
      Real.exp (-S) + S ^ (2 * M) / ((2 * M).factorial : ℝ) := by
    -- Elementary identity using inclusion-exclusion on the finite product probability space `P.powerset`!
    have hprob : (∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
        (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) =
        ∑ T ∈ P.powerset,
          (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
            (∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (Nat.choose T.card j : ℝ)) := by
      have hsub_id : ∀ s ∈ P.powerset,
          (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) =
            ∑ T ∈ P.powerset.filter (s ⊆ ·), (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) := by
        intro s hs
        have hbij : (∏ p ∈ P \ s, ((1 : ℝ) / p + (1 - (1 : ℝ) / p))) =
            ∑ U ∈ (P \ s).powerset, (∏ p ∈ U, (1 : ℝ) / p) * (∏ p ∈ (P \ s) \ U, (1 - (1 : ℝ) / p)) := by
          exact Finset.prod_add _ _ (P \ s)
        have h1 : (∏ p ∈ P \ s, ((1 : ℝ) / p + (1 - (1 : ℝ) / p))) = 1 := by simp
        rw [h1] at hbij
        have hsum_eq : ∑ T ∈ P.powerset.filter (s ⊆ ·),
            (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) =
            (∏ p ∈ s, (1 : ℝ) / p) *
              ∑ U ∈ (P \ s).powerset, (∏ p ∈ U, (1 : ℝ) / p) * (∏ p ∈ (P \ s) \ U, (1 - (1 : ℝ) / p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun T _ ↦ T \ s)
            (fun T hT ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Subset.refl _)))
            (fun T₁ h₁ T₂ h₂ heq ↦ by
              have hs1 := (Finset.mem_filter.mp h₁).2
              have hs2 := (Finset.mem_filter.mp h₂).2
              ext x; by_cases hx : x ∈ s
              · simp [hs1 hx, hs2 hx]
              · have := congrArg (x ∈ ·) heq; simp [hx] at this; exact this)
            (fun U hU ↦ ⟨s ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.union_subset (Finset.mem_powerset.mp hs)
                ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)),
              Finset.subset_union_left⟩, by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hns⟩; exact absurd h hns; exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU h)).2⟩⟩)
            (fun T hT ↦ by
              have hsT := (Finset.mem_filter.mp hT).2
              have hdisj : Disjoint s (T \ s) := disjoint_sdiff_self_right
              have hun : s ∪ (T \ s) = T := Finset.union_sdiff_of_subset hsT
              have hsd : (P \ s) \ (T \ s) = P \ T := by
                ext x; simp only [Finset.mem_sdiff]; constructor
                · rintro ⟨⟨hxP, hxns⟩, hxn⟩; exact ⟨hxP, fun hxT ↦ hxn ⟨hxT, hxns⟩⟩
                · rintro ⟨hxP, hxnT⟩; exact ⟨⟨hxP, fun hxs ↦ hxnT (hsT hxs)⟩, fun ⟨hxT, _⟩ ↦ hxnT hxT⟩
              rw [hsd, ← hun, Finset.prod_union hdisj, show (s ∪ T \ s) \ s = T \ s from
                Finset.union_sdiff_cancel_left hdisj]
              ring)
        rw [hsum_eq, ← hbij, mul_one, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm
      calc _ = ∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
              (-1 : ℝ) ^ s.card * ∑ T ∈ P.powerset.filter (s ⊆ ·),
                (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) :=
            Finset.sum_congr rfl fun s hs ↦ by
              rw [div_eq_mul_one_div, hsub_id s (Finset.mem_filter.mp hs).1]
        _ = ∑ T ∈ P.powerset,
              (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
                ∑ s ∈ T.powerset.filter (fun s ↦ s.card ≤ 2 * M), (-1 : ℝ) ^ s.card := by
            simp_rw [Finset.mul_sum, Finset.sum_filter]
            rw [show (∑ a ∈ P.powerset, if a.card ≤ 2 * M then
                ∑ a_1 ∈ P.powerset, if a ⊆ a_1 then
                  (-1 : ℝ) ^ a.card * ((∏ p ∈ a_1, (1 : ℝ) / p) * ∏ p ∈ P \ a_1, (1 - (1 : ℝ) / p))
                else 0 else 0) =
              ∑ a ∈ P.powerset, ∑ a_1 ∈ P.powerset,
                if a.card ≤ 2 * M ∧ a ⊆ a_1 then
                  (-1 : ℝ) ^ a.card * ((∏ p ∈ a_1, (1 : ℝ) / p) * ∏ p ∈ P \ a_1, (1 - (1 : ℝ) / p))
                else 0 by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases hc : a.card ≤ 2 * M <;> simp [hc]]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hsubT : T.powerset ⊆ P.powerset := Finset.powerset_mono.mpr (Finset.mem_powerset.mp hT)
            calc (∑ a ∈ P.powerset, (if a.card ≤ 2 * M ∧ a ⊆ T then
                    (-1 : ℝ) ^ a.card * ((∏ p ∈ T, (1 : ℝ) / p) * ∏ p ∈ P \ T, (1 - (1 : ℝ) / p))
                  else 0))
                = ∑ a ∈ T.powerset, (if a.card ≤ 2 * M then
                    (-1 : ℝ) ^ a.card * ((∏ p ∈ T, (1 : ℝ) / p) * ∏ p ∈ P \ T, (1 - (1 : ℝ) / p))
                  else 0) :=
                    ((Finset.sum_subset hsubT (fun a _ haT ↦ by
                      have hna : ¬ a ⊆ T := fun h ↦ haT (Finset.mem_powerset.mpr h)
                      exact ite_eq_right (fun h ↦ hna h.2))).symm).trans
                      (Finset.sum_congr rfl fun a haT ↦ by
                        have hsT : a ⊆ T := Finset.mem_powerset.mp haT
                        simp only [hsT, and_true])
                _ = ∑ a ∈ T.powerset, (if a.card ≤ 2 * M then
                    ((∏ p ∈ T, (1 : ℝ) / p) * ∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) * (-1 : ℝ) ^ a.card
                  else 0) :=
                    Finset.sum_congr rfl fun a _ ↦ by
                      by_cases hc : a.card ≤ 2 * M
                      · rw [ite_eq_left hc, ite_eq_left hc, mul_comm]
                      · rw [ite_eq_right hc, ite_eq_right hc]
        _ = _ := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (2 * M + 1))
              (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ 2 * M := by have := Finset.mem_range.mp hj; omega
            have hinner : (T.powerset.filter (fun s ↦ s.card ≤ 2 * M)).filter (fun s ↦ s.card = j) =
                T.powersetCard j := by
              ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
              exact ⟨fun ⟨⟨hs, _⟩, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs, hc ▸ hj_le⟩, hc⟩⟩
            rw [hinner, Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]),
              Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hprob]
    have hsplit_T : (∑ T ∈ P.powerset, (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
          (∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (Nat.choose T.card j : ℝ))) ≤
        (∏ p ∈ P, (1 - (1 : ℝ) / p)) +
          ∑ s ∈ P.powersetCard (2 * M), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
      have hterm : ∀ T ∈ P.powerset,
          (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
            (∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (Nat.choose T.card j : ℝ)) ≤
          (if T = ∅ then ∏ p ∈ P, (1 - (1 : ℝ) / p) else 0) +
            (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
              (Nat.choose T.card (2 * M) : ℝ) := by
        intro T _
        have hw_nn : 0 ≤ (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_pr p (Finset.mem_sdiff.mp hp).1).two_le
              have : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith)
        by_cases hT0 : T = ∅
        · subst hT0; simp only [Finset.card_empty, Finset.sdiff_empty, Finset.prod_empty, one_mul,
            ↓reduceIte]
          have hsum0 : (∑ j ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j _ hj; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
            · intro h; simp at h
          rw [hsum0, mul_one]
          have hp_nn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) :=
            Finset.prod_nonneg fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_pr p hp).two_le
              have : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith
          linarith [mul_nonneg hp_nn (Nat.cast_nonneg (α := ℝ) (Nat.choose 0 (2 * M)))]
        · rw [ite_eq_right hT0, zero_add]
          have hcard1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
          have h := congrArg (Int.cast : ℤ → ℝ) (alt_sum_choose_eq T.card M hcard1)
          push_cast at h; rw [h]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose (2 * M) (Nat.sub_le T.card 1))) hw_nn
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' P.powerset ∅,
        ite_eq_left (Finset.empty_mem_powerset P)]
      gcongr
      -- Exact identity: `∑_T w(T) * C(|T|, 2M) = ∑_{|s| = 2M} 1 / ∏ s`
      have hid : ∑ T ∈ P.powerset,
          (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) * (Nat.choose T.card (2 * M) : ℝ) =
          ∑ s ∈ P.powersetCard (2 * M), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
        have hstep : ∀ T ∈ P.powerset,
            (Nat.choose T.card (2 * M) : ℝ) = ((T.powersetCard (2 * M)).card : ℝ) := by
          intro T _; rw [Finset.card_powersetCard]
        have hstep_sum : ∑ T ∈ P.powerset,
            (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) * (Nat.choose T.card (2 * M) : ℝ) =
            ∑ T ∈ P.powerset,
              (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
                ((T.powersetCard (2 * M)).card : ℝ) :=
          Finset.sum_congr rfl fun T hT ↦ by rw [hstep T hT]
        rw [hstep_sum]
        have h1 : ∑ T ∈ P.powerset,
            (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
              ((T.powersetCard (2 * M)).card : ℝ) =
            ∑ s ∈ P.powersetCard (2 * M),
              ∑ T ∈ P.powerset.filter (s ⊆ ·),
                (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) := by
          have hlhs : ∀ T ∈ P.powerset,
              (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) *
                ((T.powersetCard (2 * M)).card : ℝ) =
              ∑ s ∈ P.powersetCard (2 * M),
                if s ⊆ T then (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) else 0 := by
            intro T hT
            rw [← Finset.sum_filter]
            have hflt : (P.powersetCard (2 * M)).filter (· ⊆ T) = T.powersetCard (2 * M) := by
              ext s; simp only [Finset.mem_powersetCard, Finset.mem_filter]
              exact ⟨fun ⟨⟨_, hc⟩, hsT⟩ ↦ ⟨hsT, hc⟩,
                fun ⟨hsT, hc⟩ ↦ ⟨⟨hsT.trans (Finset.mem_powerset.mp hT), hc⟩, hsT⟩⟩
            rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
        rw [h1]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsP : s ⊆ P := (Finset.mem_powersetCard.mp hs).1
        have hbij : (∏ p ∈ P \ s, ((1 : ℝ) / p + (1 - (1 : ℝ) / p))) =
            ∑ U ∈ (P \ s).powerset, (∏ p ∈ U, (1 : ℝ) / p) * (∏ p ∈ (P \ s) \ U, (1 - (1 : ℝ) / p)) :=
          Finset.prod_add _ _ (P \ s)
        have hone : (∏ p ∈ P \ s, ((1 : ℝ) / p + (1 - (1 : ℝ) / p))) = 1 := by simp
        rw [hone] at hbij
        have hsum_eq : ∑ T ∈ P.powerset.filter (s ⊆ ·),
            (∏ p ∈ T, (1 : ℝ) / p) * (∏ p ∈ P \ T, (1 - (1 : ℝ) / p)) =
            (∏ p ∈ s, (1 : ℝ) / p) *
              ∑ U ∈ (P \ s).powerset, (∏ p ∈ U, (1 : ℝ) / p) * (∏ p ∈ (P \ s) \ U, (1 - (1 : ℝ) / p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun T _ ↦ T \ s)
            (fun T hT ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Subset.refl _)))
            (fun T₁ h₁ T₂ h₂ heq ↦ by
              have hs1 := (Finset.mem_filter.mp h₁).2; have hs2 := (Finset.mem_filter.mp h₂).2
              ext x; by_cases hx : x ∈ s
              · simp [hs1 hx, hs2 hx]
              · have := congrArg (x ∈ ·) heq; simp [hx] at this; exact this)
            (fun U hU ↦ ⟨s ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.union_subset hsP ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)),
              Finset.subset_union_left⟩, by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h | h, hns⟩; exact absurd h hns; exact h
              · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU h)).2⟩⟩)
            (fun T hT ↦ by
              have hsT := (Finset.mem_filter.mp hT).2
              have hsd : (P \ s) \ (T \ s) = P \ T := by
                ext x; simp only [Finset.mem_sdiff]; constructor
                · rintro ⟨⟨hxP, hxns⟩, hxn⟩; exact ⟨hxP, fun hxT ↦ hxn ⟨hxT, hxns⟩⟩
                · rintro ⟨hxP, hxnT⟩; exact ⟨⟨hxP, fun hxs ↦ hxnT (hsT hxs)⟩, fun ⟨hxT, _⟩ ↦ hxnT hxT⟩
              rw [hsd, ← Finset.union_sdiff_of_subset hsT, Finset.prod_union disjoint_sdiff_self_right,
                Finset.union_sdiff_cancel_left disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset hsT]; ring)
        rw [hsum_eq, ← hbij, mul_one]
        simp_rw [one_div]; rw [Finset.prod_inv_distrib]
      exact hid.le
    -- `∑_{|s| = 2M} 1 / ∏ s ≤ S^{2M} / (2M)!` (multinomial expansion!)
    have hpow_bound : ∑ s ∈ P.powersetCard (2 * M), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) ≤
        S ^ (2 * M) / ((2 * M).factorial : ℝ) := by
      have hfac : ((2 * M).factorial : ℝ) * ∑ s ∈ P.powersetCard (2 * M), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) ≤
          S ^ (2 * M) := by
        have hS_pow : S ^ (2 * M) = ∑ f : Fin (2 * M) → P, ∏ i : Fin (2 * M), (1 : ℝ) / (f i).1 := by
          have h1 : S ^ (2 * M) = ∏ _i : Fin (2 * M), ∑ p : P, (1 : ℝ) / (p.1 : ℝ) := by
            rw [Finset.prod_const, Finset.card_fin]
            congr 1; dsimp [S]
            rw [← Finset.sum_attach P]
          rw [h1, Fintype.prod_sum]
        rw [hS_pow]
        let good := (Finset.univ : Finset (Fin (2 * M) → P)).filter Function.Injective
        calc ((2 * M).factorial : ℝ) * ∑ s ∈ P.powersetCard (2 * M), (1 : ℝ) / (∏ p ∈ s, (p : ℝ))
            = ∑ f ∈ good, ∏ i : Fin (2 * M), (1 : ℝ) / (f i).1 := by
                rw [← Finset.sum_fiberwise_of_maps_to
                  (g := fun f : Fin (2 * M) → P ↦ (Finset.univ.image fun i ↦ (f i).1))
                  (t := P.powersetCard (2 * M)) (fun f hf ↦ by
                    have hinj : Function.Injective (fun i ↦ (f i).1) :=
                      Subtype.val_injective.comp (Finset.mem_filter.mp hf).2
                    exact Finset.mem_powersetCard.mpr ⟨fun p hp ↦ by
                      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact (f i).2,
                      by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩)]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                have hcard_s : s.card = 2 * M := (Finset.mem_powersetCard.mp hs).2
                have hsP : s ⊆ P := (Finset.mem_powersetCard.mp hs).1
                have hval : ∀ f ∈ good.filter (fun f ↦ Finset.univ.image (fun i ↦ (f i).1) = s),
                    (∏ i : Fin (2 * M), (1 : ℝ) / (f i).1) = (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
                  intro f hf
                  rcases Finset.mem_filter.mp hf with ⟨hfg, himg⟩
                  have hinj : Function.Injective (fun i ↦ (f i).1) :=
                    Subtype.val_injective.comp (Finset.mem_filter.mp hfg).2
                  rw [← himg, Finset.prod_image (fun i _ j _ h ↦ hinj h), one_div, ← Finset.prod_inv_distrib]
                  exact Finset.prod_congr rfl fun _ _ ↦ one_div _
                rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
                congr 1
                have hcard_fib : (good.filter (fun f ↦ Finset.univ.image (fun i ↦ (f i).1) = s)).card =
                    (2 * M).factorial := by
                  let e1 : {f : Fin (2 * M) → P // Function.Injective f ∧ Finset.univ.image (fun i ↦ (f i).1) = s} ≃
                      (Fin (2 * M) ≃ s) :=
                    { toFun := fun ⟨f, hinj, himg⟩ ↦
                        Equiv.ofBijective (fun i ↦ ⟨(f i).1, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
                          ⟨fun i j h ↦ hinj (Subtype.ext (congrArg (Subtype.val : s → ℕ) h)),
                           fun ⟨p, hp⟩ ↦ by
                             rw [← himg] at hp; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
                             exact ⟨i, Subtype.ext hi⟩⟩
                      invFun := fun e ↦
                        ⟨fun i ↦ ⟨(e i).1, hsP (e i).2⟩,
                         fun i j h ↦ e.injective (Subtype.ext (congrArg (Subtype.val : P → ℕ) h)),
                         by ext p; constructor
                            · intro hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact (e i).2
                            · intro hp; exact Finset.mem_image.mpr ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩⟩
                      left_inv := fun ⟨_, _, _⟩ ↦ by ext i; rfl
                      right_inv := fun _ ↦ by ext i; rfl }
                  let es : s ≃ Fin (2 * M) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_s])
                  rw [show good.filter (fun f ↦ Finset.univ.image (fun i ↦ (f i).1) = s) =
                    Finset.univ.filter (fun f : Fin (2 * M) → P ↦
                      Function.Injective f ∧ Finset.univ.image (fun i ↦ (f i).1) = s) by
                      ext f; simp [good],
                    ← Fintype.card_subtype, Fintype.card_congr (e1.trans (Equiv.equivCongr (Equiv.refl _) es)),
                    Fintype.card_perm, Fintype.card_fin]
                exact_mod_cast hcard_fib.symm
          _ ≤ ∑ f : Fin (2 * M) → P, ∏ i : Fin (2 * M), (1 : ℝ) / (f i).1 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr (by linarith)
    have hexp_le : (∏ p ∈ P, (1 - (1 : ℝ) / p)) ≤ Real.exp (-S) := by
      dsimp [S]; rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod_real P (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_pr p hp).two_le
        have : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith) fun p _ ↦ by
          have := Real.add_one_le_exp (-(1 / (p : ℝ))); linarith
    exact hsplit_T.trans (_root_.add_le_add hexp_le hpow_bound)
  have hcard_pow : ((P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).card : ℝ) ≤
      ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
    have hnat : (P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).card ≤ (1 + P.card) ^ (2 * M) := by
      let mapF : (Fin (2 * M) → Option P) → Finset ℕ := fun f ↦
        (Finset.univ.filter (fun i ↦ (f i).isSome)).biUnion fun i ↦
          match f i with | some p => {p.1} | none => ∅
      have hsub : P.powerset.filter (fun s ↦ s.card ≤ 2 * M) ⊆ Finset.univ.image mapF := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsP, hsc⟩
        let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let f : Fin (2 * M) → Option P := fun i ↦
          if h : i.1 < s.card then some ⟨(e ⟨i.1, h⟩).1, Finset.mem_powerset.mp hsP (e ⟨i.1, h⟩).2⟩ else none
        refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
        ext p; simp only [mapF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hp⟩
          dsimp [f] at hi hp
          split_ifs at hi hp with h
          · simp only [Finset.mem_singleton] at hp; subst hp; exact (e ⟨i.1, h⟩).2
          · simp at hi
        · intro hp
          let j := e.symm ⟨p, hp⟩
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 hsc⟩, ?_, ?_⟩
          · dsimp [f]; rw [dite_eq_left j.2]; rfl
          · dsimp [f]; rw [dite_eq_left j.2]; simp [j]
      calc (P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).card
          ≤ (Finset.univ.image mapF).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (2 * M) → Option P)).card := Finset.card_image_le
        _ = (1 + P.card) ^ (2 * M) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
              Fintype.card_fin]; ring
    exact_mod_cast hnat
  calc _ ≤ (x : ℝ) * (∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ 2 * M),
            (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))) +
          ((P.powerset.filter (fun s ↦ s.card ≤ 2 * M)).card : ℝ) := hsum_card
    _ ≤ (x : ℝ) * (Real.exp (-S) + S ^ (2 * M) / ((2 * M).factorial : ℝ)) +
          ((1 + P.card : ℕ) : ℝ) ^ (2 * M) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_left hbonf (Nat.cast_nonneg x)) hcard_pow

/-- Brun's pure sieve upper bound for integers `m ∈ [1, x]` divisible by at most one prime in `P`. -/
theorem brun_pure_sieve_card_le_one {x M : ℕ} {P : Finset ℕ}
    (hP_pr : ∀ p ∈ P, p.Prime) (hS_bound : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (M : ℝ) / 2) :
    let S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    (((Finset.Icc 1 x).filter (fun m ↦ (P.filter (· ∣ m)).card ≤ 1)).card : ℝ) ≤
      (x : ℝ) * (6 * (1 + S) * Real.exp (-S)) +
        (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
  intro S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfac_tail : ∀ T : ℝ, 0 ≤ T → T ≤ (M : ℝ) / 2 →
      T ^ (2 * M) / ((2 * M).factorial : ℝ) ≤ Real.exp (-T) := by
    intro T hT0 hTM
    rcases eq_or_ne M 0 with rfl | hM0
    · have : T = 0 := by linarith
      subst this; simp
    · have hst : ∀ n : ℕ, ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ, Nat.cast_mul]
          rcases eq_or_ne k 0 with rfl | hk
          · norm_num
          · have h1 : (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 1) =
                ((k + 1 : ℕ) : ℝ) * (1 / 3) * (1 + 1 / (k : ℝ)) ^ k * (((k : ℝ) / 3) ^ k) := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
              rw [pow_succ, show ((k + 1 : ℕ) : ℝ) / 3 = (k : ℝ) / 3 * (1 + 1 / (k : ℝ)) by
                push_cast; field_simp [hk_ne], mul_pow]
              field_simp [hk_ne]; push_cast; ring
            have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
              calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
                    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
                _ = Real.exp 1 := by
                    rw [← Real.exp_nat_mul]; field_simp [Nat.cast_ne_zero.mpr hk]
                _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
            rw [h1]
            calc ((k + 1 : ℕ) : ℝ) * (1 / 3) * (1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) / 3) ^ k
                ≤ ((k + 1 : ℕ) : ℝ) * (1 / 3) * 3 * (k.factorial : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) ih (by positivity) (by positivity)
              _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by ring
      have h1 : T ^ (2 * M) / ((2 * M).factorial : ℝ) ≤ (3 * T / ((2 * M : ℕ) : ℝ)) ^ (2 * M) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        calc T ^ (2 * M) = (3 * T / ((2 * M : ℕ) : ℝ)) ^ (2 * M) * (((2 * M : ℕ) : ℝ) / 3) ^ (2 * M) := by
              rw [← mul_pow]; congr 1
              field_simp [Nat.cast_ne_zero.mpr (by omega : 2 * M ≠ 0)]
          _ ≤ (3 * T / ((2 * M : ℕ) : ℝ)) ^ (2 * M) * ((2 * M).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left (hst (2 * M)) (by positivity)
      have hbase : 3 * T / ((2 * M : ℕ) : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2 * M))]
        push_cast; linarith
      have hpow : (3 / 4 : ℝ) ^ (2 * M) ≤ Real.exp (-T) := by
        have hln : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4); linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ (2 * M)), Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        push_cast; nlinarith
      exact h1.trans ((pow_le_pow_left₀ (by positivity) hbase (2 * M)).trans hpow)
  have hcov : (Finset.Icc 1 x).filter (fun m ↦ (P.filter (· ∣ m)).card ≤ 1) ⊆
      ((Finset.Icc 1 x).filter (fun m ↦ ∀ p ∈ P, ¬ p ∣ m)) ∪
        P.biUnion fun p₁ ↦ ((Finset.Icc 1 (x / p₁)).filter
          (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hcard⟩
    by_cases h0 : (P.filter (· ∣ m)).card = 0
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, fun p hp hpm ↦ ?_⟩)
      have hpos : 0 < (P.filter (· ∣ m)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpm⟩⟩
      omega
    · have h1 : (P.filter (· ∣ m)).card = 1 := by omega
      obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp h1
      have hp₁_mem : p₁ ∈ P.filter (· ∣ m) := hp₁_eq ▸ Finset.mem_singleton_self p₁
      rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁P, hp₁m⟩
      have hp₁_pos : 0 < p₁ := (hP_pr p₁ hp₁P).pos
      let m' := m / p₁
      have hm_eq : p₁ * m' = m := Nat.mul_div_cancel' hp₁m
      have hmI' := Finset.mem_Icc.mp hmI
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0' ↦ by rw [h0', mul_zero] at hm_eq; omega
      have hm'_le : m' ≤ x / p₁ := (Nat.le_div_iff_mul_le hp₁_pos).mpr (by linarith)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p₁, hp₁P,
        Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, fun p hp hpm' ↦ ?_⟩, hm_eq⟩⟩)
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpP⟩
      have : p ∈ P.filter (· ∣ m) := Finset.mem_filter.mpr ⟨hpP, hpm'.trans ⟨p₁, by linarith⟩⟩
      rw [hp₁_eq, Finset.mem_singleton] at this; exact hp_ne this
  have hzero_le : (((Finset.Icc 1 x).filter (fun m ↦ ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (-S) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
    have hz := brun_pure_sieve_card_zero_le (x := x) (M := M) hP_pr
    have hft := hfac_tail S hS_nn hS_bound
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  have hp₁_le : ∀ p₁ ∈ P,
      ((((Finset.Icc 1 (x / p₁)).filter (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image
        (p₁ * ·)).card : ℝ) ≤
      (4 * (x : ℝ) * Real.exp (-S)) * ((1 : ℝ) / p₁) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
    intro p₁ hp₁P
    have hp₁_pr : p₁.Prime := hP_pr p₁ hp₁P
    have hp₁_pos : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁_pr.pos
    have hc_img : ((((Finset.Icc 1 (x / p₁)).filter (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image
        (p₁ * ·)).card : ℝ) ≤
        (((Finset.Icc 1 (x / p₁)).filter (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).card : ℝ) :=
      Nat.cast_le.mpr Finset.card_image_le
    have hz := brun_pure_sieve_card_zero_le (x := x / p₁) (M := M)
      (P := P.erase p₁) (fun p hp ↦ hP_pr p (Finset.mem_of_mem_erase hp))
    set S' := ∑ p ∈ P.erase p₁, (1 : ℝ) / p
    have hS'_eq : S' = S - (1 : ℝ) / p₁ := by
      have := Finset.add_sum_erase P (fun p ↦ (1 : ℝ) / p) hp₁P; linarith
    have hS'_nn : 0 ≤ S' := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS'_le : S' ≤ (M : ℝ) / 2 := by
      rw [hS'_eq]; linarith [show (0 : ℝ) ≤ (1 : ℝ) / p₁ by positivity]
    have hft := hfac_tail S' hS'_nn hS'_le
    have hexp_shift : Real.exp (-S') ≤ 2 * Real.exp (-S) := by
      rw [hS'_eq, show -(S - 1 / (p₁ : ℝ)) = 1 / (p₁ : ℝ) + (-S) by ring, Real.exp_add]
      have hp2 : (2 : ℝ) ≤ p₁ := Nat.cast_le.mpr hp₁_pr.two_le
      have he12 : Real.exp (1 / (p₁ : ℝ)) ≤ 2 := by
        calc Real.exp (1 / (p₁ : ℝ)) ≤ Real.exp (1 / 2) :=
              Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num) hp2)
          _ ≤ 2 := by
              have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              have h3 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      nlinarith [Real.exp_pos (-S)]
    have hdiv_le : ((x / p₁ : ℕ) : ℝ) ≤ (x : ℝ) / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp₁_pos]; exact_mod_cast Nat.div_mul_le_self x p₁
    have hcard_er : ((1 + (P.erase p₁).card : ℕ) : ℝ) ^ (2 * M) ≤
        ((1 + P.card : ℕ) : ℝ) ^ (2 * M) :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_left (Finset.card_erase_le) 1)) _
    calc _ ≤ ((x / p₁ : ℕ) : ℝ) * (Real.exp (-S') + S' ^ (2 * M) / ((2 * M).factorial : ℝ)) +
              ((1 + (P.erase p₁).card : ℕ) : ℝ) ^ (2 * M) := hc_img.trans hz
      _ ≤ ((x : ℝ) / (p₁ : ℝ)) * (2 * Real.exp (-S')) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M) :=
          add_le_add (mul_le_mul hdiv_le (by linarith) (by positivity) (by positivity)) hcard_er
      _ ≤ ((x : ℝ) / (p₁ : ℝ)) * (4 * Real.exp (-S)) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
      _ = (4 * (x : ℝ) * Real.exp (-S)) * ((1 : ℝ) / p₁) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by ring
  have hbi_card : ((P.biUnion fun p₁ ↦ ((Finset.Icc 1 (x / p₁)).filter
      (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·)).card : ℝ) ≤
      (4 * (x : ℝ) * Real.exp (-S)) * S + (P.card : ℝ) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
    have h1 : (P.biUnion fun p₁ ↦ ((Finset.Icc 1 (x / p₁)).filter
        (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·)).card ≤
        ∑ p₁ ∈ P, (((Finset.Icc 1 (x / p₁)).filter
          (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·)).card :=
      Finset.card_biUnion_le
    calc _ ≤ ∑ p₁ ∈ P, ((((Finset.Icc 1 (x / p₁)).filter
            (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·)).card : ℝ) := by
            exact_mod_cast h1
      _ ≤ ∑ p₁ ∈ P, ((4 * (x : ℝ) * Real.exp (-S)) * ((1 : ℝ) / p₁) +
            ((1 + P.card : ℕ) : ℝ) ^ (2 * M)) := Finset.sum_le_sum hp₁_le
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have htot_card : (((Finset.Icc 1 x).filter (fun m ↦ (P.filter (· ∣ m)).card ≤ 1)).card : ℝ) ≤
      (((Finset.Icc 1 x).filter (fun m ↦ ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) +
        ((P.biUnion fun p₁ ↦ ((Finset.Icc 1 (x / p₁)).filter
          (fun m' ↦ ∀ p ∈ P.erase p₁, ¬ p ∣ m')).image (p₁ * ·)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  calc _ ≤ (2 * (x : ℝ) * Real.exp (-S) + ((1 + P.card : ℕ) : ℝ) ^ (2 * M)) +
          ((4 * (x : ℝ) * Real.exp (-S)) * S + (P.card : ℝ) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M)) :=
        htot_card.trans (add_le_add hzero_le hbi_card)
    _ ≤ (x : ℝ) * (6 * (1 + S) * Real.exp (-S)) +
          (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (Real.exp_pos (-S)).le]

/-! ### 5. Uniform Siegel–Walfisz reciprocal lower bound and dyadic PNT lower bound -/

private lemma sum_Icc_vonMangoldt_nonprime_le (M : ℕ) (hM : 2 ≤ M) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
  let S_pp := (Finset.Icc 1 M).filter (fun n ↦ ¬ n.Prime ∧ IsPrimePow n)
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n :=
    (Finset.sum_subset (fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩)
      fun n hn hn' ↦ ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpp ↦
        hn' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2, hpp⟩)).symm
  rw [hsum_eq]
  let P_sq := (Finset.Icc 2 ⌊Real.sqrt (M : ℝ)⌋₊).filter Nat.Prime
  let dom := P_sq.sigma fun p ↦ Finset.Icc 2 (Nat.log p M)
  have hsub : S_pp ⊆ dom.image (fun pk ↦ pk.1 ^ pk.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnp, hpp⟩
    rcases Finset.mem_Icc.mp hnI with ⟨_, hnM⟩
    obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have : k = 1 := by omega
      subst this; simp at hnp; exact hnp hp
    have hp_sq : p ^ 2 ≤ M := (Nat.pow_le_pow_right hp.pos hk2).trans hnM
    have hp_le : p ≤ ⌊Real.sqrt (M : ℝ)⌋₊ := Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hp_sq))
    have hk_le : k ≤ Nat.log p M := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hnM
    exact Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hinner : ∀ p ∈ P_sq,
      (∑ k ∈ Finset.Icc 2 (Nat.log p M), ArithmeticFunction.vonMangoldt (p ^ k)) ≤
        Real.log (M : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hval : ∀ k ∈ Finset.Icc 2 (Nat.log p M),
        ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := fun k hk ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (Finset.mem_Icc.mp hk).1; omega),
        ArithmeticFunction.vonMangoldt_apply_prime hpr]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 2 (Nat.log p M)).card : ℝ) ≤ (Nat.log p M : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 (Nat.log p M)).card ≤ Nat.log p M)
    have hlog_pow : (Nat.log p M : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 : (p : ℝ) ^ Nat.log p M ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self p (by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have := Real.log_le_log (pow_pos hp_pos _) h1; rwa [Real.log_pow] at this
    exact (mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast hpr.pos))).trans hlog_pow
  calc ∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ dom.image (fun pk ↦ pk.1 ^ pk.2), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ pk ∈ dom, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ p ∈ P_sq, ∑ k ∈ Finset.Icc 2 (Nat.log p M), ArithmeticFunction.vonMangoldt (p ^ k) :=
        Finset.sum_sigma _ _ _
    _ ≤ ∑ _p ∈ P_sq, Real.log (M : ℝ) := Finset.sum_le_sum hinner
    _ = (P_sq.card : ℝ) * Real.log (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
        have hc : (P_sq.card : ℝ) ≤ (⌊Real.sqrt (M : ℝ)⌋₊ : ℝ) := by
          have hsub_card : P_sq.card ≤ (Finset.Icc 2 ⌊Real.sqrt (M : ℝ)⌋₊).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hIcc : (Finset.Icc 2 ⌊Real.sqrt (M : ℝ)⌋₊).card ≤ ⌊Real.sqrt (M : ℝ)⌋₊ := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hsub_card.trans hIcc
        exact mul_le_mul_of_nonneg_right (hc.trans (Nat.floor_le (Real.sqrt_nonneg _)))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))

private lemma exists_sw_dyadic_inv_ge :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ N t : ℕ, M₀ ≤ N → 1 ≤ t →
      (t : ℝ) ≤ Real.log (N : ℝ) →
      (1 : ℝ) / (4 * (t.totient : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc N (2 * N)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), (1 : ℝ) / p := by
  obtain ⟨C, hC_pos, hSW⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap 2 (by norm_num)
  let M₀ : ℕ := max 16 (max ⌈Real.exp (12 * C + 4)⌉₊ ⌈Real.exp 100⌉₊)
  refine ⟨M₀, le_max_left _ _, fun N t hNM h1t ht_log ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hNM
  have hlog_C : 12 * C + 4 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (12 * C + 4) ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hNM))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog_100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 100 ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hNM))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have ht_le : (t : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith
  have hlog2N_pos : 0 < Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have ht_le2 : (t : ℝ) ≤ (Real.log ((2 * N : ℕ) : ℝ)) ^ (2 : ℝ) :=
    ht_le.trans (Real.rpow_le_rpow hlogN_pos.le
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * N))) (by norm_num))
  have h1 := hSW (2 * N) t 1 (by omega) h1t ht_le2 (Nat.coprime_one_left t)
  have h2 := hSW N t 1 (by omega) h1t ht_le (Nat.coprime_one_left t)
  have hdiff_eq : (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n ≡ 1 [MOD t]),
        ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n ↦ n % t = 1 % t),
        ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % t = 1 % t),
        ArithmeticFunction.vonMangoldt n) := by
    have hsp : (Finset.Icc 1 (2 * N)).filter (fun n ↦ n % t = 1 % t) =
        (Finset.Icc 1 N).filter (fun n ↦ n % t = 1 % t) ∪
          (Finset.Ioc N (2 * N)).filter (fun n ↦ n ≡ 1 [MOD t]) := by
      ext n
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Ioc]
      change ((1 ≤ n ∧ n ≤ 2 * N) ∧ n % t = 1 % t) ↔
        ((1 ≤ n ∧ n ≤ N) ∧ n % t = 1 % t) ∨ ((N < n ∧ n ≤ 2 * N) ∧ n % t = 1 % t)
      constructor
      · rintro ⟨⟨ha, hb⟩, hm⟩
        by_cases hle : n ≤ N
        · exact Or.inl ⟨⟨ha, hle⟩, hm⟩
        · exact Or.inr ⟨⟨by omega, hb⟩, hm⟩
      · rintro (⟨⟨ha, hb⟩, hm⟩ | ⟨⟨ha, hb⟩, hm⟩) <;> exact ⟨⟨by omega, by omega⟩, hm⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 N).filter (fun n ↦ n % t = 1 % t))
        ((Finset.Ioc N (2 * N)).filter (fun n ↦ n ≡ 1 [MOD t])) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hsp, Finset.sum_union hdisj]; ring
  have hphi_pos : (0 : ℝ) < t.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1t)
  have hphi_le_log : (t.totient : ℝ) ≤ Real.log (N : ℝ) :=
    (Nat.cast_le.mpr (Nat.totient_le t)).trans ht_log
  have hpsi_ge : (N : ℝ) / (t.totient : ℝ) - 3 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n ≡ 1 [MOD t]),
        ArithmeticFunction.vonMangoldt n := by
    rw [hdiff_eq]
    have herr1 : C * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2 ≤
        2 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      calc C * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2
          ≤ C * ((2 * N : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hlogN_pos.le
                (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * N))) 2)
        _ = 2 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by push_cast; ring
    have hmain : ((2 * N : ℕ) : ℝ) / (t.totient : ℝ) - (N : ℝ) / (t.totient : ℝ) =
        (N : ℝ) / (t.totient : ℝ) := by push_cast; ring
    have h3C : 2 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        3 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    have h1_ge : ((2 * N : ℕ) : ℝ) / (t.totient : ℝ) -
          C * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2 ≤
        ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n ↦ n % t = 1 % t),
          ArithmeticFunction.vonMangoldt n := by
      have h := (abs_le.mp h1).1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      linarith
    have h2_le : (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % t = 1 % t),
          ArithmeticFunction.vonMangoldt n) ≤
        (N : ℝ) / (t.totient : ℝ) + C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have h := (abs_le.mp h2).2
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      linarith
    calc (N : ℝ) / (t.totient : ℝ) - 3 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
        = (((2 * N : ℕ) : ℝ) / (t.totient : ℝ) - 2 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) -
            ((N : ℝ) / (t.totient : ℝ) + C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
              linarith [hmain, h3C]
      _ ≤ (((2 * N : ℕ) : ℝ) / (t.totient : ℝ) -
              C * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2) -
            ((N : ℝ) / (t.totient : ℝ) + C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
              sub_le_sub_right (sub_le_sub_left herr1 _) _
      _ ≤ (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n ↦ n % t = 1 % t),
              ArithmeticFunction.vonMangoldt n) -
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % t = 1 % t),
              ArithmeticFunction.vonMangoldt n) :=
              sub_le_sub h1_ge h2_le
  have herr_C : 3 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / (4 * (t.totient : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h12 : 12 * C * (t.totient : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
      nlinarith [hlog_C, hphi_le_log, hC_pos]
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hpp_le := sum_Icc_vonMangoldt_nonprime_le (2 * N) (by omega)
  have hpp_small : Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤
      (N : ℝ) / (4 * (t.totient : ℝ)) := by
    have hlog2N_le : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
      linarith
    have hlog_sub : Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N) ((1 : ℝ) / 8))
      rw [Real.log_rpow (by positivity)] at h; linarith
    have hN_big : (2 : ℝ) ^ 100 ≤ (N : ℝ) := by
      have he100 : Real.exp 100 ≤ (N : ℝ) :=
        (Real.exp_le_exp.mpr hlog_100).trans_eq (Real.exp_log (by positivity))
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h2e 100
        _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (N : ℝ) := he100
    have hbound : 8 * Real.sqrt ((2 * N : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have h1 : 8 * Real.sqrt ((2 * N : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
          512 * Real.sqrt (2 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have hs : (Real.log (N : ℝ)) ^ 2 ≤ 64 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have := pow_le_pow_left₀ hlogN_pos.le hlog_sub 2
          have hr : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          nlinarith [hr]
        have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
        rw [hcast]; nlinarith [Real.sqrt_nonneg (2 * (N : ℝ))]
      have h2 : (512 * Real.sqrt (2 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (N : ℝ) ^ 4 := by
        have hr4 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hs4 : (Real.sqrt (2 * (N : ℝ))) ^ 4 = 4 * (N : ℝ) ^ 2 := by
          calc (Real.sqrt (2 * (N : ℝ))) ^ 4 = ((Real.sqrt (2 * (N : ℝ))) ^ 2) ^ 2 := by ring
            _ = (2 * (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = 4 * (N : ℝ) ^ 2 := by ring
        rw [mul_pow, mul_pow, hs4, hr4]
        have hcoeff : (512 : ℝ) ^ 4 * 4 ≤ (2 : ℝ) ^ 100 := by norm_num
        have hN3 : (N : ℝ) ^ 3 * (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 4 := by
          have : (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * (N : ℝ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hN_big (by positivity)
        linarith [mul_le_mul_of_nonneg_left hcoeff (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity)]
      have h3 : 512 * Real.sqrt (2 * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge h2 (pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0))
      exact h1.trans h3
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) * (4 * (t.totient : ℝ))
        ≤ Real.sqrt ((2 * N : ℕ) : ℝ) * (2 * Real.log (N : ℝ)) * (4 * Real.log (N : ℝ)) := by
          have h1 : Real.log ((2 * N : ℕ) : ℝ) * (4 * (t.totient : ℝ)) ≤
              (2 * Real.log (N : ℝ)) * (4 * Real.log (N : ℝ)) :=
            mul_le_mul hlog2N_le (by linarith) (by positivity) (by positivity)
          calc Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) * (4 * (t.totient : ℝ))
              = Real.sqrt ((2 * N : ℕ) : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) * (4 * (t.totient : ℝ))) := by ring
            _ ≤ Real.sqrt ((2 * N : ℕ) : ℝ) * ((2 * Real.log (N : ℝ)) * (4 * Real.log (N : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = _ := by ring
      _ = 8 * Real.sqrt ((2 * N : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (N : ℝ) := hbound
  have hprime_lb : (N : ℝ) / (2 * (t.totient : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc N (2 * N)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]),
        Real.log (p : ℝ) := by
    have hsp : (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n ≡ 1 [MOD t]),
          ArithmeticFunction.vonMangoldt n) ≤
        (∑ p ∈ (Finset.Ioc N (2 * N)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]),
          Real.log (p : ℝ)) +
        ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n ↦ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n := by
      calc _ = (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n.Prime ∧ n ≡ 1 [MOD t]),
                  ArithmeticFunction.vonMangoldt n) +
                (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ¬ n.Prime ∧ n ≡ 1 [MOD t]),
                  ArithmeticFunction.vonMangoldt n) := by
              rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦
                (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1)]
              congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
        _ ≤ _ := add_le_add
              (le_of_eq (Finset.sum_congr rfl fun p hp ↦
                ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1))
              (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                rcases Finset.mem_filter.mp hn with ⟨hI, hnp, _⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨by have := (Finset.mem_Ioc.mp hI).1; omega, (Finset.mem_Ioc.mp hI).2⟩, hnp⟩)
                (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg))
    have hhalf : (N : ℝ) / (t.totient : ℝ) - (N : ℝ) / (4 * (t.totient : ℝ)) -
        (N : ℝ) / (4 * (t.totient : ℝ)) = (N : ℝ) / (2 * (t.totient : ℝ)) := by ring
    linarith [hpsi_ge, herr_C, hpp_le, hpp_small, hsp, hhalf]
  calc (1 : ℝ) / (4 * (t.totient : ℝ) * Real.log ((2 * N : ℕ) : ℝ))
      = ((N : ℝ) / (2 * (t.totient : ℝ))) / (((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) := by
          push_cast; field_simp [show (N : ℝ) ≠ 0 by positivity, hphi_pos.ne', hlog2N_pos.ne']; ring
    _ ≤ (∑ p ∈ (Finset.Ioc N (2 * N)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), Real.log (p : ℝ)) /
          (((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hprime_lb (by positivity)
    _ ≤ ∑ p ∈ (Finset.Ioc N (2 * N)).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), (1 : ℝ) / p := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.1.pos
          have hp_le : (p : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2
          rw [div_le_div_iff₀ (by positivity) hp_pos]
          have hlog_le : Real.log (p : ℝ) ≤ Real.log ((2 * N : ℕ) : ℝ) := Real.log_le_log hp_pos hp_le
          nlinarith

/-- Uniform Siegel–Walfisz lower bound on `∑_{p ∈ (y₁, z], p prime, p ≡ 1 [MOD t]} 1 / p`:
for `1 ≤ t ≤ log log x`, `y₁ = ⌈exp(√(log x))⌉₊`, `z = ⌊exp(log x / (10000 * log log x))⌋₊`,
the sum is at least `(1 / 32) * log log x / φ(t)` for all sufficiently large `x`. -/
theorem exists_sum_prime_inv_mod_one_ge :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      let y₁ : ℕ := ⌈Real.exp (Real.sqrt (Real.log (x : ℝ)))⌉₊
      let z : ℕ := ⌊Real.exp (Real.log (x : ℝ) / (10000 * Real.log (Real.log (x : ℝ))))⌋₊
      ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ Real.log (Real.log (x : ℝ)) →
        Real.log (Real.log (x : ℝ)) / (32 * (t.totient : ℝ)) ≤
          ∑ p ∈ (Finset.Ioc y₁ z).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), (1 : ℝ) / p := by
  obtain ⟨M₀, hM₀16, hM₀⟩ := exists_sw_dyadic_inv_ge
  let L₀ : ℝ := max (Real.log (M₀ : ℝ) + 10) 10000
  let X₀ : ℕ := max 16 ⌈Real.exp (Real.exp L₀)⌉₊
  refine ⟨X₀, fun x hx ↦ ?_⟩
  dsimp only
  set y₁ : ℕ := ⌈Real.exp (Real.sqrt (Real.log (x : ℝ)))⌉₊
  set z : ℕ := ⌊Real.exp (Real.log (x : ℝ) / (10000 * Real.log (Real.log (x : ℝ))))⌋₊
  intro t h1t ht_le
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hlog2_ge_L₀ : L₀ ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 : Real.exp (Real.exp L₀) ≤ (x : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 : Real.exp L₀ ≤ Real.log (x : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at h3
  set u : ℝ := Real.log (Real.log (x : ℝ))
  have hu_ge : (10000 : ℝ) ≤ u := (le_max_right _ _).trans hlog2_ge_L₀
  have hlogx_eq : Real.log (x : ℝ) = Real.exp u := (Real.exp_log (by
    have : (0 : ℝ) < Real.exp L₀ := Real.exp_pos _
    have : Real.exp L₀ ≤ Real.log (x : ℝ) := by
      have := Real.exp_le_exp.mpr hlog2_ge_L₀
      rwa [Real.exp_log (Real.log_pos (by exact_mod_cast (by omega : 1 < x)))] at this
    linarith)).symm
  have hlogx_ge : Real.exp 10000 ≤ Real.log (x : ℝ) := hlogx_eq ▸ Real.exp_le_exp.mpr hu_ge
  have hsqrt_ge_u : u ≤ Real.sqrt (Real.log (x : ℝ)) := by
    have hu_sq : u ^ 2 ≤ Real.exp u := by
      have h1 : (1 + u / 2) ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have h2 : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      have h3 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h4 : u ^ 2 ≤ 4 * (1 + u / 2) ^ 2 := by nlinarith
      -- Actually `(u/4)^2 ≤ exp(u/2)` → `u^2 ≤ 16 exp(u/2)`, better: `u^2 ≤ (1 + u/4)^4 ≤ exp(u)`!
      have h5 : (1 + u / 4) ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have h6 : (1 + u / 4) ^ 4 ≤ (Real.exp (u / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) h5 4
      have h7 : (Real.exp (u / 4)) ^ 4 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h8 : u ^ 2 ≤ (1 + u / 4) ^ 4 := by
        have : (1 + u / 4) ^ 4 ≥ (u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        nlinarith [sq_nonneg u]
      linarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u)]
    exact Real.sqrt_le_sqrt (hlogx_eq ▸ hu_sq)
  have hsqrt_ge_logM₀ : Real.log (M₀ : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) := by
    have : Real.log (M₀ : ℝ) ≤ u := by
      have := le_max_left (Real.log (M₀ : ℝ) + 10) 10000; linarith
    exact this.trans hsqrt_ge_u
  have hy₁_ge_M₀ : M₀ ≤ y₁ := by
    have h1 : (M₀ : ℝ) ≤ Real.exp (Real.sqrt (Real.log (x : ℝ))) := by
      calc (M₀ : ℝ) = Real.exp (Real.log (M₀ : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.sqrt (Real.log (x : ℝ))) := Real.exp_le_exp.mpr hsqrt_ge_logM₀
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hy₁_ge_2 : 2 ≤ y₁ := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 ≤ (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  let j₀ : ℕ := Nat.log 2 y₁ + 1
  let j₁ : ℕ := Nat.log 2 z
  have h2j0_gt : y₁ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y₁
  have h2j0_le : 2 ^ j₀ ≤ 2 * y₁ := by
    dsimp [j₀]; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2j1_le : 2 ^ j₁ ≤ z := by
    refine Nat.pow_log_le_self 2 ?_
    have hz_ge : Real.exp (Real.log (x : ℝ) / (10000 * u)) - 1 ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.exp (Real.log (x : ℝ) / (10000 * u))); linarith
    have harg_ge : 100 ≤ Real.log (x : ℝ) / (10000 * u) := by
      rw [le_div_iff₀ (by linarith), hlogx_eq]
      have h1 : (1 + u / 4) ^ 4 ≤ Real.exp u := by
        have h := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (u / 4)) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (u / 4) = u by ring] at h
        linarith [show (1 + u / 4) ^ 4 = (u / 4 + 1) ^ 4 by ring]
      have h2 : (u / 4) ^ 4 ≤ (1 + u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h3 : (1000000 : ℝ) * u ≤ (u / 4) ^ 4 := by
        have h4 : (2500 : ℝ) ^ 3 ≤ (u / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        calc (1000000 : ℝ) * u = (4000000 : ℝ) * (u / 4) := by ring
          _ ≤ (2500 : ℝ) ^ 3 * (u / 4) := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
          _ ≤ (u / 4) ^ 3 * (u / 4) := mul_le_mul_of_nonneg_right h4 (by linarith)
          _ = (u / 4) ^ 4 := by ring
      linarith
    have he100 : (10 : ℝ) ≤ Real.exp (Real.log (x : ℝ) / (10000 * u)) :=
      (by linarith [Real.add_one_le_exp (100 : ℝ)] : (10 : ℝ) ≤ Real.exp 100).trans
        (Real.exp_le_exp.mpr harg_ge)
    have : 1 ≤ z := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (z : ℝ))
    omega
  have h2j1_gt : z < 2 ^ (j₁ + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
  -- Bound `j₀ ≤ 3 * √(log x)` and `j₁ + 1 ≥ log x / (10000 * u)`
  have hj0_le : (j₀ : ℝ) ≤ 3 * Real.sqrt (Real.log (x : ℝ)) := by
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) := by linarith
    have hy1_le : (y₁ : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log (x : ℝ))) := by
      have hc := (Nat.ceil_lt_add_one (Real.exp_pos (Real.sqrt (Real.log (x : ℝ)))).le).le
      have he1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log (x : ℝ))) :=
        Real.one_le_exp (Real.sqrt_nonneg _)
      linarith
    have h2j0_r : (2 : ℝ) ^ j₀ ≤ 4 * Real.exp (Real.sqrt (Real.log (x : ℝ))) := by
      have : ((2 ^ j₀ : ℕ) : ℝ) ≤ ((2 * y₁ : ℕ) : ℝ) := Nat.cast_le.mpr h2j0_le
      push_cast at this; linarith
    have hl := Real.log_le_log (by positivity) h2j0_r
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
    have hlog4 : Real.log 4 ≤ 2 := by
      calc Real.log 4 = Real.log (2 ^ 2) := by norm_num
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 2 := by linarith
    nlinarith
  have hj1_ge : Real.log (x : ℝ) / (10000 * u) ≤ ((j₁ + 1 : ℕ) : ℝ) := by
    have harg_ge : 100 ≤ Real.log (x : ℝ) / (10000 * u) := by
      rw [le_div_iff₀ (by linarith), hlogx_eq]
      have h1 : (1 + u / 4) ^ 4 ≤ Real.exp u := by
        have h := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (u / 4)) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (u / 4) = u by ring] at h
        exact (by rw [add_comm] : (1 + u / 4) ^ 4 = (u / 4 + 1) ^ 4).le.trans h
      have h2 : (u / 4) ^ 4 ≤ (1 + u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h3 : (1000000 : ℝ) * u ≤ (u / 4) ^ 4 := by
        have h4 : (2500 : ℝ) ^ 3 ≤ (u / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        calc (1000000 : ℝ) * u = (4000000 : ℝ) * (u / 4) := by ring
          _ ≤ (2500 : ℝ) ^ 3 * (u / 4) := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
          _ ≤ (u / 4) ^ 3 * (u / 4) := mul_le_mul_of_nonneg_right h4 (by linarith)
          _ = (u / 4) ^ 4 := by ring
      calc 100 * (10000 * u) = 1000000 * u := by ring
        _ ≤ (u / 4) ^ 4 := h3
        _ ≤ (1 + u / 4) ^ 4 := h2
        _ ≤ Real.exp u := h1
    have hfloor_half : ∀ a : ℝ, 100 ≤ a → Real.exp a / 2 ≤ (⌊Real.exp a⌋₊ : ℝ) := fun a ha ↦ by
      have h2 : (2 : ℝ) ≤ Real.exp a :=
        (by linarith [Real.add_one_le_exp (100 : ℝ)] : (2 : ℝ) ≤ Real.exp 100).trans
          (Real.exp_le_exp.mpr ha)
      have hf := Nat.sub_one_lt_floor (Real.exp a)
      linarith
    have hz_ge : Real.exp (Real.log (x : ℝ) / (10000 * u)) / 2 ≤ (z : ℝ) :=
      hfloor_half (Real.log (x : ℝ) / (10000 * u)) harg_ge
    have hlt_r : Real.exp (Real.log (x : ℝ) / (10000 * u)) / 2 ≤ (2 : ℝ) ^ (j₁ + 1) := by
      have hnat : (z : ℝ) ≤ ((2 ^ (j₁ + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2j1_gt.le
      rw [Nat.cast_pow, Nat.cast_ofNat] at hnat
      exact hz_ge.trans hnat
    have hlog_step : ∀ (a : ℝ) (j : ℕ), 100 ≤ a → Real.log 2 ≤ 0.7 →
        Real.exp a / 2 ≤ (2 : ℝ) ^ (j + 1) → a ≤ ((j + 1 : ℕ) : ℝ) := by
      intro a j ha h2lt hle
      have hl := Real.log_le_log (div_pos (Real.exp_pos a) (by norm_num : (0 : ℝ) < 2)) hle
      rw [Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp, Real.log_pow,
        Nat.cast_add, Nat.cast_one] at hl
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : a ≤ ((j : ℝ) + 2) * (0.7 : ℝ) := by
        have hmul : ((j : ℝ) + 2) * Real.log 2 ≤ ((j : ℝ) + 2) * (0.7 : ℝ) :=
          mul_le_mul_of_nonneg_left h2lt (by positivity)
        linarith
      have hj_big : (2 : ℝ) ≤ (j : ℝ) := by linarith
      linarith
    exact hlog_step (Real.log (x : ℝ) / (10000 * u)) j₁ harg_ge hlog2_lt hlt_r
  have hj0_pos : 1 ≤ j₀ := by dsimp [j₀]; omega
  have hj0_lt_j1 : j₀ < j₁ := by
    have hrat : (j₀ : ℝ) + 1 < ((j₁ + 1 : ℕ) : ℝ) := by
      have h1 : 3 * Real.sqrt (Real.log (x : ℝ)) + 1 < Real.log (x : ℝ) / (10000 * u) := by
        have hsqrt_big : 100000 * u ≤ Real.sqrt (Real.log (x : ℝ)) := by
          have h1' : (1 + u / 6) ^ 6 ≤ Real.exp u := by
            have h := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (u / 6)) 6
            rw [← Real.exp_nat_mul, show (6 : ℕ) * (u / 6) = u by ring] at h
            exact (by rw [add_comm] : (1 + u / 6) ^ 6 = (u / 6 + 1) ^ 6).le.trans h
          have h2' : (100000 * u) ^ 2 ≤ (u / 6) ^ 6 := by
            have h6 : (1000 : ℝ) ^ 4 ≤ (u / 6) ^ 4 :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 4
            have h6' : (100000 : ℝ) ^ 2 * 36 ≤ (u / 6) ^ 4 := by linarith
            calc (100000 * u) ^ 2 = (100000 ^ 2 * 36) * (u / 6) ^ 2 := by ring
              _ ≤ (u / 6) ^ 4 * (u / 6) ^ 2 := mul_le_mul_of_nonneg_right h6' (sq_nonneg _)
              _ = (u / 6) ^ 6 := by ring
          have h3' : (u / 6) ^ 6 ≤ (1 + u / 6) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
          rw [← Real.sqrt_sq (by linarith : 0 ≤ 100000 * u)]
          exact Real.sqrt_le_sqrt (by rw [hlogx_eq]; linarith)
        have hsq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) = Real.log (x : ℝ) :=
          Real.mul_self_sqrt (by rw [hlogx_eq]; exact (Real.exp_pos u).le)
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [hsqrt_big, hsq, hu_ge]
      linarith [hj0_le, hj1_ge]
    have hj1_c : ((j₁ + 1 : ℕ) : ℝ) = (j₁ : ℝ) + 1 := by push_cast; rfl
    have hj0_c : (j₀ : ℝ) = (Nat.log 2 y₁ : ℝ) + 1 := by dsimp [j₀]; push_cast; rfl
    exact_mod_cast (by linarith [hrat, hj0_c, hj1_c] : (j₀ : ℝ) < (j₁ : ℝ))
  -- Disjoint union of dyadic shells `(2^j, 2^(j+1)]` for `j ∈ Ico j₀ j₁`
  have hshell_sub : ∀ j ∈ Finset.Ico j₀ j₁,
      (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]) ⊆
        (Finset.Ioc y₁ z).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]) := by
    intro j hj p hp
    rcases Finset.mem_Ico.mp hj with ⟨hlo_j, hhi_j⟩
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · exact h2j0_gt.trans_le ((Nat.pow_le_pow_right (by decide) hlo_j).trans hp1.le)
    · exact hp2.trans ((Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ j₁)).trans h2j1_le)
  have hdisj : Set.PairwiseDisjoint (Finset.Ico j₀ j₁ : Set ℕ) fun j ↦
      (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
    have hj := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt; omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt; omega
  have hsum_shells : (∑ j ∈ Finset.Ico j₀ j₁,
      (1 : ℝ) / (4 * (t.totient : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2))) ≤
      ∑ p ∈ (Finset.Ioc y₁ z).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), (1 : ℝ) / p := by
    have hbi : (Finset.Ico j₀ j₁).biUnion (fun j ↦
        (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t])) ⊆
        (Finset.Ioc y₁ z).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact hshell_sub j hj hpj
    calc _ ≤ ∑ j ∈ Finset.Ico j₀ j₁,
            ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]),
              (1 : ℝ) / p := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h2j_ge_y1 : y₁ ≤ 2 ^ j :=
            h2j0_gt.le.trans (Nat.pow_le_pow_right (by decide) (Finset.mem_Ico.mp hj).1)
          have h2j_ge_M0 : M₀ ≤ 2 ^ j := hy₁_ge_M₀.trans h2j_ge_y1
          have ht_log_j : (t : ℝ) ≤ Real.log ((2 ^ j : ℕ) : ℝ) := by
            have hy1_log : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (y₁ : ℝ) := by
              have h1 := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil (Real.exp (Real.sqrt (Real.log (x : ℝ)))))
              rwa [Real.log_exp] at h1
            exact ht_le.trans (hsqrt_ge_u.trans (hy1_log.trans
              (Real.log_le_log (by positivity) (Nat.cast_le.mpr h2j_ge_y1))))
          have hd := hM₀ (2 ^ j) t h2j_ge_M0 h1t ht_log_j
          have htwo : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
          have hlog_eq : Real.log ((2 * 2 ^ j : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [htwo, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          rwa [hlog_eq, htwo] at hd
      _ = ∑ p ∈ (Finset.Ico j₀ j₁).biUnion (fun j ↦
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t])),
            (1 : ℝ) / p := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbi (fun _ _ _ ↦ by positivity)
  have hharm : u / 4 ≤ ∑ j ∈ Finset.Ico j₀ j₁, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have hshift : (∑ j ∈ Finset.Ico j₀ j₁, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        (∑ k ∈ Finset.Icc 1 j₁, (1 : ℝ) / (k : ℝ)) -
        (∑ k ∈ Finset.Icc 1 j₀, (1 : ℝ) / (k : ℝ)) := by
      have h1 : Finset.Icc 1 j₁ = Finset.Icc 1 j₀ ∪ Finset.Ioc j₀ j₁ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have h2 : Disjoint (Finset.Icc 1 j₀) (Finset.Ioc j₀ j₁) :=
        Finset.disjoint_left.mpr fun k a b ↦ by
          have := (Finset.mem_Icc.mp a).2; have := (Finset.mem_Ioc.mp b).1; omega
      rw [h1, Finset.sum_union h2, add_sub_cancel_left]
      refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by
          rcases Finset.mem_Ico.mp hj with ⟨a, b⟩; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩
          exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift]
    have hl1 := log_succ_le_sum_Icc_inv j₁
    have hl0 := sum_Icc_inv_le_one_add_log hj0_pos
    have hlog_ratio : u / 4 + 1 ≤ Real.log ((j₁ + 1 : ℕ) : ℝ) - Real.log (j₀ : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hrat : Real.exp (u / 4 + 1) ≤ ((j₁ + 1 : ℕ) : ℝ) / (j₀ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hsqrt_eq : Real.sqrt (Real.log (x : ℝ)) = Real.exp (u / 2) := by
          rw [hlogx_eq, ← Real.sqrt_sq (Real.exp_pos (u / 2)).le]
          congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
        have hlhs : Real.exp (u / 4 + 1) * (j₀ : ℝ) ≤ 3 * Real.exp (3 * u / 4 + 1) := by
          calc Real.exp (u / 4 + 1) * (j₀ : ℝ)
              ≤ Real.exp (u / 4 + 1) * (3 * Real.exp (u / 2)) :=
                mul_le_mul_of_nonneg_left (hsqrt_eq ▸ hj0_le) (Real.exp_pos _).le
            _ = 3 * (Real.exp (u / 4 + 1) * Real.exp (u / 2)) := by ring
            _ = 3 * Real.exp (3 * u / 4 + 1) := by rw [← Real.exp_add]; congr 2; ring
        have hrhs : 3 * Real.exp (3 * u / 4 + 1) ≤ Real.exp u / (10000 * u) := by
          have haux : ∀ w : ℝ, 10000 ≤ w → 30000 * w * Real.exp 1 ≤ Real.exp (w / 4) := by
            intro w hw
            have h1' : (1 + w / 16) ^ 4 ≤ Real.exp (w / 4) := by
              have h := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (w / 16)) 4
              rw [← Real.exp_nat_mul, show (4 : ℕ) * (w / 16) = w / 4 by ring] at h
              exact (by rw [add_comm] : (1 + w / 16) ^ 4 = (w / 16 + 1) ^ 4).le.trans h
            have h2' : (w / 16) ^ 4 ≤ (1 + w / 16) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            have h3' : (625 : ℝ) ^ 3 ≤ (w / 16) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
            have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have h4' : 90000 * w ≤ (w / 16) ^ 4 :=
              calc 90000 * w = 1440000 * (w / 16) := by ring
                _ ≤ (625 : ℝ) ^ 3 * (w / 16) := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
                _ ≤ (w / 16) ^ 3 * (w / 16) := mul_le_mul_of_nonneg_right h3' (by linarith)
                _ = (w / 16) ^ 4 := by ring
            have h5' : 30000 * w * Real.exp 1 ≤ 90000 * w := by
              have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 30000 * w by linarith)
              linarith
            exact h5'.trans (h4'.trans (h2'.trans h1'))
          have hmul : 3 * Real.exp (3 * u / 4 + 1) * (10000 * u) =
              (30000 * u * Real.exp 1) * Real.exp (3 * u / 4) := by
            rw [Real.exp_add]; ring
          rw [le_div_iff₀ (by linarith), hmul]
          calc (30000 * u * Real.exp 1) * Real.exp (3 * u / 4)
              ≤ Real.exp (u / 4) * Real.exp (3 * u / 4) :=
                mul_le_mul_of_nonneg_right (haux u hu_ge) (Real.exp_pos _).le
            _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
        exact hlhs.trans (hrhs.trans (hlogx_eq ▸ hj1_ge))
      have hl := Real.log_le_log (Real.exp_pos _) hrat
      rwa [Real.log_exp] at hl
    linarith
  have hphi_pos : (0 : ℝ) < t.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1t)
  calc u / (32 * (t.totient : ℝ))
      ≤ (1 / (4 * (t.totient : ℝ) * Real.log 2)) * (u / 4) := by
          rw [show (1 / (4 * (t.totient : ℝ) * Real.log 2)) * (u / 4) =
              u / (16 * Real.log 2 * (t.totient : ℝ)) by ring]
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith [hlog2_lt])
    _ ≤ (1 / (4 * (t.totient : ℝ) * Real.log 2)) *
          ∑ j ∈ Finset.Ico j₀ j₁, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ j ∈ Finset.Ico j₀ j₁,
          (1 : ℝ) / (4 * (t.totient : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ p ∈ (Finset.Ioc y₁ z).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD t]), (1 : ℝ) / p := hsum_shells

/-- Prime-counting dyadic lower bound: `∃ X₀, ∀ N ≥ X₀, (N : ℝ) / (4 * log(2N)) ≤ #{p ∈ (N, 2N] : p.Prime}`. -/
theorem exists_prime_count_dyadic_ge :
    ∃ X₀ : ℕ, ∀ N : ℕ, X₀ ≤ N →
      (N : ℝ) / (4 * Real.log ((2 * N : ℕ) : ℝ)) ≤
        (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨C, c, hC_pos, hc_pos, hPNT⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_exp_error
  -- Use `e^{-c √(log N)} ≤ 1 / (8 C)` and `√(2N) log(2N) ≤ N / 4`.
  let K : ℝ := max (Real.log (12 * C + 2) / c + 1) 10
  let X₀ : ℕ := max 16 ⌈Real.exp (K ^ 2)⌉₊
  refine ⟨X₀, fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hlogN_ge : K ^ 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (K ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hK_nn : 0 ≤ K := le_trans (by norm_num) (le_max_right _ _)
  have hsqrt_ge : K ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [← Real.sqrt_sq hK_nn]; exact Real.sqrt_le_sqrt hlogN_ge
  have hexp_small : C * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ 1 / 12 := by
    have h1 : Real.log (12 * C + 2) / c ≤ Real.sqrt (Real.log (N : ℝ)) := by
      have := le_max_left (Real.log (12 * C + 2) / c + 1) 10; linarith
    have h2 : Real.log (12 * C + 2) ≤ c * Real.sqrt (Real.log (N : ℝ)) := by
      have := (div_le_iff₀ hc_pos).mp h1; linarith
    have h3 : 12 * C + 2 ≤ Real.exp (c * Real.sqrt (Real.log (N : ℝ))) := by
      calc 12 * C + 2 = Real.exp (Real.log (12 * C + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c * Real.sqrt (Real.log (N : ℝ))) := Real.exp_le_exp.mpr h2
    rw [show -c * Real.sqrt (Real.log (N : ℝ)) = -(c * Real.sqrt (Real.log (N : ℝ))) by ring,
      Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have h1 := hPNT ((2 * N : ℕ) : ℝ) (by exact_mod_cast (by omega : 3 ≤ 2 * N))
  have h2 := hPNT (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))
  have hexp2 : C * Real.exp (-c * Real.sqrt (Real.log ((2 * N : ℕ) : ℝ))) ≤ 1 / 12 := by
    have hmono : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log ((2 * N : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * N)))
    calc C * Real.exp (-c * Real.sqrt (Real.log ((2 * N : ℕ) : ℝ)))
        ≤ C * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_pos.le
      _ ≤ 1 / 12 := hexp_small
  have hdiff_psi : (N : ℝ) / 2 ≤ Chebyshev.psi ((2 * N : ℕ) : ℝ) - Chebyshev.psi (N : ℝ) := by
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
    have he1 : C * ((2 * N : ℕ) : ℝ) * Real.exp (-c * Real.sqrt (Real.log ((2 * N : ℕ) : ℝ))) ≤ (N : ℝ) / 6 := by
      have : C * Real.exp (-c * Real.sqrt (Real.log (2 * (N : ℝ)))) ≤ 1 / 12 := by rwa [← hcast]
      rw [hcast]; nlinarith [this, show (0 : ℝ) ≤ (N : ℝ) by positivity]
    have he2 : C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ (N : ℝ) / 12 := by
      nlinarith [hexp_small, show (0 : ℝ) ≤ (N : ℝ) by positivity]
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2, hcast]
  have hdiff_eq : Chebyshev.psi ((2 * N : ℕ) : ℝ) - Chebyshev.psi (N : ℝ) =
      ∑ n ∈ Finset.Ioc N (2 * N), ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsp : Finset.Icc 0 (2 * N) = Finset.Icc 0 N ∪ Finset.Ioc N (2 * N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 0 N) (Finset.Ioc N (2 * N)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsp, Finset.sum_union hdisj]; ring
  have hpp_le := sum_Icc_vonMangoldt_nonprime_le (2 * N) (by omega)
  have hpp_small : Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    have hlog_sub : Real.log ((2 * N : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * 4 := by
      have hpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
      have := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow (by positivity)] at this; linarith
    have hN_ge : (1000000 : ℝ) ≤ (N : ℝ) := by
      have h100 : (100 : ℝ) ≤ K ^ 2 := by
        have := le_max_right (Real.log (12 * C + 2) / c + 1) 10; nlinarith
      have he100 : Real.exp 100 ≤ (N : ℝ) := (Real.exp_le_exp.mpr (h100.trans hlogN_ge)).trans_eq
        (Real.exp_log (by positivity))
      have : (1000000 : ℝ) ≤ Real.exp 100 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
          _ ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 100)
          _ ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h1 100
          _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hsq_4 : 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 4 := by
      have hpow4 : (4 * Real.sqrt ((2 * N : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤
          ((N : ℝ) / 4) ^ 4 := by
        have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
        have hr4 : (((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = ((2 * N : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hs4 : (Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 4 = ((2 * N : ℕ) : ℝ) ^ 2 := by
          calc (Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 4 = ((Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
            _ = ((2 * N : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        rw [mul_pow, mul_pow, hs4, hr4, h2N]
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        calc (4 : ℝ) ^ 4 * (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ))
            = 2048 * (N : ℝ) ^ 3 := by ring
          _ ≤ ((1000000 : ℝ) / 256) * (N : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ ((N : ℝ) / 256) * (N : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith [hN_ge]) (by positivity)
          _ = ((N : ℝ) / 4) ^ 4 := by ring
      have hnn : 0 ≤ 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hpow4 (pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0))
    calc Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)
        ≤ Real.sqrt ((2 * N : ℕ) : ℝ) * (((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * 4) :=
          mul_le_mul_of_nonneg_left hlog_sub (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (N : ℝ) / 4 := hsq_4
  have hsum_pr : (N : ℝ) / 4 ≤
      ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
    have hsp : (∑ n ∈ Finset.Ioc N (2 * N), ArithmeticFunction.vonMangoldt n) ≤
        (∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) +
        ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (fun n ↦ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n := by
      calc _ = (∑ n ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
                (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ ¬ n.Prime),
                  ArithmeticFunction.vonMangoldt n) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ _ := add_le_add
              (le_of_eq (Finset.sum_congr rfl fun p hp ↦
                ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2))
              (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨by have := (Finset.mem_Ioc.mp hI).1; omega, (Finset.mem_Ioc.mp hI).2⟩, hnp⟩)
                (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg))
    linarith
  have hlog2N_pos : 0 < Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hcard_mul : ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by
    calc _ ≤ ∑ _p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log ((2 * N : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p hp ↦
            Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end JSP000678
