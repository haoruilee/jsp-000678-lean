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

import JSP000678.SieveTools
import JSP000678.GoodSet

/-!
# Additive Energy Bound and Main Theorem for JSP-000678 (Erdős Problem #822)

Formalizes the second-moment / Cauchy–Schwarz argument from
Gabdullin–Iudelevich–Luca (2024), Section 5.1 (eqs. `(5.5)`–`(5.15)`):
- Elementary divisor bound `τ(n) ≤ C_τ * n^{1/100}`
- Odd-modulus quadratic root projection bound modulo `h' = ∏ p^{⌈v_p(h)/2⌉}`
- Divisibility sum `∑_{h ∣ N, ∀ p ∣ h, p > y} τ(h) / h' ≤ exp (7 * C₀)`
- 2D linear prime-pair bound `I_{m, m₁}` via `linear_prime_pair_count_le`
- Cases `W₁` (`h > x^{1/3}`), `W₂` (`x^{1/20} < h ≤ x^{1/3}`), and `W₃` (`h ≤ x^{1/20}`)
- Total energy `E ≤ C_tot * x`, Cauchy–Schwarz `|S_x| ≥ c * x`, and
  `erdos_822_main : 0 < Filter.atTop.liminf (fun b : ℕ ↦ ((Set.range (fun n ↦ n + n.totient) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ))`.
-/

public section

namespace JSP000678

open Finset Nat Classical

/-! ### 1. Elementary arithmetic lemmas (divisor bound, `ceilSqrt`, quadratic roots) -/

private lemma prod_one_le_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_subset_one_le_real {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := prod_one_le_real (t \ s) fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ by linarith [hf i (hst hi)]
  nlinarith

private lemma prod_le_prod_real_e {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private lemma finset_prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_card_divisors_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 100) := by
  let B : ℝ := 100 / Real.log 2
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]; rw [one_le_div (Real.log_pos one_lt_two)]
    linarith [Real.log_two_lt_d9]
  let K : ℕ := 2 ^ 100
  refine ⟨B ^ K, by positivity, fun n hn ↦ ?_⟩
  have hfact_card : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    have h := Nat.card_divisors (by omega : n ≠ 0)
    rw [h]
  have hfact_n : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod] at h
    exact h.symm.trans (Finset.prod_congr (Nat.support_factorization n) (fun _ _ ↦ rfl))
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 100) ≤
        if p < K then B else 1 := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    let e := n.factorization p
    have he1 : 1 ≤ e :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hpow_eq : ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 100) = ((p : ℝ) ^ ((1 : ℝ) / 100)) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]
    rw [hpow_eq]
    by_cases hlt : p < K
    · rw [ite_eq_left hlt]
      have h2_le_p : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_pr.two_le
      have hexp_ge : 1 + (e : ℝ) * (Real.log 2 / 100) ≤ ((p : ℝ) ^ ((1 : ℝ) / 100)) ^ e := by
        have h1 : Real.exp ((e : ℝ) * (Real.log 2 / 100)) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 100)) ^ e := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact le_of_eq (by congr 1; ring)
        have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 100)) ^ e ≤ ((p : ℝ) ^ ((1 : ℝ) / 100)) ^ e :=
          pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow (by norm_num) h2_le_p (by norm_num)) e
        linarith [Real.add_one_le_exp ((e : ℝ) * (Real.log 2 / 100))]
      rw [div_le_iff₀ (by positivity)]
      have hlog_le1 : Real.log 2 / 100 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hmul : B * (1 + (e : ℝ) * (Real.log 2 / 100)) = B + (e : ℝ) := by
        dsimp [B]; field_simp [(Real.log_pos one_lt_two).ne']
      have hB_mul : B * (1 + (e : ℝ) * (Real.log 2 / 100)) ≤
          B * ((p : ℝ) ^ ((1 : ℝ) / 100)) ^ e :=
        mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      rw [Nat.cast_add, Nat.cast_one]; linarith
    · rw [ite_eq_right hlt]
      have hK_le : (2 : ℝ) ^ (100 : ℕ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : K ≤ p)
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 100) := by
        have h := Real.rpow_le_rpow (by positivity) hK_le (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
        norm_num [Real.rpow_one] at h
        exact h
      have he_le : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast (Nat.lt_two_pow_self : e < 2 ^ e)
      rw [div_le_one (by positivity)]
      exact he_le.trans (pow_le_pow_left₀ (by norm_num) h2_le e)
  have hprod_le : (∏ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 100)) ≤
      B ^ K := by
    have h1 : (∏ p ∈ n.primeFactors,
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 100)) ≤
        ∏ p ∈ n.primeFactors, (if p < K then B else (1 : ℝ)) :=
      prod_le_prod_real_e _ (fun _ _ ↦ by positivity) hterm
    have h2 : (∏ p ∈ n.primeFactors, (if p < K then B else (1 : ℝ))) =
        B ^ (n.primeFactors.filter (· < K)).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < K),
        Finset.prod_congr rfl (fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2),
        Finset.prod_congr rfl (fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2),
        Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard_le : (n.primeFactors.filter (· < K)).card ≤ K := by
      have hsub : n.primeFactors.filter (· < K) ⊆ Finset.range K := fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
    exact h1.trans (h2.le.trans (pow_le_pow_right₀ hB_ge1 hcard_le))
  have hrpow_prod : (n : ℝ) ^ ((1 : ℝ) / 100) =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
    conv_lhs => rw [hfact_n]
    rw [Nat.cast_prod, finset_prod_rpow_real _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
  have hden_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  rw [← div_le_iff₀ hden_pos, hfact_card, Nat.cast_prod, hrpow_prod, ← Finset.prod_div_distrib]
  exact hprod_le

/-- `h' = ∏_{p ∣ h} p ^ ⌈v_p(h) / 2⌉` — satisfies `h' ∣ h` and `h ≤ (h')^2`. -/
private def ceilSqrt (h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors, p ^ ((h.factorization p + 1) / 2)

private lemma ceilSqrt_pos (h : ℕ) : 0 < ceilSqrt h :=
  Finset.prod_pos fun _p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma ceilSqrt_dvd {h : ℕ} (hh : 1 ≤ h) : ceilSqrt h ∣ h := by
  have hfact : h = ∏ p ∈ h.primeFactors, p ^ h.factorization p := by
    have := Nat.prod_factorization_pow_eq_self (by omega : h ≠ 0)
    rw [Finsupp.prod] at this
    exact this.symm.trans (Finset.prod_congr (Nat.support_factorization h) (fun _ _ ↦ rfl))
  conv_rhs => rw [hfact]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
    have he1 : 1 ≤ h.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    exact Nat.pow_dvd_pow p (by omega)

private lemma le_ceilSqrt_sq {h : ℕ} (hh : 1 ≤ h) : h ≤ ceilSqrt h ^ 2 := by
  have hfact : h = ∏ p ∈ h.primeFactors, p ^ h.factorization p := by
    have := Nat.prod_factorization_pow_eq_self (by omega : h ≠ 0)
    rw [Finsupp.prod] at this
    exact this.symm.trans (Finset.prod_congr (Nat.support_factorization h) (fun _ _ ↦ rfl))
  rw [ceilSqrt, ← Finset.prod_pow]
  conv_lhs => rw [hfact]
  exact Finset.prod_le_prod fun p hp ↦ by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

private lemma ceilSqrt_coprime_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a.Coprime b) : (ceilSqrt a).Coprime (ceilSqrt b) :=
  (hab.coprime_dvd_left (ceilSqrt_dvd ha)).coprime_dvd_right (ceilSqrt_dvd hb)

private lemma ceilSqrt_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) :
    ceilSqrt (a * b) = ceilSqrt a * ceilSqrt b := by
  dsimp [ceilSqrt]
  have hdisj : Disjoint a.primeFactors b.primeFactors :=
    hab.disjoint_primeFactors
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnb : ¬ p ∣ b := fun hpb ↦ Finset.disjoint_left.mp hdisj hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpb, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hna : ¬ p ∣ a := fun hpa ↦ Finset.disjoint_left.mp hdisj
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpa, by omega⟩) hp
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

private lemma ceilSqrt_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ceilSqrt (p ^ a) = p ^ ((a + 1) / 2) := by
  dsimp [ceilSqrt]
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

/-- For an odd prime power `p^α`, if `p^α ∣ w₁^2 - d` and `p^α ∣ w₂^2 - d`,
then `p^⌈α/2⌉ ∣ w₁ - w₂` or `p^⌈α/2⌉ ∣ w₁ + w₂`. -/
private lemma odd_prime_pow_sq_congr_dichotomy {p α : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (w₁ w₂ d : ℤ)
    (h1 : ((p : ℤ) ^ α) ∣ w₁ ^ 2 - d)
    (h2 : ((p : ℤ) ^ α) ∣ w₂ ^ 2 - d) :
    ((p : ℤ) ^ ((α + 1) / 2)) ∣ (w₁ - w₂) ∨ ((p : ℤ) ^ ((α + 1) / 2)) ∣ (w₁ + w₂) := by
  let m := (α + 1) / 2
  have hdvd_nat : ∀ (z : ℤ) (k : ℕ), ((p : ℤ) ^ k) ∣ z ↔ p ^ k ∣ z.natAbs := fun z k ↦ by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  have h1' : p ^ α ∣ (w₁ ^ 2 - d).natAbs := (hdvd_nat _ α).mp h1
  have h2' : p ^ α ∣ (w₂ ^ 2 - d).natAbs := (hdvd_nat _ α).mp h2
  have hprod : p ^ α ∣ (w₁ - w₂).natAbs * (w₁ + w₂).natAbs := by
    have hd : ((p : ℤ) ^ α) ∣ (w₁ - w₂) * (w₁ + w₂) := by
      have : (w₁ - w₂) * (w₁ + w₂) = (w₁ ^ 2 - d) - (w₂ ^ 2 - d) := by ring
      rw [this]; exact dvd_sub h1 h2
    rw [← Int.natAbs_mul]; exact (hdvd_nat _ α).mp hd
  by_cases hda : ((p : ℤ) ^ α) ∣ d
  · left
    have hw1 : p ^ α ∣ w₁.natAbs ^ 2 := by
      have hd : ((p : ℤ) ^ α) ∣ w₁ ^ 2 := by
        have := dvd_add h1 hda; rwa [sub_add_cancel] at this
      simpa [Int.natAbs_pow] using (hdvd_nat _ α).mp hd
    have hw2 : p ^ α ∣ w₂.natAbs ^ 2 := by
      have hd : ((p : ℤ) ^ α) ∣ w₂ ^ 2 := by
        have := dvd_add h2 hda; rwa [sub_add_cancel] at this
      simpa [Int.natAbs_pow] using (hdvd_nat _ α).mp hd
    have hm_dvd : ∀ z : ℤ, p ^ α ∣ z.natAbs ^ 2 → ((p : ℤ) ^ m) ∣ z := fun z hz ↦ by
      rw [hdvd_nat]
      by_cases hz0 : z.natAbs = 0
      · rw [hz0]; exact dvd_zero _
      · have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp (by positivity)).mp hz
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp hz0).mpr (by dsimp [m]; omega)
    exact dvd_sub (hm_dvd w₁ hw1) (hm_dvd w₂ hw2)
  · have hd0 : d.natAbs ≠ 0 := fun h0 ↦ hda (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hβ_lt : d.natAbs.factorization p < α := by
      by_contra hge; push Not at hge
      exact hda ((hdvd_nat d α).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hd0).mpr hge))
    let β := d.natAbs.factorization p
    have hw_val : ∀ w : ℤ, ((p : ℤ) ^ α) ∣ w ^ 2 - d →
        w.natAbs ≠ 0 ∧ 2 * (w.natAbs.factorization p) = β := fun w hw ↦ by
      have hpw : p ^ α ∣ (w ^ 2 - d).natAbs := (hdvd_nat _ α).mp hw
      have hw0 : w.natAbs ≠ 0 := fun h0 ↦ by
        have hwz : w = 0 := Int.natAbs_eq_zero.mp h0
        subst hwz; simp at hw; exact hda hw
      have h2v : (w.natAbs ^ 2).factorization p = β := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdv : p ^ (w.natAbs ^ 2).factorization p ∣ d.natAbs :=
            (Nat.Prime.pow_dvd_iff_le_factorization hp hd0).mpr hlt.le
          have hsub : p ^ ((w.natAbs ^ 2).factorization p + 1) ∣ w.natAbs ^ 2 := by
            have h1d : ((p : ℤ) ^ ((w.natAbs ^ 2).factorization p + 1)) ∣ w ^ 2 - d :=
              dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hw
            have h2d : ((p : ℤ) ^ ((w.natAbs ^ 2).factorization p + 1)) ∣ d := by
              -- Actually contradiction is from `p^(v+1) ∣ d` and `p^(v+1) ∣ w^2 - d`!
              exact (hdvd_nat d _).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hd0).mpr hlt)
            have h3 := dvd_add h1d h2d; rw [sub_add_cancel] at h3
            simpa [Int.natAbs_pow] using (hdvd_nat _ _).mp h3
          have := (Nat.Prime.pow_dvd_iff_le_factorization hp (by positivity)).mp hsub
          omega
        · have h1d : ((p : ℤ) ^ (β + 1)) ∣ w ^ 2 - d :=
            dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hw
          have h2d : ((p : ℤ) ^ (β + 1)) ∣ w ^ 2 := by
            have hnat : p ^ (β + 1) ∣ w.natAbs ^ 2 :=
              (Nat.Prime.pow_dvd_iff_le_factorization hp (by positivity)).mpr hgt
            exact (hdvd_nat _ _).mpr (by simpa [Int.natAbs_pow] using hnat)
          have h3 := dvd_sub h2d h1d; rw [sub_sub_cancel] at h3
          have := (Nat.Prime.pow_dvd_iff_le_factorization hp hd0).mp ((hdvd_nat d _).mp h3)
          omega
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2v
      exact ⟨hw0, h2v⟩
    obtain ⟨hw1_ne, hv1⟩ := hw_val w₁ h1
    let γ := w₁.natAbs.factorization p
    have hγ_lt : γ < m := by dsimp [m]; omega
    by_cases hsub0 : (w₁ - w₂).natAbs = 0
    · left; rw [Int.natAbs_eq_zero.mp hsub0]; exact dvd_zero _
    by_cases hadd0 : (w₁ + w₂).natAbs = 0
    · right; rw [Int.natAbs_eq_zero.mp hadd0]; exact dvd_zero _
    have hsum_v : α ≤ (w₁ - w₂).natAbs.factorization p + (w₁ + w₂).natAbs.factorization p := by
      have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.mul_ne_zero hsub0 hadd0)).mp hprod
      rwa [Nat.factorization_mul hsub0 hadd0, Finsupp.add_apply] at hv
    have hmin_le : min ((w₁ - w₂).natAbs.factorization p) ((w₁ + w₂).natAbs.factorization p) ≤ γ := by
      by_contra hgt; push Not at hgt
      have h1d : ((p : ℤ) ^ (γ + 1)) ∣ w₁ - w₂ :=
        (hdvd_nat _ _).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hsub0).mpr (lt_of_lt_of_le (by omega) (min_le_left _ _)))
      have h2d : ((p : ℤ) ^ (γ + 1)) ∣ w₁ + w₂ :=
        (hdvd_nat _ _).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hadd0).mpr (lt_of_lt_of_le (by omega) (min_le_right _ _)))
      have h2w1 : ((p : ℤ) ^ (γ + 1)) ∣ 2 * w₁ := by
        have := dvd_add h1d h2d; rwa [show (w₁ - w₂) + (w₁ + w₂) = 2 * w₁ by ring] at this
      have hnat : p ^ (γ + 1) ∣ 2 * w₁.natAbs := by
        simpa [Int.natAbs_mul] using (hdvd_nat _ _).mp h2w1
      have hcop : (p ^ (γ + 1)).Coprime 2 :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp_odd).pow_left _
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp hw1_ne).mp (hcop.dvd_of_dvd_mul_left hnat)
      omega
    rcases le_total ((w₁ - w₂).natAbs.factorization p) ((w₁ + w₂).natAbs.factorization p) with hle | hle
    · right
      have hv_ge : m ≤ (w₁ + w₂).natAbs.factorization p := by
        rw [min_eq_left hle] at hmin_le; dsimp [m]; omega
      exact (hdvd_nat _ m).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hadd0).mpr hv_ge)
    · left
      have hv_ge : m ≤ (w₁ - w₂).natAbs.factorization p := by
        rw [min_eq_right hle] at hmin_le; dsimp [m]; omega
      exact (hdvd_nat _ m).mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp hsub0).mpr hv_ge)

/-- The image of the roots of a monic quadratic `t^2 - v * t + u = 0` in `ZMod h`
under projection modulo `ceilSqrt h` has cardinality at most `2 ^ h.primeFactors.card`
(and hence at most `h.divisors.card`) for every odd `h ≥ 1`. -/
private lemma card_quad_roots_proj_le {h : ℕ} (hh : 1 ≤ h) (hh_odd : Odd h) (v u : ZMod h) :
    haveI : NeZero h := ⟨by omega⟩
    ((((Finset.univ : Finset (ZMod h)).filter (fun t ↦ t ^ 2 - v * t + u = 0)).image
      (ZMod.castHom (ceilSqrt_dvd hh) (ZMod (ceilSqrt h)))).card) ≤ 2 ^ h.primeFactors.card := by
  classical
  have : NeZero h := ⟨by omega⟩
  have hpp : ∀ (p α : ℕ) (hp : p.Prime), p ≠ 2 → 1 ≤ α → ∀ (v' u' : ZMod (p ^ α)),
      haveI : NeZero (p ^ α) := ⟨(pow_pos hp.pos α).ne'⟩
      ((((Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0)).image
        (ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos))
          (ZMod (ceilSqrt (p ^ α))))).card) ≤ 2 := by
    intro p α hp hp_odd hα v' u'
    have : NeZero (p ^ α) := ⟨(pow_pos hp.pos α).ne'⟩
    let m := (α + 1) / 2
    have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    have hcs_eq : ceilSqrt (p ^ α) = p ^ m := ceilSqrt_prime_pow hp hα
    let R := ((Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0)).image
      (ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))))
    by_contra hgt; push Not at hgt
    obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
    obtain ⟨t₃, ht₃, rfl⟩ := Finset.mem_image.mp hs₃
    let vz : ℤ := v'.val
    let uz : ℤ := u'.val
    let d : ℤ := vz ^ 2 - 4 * uz
    let wOf (t : ZMod (p ^ α)) : ℤ := 2 * (t.val : ℤ) - vz
    have hw_dvd : ∀ t ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0),
        ((p : ℤ) ^ α) ∣ wOf t ^ 2 - d := fun t ht ↦ by
      have heq : t ^ 2 - v' * t + u' = 0 := (Finset.mem_filter.mp ht).2
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : ((wOf t ^ 2 - d : ℤ) : ZMod (p ^ α)) = 4 * (t ^ 2 - v' * t + u') := by
        dsimp [wOf, d, vz, uz]; push_cast
        simp only [ZMod.natCast_zmod_val]; ring
      rw [this, heq, mul_zero]
    have hre_cast : ∀ t : ZMod (p ^ α),
        ZMod.ringEquivCongr hcs_eq
          (ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))) t) =
          (t.val : ZMod (p ^ m)) := fun t ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val t, map_natCast, map_natCast]
    have hdich : ∀ a b : ZMod (p ^ α),
        a ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0) →
        b ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0) →
        (ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))) a =
         ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))) b) ∨
        ((p : ℤ) ^ m) ∣ (wOf a + wOf b) := by
      intro a b ha hb
      rcases odd_prime_pow_sq_congr_dichotomy hp hp_odd (wOf a) (wOf b) d
          (hw_dvd a ha) (hw_dvd b hb) with hsub | hadd
      · left
        have h2a : ((p : ℤ) ^ m) ∣ 2 * ((a.val : ℤ) - (b.val : ℤ)) := by
          have : 2 * ((a.val : ℤ) - (b.val : ℤ)) = wOf a - wOf b := by dsimp [wOf]; ring
          rwa [this]
        have hnat : p ^ m ∣ 2 * ((a.val : ℤ) - (b.val : ℤ)).natAbs := by
          simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h2a
        have hcop : (p ^ m).Coprime 2 :=
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp_odd).pow_left m
        have hpm_dvd : ((p : ℤ) ^ m) ∣ (a.val : ℤ) - (b.val : ℤ) := by
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
          exact hcop.dvd_of_dvd_mul_left hnat
        have heq_m : (a.val : ZMod (p ^ m)) = (b.val : ZMod (p ^ m)) := by
          rw [← sub_eq_zero]
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a.val : ℤ) - (b.val : ℤ)) (p ^ m)).mpr hpm_dvd
          simpa using this
        exact (ZMod.ringEquivCongr hcs_eq).injective (by rw [hre_cast a, hre_cast b, heq_m])
      · right; exact hadd
    have hcontra : ∀ a b c : ZMod (p ^ α),
        a ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0) →
        b ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0) →
        c ∈ (Finset.univ : Finset (ZMod (p ^ α))).filter (fun t ↦ t ^ 2 - v' * t + u' = 0) →
        ((p : ℤ) ^ m) ∣ (wOf a + wOf b) → ((p : ℤ) ^ m) ∣ (wOf a + wOf c) →
        ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))) b =
        ZMod.castHom (ceilSqrt_dvd (Nat.one_le_pow α p hp.pos)) (ZMod (ceilSqrt (p ^ α))) c := by
      intro a b c _ _ _ hab hac
      have hsub : ((p : ℤ) ^ m) ∣ 2 * ((b.val : ℤ) - (c.val : ℤ)) := by
        have : 2 * ((b.val : ℤ) - (c.val : ℤ)) = (wOf a + wOf b) - (wOf a + wOf c) := by dsimp [wOf]; ring
        rw [this]; exact dvd_sub hab hac
      have hcop : (p ^ m).Coprime 2 :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp_odd).pow_left m
      have hpm_dvd : ((p : ℤ) ^ m) ∣ (b.val : ℤ) - (c.val : ℤ) := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
        have hnat : p ^ m ∣ 2 * ((b.val : ℤ) - (c.val : ℤ)).natAbs := by
          simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hsub
        exact hcop.dvd_of_dvd_mul_left hnat
      have heq_m : (b.val : ZMod (p ^ m)) = (c.val : ZMod (p ^ m)) := by
        rw [← sub_eq_zero]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((b.val : ℤ) - (c.val : ℤ)) (p ^ m)).mpr hpm_dvd
      exact (ZMod.ringEquivCongr hcs_eq).injective (by rw [hre_cast b, hre_cast c, heq_m])
    rcases hdich t₁ t₂ ht₁ ht₂ with e12 | a12
    · exact h12 e12
    · rcases hdich t₁ t₃ ht₁ ht₃ with e13 | a13
      · exact h13 e13
      · exact h23 (hcontra t₁ t₂ t₃ ht₁ ht₂ ht₃ a12 a13)
  -- Strong induction on `h` via CRT splitting off `p ^ v_p(h)`.
  induction h using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · have hcs1 : ceilSqrt 1 = 1 := by simp [ceilSqrt]
      have : NeZero (ceilSqrt 1) := ⟨(ceilSqrt_pos 1).ne'⟩
      have hsub : ((Finset.univ : Finset (ZMod 1)).filter (fun t ↦ t ^ 2 - v * t + u = 0)).image
          (ZMod.castHom (ceilSqrt_dvd hh) (ZMod (ceilSqrt 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hc1 : (Finset.univ : Finset (ZMod (ceilSqrt 1))).card = 1 := by
        rw [Finset.card_univ, ZMod.card, hcs1]
      exact (Finset.card_le_card hsub).trans (by rw [hc1, Nat.primeFactors_one, Finset.card_empty, pow_zero])
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_odd : p ≠ 2 := fun h2 ↦ by
        have hd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
        exact (Nat.odd_iff.mp hh_odd) ▸ (Nat.dvd_iff_mod_eq_zero.mp hd) |> fun h ↦ by omega
      let α := n.factorization p
      have hα1 : 1 ≤ α := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩))
      let n₁ := p ^ α
      let n₂ := n / n₁
      have hn1_pos : 1 ≤ n₁ := Nat.one_le_pow α p hp.pos
      have hn_eq : n₁ * n₂ = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hn2_pos : 1 ≤ n₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hn_eq; omega
      have hcop : n₁.Coprime n₂ := by
        have hnp : ¬ p ∣ n₂ := fun hpd ↦ by
          have : p ^ (α + 1) ∣ n := by
            rw [← hn_eq, pow_succ]; exact Nat.mul_dvd_mul_left _ hpd
          exact Nat.pow_succ_factorization_not_dvd (by omega) hp this
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).pow_left α
      have hn2_lt : n₂ < n := by
        have hp2 : 2 ≤ n₁ := hp.two_le.trans (Nat.le_self_pow (by omega) p)
        nlinarith
      have hn2_odd : Odd n₂ := by
        rw [Nat.odd_iff]
        by_contra he
        have : 2 ∣ n₂ := Nat.dvd_of_mod_eq_zero (by omega)
        have : 2 ∣ n := this.trans ⟨n₁, by linarith⟩
        have := Nat.odd_iff.mp hh_odd; omega
      have hcs_mul : ceilSqrt n = ceilSqrt n₁ * ceilSqrt n₂ := by
        rw [← hn_eq]; exact ceilSqrt_mul hn1_pos hn2_pos hcop
      have hcs_cop : (ceilSqrt n₁).Coprime (ceilSqrt n₂) := ceilSqrt_coprime_of_coprime hn1_pos hn2_pos hcop
      have hn1_dvd : n₁ ∣ n := ⟨n₂, hn_eq.symm⟩
      have hn2_dvd : n₂ ∣ n := ⟨n₁, by linarith⟩
      have : NeZero n₁ := ⟨by omega⟩
      have : NeZero n₂ := ⟨by omega⟩
      let R := ((Finset.univ : Finset (ZMod n)).filter (fun t ↦ t ^ 2 - v * t + u = 0)).image
        (ZMod.castHom (ceilSqrt_dvd hh) (ZMod (ceilSqrt n)))
      let R₁ := ((Finset.univ : Finset (ZMod n₁)).filter (fun t ↦
          t ^ 2 - ZMod.castHom hn1_dvd (ZMod n₁) v * t + ZMod.castHom hn1_dvd (ZMod n₁) u = 0)).image
        (ZMod.castHom (ceilSqrt_dvd hn1_pos) (ZMod (ceilSqrt n₁)))
      let R₂ := ((Finset.univ : Finset (ZMod n₂)).filter (fun t ↦
          t ^ 2 - ZMod.castHom hn2_dvd (ZMod n₂) v * t + ZMod.castHom hn2_dvd (ZMod n₂) u = 0)).image
        (ZMod.castHom (ceilSqrt_dvd hn2_pos) (ZMod (ceilSqrt n₂)))
      let e := ZMod.chineseRemainder hcop
      let e' := (ZMod.ringEquivCongr hcs_mul).trans (ZMod.chineseRemainder hcs_cop)
      have hmap : R.image e' ⊆ R₁ ×ˢ R₂ := by
        intro pair hp_mem
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp_mem
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        have heq := (Finset.mem_filter.mp ht).2
        have heq₁ : (ZMod.castHom hn1_dvd (ZMod n₁) t) ^ 2 -
            ZMod.castHom hn1_dvd (ZMod n₁) v * ZMod.castHom hn1_dvd (ZMod n₁) t +
            ZMod.castHom hn1_dvd (ZMod n₁) u = 0 := by
          have := congrArg (ZMod.castHom hn1_dvd (ZMod n₁)) heq
          simpa [map_add, map_sub, map_mul, map_pow] using this
        have heq₂ : (ZMod.castHom hn2_dvd (ZMod n₂) t) ^ 2 -
            ZMod.castHom hn2_dvd (ZMod n₂) v * ZMod.castHom hn2_dvd (ZMod n₂) t +
            ZMod.castHom hn2_dvd (ZMod n₂) u = 0 := by
          have := congrArg (ZMod.castHom hn2_dvd (ZMod n₂)) heq
          simpa [map_add, map_sub, map_mul, map_pow] using this
        have hpair_eq : e' (ZMod.castHom (ceilSqrt_dvd hh) (ZMod (ceilSqrt n)) t) =
            (ZMod.castHom (ceilSqrt_dvd hn1_pos) (ZMod (ceilSqrt n₁)) (ZMod.castHom hn1_dvd (ZMod n₁) t),
             ZMod.castHom (ceilSqrt_dvd hn2_pos) (ZMod (ceilSqrt n₂)) (ZMod.castHom hn2_dvd (ZMod n₂) t)) := by
          have ht_nat : (t : ZMod n) = (t.val : ZMod n) := (ZMod.natCast_zmod_val t).symm
          have hre_nat : ∀ k : ℕ, e' (k : ZMod (ceilSqrt n)) =
              ((k : ZMod (ceilSqrt n₁)), (k : ZMod (ceilSqrt n₂))) := fun k ↦ by
            change (ZMod.chineseRemainder hcs_cop) ((ZMod.ringEquivCongr hcs_mul) (k : ZMod (ceilSqrt n))) = _
            rw [map_natCast, map_natCast]; rfl
          rw [ht_nat, map_natCast, hre_nat, map_natCast, map_natCast, map_natCast, map_natCast]
        rw [hpair_eq]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₁⟩, rfl⟩,
           Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₂⟩, rfl⟩⟩
      have hcard_R : R.card ≤ R₁.card * R₂.card := by
        rw [← Finset.card_image_of_injective R e'.injective]
        exact (Finset.card_le_card hmap).trans_eq (Finset.card_product R₁ R₂)
      have hR1 : R₁.card ≤ 2 := hpp p α hp hp_odd hα1 _ _
      have hR2 : R₂.card ≤ 2 ^ n₂.primeFactors.card := by
        have := ih n₂ hn2_lt hn2_pos hn2_odd (ZMod.castHom hn2_dvd (ZMod n₂) v) (ZMod.castHom hn2_dvd (ZMod n₂) u)
        exact this ⟨by omega⟩
      have hpf_card : n.primeFactors.card = 1 + n₂.primeFactors.card := by
        have hdisj : Disjoint n₁.primeFactors n₂.primeFactors := hcop.disjoint_primeFactors
        rw [← hn_eq, Nat.primeFactors_mul (by omega) (by omega),
          Finset.card_union_of_disjoint hdisj, Nat.primeFactors_pow p (by omega),
          hp.primeFactors, Finset.card_singleton]
      rw [hpf_card, pow_add, pow_one]
      exact hcard_R.trans (Nat.mul_le_mul hR1 hR2)

/-- For any `N ≥ 1` with `∑_{p ∣ N} 1/p ≤ C₀`, summing `τ(h) / ceilSqrt h` over all
divisors `h ∣ N` all of whose prime factors are `≥ 17` is at most `exp (7 * C₀)`. -/
private lemma sum_divisors_card_div_ceilSqrt_le {N : ℕ} (hN : 1 ≤ N)
    (hsum : (∑ p ∈ N.primeFactors, (1 : ℝ) / p) ≤ (C0 : ℝ)) :
    (∑ h ∈ N.divisors.filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p),
      (h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) ≤ Real.exp (7 * (C0 : ℝ)) := by
  classical
  have hsingle : ∀ p : ℕ, p.Prime → 17 ≤ p → ∀ K : ℕ,
      (∑ e ∈ Finset.range (K + 1), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2)) ≤
        1 + 7 / (p : ℝ) := by
    intro p hp hp17 K
    have hp_r : (17 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp17
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have htail_pair : ∀ k : ℕ, 2 ≤ k →
        ((4 * k + 1 : ℕ) : ℝ) / (p : ℝ) ^ k ≤ (1 / (p : ℝ)) * ((1 / 2 : ℝ) ^ (k - 2)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, pow_zero, mul_one]; norm_num
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
      | succ r hr ih =>
        have hstep : ((4 * (r + 1) + 1 : ℕ) : ℝ) / (p : ℝ) ^ (r + 1) ≤
            (1 / 2 : ℝ) * (((4 * r + 1 : ℕ) : ℝ) / (p : ℝ) ^ r) := by
          rw [pow_succ, show (1 / 2 : ℝ) * (((4 * r + 1 : ℕ) : ℝ) / (p : ℝ) ^ r) =
              (((4 * r + 1 : ℕ) : ℝ) / 2) / (p : ℝ) ^ r by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have h1 : (4 * (r : ℝ) + 5) ≤ (4 * (r : ℝ) + 1) / 2 * (p : ℝ) := by
            nlinarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
          have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (p : ℝ) ^ r by positivity)
          linarith
        calc _ ≤ (1 / 2 : ℝ) * (((4 * r + 1 : ℕ) : ℝ) / (p : ℝ) ^ r) := hstep
          _ ≤ (1 / 2 : ℝ) * ((1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (r - 2)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (r + 1 - 2) := by
              rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ]; ring
    have hgeom : ∀ M : ℕ,
        (∑ k ∈ Finset.Icc 2 (M + 2), ((4 * k + 1 : ℕ) : ℝ) / (p : ℝ) ^ k) ≤ 2 / (p : ℝ) := by
      intro M
      calc _ ≤ ∑ k ∈ Finset.Icc 2 (M + 2), (1 / (p : ℝ)) * ((1 / 2 : ℝ) ^ (k - 2)) :=
              Finset.sum_le_sum fun k hk ↦ htail_pair k (Finset.mem_Icc.mp hk).1
        _ = (1 / (p : ℝ)) * ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ j) := by
              rw [← Finset.mul_sum]; congr 1
              refine Finset.sum_bij (fun k _ ↦ k - 2)
                (fun k hk ↦ by rcases Finset.mem_Icc.mp hk with ⟨a, b⟩; exact Finset.mem_range.mpr (by omega))
                (fun a ha b hb h ↦ by
                  have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
                (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                (fun _ _ ↦ rfl)
        _ = (1 / (p : ℝ)) * (2 * (1 - (1 / 2 : ℝ) ^ (M + 1))) := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
        _ ≤ (1 / (p : ℝ)) * 2 := mul_le_mul_of_nonneg_left
              (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) by positivity]) (by positivity)
        _ = 2 / (p : ℝ) := by ring
    have hcov_e : Finset.range (K + 1) ⊆ {0, 1, 2} ∪
        (Finset.Icc 2 (K + 2)).biUnion fun k ↦ {2 * k - 1, 2 * k} := by
      intro e he
      have heK : e ≤ K := by have := Finset.mem_range.mp he; omega
      by_cases h2 : e ≤ 2
      · interval_cases e <;> simp
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(e + 1) / 2,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩)
    calc ∑ e ∈ Finset.range (K + 1), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2)
        ≤ (∑ e ∈ ({0, 1, 2} : Finset ℕ), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2)) +
          ∑ k ∈ Finset.Icc 2 (K + 2),
            ∑ e ∈ ({2 * k - 1, 2 * k} : Finset ℕ), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ ↦ ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2)) hcov_e (fun _ _ _ ↦ by positivity)
          have h2 := Finset.sum_union_inter (s₁ := ({0, 1, 2} : Finset ℕ))
            (s₂ := (Finset.Icc 2 (K + 2)).biUnion fun k ↦ {2 * k - 1, 2 * k})
            (f := fun e : ℕ ↦ ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2))
          have hi : 0 ≤ ∑ e ∈ ({0, 1, 2} : Finset ℕ) ∩
              ((Finset.Icc 2 (K + 2)).biUnion fun k ↦ {2 * k - 1, 2 * k}),
              ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have h3 : (∑ e ∈ (Finset.Icc 2 (K + 2)).biUnion (fun k ↦ {2 * k - 1, 2 * k}),
              ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2)) ≤
              ∑ k ∈ Finset.Icc 2 (K + 2), ∑ e ∈ ({2 * k - 1, 2 * k} : Finset ℕ),
                ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2) := by
            induction Finset.Icc 2 (K + 2) using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu := Finset.sum_union_inter (s₁ := ({2 * a - 1, 2 * a} : Finset ℕ))
                (s₂ := t.biUnion fun k ↦ {2 * k - 1, 2 * k})
                (f := fun e : ℕ ↦ ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2))
              have hin : 0 ≤ ∑ e ∈ ({2 * a - 1, 2 * a} : Finset ℕ) ∩
                  (t.biUnion fun k ↦ {2 * k - 1, 2 * k}),
                  ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((e + 1) / 2) :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith
          linarith
      _ = (1 + 5 / (p : ℝ)) + ∑ k ∈ Finset.Icc 2 (K + 2), ((4 * k + 1 : ℕ) : ℝ) / (p : ℝ) ^ k := by
          congr 1
          · norm_num; ring
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [Finset.sum_pair (by omega : 2 * k - 1 ≠ 2 * k),
              show (2 * k - 1 + 1) / 2 = k by omega,
              show (2 * k + 1) / 2 = k by omega]
            push_cast [show 2 * k - 1 + 1 = 2 * k by omega]; ring
      _ ≤ (1 + 5 / (p : ℝ)) + 2 / (p : ℝ) := add_le_add_right (hgeom K) _
      _ = 1 + 7 / (p : ℝ) := by ring
  -- Induction on the set `S` of prime factors `p ∣ N` with `p ≥ 17`!
  let S := N.primeFactors.filter (17 ≤ ·)
  have hgen : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ 17 ≤ p) →
      (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ T),
        (h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) ≤ ∏ p ∈ T, (1 + 7 / (p : ℝ)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      have hsub : (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
        intro h hh; rcases Finset.mem_filter.mp hh with ⟨hI, hp⟩
        refine Finset.mem_singleton.mpr ?_
        by_contra hne
        obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact Finset.notMem_empty p (hp p hpr hpd)
      calc _ ≤ ∑ h ∈ ({1} : Finset ℕ), (h.divisors.card : ℝ) / (ceilSqrt h : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = 1 := by simp [ceilSqrt]
    | @insert q T' hq ih =>
      have ⟨hq_pr, hq17⟩ := hT q (Finset.mem_insert_self q T')
      have hT'_pr : ∀ p ∈ T', p.Prime ∧ 17 ≤ p := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert hq]
      let A := (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ insert q T')
      let B := (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ T')
      have hmap : A ⊆ ((Finset.range (N + 1)) ×ˢ B).image (fun ea ↦ q ^ ea.1 * ea.2) := by
        intro h hh
        rcases Finset.mem_filter.mp hh with ⟨hI, hp⟩
        have hh_pos : 0 < h := (Finset.mem_Icc.mp hI).1
        have hh_le : h ≤ N := (Finset.mem_Icc.mp hI).2
        let e := h.factorization q
        let a := h / q ^ e
        have hprod : q ^ e * a = h := Nat.mul_div_cancel' (Nat.ordProj_dvd h q)
        have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
        have ha_le : a ≤ N := (Nat.le_of_dvd hh_pos ⟨q ^ e, by linarith⟩).trans hh_le
        have he_lt : e < N + 1 := by
          have : e < 2 ^ e := Nat.lt_two_pow_self
          have : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq_pr.two_le e
          have : q ^ e ≤ h := Nat.le_of_dvd hh_pos (Nat.ordProj_dvd h q)
          omega
        have ha_T : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ T' := fun p hpr hpa ↦ by
          rcases Finset.mem_insert.mp (hp p hpr (hpa.trans ⟨q ^ e, by linarith⟩)) with hpq | hpT
          · exfalso
            have : q ^ (e + 1) ∣ h := by rw [← hprod, pow_succ]; exact Nat.mul_dvd_mul_left _ (hpq ▸ hpa)
            exact Nat.pow_succ_factorization_not_dvd hh_pos.ne' hq_pr this
          · exact hpT
        exact Finset.mem_image.mpr ⟨(e, a), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr he_lt, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_T⟩⟩, hprod⟩
      have hterm_eq : ∀ e ∈ Finset.range (N + 1), ∀ a ∈ B,
          (((q ^ e * a).divisors.card : ℝ) / (ceilSqrt (q ^ e * a) : ℝ)) =
            (((e + 1 : ℕ) : ℝ) / (q : ℝ) ^ ((e + 1) / 2)) * ((a.divisors.card : ℝ) / (ceilSqrt a : ℝ)) := by
        intro e _ a ha
        have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hqa_cop : (q ^ e).Coprime a :=
          ((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr fun hqa ↦
            hq ((Finset.mem_filter.mp ha).2 q hq_pr hqa)).pow_left e
        have hdiv_mul : (q ^ e * a).divisors.card = (e + 1) * a.divisors.card := by
          rw [Nat.Coprime.card_divisors_mul hqa_cop, Nat.divisors_prime_pow hq_pr,
            Finset.card_map, Finset.card_range]
        have hcs_eq : ceilSqrt (q ^ e * a) = q ^ ((e + 1) / 2) * ceilSqrt a := by
          rcases eq_or_ne e 0 with rfl | he0
          · simp [ceilSqrt]
          · rw [ceilSqrt_mul (Nat.one_le_pow e q hq_pr.pos) ha_pos hqa_cop,
              ceilSqrt_prime_pow hq_pr (Nat.pos_of_ne_zero he0)]
        rw [hdiv_mul, hcs_eq]; push_cast; ring
      calc ∑ h ∈ A, (h.divisors.card : ℝ) / (ceilSqrt h : ℝ)
          ≤ ∑ h ∈ ((Finset.range (N + 1)) ×ˢ B).image (fun ea ↦ q ^ ea.1 * ea.2),
              (h.divisors.card : ℝ) / (ceilSqrt h : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ ea ∈ (Finset.range (N + 1)) ×ˢ B,
              ((q ^ ea.1 * ea.2).divisors.card : ℝ) / (ceilSqrt (q ^ ea.1 * ea.2) : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) / (q : ℝ) ^ ((e + 1) / 2)) *
              ∑ a ∈ B, (a.divisors.card : ℝ) / (ceilSqrt a : ℝ) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun a ha ↦ hterm_eq e he a ha
        _ ≤ (1 + 7 / (q : ℝ)) * ∏ p ∈ T', (1 + 7 / (p : ℝ)) :=
            mul_le_mul (hsingle q hq_pr hq17 N) (ih hT'_pr)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hsub_S : N.divisors.filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p) ⊆
      (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ S) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hd, h17⟩
    have hhd := Nat.dvd_of_mem_divisors hd
    have hpos : 1 ≤ h := Nat.pos_of_dvd_of_pos hhd hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd hN hhd⟩,
      fun p hp hph ↦ Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hph.trans hhd, by omega⟩, h17 p hp hph⟩⟩
  calc _ ≤ ∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ ∀ p : ℕ, p.Prime → p ∣ h → p ∈ S),
            (h.divisors.card : ℝ) / (ceilSqrt h : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_S (fun _ _ _ ↦ by positivity)
    _ ≤ ∏ p ∈ S, (1 + 7 / (p : ℝ)) :=
          hgen S fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩
    _ ≤ Real.exp (∑ p ∈ S, 7 / (p : ℝ)) := by
          rw [Real.exp_sum]
          exact prod_le_prod_real_e _ (fun _ _ ↦ by positivity) fun p _ ↦ by
            linarith [Real.add_one_le_exp (7 / (p : ℝ))]
    _ ≤ Real.exp (7 * (C0 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (∑ p ∈ S, 7 / (p : ℝ)) = 7 * ∑ p ∈ S, (1 : ℝ) / p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have h2 : (∑ p ∈ S, (1 : ℝ) / p) ≤ ∑ p ∈ N.primeFactors, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
          linarith

/-! ### 2. Structural facts on `goodM x` and pair decomposition -/

private lemma goodM_props {x m : ℕ} (hx : 2 ^ 120 ≤ x) (hm : m ∈ goodM x) :
    ∃ k ∈ kRange x, ∃ r ∈ rRange x, ∃ q ∈ qRange x,
      m = k * r * q ∧ 3 ≤ m ∧ (m : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) ∧
      (x : ℝ) ^ ((17 : ℝ) / 40) < (m : ℝ) ∧
      isGood52_1 x k ∧ isGood52_3 x k ∧
      isGood51 x m ∧ isGood52_1 x m ∧ isGood52_2 x m ∧ isGood52_3 x m ∧
      isGood53 x m ∧ isGood54 x m := by
  classical
  rcases Finset.mem_filter.mp hm with ⟨hmI, k, hk, r, hr, q, hq, heq, h521k, h523k, h51, h521, h522, h523, h53, h54⟩
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hk_lo : (x : ℝ) ^ ((1 : ℝ) / 120) < (k : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
  have hr_lo : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1)
  have hq_lo : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
  have hm_lo : (x : ℝ) ^ ((17 : ℝ) / 40) < (m : ℝ) := by
    have : (x : ℝ) ^ ((17 : ℝ) / 40) =
        (x : ℝ) ^ ((1 : ℝ) / 120) * (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 20) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    rw [this, heq]; push_cast
    exact mul_lt_mul'' (mul_lt_mul'' hk_lo hr_lo (by positivity) (by positivity)) hq_lo
      (by positivity) (by positivity)
  have hm_hi : (m : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hmI).2).trans (Nat.floor_le (by positivity))
  have hm3 : 3 ≤ m := by
    have h4 : (4 : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := by
      have hx120 : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
      have h := Real.rpow_le_rpow (by positivity) hx120 (by norm_num : (0 : ℝ) ≤ 17 / 40)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((120 : ℝ) * (17 / 40)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ _ := h
    have : (3 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨k, hk, r, hr, q, hq, heq, hm3, hm_hi, hm_lo, h521k, h523k, h51, h521, h522, h523, h53, h54⟩

private lemma h_def_props {x m m₁ : ℕ} (hx : 2 ^ 120 ≤ x) (hy16 : 16 ≤ yFn x)
    (hm : m ∈ goodM x) (hm₁ : m₁ ∈ goodM x)
    (hd_eq : smoothPart m (yFn x) = smoothPart m₁ (yFn x)) :
    let d := smoothPart m (yFn x)
    let h := Nat.gcd (m + m.totient) (m₁ + m₁.totient) / d
    1 ≤ d ∧ 1 ≤ h ∧ Odd h ∧ d * h = Nat.gcd (m + m.totient) (m₁ + m₁.totient) ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ yFn x) ∧
    (∀ p : ℕ, p.Prime → p ∣ h → yFn x < p) ∧
    (d : ℝ) ≤ Real.log (x : ℝ) ∧
    (m + m.totient).totient ≥ 1 ∧
    (h : ℝ) / (h.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, hm3, _, _, _, _, h51, h521, _, h523, _, h54⟩ := goodM_props hx hm
  obtain ⟨_, _, _, _, _, _, _, hm₁3, _, _, _, _, _, h521₁, _, h523₁, _, _⟩ := goodM_props hx hm₁
  set d := smoothPart m (yFn x)
  set h := Nat.gcd (m + m.totient) (m₁ + m₁.totient) / d
  have hd_pos : 1 ≤ d := smoothPart_pos m (yFn x)
  have hd_sm : smoothPart (m + m.totient) (yFn x) = d :=
    smoothPart_add_totient_eq (by omega) h521 h523
  have hd_sm₁ : smoothPart (m₁ + m₁.totient) (yFn x) = d :=
    (smoothPart_add_totient_eq (by omega) h521₁ h523₁).trans hd_eq.symm
  have hd_dvd_a : d ∣ m + m.totient := hd_sm ▸ smoothPart_dvd (m + m.totient) (yFn x)
  have hd_dvd_b : d ∣ m₁ + m₁.totient := hd_sm₁ ▸ smoothPart_dvd (m₁ + m₁.totient) (yFn x)
  have hd_dvd_g : d ∣ Nat.gcd (m + m.totient) (m₁ + m₁.totient) := Nat.dvd_gcd hd_dvd_a hd_dvd_b
  have hdh : d * h = Nat.gcd (m + m.totient) (m₁ + m₁.totient) := Nat.mul_div_cancel' hd_dvd_g
  have hg_pos : 0 < Nat.gcd (m + m.totient) (m₁ + m₁.totient) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdh; omega
  have hh_rough : ∀ p : ℕ, p.Prime → p ∣ h → yFn x < p := fun p hp hph ↦ by
    by_contra hle; push Not at hle
    have hpd_a : p ∣ (m + m.totient) / d :=
      hph.trans (Nat.div_dvd_div hd_dvd_g (Nat.gcd_dvd_left _ _))
    have hgt := prime_gt_of_dvd_div_smoothPart (by omega : 0 < m + m.totient) hp (by rwa [hd_sm])
    omega
  have hh_odd : Odd h := by
    rw [Nat.odd_iff]
    by_contra he
    have : 2 ∣ h := Nat.dvd_of_mod_eq_zero (by omega)
    have := hh_rough 2 Nat.prime_two this; omega
  have hh_phi : (h : ℝ) / (h.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) := by
    have hh_dvd : h ∣ m + m.totient := (dvd_mul_left h d).trans (hdh ▸ Nat.gcd_dvd_left _ _)
    have hsub : h.primeFactors ⊆ (m + m.totient).primeFactors := fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hh_dvd, by omega⟩
    calc (h : ℝ) / (h.totient : ℝ)
        ≤ 2 * ∏ p ∈ h.primeFactors, (1 + 1 / (p : ℝ)) := div_totient_le_two_mul_prod_one_add_inv hh_pos
      _ ≤ 2 * Real.exp (∑ p ∈ h.primeFactors, (1 : ℝ) / p) :=
          mul_le_mul_of_nonneg_left prod_one_add_inv_le_exp (by norm_num)
      _ ≤ 2 * Real.exp (∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)))
            (by norm_num)
      _ ≤ 2 * Real.exp (C0 : ℝ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h54) (by norm_num)
  exact ⟨hd_pos, hh_pos, hh_odd, hdh, fun p hp hpd ↦ prime_le_of_dvd_smoothPart hp hpd,
    hh_rough, h51, Nat.totient_pos.mpr (by omega), hh_phi⟩

/-- Helper: `∏_{p ∣ (m + φ(m))} (1 + 1/p) ≤ exp C₀` when `isGood54 x m`. -/
private lemma prod_one_add_inv_add_totient_le {x m : ℕ} (h54 : isGood54 x m) :
    ∏ p ∈ (m + m.totient).primeFactors, (1 + 1 / (p : ℝ)) ≤ Real.exp (C0 : ℝ) :=
  prod_one_add_inv_le_exp.trans (Real.exp_le_exp.mpr h54)

/-- Counting pairs `(p, p₁)` of primes with `p ∈ (x/(2m), x/m]`, `p₁ ∈ (x/(2m₁), x/m₁]`,
and `m*p + φ(m*p) = m₁*p₁ + φ(m₁*p₁)`. -/
private noncomputable def pairCount (x m m₁ : ℕ) : ℕ :=
  (((Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime) ×ˢ
   ((Finset.Ioc (x / (2 * m₁)) (x / m₁)).filter Nat.Prime)).filter
    (fun pp ↦ (m * pp.1 + (m * pp.1).totient) = (m₁ * pp.2 + (m₁ * pp.2).totient)) |>.card

/-- Define `M(m, m₁) = ∏_{log₂ x < p ≤ log x, p ∣ |φ(m) - φ(m₁)|} (1 + 1/p)`. -/
private noncomputable def Mfactor (x m m₁ : ℕ) : ℝ :=
  ∏ p ∈ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors.filter
    (fun (p : ℕ) ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.log (x : ℝ)),
    (1 + 1 / (p : ℝ))

private lemma Mfactor_ge_one (x m m₁ : ℕ) : 1 ≤ Mfactor x m m₁ :=
  prod_one_le_real _ fun (p : ℕ) _ ↦ by
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

/-- Upper bound `Mfactor x m m₁ ≤ e * log₂ x / log (yFn x)` for distinct `φ(m), φ(m₁)` and large `x`. -/
private lemma exists_Mfactor_trivial_le :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∀ m m₁ : ℕ, m ≤ x → m₁ ≤ x →
      m.totient ≠ m₁.totient →
      Mfactor x m m₁ ≤ Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) := by
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  let X₀ := max (max Xy (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp (max (2 * |B| + 2) 100)))⌉₊
  refine ⟨X₀, fun x hx m m₁ _ _ _ ↦ ?_⟩
  have hxy : Xy ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have ⟨hy16, hv_ge, hy_hi, _⟩ := hY x hxy
  have h1 : Real.exp (Real.exp (Real.exp (max (2 * |B| + 2) 100))) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have h2 : Real.exp (Real.exp (max (2 * |B| + 2) 100)) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have h3 : Real.exp (max (2 * |B| + 2) 100) ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have h4 : max (2 * |B| + 2) 100 ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log (Real.log (Real.log (x : ℝ)))
  have h4' : (100 : ℝ) ≤ v := (le_max_right _ _).trans h4
  have h4B : 2 * |B| + 2 ≤ v := (le_max_left _ _).trans h4
  have hu_ge_ev : Real.exp (max (2 * |B| + 2) 100) ≤ u := h3
  have hlogx_ge_eu : Real.exp (Real.exp (max (2 * |B| + 2) 100)) ≤ Real.log (x : ℝ) := h2
  have hmax100 : (100 : ℝ) ≤ max (2 * |B| + 2) 100 := le_max_right _ _
  have hu2 : (2 : ℝ) ≤ u := by
    have := Real.add_one_le_exp (max (2 * |B| + 2) 100)
    linarith [hmax100, hu_ge_ev]
  have hlogx2 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
    have := Real.add_one_le_exp (Real.exp (max (2 * |B| + 2) 100))
    have := Real.add_one_le_exp (max (2 * |B| + 2) 100)
    linarith [hmax100, hlogx_ge_eu]
  have hu_le_logx : u ≤ Real.log (x : ℝ) := by
    have hpos : (0 : ℝ) < Real.log (x : ℝ) := by linarith
    have := Real.add_one_le_exp u
    rw [Real.exp_log hpos] at this
    linarith
  have hsub : (((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors.filter
      (fun (p : ℕ) ↦ u < (p : ℝ) ∧ (p : ℝ) ≤ Real.log (x : ℝ))) ⊆
      Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊u⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hup, hpx⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpx, hpr⟩, fun hm' ↦ ?_⟩
    have hle := Nat.le_of_mem_primesLE hm'
    have : (p : ℝ) ≤ u := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
    linarith
  have hsum_m : (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊u⌋₊, (1 : ℝ) / p) ≤
      Real.log u - Real.log v + 1 := by
    have hsub_pr : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans
        (Nat.floor_mono hu_le_logx),
        Nat.prime_of_mem_primesLE hp⟩
    have hdiff : (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊u⌋₊, (1 : ℝ) / p) =
        (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊, (1 : ℝ) / p) -
        (∑ p ∈ Nat.primesLE ⌊u⌋₊, (1 : ℝ) / p) := by
      have h := Finset.sum_sdiff (f := fun p : ℕ ↦ (1 : ℝ) / p) hsub_pr; linarith
    rw [hdiff]
    have hm1 := (abs_le.mp (hB (Real.log (x : ℝ)) hlogx2)).2
    have hm2 := (abs_le.mp (hB u hu2)).1
    have hlu : Real.log (Real.log (x : ℝ)) = u := rfl
    have hlv : Real.log u = v := rfl
    have hv_le_u : v ≤ u := by
      have := Real.add_one_le_exp v; rw [Real.exp_log (by linarith : (0 : ℝ) < u)] at this; linarith
    have he1 : 12 / Real.log (Real.log (x : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith [h4', hv_le_u, hlu]
    have he2 : 12 / Real.log u ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith [h4', hlv]
    linarith [hlu, hlv, hm1, hm2, he1, he2]
  have hlogy_le_v : Real.log (yFn x : ℝ) ≤ v := by
    have : (yFn x : ℝ) ≤ u := hy_hi.trans (div_le_self (by linarith) (by linarith))
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < yFn x)) this
  have hlogy_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
  calc Mfactor x m m₁
      ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊u⌋₊, (1 : ℝ) / p) := by
        dsimp [Mfactor]
        exact prod_one_add_inv_le_exp.trans (Real.exp_le_exp.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)))
    _ ≤ Real.exp (Real.log u - Real.log v + 1) := Real.exp_le_exp.mpr hsum_m
    _ = Real.exp 1 * u / v := by
        rw [show Real.log u - Real.log v + 1 = 1 + (Real.log u - Real.log v) by ring,
          Real.exp_add, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
        ring
    _ ≤ Real.exp 1 * u / Real.log (yFn x : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogy_pos hlogy_le_v

set_option maxHeartbeats 2000000 in
/-- `I_{m, m₁}` bound (`[GIL24]`, eq. `(5.11)`–`(5.12)`). -/
private lemma exists_pairCount_le :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ x : ℕ, X₀ ≤ x → ∀ m m₁ : ℕ,
      m ∈ goodM x → m₁ ∈ goodM x →
      smoothPart m (yFn x) = smoothPart m₁ (yFn x) →
      m.totient ≠ m₁.totient →
      let d := smoothPart m (yFn x)
      let h := Nat.gcd (m + m.totient) (m₁ + m₁.totient) / d
      (pairCount x m m₁ : ℝ) ≤
        C * ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          ((h : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ))) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := exists_mertens_prod_div_sub_one_le
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  let C_I : ℝ := 256 * 2000000 * Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM)
  let X₀ := max (max Xy (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊
  refine ⟨C_I, X₀, by positivity, fun x hx m m₁ hm hm₁ hd_eq hphi_ne ↦ ?_⟩
  have hxy : Xy ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx120 : 2 ^ 120 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have ⟨hy16, hv_ge, hy_hi, hy_lo⟩ := hY x hxy
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hlogx_big : (100000 : ℝ) ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp (Real.exp (Real.exp 10000)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 : Real.exp (Real.exp 10000) ≤ Real.log (x : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h5k : (5001 : ℝ) ≤ Real.exp 5000 := by linarith [Real.add_one_le_exp (5000 : ℝ)]
    have h10k : (100000 : ℝ) ≤ Real.exp 10000 := by
      have : Real.exp 10000 = Real.exp 5000 * Real.exp 5000 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith [Real.add_one_le_exp (Real.exp 10000)]
  obtain ⟨_, _, _, _, _, _, _, hm3, hm_hi, _, _, _, _, h521, _, h523, _, h54⟩ := goodM_props hx120 hm
  obtain ⟨_, _, _, _, _, _, _, hm₁3, hm₁_hi, _, _, _, _, h521₁, _, h523₁, _, h54₁⟩ := goodM_props hx120 hm₁
  obtain ⟨hd_pos, hh_pos, hh_odd, hdh, _, _, _, _, _⟩ := h_def_props hx120 hy16 hm hm₁ hd_eq
  set d := smoothPart m (yFn x)
  set h := Nat.gcd (m + m.totient) (m₁ + m₁.totient) / d
  -- If `S_pairs` is empty, `pairCount x m m₁ = 0`.
  let S_pairs := (((Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime) ×ˢ
    ((Finset.Ioc (x / (2 * m₁)) (x / m₁)).filter Nat.Prime)).filter
      (fun pp ↦ (m * pp.1 + (m * pp.1).totient) = (m₁ * pp.2 + (m₁ * pp.2).totient))
  by_cases hempty : S_pairs = ∅
  · have hzero : pairCount x m m₁ = 0 := by dsimp [pairCount]; change S_pairs.card = 0; rw [hempty]; rfl
    rw [hzero, Nat.cast_zero]
    have := Mfactor_ge_one x m m₁
    have hly_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
    positivity
  obtain ⟨⟨pw, pw₂⟩, hpw_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hgt_m : ∀ (t p : ℕ), (t : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) →
      p ∈ (Finset.Ioc (x / (2 * t)) (x / t)).filter Nat.Prime → 2 * t < p := by
    intro t p ht hp
    have ht_pos : 0 < t := by
      by_contra h0; push Not at h0
      have ht0 : t = 0 := by omega
      subst ht0; simp at hp
    have hlo_p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h2t_r : ((2 * t : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by push_cast; linarith
    have hx_gap : 2 * (x : ℝ) ^ ((7 : ℝ) / 15) < (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 := by
      have hx15 : (100 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
      have heq_p : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) *
          (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have hpos7 : (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) := by positivity
      have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
      nlinarith [heq_p, hx15, hpos7, hge1]
    have hdiv_r : (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 ≤ ((x / (2 * t) : ℕ) : ℝ) := by
      have h1 : (x : ℝ) / ((2 * t : ℕ) : ℝ) - 1 ≤ ((x / (2 * t) : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have := Nat.div_add_mod x (2 * t); have := Nat.mod_lt x (by omega : 0 < 2 * t)
        exact_mod_cast (by nlinarith : x ≤ (x / (2 * t) + 1) * (2 * t))
      exact (sub_le_sub_right (div_le_div_of_nonneg_left hx_pos.le (by positivity) h2t_r) 1).trans h1
    exact_mod_cast (by linarith [show ((x / (2 * t) : ℕ) : ℝ) < (p : ℝ) by exact_mod_cast hlo_p] :
      ((2 * t : ℕ) : ℝ) < (p : ℝ))
  have hlin_from_pair : ∀ (p p₂ : ℕ),
      (p, p₂) ∈ S_pairs →
      ((m + m.totient : ℕ) : ℤ) * (p : ℤ) - ((m₁ + m₁.totient : ℕ) : ℤ) * (p₂ : ℤ) =
        (m.totient : ℤ) - (m₁.totient : ℤ) := by
    intro p p₂ hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, heq⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have hp1_pr := (Finset.mem_filter.mp hp1).2
    have hp2_pr := (Finset.mem_filter.mp hp2).2
    have h1 := hgt_m m p hm_hi hp1
    have h2 := hgt_m m₁ p₂ hm₁_hi hp2
    have htot1 : (m * p).totient = m.totient * (p - 1) := by
      rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp1_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp1_pr]
    have htot2 : (m₁ * p₂).totient = m₁.totient * (p₂ - 1) := by
      rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp2_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp2_pr]
    have hz : ((m * p + m.totient * (p - 1) : ℕ) : ℤ) =
        ((m₁ * p₂ + m₁.totient * (p₂ - 1) : ℕ) : ℤ) := by
      rw [← htot1, ← htot2]; exact_mod_cast heq
    push_cast [hp1_pr.pos, hp2_pr.pos] at hz ⊢; linarith
  have hdiv_c : (d * h) ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs := by
    have hlin_z := hlin_from_pair pw pw₂ hpw_mem
    have hd1 : ((d * h : ℕ) : ℤ) ∣ ((m + m.totient : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hdh ▸ Nat.gcd_dvd_left _ _)
    have hd2 : ((d * h : ℕ) : ℤ) ∣ ((m₁ + m₁.totient : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hdh ▸ Nat.gcd_dvd_right _ _)
    have hdc : ((d * h : ℕ) : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) :=
      hlin_z ▸ dvd_sub (hd1.mul_right _) (hd2.mul_right _)
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdc
  -- Main case: `d * h ∣ |φ(m) - φ(m₁)|`. Apply `linear_prime_pair_count_le`!
  let a := (m + m.totient) / (d * h)
  let b := (m₁ + m₁.totient) / (d * h)
  let c : ℤ := ((m.totient : ℤ) - (m₁.totient : ℤ)) / ((d * h : ℕ) : ℤ)
  have ha_eq : d * h * a = m + m.totient := Nat.mul_div_cancel' (hdh ▸ Nat.gcd_dvd_left _ _)
  have hb_eq : d * h * b = m₁ + m₁.totient := Nat.mul_div_cancel' (hdh ▸ Nat.gcd_dvd_right _ _)
  have hc_dvd : ((d * h : ℕ) : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hdiv_c
  have hc_eq : ((d * h : ℕ) : ℤ) * c = (m.totient : ℤ) - (m₁.totient : ℤ) := Int.mul_ediv_cancel' hc_dvd
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha_eq; omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb_eq; omega
  have hab_cop : a.Coprime b := by
    rw [show a = (m + m.totient) / Nat.gcd (m + m.totient) (m₁ + m₁.totient) by rw [← hdh],
      show b = (m₁ + m₁.totient) / Nat.gcd (m + m.totient) (m₁ + m₁.totient) by rw [← hdh]]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hc_eq; exact hphi_ne (by omega)
  have h2M : 2 ∣ a * b * c.natAbs := by
    have h2c : 2 ∣ c.natAbs := by
      by_cases h2m : 2 ∣ m
      · have he1 : 1 ≤ m.factorization 2 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, by omega⟩))
        let e := m.factorization 2
        have h2e_le : 2 ^ e ≤ yFn x := by
          by_contra hgt; push Not at hgt
          exact h523 2 e Nat.prime_two (by omega) hgt (Nat.ordProj_dvd m 2)
        have h2d_eq : d.factorization 2 = e := by
          have : m.factorization 2 = d.factorization 2 := by
            have hsm : d.factorization 2 = (smoothPart m (yFn x)).factorization 2 := rfl
            rw [hsm]; dsimp [smoothPart]
            rw [Nat.factorization_prod (fun p hp ↦ (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne')]
            rw [show ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ x ∈ s, f x) 2 = ∑ x ∈ s, f x 2 from fun s f ↦ by simp]
            rw [Finset.sum_eq_single 2]
            · simp [Nat.Prime.factorization_pow Nat.prime_two]
            · intro p hp hne; simp [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1), hne]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, by omega⟩, by omega⟩) hnot
          exact this.symm
        have h2m1_eq : m₁.factorization 2 = e := by
          have hd_sm₁ : (smoothPart m₁ (yFn x)).factorization 2 = e := by rw [← hd_eq]; exact h2d_eq
          by_cases h2m₁ : 2 ∣ m₁
          · rw [← hd_sm₁]; dsimp [smoothPart]
            rw [Nat.factorization_prod (fun p hp ↦ (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne')]
            rw [show ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ x ∈ s, f x) 2 = ∑ x ∈ s, f x 2 from fun s f ↦ by simp]
            rw [Finset.sum_eq_single 2]
            · simp [Nat.Prime.factorization_pow Nat.prime_two]
            · intro p hp hne; simp [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1), hne]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m₁, by omega⟩, by omega⟩) hnot
          · have hnd : ¬ 2 ∣ smoothPart m₁ (yFn x) := fun h ↦ h2m₁ (h.trans (smoothPart_dvd m₁ (yFn x)))
            have := Nat.factorization_eq_zero_of_not_dvd hnd
            omega
        have hphi1 : 2 ^ (2 * e) ∣ m.totient := h521 2 e Nat.prime_two he1 h2e_le
        have hphi2 : 2 ^ (2 * e) ∣ m₁.totient := h521₁ 2 e Nat.prime_two he1 h2e_le
        have h2diff : ((2 : ℤ) ^ (e + 1)) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) :=
          dvd_sub (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (Int.natCast_dvd_natCast.mpr hphi1))
            (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (Int.natCast_dvd_natCast.mpr hphi2))
        have h2_dh : (d * h).factorization 2 = e := by
          have h2nh : ¬ 2 ∣ h := fun hd ↦ by
            have := Nat.odd_iff.mp hh_odd; have := Nat.dvd_iff_mod_eq_zero.mp hd; omega
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, h2d_eq,
            Nat.factorization_eq_zero_of_not_dvd h2nh, add_zero]
        have h2_prod : 2 ^ (e + 1) ∣ (d * h) * c.natAbs := by
          have h1 : (((d * h : ℕ) : ℤ) * c).natAbs = (d * h) * c.natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [← h1, hc_eq]
          simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h2diff
        have hcn : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc_ne
        have hdh_ne : d * h ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        have hv := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.mul_ne_zero hdh_ne hcn)).mp h2_prod
        rw [Nat.factorization_mul hdh_ne hcn, Finsupp.add_apply, h2_dh] at hv
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hcn (k := 1)).mpr (by omega)
      · have h2d : ¬ 2 ∣ d := fun h ↦ h2m (h.trans (smoothPart_dvd m (yFn x)))
        have h2_dh : ¬ 2 ∣ d * h := fun h ↦ by
          rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
          · exact h2d h1
          · have := Nat.odd_iff.mp hh_odd; omega
        have he1 : 2 ∣ m.totient := (Nat.totient_even (by omega : 2 < m)).two_dvd
        have he2 : 2 ∣ m₁.totient := (Nat.totient_even (by omega : 2 < m₁)).two_dvd
        have h2_prod : 2 ∣ (d * h) * c.natAbs := by
          rw [← Int.natAbs_natCast (d * h), ← Int.natAbs_mul, hc_eq]
          exact Int.natAbs_dvd_natAbs.mpr (dvd_sub (Int.natCast_dvd_natCast.mpr he1) (Int.natCast_dvd_natCast.mpr he2))
        exact (Nat.prime_two.dvd_mul.mp h2_prod).resolve_left h2_dh
    exact h2c.trans (dvd_mul_left _ _)
  let Q := ⌊(x : ℝ) ^ ((1 : ℝ) / 40)⌋₊
  let lo := x / (2 * m)
  let hi := x / m
  have hdiv_ge : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) →
      (x : ℝ) ^ ((8 : ℝ) / 15) / 4 ≤ ((x / (2 * t) : ℕ) : ℝ) := by
    intro t ht_pos ht_hi
    have h2t_r : ((2 * t : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by push_cast; linarith
    have h1 : (x : ℝ) / ((2 * t : ℕ) : ℝ) - 1 ≤ ((x / (2 * t) : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have hdm := Nat.div_add_mod x (2 * t)
      have hml := Nat.mod_lt x (by omega : 0 < 2 * t)
      exact_mod_cast (by nlinarith : x ≤ (x / (2 * t) + 1) * (2 * t))
    have h2 : (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) = (x : ℝ) ^ ((8 : ℝ) / 15) / 2 := by
      have hxsplit : (x : ℝ) = (x : ℝ) ^ ((8 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hp_ne : ((x : ℝ) ^ ((7 : ℝ) / 15)) ≠ 0 := by positivity
      calc (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15))
          = ((x : ℝ) ^ ((8 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) := by
            rw [← hxsplit]
        _ = (x : ℝ) ^ ((8 : ℝ) / 15) / 2 := by field_simp [hp_ne]
    have hx8 : (4 : ℝ) ≤ (x : ℝ) ^ ((8 : ℝ) / 15) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith [Real.add_one_le_exp ((8 : ℝ) / 15 * Real.log (x : ℝ))]
    linarith [div_le_div_of_nonneg_left hx_pos.le (by positivity) h2t_r]
  have hlo_gt_x : (x : ℝ) ^ ((8 : ℝ) / 15) / 4 ≤ (lo : ℝ) := hdiv_ge m (by omega) hm_hi
  have hlo1_gt_x : (x : ℝ) ^ ((8 : ℝ) / 15) / 4 ≤ ((x / (2 * m₁) : ℕ) : ℝ) := hdiv_ge m₁ (by omega) hm₁_hi
  have hQ4 : 4 ≤ Q := by
    have : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith [Real.add_one_le_exp ((1 : ℝ) / 40 * Real.log (x : ℝ))]
    exact Nat.le_floor this
  have hx_gap_Q : (x : ℝ) ^ ((1 : ℝ) / 40) < (x : ℝ) ^ ((8 : ℝ) / 15) / 4 := by
    have h1 : (4 : ℝ) < (x : ℝ) ^ ((61 : ℝ) / 120) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith [Real.add_one_le_exp ((61 : ℝ) / 120 * Real.log (x : ℝ))]
    have h2 : (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) ^ ((1 : ℝ) / 40) * (x : ℝ) ^ ((61 : ℝ) / 120) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h3 : 4 * (x : ℝ) ^ ((1 : ℝ) / 40) < (x : ℝ) ^ ((1 : ℝ) / 40) * (x : ℝ) ^ ((61 : ℝ) / 120) := by
      calc 4 * (x : ℝ) ^ ((1 : ℝ) / 40) = (x : ℝ) ^ ((1 : ℝ) / 40) * 4 := by ring
        _ < (x : ℝ) ^ ((1 : ℝ) / 40) * (x : ℝ) ^ ((61 : ℝ) / 120) :=
            mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hx_pos _)
    rw [h2]; linarith only [h3]
  have hQ_lt_lo : Q < lo := by
    have : (Q : ℝ) < (lo : ℝ) := lt_of_le_of_lt (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le) (hx_gap_Q.trans_le hlo_gt_x)
    exact_mod_cast this
  have hQ_lt_lo1 : Q < x / (2 * m₁) := by
    have : (Q : ℝ) < ((x / (2 * m₁) : ℕ) : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le) (hx_gap_Q.trans_le hlo1_gt_x)
    exact_mod_cast this
  have hlohi : lo ≤ hi := Nat.div_le_div_left (Nat.le_mul_of_pos_left m (by decide)) (Nat.pos_of_ne_zero (by omega))
  have hcard_le_S : pairCount x m m₁ ≤
      ((Finset.Ioc lo hi).filter (fun p₁ : ℕ ↦ p₁.Prime ∧
        ∃ p₂ : ℕ, Q < p₂ ∧ p₂.Prime ∧ (a : ℤ) * p₁ - (b : ℤ) * p₂ = c)).card := by
    let S_pairs := (((Finset.Ioc lo hi).filter Nat.Prime) ×ˢ
      ((Finset.Ioc (x / (2 * m₁)) (x / m₁)).filter Nat.Prime)).filter
        (fun pp ↦ (m * pp.1 + (m * pp.1).totient) = (m₁ * pp.2 + (m₁ * pp.2).totient))
    let S_p := (Finset.Ioc lo hi).filter (fun p₁ : ℕ ↦ p₁.Prime ∧
      ∃ p₂ : ℕ, Q < p₂ ∧ p₂.Prime ∧ (a : ℤ) * p₁ - (b : ℤ) * p₂ = c)
    have hmap : S_pairs.image Prod.fst ⊆ S_p := by
      intro p₁ hp₁
      obtain ⟨⟨p, p₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hp₁
      rcases Finset.mem_filter.mp hmem with ⟨hprod, heq⟩
      rcases Finset.mem_product.mp hprod with ⟨hpI, hp2I⟩
      have hp_pr := (Finset.mem_filter.mp hpI).2
      have hp2_pr := (Finset.mem_filter.mp hp2I).2
      have hp_gt_m : m < p := by
        have hlo_p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpI).1).1
        have hmx : (m : ℝ) < (x : ℝ) ^ ((8 : ℝ) / 15) / 4 := by
          have hx15 : (4 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
          have : (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith [hm_hi, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) by positivity]
        exact_mod_cast (by linarith [show (lo : ℝ) < (p : ℝ) by exact_mod_cast hlo_p] : (m : ℝ) < p)
      have hp2_gt_m₁ : m₁ < p₂ := by
        have hlo_p2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2I).1).1
        have hmx : (m₁ : ℝ) < (x : ℝ) ^ ((8 : ℝ) / 15) / 4 := by
          have hx15 : (4 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
          have : (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith [hm₁_hi, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) by positivity]
        exact_mod_cast (by linarith [show ((x / (2 * m₁) : ℕ) : ℝ) < (p₂ : ℝ) by exact_mod_cast hlo_p2] : (m₁ : ℝ) < p₂)
      have htot1 : (m * p).totient = m.totient * (p - 1) := by
        rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr
          fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega).symm), Nat.totient_prime hp_pr]
      have htot2 : (m₁ * p₂).totient = m₁.totient * (p₂ - 1) := by
        rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp2_pr).mpr
          fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega).symm), Nat.totient_prime hp2_pr]
      have hlin_z : ((m + m.totient : ℕ) : ℤ) * (p : ℤ) -
          ((m₁ + m₁.totient : ℕ) : ℤ) * (p₂ : ℤ) = (m.totient : ℤ) - (m₁.totient : ℤ) := by
        have hz : ((m * p + m.totient * (p - 1) : ℕ) : ℤ) =
            ((m₁ * p₂ + m₁.totient * (p₂ - 1) : ℕ) : ℤ) := by
          rw [← htot1, ← htot2]; exact_mod_cast heq
        push_cast [hp_pr.pos, hp2_pr.pos] at hz ⊢; linarith
      have hlin_div : (a : ℤ) * p - (b : ℤ) * p₂ = c := by
        have hmul : ((d * h : ℕ) : ℤ) * ((a : ℤ) * p - (b : ℤ) * p₂) = ((d * h : ℕ) : ℤ) * c := by
          rw [hc_eq, ← hlin_z]
          have ha' : ((d * h : ℕ) : ℤ) * (a : ℤ) = ((m + m.totient : ℕ) : ℤ) := by exact_mod_cast ha_eq
          have hb' : ((d * h : ℕ) : ℤ) * (b : ℤ) = ((m₁ + m₁.totient : ℕ) : ℤ) := by exact_mod_cast hb_eq
          linear_combination p * ha' - p₂ * hb'
        exact mul_left_cancel₀ (by exact_mod_cast Nat.mul_ne_zero (by omega : d ≠ 0) (by omega : h ≠ 0)) hmul
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpI).1, hp_pr,
        p₂, hQ_lt_lo1.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2I).1).1, hp2_pr, hlin_div⟩
    have hinj : Set.InjOn Prod.fst (S_pairs : Set (ℕ × ℕ)) := by
      intro p₁ h₁ p₂ h₂ heq_fst
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      have hp1_mem := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).2
      have hp2_mem := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).2
      have hpr1 := (Finset.mem_filter.mp hp1_mem).2
      have hpr2 := (Finset.mem_filter.mp hp2_mem).2
      have hp1_gt := hgt_m m₁ p₁.2 hm₁_hi hp1_mem
      have hp2_gt := hgt_m m₁ p₂.2 hm₁_hi hp2_mem
      have htot1 : (m₁ * p₁.2).totient = m₁.totient * (p₁.2 - 1) := by
        rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hpr1).mpr
          fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm),
          Nat.totient_prime hpr1]
      have htot2 : (m₁ * p₂.2).totient = m₁.totient * (p₂.2 - 1) := by
        rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hpr2).mpr
          fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm),
          Nat.totient_prime hpr2]
      have heq_rhs : (m₁ * p₁.2 + (m₁ * p₁.2).totient) = (m₁ * p₂.2 + (m₁ * p₂.2).totient) := by
        rw [← h1, heq_fst, h2]
      have hz : ((m₁ + m₁.totient : ℕ) : ℤ) * (p₁.2 : ℤ) = ((m₁ + m₁.totient : ℕ) : ℤ) * (p₂.2 : ℤ) := by
        have : ((m₁ * p₁.2 + m₁.totient * (p₁.2 - 1) : ℕ) : ℤ) =
            ((m₁ * p₂.2 + m₁.totient * (p₂.2 - 1) : ℕ) : ℤ) := by
          rw [← htot1, ← htot2]; exact_mod_cast heq_rhs
        push_cast [hpr1.pos, hpr2.pos] at this ⊢; linarith
      have hsnd : p₁.2 = p₂.2 := by
        exact_mod_cast mul_left_cancel₀ (by exact_mod_cast (by omega : m₁ + m₁.totient ≠ 0)) hz
      exact Prod.ext heq_fst hsnd
    exact (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hmap)
  have habc_cop : (a * b).Coprime c.natAbs := by
    have hlin_w : (a : ℤ) * pw - (b : ℤ) * pw₂ = c := by
      have hmul : ((d * h : ℕ) : ℤ) * ((a : ℤ) * pw - (b : ℤ) * pw₂) = ((d * h : ℕ) : ℤ) * c := by
        rw [hc_eq, ← hlin_from_pair pw pw₂ hpw_mem]
        have ha' : ((d * h : ℕ) : ℤ) * (a : ℤ) = ((m + m.totient : ℕ) : ℤ) := by exact_mod_cast ha_eq
        have hb' : ((d * h : ℕ) : ℤ) * (b : ℤ) = ((m₁ + m₁.totient : ℕ) : ℤ) := by exact_mod_cast hb_eq
        linear_combination pw * ha' - pw₂ * hb'
      exact mul_left_cancel₀ (by exact_mod_cast Nat.mul_ne_zero (by omega : d ≠ 0) (by omega : h ≠ 0)) hmul
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpw_mem).1 with ⟨hpw1, hpw2⟩
    have hpw1_pr := (Finset.mem_filter.mp hpw1).2
    have hpw2_pr := (Finset.mem_filter.mp hpw2).2
    have hpw1_gt := hgt_m m pw hm_hi hpw1
    have hpw2_gt := hgt_m m₁ pw₂ hm₁_hi hpw2
    have ha_le : a ≤ 2 * m := by
      have : a ≤ m + m.totient := Nat.le_of_dvd (by omega) ⟨d * h, by linarith [ha_eq]⟩
      have := Nat.totient_le m; omega
    have hb_le : b ≤ 2 * m₁ := by
      have : b ≤ m₁ + m₁.totient := Nat.le_of_dvd (by omega) ⟨d * h, by linarith [hb_eq]⟩
      have := Nat.totient_le m₁; omega
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓab hℓc ↦ ?_
    have hℓcz : (ℓ : ℤ) ∣ c := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓc)
    rcases hℓ.dvd_mul.mp hℓab with hℓa | hℓb
    · have hℓbp : ℓ ∣ b * pw₂ := by
        have hz : (ℓ : ℤ) ∣ (b : ℤ) * pw₂ := by
          have : (b : ℤ) * pw₂ = (a : ℤ) * pw - c := by linarith
          rw [this]; exact dvd_sub ((Int.natCast_dvd_natCast.mpr hℓa).mul_right _) hℓcz
        exact Int.natCast_dvd_natCast.mp hz
      have hℓp2 : ℓ ∣ pw₂ := ((hℓ.dvd_mul.mp hℓbp).resolve_left fun hℓb' ↦
        hℓ.not_isUnit (isUnit_of_dvd_one (hab_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓa hℓb')))
      have hℓ_eq : ℓ = pw₂ := (Nat.prime_dvd_prime_iff_eq hℓ hpw2_pr).mp hℓp2
      have := Nat.le_of_dvd ha_pos hℓa
      -- Wait: `a ≤ 2 * m` might exceed `pw₂` if `m > m₁`!
      -- Instead note `ℓ ∣ m + φ(m)` AND `pw₂ > x^{8/15}/4 > 2 * x^{7/15} ≥ 2 * m`!
      have hpw2_big : 2 * m < pw₂ := by
        have hlo2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpw2).1).1
        have h2m1_r : ((2 * m₁ : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by push_cast; linarith
        have hx_gap : 2 * (x : ℝ) ^ ((7 : ℝ) / 15) < (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 := by
          have hx15 : (100 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
          have heq_p : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) *
              (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
          have hpos7 : (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) := by positivity
          have hge1_7 : (1 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
          have hbd1 : (2 * (x : ℝ) ^ ((7 : ℝ) / 15) + 1) * (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) ≤
              6 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) := by nlinarith only [hge1_7, hpos7]
          have hbd2 : 6 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) <
              100 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) := by nlinarith only [hpos7]
          have hbd3 : 100 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) ≤ (x : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hx15 (mul_nonneg hpos7.le hpos7.le)
            linarith only [heq_p, hmul]
          linarith only [hbd1, hbd2, hbd3]
        have hdiv_r : (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 ≤ ((x / (2 * m₁) : ℕ) : ℝ) := by
          have h1 : (x : ℝ) / ((2 * m₁ : ℕ) : ℝ) - 1 ≤ ((x / (2 * m₁) : ℕ) : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            have := Nat.div_add_mod x (2 * m₁); have := Nat.mod_lt x (by omega : 0 < 2 * m₁)
            exact_mod_cast (by nlinarith : x ≤ (x / (2 * m₁) + 1) * (2 * m₁))
          exact (sub_le_sub_right (div_le_div_of_nonneg_left hx_pos.le (by positivity) h2m1_r) 1).trans h1
        exact_mod_cast (by linarith [show ((2 * m : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) by push_cast; linarith,
          show ((x / (2 * m₁) : ℕ) : ℝ) < (pw₂ : ℝ) by exact_mod_cast hlo2] : ((2 * m : ℕ) : ℝ) < pw₂)
      omega
    · have hℓap : ℓ ∣ a * pw := by
        have hz : (ℓ : ℤ) ∣ (a : ℤ) * pw := by
          have : (a : ℤ) * pw = (b : ℤ) * pw₂ + c := by linarith
          rw [this]; exact dvd_add ((Int.natCast_dvd_natCast.mpr hℓb).mul_right _) hℓcz
        exact Int.natCast_dvd_natCast.mp hz
      have hℓp1 : ℓ ∣ pw := ((hℓ.dvd_mul.mp hℓap).resolve_left fun hℓa' ↦
        hℓ.not_isUnit (isUnit_of_dvd_one (hab_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓa' hℓb)))
      have hℓ_eq : ℓ = pw := (Nat.prime_dvd_prime_iff_eq hℓ hpw1_pr).mp hℓp1
      have := Nat.le_of_dvd hb_pos hℓb
      have hpw1_big : 2 * m₁ < pw := by
        have hlo1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpw1).1).1
        have h2m_r : ((2 * m : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by push_cast; linarith
        have hx_gap : 2 * (x : ℝ) ^ ((7 : ℝ) / 15) < (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 := by
          have hx15 : (100 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
          have heq_p : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) *
              (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
          have hpos7 : (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) := by positivity
          have hge1_7 : (1 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
          have hbd1 : (2 * (x : ℝ) ^ ((7 : ℝ) / 15) + 1) * (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) ≤
              6 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) := by nlinarith only [hge1_7, hpos7]
          have hbd2 : 6 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) <
              100 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) := by nlinarith only [hpos7]
          have hbd3 : 100 * ((x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15)) ≤ (x : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hx15 (mul_nonneg hpos7.le hpos7.le)
            linarith only [heq_p, hmul]
          linarith only [hbd1, hbd2, hbd3]
        have hdiv_r : (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 ≤ ((x / (2 * m) : ℕ) : ℝ) := by
          have h1 : (x : ℝ) / ((2 * m : ℕ) : ℝ) - 1 ≤ ((x / (2 * m) : ℕ) : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            have := Nat.div_add_mod x (2 * m); have := Nat.mod_lt x (by omega : 0 < 2 * m)
            exact_mod_cast (by nlinarith : x ≤ (x / (2 * m) + 1) * (2 * m))
          exact (sub_le_sub_right (div_le_div_of_nonneg_left hx_pos.le (by positivity) h2m_r) 1).trans h1
        exact_mod_cast (by linarith [show ((2 * m₁ : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) by push_cast; linarith,
          show ((x / (2 * m) : ℕ) : ℝ) < (pw : ℝ) by exact_mod_cast hlo1] : ((2 * m₁ : ℕ) : ℝ) < pw)
      omega
  have hLS := linear_prime_pair_count_le ha_pos hb_pos hab_cop hc_ne habc_cop
    h2M hQ4 hQ_lt_lo hlohi
  -- Bound the main factor and Euler product cleanly
  have hlogQ_ge : Real.log (x : ℝ) / 80 ≤ Real.log (Q : ℝ) := by
    have hQ_ge : (x : ℝ) ^ ((1 : ℝ) / 40) / 2 ≤ (Q : ℝ) := by
      have hf := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 40))
      have hx40 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith [Real.add_one_le_exp ((1 : ℝ) / 40 * Real.log (x : ℝ))]
      linarith
    have hl := Real.log_le_log (by positivity) hQ_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
    linarith only [hl, Real.log_two_lt_d9, hlogx_big]
  have hnum_le : (Q : ℝ) ^ 2 + Real.pi * (((hi - lo : ℕ) : ℝ) / (b : ℝ) + 2) ≤
      12 * ((x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ))) := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 20) := by
      have h1 : (Q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40) := Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le
      calc (Q : ℝ) ^ 2 ≤ ((x : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (x : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / 40)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
    have hmain_ge : (x : ℝ) ^ ((1 : ℝ) / 15) ≤ (x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)) := by
      have hdh1 : (1 : ℝ) ≤ (d : ℝ) * (h : ℝ) := by exact_mod_cast (Nat.mul_pos hd_pos hh_pos)
      have hmm : (m : ℝ) * (m₁ : ℝ) ≤ (x : ℝ) ^ ((14 : ℝ) / 15) := by
        calc (m : ℝ) * (m₁ : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) :=
              mul_le_mul hm_hi hm₁_hi (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx_pos _).le
          _ = (x : ℝ) ^ ((14 : ℝ) / 15) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hx_eq : (x : ℝ) = (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((14 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hpos_mm : (0 : ℝ) < (m : ℝ) * (m₁ : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      rw [le_div_iff₀ hpos_mm]
      have h15_pos : (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) := Real.rpow_pos_of_pos hx_pos _
      calc (x : ℝ) ^ ((1 : ℝ) / 15) * ((m : ℝ) * (m₁ : ℝ))
          ≤ (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((14 : ℝ) / 15) := mul_le_mul_of_nonneg_left hmm h15_pos.le
        _ = (x : ℝ) := hx_eq.symm
        _ = (x : ℝ) * 1 := (mul_one _).symm
        _ ≤ (x : ℝ) * ((d : ℝ) * (h : ℝ)) := mul_le_mul_of_nonneg_left hdh1 hx_pos.le
        _ = (x : ℝ) * (d : ℝ) * (h : ℝ) := by ring
    have hhi_lo : ((hi - lo : ℕ) : ℝ) / (b : ℝ) ≤ (x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)) := by
      have hhi_r : ((hi - lo : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) := by
        calc ((hi - lo : ℕ) : ℝ) ≤ (hi : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ ≤ (x : ℝ) / (m : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self x m
      have hb_ge : (m₁ : ℝ) / ((d * h : ℕ) : ℝ) ≤ (b : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : m₁ ≤ b * (d * h) := by linarith [hb_eq]
        exact_mod_cast this
      calc ((hi - lo : ℕ) : ℝ) / (b : ℝ)
          ≤ ((x : ℝ) / (m : ℝ)) / ((m₁ : ℝ) / ((d * h : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) hhi_r (by positivity) hb_ge
        _ = (x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)) := by push_cast; field_simp
    have hQ2_le : (x : ℝ) ^ ((1 : ℝ) / 20) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    have h1_le : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    have hnn_hl : 0 ≤ ((hi - lo : ℕ) : ℝ) / (b : ℝ) := by positivity
    nlinarith [Real.pi_lt_d2, hQ2, hQ2_le, hmain_ge, hhi_lo, h1_le, hnn_hl]
  have hprod_bound : (∏ p ∈ (a * b * c.natAbs).primeFactors, (1 + 1 / (p : ℝ))) ≤
      Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁ := by
    have ha_dvd : a ∣ m + m.totient := ⟨d * h, by linarith [ha_eq]⟩
    have hb_dvd : b ∣ m₁ + m₁.totient := ⟨d * h, by linarith [hb_eq]⟩
    have hc_dvd_n : c.natAbs ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs :=
      ⟨d * h, by rw [← Int.natAbs_natCast (d * h), ← Int.natAbs_mul, mul_comm c, hc_eq]⟩
    have hpf_sub : (a * b * c.natAbs).primeFactors ⊆
        (m + m.totient).primeFactors ∪ (m₁ + m₁.totient).primeFactors ∪
          ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hpd with hab_d | hc_d
      · rcases hpr.dvd_mul.mp hab_d with ha_d | hb_d
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr ⟨hpr, ha_d.trans ha_dvd, by omega⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hpr, hb_d.trans hb_dvd, by omega⟩))
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hc_d.trans hc_dvd_n,
          Int.natAbs_ne_zero.mpr (by omega)⟩)
    have hc_split : ∏ p ∈ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors, (1 + 1 / (p : ℝ)) ≤
        (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁ * Real.exp 1 := by
      set S_c := ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors
      let S1 := S_c.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ Real.log (Real.log (x : ℝ)))
      let S2 := S_c.filter (fun (p : ℕ) ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.log (x : ℝ))
      let S3 := S_c.filter (fun (p : ℕ) ↦ Real.log (x : ℝ) < (p : ℝ))
      have hcov : S_c ⊆ S1 ∪ S2 ∪ S3 := fun p hp ↦ by
        by_cases h1 : (p : ℝ) ≤ Real.log (Real.log (x : ℝ))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
        · by_cases h2 : (p : ℝ) ≤ Real.log (x : ℝ)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by linarith, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by linarith⟩)
      have hp1 : ∏ p ∈ S1, (1 + 1 / (p : ℝ)) ≤ 2 * CM * Real.log (yFn x : ℝ) := by
        have hsub1 : S1 ⊆ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊ := fun p hp ↦
          Nat.mem_primesLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hp).2,
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
        have hlog2_eq : Real.log (Real.log (x : ℝ)) = Real.exp (Real.log (Real.log (Real.log (x : ℝ)))) :=
          (Real.exp_log (Real.log_pos (by linarith only [hlogx_big]))).symm
        have hlog2_ge10k : (10001 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
          linarith only [hv_ge, hlog2_eq, Real.add_one_le_exp (Real.log (Real.log (Real.log (x : ℝ))))]
        have hfl2 : 2 ≤ ⌊Real.log (Real.log (x : ℝ))⌋₊ :=
          Nat.le_floor (by norm_num; linarith only [hlog2_ge10k])
        have hlog_cmp : Real.log (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) ≤ 2 * Real.log (yFn x : ℝ) := by
          have hv := hv_ge
          have h1 : (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
            Nat.floor_le (by linarith only [hlog2_ge10k])
          have h2 : Real.log (Real.log (x : ℝ)) ≤ (200 * Real.log (Real.log (Real.log (x : ℝ)))) * (yFn x : ℝ) := by
            have hd := (div_le_iff₀ (by linarith only [hv] : (0 : ℝ) < 200 * Real.log (Real.log (Real.log (x : ℝ))))).mp hy_lo
            linarith only [hd]
          have h3 : 200 * Real.log (Real.log (Real.log (x : ℝ))) ≤ (yFn x : ℝ) := by
            set v := Real.log (Real.log (Real.log (x : ℝ)))
            have hpow : (v / 4 + 1) ^ 4 ≤ Real.exp v := by
              have h := pow_le_pow_left₀ (by linarith only [hv]) (Real.add_one_le_exp (v / 4)) 4
              rwa [← Real.exp_nat_mul, show (4 : ℕ) * (v / 4) = v by ring] at h
            have h40 : 40000 * v ^ 2 ≤ (v / 4) ^ 4 := by
              have : (1000 : ℝ) ^ 2 ≤ (v / 4) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hv]) 2
              have : (40000 : ℝ) * 16 ≤ (v / 4) ^ 2 := by linarith only [this]
              calc 40000 * v ^ 2 = (40000 * 16) * (v / 4) ^ 2 := by ring
                _ ≤ (v / 4) ^ 2 * (v / 4) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
                _ = (v / 4) ^ 4 := by ring
            have hle : (200 * v) * (200 * v) ≤ Real.exp v := by
              have := pow_le_pow_left₀ (by linarith only [hv]) (by linarith only [hv] : v / 4 ≤ v / 4 + 1) 4
              linarith only [h40, this, hpow]
            rw [← hlog2_eq] at hle
            exact ((le_div_iff₀ (by linarith only [hv] : (0 : ℝ) < 200 * v)).mpr hle).trans hy_lo
          have hl := Real.log_le_log (by positivity) (h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))))
          rw [← sq, Real.log_pow] at hl; push_cast at hl; exact hl
        calc ∏ p ∈ S1, (1 + 1 / (p : ℝ))
            ≤ ∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊, (1 + 1 / (p : ℝ)) :=
              prod_le_prod_subset_one_le_real hsub1 fun p _ ↦ by
                linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
          _ ≤ ∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊, (p : ℝ) / ((p : ℝ) - 1) :=
              prod_le_prod_real_e _ (fun _ _ ↦ by positivity) fun p hp ↦ by
                have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
                rw [show 1 + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) by field_simp,
                  div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          _ ≤ CM * Real.log (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) := hCM _ hfl2
          _ ≤ 2 * CM * Real.log (yFn x : ℝ) := by nlinarith [hCM_pos, hlog_cmp]
      have hp3 : ∏ p ∈ S3, (1 + 1 / (p : ℝ)) ≤ Real.exp 1 := by
        have hcard_le : (S3.card : ℝ) * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
          have hprod_le : (Real.log (x : ℝ)) ^ S3.card ≤ (x : ℝ) := by
            have h1 : (Real.log (x : ℝ)) ^ S3.card ≤ ∏ p ∈ S3, (p : ℝ) := by
              rw [← Finset.prod_const]
              exact prod_le_prod_real_e _ (fun _ _ ↦ by linarith) fun p hp ↦ (Finset.mem_filter.mp hp).2.le
            have h2 : (∏ p ∈ S3, p) ≤ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs := by
              refine Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hphi_ne))) ?_
              have hd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs) →
                  (∏ p ∈ s, p) ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs := by
                intro s hs; induction s using Finset.induction_on with
                | empty => simp
                | @insert q t hq ih =>
                  rw [Finset.prod_insert hq]
                  have ⟨hq_pr, hq_d⟩ := hs q (Finset.mem_insert_self q t)
                  have hcop : q.Coprime (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp ↦
                    (Nat.coprime_primes hq_pr (hs p (Finset.mem_insert_of_mem hp)).1).mpr
                      (fun h ↦ hq (h ▸ hp))
                  exact hcop.mul_dvd_of_dvd_of_dvd hq_d
                    (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
              exact hd S3 fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
                Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
            have h3 : ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs ≤ x := by
              have h1x : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr (by omega)
              have hm_le_x : m ≤ x := by
                exact_mod_cast hm_hi.trans (Real.rpow_le_self_of_one_le h1x (by norm_num))
              have hm₁_le_x : m₁ ≤ x := by
                exact_mod_cast hm₁_hi.trans (Real.rpow_le_self_of_one_le h1x (by norm_num))
              have htm : m.totient ≤ x := (Nat.totient_le m).trans hm_le_x
              have htm₁ : m₁.totient ≤ x := (Nat.totient_le m₁).trans hm₁_le_x
              omega
            exact h1.trans (by rw [← Nat.cast_prod]; exact_mod_cast h2.trans h3)
          have hl := Real.log_le_log (pow_pos (by linarith) _) hprod_le
          rwa [Real.log_pow] at hl
        have hlog2_ge1 : 1 ≤ Real.log (Real.log (x : ℝ)) := by
          have hlogx_gt1 : 1 < Real.log (x : ℝ) := by linarith only [hlogx_big]
          have hlog2_pos' : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hlogx_gt1
          have heq := Real.exp_log hlog2_pos'
          linarith only [hv_ge, heq, Real.add_one_le_exp (Real.log (Real.log (Real.log (x : ℝ))))]
        have hsum3 : (∑ p ∈ S3, (1 : ℝ) / p) ≤ 1 := by
          calc ∑ p ∈ S3, (1 : ℝ) / p
              ≤ ∑ _p ∈ S3, (1 : ℝ) / Real.log (x : ℝ) :=
                Finset.sum_le_sum fun p hp ↦
                  one_div_le_one_div_of_le (by linarith only [hlogx_big]) (Finset.mem_filter.mp hp).2.le
            _ = (S3.card : ℝ) / Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 / Real.log (Real.log (x : ℝ)) := by
                rw [div_le_div_iff₀ (by linarith only [hlogx_big]) (by linarith only [hlog2_ge1])]
                linarith only [hcard_le]
            _ ≤ 1 := (div_le_one (by linarith only [hlog2_ge1])).mpr hlog2_ge1
        exact prod_one_add_inv_le_exp.trans (Real.exp_le_exp.mpr hsum3)
      have hp_un : ∀ (s t : Finset ℕ), ∏ p ∈ s ∪ t, (1 + 1 / (p : ℝ)) ≤
          (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ t, (1 + 1 / (p : ℝ)) := fun s t ↦ by
        have h := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := fun p : ℕ ↦ 1 + 1 / (p : ℝ))
        have hi : 1 ≤ ∏ p ∈ s ∩ t, (1 + 1 / (p : ℝ)) :=
          prod_one_le_real _ fun (p : ℕ) _ ↦ by linarith only [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg p)]
        have hnn : 0 ≤ ∏ p ∈ s ∪ t, (1 + 1 / (p : ℝ)) :=
          Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity
        nlinarith only [h, hi, hnn]
      calc ∏ p ∈ S_c, (1 + 1 / (p : ℝ))
          ≤ ∏ p ∈ S1 ∪ S2 ∪ S3, (1 + 1 / (p : ℝ)) :=
            prod_le_prod_subset_one_le_real hcov fun (p : ℕ) _ ↦ by
              linarith only [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg p)]
        _ ≤ (∏ p ∈ S1, (1 + 1 / (p : ℝ))) * (∏ p ∈ S2, (1 + 1 / (p : ℝ))) *
              ∏ p ∈ S3, (1 + 1 / (p : ℝ)) :=
            (hp_un (S1 ∪ S2) S3).trans (mul_le_mul_of_nonneg_right (hp_un S1 S2)
              (Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity))
        _ ≤ (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁ * Real.exp 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp1 (Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity)) hp3
              (Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCM_pos.le)
                (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ yFn x))))
                (by linarith only [Mfactor_ge_one x m m₁]))
    have hp_un : ∀ (s t : Finset ℕ), ∏ p ∈ s ∪ t, (1 + 1 / (p : ℝ)) ≤
        (∏ p ∈ s, (1 + 1 / (p : ℝ))) * ∏ p ∈ t, (1 + 1 / (p : ℝ)) := fun s t ↦ by
      have h := Finset.prod_union_inter (s₁ := s) (s₂ := t) (f := fun p : ℕ ↦ 1 + 1 / (p : ℝ))
      have hi : 1 ≤ ∏ p ∈ s ∩ t, (1 + 1 / (p : ℝ)) :=
        prod_one_le_real _ fun (p : ℕ) _ ↦ by linarith only [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg p)]
      have hnn : 0 ≤ ∏ p ∈ s ∪ t, (1 + 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity
      nlinarith only [h, hi, hnn]
    have he1 := prod_one_add_inv_add_totient_le h54
    have he2 := prod_one_add_inv_add_totient_le h54₁
    calc _ ≤ ∏ p ∈ (m + m.totient).primeFactors ∪ (m₁ + m₁.totient).primeFactors ∪
                ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors, (1 + 1 / (p : ℝ)) :=
            prod_le_prod_subset_one_le_real hpf_sub fun (p : ℕ) _ ↦ by
              linarith only [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg p)]
      _ ≤ (∏ p ∈ (m + m.totient).primeFactors, (1 + 1 / (p : ℝ))) *
            (∏ p ∈ (m₁ + m₁.totient).primeFactors, (1 + 1 / (p : ℝ))) *
            ∏ p ∈ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors, (1 + 1 / (p : ℝ)) :=
            (hp_un ((m + m.totient).primeFactors ∪ (m₁ + m₁.totient).primeFactors) _).trans
              (mul_le_mul_of_nonneg_right
                (hp_un (m + m.totient).primeFactors (m₁ + m₁.totient).primeFactors)
                (Finset.prod_nonneg fun (p : ℕ) _ ↦ by positivity))
      _ ≤ Real.exp (C0 : ℝ) * Real.exp (C0 : ℝ) *
            ((2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁ * Real.exp 1) :=
            mul_le_mul (mul_le_mul he1 he2 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
              hc_split (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁ := by
            have he : Real.exp (C0 : ℝ) * Real.exp (C0 : ℝ) * Real.exp 1 = Real.exp (2 * (C0 : ℝ) + 1) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [← he]; ring
  calc (pairCount x m m₁ : ℝ) ≤ _ := (Nat.cast_le.mpr hcard_le_S).trans hLS
    _ ≤ (256 * (12 * ((x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)))) /
            (Real.log (x : ℝ) / 80) ^ 2) *
          (Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁) :=
        mul_le_mul
          (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (by norm_num))
            (by positivity) (pow_le_pow_left₀ (by positivity) hlogQ_ge 2))
          hprod_bound (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ ≤ C_I * ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          ((h : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ))) := by
        dsimp [C_I]
        have hcalc : (256 * (12 * ((x : ℝ) * (d : ℝ) * (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)))) /
              (Real.log (x : ℝ) / 80) ^ 2) *
            (Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM * Real.log (yFn x : ℝ)) * Mfactor x m m₁) =
            (256 * (12 * 6400) * Real.exp (2 * (C0 : ℝ) + 1) * (2 * CM)) *
              ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
              ((h : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ))) := by ring
        rw [hcalc]
        have hcoeff : (256 * (12 * 6400) : ℝ) ≤ 256 * 2000000 := by norm_num
        have hlog_y_nn : 0 ≤ Real.log (yFn x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ yFn x))
        have hM_nn : 0 ≤ Mfactor x m m₁ := by linarith [Mfactor_ge_one x m m₁]
        gcongr

/-! ### 3. Cases `W₁`, `W₂`, `W₃` and uniform bound `E_d ≤ C_E * x / (d * log y)` -/

/-- The fixed-smooth-part slice `B_d = {m ∈ goodM x : smoothPart m (yFn x) = d}`. -/
private noncomputable def Bd (x d : ℕ) : Finset ℕ :=
  (goodM x).filter (fun m ↦ smoothPart m (yFn x) = d)

/-- Off-diagonal pairs with `φ(m) ≠ φ(m₁)`, `m, m₁ ∈ Bd x d`, and `d * h ∣ |φ(m) - φ(m₁)|`. -/
private noncomputable def hval_eq (d m m₁ : ℕ) : ℕ :=
  Nat.gcd (m + m.totient) (m₁ + m₁.totient) / d

private noncomputable def offDiag (x d : ℕ) : Finset (ℕ × ℕ) :=
  ((Bd x d) ×ˢ (Bd x d)).filter (fun mm ↦
    mm.1.totient ≠ mm.2.totient ∧
    (d * hval_eq d mm.1 mm.2) ∣ ((mm.1.totient : ℤ) - (mm.2.totient : ℤ)).natAbs)

/-- Key structural lemma for `W₁`: if `h > x^{1/3}` and `h ∣ φ(m) - φ(m₁)`, then `k = k₁` and `r = r₁`! -/
private lemma kr_eq_of_large_h {x m m₁ k r q k₁ r₁ q₁ d h : ℕ}
    (hx : 2 ^ 120 ≤ x)
    (hk : k ∈ kRange x) (hr : r ∈ rRange x) (hq : q ∈ qRange x)
    (hk₁ : k₁ ∈ kRange x) (hr₁ : r₁ ∈ rRange x) (hq₁ : q₁ ∈ qRange x)
    (hm_eq : m = k * r * q) (hm₁_eq : m₁ = k₁ * r₁ * q₁)
    (_hd_pos : 1 ≤ d)
    (hdh : d * h = Nat.gcd (m + m.totient) (m₁ + m₁.totient))
    (hdiv_c : (d * h) ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs)
    (hh_big : (x : ℝ) ^ ((1 : ℝ) / 3) < (h : ℝ)) :
    k = k₁ ∧ r = r₁ := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hk_hi : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hk₁_hi : (k₁ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk₁).2).trans (Nat.floor_le (by positivity))
  have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2
  have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
  have hq₁_pr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
  have hr_lo : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1)
  have hr_hi : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
  have hr₁_lo : (x : ℝ) ^ ((1 : ℝ) / 15) < (r₁ : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1)
  have hr₁_hi : (r₁ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).2).trans (Nat.floor_le (by positivity))
  have hq_lo : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
  have hq₁_lo : (x : ℝ) ^ ((7 : ℝ) / 20) < (q₁ : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (Finset.mem_Ioc.mp hk).1; rw [h0] at this; omega
  have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (Finset.mem_Ioc.mp hk₁).1; rw [h0] at this; omega
  let l := k * r; let l₁ := k₁ * r₁
  have hl_hi : (l : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
    calc (l : ℝ) = (k : ℝ) * (r : ℝ) := by dsimp [l]; push_cast; rfl
      _ ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) :=
          mul_le_mul hk_hi hr_hi (by positivity) (by positivity)
      _ = (x : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hl₁_hi : (l₁ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
    calc (l₁ : ℝ) = (k₁ : ℝ) * (r₁ : ℝ) := by dsimp [l₁]; push_cast; rfl
      _ ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) :=
          mul_le_mul hk₁_hi hr₁_hi (by positivity) (by positivity)
      _ = (x : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hlt_lq : l < q := by
    have : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact_mod_cast (by linarith : (l : ℝ) < (q : ℝ))
  have hlt_lq₁ : l₁ < q₁ := by
    have : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact_mod_cast (by linarith : (l₁ : ℝ) < (q₁ : ℝ))
  have htot_m : m.totient = l.totient * (q - 1) := by
    rw [hm_eq, show k * r * q = l * q from rfl,
      Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd (Nat.mul_pos hk_pos hr_pr.pos) hd; omega).symm),
      Nat.totient_prime hq_pr]
  have htot_m₁ : m₁.totient = l₁.totient * (q₁ - 1) := by
    rw [hm₁_eq, show k₁ * r₁ * q₁ = l₁ * q₁ from rfl,
      Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hq₁_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd (Nat.mul_pos hk₁_pos hr₁_pr.pos) hd; omega).symm),
      Nat.totient_prime hq₁_pr]
  have hhm : (h : ℤ) ∣ ((m + m.totient : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((dvd_mul_left h d).trans (hdh ▸ Nat.gcd_dvd_left _ _))
  have hhm₁ : (h : ℤ) ∣ ((m₁ + m₁.totient : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((dvd_mul_left h d).trans (hdh ▸ Nat.gcd_dvd_right _ _))
  have hhc : (h : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact (dvd_mul_left h d).trans hdiv_c
  have hm_id : ((m + m.totient : ℕ) : ℤ) = ((l + l.totient : ℕ) : ℤ) * q - l.totient := by
    rw [htot_m, hm_eq, show k * r * q = l * q from rfl]
    push_cast [hq_pr.pos]; ring
  have hm₁_id : ((m₁ + m₁.totient : ℕ) : ℤ) = ((l₁ + l₁.totient : ℕ) : ℤ) * q₁ - l₁.totient := by
    rw [htot_m₁, hm₁_eq, show k₁ * r₁ * q₁ = l₁ * q₁ from rfl]
    push_cast [hq₁_pr.pos]; ring
  have hdiff_m : (h : ℤ) ∣ (l : ℤ) * q - (l₁ : ℤ) * q₁ := by
    have : (l : ℤ) * q - (l₁ : ℤ) * q₁ =
        (((m + m.totient : ℕ) : ℤ) - ((m₁ + m₁.totient : ℕ) : ℤ)) -
          ((m.totient : ℤ) - (m₁.totient : ℤ)) := by
      rw [hm_eq, hm₁_eq]; dsimp [l, l₁]; ring
    rw [this]; exact dvd_sub (dvd_sub hhm hhm₁) hhc
  have hcross_dvd : (h : ℤ) ∣
      ((l₁ + l₁.totient : ℕ) : ℤ) * ((l : ℤ) * l.totient) -
      ((l + l.totient : ℕ) : ℤ) * ((l₁ : ℤ) * l₁.totient) := by
    have h1 : (h : ℤ) ∣ ((l + l.totient : ℕ) : ℤ) * q - l.totient := hm_id ▸ hhm
    have h2 : (h : ℤ) ∣ ((l₁ + l₁.totient : ℕ) : ℤ) * q₁ - l₁.totient := hm₁_id ▸ hhm₁
    have hid : ((l₁ + l₁.totient : ℕ) : ℤ) * ((l : ℤ) * l.totient) -
        ((l + l.totient : ℕ) : ℤ) * ((l₁ : ℤ) * l₁.totient) =
        ((l + l.totient : ℕ) : ℤ) * (l₁ : ℤ) * (((l₁ + l₁.totient : ℕ) : ℤ) * q₁ - l₁.totient) -
        ((l₁ + l₁.totient : ℕ) : ℤ) * (l : ℤ) * (((l + l.totient : ℕ) : ℤ) * q - l.totient) +
        ((l + l.totient : ℕ) : ℤ) * ((l₁ + l₁.totient : ℕ) : ℤ) * ((l : ℤ) * q - (l₁ : ℤ) * q₁) := by
      ring
    rw [hid]
    exact dvd_add (dvd_sub (h2.mul_left _) (h1.mul_left _)) (hdiff_m.mul_left _)
  have hcross_eq : (l₁ + l₁.totient) * (l * l.totient) = (l + l.totient) * (l₁ * l₁.totient) := by
    have hbnd : ∀ a b : ℕ, (a : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) → (b : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) →
        ((b + b.totient) * (a * a.totient) : ℝ) ≤ 2 * (x : ℝ) ^ ((3 : ℝ) / 10) := by
      intro a b ha hb
      have hta : (a.totient : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.totient_le a)
      have htb : (b.totient : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.totient_le b)
      calc ((b + b.totient) * (a * a.totient) : ℝ)
          ≤ (2 * (x : ℝ) ^ ((1 : ℝ) / 10)) * ((x : ℝ) ^ ((1 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul (by linarith) (mul_le_mul ha (hta.trans ha) (Nat.cast_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * (x : ℝ) ^ ((3 : ℝ) / 10) := by
            rw [mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have h2x_lt_h : 2 * (x : ℝ) ^ ((3 : ℝ) / 10) < (h : ℝ) := by
      have hx30 : (2 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 30) := by
        have hx120 : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
        have h := Real.rpow_le_rpow (by positivity) hx120 (by norm_num : (0 : ℝ) ≤ 1 / 30)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
        have h1 : (2 : ℝ) < (2 : ℝ) ^ (4 : ℝ) := by norm_num
        have h2 : (2 : ℝ) ^ ((120 : ℕ) * ((1 : ℝ) / 30)) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        exact h1.trans_le (h2 ▸ h)
      have hsplit : (x : ℝ) ^ ((1 : ℝ) / 3) = (x : ℝ) ^ ((3 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 30) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hmul : 2 * (x : ℝ) ^ ((3 : ℝ) / 10) < (x : ℝ) ^ ((3 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 30) := by
        calc 2 * (x : ℝ) ^ ((3 : ℝ) / 10) = (x : ℝ) ^ ((3 : ℝ) / 10) * 2 := by ring
          _ < (x : ℝ) ^ ((3 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 30) :=
              mul_lt_mul_of_pos_left hx30 (Real.rpow_pos_of_pos hx_pos _)
      exact hmul.trans (hsplit ▸ hh_big)
    have hlt_l : ((l₁ + l₁.totient) * (l * l.totient) : ℝ) < (h : ℝ) :=
      (hbnd l l₁ hl_hi hl₁_hi).trans_lt h2x_lt_h
    have hlt_r : ((l + l.totient) * (l₁ * l₁.totient) : ℝ) < (h : ℝ) :=
      (hbnd l₁ l hl₁_hi hl_hi).trans_lt h2x_lt_h
    have hl_n : (l₁ + l₁.totient) * (l * l.totient) < h := by exact_mod_cast hlt_l
    have hr_n : (l + l.totient) * (l₁ * l₁.totient) < h := by exact_mod_cast hlt_r
    have hdvd_abs : h ∣ ((((l₁ + l₁.totient) * (l * l.totient) : ℕ) : ℤ) -
        (((l + l.totient) * (l₁ * l₁.totient) : ℕ) : ℤ)).natAbs := by
      have hcross' : (h : ℤ) ∣ (((l₁ + l₁.totient) * (l * l.totient) : ℕ) : ℤ) -
          (((l + l.totient) * (l₁ * l₁.totient) : ℕ) : ℤ) := by
        simpa [Nat.cast_mul] using hcross_dvd
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hcross'
    by_contra hne
    have hsub_ne : (((l₁ + l₁.totient) * (l * l.totient) : ℕ) : ℤ) -
        (((l + l.totient) * (l₁ * l₁.totient) : ℕ) : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne)
    have hpos_d : 0 < ((((l₁ + l₁.totient) * (l * l.totient) : ℕ) : ℤ) -
        (((l + l.totient) * (l₁ * l₁.totient) : ℕ) : ℤ)).natAbs := Int.natAbs_pos.mpr hsub_ne
    have hle_d := Nat.le_of_dvd hpos_d hdvd_abs
    omega
  -- Prove `r = r₁` by taking the larger prime and showing it divides `l` and `l₁`!
  have hlt_kr : k < r ∧ k₁ < r₁ ∧ k < r₁ ∧ k₁ < r := by
    have hgap : (x : ℝ) ^ ((1 : ℝ) / 60) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact ⟨by exact_mod_cast (by linarith : (k : ℝ) < r),
           by exact_mod_cast (by linarith : (k₁ : ℝ) < r₁),
           by exact_mod_cast (by linarith : (k : ℝ) < r₁),
           by exact_mod_cast (by linarith : (k₁ : ℝ) < r)⟩
  have htot_l : l.totient = k.totient * (r - 1) := by
    rw [show l = k * r from rfl, Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hr_pr).mpr
      fun hd ↦ by have := Nat.le_of_dvd hk_pos hd; omega).symm), Nat.totient_prime hr_pr]
  have htot_l₁ : l₁.totient = k₁.totient * (r₁ - 1) := by
    rw [show l₁ = k₁ * r₁ from rfl, Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hr₁_pr).mpr
      fun hd ↦ by have := Nat.le_of_dvd hk₁_pos hd; omega).symm), Nat.totient_prime hr₁_pr]
  have hr_eq : r = r₁ := by
    have hndiv_sum : ∀ (a p : ℕ), p.Prime → 1 ≤ a → a < p →
        ¬ p ∣ (a * p + a.totient * (p - 1)) := fun a p hp ha hap hd ↦ by
      have h1 : (p : ℤ) ∣ ((a * p + a.totient * (p - 1) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hd
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one] at h1
      have h2 : (p : ℤ) ∣ (a.totient : ℤ) := by
        have : (a.totient : ℤ) = ((a : ℤ) + a.totient) * p - ((a : ℤ) * p + a.totient * (p - 1)) := by ring
        rw [this]; exact dvd_sub (dvd_mul_left _ _) h1
      have hlt_t : a.totient ≤ a := Nat.totient_le a
      have hpos_t : 0 < a.totient := Nat.totient_pos.mpr ha
      have := Nat.le_of_dvd hpos_t (Int.natCast_dvd_natCast.mp h2); omega
    have hstep : ∀ (a b pa pb : ℕ), pa.Prime → pb.Prime → 1 ≤ a → 1 ≤ b →
        a < pa → b < pa → pb ≤ pa →
        (b * pb + b.totient * (pb - 1)) * (a * pa * (a.totient * (pa - 1))) =
        (a * pa + a.totient * (pa - 1)) * (b * pb * (b.totient * (pb - 1))) →
        pa = pb := fun a b pa pb hpa hpb ha hb hapa hbpa hle he ↦ by
      have hdvd : pa ∣ (a * pa + a.totient * (pa - 1)) * (b * pb * (b.totient * (pb - 1))) :=
        ⟨(b * pb + b.totient * (pb - 1)) * (a * (a.totient * (pa - 1))), by linarith⟩
      rcases hpa.dvd_mul.mp hdvd with hsum | hrest
      · exact absurd hsum (hndiv_sum a pa hpa ha hapa)
      · rcases hpa.dvd_mul.mp hrest with hbp | hphi
        · rcases hpa.dvd_mul.mp hbp with hb' | hpb'
          · exfalso; have := Nat.le_of_dvd hb hb'; omega
          · exact (Nat.prime_dvd_prime_iff_eq hpa hpb).mp hpb'
        · exfalso
          rcases hpa.dvd_mul.mp hphi with hbt | hsub
          · have := Nat.le_of_dvd (Nat.totient_pos.mpr hb) hbt
            have := Nat.totient_le b; omega
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hpb.one_lt) hsub; omega
    rcases le_total r₁ r with hle | hle
    · exact hstep k k₁ r r₁ hr_pr hr₁_pr hk_pos hk₁_pos hlt_kr.1 hlt_kr.2.2.2 hle
        (by rwa [htot_l, htot_l₁] at hcross_eq)
    · exact (hstep k₁ k r₁ r hr₁_pr hr_pr hk₁_pos hk_pos hlt_kr.2.1 hlt_kr.2.2.1 hle
        (by rw [htot_l, htot_l₁] at hcross_eq; exact hcross_eq.symm)).symm
  -- Cancel `r = r₁` and `r - 1` to get `k * φ(k) * φ(k₁) ≡ k₁ * φ(k₁) * φ(k) [MOD r]`, forcing `k = k₁`!
  subst hr_eq
  rw [htot_l, htot_l₁] at hcross_eq
  have hcancel : (k₁ * r + k₁.totient * (r - 1)) * (k * k.totient) =
      (k * r + k.totient * (r - 1)) * (k₁ * k₁.totient) := by
    have hpos : 0 < r * (r - 1) := Nat.mul_pos hr_pr.pos (Nat.sub_pos_of_lt hr_pr.one_lt)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hl_eq : l = k * r := rfl
    have hl₁_eq : l₁ = k₁ * r := rfl
    rw [hl_eq, hl₁_eq] at hcross_eq
    calc (k₁ * r + k₁.totient * (r - 1)) * (k * k.totient) * (r * (r - 1))
        = (k₁ * r + k₁.totient * (r - 1)) * (k * r * (k.totient * (r - 1))) := by ring
      _ = (k * r + k.totient * (r - 1)) * (k₁ * r * (k₁.totient * (r - 1))) := hcross_eq
      _ = (k * r + k.totient * (r - 1)) * (k₁ * k₁.totient) * (r * (r - 1)) := by ring
  have hmod_r : (r : ℤ) ∣
      ((k * k.totient * k₁.totient : ℕ) : ℤ) - ((k₁ * k₁.totient * k.totient : ℕ) : ℤ) := by
    have hz : ((k₁ * r + k₁.totient * (r - 1) : ℕ) : ℤ) * ((k * k.totient : ℕ) : ℤ) =
        ((k * r + k.totient * (r - 1) : ℕ) : ℤ) * ((k₁ * k₁.totient : ℕ) : ℤ) := by
      exact_mod_cast hcancel
    push_cast [hr_pr.pos] at hz ⊢
    exact ⟨(k₁ : ℤ) * k * k.totient + k₁.totient * k * k.totient -
      (k : ℤ) * k₁ * k₁.totient - k.totient * k₁ * k₁.totient, by linarith⟩
  have hsmall_k : ∀ a b : ℕ, (a : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) → (b : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) →
      a * a.totient * b.totient < r := fun a b ha hb ↦ by
    have hta : (a.totient : ℝ) ≤ a := Nat.cast_le.mpr (Nat.totient_le a)
    have htb : (b.totient : ℝ) ≤ b := Nat.cast_le.mpr (Nat.totient_le b)
    have hp : (a * a.totient * b.totient : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) := by
      calc (a : ℝ) * a.totient * b.totient
          ≤ ((x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 60)) * (x : ℝ) ^ ((1 : ℝ) / 60) :=
            mul_le_mul (mul_le_mul ha (hta.trans ha) (Nat.cast_nonneg _) (by positivity))
              (htb.trans hb) (Nat.cast_nonneg _) (by positivity)
        _ = (x : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have hgap : (x : ℝ) ^ ((1 : ℝ) / 20) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact_mod_cast (by linarith : (a * a.totient * b.totient : ℝ) < r)
  have hs1 := hsmall_k k k₁ hk_hi hk₁_hi
  have hs2 := hsmall_k k₁ k hk₁_hi hk_hi
  have heq_k_prod : k * k.totient * k₁.totient = k₁ * k₁.totient * k.totient := by
    by_contra hne
    have hd : r ∣ (((k * k.totient * k₁.totient : ℕ) : ℤ) - ((k₁ * k₁.totient * k.totient : ℕ) : ℤ)).natAbs := by
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hmod_r
    have hp : 0 < (((k * k.totient * k₁.totient : ℕ) : ℤ) - ((k₁ * k₁.totient * k.totient : ℕ) : ℤ)).natAbs :=
      Int.natAbs_pos.mpr (by omega)
    have := Nat.le_of_dvd hp hd; omega
  have hpos_t : 0 < k.totient * k₁.totient :=
    Nat.mul_pos (Nat.totient_pos.mpr hk_pos) (Nat.totient_pos.mpr hk₁_pos)
  exact ⟨Nat.eq_of_mul_eq_mul_right hpos_t (by linarith), rfl⟩

/-- Helper: `2 ^ n.primeFactors.card ≤ n.divisors.card` for `n ≥ 1`. -/
private lemma two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have he1 : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization]))
  omega

/-- Clean reciprocal sum over `n ∈ (lo, hi]` with `n ≡ a [MOD s]`:
at most `1 / (lo + 1) + (1 + log(max hi 1)) / s` (1-line shift from smallest element!). -/
private lemma sum_inv_Ioc_mod_le {lo hi s a : ℕ} (hs : 1 ≤ s) :
    (∑ n ∈ (Finset.Ioc lo hi).filter (fun n ↦ n ≡ a [MOD s]), (1 : ℝ) / n) ≤
      (1 : ℝ) / ((lo + 1 : ℕ) : ℝ) + (1 + Real.log ((max hi 1 : ℕ) : ℝ)) / (s : ℝ) := by
  let S := (Finset.Ioc lo hi).filter (fun n ↦ n ≡ a [MOD s])
  by_cases hne : S = ∅
  · change ∑ n ∈ S, (1 : ℝ) / n ≤ _
    rw [hne, Finset.sum_empty]
    have : 0 ≤ Real.log ((max hi 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast le_max_right hi 1)
    positivity
  let n₀ := S.min' (Finset.nonempty_iff_ne_empty.mpr hne)
  have hn₀_mem : n₀ ∈ S := Finset.min'_mem S _
  have hn₀_I : lo < n₀ ∧ n₀ ≤ hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀_mem).1
  have hn₀_mod : n₀ ≡ a [MOD s] := (Finset.mem_filter.mp hn₀_mem).2
  have hsub : S.erase n₀ ⊆ (Finset.Icc 1 (max hi 1)).image (fun t ↦ n₀ + t * s) := by
    intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hneq, hnS⟩
    have hge : n₀ ≤ n := Finset.min'_le S n hnS
    have hlt : n₀ < n := lt_of_le_of_ne hge hneq.symm
    have hn_hi : n ≤ hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1).2
    have hn_mod : n ≡ n₀ [MOD s] := (Finset.mem_filter.mp hnS).2.trans hn₀_mod.symm
    have hdvd : s ∣ n - n₀ := by
      have : n₀ % s = n % s := hn_mod.symm
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod n s; have h2 := Nat.div_add_mod n₀ s
      have hle_q : n₀ / s ≤ n / s := Nat.div_le_div_right hge
      have hsub_eq : n - n₀ = s * (n / s - n₀ / s) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq, Nat.mul_mod_right]
    let t := (n - n₀) / s
    have ht_eq : s * t = n - n₀ := Nat.mul_div_cancel' hdvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
    have ht_hi : t ≤ max hi 1 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ⟨s, by rw [← ht_eq, mul_comm]⟩).trans (by omega)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht_pos, ht_hi⟩, by
      calc n₀ + t * s = n₀ + (n - n₀) := by rw [mul_comm, ht_eq]
        _ = n := Nat.add_sub_cancel' hlt.le⟩
  have htail : ∑ n ∈ S.erase n₀, (1 : ℝ) / n ≤ (1 + Real.log ((max hi 1 : ℕ) : ℝ)) / (s : ℝ) := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    calc ∑ n ∈ S.erase n₀, (1 : ℝ) / n
        ≤ ∑ n ∈ (Finset.Icc 1 (max hi 1)).image (fun t ↦ n₀ + t * s), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / ((n₀ + t * s : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / ((t * s : ℕ) : ℝ) :=
          Finset.sum_le_sum fun t ht ↦
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos (Finset.mem_Icc.mp ht).1 hs))
              (Nat.cast_le.mpr (Nat.le_add_left _ _))
      _ = (∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / (t : ℝ)) / (s : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
      _ ≤ (1 + Real.log ((max hi 1 : ℕ) : ℝ)) / (s : ℝ) :=
          div_le_div_of_nonneg_right (sum_Icc_inv_le_one_add_log (le_max_right hi 1)) hs_pos.le
  have hhead : (1 : ℝ) / n₀ ≤ (1 : ℝ) / ((lo + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega : lo + 1 ≤ n₀))
  rw [← Finset.add_sum_erase S (fun n : ℕ ↦ (1 : ℝ) / n) hn₀_mem]
  exact add_le_add hhead htail

/-- Reciprocal sum over `n ∈ (lo, hi]` with `n ≡ a [MOD s]` AND `lo < n` when `a` already
appears at `q₁ ≤ lo` (so every `n ∈ S` satisfies `n - lo ≥ 1` and `n ≥ q₁ + s > s`!). -/
private lemma sum_inv_Ioc_mod_strict_le {q₁ hi s : ℕ} (hs : 1 ≤ s) :
    (∑ n ∈ (Finset.Ioc q₁ hi).filter (fun n ↦ n ≡ q₁ [MOD s]), (1 : ℝ) / n) ≤
      (1 + Real.log ((max hi 1 : ℕ) : ℝ)) / (s : ℝ) := by
  let S := (Finset.Ioc q₁ hi).filter (fun n ↦ n ≡ q₁ [MOD s])
  have hsub : S ⊆ (Finset.Icc 1 (max hi 1)).image (fun t ↦ q₁ + t * s) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hn_mod⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hlt, hhi⟩
    have hdvd : s ∣ n - q₁ := by
      have : q₁ % s = n % s := hn_mod.symm
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod n s; have h2 := Nat.div_add_mod q₁ s
      have hle_q : q₁ / s ≤ n / s := Nat.div_le_div_right hlt.le
      have hsub_eq : n - q₁ = s * (n / s - q₁ / s) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq, Nat.mul_mod_right]
    let t := (n - q₁) / s
    have ht_eq : s * t = n - q₁ := Nat.mul_div_cancel' hdvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
    have ht_hi : t ≤ max hi 1 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ⟨s, by rw [← ht_eq, mul_comm]⟩).trans (by omega)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht_pos, ht_hi⟩, by
      calc q₁ + t * s = q₁ + (n - q₁) := by rw [mul_comm, ht_eq]
        _ = n := Nat.add_sub_cancel' hlt.le⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  calc ∑ n ∈ S, (1 : ℝ) / n
      ≤ ∑ n ∈ (Finset.Icc 1 (max hi 1)).image (fun t ↦ q₁ + t * s), (1 : ℝ) / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / ((q₁ + t * s : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
    _ ≤ ∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / ((t * s : ℕ) : ℝ) :=
        Finset.sum_le_sum fun t ht ↦
          one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos (Finset.mem_Icc.mp ht).1 hs))
            (Nat.cast_le.mpr (Nat.le_add_left _ _))
    _ = (∑ t ∈ Finset.Icc 1 (max hi 1), (1 : ℝ) / (t : ℝ)) / (s : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
    _ ≤ (1 + Real.log ((max hi 1 : ℕ) : ℝ)) / (s : ℝ) :=
        div_le_div_of_nonneg_right (sum_Icc_inv_le_one_add_log (le_max_right hi 1)) hs_pos.le

/-- Helper: `log yFn x > 0` and `yFn x ≥ 16` and `log x ≥ 100000` for large `x`. -/
private lemma large_x_basic {x : ℕ} (hx : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x) :
    2 ^ 120 ≤ x ∧ (100000 : ℝ) ≤ Real.log (x : ℝ) ∧
    (10000 : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
  have hx120 : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx
  have h1 : Real.exp (Real.exp (Real.exp 10000)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have h2 : Real.exp (Real.exp 10000) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have h3 : Real.exp 10000 ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have h4 : (10000 : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
  have hlogx : (100000 : ℝ) ≤ Real.log (x : ℝ) := by
    have h5k : (5001 : ℝ) ≤ Real.exp 5000 := by linarith [Real.add_one_le_exp (5000 : ℝ)]
    have h10k : (100000 : ℝ) ≤ Real.exp 10000 := by
      have : Real.exp 10000 = Real.exp 5000 * Real.exp 5000 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h5 := Real.add_one_le_exp (Real.exp 10000)
    linarith
  exact ⟨hx120, hlogx, h4⟩

/-- Helper: if every `a ∈ S` is hit by some `z ∈ B` with `f a ≤ g z` and `g ≥ 0` on `B`,
then `∑ a ∈ S, f a ≤ ∑ z ∈ B, g z` (avoids `Classical.choose` on dependent sigma types). -/
private lemma sum_le_sum_of_fiber {α β : Type*}
    {S : Finset α} {B : Finset β} {toPair : β → α} {f : α → ℝ} {g : β → ℝ}
    (hg : ∀ z ∈ B, 0 ≤ g z)
    (hfiber : ∀ a ∈ S, ∃ z ∈ B, toPair z = a ∧ f a ≤ g z) :
    ∑ a ∈ S, f a ≤ ∑ z ∈ B, g z := by
  classical
  calc ∑ a ∈ S, f a
      ≤ ∑ a ∈ S, ∑ z ∈ B.filter (fun z ↦ toPair z = a), g z := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        obtain ⟨z₀, hz₀, heq, hle⟩ := hfiber a ha
        exact hle.trans (Finset.single_le_sum (fun z hz ↦ hg z (Finset.mem_filter.mp hz).1)
          (Finset.mem_filter.mpr ⟨hz₀, heq⟩))
    _ = ∑ z ∈ S.biUnion (fun a ↦ B.filter (fun z ↦ toPair z = a)), g z :=
        (Finset.sum_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun z h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)).symm
    _ ≤ ∑ z ∈ B, g z :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz ↦ by
            obtain ⟨_, _, hz'⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hz').1)
          (fun z hz _ ↦ hg z hz)

set_option maxHeartbeats 800000 in
/-- Bound on `W₁` (`h > x^{1/3}`). -/
private lemma exists_W1_le :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ x d : ℕ, X₀ ≤ x → 1 ≤ d → (d : ℝ) ≤ Real.log (x : ℝ) →
      (∑ mm ∈ (offDiag x d).filter (fun mm ↦ (x : ℝ) ^ ((1 : ℝ) / 3) < (hval_eq d mm.1 mm.2 : ℝ)),
        ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))) ≤
        C * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
  classical
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := exists_card_divisors_le_rpow
  obtain ⟨XM, hM_triv⟩ := exists_Mfactor_trivial_le
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  let X₀ := max (max (max XM Xy) (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊
  refine ⟨32 * Cτ * Real.exp 1, X₀, by positivity, fun x d hx hd hd_log ↦ ?_⟩
  have hx120 : 2 ^ 120 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxM : XM ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxy : Xy ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have ⟨hy16, hv_ge, hy_hi, _⟩ := hY x hxy
  have ⟨_, hlogx_big, _⟩ := large_x_basic (max_le hx120 ((le_max_right _ _).trans hx))
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlogy_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
  have hlogy_le_logx : Real.log (yFn x : ℝ) ≤ Real.log (x : ℝ) := by
    have hlog2_pos : 0 ≤ Real.log (Real.log (x : ℝ)) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < Real.log (x : ℝ)); linarith
    have h1 : (yFn x : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
      hy_hi.trans (div_le_self hlog2_pos (by linarith))
    have h2 : Real.log (Real.log (x : ℝ)) ≤ (x : ℝ) := by
      have h2a := Real.log_le_sub_one_of_pos hlogx_pos
      have h2b := Real.log_le_sub_one_of_pos hx_pos
      linarith
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < yFn x)) (h1.trans h2)
  have hlog2_le_logx : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_sub_one_of_pos hlogx_pos; linarith
  let S₁ := (offDiag x d).filter (fun mm ↦ (x : ℝ) ^ ((1 : ℝ) / 3) < (hval_eq d mm.1 mm.2 : ℝ))
  let S_lt := S₁.filter (fun mm ↦ mm.2 < mm.1)
  have hsym : ∑ mm ∈ S₁, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
      2 * ∑ mm ∈ S_lt, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) := by
    have hpart : S₁ ⊆ S_lt ∪ S_lt.image Prod.swap := by
      intro mm hmm
      rcases Finset.mem_filter.mp hmm with ⟨hoff, hbig⟩
      rcases Finset.mem_filter.mp hoff with ⟨hprod, hphi, hdivc⟩
      rcases Finset.mem_product.mp hprod with ⟨hm1, hm2⟩
      have hne : mm.1 ≠ mm.2 := fun h ↦ hphi (by rw [h])
      have hhg : hval_eq d mm.2 mm.1 = hval_eq d mm.1 mm.2 := by dsimp [hval_eq]; rw [Nat.gcd_comm]
      have hdiv_sw : (d * hval_eq d mm.2 mm.1) ∣ ((mm.2.totient : ℤ) - (mm.1.totient : ℤ)).natAbs := by
        rw [hhg, show ((mm.2.totient : ℤ) - (mm.1.totient : ℤ)).natAbs =
          ((mm.1.totient : ℤ) - (mm.2.totient : ℤ)).natAbs by omega]; exact hdivc
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨mm.swap,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hm2, hm1⟩, hphi.symm, hdiv_sw⟩,
            by rw [Prod.fst_swap, Prod.snd_swap, hhg]; exact hbig⟩, hlt⟩, Prod.swap_swap mm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmm, hgt⟩)
    have hswap_eq : ∑ mm ∈ S_lt.image Prod.swap,
        ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) =
        ∑ mm ∈ S_lt, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun mm _ ↦ ?_
      have hhg : hval_eq d mm.2 mm.1 = hval_eq d mm.1 mm.2 := by dsimp [hval_eq]; rw [Nat.gcd_comm]
      have hMf : Mfactor x mm.2 mm.1 = Mfactor x mm.1 mm.2 := by
        dsimp [Mfactor]; congr 1
        rw [show ((mm.2.totient : ℤ) - (mm.1.totient : ℤ)).natAbs =
          ((mm.1.totient : ℤ) - (mm.2.totient : ℤ)).natAbs by omega]
      rw [Prod.snd_swap, Prod.fst_swap, hhg, hMf, mul_comm (mm.2 : ℝ)]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun mm : ℕ × ℕ ↦ (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))
      hpart (fun mm _ _ ↦ by
        have hM : 0 ≤ Mfactor x mm.1 mm.2 := by linarith [Mfactor_ge_one x mm.1 mm.2]
        positivity)
    have hu := Finset.sum_union_inter (s₁ := S_lt) (s₂ := S_lt.image Prod.swap)
      (f := fun mm : ℕ × ℕ ↦ (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))
    have hi : 0 ≤ ∑ mm ∈ S_lt ∩ S_lt.image Prod.swap,
        ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) :=
      Finset.sum_nonneg fun mm _ ↦ by
        have hM : 0 ≤ Mfactor x mm.1 mm.2 := by linarith [Mfactor_ge_one x mm.1 mm.2]
        positivity
    linarith
  -- Bound each `mm = (m, m₁) ∈ S_lt` using `kr_eq_of_large_h`: `m = k*r*q`, `m₁ = k*r*q₁`, `q > q₁`, `q ≡ q₁ [MOD h]`.
  let Big := (kRange x).sigma fun k ↦ (rRange x).sigma fun r ↦
    (qRange x).sigma fun q₁ ↦
      let m₁ := k * r * q₁
      (m₁ + m₁.totient).divisors.sigma fun h ↦
        (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h])
  let termOf (mm : ℕ × ℕ) : ℝ :=
    (hval_eq d mm.1 mm.2 : ℝ) / ((mm.1 : ℝ) * (mm.2 : ℝ))
  have hS_lt_le : ∑ mm ∈ S_lt, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
      (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
        ∑ mm ∈ S_lt, termOf mm := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨m, m₁⟩ hmm ↦ ?_
    rcases Finset.mem_filter.mp hmm with ⟨hS1, _⟩
    rcases Finset.mem_filter.mp hS1 with ⟨hoff, _⟩
    rcases Finset.mem_filter.mp hoff with ⟨hprod, hphi, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hm_B, hm₁_B⟩
    have ⟨_, _, _, _, _, _, _, _, hm_hi, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm_B).1
    have ⟨_, _, _, _, _, _, _, _, hm₁_hi, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm₁_B).1
    have hx_le : ∀ t : ℕ, (t : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) → t ≤ x := fun t ht ↦ by
      have := ht.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num))
      exact_mod_cast this
    have hM := hM_triv x hxM m m₁ (hx_le m hm_hi) (hx_le m₁ hm₁_hi) hphi
    dsimp [termOf]
    have heq : (hval_eq d m m₁ : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ)) =
        Mfactor x m m₁ * ((hval_eq d m m₁ : ℝ) / ((m : ℝ) * (m₁ : ℝ))) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hS_lt_inj : ∑ mm ∈ S_lt, termOf mm ≤
      ∑ k ∈ kRange x, ∑ r ∈ rRange x, ∑ q₁ ∈ qRange x,
        let m₁ := k * r * q₁
        ∑ h ∈ (m₁ + m₁.totient).divisors,
          ∑ q ∈ (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h]),
            (h : ℝ) / (((k * r * q : ℕ) : ℝ) * (m₁ : ℝ)) := by
    let toPair : ((k : ℕ) × (r : ℕ) × (q₁ : ℕ) × (h : ℕ) × ℕ) → ℕ × ℕ :=
      fun z ↦ (z.1 * z.2.1 * z.2.2.2.2, z.1 * z.2.1 * z.2.2.1)
    let toVal : ((k : ℕ) × (r : ℕ) × (q₁ : ℕ) × (h : ℕ) × ℕ) → ℝ :=
      fun z ↦ (z.2.2.2.1 : ℝ) / (((z.1 * z.2.1 * z.2.2.2.2 : ℕ) : ℝ) * ((z.1 * z.2.1 * z.2.2.1 : ℕ) : ℝ))
    have hfiber : ∀ mm ∈ S_lt, ∃ z ∈ Big, toPair z = mm ∧ termOf mm ≤ toVal z := by
      intro ⟨m, m₁⟩ hmm
      rcases Finset.mem_filter.mp hmm with ⟨hS1, hlt_m⟩
      rcases Finset.mem_filter.mp hS1 with ⟨hoff, hbig⟩
      rcases Finset.mem_filter.mp hoff with ⟨hprod, _, hdivc⟩
      rcases Finset.mem_product.mp hprod with ⟨hm_B, hm₁_B⟩
      rcases Finset.mem_filter.mp hm_B with ⟨hm_G, hm_d⟩
      rcases Finset.mem_filter.mp hm₁_B with ⟨hm₁_G, hm₁_d⟩
      obtain ⟨k, hk, r, hr, q, hq, hm_eq, hm3, _, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 hm_G
      obtain ⟨k₁, hk₁, r₁, hr₁, q₁, hq₁, hm₁_eq, hm₁3, _, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 hm₁_G
      have ⟨_, hh_pos, _, hdh, _, hh_rough, _, _, _⟩ := h_def_props hx120 (by omega) hm_G hm₁_G (hm_d.trans hm₁_d.symm)
      have hdh_d : d * hval_eq d m m₁ = Nat.gcd (m + m.totient) (m₁ + m₁.totient) := by
        dsimp [hval_eq]; rw [← hm_d]; exact hdh
      obtain ⟨hk_eq, hr_eq⟩ := kr_eq_of_large_h hx120 hk hr hq hk₁ hr₁ hq₁ hm_eq hm₁_eq hd hdh_d hdivc hbig
      subst hk_eq hr_eq
      dsimp only at hm_eq hm₁_eq hlt_m
      have hq_gt : q₁ < q := by
        rw [hm_eq, hm₁_eq] at hlt_m
        exact Nat.lt_of_mul_lt_mul_left hlt_m
      have hq_hi : q ≤ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hmod : q ≡ q₁ [MOD hval_eq d m m₁] := by
        have h1 : (hval_eq d m m₁ : ℤ) ∣ ((m + m.totient : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((dvd_mul_left _ d).trans (hdh_d.symm ▸ Nat.gcd_dvd_left _ _))
        have h2 : (hval_eq d m m₁ : ℤ) ∣ ((m₁ + m₁.totient : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr ((dvd_mul_left _ d).trans (hdh_d.symm ▸ Nat.gcd_dvd_right _ _))
        have h3 : (hval_eq d m m₁ : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) := by
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
          exact (dvd_mul_left (hval_eq d m m₁) d).trans hdivc
        have hd_m : (hval_eq d m m₁ : ℤ) ∣ ((k * r : ℕ) : ℤ) * ((q : ℤ) - (q₁ : ℤ)) := by
          have : ((k * r : ℕ) : ℤ) * ((q : ℤ) - (q₁ : ℤ)) =
              (((m + m.totient : ℕ) : ℤ) - ((m₁ + m₁.totient : ℕ) : ℤ)) -
                ((m.totient : ℤ) - (m₁.totient : ℤ)) := by
            rw [hm_eq, hm₁_eq]; push_cast; ring
          rw [this]; exact dvd_sub (dvd_sub h1 h2) h3
        have hcop_kr : (hval_eq d m m₁).Coprime (k * r) := by
          refine Nat.coprime_of_dvd fun p hp hph hpkr ↦ ?_
          have hrough := hh_rough p hp (by dsimp [hval_eq] at hph; rwa [hm_d])
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h522, _, _, _⟩ := goodM_props hx120 hm_G
          have hpm : p ∣ m := hpkr.trans (by rw [hm_eq]; exact dvd_mul_right _ _)
          have hp_add : p ∣ m + m.totient := hph.trans ((dvd_mul_left _ d).trans (hdh_d.symm ▸ Nat.gcd_dvd_left _ _))
          have hp_phi : p ∣ m.totient := (Nat.dvd_add_right hpm).mp hp_add
          have := h522 p hp hpm hp_phi; omega
        have hd_q : (hval_eq d m m₁ : ℤ) ∣ (q : ℤ) - (q₁ : ℤ) :=
          (Nat.isCoprime_iff_coprime.mpr hcop_kr).dvd_of_dvd_mul_left hd_m
        have : (q : ZMod (hval_eq d m m₁)) = (q₁ : ZMod (hval_eq d m m₁)) := by
          rw [← sub_eq_zero]
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((q : ℤ) - (q₁ : ℤ)) (hval_eq d m m₁)).mpr hd_q
        exact (ZMod.natCast_eq_natCast_iff q q₁ (hval_eq d m m₁)).mp this
      have hh_dvd : hval_eq d m m₁ ∈ (m₁ + m₁.totient).divisors :=
        Nat.mem_divisors.mpr ⟨(dvd_mul_left _ d).trans (hdh_d.symm ▸ Nat.gcd_dvd_right _ _), by omega⟩
      refine ⟨⟨k, r, q₁, hval_eq d m m₁, q⟩, ?_, by dsimp [toPair]; rw [hm_eq, hm₁_eq],
        by dsimp [termOf, toVal]; rw [hm_eq, hm₁_eq]⟩
      refine Finset.mem_sigma.mpr ⟨hk, Finset.mem_sigma.mpr ⟨hr, Finset.mem_sigma.mpr ⟨hq₁,
        Finset.mem_sigma.mpr ⟨by rwa [← hm₁_eq],
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_hi⟩, hmod⟩⟩⟩⟩⟩
    have hmap : S_lt.sum termOf ≤ Big.sum toVal :=
      sum_le_sum_of_fiber (toPair := toPair) (fun _ _ ↦ by positivity) hfiber
    exact hmap.trans_eq (by
      dsimp [Big, toVal]
      simp_rw [Finset.sum_sigma])
  -- Bound the explicit sum `∑_{k, r, q₁, h, q}`!
  have hinner_sum : (∑ k ∈ kRange x, ∑ r ∈ rRange x, ∑ q₁ ∈ qRange x,
      let m₁ := k * r * q₁
      ∑ h ∈ (m₁ + m₁.totient).divisors,
        ∑ q ∈ (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h]),
          (h : ℝ) / (((k * r * q : ℕ) : ℝ) * (m₁ : ℝ))) ≤
      16 * Cτ * (x : ℝ) ^ (-(1 : ℝ) / 20) := by
    have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hq_sum_le : (∑ q₁ ∈ qRange x, (1 : ℝ) / (q₁ : ℝ)) ≤ 2 := by
      have hb := sum_prime_inv_Ioc_modEq_le_of_log_ge (k := 1) (a := 1)
        (lo := ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊) (hi := ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊)
        (L := Real.log (x : ℝ) / 4) (by decide) (Nat.coprime_one_left 1)
        (by
          have : (2 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
          exact Nat.le_floor this)
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)))
        (by positivity)
        (by
          have hlo_ge : (x : ℝ) ^ ((7 : ℝ) / 20) / 2 ≤ (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ) := by
            have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((7 : ℝ) / 20))
            have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
              rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
            linarith
          have hl := Real.log_le_log (by positivity) hlo_ge
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
          simp only [Nat.cast_one, div_one]; linarith [Real.log_two_lt_d9])
      have hsub_m : qRange x ⊆ (Finset.Ioc ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter
          (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 1]) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        exact Finset.mem_filter.mpr ⟨hI, hpr, Nat.modEq_one⟩
      have hratio : 1 + Real.log ((⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ : ℝ) / (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ)) / Real.log 2 ≤
          Real.log (x : ℝ) / 30 := by
        have hlo_ge : (x : ℝ) ^ ((7 : ℝ) / 20) / 2 ≤ (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ) := by
          have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((7 : ℝ) / 20))
          have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
          linarith
        have hhi_le : (⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) := Nat.floor_le (by positivity)
        have hrat : (⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ : ℝ) / (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ) ≤
            2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
          calc _ ≤ (x : ℝ) ^ ((11 : ℝ) / 30) / ((x : ℝ) ^ ((7 : ℝ) / 20) / 2) :=
                div_le_div₀ (by positivity) hhi_le (by positivity) hlo_ge
            _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
                rw [show (x : ℝ) ^ ((11 : ℝ) / 30) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((7 : ℝ) / 20) by
                  rw [← Real.rpow_add hx_pos]; norm_num]; field_simp
        have hlo_pos : (0 : ℝ) < (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ) := by
          linarith [hlo_ge, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 20) by positivity]
        have hlo_le_hi : (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ : ℝ) ≤ (⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ : ℝ) :=
          Nat.cast_le.mpr (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 11 / 30)))
        have hl := Real.log_le_log (div_pos (lt_of_lt_of_le hlo_pos hlo_le_hi) hlo_pos) hrat
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at hl
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
        rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
        nlinarith [hl, hlog2, hlog2_lt, hlogx_big]
      calc ∑ q₁ ∈ qRange x, (1 : ℝ) / q₁
          ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ ↦ by positivity)
        _ ≤ _ := hb
        _ ≤ 2 := by
            simp only [Nat.totient_one, Nat.cast_one, one_mul]
            calc (14 / (Real.log (x : ℝ) / 4)) * (1 + Real.log _ / Real.log 2)
                ≤ (14 / (Real.log (x : ℝ) / 4)) * (Real.log (x : ℝ) / 30) :=
                  mul_le_mul_of_nonneg_left hratio (by positivity)
              _ = 56 / 30 := by field_simp [hlogx_pos.ne']; ring
              _ ≤ 2 := by norm_num
    have hhi_le_x : max ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ 1 ≤ x := max_le (Nat.floor_le_of_le (by
      exact (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num : (11 : ℝ) / 30 ≤ 1)))) (by omega)
    have hterm_q : ∀ k ∈ kRange x, ∀ r ∈ rRange x, ∀ q₁ ∈ qRange x,
        (let m₁ := k * r * q₁
         ∑ h ∈ (m₁ + m₁.totient).divisors,
           ∑ q ∈ (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h]),
             (h : ℝ) / (((k * r * q : ℕ) : ℝ) * (m₁ : ℝ))) ≤
        (Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ))) *
          ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) := by
      intro k hk r hr q₁ hq₁
      dsimp only
      let m₁ := k * r * q₁
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by have := (Finset.mem_Ioc.mp hk).1; rw [h0] at this; omega
      have hr_pos : 1 ≤ r := (Finset.mem_filter.mp hr).2.pos
      have hq₁_pos : 1 ≤ q₁ := (Finset.mem_filter.mp hq₁).2.pos
      have hm₁_pos : 1 ≤ m₁ := Nat.mul_pos (Nat.mul_pos hk_pos hr_pos) hq₁_pos
      have hm₁_le : m₁ ≤ x := by
        have hk' : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
        have hr' : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
        have hq' : (q₁ : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2).trans (Nat.floor_le (by positivity))
        have hpr : (m₁ : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := by
          dsimp [m₁]; push_cast
          calc (k : ℝ) * r * q₁ ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) * (x : ℝ) ^ ((11 : ℝ) / 30) :=
                mul_le_mul (mul_le_mul hk' hr' (by positivity) (by positivity)) hq' (by positivity) (by positivity)
            _ = (x : ℝ) ^ ((7 : ℝ) / 15) := by rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        exact_mod_cast (hpr.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))
      have hsum_h : ∀ h ∈ (m₁ + m₁.totient).divisors,
          (∑ q ∈ (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h]),
            (h : ℝ) / (((k * r * q : ℕ) : ℝ) * (m₁ : ℝ))) ≤
          (1 + Real.log (x : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) := by
        intro h hh
        have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hh) (by omega)
        have hst := sum_inv_Ioc_mod_strict_le (q₁ := q₁) (hi := ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊) (s := h) hh_pos
        have hlog_hi : Real.log ((max ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊ 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hhi_le_x)
        calc _ = (h : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) *
                  ∑ q ∈ (Finset.Ioc q₁ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter (fun q ↦ q ≡ q₁ [MOD h]), (1 : ℝ) / q := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
                dsimp [m₁]; push_cast; ring
          _ ≤ (h : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) *
                ((1 + Real.log (x : ℝ)) / (h : ℝ)) :=
              mul_le_mul_of_nonneg_left (hst.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by positivity)
          _ = (1 + Real.log (x : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) := by
              field_simp [Nat.cast_ne_zero.mpr (by omega : h ≠ 0)]
      have hτ_le : ((m₁ + m₁.totient).divisors.card : ℝ) ≤ Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100) := by
        have h2x : ((m₁ + m₁.totient : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
          have := Nat.totient_le m₁; exact_mod_cast (by omega : m₁ + m₁.totient ≤ 2 * x)
        exact (hτ (m₁ + m₁.totient) (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2x (by norm_num)) hCτ_pos.le)
      calc _ ≤ ∑ _h ∈ (m₁ + m₁.totient).divisors,
                (1 + Real.log (x : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) :=
              Finset.sum_le_sum hsum_h
        _ = ((m₁ + m₁.totient).divisors.card : ℝ) *
              ((1 + Real.log (x : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
              have := mul_le_mul_of_nonneg_right hτ_le
                (show 0 ≤ (1 + Real.log (x : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) by positivity)
              linarith
    have hk_sq : (∑ k ∈ kRange x, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩
        exact Finset.mem_Icc.mpr ⟨by omega, b⟩) (fun _ _ _ ↦ by positivity)).trans
        (sum_Icc_inv_sq_le_two _)
    have hr_sq : (∑ r ∈ rRange x, (1 : ℝ) / (r : ℝ) ^ 2) ≤ 4 * (x : ℝ) ^ (-(1 : ℝ) / 15) := by
      set r1 := ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊
      set r2 := ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊
      have hr1_ge : (x : ℝ) ^ ((1 : ℝ) / 15) / 2 ≤ (r1 : ℝ) := by
        have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 15))
        have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
        linarith
      have hr1_pos : 1 ≤ r1 := Nat.le_floor (by
        have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
        linarith)
      calc ∑ r ∈ rRange x, (1 : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Finset.Ioc r1 r2, (1 : ℝ) / (r : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
        _ ≤ 2 / (r1 : ℝ) := (sum_Ioc_inv_sq_le hr1_pos).trans
            (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        _ ≤ 2 / ((x : ℝ) ^ ((1 : ℝ) / 15) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hr1_ge
        _ = 4 * (x : ℝ) ^ (-(1 : ℝ) / 15) := by
            rw [show -(1 : ℝ) / 15 = -((1 : ℝ) / 15) by ring, Real.rpow_neg hx_pos.le]; ring
    have hfactor_le : (2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 100) *
        (x : ℝ) ^ (-(1 : ℝ) / 15) ≤ (x : ℝ) ^ (-(1 : ℝ) / 20) := by
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans_eq (Real.rpow_one 2)
      have hlog_le : 1 + Real.log (x : ℝ) ≤ 200 * (x : ℝ) ^ ((1 : ℝ) / 200) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 200))
        rw [Real.log_rpow hx_pos] at this; linarith
      have hx_tail : 400 ≤ (x : ℝ) ^ ((1 : ℝ) / 600) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        have h := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp ((1 : ℝ) / 1200 * Real.log (x : ℝ))) 2
        rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 : ℝ) / 1200 * Real.log (x : ℝ)) = (1 : ℝ) / 600 * Real.log (x : ℝ) by ring] at h
        nlinarith [hlogx_big]
      have hexp : (x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15) *
          (x : ℝ) ^ ((1 : ℝ) / 600) = (x : ℝ) ^ (-(1 : ℝ) / 20) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      have hprod : 400 * (x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15) ≤
          (x : ℝ) ^ (-(1 : ℝ) / 20) := by
        rw [← hexp]
        have hpos_p : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15) := by positivity
        calc 400 * (x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)
            = 400 * ((x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)) := by ring
          _ ≤ (x : ℝ) ^ ((1 : ℝ) / 600) * ((x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)) :=
              mul_le_mul_of_nonneg_right hx_tail hpos_p
          _ = _ := by ring
      have h2l : (2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ)) ≤ 400 * (x : ℝ) ^ ((1 : ℝ) / 200) :=
        (mul_le_mul h2_le hlog_le (by positivity) (by norm_num)).trans_eq (by ring)
      calc (2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)
          = ((2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ))) *
              ((x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)) := by ring
        _ ≤ (400 * (x : ℝ) ^ ((1 : ℝ) / 200)) *
              ((x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15)) :=
            mul_le_mul_of_nonneg_right h2l (by positivity)
        _ = 400 * (x : ℝ) ^ ((1 : ℝ) / 200) * (x : ℝ) ^ ((1 : ℝ) / 100) * (x : ℝ) ^ (-(1 : ℝ) / 15) := by ring
        _ ≤ (x : ℝ) ^ (-(1 : ℝ) / 20) := hprod
    calc _ ≤ ∑ k ∈ kRange x, ∑ r ∈ rRange x, ∑ q₁ ∈ qRange x,
              (Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ))) *
                ((1 : ℝ) / (k : ℝ) ^ 2) * ((1 : ℝ) / (r : ℝ) ^ 2) * ((1 : ℝ) / (q₁ : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun r hr ↦
              Finset.sum_le_sum fun q₁ hq₁ ↦ hterm_q k hk r hr q₁ hq₁
      _ = (Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ))) *
            ((∑ k ∈ kRange x, (1 : ℝ) / (k : ℝ) ^ 2) *
             (∑ r ∈ rRange x, (1 : ℝ) / (r : ℝ) ^ 2) *
             (∑ q₁ ∈ qRange x, (1 : ℝ) / (q₁ : ℝ))) := by
            simp_rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ ≤ (Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ))) *
            (2 * (4 * (x : ℝ) ^ (-(1 : ℝ) / 15)) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hk_sq hr_sq (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num))
                hq_sum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
              (by positivity)
      _ = 16 * Cτ * ((2 : ℝ) ^ ((1 : ℝ) / 100) * (1 + Real.log (x : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 100) *
            (x : ℝ) ^ (-(1 : ℝ) / 15)) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le]; ring
      _ ≤ 16 * Cτ * (x : ℝ) ^ (-(1 : ℝ) / 20) := mul_le_mul_of_nonneg_left hfactor_le (by positivity)
  have hlog_kill : Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 20) ≤
      (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
    have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h1 : (d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ)) ≤
        (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 20) := by
      have hdy : (d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ)) ≤
          (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 2 := by
        have hd2 : (d : ℝ) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := pow_le_pow_left₀ hd_pos_r.le hd_log 2
        have hlog2_nn : 0 ≤ Real.log (Real.log (x : ℝ)) :=
          (Real.log_pos (by linarith : (1 : ℝ) < Real.log (x : ℝ))).le
        have hyl2 : Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 2 := by
          have : (Real.log (x : ℝ)) ^ 2 = Real.log (x : ℝ) * Real.log (x : ℝ) := sq _
          rw [this]
          exact mul_le_mul hlogy_le_logx hlog2_le_logx hlog2_nn hlogx_pos.le
        calc (d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ))
            = (d : ℝ) ^ 2 * (Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ))) := by ring
          _ ≤ (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 2 :=
              mul_le_mul hd2 hyl2 (mul_nonneg hlogy_pos.le hlog2_nn) (sq_nonneg _)
      have hl2 : (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 20) := by
        have h80 : Real.log (x : ℝ) ≤ 80 * (x : ℝ) ^ ((1 : ℝ) / 80) := by
          have h' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 80))
          rw [Real.log_rpow hx_pos] at h'; linarith
        have h80sq : (Real.log (x : ℝ)) ^ 2 ≤ 6400 * (x : ℝ) ^ ((1 : ℝ) / 40) := by
          have hsq := pow_le_pow_left₀ hlogx_pos.le h80 2
          have hr : ((x : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 = (x : ℝ) ^ ((1 : ℝ) / 40) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
          calc (Real.log (x : ℝ)) ^ 2 ≤ (80 * (x : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 := hsq
            _ = 6400 * ((x : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 := by ring
            _ = 6400 * (x : ℝ) ^ ((1 : ℝ) / 40) := by rw [hr]
        have hbig : (6400 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
          have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (1 : ℝ) / 80 * Real.log (x : ℝ) + 1)
            (Real.add_one_le_exp ((1 : ℝ) / 80 * Real.log (x : ℝ))) 2
          rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 : ℝ) / 80 * Real.log (x : ℝ)) = (1 : ℝ) / 40 * Real.log (x : ℝ) by ring] at h
          have h100 : (1000 : ℝ) ≤ (1 : ℝ) / 80 * Real.log (x : ℝ) + 1 := by linarith [hlogx_big]
          exact (by norm_num : (6400 : ℝ) ≤ 1000 ^ 2).trans ((pow_le_pow_left₀ (by norm_num) h100 2).trans h)
        have hsplit : (x : ℝ) ^ ((1 : ℝ) / 20) = (x : ℝ) ^ ((1 : ℝ) / 40) * (x : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        rw [hsplit]
        exact h80sq.trans (mul_le_mul_of_nonneg_right hbig (Real.rpow_pos_of_pos hx_pos _).le)
      exact hdy.trans (mul_le_mul_of_nonneg_left hl2 (sq_nonneg _))
    rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring, Real.rpow_neg hx_pos.le,
      show Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) * ((x : ℝ) ^ ((1 : ℝ) / 20))⁻¹ =
        Real.log (Real.log (x : ℝ)) / (Real.log (yFn x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20)) by ring,
      div_le_div_iff₀ (mul_pos hlogy_pos (Real.rpow_pos_of_pos hx_pos _))
        (sq_pos_of_pos (mul_pos hd_pos_r hlogy_pos))]
    calc Real.log (Real.log (x : ℝ)) * ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2
        = Real.log (yFn x : ℝ) * ((d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ))) := by ring
      _ ≤ Real.log (yFn x : ℝ) * ((Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left h1 hlogy_pos.le
      _ = (Real.log (x : ℝ)) ^ 2 * (Real.log (yFn x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20)) := by ring
  calc _ ≤ 2 * ∑ mm ∈ S_lt, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) := hsym
    _ ≤ 2 * ((Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
          (16 * Cτ * (x : ℝ) ^ (-(1 : ℝ) / 20))) :=
        mul_le_mul_of_nonneg_left (hS_lt_le.trans (mul_le_mul_of_nonneg_left (hS_lt_inj.trans hinner_sum)
          (div_nonneg (mul_nonneg (Real.exp_pos _).le
            (Real.log_pos (by linarith only [hlogx_big] : (1 : ℝ) < Real.log (x : ℝ))).le) hlogy_pos.le))) (by norm_num)
    _ = (32 * Cτ * Real.exp 1) * (Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 20)) := by ring
    _ ≤ (32 * Cτ * Real.exp 1) * ((Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_kill (by positivity)
    _ = (32 * Cτ * Real.exp 1) * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by ring

/-- Shared quadratic-root helper for `W₂` and `W₃`. -/
private noncomputable def quadSolSet (m₁ k h : ℕ) : Finset (ZMod (ceilSqrt h)) :=
  if hh : 1 ≤ h then
    haveI : NeZero h := ⟨by omega⟩
    let u : ZMod h := (m₁ : ZMod h) * (k : ZMod h)⁻¹
    let v : ZMod h := u + 1 + (m₁ : ZMod h) * (k.totient : ZMod h)⁻¹
    ((Finset.univ : Finset (ZMod h)).filter (fun t ↦ t ^ 2 - v * t + u = 0)).image
      (ZMod.castHom (ceilSqrt_dvd hh) (ZMod (ceilSqrt h)))
  else ∅

private noncomputable def aResQ (m₁ k r h : ℕ) : ℕ :=
  ((m₁ : ZMod h) * ((k * r : ℕ) : ZMod h)⁻¹).val

private lemma quad_props_of_offDiag {x d m m₁ k r q : ℕ}
    (hx : 2 ^ 120 ≤ x) (hy16 : 16 ≤ yFn x)
    (hm : m ∈ Bd x d) (hm₁ : m₁ ∈ Bd x d)
    (hk : k ∈ kRange x) (hr : r ∈ rRange x) (hq : q ∈ qRange x)
    (hm_eq : m = k * r * q)
    (hdiv_c : (d * hval_eq d m m₁) ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs) :
    let h := hval_eq d m m₁
    1 ≤ h ∧ Odd h ∧ (∀ p : ℕ, p.Prime → p ∣ h → yFn x < p) ∧
    h ∣ m₁ + m₁.totient ∧
    k.Coprime h ∧ k.totient.Coprime h ∧ r.Coprime h ∧ q.Coprime h ∧
    (quadSolSet m₁ k h).card ≤ h.divisors.card ∧
    (r : ZMod (ceilSqrt h)) ∈ quadSolSet m₁ k h ∧
    q ≡ aResQ m₁ k r h [MOD h] := by
  classical
  have hm_G := (Finset.mem_filter.mp hm).1
  have hm₁_G := (Finset.mem_filter.mp hm₁).1
  have hm_d := (Finset.mem_filter.mp hm).2
  have hm₁_d := (Finset.mem_filter.mp hm₁).2
  have ⟨_, hh_pos, hh_odd, hdh, _, hh_rough, _, _, _⟩ := h_def_props hx hy16 hm_G hm₁_G (hm_d.trans hm₁_d.symm)
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h522, _, _, _⟩ := goodM_props hx hm_G
  let h := hval_eq d m m₁
  rw [hm_d] at hh_pos hh_odd hdh hh_rough
  change 1 ≤ h at hh_pos
  change Odd h at hh_odd
  change d * h = Nat.gcd (m + m.totient) (m₁ + m₁.totient) at hdh
  change ∀ p : ℕ, p.Prime → p ∣ h → yFn x < p at hh_rough
  have hh_dvd_m : h ∣ m + m.totient := (dvd_mul_left h d).trans (hdh.symm ▸ Nat.gcd_dvd_left _ _)
  have hh_dvd_m₁ : h ∣ m₁ + m₁.totient := (dvd_mul_left h d).trans (hdh.symm ▸ Nat.gcd_dvd_right _ _)
  have hcop_m : m.Coprime h := Nat.coprime_of_dvd fun p hp hpm hph ↦ by
    have := hh_rough p hp hph
    have := h522 p hp hpm ((Nat.dvd_add_right hpm).mp (hph.trans hh_dvd_m))
    omega
  have hcop_phi : m.totient.Coprime h := Nat.coprime_of_dvd fun p hp hpt hph ↦ by
    have := hh_rough p hp hph
    have := h522 p hp ((Nat.dvd_add_left hpt).mp (hph.trans hh_dvd_m)) hpt
    omega
  have hk_cop : k.Coprime h := hcop_m.coprime_dvd_left ⟨r * q, by rw [hm_eq]; ring⟩
  have hr_cop : r.Coprime h := hcop_m.coprime_dvd_left ⟨k * q, by rw [hm_eq]; ring⟩
  have hq_cop : q.Coprime h := hcop_m.coprime_dvd_left ⟨k * r, by rw [hm_eq]; ring⟩
  have hkt_cop : k.totient.Coprime h :=
    hcop_phi.coprime_dvd_left (totient_dvd_totient_of_dvd ⟨r * q, by rw [hm_eq]; ring⟩)
  have hcard : (quadSolSet m₁ k h).card ≤ h.divisors.card := by
    have : NeZero h := ⟨by omega⟩
    have hqd : quadSolSet m₁ k h =
        ((Finset.univ : Finset (ZMod h)).filter (fun t ↦
          t ^ 2 - ((m₁ : ZMod h) * (k : ZMod h)⁻¹ + 1 + (m₁ : ZMod h) * (k.totient : ZMod h)⁻¹) * t +
            (m₁ : ZMod h) * (k : ZMod h)⁻¹ = 0)).image
          (ZMod.castHom (ceilSqrt_dvd hh_pos) (ZMod (ceilSqrt h))) := by
      dsimp only [quadSolSet]; exact dite_eq_left hh_pos
    rw [hqd]
    exact (card_quad_roots_proj_le hh_pos hh_odd _ _).trans
      (two_pow_card_primeFactors_le_card_divisors hh_pos)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hk_hi : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
  have hr_lo : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1)
  have hr_hi : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
  have hq_lo : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by have := (Finset.mem_Ioc.mp hk).1; rw [h0] at this; omega
  have hkr_lt_q : k * r < q := by
    have h1 : ((k * r : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
      push_cast
      calc (k : ℝ) * r ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) :=
          mul_le_mul hk_hi hr_hi (by positivity) (by positivity)
        _ = (x : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
    have h2 : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact_mod_cast (by linarith : ((k * r : ℕ) : ℝ) < q)
  have hk_lt_r : k < r := by
    have h2 : (x : ℝ) ^ ((1 : ℝ) / 60) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact_mod_cast (by linarith : (k : ℝ) < r)
  have htot_m : m.totient = k.totient * (r - 1) * (q - 1) := by
    rw [hm_eq, Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr
      fun hd ↦ by have := Nat.le_of_dvd (Nat.mul_pos hk_pos hr_pr.pos) hd; omega).symm),
      Nat.totient_prime hq_pr,
      Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hr_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd hk_pos hd; omega).symm),
      Nat.totient_prime hr_pr]
  have hhc : (h : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact (dvd_mul_left h d).trans hdiv_c
  have hm_congr : (m : ZMod h) = (m₁ : ZMod h) := by
    have hd : (h : ℤ) ∣ (m : ℤ) - (m₁ : ℤ) := by
      have : (m : ℤ) - (m₁ : ℤ) =
          (((m + m.totient : ℕ) : ℤ) - ((m₁ + m₁.totient : ℕ) : ℤ)) -
            ((m.totient : ℤ) - (m₁.totient : ℤ)) := by push_cast; ring
      rw [this]; exact dvd_sub (dvd_sub (Int.natCast_dvd_natCast.mpr hh_dvd_m)
        (Int.natCast_dvd_natCast.mpr hh_dvd_m₁)) hhc
    rw [← sub_eq_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((m : ℤ) - (m₁ : ℤ)) h).mpr hd
  have hphi_congr : (m.totient : ZMod h) = -(m₁ : ZMod h) := by
    have h1 : (m.totient : ZMod h) = (m₁.totient : ZMod h) := by
      rw [← sub_eq_zero]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.totient : ℤ) - (m₁.totient : ℤ)) h).mpr hhc
    have h2 : (m₁ : ZMod h) + (m₁.totient : ZMod h) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (m₁ + m₁.totient) h).mpr hh_dvd_m₁
      simpa [Nat.cast_add] using this
    rw [h1]; linear_combination h2
  have hk_unit : IsUnit (k : ZMod h) := (ZMod.isUnit_iff_coprime k h).mpr hk_cop
  have hkt_unit : IsUnit (k.totient : ZMod h) := (ZMod.isUnit_iff_coprime k.totient h).mpr hkt_cop
  have hkr_unit : IsUnit ((k * r : ℕ) : ZMod h) := (ZMod.isUnit_iff_coprime (k * r) h).mpr (hk_cop.mul_left hr_cop)
  have hqr_eq : (r : ZMod h) * (q : ZMod h) = (m₁ : ZMod h) * (k : ZMod h)⁻¹ := by
    have h1 : (k : ZMod h) * ((r : ZMod h) * (q : ZMod h)) = (m₁ : ZMod h) := by
      rw [← hm_congr, hm_eq]; push_cast; ring
    have hinv : (k : ZMod h)⁻¹ * (k : ZMod h) = 1 := by
      rcases hk_unit with ⟨u, hu⟩; rw [← hu, ZMod.inv_coe_unit]; simp
    calc (r : ZMod h) * (q : ZMod h) = 1 * ((r : ZMod h) * (q : ZMod h)) := (one_mul _).symm
      _ = ((k : ZMod h)⁻¹ * (k : ZMod h)) * ((r : ZMod h) * (q : ZMod h)) := by rw [hinv]
      _ = (m₁ : ZMod h) * (k : ZMod h)⁻¹ := by rw [mul_assoc, h1, mul_comm]
  have hsum_eq : (r : ZMod h) + (q : ZMod h) =
      (m₁ : ZMod h) * (k : ZMod h)⁻¹ + 1 + (m₁ : ZMod h) * (k.totient : ZMod h)⁻¹ := by
    have h1 : (k.totient : ZMod h) * (((r : ZMod h) - 1) * ((q : ZMod h) - 1)) = -(m₁ : ZMod h) := by
      rw [← hphi_congr, htot_m]; push_cast [hr_pr.pos, hq_pr.pos]; ring
    have hinv : (k.totient : ZMod h)⁻¹ * (k.totient : ZMod h) = 1 := by
      rcases hkt_unit with ⟨u, hu⟩; rw [← hu, ZMod.inv_coe_unit]; simp
    have h2 : ((r : ZMod h) - 1) * ((q : ZMod h) - 1) = -(m₁ : ZMod h) * (k.totient : ZMod h)⁻¹ := by
      calc ((r : ZMod h) - 1) * ((q : ZMod h) - 1)
          = ((k.totient : ZMod h)⁻¹ * (k.totient : ZMod h)) * (((r : ZMod h) - 1) * ((q : ZMod h) - 1)) := by
              rw [hinv, one_mul]
        _ = -(m₁ : ZMod h) * (k.totient : ZMod h)⁻¹ := by rw [mul_assoc, h1, mul_comm]
    linear_combination -h2 + hqr_eq
  have hr_mem : (r : ZMod (ceilSqrt h)) ∈ quadSolSet m₁ k h := by
    have : NeZero h := ⟨by omega⟩
    dsimp [quadSolSet]; rw [dite_eq_left hh_pos]
    refine Finset.mem_image.mpr ⟨(r : ZMod h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [← hsum_eq, ← hqr_eq]; ring
  have hq_mod : q ≡ aResQ m₁ k r h [MOD h] := by
    have h1 : ((k * r : ℕ) : ZMod h) * (q : ZMod h) = (m₁ : ZMod h) := by
      rw [← hm_congr, hm_eq]; push_cast; ring
    have hinv : ((k * r : ℕ) : ZMod h)⁻¹ * ((k * r : ℕ) : ZMod h) = 1 := by
      rcases hkr_unit with ⟨u, hu⟩; rw [← hu, ZMod.inv_coe_unit]; simp
    have hqz : (q : ZMod h) = (m₁ : ZMod h) * ((k * r : ℕ) : ZMod h)⁻¹ := by
      calc (q : ZMod h) = (((k * r : ℕ) : ZMod h)⁻¹ * ((k * r : ℕ) : ZMod h)) * (q : ZMod h) := by
              rw [hinv, one_mul]
        _ = (m₁ : ZMod h) * ((k * r : ℕ) : ZMod h)⁻¹ := by rw [mul_assoc, h1, mul_comm]
    have : NeZero h := ⟨by omega⟩
    have heq_z : (q : ZMod h) = (aResQ m₁ k r h : ZMod h) := by
      rw [hqz]; dsimp [aResQ]; exact (ZMod.natCast_zmod_val _).symm
    exact (ZMod.natCast_eq_natCast_iff q (aResQ m₁ k r h) h).mp heq_z
  exact ⟨hh_pos, hh_odd, hh_rough, hh_dvd_m₁, hk_cop, hkt_cop, hr_cop, hq_cop, hcard, hr_mem, hq_mod⟩

/-- Helper: `s / φ(s) ≤ 2 * exp C₀` for any `s ∣ m₁ + φ(m₁)` with `isGood54 x m₁`. -/
private lemma div_totient_le_of_dvd_good54 {x m₁ s : ℕ} (hm₁_pos : 1 ≤ m₁) (hs : 1 ≤ s)
    (hdvd : s ∣ m₁ + m₁.totient) (h54 : isGood54 x m₁) :
    (s : ℝ) / (s.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) := by
  have hsub : s.primeFactors ⊆ (m₁ + m₁.totient).primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hdvd, by omega⟩
  calc (s : ℝ) / (s.totient : ℝ)
      ≤ 2 * ∏ p ∈ s.primeFactors, (1 + 1 / (p : ℝ)) := div_totient_le_two_mul_prod_one_add_inv hs
    _ ≤ 2 * Real.exp (∑ p ∈ s.primeFactors, (1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left prod_one_add_inv_le_exp (by norm_num)
    _ ≤ 2 * Real.exp (∑ p ∈ (m₁ + m₁.totient).primeFactors, (1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)))
          (by norm_num)
    _ ≤ 2 * Real.exp (C0 : ℝ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h54) (by norm_num)

/-- Helper: Brun–Titchmarsh bound for `∑_{q ∈ qRange x, q ≡ a [MOD s]} 1 / q` whenever `1 ≤ s ≤ x^{3/10}`. -/
private lemma sum_qRange_inv_mod_le {x s a : ℕ}
    (hx : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x)
    (hs : 1 ≤ s) (hs_hi : (s : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 10)) :
    (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ a [MOD s]), (1 : ℝ) / q) ≤
      (14 / (s.totient : ℝ)) := by
  have ⟨hx120, hlogx_big, _⟩ := large_x_basic hx
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  by_cases hcop : a.Coprime s
  · set q₁ := ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊
    set q₂ := ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊
    have hq₁_ge : (x : ℝ) ^ ((7 : ℝ) / 20) / 2 ≤ (q₁ : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((7 : ℝ) / 20))
      have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
      linarith
    have h2s_le : 2 * s ≤ q₁ := by
      have h1 : 4 * (x : ℝ) ^ ((3 : ℝ) / 10) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
        have hx20 : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 20 * Real.log (x : ℝ))]
        have heq : (x : ℝ) ^ ((7 : ℝ) / 20) = (x : ℝ) ^ ((3 : ℝ) / 10) * (x : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [show (0 : ℝ) < (x : ℝ) ^ ((3 : ℝ) / 10) by positivity]
      exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) ≤ (q₁ : ℝ))
    have hL : Real.log (x : ℝ) / 25 ≤ Real.log ((q₁ : ℝ) / (s : ℝ)) := by
      have hrat : (x : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ (q₁ : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (x : ℝ) ^ ((7 : ℝ) / 20) = (x : ℝ) ^ ((1 : ℝ) / 20) * (x : ℝ) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [hq₁_ge, hs_hi, show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 20) by positivity]
      have hl := Real.log_le_log (by positivity) hrat
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
      linarith [Real.log_two_lt_d9, hlogx_big]
    have hratio : 1 + Real.log ((q₂ : ℝ) / (q₁ : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 25 := by
      have hq₂_le : (q₂ : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) := Nat.floor_le (by positivity)
      have hrat : (q₂ : ℝ) / (q₁ : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
        calc _ ≤ (x : ℝ) ^ ((11 : ℝ) / 30) / ((x : ℝ) ^ ((7 : ℝ) / 20) / 2) :=
              div_le_div₀ (by positivity) hq₂_le (by positivity) hq₁_ge
          _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
              rw [show (x : ℝ) ^ ((11 : ℝ) / 30) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((7 : ℝ) / 20) by
                rw [← Real.rpow_add hx_pos]; norm_num]; field_simp
      have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith [hq₁_ge, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 20) by positivity]
      have hq₁_le_q₂ : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 11 / 30)))
      have hl := Real.log_le_log (div_pos (lt_of_lt_of_le hq₁_pos hq₁_le_q₂) hq₁_pos) hrat
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at hl
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
      nlinarith [hl, hlog2, hlog2_lt, hlogx_big]
    have hb := sum_prime_inv_Ioc_modEq_le_of_log_ge hs hcop h2s_le
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 11 / 30)))
      (by linarith) hL
    have hflt_eq : (qRange x).filter (fun q ↦ q ≡ a [MOD s]) =
        (Finset.Ioc q₁ q₂).filter (fun q ↦ q.Prime ∧ q ≡ a [MOD s]) := by
      ext q; simp only [qRange, q₁, q₂, Finset.mem_filter, and_assoc]
    rw [hflt_eq]
    calc _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 25))) * (1 + Real.log ((q₂ : ℝ) / (q₁ : ℝ)) / Real.log 2) := hb
      _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 25))) * (Real.log (x : ℝ) / 25) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 14 / (s.totient : ℝ) := by field_simp [show (0 : ℝ) < s.totient by positivity, show (0 : ℝ) < Real.log (x : ℝ) by linarith]
  · have hempty : (qRange x).filter (fun q ↦ q ≡ a [MOD s]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqR, hmod⟩
      have hq_pr := (Finset.mem_filter.mp hqR).2
      have hq_gt_s : s < q := by
        have h1 : (x : ℝ) ^ ((3 : ℝ) / 10) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
        have h2 : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqR).1).1)
        exact_mod_cast (by linarith : (s : ℝ) < q)
      have hq_cop : q.Coprime s := (Nat.Prime.coprime_iff_not_dvd hq_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd hs hd; omega
      have hcop' : a.Coprime s := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % s = q % s from hmod.symm,
          ← Nat.gcd_rec, Nat.gcd_comm]
        exact hq_cop.gcd_eq_one
      exact hcop hcop'
    rw [hempty, Finset.sum_empty]; positivity

/-- Helper: Brun–Titchmarsh bound for `∑_{q ∈ qRange x, q ≡ a [MOD s]} 1 / q` when `1 ≤ s ≤ x^{1/3}`
(used in `W₂` where `h ≤ x^{1/3}` and `q > x^{7/20}`!). -/
private lemma sum_qRange_inv_mod_le_wide {x s a : ℕ}
    (hx : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x)
    (hs : 1 ≤ s) (hs_hi : (s : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)) :
    (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ a [MOD s]), (1 : ℝ) / q) ≤
      (42 / (s.totient : ℝ)) := by
  have ⟨_, hlogx_big, _⟩ := large_x_basic hx
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by
    have : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx; omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by
    have : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx; exact_mod_cast (by omega : 1 ≤ x)
  by_cases hcop : a.Coprime s
  · set q₁ := ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊
    set q₂ := ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊
    have hq₁_ge : (x : ℝ) ^ ((7 : ℝ) / 20) / 2 ≤ (q₁ : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((7 : ℝ) / 20))
      have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
      linarith
    have h2s_le : 2 * s ≤ q₁ := by
      have hx60 : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 60 * Real.log (x : ℝ))]
      have heq : (x : ℝ) ^ ((7 : ℝ) / 20) = (x : ℝ) ^ ((1 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 60) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      exact_mod_cast (by push_cast; nlinarith [show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 3) by positivity] : ((2 * s : ℕ) : ℝ) ≤ (q₁ : ℝ))
    have hL : Real.log (x : ℝ) / 75 ≤ Real.log ((q₁ : ℝ) / (s : ℝ)) := by
      have hrat : (x : ℝ) ^ ((1 : ℝ) / 60) / 2 ≤ (q₁ : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (x : ℝ) ^ ((7 : ℝ) / 20) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [hq₁_ge, hs_hi, show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 60) by positivity]
      have hl := Real.log_le_log (by positivity) hrat
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
      linarith [Real.log_two_lt_d9, hlogx_big]
    have hratio : 1 + Real.log ((q₂ : ℝ) / (q₁ : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 25 := by
      have hq₂_le : (q₂ : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) := Nat.floor_le (by positivity)
      have hrat : (q₂ : ℝ) / (q₁ : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
        calc _ ≤ (x : ℝ) ^ ((11 : ℝ) / 30) / ((x : ℝ) ^ ((7 : ℝ) / 20) / 2) :=
              div_le_div₀ (by positivity) hq₂_le (by positivity) hq₁_ge
          _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
              rw [show (x : ℝ) ^ ((11 : ℝ) / 30) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((7 : ℝ) / 20) by
                rw [← Real.rpow_add hx_pos]; norm_num]; field_simp
      have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith [hq₁_ge, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 20) by positivity]
      have hq₁_le_q₂ : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 11 / 30)))
      have hl := Real.log_le_log (div_pos (lt_of_lt_of_le hq₁_pos hq₁_le_q₂) hq₁_pos) hrat
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at hl
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
      nlinarith [hl, hlog2, hlog2_lt, hlogx_big]
    have hb := sum_prime_inv_Ioc_modEq_le_of_log_ge hs hcop h2s_le
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 11 / 30)))
      (by linarith) hL
    have hflt_eq : (qRange x).filter (fun q ↦ q ≡ a [MOD s]) =
        (Finset.Ioc q₁ q₂).filter (fun q ↦ q.Prime ∧ q ≡ a [MOD s]) := by
      ext q; simp only [qRange, q₁, q₂, Finset.mem_filter, and_assoc]
    rw [hflt_eq]
    calc _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 75))) * (1 + Real.log ((q₂ : ℝ) / (q₁ : ℝ)) / Real.log 2) := hb
      _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 75))) * (Real.log (x : ℝ) / 25) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 42 / (s.totient : ℝ) := by field_simp [show (0 : ℝ) < s.totient by positivity, show (0 : ℝ) < Real.log (x : ℝ) by linarith]; ring
  · have hempty : (qRange x).filter (fun q ↦ q ≡ a [MOD s]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqR, hmod⟩
      have hq_pr := (Finset.mem_filter.mp hqR).2
      have hq_gt_s : s < q := by
        have h1 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
        have h2 : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqR).1).1)
        exact_mod_cast (by linarith : (s : ℝ) < q)
      have hq_cop : q.Coprime s := (Nat.Prime.coprime_iff_not_dvd hq_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd hs hd; omega
      have hcop' : a.Coprime s := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % s = q % s from hmod.symm,
          ← Nat.gcd_rec, Nat.gcd_comm]
        exact hq_cop.gcd_eq_one
      exact hcop hcop'
    rw [hempty, Finset.sum_empty]; positivity

/-- Helper: Brun–Titchmarsh bound for `∑_{r ∈ rRange x, r ≡ b [MOD s]} 1 / r` when `1 ≤ s ≤ x^{1/20}`. -/
private lemma sum_rRange_inv_mod_le {x s b : ℕ}
    (hx : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x)
    (hs : 1 ≤ s) (hs_hi : (s : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20)) :
    (∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b [MOD s]), (1 : ℝ) / r) ≤
      (42 / (s.totient : ℝ)) := by
  have ⟨_, hlogx_big, _⟩ := large_x_basic hx
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by
    have : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx; omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by
    have : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx; exact_mod_cast (by omega : 1 ≤ x)
  by_cases hcop : b.Coprime s
  · set r₁ := ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊
    set r₂ := ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊
    have hr₁_ge : (x : ℝ) ^ ((1 : ℝ) / 15) / 2 ≤ (r₁ : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 15))
      have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
      linarith
    have h2s_le : 2 * s ≤ r₁ := by
      have hx60 : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 60 * Real.log (x : ℝ))]
      have heq : (x : ℝ) ^ ((1 : ℝ) / 15) = (x : ℝ) ^ ((1 : ℝ) / 20) * (x : ℝ) ^ ((1 : ℝ) / 60) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      exact_mod_cast (by push_cast; nlinarith [show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 20) by positivity] : ((2 * s : ℕ) : ℝ) ≤ (r₁ : ℝ))
    have hL : Real.log (x : ℝ) / 75 ≤ Real.log ((r₁ : ℝ) / (s : ℝ)) := by
      have hrat : (x : ℝ) ^ ((1 : ℝ) / 60) / 2 ≤ (r₁ : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (x : ℝ) ^ ((1 : ℝ) / 15) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [hr₁_ge, hs_hi, show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 60) by positivity]
      have hl := Real.log_le_log (by positivity) hrat
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
      linarith [Real.log_two_lt_d9, hlogx_big]
    have hratio : 1 + Real.log ((r₂ : ℝ) / (r₁ : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 25 := by
      have hr₂_le : (r₂ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) := Nat.floor_le (by positivity)
      have hrat : (r₂ : ℝ) / (r₁ : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
        calc _ ≤ (x : ℝ) ^ ((1 : ℝ) / 12) / ((x : ℝ) ^ ((1 : ℝ) / 15) / 2) :=
              div_le_div₀ (by positivity) hr₂_le (by positivity) hr₁_ge
          _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 60) := by
              rw [show (x : ℝ) ^ ((1 : ℝ) / 12) = (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 15) by
                rw [← Real.rpow_add hx_pos]; norm_num]; field_simp
      have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by linarith [hr₁_ge, show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) by positivity]
      have hr₁_le_r₂ : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (1 : ℝ) / 15 ≤ 1 / 12)))
      have hl := Real.log_le_log (div_pos (lt_of_lt_of_le hr₁_pos hr₁_le_r₂) hr₁_pos) hrat
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at hl
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_lt : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
      nlinarith [hl, hlog2, hlog2_lt, hlogx_big]
    have hb := sum_prime_inv_Ioc_modEq_le_of_log_ge hs hcop h2s_le
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (1 : ℝ) / 15 ≤ 1 / 12)))
      (by linarith) hL
    have hflt_eq : (rRange x).filter (fun r ↦ r ≡ b [MOD s]) =
        (Finset.Ioc r₁ r₂).filter (fun r ↦ r.Prime ∧ r ≡ b [MOD s]) := by
      ext r; simp only [rRange, r₁, r₂, Finset.mem_filter, and_assoc]
    rw [hflt_eq]
    calc _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 75))) * (1 + Real.log ((r₂ : ℝ) / (r₁ : ℝ)) / Real.log 2) := hb
      _ ≤ (14 / ((s.totient : ℝ) * (Real.log (x : ℝ) / 75))) * (Real.log (x : ℝ) / 25) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 42 / (s.totient : ℝ) := by field_simp [show (0 : ℝ) < s.totient by positivity, show (0 : ℝ) < Real.log (x : ℝ) by linarith]; ring
  · have hempty : (rRange x).filter (fun r ↦ r ≡ b [MOD s]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hmod⟩
      have hr_pr := (Finset.mem_filter.mp hrR).2
      have hr_gt_s : s < r := by
        have h1 : (x : ℝ) ^ ((1 : ℝ) / 20) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
        have h2 : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hrR).1).1)
        exact_mod_cast (by linarith : (s : ℝ) < r)
      have hr_cop : r.Coprime s := (Nat.Prime.coprime_iff_not_dvd hr_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd hs hd; omega
      have hcop' : b.Coprime s := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show b % s = r % s from hmod.symm,
          ← Nat.gcd_rec, Nat.gcd_comm]
        exact hr_cop.gcd_eq_one
      exact hcop hcop'
    rw [hempty, Finset.sum_empty]; positivity

/-- Bound on `W₂` (`x^{1/20} < h ≤ x^{1/3}`). -/
private lemma exists_W2_le :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ x d : ℕ, X₀ ≤ x → 1 ≤ d → (d : ℝ) ≤ Real.log (x : ℝ) →
      (∑ mm ∈ (offDiag x d).filter (fun mm ↦
        (x : ℝ) ^ ((1 : ℝ) / 20) < (hval_eq d mm.1 mm.2 : ℝ) ∧
        (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)),
        ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))) ≤
        C * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
  classical
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := exists_card_divisors_le_rpow
  obtain ⟨XM, hM_triv⟩ := exists_Mfactor_trivial_le
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  let C₂ : ℝ := 4000 * Cτ ^ 2 * Real.exp (C0 + 1)
  let X₀ := max (max (max XM Xy) (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊
  refine ⟨C₂, X₀, by positivity, fun x d hx hd hd_log ↦ ?_⟩
  have hx120 : 2 ^ 120 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxM : XM ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxy : Xy ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_basic : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x :=
    max_le hx120 ((le_max_right _ _).trans hx)
  have ⟨_, hlogx_big, _⟩ := large_x_basic hx_basic
  have ⟨hy16, _, hy_hi, _⟩ := hY x hxy
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlogy_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
  have hlogy_le_logx : Real.log (yFn x : ℝ) ≤ Real.log (x : ℝ) := by
    have hlog2_pos : 0 ≤ Real.log (Real.log (x : ℝ)) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < Real.log (x : ℝ)); linarith
    have h1 : (yFn x : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
      hy_hi.trans (div_le_self hlog2_pos (by linarith))
    have h2 : Real.log (Real.log (x : ℝ)) ≤ (x : ℝ) := by
      have h2a := Real.log_le_sub_one_of_pos hlogx_pos
      have h2b := Real.log_le_sub_one_of_pos hx_pos
      linarith
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < yFn x)) (h1.trans h2)
  let S₂ := (offDiag x d).filter (fun mm ↦
    (x : ℝ) ^ ((1 : ℝ) / 20) < (hval_eq d mm.1 mm.2 : ℝ) ∧
    (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3))
  let Big := (Bd x d).sigma fun m₁ ↦ (kRange x).sigma fun k ↦
    ((m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
      Odd h ∧ (x : ℝ) ^ ((1 : ℝ) / 20) < (h : ℝ) ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3))).sigma fun h ↦
      (quadSolSet m₁ k h).sigma fun b₀ ↦
        ((rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h])).sigma fun r ↦
          (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h])
  let termVal (mm : ℕ × ℕ) : ℝ := (hval_eq d mm.1 mm.2 : ℝ) / ((mm.1 : ℝ) * (mm.2 : ℝ))
  let bigVal (z : (m₁ : ℕ) × (k : ℕ) × (h : ℕ) × (b₀ : ZMod (ceilSqrt h)) × (r : ℕ) × ℕ) : ℝ :=
    (z.2.2.1 : ℝ) / ((z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2.2.2.1 : ℝ) * (z.2.2.2.2.2 : ℝ))
  have hS₂_M : ∑ mm ∈ S₂, ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
      (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * ∑ mm ∈ S₂, termVal mm := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨m, m₁⟩ hmm ↦ ?_
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hmm).1 with ⟨hprod, hphi, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hm_B, hm₁_B⟩
    have ⟨_, _, _, _, _, _, _, _, hm_hi, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm_B).1
    have ⟨_, _, _, _, _, _, _, _, hm₁_hi, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm₁_B).1
    have hM := hM_triv x hxM m m₁
      (by exact_mod_cast hm_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))
      (by exact_mod_cast hm₁_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num))) hphi
    dsimp [termVal]
    rw [show (hval_eq d m m₁ : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ)) =
      Mfactor x m m₁ * ((hval_eq d m m₁ : ℝ) / ((m : ℝ) * (m₁ : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hS₂_big : ∑ mm ∈ S₂, termVal mm ≤ ∑ z ∈ Big, bigVal z := by
    let toPair (z : (m₁ : ℕ) × (k : ℕ) × (h : ℕ) × (b₀ : ZMod (ceilSqrt h)) × (r : ℕ) × ℕ) : ℕ × ℕ :=
      (z.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2, z.1)
    have hfiber : ∀ mm ∈ S₂, ∃ z ∈ Big, toPair z = mm ∧ termVal mm ≤ bigVal z := by
      intro ⟨m, m₁⟩ hmm
      rcases Finset.mem_filter.mp hmm with ⟨hoff, hlo_h, hhi_h⟩
      rcases Finset.mem_filter.mp hoff with ⟨hprod, _, hdivc⟩
      rcases Finset.mem_product.mp hprod with ⟨hm_B, hm₁_B⟩
      obtain ⟨k, hk, r, hr, q, hq, hm_eq, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        goodM_props hx120 (Finset.mem_filter.mp hm_B).1
      obtain ⟨hh_pos, hh_odd, _, hh_dvd, _, _, _, _, _, hr_mem, hq_mod⟩ :=
        quad_props_of_offDiag hx120 hy16 hm_B hm₁_B hk hr hq hm_eq hdivc
      set h := hval_eq d m m₁
      have : NeZero (ceilSqrt h) := ⟨(ceilSqrt_pos h).ne'⟩
      have hr_mod : r ≡ ((r : ZMod (ceilSqrt h))).val [MOD ceilSqrt h] :=
        (ZMod.natCast_eq_natCast_iff r ((r : ZMod (ceilSqrt h))).val (ceilSqrt h)).mp
          (ZMod.natCast_zmod_val _).symm
      have hm₁_pos : 1 ≤ m₁ := by
        obtain ⟨_, _, _, _, _, _, _, h3, _, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm₁_B).1
        omega
      refine ⟨⟨m₁, k, h, (r : ZMod (ceilSqrt h)), r, q⟩,
        Finset.mem_sigma.mpr ⟨hm₁_B, Finset.mem_sigma.mpr ⟨hk, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh_dvd, by dsimp only; omega⟩, hh_odd, hlo_h, hhi_h⟩,
           Finset.mem_sigma.mpr ⟨hr_mem, Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨hr, hr_mod⟩, Finset.mem_filter.mpr ⟨hq, hq_mod⟩⟩⟩⟩⟩⟩,
        by dsimp [toPair]; dsimp only at hm_eq; rw [hm_eq],
        by change (h : ℝ) / ((m : ℝ) * (m₁ : ℝ)) ≤ (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ))
           dsimp only at hm_eq
           rw [show (m : ℝ) = (k : ℝ) * (r : ℝ) * (q : ℝ) by exact_mod_cast hm_eq]
           exact le_of_eq (by ring)⟩
    exact sum_le_sum_of_fiber (toPair := toPair) (fun _ _ ↦ by dsimp [bigVal]; positivity) hfiber
  -- Evaluate `∑ z ∈ Big, bigVal z`!
  have hBig_le : ∑ z ∈ Big, bigVal z ≤
      4000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ (-(1 : ℝ) / 200) := by
    dsimp [Big, bigVal]; simp_rw [Finset.sum_sigma]
    have hr_bound : ∀ (h : ℕ) (b₀ : ZMod (ceilSqrt h)), (x : ℝ) ^ ((1 : ℝ) / 20) < (h : ℝ) →
        (∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]), (1 : ℝ) / (r : ℝ)) ≤
          3 * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) := by
      intro h b₀ hh_lo
      have hh_pos : 1 ≤ h := by
        have : (0 : ℝ) < h := lt_trans (by positivity) hh_lo; exact_mod_cast this
      have hcs_ge : (x : ℝ) ^ ((1 : ℝ) / 40) ≤ (ceilSqrt h : ℝ) := by
        have hsq : (h : ℝ) ≤ (ceilSqrt h : ℝ) ^ 2 := by exact_mod_cast le_ceilSqrt_sq hh_pos
        have h1 : ((x : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 = (x : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        nlinarith [show (0 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40) by positivity, show (0 : ℝ) ≤ (ceilSqrt h : ℝ) by positivity]
      have hsub : (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]) ⊆
          (Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊ ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊).filter
            (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]) := fun r hr ↦ by
        rcases Finset.mem_filter.mp hr with ⟨hR, hm⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, hm⟩
      have hb := sum_inv_Ioc_mod_le (lo := ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊)
        (hi := ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊) (s := ceilSqrt h) (a := b₀.val) (ceilSqrt_pos h)
      have hhead : (1 : ℝ) / ((⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊ + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (-(1 : ℝ) / 40) := by
        have h1 : (x : ℝ) ^ ((1 : ℝ) / 40) ≤ ((⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊ + 1 : ℕ) : ℝ) := by
          have := (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (1 : ℝ) / 40 ≤ 1 / 15)).trans
            (Nat.lt_floor_add_one ((x : ℝ) ^ ((1 : ℝ) / 15))).le
          push_cast; exact this
        rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring, Real.rpow_neg hx_pos.le, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) h1
      have hlog_hi : 1 + Real.log ((max ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊ 1 : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have hm : max ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊ 1 ≤ x := max_le
          (Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num : (1 : ℝ) / 12 ≤ 1))) (by omega)
        have hmr : ((max ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊ 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hm
        have := Real.log_le_log (by positivity : (0 : ℝ) < ((max ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊ 1 : ℕ) : ℝ)) hmr
        linarith
      have htail : (1 + Real.log ((max ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊ 1 : ℕ) : ℝ)) / (ceilSqrt h : ℝ) ≤
          2 * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) := by
        rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring, Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
        exact div_le_div₀ (by positivity) hlog_hi (by positivity) hcs_ge
      calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ ≤ _ := hb
        _ ≤ (x : ℝ) ^ (-(1 : ℝ) / 40) + 2 * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) :=
            add_le_add hhead htail
        _ ≤ 3 * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) := by
            nlinarith [show (0 : ℝ) ≤ (x : ℝ) ^ (-(1 : ℝ) / 40) by positivity, hlogx_big]
    have hinner_m1 : ∀ m₁ ∈ Bd x d,
        (∑ k ∈ kRange x,
          ∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
            Odd h ∧ (x : ℝ) ^ ((1 : ℝ) / 20) < (h : ℝ) ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)),
          ∑ b₀ ∈ quadSolSet m₁ k h,
          ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
          ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
            (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ))) ≤
        2000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) *
          (1 / (m₁ : ℝ)) := by
      intro m₁ hm₁
      have hm₁_G := (Finset.mem_filter.mp hm₁).1
      obtain ⟨_, _, _, _, _, _, _, hm₁3, hm₁_hi, _, _, _, _, _, _, _, _, h54₁⟩ := goodM_props hx120 hm₁_G
      have hm₁_le_x : m₁ ≤ x := by
        exact_mod_cast (hm₁_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))
      have hτ_sq : (((m₁ + m₁.totient).divisors.card : ℝ)) ^ 2 ≤
          Cτ ^ 2 * (2 * (x : ℝ)) ^ ((1 : ℝ) / 50) := by
        have h2x : ((m₁ + m₁.totient : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
          have := Nat.totient_le m₁; exact_mod_cast (by omega : m₁ + m₁.totient ≤ 2 * x)
        have h1 := (hτ (m₁ + m₁.totient) (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2x (by norm_num)) hCτ_pos.le)
        calc (((m₁ + m₁.totient).divisors.card : ℝ)) ^ 2
            ≤ (Cτ * (2 * (x : ℝ)) ^ ((1 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = Cτ ^ 2 * (2 * (x : ℝ)) ^ ((1 : ℝ) / 50) := by
              rw [mul_pow, ← Real.rpow_natCast ((2 * (x : ℝ)) ^ ((1 : ℝ) / 100)) 2,
                ← Real.rpow_mul (by positivity)]; norm_num
      have hsum_k : (∑ k ∈ kRange x, (1 : ℝ) / (k : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
        have hsub : kRange x ⊆ Finset.Icc 1 x := fun k hk ↦ by
          rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by
            have := (Nat.cast_le.mpr b).trans ((Nat.floor_le (by positivity)).trans
              (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))
            exact_mod_cast this⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
          ((sum_Icc_inv_le_one_add_log (by omega)).trans (by linarith))
      have hsum_h : ∀ k ∈ kRange x,
          (∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
            Odd h ∧ (x : ℝ) ^ ((1 : ℝ) / 20) < (h : ℝ) ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)),
          ∑ b₀ ∈ quadSolSet m₁ k h,
          ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
          ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
            (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ))) ≤
          252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
            ((m₁ + m₁.totient).divisors.card : ℝ) ^ 2 * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
        intro k _
        calc _ ≤ ∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
                Odd h ∧ (x : ℝ) ^ ((1 : ℝ) / 20) < (h : ℝ) ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3)),
              ((m₁ + m₁.totient).divisors.card : ℝ) *
                (252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
                  ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) := by
              refine Finset.sum_le_sum fun h hh ↦ ?_
              rcases Finset.mem_filter.mp hh with ⟨hdvd, hh_odd, hh_lo, hh_hi⟩
              have hh_d := Nat.dvd_of_mem_divisors hdvd
              have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_d (by omega)
              have hq_le : ∀ r : ℕ, (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]), (1 : ℝ) / q) ≤
                  84 * Real.exp (C0 : ℝ) / (h : ℝ) := fun r ↦ by
                have h1 := sum_qRange_inv_mod_le_wide hx_basic hh_pos hh_hi (a := aResQ m₁ k r h)
                have h2 := div_totient_le_of_dvd_good54 (by omega) hh_pos hh_d h54₁
                have : (1 : ℝ) / (h.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) / (h : ℝ) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos) (by positivity)]
                  rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos)] at h2; linarith
                calc _ ≤ 42 / (h.totient : ℝ) := h1
                  _ = 42 * ((1 : ℝ) / (h.totient : ℝ)) := by ring
                  _ ≤ 42 * (2 * Real.exp (C0 : ℝ) / (h : ℝ)) := mul_le_mul_of_nonneg_left this (by norm_num)
                  _ = 84 * Real.exp (C0 : ℝ) / (h : ℝ) := by ring
              have hcard_b0 : ((quadSolSet m₁ k h).card : ℝ) ≤ ((m₁ + m₁.totient).divisors.card : ℝ) := by
                have h1 : (quadSolSet m₁ k h).card ≤ h.divisors.card := by
                  dsimp [quadSolSet]; rw [dite_eq_left hh_pos]
                  exact (card_quad_roots_proj_le hh_pos hh_odd _ _).trans
                    (two_pow_card_primeFactors_le_card_divisors hh_pos)
                exact Nat.cast_le.mpr (h1.trans (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hh_d)))
              calc _ ≤ ∑ b₀ ∈ quadSolSet m₁ k h,
                    ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
                      (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ)) * (84 * Real.exp (C0 : ℝ) / (h : ℝ)) := by
                    refine Finset.sum_le_sum fun b₀ _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
                    rw [show (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
                        (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ))) =
                      (h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ)) *
                        ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]), (1 : ℝ) / (q : ℝ) by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring]
                    exact mul_le_mul_of_nonneg_left (hq_le r) (by positivity)
                _ = ∑ b₀ ∈ quadSolSet m₁ k h,
                      (84 * Real.exp (C0 : ℝ) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) *
                        ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]), (1 : ℝ) / r := by
                    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
                    field_simp [show (h : ℝ) ≠ 0 by positivity]
                _ ≤ ∑ _b₀ ∈ quadSolSet m₁ k h,
                      (84 * Real.exp (C0 : ℝ) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) *
                        (3 * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40)) :=
                    Finset.sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left (hr_bound h b₀ hh_lo) (by positivity)
                _ = ((quadSolSet m₁ k h).card : ℝ) *
                      (252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
                        ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hcard_b0 (by positivity)
          _ ≤ ((m₁ + m₁.totient).divisors.card : ℝ) *
                (((m₁ + m₁.totient).divisors.card : ℝ) *
                  (252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
                    ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
          _ = _ := by ring
      have h2_50 : (2 : ℝ) ^ ((1 : ℝ) / 50) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 50 ≤ 1)).trans_eq (Real.rpow_one 2)
      have hτ_comb : (((m₁ + m₁.totient).divisors.card : ℝ) ^ 2) * (x : ℝ) ^ (-(1 : ℝ) / 40) ≤
          2 * Cτ ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le] at hτ_sq
        calc _ ≤ Cτ ^ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 50) * (x : ℝ) ^ ((1 : ℝ) / 50)) *
                  (x : ℝ) ^ (-(1 : ℝ) / 40) := mul_le_mul_of_nonneg_right hτ_sq (by positivity)
          _ = Cτ ^ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 50) * ((x : ℝ) ^ ((1 : ℝ) / 50) * (x : ℝ) ^ (-(1 : ℝ) / 40))) := by ring
          _ ≤ Cτ ^ 2 * (2 * (x : ℝ) ^ (-(1 : ℝ) / 200)) := by
              rw [show (x : ℝ) ^ ((1 : ℝ) / 50) * (x : ℝ) ^ (-(1 : ℝ) / 40) = (x : ℝ) ^ (-(1 : ℝ) / 200) by
                rw [← Real.rpow_add hx_pos]; norm_num]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_50 (by positivity)) (by positivity)
          _ = _ := by ring
      calc _ ≤ (252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
                ((m₁ + m₁.totient).divisors.card : ℝ) ^ 2 * ((1 : ℝ) / (m₁ : ℝ))) *
                ∑ k ∈ kRange x, (1 : ℝ) / (k : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun k hk ↦ (hsum_h k hk).trans_eq (by ring)
        _ ≤ (252 * Real.exp (C0 : ℝ) * Real.log (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 40) *
                ((m₁ + m₁.totient).divisors.card : ℝ) ^ 2 * ((1 : ℝ) / (m₁ : ℝ))) *
                (2 * Real.log (x : ℝ)) := mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = 504 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (1 / (m₁ : ℝ)) *
              ((((m₁ + m₁.totient).divisors.card : ℝ) ^ 2) * (x : ℝ) ^ (-(1 : ℝ) / 40)) := by ring
        _ ≤ 504 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (1 / (m₁ : ℝ)) *
              (2 * Cτ ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200)) :=
            mul_le_mul_of_nonneg_left hτ_comb (by positivity)
        _ ≤ 2000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) *
              (1 / (m₁ : ℝ)) := by
            have hnn : 0 ≤ Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) * (1 / (m₁ : ℝ)) := by positivity
            linarith
    have hm1_sum : (∑ m₁ ∈ Bd x d, (1 : ℝ) / (m₁ : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
      have hsub : Bd x d ⊆ Finset.Icc 1 x := fun m₁ hm₁ ↦ by
        have ⟨_, _, _, _, _, _, _, hm₁3, hm₁_hi, _, _, _, _, _, _, _, _, _⟩ :=
          goodM_props hx120 (Finset.mem_filter.mp hm₁).1
        exact Finset.mem_Icc.mpr ⟨by omega, by
          exact_mod_cast (hm₁_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
        ((sum_Icc_inv_le_one_add_log (by omega)).trans (by linarith))
    calc _ ≤ ∑ m₁ ∈ Bd x d,
              2000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) *
                (1 / (m₁ : ℝ)) := Finset.sum_le_sum hinner_m1
      _ = 2000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) *
            ∑ m₁ ∈ Bd x d, (1 : ℝ) / (m₁ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (-(1 : ℝ) / 200) *
            (2 * Real.log (x : ℝ)) := mul_le_mul_of_nonneg_left hm1_sum (by positivity)
      _ = 4000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ (-(1 : ℝ) / 200) := by ring
  have hlog_kill : (Real.log (x : ℝ)) ^ 3 * (Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
      (x : ℝ) ^ (-(1 : ℝ) / 200) ≤
      (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
    have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlog2_le : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlogx_pos]
    have hdy : (d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 7 := by
      have h1 : (d : ℝ) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := pow_le_pow_left₀ hd_pos_r.le hd_log 2
      have h2 : Real.log (yFn x : ℝ) * Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 2 := by
        nlinarith [hlogy_le_logx, hlog2_le, hlogy_pos]
      have hlog2_nn : 0 ≤ Real.log (Real.log (x : ℝ)) :=
        (Real.log_pos (by linarith only [hlogx_big] : (1 : ℝ) < Real.log (x : ℝ))).le
      have h3 := mul_le_mul h1 h2 (mul_nonneg hlogy_pos.le hlog2_nn) (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hlogx_pos.le 3)
      linarith only [h4, show (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 3 =
        (Real.log (x : ℝ)) ^ 7 by ring]
    have hl5 : (Real.log (x : ℝ)) ^ 5 ≤ (x : ℝ) ^ ((1 : ℝ) / 200) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2000))
      rw [Real.log_rpow hx_pos] at h
      have h1 : Real.log (x : ℝ) ≤ 2000 * (x : ℝ) ^ ((1 : ℝ) / 2000) := by linarith only [h]
      have h5 : (Real.log (x : ℝ)) ^ 5 ≤ (2000 : ℝ) ^ 5 * (x : ℝ) ^ ((1 : ℝ) / 400) := by
        have := pow_le_pow_left₀ hlogx_pos.le h1 5
        rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / 2000)) 5, ← Real.rpow_mul hx_pos.le,
          show ((1 : ℝ) / 2000) * (5 : ℕ) = (1 : ℝ) / 400 by norm_num] at this
        exact this
      have hbig : (2000 : ℝ) ^ 5 ≤ (x : ℝ) ^ ((1 : ℝ) / 400) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        have harg_nn : 0 ≤ (1 : ℝ) / 2000 * Real.log (x : ℝ) + 1 := by linarith only [hlogx_pos]
        have hp := pow_le_pow_left₀ harg_nn (Real.add_one_le_exp ((1 : ℝ) / 2000 * Real.log (x : ℝ))) 5
        rw [← Real.exp_nat_mul, show (5 : ℕ) * ((1 : ℝ) / 2000 * Real.log (x : ℝ)) = (1 : ℝ) / 400 * Real.log (x : ℝ) by ring] at hp
        have h2000 : (2000 : ℝ) ≤ (1 : ℝ) / 2000 * Real.log (x : ℝ) + 1 := by
          have h0 : Real.exp (Real.exp (Real.exp 10000)) ≤ (x : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
          have h1' : Real.exp (Real.exp 10000) ≤ Real.log (x : ℝ) := by
            have := Real.log_le_log (Real.exp_pos _) h0; rwa [Real.log_exp] at this
          have h2' : (10001 : ℝ) ≤ Real.exp 10000 := by linarith only [Real.add_one_le_exp (10000 : ℝ)]
          have h4' : (Real.exp 10000 / 2 + 1) ^ 2 ≤ Real.exp (Real.exp 10000) := by
            have := pow_le_pow_left₀ (by linarith only [h2'] : (0 : ℝ) ≤ Real.exp 10000 / 2 + 1)
              (Real.add_one_le_exp (Real.exp 10000 / 2)) 2
            rwa [← Real.exp_nat_mul, show (2 : ℕ) * (Real.exp 10000 / 2) = Real.exp 10000 by ring] at this
          have h5' : (4000000 : ℝ) ≤ (Real.exp 10000 / 2 + 1) ^ 2 := by nlinarith only [h2']
          linarith only [h1', h4', h5']
        exact (pow_le_pow_left₀ (by norm_num) h2000 5).trans hp
      have hr : (x : ℝ) ^ ((1 : ℝ) / 200) = (x : ℝ) ^ ((1 : ℝ) / 400) * (x : ℝ) ^ ((1 : ℝ) / 400) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      exact h5.trans (by rw [hr]; exact mul_le_mul_of_nonneg_right hbig (Real.rpow_pos_of_pos hx_pos _).le)
    have h1 : (d : ℝ) ^ 2 * Real.log (yFn x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 200) :=
      hdy.trans (by
        rw [show (Real.log (x : ℝ)) ^ 7 = (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 5 by ring]
        exact mul_le_mul_of_nonneg_left hl5 (sq_nonneg _))
    have hden1 : 0 < Real.log (yFn x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 200) :=
      mul_pos hlogy_pos (Real.rpow_pos_of_pos hx_pos _)
    have hden2 : 0 < ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 :=
      pow_pos (mul_pos hd_pos_r hlogy_pos) 2
    rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring, Real.rpow_neg hx_pos.le,
      show (Real.log (x : ℝ)) ^ 3 * (Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
          ((x : ℝ) ^ ((1 : ℝ) / 200))⁻¹ =
        (Real.log (x : ℝ)) ^ 3 * Real.log (Real.log (x : ℝ)) /
          (Real.log (yFn x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 200)) by ring,
      div_le_div_iff₀ hden1 hden2]
    have hmul := mul_le_mul_of_nonneg_right h1 hlogy_pos.le
    linarith only [hmul]
  calc _ ≤ (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
            (4000 * Cτ ^ 2 * Real.exp (C0 : ℝ) * (Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ (-(1 : ℝ) / 200)) :=
          hS₂_M.trans (mul_le_mul_of_nonneg_left (hS₂_big.trans hBig_le)
            (div_nonneg (mul_nonneg (Real.exp_pos _).le
              (Real.log_pos (by linarith only [hlogx_big] : (1 : ℝ) < Real.log (x : ℝ))).le) hlogy_pos.le))
    _ = C₂ * ((Real.log (x : ℝ)) ^ 3 * (Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
          (x : ℝ) ^ (-(1 : ℝ) / 200)) := by
          dsimp [C₂]; rw [Real.exp_add]; ring
    _ ≤ C₂ * ((Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_kill (by positivity)
    _ = C₂ * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- Bound on `W₃` (`h ≤ x^{1/20}`). -/
private lemma exists_W3_le :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ x d : ℕ, X₀ ≤ x → 1 ≤ d → (d : ℝ) ≤ Real.log (x : ℝ) →
      (∑ mm ∈ (offDiag x d).filter (fun mm ↦ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20)),
        ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))) ≤
        C * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
  classical
  obtain ⟨CR, hCR_pos, hRough⟩ := exists_sum_rough_inv_le
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  obtain ⟨XM, hM_triv⟩ := exists_Mfactor_trivial_le
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  let C₃ : ℝ := 500000 * CR ^ 2 * Real.exp (10 * (C0 : ℝ) + 2)
  let X₀ := max (max (max XM Xy) (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp (max (2 * |B| + 2) 10000)))⌉₊
  refine ⟨C₃, X₀, by positivity, fun x d hx hd hd_log ↦ ?_⟩
  have hx120 : 2 ^ 120 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxM : XM ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxy : Xy ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx_bigB : Real.exp (Real.exp (Real.exp (max (2 * |B| + 2) 10000))) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have hx_basic : max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊ ≤ x :=
    max_le hx120 (Nat.ceil_le.mpr ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
      (Real.exp_le_exp.mpr (le_max_right _ _)))).trans hx_bigB))
  have hv_ge_B : max (2 * |B| + 2) 10000 ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have h2 := Real.log_le_log (Real.exp_pos _) hx_bigB; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have ⟨_, hlogx_big, hv_ge_10000⟩ := large_x_basic hx_basic
  have ⟨hy16, _, hy_hi, _⟩ := hY x hxy
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlogy_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
  have hlog2_ge : (10000 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.add_one_le_exp (Real.log (Real.log (Real.log (x : ℝ))))
    have h1 := Real.exp_log (by
      have h2 := Real.log_le_log (Real.exp_pos _) hx_bigB; rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
      linarith [Real.exp_pos (max (2 * |B| + 2) 10000)] : (0 : ℝ) < Real.log (Real.log (x : ℝ)))
    linarith
  have hlog2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  let P_all := (Finset.Ioc ⌊Real.log (Real.log (x : ℝ))⌋₊ ⌊Real.log (x : ℝ)⌋₊).filter Nat.Prime
  let fFn (m₁ k r q : ℕ) : ℝ :=
    ∑ π ∈ P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient ∧
      π ∣ ((((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs), (1 : ℝ) / π
  -- Key bound: `Mfactor x m m₁ ≤ exp(C₀ + 1) * (exp 1 + (exp 1 * log₂ x / log y) * fFn m₁ k r q)`!
  have hM_bound : ∀ m m₁ k r q : ℕ, m ∈ Bd x d → m₁ ∈ Bd x d →
      k ∈ kRange x → r ∈ rRange x → q ∈ qRange x → m = k * r * q → m.totient ≠ m₁.totient →
      Mfactor x m m₁ ≤ Real.exp ((C0 : ℝ) + 1) *
        (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) := by
    intro m m₁ k r q hm hm₁ hk hr hq hm_eq hphi_ne
    have hm_G := (Finset.mem_filter.mp hm).1
    have hm₁_G := (Finset.mem_filter.mp hm₁).1
    have ⟨_, _, _, _, _, _, _, hm3, hm_hi, _, _, _, _, _, _, _, h53, _⟩ := goodM_props hx120 hm_G
    have ⟨_, _, _, _, _, _, _, hm₁3, hm₁_hi, _, _, _, _, _, _, _, _, h54₁⟩ := goodM_props hx120 hm₁_G
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by have := (Finset.mem_Ioc.mp hk).1; rw [h0] at this; omega
    have hkr_lt_q : k * r < q := by
      have hk_hi : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
      have hr_hi : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
      have hq_lo : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
      have h1 : ((k * r : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
        push_cast
        calc (k : ℝ) * r ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul hk_hi hr_hi (by positivity) (by positivity)
          _ = (x : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
      have h2 := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (1 : ℝ) / 10 ≤ 7 / 20)
      exact_mod_cast (by linarith : ((k * r : ℕ) : ℝ) < q)
    have htot_m : m.totient = (k * r).totient * (q - 1) := by
      rw [hm_eq, Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr
        fun hd ↦ by have := Nat.le_of_dvd (Nat.mul_pos hk_pos hr_pr.pos) hd; omega).symm),
        Nat.totient_prime hq_pr]
    set S_M := ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs.primeFactors.filter
      (fun (p : ℕ) ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.log (x : ℝ))
    let S_a := m.totient.primeFactors.filter (fun (p : ℕ) ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ))
    let S_b := (m₁ + m₁.totient).primeFactors
    let S_c := P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient ∧
      π ∣ ((((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs)
    have hcov : S_M ⊆ S_a ∪ S_b ∪ S_c := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hlo, hhi⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpd := Nat.dvd_of_mem_primeFactors hpf
      by_cases hb : p ∣ m₁ + m₁.totient
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hb, by omega⟩))
      · by_cases ha : p ∣ m.totient
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, ha, (Nat.totient_pos.mpr (by omega)).ne'⟩, hlo⟩))
        · have hnkr : ¬ p ∣ (k * r).totient := fun hd ↦ ha (htot_m ▸ hd.trans (dvd_mul_right _ _))
          have hpI : p ∈ P_all := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨Nat.floor_lt hlog2_pos.le |>.mpr hlo, Nat.le_floor hhi⟩, hpr⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpI, hb, hnkr, htot_m ▸ hpd⟩)
    have hsum_le : (∑ p ∈ S_M, (1 : ℝ) / p) ≤ (C0 : ℝ) + 1 + fFn m₁ k r q := by
      have hu : ∀ (s t : Finset ℕ), (∑ p ∈ s ∪ t, (1 : ℝ) / p) ≤
          (∑ p ∈ s, (1 : ℝ) / p) + ∑ p ∈ t, (1 : ℝ) / p := fun s t ↦ by
        have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p : ℕ ↦ (1 : ℝ) / p)
        have hi : 0 ≤ ∑ p ∈ s ∩ t, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ ↦ (1 : ℝ) / p) hcov (fun _ _ _ ↦ by positivity)
      have h2 := hu (S_a ∪ S_b) S_c; have h3 := hu S_a S_b
      linarith [show ∑ p ∈ S_a, (1 : ℝ) / p ≤ 1 from h53,
        show ∑ p ∈ S_b, (1 : ℝ) / p ≤ (C0 : ℝ) from h54₁]
    have hexp_f : Real.exp (fFn m₁ k r q) ≤
        Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q := by
      by_cases hf1 : fFn m₁ k r q ≤ 1
      · have hpos_rhs : 0 ≤ (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q := by
          have : 0 ≤ fFn m₁ k r q := Finset.sum_nonneg fun _ _ ↦ by positivity
          positivity
        linarith [Real.exp_le_exp.mpr hf1, hpos_rhs]
      · push Not at hf1
        have htriv_f : Real.exp (fFn m₁ k r q) ≤
            Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) := by
          have hsub_f : S_c ⊆ S_M := fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hpI, _, _, hpd⟩
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpI).1 with ⟨h1, h2⟩
            have hpr := (Finset.mem_filter.mp hpI).2
            refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
              ⟨hpr, htot_m ▸ hpd, Int.natAbs_ne_zero.mpr (by omega)⟩,
              (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h1),
              (Nat.cast_le.mpr h2).trans (Nat.floor_le hlogx_pos.le)⟩
          -- Use `Mfactor` upper bound directly on `exp(∑_{p ∈ S_c} 1/p)` via Mertens!
          have hM' := hM_triv x hxM m m₁
            (by exact_mod_cast hm_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num)))
            (by exact_mod_cast hm₁_hi.trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num))) hphi_ne
          -- Even cleaner: `∑_{p ∈ S_c} 1/p ≤ ∑_{p ∈ P_all} 1/p ≤ log u - log v + 1`!
          have hsub_p : S_c ⊆ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊ := by
            intro p hp
            have hpI := (Finset.mem_filter.mp hp).1
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpI).1 with ⟨h1, h2⟩
            exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h2, (Finset.mem_filter.mp hpI).2⟩,
              fun hm' ↦ by have := Nat.le_of_mem_primesLE hm'; omega⟩
          have hsum_P : (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊,
              (1 : ℝ) / p) ≤ Real.log (Real.log (Real.log (x : ℝ))) -
              Real.log (Real.log (Real.log (Real.log (x : ℝ)))) + 1 := by
            set u := Real.log (Real.log (x : ℝ))
            set v := Real.log u
            have hu_le : u ≤ Real.log (x : ℝ) := by
              have := Real.add_one_le_exp u
              rw [Real.exp_log hlogx_pos] at this; linarith
            have hsub_pr : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ := fun p hp ↦
              Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans (Nat.floor_mono hu_le),
                Nat.prime_of_mem_primesLE hp⟩
            have hsd := Finset.sum_sdiff (f := fun p : ℕ ↦ (1 : ℝ) / p) hsub_pr
            have hm1 := (abs_le.mp (hB (Real.log (x : ℝ)) (by linarith))).2
            have hm2 := (abs_le.mp (hB u (by linarith))).1
            have he1 : 12 / Real.log (Real.log (x : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have he2 : 12 / Real.log u ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hvB : 2 * |B| + 2 ≤ v := (le_max_left _ _).trans hv_ge_B
            linarith [hsd, hm1, hm2, he1, he2, hvB]
          have hlogy_le_v : Real.log (yFn x : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < yFn x))
              (hy_hi.trans (div_le_self (by linarith) (by linarith)))
          calc Real.exp (fFn m₁ k r q)
              ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊Real.log (x : ℝ)⌋₊ \ Nat.primesLE ⌊Real.log (Real.log (x : ℝ))⌋₊, (1 : ℝ) / p) :=
                Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun _ _ _ ↦ by positivity))
            _ ≤ Real.exp (Real.log (Real.log (Real.log (x : ℝ))) - Real.log (Real.log (Real.log (Real.log (x : ℝ)))) + 1) :=
                Real.exp_le_exp.mpr hsum_P
            _ = Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (Real.log (Real.log (x : ℝ))) := by
                rw [show Real.log (Real.log (Real.log (x : ℝ))) - Real.log (Real.log (Real.log (Real.log (x : ℝ)))) + 1 =
                  1 + (Real.log (Real.log (Real.log (x : ℝ))) - Real.log (Real.log (Real.log (Real.log (x : ℝ))))) by ring,
                  Real.exp_add, Real.exp_sub, Real.exp_log hlog2_pos, Real.exp_log (by linarith)]
                ring
            _ ≤ Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlogy_pos hlogy_le_v
        calc Real.exp (fFn m₁ k r q)
            ≤ (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * 1 := by linarith
          _ ≤ (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q :=
              mul_le_mul_of_nonneg_left hf1.le (by positivity)
          _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos 1).le
    calc Mfactor x m m₁
        ≤ Real.exp (∑ p ∈ S_M, (1 : ℝ) / p) := prod_one_add_inv_le_exp
      _ ≤ Real.exp ((C0 : ℝ) + 1 + fFn m₁ k r q) := Real.exp_le_exp.mpr hsum_le
      _ = Real.exp ((C0 : ℝ) + 1) * Real.exp (fFn m₁ k r q) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_f (Real.exp_pos _).le
  -- Bound `∑_{q ∈ qRange x, q ≡ aResQ [MOD h]} fFn m₁ k r q / q ≤ 3200 * exp C₀ / (h * log₂ x)`!
  have hq_f_le : ∀ m₁ ∈ Bd x d, ∀ k ∈ kRange x, ∀ h ∈ (m₁ + m₁.totient).divisors, ∀ r ∈ rRange x,
      (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) →
      (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]), fFn m₁ k r q / (q : ℝ)) ≤
      (56 * 56 * Real.exp (C0 : ℝ)) / ((h : ℝ) * Real.log (Real.log (x : ℝ))) := by
    intro m₁ hm₁ k _ h hh r _ hh_hi
    have hm₁_G := (Finset.mem_filter.mp hm₁).1
    have ⟨_, _, _, _, _, _, _, hm₁3, _, _, _, _, _, _, _, _, _, h54₁⟩ := goodM_props hx120 hm₁_G
    have hh_d := Nat.dvd_of_mem_divisors hh
    have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_d (by omega)
    have hswap : (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]), fFn m₁ k r q / (q : ℝ)) =
        ∑ π ∈ P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient),
          ((1 : ℝ) / (π : ℝ)) * ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h] ∧
            π ∣ ((((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs), (1 : ℝ) / (q : ℝ) := by
      dsimp [fFn]
      simp_rw [Finset.sum_div, Finset.mul_sum, Finset.sum_filter]
      have hpush : (∑ q ∈ qRange x, if q ≡ aResQ m₁ k r h [MOD h] then
            ∑ π ∈ P_all, if ¬π ∣ m₁ + m₁.totient ∧ ¬π ∣ (k * r).totient ∧
              π ∣ (((k * r).totient : ℤ) * ((q - 1 : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs
              then (1 : ℝ) / π / q else 0 else 0) =
          ∑ q ∈ qRange x, ∑ π ∈ P_all,
            if q ≡ aResQ m₁ k r h [MOD h] ∧ ¬π ∣ m₁ + m₁.totient ∧ ¬π ∣ (k * r).totient ∧
              π ∣ (((k * r).totient : ℤ) * ((q - 1 : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs
              then (1 : ℝ) / π / q else 0 :=
        Finset.sum_congr rfl fun q _ ↦ by
          by_cases hq' : q ≡ aResQ m₁ k r h [MOD h]
          · simp [hq']
          · simp [hq']
      rw [hpush, Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases hcond : ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient
      · rw [ite_eq_left hcond]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq' : q ≡ aResQ m₁ k r h [MOD h]
        · by_cases hp' : π ∣ (((k * r).totient : ℤ) * ((q - 1 : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs
          · simp [hcond, hq', hp', div_eq_mul_inv, mul_comm]
          · simp [hcond, hq', hp']
        · simp [hq']
      · rw [ite_eq_right hcond]
        exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨_, h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩
    rw [hswap]
    have hpi_inner : ∀ π ∈ P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient),
        (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h] ∧
          π ∣ ((((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs), (1 : ℝ) / (q : ℝ)) ≤
        56 * Real.exp (C0 : ℝ) / ((π : ℝ) * (h : ℝ)) := by
      intro π hπ
      rcases Finset.mem_filter.mp hπ with ⟨hπ_all, hπ_nm1, hπ_nkr⟩
      have hπ_pr : π.Prime := (Finset.mem_filter.mp hπ_all).2
      have hπ_hi : (π : ℝ) ≤ Real.log (x : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hπ_all).1).2).trans (Nat.floor_le hlogx_pos.le)
      have hcop_πh : π.Coprime h :=
        (Nat.Prime.coprime_iff_not_dvd hπ_pr).mpr fun hd ↦ hπ_nm1 (hd.trans hh_d)
      let cπ : ℕ := ((((k * r).totient : ZMod π) + (m₁.totient : ZMod π)) * ((k * r).totient : ZMod π)⁻¹).val
      let crt := Nat.chineseRemainder hcop_πh cπ (aResQ m₁ k r h)
      have hsub : (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h] ∧
          π ∣ ((((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ)).natAbs) ⊆
          (qRange x).filter (fun q ↦ q ≡ crt.val [MOD π * h]) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqR, hq_h, hq_π⟩
        have hq_pr := (Finset.mem_filter.mp hqR).2
        have hd_z : (π : ℤ) ∣ (((k * r).totient * (q - 1) : ℕ) : ℤ) - (m₁.totient : ℤ) :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hq_π)
        have hqz : ((k * r).totient : ZMod π) * (q : ZMod π) =
            ((k * r).totient : ZMod π) + (m₁.totient : ZMod π) := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ π).mpr hd_z
          push_cast [hq_pr.pos] at hz; linear_combination hz
        have : Fact π.Prime := ⟨hπ_pr⟩
        have hnz : ((k * r).totient : ZMod π) ≠ 0 := fun h0 ↦
          hπ_nkr ((ZMod.natCast_eq_zero_iff _ π).mp h0)
        have hq_eq_π : (q : ZMod π) = (cπ : ZMod π) := by
          dsimp [cπ]; rw [ZMod.natCast_zmod_val, ← hqz]; field_simp [hnz]
        have hq_mod_π : q ≡ cπ [MOD π] := (ZMod.natCast_eq_natCast_iff q cπ π).mp hq_eq_π
        exact Finset.mem_filter.mpr ⟨hqR, (Nat.modEq_and_modEq_iff_modEq_mul hcop_πh).mp
          ⟨hq_mod_π.trans crt.property.1.symm, hq_h.trans crt.property.2.symm⟩⟩
      have hπh_hi : ((π * h : ℕ) : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 10) := by
        have hlog_le : Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4))
          rw [Real.log_rpow hx_pos] at h
          have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 8))
          rw [Real.log_rpow hx_pos] at h4
          have h8 : (8 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 8 * Real.log (x : ℝ))]
          have : (x : ℝ) ^ ((1 : ℝ) / 4) = (x : ℝ) ^ ((1 : ℝ) / 8) * (x : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          nlinarith
        push_cast
        calc (π : ℝ) * h ≤ Real.log (x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul hπ_hi hh_hi (by positivity) (by positivity)
          _ ≤ (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right hlog_le (by positivity)
          _ = (x : ℝ) ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hb := sum_qRange_inv_mod_le hx_basic (Nat.mul_pos hπ_pr.pos hh_pos) hπh_hi (a := crt.val)
      have htot_eq : ((π * h).totient : ℝ) = ((π - 1 : ℕ) : ℝ) * (h.totient : ℝ) := by
        rw [Nat.totient_mul hcop_πh, Nat.totient_prime hπ_pr, Nat.cast_mul]
      have hπ_half : (π : ℝ) / 2 ≤ ((π - 1 : ℕ) : ℝ) := by
        have hp2 : (2 : ℝ) ≤ π := Nat.cast_le.mpr hπ_pr.two_le
        push_cast [hπ_pr.pos]; linarith
      have hh_phi := div_totient_le_of_dvd_good54 (by omega) hh_pos hh_d h54₁
      have hh_inv : (1 : ℝ) / (h.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) / (h : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos) (by positivity)]
        rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos)] at hh_phi; linarith
      calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ ≤ 14 / ((π * h).totient : ℝ) := hb
        _ = 14 / (((π - 1 : ℕ) : ℝ) * (h.totient : ℝ)) := by rw [htot_eq]
        _ ≤ 14 / (((π : ℝ) / 2) * (h.totient : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num)
              (mul_pos (div_pos (Nat.cast_pos.mpr hπ_pr.pos) (by norm_num))
                (Nat.cast_pos.mpr (Nat.totient_pos.mpr hh_pos)))
              (mul_le_mul_of_nonneg_right hπ_half (Nat.cast_nonneg _))
        _ = (28 / (π : ℝ)) * ((1 : ℝ) / (h.totient : ℝ)) := by ring
        _ ≤ (28 / (π : ℝ)) * (2 * Real.exp (C0 : ℝ) / (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hh_inv (by positivity)
        _ = 56 * Real.exp (C0 : ℝ) / ((π : ℝ) * (h : ℝ)) := by ring
    have hsum_pi2 : (∑ π ∈ P_all, (1 : ℝ) / (π : ℝ) ^ 2) ≤ 56 / Real.log (Real.log (x : ℝ)) := by
      have hL2 : 2 ≤ ⌊Real.log (Real.log (x : ℝ))⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hL_ge : Real.log (Real.log (x : ℝ)) / 2 ≤ (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) := by
        have := Nat.sub_one_lt_floor (Real.log (Real.log (x : ℝ))); linarith
      have h1 := sum_prime_inv_sq_Ioc_le (L := ⌊Real.log (Real.log (x : ℝ))⌋₊) (T := ⌊Real.log (x : ℝ)⌋₊) hL2
      have hlogL : 1 ≤ Real.log (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) := by
        have : Real.exp 1 ≤ (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) := by
          have := Nat.sub_one_lt_floor (Real.log (Real.log (x : ℝ))); linarith [Real.exp_one_lt_d9, hlog2_ge]
        have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
      calc _ ≤ 28 / ((⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) * Real.log (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ)) := h1
        _ ≤ 28 / (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (le_mul_of_one_le_right (by positivity) hlogL)
        _ ≤ 28 / (Real.log (Real.log (x : ℝ)) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (div_pos hlog2_pos (by norm_num)) hL_ge
        _ = 56 / Real.log (Real.log (x : ℝ)) := by ring
    calc _ ≤ ∑ π ∈ P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient),
              ((1 : ℝ) / (π : ℝ)) * (56 * Real.exp (C0 : ℝ) / ((π : ℝ) * (h : ℝ))) :=
            Finset.sum_le_sum fun π hπ ↦ mul_le_mul_of_nonneg_left (hpi_inner π hπ) (by positivity)
      _ = (56 * Real.exp (C0 : ℝ) / (h : ℝ)) *
            ∑ π ∈ P_all.filter (fun π ↦ ¬ π ∣ (m₁ + m₁.totient) ∧ ¬ π ∣ (k * r).totient),
              (1 : ℝ) / (π : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ by ring
      _ ≤ (56 * Real.exp (C0 : ℝ) / (h : ℝ)) * ∑ π ∈ P_all, (1 : ℝ) / (π : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity))
              (by positivity)
      _ ≤ (56 * Real.exp (C0 : ℝ) / (h : ℝ)) * (56 / Real.log (Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_pi2 (by positivity)
      _ = (56 * 56 * Real.exp (C0 : ℝ)) / ((h : ℝ) * Real.log (Real.log (x : ℝ))) := by ring
  -- Combine `hM_bound`, `hq_f_le`, `sum_qRange_inv_mod_le`, `sum_rRange_inv_mod_le`,
  -- `sum_divisors_card_div_ceilSqrt_le`, and `exists_sum_rough_inv_le` on `k` and `m₁`!
  let K_d := (kRange x).filter (fun k ↦ smoothPart k (yFn x) = d)
  have hrough_sum : ∀ T : ℕ, (yFn x : ℝ) ≤ (T : ℝ) / (d : ℝ) → (T : ℝ) ≤ (x : ℝ) →
      (∑ n ∈ (Finset.Icc 1 T).filter (fun n ↦ smoothPart n (yFn x) = d), (1 : ℝ) / (n : ℝ)) ≤
        CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) := by
    intro T hTd hTx
    have hTd' : d * yFn x ≤ T := by
      have : (d : ℝ) * yFn x ≤ (T : ℝ) := by linarith [(le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hTd]
      exact_mod_cast this
    have hsub : (Finset.Icc 1 T).filter (fun n ↦ smoothPart n (yFn x) = d) ⊆
        ((Finset.Icc 1 (T / d)).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → yFn x < p)).image (d * ·) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hns⟩
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnI).1
      have hn_T : n ≤ T := (Finset.mem_Icc.mp hnI).2
      have hd_dvd : d ∣ n := hns ▸ smoothPart_dvd n (yFn x)
      let t := n / d
      have hprod : d * t = n := Nat.mul_div_cancel' hd_dvd
      have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
      have ht_hi : t ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      have ht_rough : ∀ p : ℕ, p.Prime → p ∣ t → yFn x < p := fun p hp hpt ↦
        prime_gt_of_dvd_div_smoothPart hn_pos hp (hns.symm ▸ hpt)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_hi⟩, ht_rough⟩, hprod⟩
    have hy_le_Td : yFn x ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    have hlog_Td : Real.log ((T / d : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < T / d))
        ((Nat.cast_le.mpr (Nat.div_le_self T d)).trans hTx)
    calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ t ∈ (Finset.Icc 1 (T / d)).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → yFn x < p),
            (1 : ℝ) / ((d * t : ℕ) : ℝ) := Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ = ((1 : ℝ) / (d : ℝ)) * ∑ t ∈ (Finset.Icc 1 (T / d)).filter (fun t ↦ ∀ p : ℕ, p.Prime → p ∣ t → yFn x < p),
            (1 : ℝ) / (t : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
      _ ≤ ((1 : ℝ) / (d : ℝ)) * (CR * Real.log ((T / d : ℕ) : ℝ) / Real.log (yFn x : ℝ)) :=
          mul_le_mul_of_nonneg_left (hRough (by omega : 2 ≤ yFn x) hy_le_Td) (by positivity)
      _ ≤ ((1 : ℝ) / (d : ℝ)) * (CR * Real.log (x : ℝ) / Real.log (yFn x : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_Td hCR_pos.le) hlogy_pos.le)
            (by positivity)
      _ = CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) := by ring
  have hS₃_le : ∀ (S₃ : Finset (ℕ × ℕ)), S₃ = (offDiag x d).filter (fun mm ↦ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20)) →
      (∑ mm ∈ S₃, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
      C₃ * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
    intro S₃ hS₃
    subst hS₃
    -- Assemble the sigma sum over `(m₁, k, h, b₀, r, q)`!
    let Big := (Bd x d).sigma fun m₁ ↦ K_d.sigma fun k ↦
      ((m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
        Odd h ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) ∧
        (∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p))).sigma fun h ↦
        (quadSolSet m₁ k h).sigma fun b₀ ↦
          ((rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h])).sigma fun r ↦
            (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h])
    let bigVal (z : (m₁ : ℕ) × (k : ℕ) × (h : ℕ) × (b₀ : ZMod (ceilSqrt h)) × (r : ℕ) × ℕ) : ℝ :=
      Real.exp ((C0 : ℝ) + 1) *
        (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
          fFn z.1 z.2.1 z.2.2.2.2.1 z.2.2.2.2.2) *
        ((z.2.2.1 : ℝ) / ((z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2.2.2.1 : ℝ) * (z.2.2.2.2.2 : ℝ)))
    have hsmooth_k : ∀ {m k r q : ℕ}, k ∈ kRange x → r ∈ rRange x → q ∈ qRange x →
        m = k * r * q → smoothPart m (yFn x) = d → smoothPart k (yFn x) = d := by
      intro m k r q hk hr hq hm_eq hsm
      have hr_pr := (Finset.mem_filter.mp hr).2
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hy_lt_logx : (yFn x : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) := by
        have h1 : (yFn x : ℝ) ≤ Real.log (x : ℝ) :=
          (hy_hi.trans (div_le_self (by linarith) (by linarith))).trans
            (by linarith [Real.log_le_sub_one_of_pos hlogx_pos])
        have h2 : Real.log (x : ℝ) ≤ 30 * (x : ℝ) ^ ((1 : ℝ) / 30) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 30))
          rw [Real.log_rpow hx_pos] at this
          linarith
        have h3 : (30 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 30) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 30 * Real.log (x : ℝ))]
        have hr : (x : ℝ) ^ ((1 : ℝ) / 15) = (x : ℝ) ^ ((1 : ℝ) / 30) * (x : ℝ) ^ ((1 : ℝ) / 30) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [show (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 30) by positivity]
      have hy_lt_r : yFn x < r := by
        have : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1)
        exact_mod_cast hy_lt_logx.trans this
      have hy_lt_q : yFn x < q := by
        have : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
        exact_mod_cast hy_lt_logx.trans (lt_of_le_of_lt
          (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)) this)
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by have := (Finset.mem_Ioc.mp hk).1; rw [h0] at this; omega
      have hfilt_eq : (k * r * q).primeFactors.filter (· ≤ yFn x) = k.primeFactors.filter (· ≤ yFn x) := by
        ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
          (Nat.mul_pos (Nat.mul_pos hk_pos hr_pr.pos) hq_pr.pos).ne', not_false_eq_true, and_true]
        constructor
        · rintro ⟨⟨hp, hpm⟩, hpy⟩
          rcases hp.dvd_mul.mp hpm with hkr | hpq
          · rcases hp.dvd_mul.mp hkr with hpk | hpr
            · exact ⟨⟨hp, hpk, by omega⟩, hpy⟩
            · have := (Nat.prime_dvd_prime_iff_eq hp hr_pr).mp hpr; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq; omega
        · rintro ⟨⟨hp, hpk, _⟩, hpy⟩
          exact ⟨⟨hp, hpk.trans (dvd_mul_of_dvd_left (dvd_mul_right k r) q)⟩, hpy⟩
      rw [← hsm, hm_eq]; dsimp only [smoothPart]; rw [hfilt_eq]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hpf, hpy⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpr_ne : p ≠ r := fun he ↦ by omega
      have hpr_ne_q : p ≠ q := fun he ↦ by omega
      rw [Nat.factorization_mul (Nat.mul_pos hk_pos hr_pr.pos).ne' hq_pr.pos.ne',
        Nat.factorization_mul (by omega : k ≠ 0) hr_pr.pos.ne', Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hpr_ne ((Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hd)),
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hpr_ne_q ((Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hd)),
        add_zero, add_zero]
    -- Inject `S₃` into `Big` via `pick`
    let toPair (z : (m₁ : ℕ) × (k : ℕ) × (h : ℕ) × (b₀ : ZMod (ceilSqrt h)) × (r : ℕ) × ℕ) : ℕ × ℕ :=
      (z.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2, z.1)
    let termVal (mm : ℕ × ℕ) : ℝ :=
      (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))
    have hfiber : ∀ mm ∈ (offDiag x d).filter (fun mm ↦ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20)),
        ∃ z ∈ Big, toPair z = mm ∧ termVal mm ≤ bigVal z := by
      intro ⟨m, m₁⟩ hmm
      rcases Finset.mem_filter.mp hmm with ⟨hoff, hhi_h⟩
      rcases Finset.mem_filter.mp hoff with ⟨hprod, hphi_ne, hdivc⟩
      rcases Finset.mem_product.mp hprod with ⟨hm_B, hm₁_B⟩
      obtain ⟨k, hk, r, hr, q, hq, hm_eq, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        goodM_props hx120 (Finset.mem_filter.mp hm_B).1
      obtain ⟨hh_pos, hh_odd, hh_rough, hh_dvd, _, _, _, _, _, hr_mem, hq_mod⟩ :=
        quad_props_of_offDiag hx120 hy16 hm_B hm₁_B hk hr hq hm_eq hdivc
      have hm₁_pos : 1 ≤ m₁ := by
        obtain ⟨_, _, _, _, _, _, _, h3, _, _, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 (Finset.mem_filter.mp hm₁_B).1
        omega
      have hM := hM_bound m m₁ k r q hm_B hm₁_B hk hr hq hm_eq hphi_ne
      set h := hval_eq d m m₁
      have : NeZero (ceilSqrt h) := ⟨(ceilSqrt_pos h).ne'⟩
      have hr_mod : r ≡ ((r : ZMod (ceilSqrt h))).val [MOD ceilSqrt h] :=
        (ZMod.natCast_eq_natCast_iff r ((r : ZMod (ceilSqrt h))).val (ceilSqrt h)).mp
          (ZMod.natCast_zmod_val _).symm
      refine ⟨⟨m₁, k, h, (r : ZMod (ceilSqrt h)), r, q⟩,
        Finset.mem_sigma.mpr ⟨hm₁_B, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨hk, hsmooth_k hk hr hq hm_eq (Finset.mem_filter.mp hm_B).2⟩,
           Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh_dvd, by dsimp only; omega⟩, hh_odd, hhi_h,
              fun p hp hph ↦ by have := hh_rough p hp hph; omega⟩,
             Finset.mem_sigma.mpr ⟨hr_mem, Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨hr, hr_mod⟩, Finset.mem_filter.mpr ⟨hq, hq_mod⟩⟩⟩⟩⟩⟩,
        by dsimp [toPair]; dsimp only at hm_eq; rw [hm_eq],
        by dsimp [termVal, bigVal]; dsimp only at hm_eq
           rw [show (h : ℝ) * Mfactor x m m₁ / ((m : ℝ) * (m₁ : ℝ)) =
             Mfactor x m m₁ * ((h : ℝ) / ((m : ℝ) * (m₁ : ℝ))) by ring]
           calc _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
             _ = _ := by rw [hm_eq]; push_cast; ring⟩
    let S_f := (offDiag x d).filter (fun mm ↦ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20))
    have hsum_big : (∑ mm ∈ S_f, termVal mm) ≤ ∑ z ∈ Big, bigVal z :=
      sum_le_sum_of_fiber (toPair := toPair)
        (fun z _ ↦ by
          dsimp [bigVal]
          have hf_nn : 0 ≤ fFn z.1 z.2.1 z.2.2.2.2.1 z.2.2.2.2.2 :=
            Finset.sum_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (add_nonneg (Real.exp_pos _).le
              (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hlog2_pos.le) hlogy_pos.le) hf_nn)))
            (by positivity))
        hfiber
    have hBig_eval : ∑ z ∈ Big, bigVal z ≤
        (500000 * Real.exp (10 * (C0 : ℝ) + 2)) *
          (∑ m₁ ∈ Bd x d, (1 : ℝ) / (m₁ : ℝ)) * (∑ k ∈ K_d, (1 : ℝ) / (k : ℝ)) := by
      dsimp [Big, bigVal]; simp only [Finset.sum_sigma]
      have hm1_bound : ∀ m₁ ∈ Bd x d,
          (∑ k ∈ K_d,
            ∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
              Odd h ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) ∧ (∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p)),
            ∑ b₀ ∈ quadSolSet m₁ k h,
            ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
            ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
              Real.exp ((C0 : ℝ) + 1) *
                (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) *
                ((h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ)))) ≤
          (500000 * Real.exp (10 * (C0 : ℝ) + 2)) * ((1 : ℝ) / (m₁ : ℝ)) * ∑ k ∈ K_d, (1 : ℝ) / (k : ℝ) := by
        intro m₁ hm₁
        have hm₁_G := (Finset.mem_filter.mp hm₁).1
        have ⟨_, _, _, _, _, _, _, hm₁3, _, _, _, _, _, _, _, _, _, h54₁⟩ := goodM_props hx120 hm₁_G
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_R := (Finset.mem_filter.mp hk).1
        have hstep_h : ∀ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
            Odd h ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) ∧ (∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p)),
            (∑ b₀ ∈ quadSolSet m₁ k h,
              ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
              ∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
                Real.exp ((C0 : ℝ) + 1) *
                  (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) *
                  ((h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ)))) ≤
            (500000 * Real.exp (3 * (C0 : ℝ) + 2)) * ((h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) *
              ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
          intro h hh
          rcases Finset.mem_filter.mp hh with ⟨hdvd, hh_odd, hh_hi, _⟩
          have hh_d := Nat.dvd_of_mem_divisors hdvd
          have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_d (by omega)
          have hq_tot : ∀ r ∈ rRange x,
              (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]),
                (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) *
                  (1 / (q : ℝ))) ≤
              3200 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := fun r hr ↦ by
            have h1 := sum_qRange_inv_mod_le hx_basic hh_pos
              (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num))) (a := aResQ m₁ k r h)
            have h2 := div_totient_le_of_dvd_good54 (by omega) hh_pos hh_d h54₁
            have hh_inv : (1 : ℝ) / (h.totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) / (h : ℝ) := by
              rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos) (by positivity)]
              rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hh_pos)] at h2; linarith
            have hq1 : (∑ q ∈ (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h]), (1 : ℝ) / q) ≤
                28 * Real.exp (C0 : ℝ) / (h : ℝ) := by
              calc _ ≤ 14 / (h.totient : ℝ) := h1
                _ = 14 * ((1 : ℝ) / (h.totient : ℝ)) := by ring
                _ ≤ 14 * (2 * Real.exp (C0 : ℝ) / (h : ℝ)) := mul_le_mul_of_nonneg_left hh_inv (by norm_num)
                _ = 28 * Real.exp (C0 : ℝ) / (h : ℝ) := by ring
            have hqf := hq_f_le m₁ hm₁ k hk_R h hdvd r hr hh_hi
            let Qs := (qRange x).filter (fun q ↦ q ≡ aResQ m₁ k r h [MOD h])
            have hsp : (∑ q ∈ Qs,
                (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) * (1 / (q : ℝ))) =
              Real.exp 1 * (∑ q ∈ Qs, (1 : ℝ) / q) +
              (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
                ∑ q ∈ Qs, fFn m₁ k r q / (q : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
            rw [hsp]
            have hp1 : Real.exp 1 * (∑ q ∈ Qs, (1 : ℝ) / q) ≤ 28 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := by
              calc _ ≤ Real.exp 1 * (28 * Real.exp (C0 : ℝ) / (h : ℝ)) := mul_le_mul_of_nonneg_left hq1 (by positivity)
                _ = 28 * (Real.exp (C0 : ℝ) * Real.exp 1) / (h : ℝ) := by ring
                _ = 28 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := by rw [← Real.exp_add]
            have hp2 : (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
                (∑ q ∈ Qs, fFn m₁ k r q / (q : ℝ)) ≤ 3136 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := by
              have hly1 : 1 ≤ Real.log (yFn x : ℝ) := by
                have : Real.exp 1 ≤ (yFn x : ℝ) := by linarith [Real.exp_one_lt_d9, show (16 : ℝ) ≤ yFn x by exact_mod_cast hy16]
                have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
              calc _ ≤ (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
                        ((56 * 56 * Real.exp (C0 : ℝ)) / ((h : ℝ) * Real.log (Real.log (x : ℝ)))) :=
                      mul_le_mul_of_nonneg_left hqf (by positivity)
                _ = 3136 * (Real.exp (C0 : ℝ) * Real.exp 1) / ((h : ℝ) * Real.log (yFn x : ℝ)) := by
                      field_simp [hlog2_pos.ne', hlogy_pos.ne', show (h : ℝ) ≠ 0 by positivity]; ring
                _ ≤ 3136 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := by
                      rw [← Real.exp_add]
                      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                        (le_mul_of_one_le_right (by positivity) hly1)
            calc Real.exp 1 * (∑ q ∈ Qs, (1 : ℝ) / q) +
                  (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) *
                    (∑ q ∈ Qs, fFn m₁ k r q / (q : ℝ))
                ≤ 28 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) + 3136 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) :=
                  add_le_add hp1 hp2
              _ = 3164 * (Real.exp ((C0 : ℝ) + 1) / (h : ℝ)) := by ring
              _ ≤ 3200 * (Real.exp ((C0 : ℝ) + 1) / (h : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = 3200 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ) := by ring
          have hcard_b0 : ((quadSolSet m₁ k h).card : ℝ) ≤ (h.divisors.card : ℝ) := by
            dsimp [quadSolSet]; rw [dite_eq_left hh_pos]
            exact_mod_cast (card_quad_roots_proj_le hh_pos hh_odd _ _).trans
              (two_pow_card_primeFactors_le_card_divisors hh_pos)
          have hcs_le : (ceilSqrt h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) :=
            (Nat.cast_le.mpr (Nat.le_of_dvd hh_pos (ceilSqrt_dvd hh_pos))).trans hh_hi
          have hcs_phi : (1 : ℝ) / ((ceilSqrt h).totient : ℝ) ≤ 2 * Real.exp (C0 : ℝ) / (ceilSqrt h : ℝ) := by
            have h1 := div_totient_le_of_dvd_good54 (by omega) (ceilSqrt_pos h)
              ((ceilSqrt_dvd hh_pos).trans hh_d) h54₁
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (ceilSqrt_pos h)))
              (Nat.cast_pos.mpr (ceilSqrt_pos h))]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (ceilSqrt_pos h)))] at h1; linarith only [h1]
          calc _ ≤ ∑ b₀ ∈ quadSolSet m₁ k h,
                ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]),
                  (Real.exp ((C0 : ℝ) + 1) * ((h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ)))) *
                    (3200 * Real.exp ((C0 : ℝ) + 1) / (h : ℝ)) := by
                refine Finset.sum_le_sum fun b₀ _ ↦ Finset.sum_le_sum fun r hr ↦ ?_
                have hr_R := (Finset.mem_filter.mp hr).1
                rw [show ∑ q ∈ _, Real.exp ((C0 : ℝ) + 1) *
                    (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) *
                    ((h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ) * (q : ℝ))) =
                  (Real.exp ((C0 : ℝ) + 1) * ((h : ℝ) / ((m₁ : ℝ) * (k : ℝ) * (r : ℝ)))) *
                    ∑ q ∈ _, (Real.exp 1 + (Real.exp 1 * Real.log (Real.log (x : ℝ)) / Real.log (yFn x : ℝ)) * fFn m₁ k r q) * (1 / (q : ℝ)) by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring]
                exact mul_le_mul_of_nonneg_left (hq_tot r hr_R) (by positivity)
            _ = ∑ b₀ ∈ quadSolSet m₁ k h,
                  (3200 * Real.exp (2 * (C0 : ℝ) + 2) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) *
                    ∑ r ∈ (rRange x).filter (fun r ↦ r ≡ b₀.val [MOD ceilSqrt h]), (1 : ℝ) / r := by
                refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [show Real.exp (2 * (C0 : ℝ) + 2) = Real.exp ((C0 : ℝ) + 1) * Real.exp ((C0 : ℝ) + 1) by
                  rw [← Real.exp_add]; congr 1; ring]
                field_simp [show (h : ℝ) ≠ 0 by positivity]
            _ ≤ ∑ _b₀ ∈ quadSolSet m₁ k h,
                  (3200 * Real.exp (2 * (C0 : ℝ) + 2) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) *
                    (84 * Real.exp (C0 : ℝ) / (ceilSqrt h : ℝ)) := by
                refine Finset.sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc _ ≤ 42 / ((ceilSqrt h).totient : ℝ) :=
                      sum_rRange_inv_mod_le hx_basic (ceilSqrt_pos h) hcs_le
                  _ = 42 * ((1 : ℝ) / ((ceilSqrt h).totient : ℝ)) := by ring
                  _ ≤ 42 * (2 * Real.exp (C0 : ℝ) / (ceilSqrt h : ℝ)) :=
                      mul_le_mul_of_nonneg_left hcs_phi (by norm_num)
                  _ = 84 * Real.exp (C0 : ℝ) / (ceilSqrt h : ℝ) := by ring
            _ = ((quadSolSet m₁ k h).card : ℝ) / (ceilSqrt h : ℝ) *
                  (268800 * Real.exp (3 * (C0 : ℝ) + 2) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul,
                  show Real.exp (3 * (C0 : ℝ) + 2) = Real.exp (2 * (C0 : ℝ) + 2) * Real.exp (C0 : ℝ) by
                    rw [← Real.exp_add]; congr 1; ring]; ring
            _ ≤ (500000 * Real.exp (3 * (C0 : ℝ) + 2)) * ((h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) *
                  ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hcard_b0 (by positivity : (0 : ℝ) ≤ ceilSqrt h))
                  (show 0 ≤ 268800 * Real.exp (3 * (C0 : ℝ) + 2) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) by positivity)
                have hnn : 0 ≤ Real.exp (3 * (C0 : ℝ) + 2) * ((h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) *
                    ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by positivity
                linarith
        have hsum_div : (∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
            Odd h ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) ∧ (∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p)),
            (h.divisors.card : ℝ) / (ceilSqrt h : ℝ)) ≤ Real.exp (7 * (C0 : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
            rcases Finset.mem_filter.mp hh with ⟨hd, _, _, h17⟩
            exact Finset.mem_filter.mpr ⟨hd, h17⟩) (fun _ _ _ ↦ by positivity)).trans
            (sum_divisors_card_div_ceilSqrt_le (by omega) h54₁)
        calc _ ≤ (500000 * Real.exp (3 * (C0 : ℝ) + 2)) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) *
                  ∑ h ∈ (m₁ + m₁.totient).divisors.filter (fun (h : ℕ) ↦
                    Odd h ∧ (h : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20) ∧ (∀ p : ℕ, p.Prime → p ∣ h → 17 ≤ p)),
                    (h.divisors.card : ℝ) / (ceilSqrt h : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun h hh ↦ (hstep_h h hh).trans_eq (by ring)
          _ ≤ (500000 * Real.exp (3 * (C0 : ℝ) + 2)) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) *
                Real.exp (7 * (C0 : ℝ)) := mul_le_mul_of_nonneg_left hsum_div (by positivity)
          _ = (500000 * Real.exp (10 * (C0 : ℝ) + 2)) * ((1 : ℝ) / (m₁ : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                rw [show Real.exp (10 * (C0 : ℝ) + 2) = Real.exp (3 * (C0 : ℝ) + 2) * Real.exp (7 * (C0 : ℝ)) by
                  rw [← Real.exp_add]; congr 1; ring]; ring
      calc _ ≤ ∑ m₁ ∈ Bd x d, (500000 * Real.exp (10 * (C0 : ℝ) + 2)) * ((1 : ℝ) / (m₁ : ℝ)) *
                ∑ k ∈ K_d, (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum hm1_bound
        _ = (500000 * Real.exp (10 * (C0 : ℝ) + 2)) *
              (∑ m₁ ∈ Bd x d, (1 : ℝ) / (m₁ : ℝ)) * (∑ k ∈ K_d, (1 : ℝ) / (k : ℝ)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    -- Apply `hrough_sum` to `Bd x d` (`T = ⌊x^{7/15}⌋₊`) and `K_d` (`T = ⌊x^{1/60}⌋₊`).
    have hy_d_le : ∀ α : ℝ, 1 / 60 ≤ α → (yFn x : ℝ) ≤ ((⌊(x : ℝ) ^ α⌋₊ : ℕ) : ℝ) / (d : ℝ) := by
      intro α hα
      have h1 : (yFn x : ℝ) * (d : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by
        have hy_l : (yFn x : ℝ) ≤ Real.log (x : ℝ) :=
          (hy_hi.trans (div_le_self (by linarith) (by linarith))).trans
            (by linarith [Real.log_le_sub_one_of_pos hlogx_pos])
        nlinarith [hy_l, hd_log]
      have h2 : (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 60) / 2 := by
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 240))
        rw [Real.log_rpow hx_pos] at hlog
        have hl2 : (Real.log (x : ℝ)) ^ 2 ≤ 240 ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 120) := by
          have := pow_le_pow_left₀ hlogx_pos.le (by linarith : Real.log (x : ℝ) ≤ 240 * (x : ℝ) ^ ((1 : ℝ) / 240)) 2
          rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / 240)) 2, ← Real.rpow_mul hx_pos.le,
            show ((1 : ℝ) / 240) * (2 : ℕ) = (1 : ℝ) / 120 by norm_num] at this; exact this
        have hbig : (2 : ℝ) * 240 ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 120) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
          have hlog_b : (1000000 : ℝ) ≤ Real.log (x : ℝ) := by
            have h0 : Real.exp (Real.exp (Real.exp 10000)) ≤ (x : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx_basic))
            have h1' : Real.exp (Real.exp 10000) ≤ Real.log (x : ℝ) := by
              have := Real.log_le_log (Real.exp_pos _) h0; rwa [Real.log_exp] at this
            have h2' : (10001 : ℝ) ≤ Real.exp 10000 := by linarith only [Real.add_one_le_exp (10000 : ℝ)]
            have h3' : (Real.exp 10000 / 2 + 1) ^ 2 ≤ Real.exp (Real.exp 10000) := by
              have := pow_le_pow_left₀ (by linarith only [h2'] : (0 : ℝ) ≤ Real.exp 10000 / 2 + 1)
                (Real.add_one_le_exp (Real.exp 10000 / 2)) 2
              rwa [← Real.exp_nat_mul, show (2 : ℕ) * (Real.exp 10000 / 2) = Real.exp 10000 by ring] at this
            nlinarith only [h1', h2', h3']
          have hp := pow_le_pow_left₀ (by linarith only [hlogx_pos] : (0 : ℝ) ≤ (1 : ℝ) / 240 * Real.log (x : ℝ) + 1)
            (Real.add_one_le_exp ((1 : ℝ) / 240 * Real.log (x : ℝ))) 2
          rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 : ℝ) / 240 * Real.log (x : ℝ)) = (1 : ℝ) / 120 * Real.log (x : ℝ) by ring] at hp
          rw [mul_comm (Real.log (x : ℝ)) ((1 : ℝ) / 120)]
          nlinarith only [hlog_b, hp]
        have hr : (x : ℝ) ^ ((1 : ℝ) / 60) = (x : ℝ) ^ ((1 : ℝ) / 120) * (x : ℝ) ^ ((1 : ℝ) / 120) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have hpos120 : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 120) := (Real.rpow_pos_of_pos hx_pos _).le
        have hmul := mul_le_mul_of_nonneg_right hbig hpos120
        linarith only [hl2, hr, hmul]
      have h3 : (x : ℝ) ^ ((1 : ℝ) / 60) / 2 ≤ ((⌊(x : ℝ) ^ α⌋₊ : ℕ) : ℝ) := by
        have hm := Real.rpow_le_rpow_of_exponent_le hx_ge1 hα
        have hx60 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 60 * Real.log (x : ℝ))]
        linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ α)]
      rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; linarith
    have hm1_r : (∑ m₁ ∈ Bd x d, (1 : ℝ) / (m₁ : ℝ)) ≤
        CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m₁ hm₁ ↦ by
        rcases Finset.mem_filter.mp hm₁ with ⟨hG, hsm⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG).1, hsm⟩) (fun _ _ _ ↦ by positivity)).trans
        (hrough_sum ⌊(x : ℝ) ^ ((7 : ℝ) / 15)⌋₊ (hy_d_le (7 / 15) (by norm_num))
          ((Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num))))
    have hk_r : (∑ k ∈ K_d, (1 : ℝ) / (k : ℝ)) ≤
        CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkR, hsm⟩
        rcases Finset.mem_Ioc.mp hkR with ⟨a, b⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, b⟩, hsm⟩) (fun _ _ _ ↦ by positivity)).trans
        (hrough_sum ⌊(x : ℝ) ^ ((1 : ℝ) / 60)⌋₊ (hy_d_le (1 / 60) (by norm_num))
          ((Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx_ge1 (by norm_num))))
    calc _ ≤ _ := hsum_big.trans hBig_eval
      _ ≤ (500000 * Real.exp (10 * (C0 : ℝ) + 2)) *
            (CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ))) *
            (CR * Real.log (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm1_r (by positivity)) hk_r
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C₃ * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
          dsimp [C₃]; ring
  exact hS₃_le _ rfl

set_option maxHeartbeats 800000 in
/-- Total additive energy bound `E(goodA x) ≤ C_tot * x` for all sufficiently large `x`. -/
private lemma exists_energy_le :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ x : ℕ, X₀ ≤ x →
      (((goodA x ×ˢ goodA x).filter (fun nn ↦ nn.1 + nn.1.totient = nn.2 + nn.2.totient)).card : ℝ) ≤
        C * (x : ℝ) := by
  classical
  obtain ⟨CI, XI, hCI_pos, hPair⟩ := exists_pairCount_le
  obtain ⟨C1, X1, hC1_pos, hW1⟩ := exists_W1_le
  obtain ⟨C2, X2, hC2_pos, hW2⟩ := exists_W2_le
  obtain ⟨C3, X3, hC3_pos, hW3⟩ := exists_W3_le
  obtain ⟨CM, hCM_pos, hMert⟩ := exists_mertens_prod_div_sub_one_le
  obtain ⟨Xy, hY⟩ := exists_yFn_bounds
  let X₀ := max (max (max XI X1) (max X2 X3)) (max (max Xy (2 ^ 120)) ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊)
  refine ⟨1 + CM * (CI * (C1 + C2 + C3)), X₀, by positivity, fun x hx ↦ ?_⟩
  have hxi : XI ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx1 : X1 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx2 : X2 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx3 : X3 ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hxy : Xy ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
  have hx120 : 2 ^ 120 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
  have ⟨hy16, _, _, _⟩ := hY x hxy
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlogy_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
  let D_set := (Finset.Icc 1 ⌊Real.log (x : ℝ)⌋₊).filter (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ yFn x)
  let E_all := (goodA x ×ˢ goodA x).filter (fun nn ↦ nn.1 + nn.1.totient = nn.2 + nn.2.totient)
  let diag := E_all.filter (fun nn ↦ nn.1 = nn.2)
  let off := E_all.filter (fun nn ↦ nn.1 ≠ nn.2)
  have hdiag_le : (diag.card : ℝ) ≤ (x : ℝ) := by
    have hsub : diag.image Prod.fst ⊆ Finset.Icc 1 x := fun n hn ↦ by
      obtain ⟨⟨n₁, n₂⟩, hm, rfl⟩ := Finset.mem_image.mp hn
      have ha := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
      exact goodA_subset_Icc x ha
    have hinj : Set.InjOn Prod.fst (diag : Set (ℕ × ℕ)) := fun a ha b hb heq ↦ by
      have hae := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hbe := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      exact Prod.ext heq (by rw [← hae, heq, hbe])
    have hc : diag.card ≤ x := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hc
  -- Cover `off` by `d ∈ D_set`, `(m, m₁) ∈ offDiag x d`, `(p, p₁)` counted by `pairCount x m m₁`!
  have hoff_le : (off.card : ℝ) ≤ ∑ d ∈ D_set, ∑ mm ∈ offDiag x d, (pairCount x mm.1 mm.2 : ℝ) := by
    let cov := D_set.biUnion fun d ↦ (offDiag x d).biUnion fun mm ↦
      ((((Finset.Ioc (x / (2 * mm.1)) (x / mm.1)).filter Nat.Prime) ×ˢ
        ((Finset.Ioc (x / (2 * mm.2)) (x / mm.2)).filter Nat.Prime)).filter
        (fun pp ↦ mm.1 * pp.1 + (mm.1 * pp.1).totient = mm.2 * pp.2 + (mm.2 * pp.2).totient)).image
          (fun pp ↦ (mm.1 * pp.1, mm.2 * pp.2))
    have hsub_off : off ⊆ cov := by
      intro ⟨n, n₁⟩ hmem
      rcases Finset.mem_filter.mp hmem with ⟨hE, hne⟩
      rcases Finset.mem_filter.mp hE with ⟨hprod, heq⟩
      rcases Finset.mem_product.mp hprod with ⟨hn, hn₁⟩
      obtain ⟨m, hm, hn_img⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn_img
      obtain ⟨m₁, hm₁, hn₁_img⟩ := Finset.mem_biUnion.mp hn₁
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hn₁_img
      have ⟨_, _, _, _, _, _, _, hm3, hm_hi, _, _, _, h51, h521, _, h523, _, _⟩ := goodM_props hx120 hm
      have ⟨_, _, _, _, _, _, _, hm₁3, hm₁_hi, _, _, _, _, h521₁, _, h523₁, _, _⟩ := goodM_props hx120 hm₁
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp₁_pr := (Finset.mem_filter.mp hp₁).2
      have ⟨_, hlogx_big, _⟩ := large_x_basic (max_le hx120 (((le_max_right _ _).trans (le_max_right _ _)).trans hx))
      have hgt_mp : ∀ {a b c : ℕ}, (a : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) → (c : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) →
          b ∈ (Finset.Ioc (x / (2 * a)) (x / a)).filter Nat.Prime → 2 * c < b := by
        intro a b c ha hc hb
        have ha_pos : 0 < a := by
          by_contra h0
          have ha0 : a = 0 := Nat.eq_zero_of_not_pos h0
          subst ha0; simp at hb
        have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
        have h2a : ((2 * a : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by push_cast; linarith
        have hx15 : (100 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
        have heq_p : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 15) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
        have hgap : 2 * (x : ℝ) ^ ((7 : ℝ) / 15) < (x : ℝ) / (2 * (x : ℝ) ^ ((7 : ℝ) / 15)) - 1 := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
          nlinarith [heq_p, hx15, hge1, show (0 : ℝ) < (x : ℝ) ^ ((7 : ℝ) / 15) by positivity]
        have hd1 : (x : ℝ) / ((2 * a : ℕ) : ℝ) - 1 ≤ ((x / (2 * a) : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          have := Nat.div_add_mod x (2 * a); have := Nat.mod_lt x (by omega : 0 < 2 * a)
          exact_mod_cast (by nlinarith : x ≤ (x / (2 * a) + 1) * (2 * a))
        have hd2 := sub_le_sub_right (div_le_div_of_nonneg_left hx_pos.le (by positivity) h2a) 1
        exact_mod_cast (by push_cast; linarith [show ((x / (2 * a) : ℕ) : ℝ) < b by exact_mod_cast hlo] : ((2 * c : ℕ) : ℝ) < b)
      have hm_lt_p : m < p := by have := hgt_mp hm_hi hm_hi hp; omega
      have hm₁_lt_p₁ : m₁ < p₁ := by have := hgt_mp hm₁_hi hm₁_hi hp₁; omega
      have hphi_ne : m.totient ≠ m₁.totient := fun hphi ↦ by
        have htot1 : (m * p).totient = m.totient * (p - 1) := by
          rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr
            fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp_pr]
        have htot2 : (m₁ * p₁).totient = m₁.totient * (p₁ - 1) := by
          rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp₁_pr).mpr
            fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp₁_pr]
        have hmul : (m + m.totient) * p = (m₁ + m₁.totient) * p₁ := by
          have hz : ((m * p + m.totient * (p - 1) : ℕ) : ℤ) = ((m₁ * p₁ + m₁.totient * (p₁ - 1) : ℕ) : ℤ) := by
            rw [← htot1, ← htot2]; exact_mod_cast heq
          push_cast [hp_pr.pos, hp₁_pr.pos] at hz
          rw [hphi] at hz
          have : ((m + m₁.totient : ℕ) : ℤ) * p = ((m₁ + m₁.totient : ℕ) : ℤ) * p₁ := by push_cast; linarith
          rw [hphi]; exact_mod_cast this
        have hlt1 : m₁ + m₁.totient < p := by
          have := hgt_mp hm_hi hm₁_hi hp; have := Nat.totient_le m₁; omega
        have hlt2 : m + m.totient < p₁ := by
          have := hgt_mp hm₁_hi hm_hi hp₁; have := Nat.totient_le m; omega
        have hpeq : p = p₁ := by
          have hd1 : p ∣ (m₁ + m₁.totient) * p₁ := ⟨m + m.totient, by linarith⟩
          have hnd : ¬ p ∣ m₁ + m₁.totient := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
          exact (Nat.prime_dvd_prime_iff_eq hp_pr hp₁_pr).mp ((hp_pr.dvd_mul.mp hd1).resolve_left hnd)
        subst hpeq
        have hm_eq : m = m₁ := by
          have := Nat.eq_of_mul_eq_mul_right hp_pr.pos hmul; omega
        exact hne (by rw [hm_eq])
      have hsm_mp : ∀ {a b : ℕ}, 3 ≤ a → isGood52_1 x a → isGood52_3 x a → b.Prime → yFn x < b → a < b →
          smoothPart (a * b + (a * b).totient) (yFn x) = smoothPart a (yFn x) := by
        intro a b ha3 h521a h523a hb hyb hab
        have htot : (a * b).totient = a.totient * (b - 1) := by
          rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hb).mpr
            fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hb]
        have hval_eq_p : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ yFn x →
            (a * b + (a * b).totient).factorization ℓ = a.factorization ℓ := by
          intro ℓ hℓ hℓy
          let e := a.factorization ℓ
          have hℓe_le : ℓ ^ e ≤ yFn x := by
            by_cases he0 : e = 0
            · rw [he0, pow_zero]; omega
            · by_contra hgt; push Not at hgt
              exact h523a ℓ e hℓ hℓy hgt (Nat.ordProj_dvd a ℓ)
          have hℓ_phi : ℓ ^ (e + 1) ∣ a.totient := by
            by_cases he0 : e = 0
            · rw [he0]; simpa using (by simpa using h521a ℓ 1 hℓ (by decide) (by simpa using hℓy) : ℓ ^ 2 ∣ a.totient) |>
                dvd_trans (pow_dvd_pow ℓ (by decide : 1 ≤ 2))
            · exact dvd_trans (pow_dvd_pow ℓ (by omega : e + 1 ≤ 2 * e)) (h521a ℓ e hℓ (by omega) hℓe_le)
          have hℓ_ab : ℓ ^ e ∣ a * b + (a * b).totient := by
            have hrew : a * b + (a * b).totient = a * b + a.totient * (b - 1) := by rw [htot]
            rw [hrew]
            exact dvd_add ((Nat.ordProj_dvd a ℓ).trans (dvd_mul_right _ _))
              ((dvd_trans (pow_dvd_pow ℓ (by omega : e ≤ e + 1)) hℓ_phi).trans (dvd_mul_right _ _))
          have hℓ_nab : ¬ ℓ ^ (e + 1) ∣ a * b + (a * b).totient := by
            intro hd
            have hrew : a * b + (a * b).totient = a * b + a.totient * (b - 1) := by rw [htot]
            rw [hrew] at hd
            have hd_ab : ℓ ^ (e + 1) ∣ a * b :=
              (Nat.dvd_add_left (hℓ_phi.trans (dvd_mul_right _ _))).mp hd
            have hcop_b : (ℓ ^ (e + 1)).Coprime b :=
              ((Nat.coprime_primes hℓ hb).mpr (by omega)).pow_left _
            exact Nat.pow_succ_factorization_not_dvd (by omega) hℓ (hcop_b.dvd_of_dvd_mul_right hd_ab)
          have hpos_lhs : a * b + (a * b).totient ≠ 0 := (Nat.add_pos_left (Nat.mul_pos (by omega) hb.pos) _).ne'
          exact le_antisymm
            (by by_contra hgt; push Not at hgt; exact hℓ_nab ((Nat.Prime.pow_dvd_iff_le_factorization hℓ hpos_lhs).mpr hgt))
            ((Nat.Prime.pow_dvd_iff_le_factorization hℓ hpos_lhs).mp hℓ_ab)
        dsimp [smoothPart]
        refine Finset.prod_congr ?_ (fun ℓ hℓ ↦ by
          rw [hval_eq_p ℓ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1) (Finset.mem_filter.mp hℓ).2])
        have hpos_lhs : a * b + (a * b).totient ≠ 0 := (Nat.add_pos_left (Nat.mul_pos (by omega) hb.pos) _).ne'
        ext ℓ; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hpos_lhs,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨⟨hℓ, hℓd⟩, hℓy⟩
          have hv : 0 < (a * b + (a * b).totient).factorization ℓ :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
              (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hℓ, hℓd, hpos_lhs⟩))
          rw [hval_eq_p ℓ hℓ hℓy] at hv
          exact ⟨⟨hℓ, Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hv.ne'), by omega⟩, hℓy⟩
        · rintro ⟨⟨hℓ, hℓd, _⟩, hℓy⟩
          have hv : 0 < a.factorization ℓ :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
              (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hℓ, hℓd, by omega⟩))
          rw [← hval_eq_p ℓ hℓ hℓy] at hv
          exact ⟨⟨hℓ, Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hv.ne')⟩, hℓy⟩
      have hlog2_nn : 0 ≤ Real.log (Real.log (x : ℝ)) :=
        (Real.log_pos (by linarith [hlogx_big] : (1 : ℝ) < Real.log (x : ℝ))).le
      have hy_le_1740 : (yFn x : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := by
        have hy_l2 : (yFn x : ℝ) ≤ Real.log (x : ℝ) :=
          ((hY x hxy).2.2.1.trans (div_le_self hlog2_nn (by linarith [(hY x hxy).2.1]))).trans
            (by linarith [Real.log_le_sub_one_of_pos hlogx_pos])
        have h3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((17 : ℝ) / 80))
        rw [Real.log_rpow hx_pos] at h3
        have h4 : (80 : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 80) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]; linarith [Real.add_one_le_exp ((17 : ℝ) / 80 * Real.log (x : ℝ))]
        have he : (x : ℝ) ^ ((17 : ℝ) / 40) = (x : ℝ) ^ ((17 : ℝ) / 80) * (x : ℝ) ^ ((17 : ℝ) / 80) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        nlinarith [show (0 : ℝ) < (x : ℝ) ^ ((17 : ℝ) / 80) by positivity]
      have hy_lt_p : yFn x < p := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hm_lo, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 hm
        have : yFn x ≤ m := by exact_mod_cast (hy_le_1740.trans hm_lo.le)
        omega
      have hy_lt_p₁ : yFn x < p₁ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hm₁_lo, _, _, _, _, _, _, _, _⟩ := goodM_props hx120 hm₁
        have : yFn x ≤ m₁ := by exact_mod_cast (hy_le_1740.trans hm₁_lo.le)
        omega
      have hd_eq : smoothPart m (yFn x) = smoothPart m₁ (yFn x) := by
        have h1 := hsm_mp hm3 h521 h523 hp_pr hy_lt_p hm_lt_p
        have h2 := hsm_mp hm₁3 h521₁ h523₁ hp₁_pr hy_lt_p₁ hm₁_lt_p₁
        rw [← h1, heq, h2]
      set d := smoothPart m (yFn x)
      have ⟨hd_pos, _, _, hdh, hd_sm, _, hd_log, _, _⟩ := h_def_props hx120 hy16 hm hm₁ hd_eq
      have hdivc : (d * hval_eq d m m₁) ∣ ((m.totient : ℤ) - (m₁.totient : ℤ)).natAbs := by
        have htot1 : (m * p).totient = m.totient * (p - 1) := by
          rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr
            fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp_pr]
        have htot2 : (m₁ * p₁).totient = m₁.totient * (p₁ - 1) := by
          rw [Nat.totient_mul (((Nat.Prime.coprime_iff_not_dvd hp₁_pr).mpr
            fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm), Nat.totient_prime hp₁_pr]
        have hz : ((m + m.totient : ℕ) : ℤ) * p - ((m₁ + m₁.totient : ℕ) : ℤ) * p₁ =
            (m.totient : ℤ) - (m₁.totient : ℤ) := by
          have hcast : ((m * p + m.totient * (p - 1) : ℕ) : ℤ) = ((m₁ * p₁ + m₁.totient * (p₁ - 1) : ℕ) : ℤ) := by
            rw [← htot1, ← htot2]; exact_mod_cast heq
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp_pr.pos, Nat.cast_one,
            Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp₁_pr.pos, Nat.cast_one] at hcast
          rw [Nat.cast_add, Nat.cast_add]; linarith only [hcast]
        have hdc : ((d * hval_eq d m m₁ : ℕ) : ℤ) ∣ (m.totient : ℤ) - (m₁.totient : ℤ) :=
          hz ▸ dvd_sub ((Int.natCast_dvd_natCast.mpr (hdh ▸ Nat.gcd_dvd_left _ _)).mul_right _)
            ((Int.natCast_dvd_natCast.mpr (hdh ▸ Nat.gcd_dvd_right _ _)).mul_right _)
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdc
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_floor hd_log⟩, hd_sm⟩,
        Finset.mem_biUnion.mpr ⟨(m, m₁), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm, rfl⟩, Finset.mem_filter.mpr ⟨hm₁, hd_eq.symm⟩⟩,
           hphi_ne, hdivc⟩,
          Finset.mem_image.mpr ⟨(p, p₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp₁⟩, heq⟩, rfl⟩⟩⟩
    have hc := (Finset.card_le_card hsub_off).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ ↦
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)))
    exact_mod_cast hc
  -- Bound each `d ∈ D_set` slice via `hPair`, `hW1`, `hW2`, `hW3`!
  have hEd : ∀ d ∈ D_set, (∑ mm ∈ offDiag x d, (pairCount x mm.1 mm.2 : ℝ)) ≤
      CI * (C1 + C2 + C3) * (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, _⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_log : (d : ℝ) ≤ Real.log (x : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le hlogx_pos.le)
    let A1 := (offDiag x d).filter (fun mm ↦ (x : ℝ) ^ ((1 : ℝ) / 3) < (hval_eq d mm.1 mm.2 : ℝ))
    let A2 := (offDiag x d).filter (fun mm ↦
      (x : ℝ) ^ ((1 : ℝ) / 20) < (hval_eq d mm.1 mm.2 : ℝ) ∧ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3))
    let A3 := (offDiag x d).filter (fun mm ↦ (hval_eq d mm.1 mm.2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 20))
    have hcov : offDiag x d ⊆ A1 ∪ A2 ∪ A3 := fun mm hmm ↦ by
      by_cases h1 : (x : ℝ) ^ ((1 : ℝ) / 3) < (hval_eq d mm.1 mm.2 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmm, h1⟩))
      · by_cases h2 : (x : ℝ) ^ ((1 : ℝ) / 20) < (hval_eq d mm.1 mm.2 : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmm, h2, le_of_not_gt h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmm, le_of_not_gt h2⟩)
    have hsum_split : (∑ mm ∈ offDiag x d, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
        (C1 + C2 + C3) * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by
      have hu (s t : Finset (ℕ × ℕ)) :
          (∑ mm ∈ s ∪ t, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) ≤
          (∑ mm ∈ s, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) +
          (∑ mm ∈ t, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) := by
        have h := Finset.sum_union_inter (s₁ := s) (s₂ := t)
          (f := fun mm : ℕ × ℕ ↦ (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))
        have hi : 0 ≤ ∑ mm ∈ s ∩ t,
            (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)) :=
          Finset.sum_nonneg fun mm _ ↦ by have := Mfactor_ge_one x mm.1 mm.2; positivity
        linarith only [h, hi]
      have h0 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun mm : ℕ × ℕ ↦ (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))
        hcov fun mm _ _ ↦ by have := Mfactor_ge_one x mm.1 mm.2; positivity
      have h1 := hu (A1 ∪ A2) A3; have h2 := hu A1 A2
      have bw1 := hW1 x d hx1 hd1 hd_log
      have bw2 := hW2 x d hx2 hd1 hd_log
      have bw3 := hW3 x d hx3 hd1 hd_log
      calc (∑ mm ∈ offDiag x d, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)))
          ≤ (∑ mm ∈ A1, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) +
              (∑ mm ∈ A2, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) +
              (∑ mm ∈ A3, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) :=
            h0.trans (h1.trans (add_le_add h2 le_rfl))
        _ ≤ C1 * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 +
              C2 * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 +
              C3 * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 :=
            add_le_add (add_le_add bw1 bw2) bw3
        _ = (C1 + C2 + C3) * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2 := by ring
    calc ∑ mm ∈ offDiag x d, (pairCount x mm.1 mm.2 : ℝ)
        ≤ ∑ mm ∈ offDiag x d, CI * ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            ((hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ))) := by
          refine Finset.sum_le_sum fun ⟨m, m₁⟩ hmm ↦ ?_
          rcases Finset.mem_filter.mp hmm with ⟨hprod, hphi, _⟩
          rcases Finset.mem_product.mp hprod with ⟨hmB, hm₁B⟩
          have hd_eq : smoothPart m (yFn x) = smoothPart m₁ (yFn x) :=
            (Finset.mem_filter.mp hmB).2.trans (Finset.mem_filter.mp hm₁B).2.symm
          have hp := hPair x hxi m m₁ (Finset.mem_filter.mp hmB).1 (Finset.mem_filter.mp hm₁B).1 hd_eq hphi
          rwa [(Finset.mem_filter.mp hmB).2] at hp
      _ = CI * ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            ∑ mm ∈ offDiag x d, (hval_eq d mm.1 mm.2 : ℝ) * Mfactor x mm.1 mm.2 / ((mm.1 : ℝ) * (mm.2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ CI * ((x : ℝ) * (d : ℝ) * Real.log (yFn x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            ((C1 + C2 + C3) * (Real.log (x : ℝ)) ^ 2 / ((d : ℝ) * Real.log (yFn x : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_split (by positivity)
      _ = CI * (C1 + C2 + C3) * (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) := by
          field_simp [hlogx_pos.ne', hlogy_pos.ne', show (d : ℝ) ≠ 0 by positivity]
  have hD_sum : (∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) ≤ CM * Real.log (yFn x : ℝ) := by
    let M_y := ∏ p ∈ Nat.primesLE (yFn x), p
    have hMy_pos : 1 ≤ M_y := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos
    have hsub_D : D_set ⊆ (Finset.Icc 1 ⌊Real.log (x : ℝ)⌋₊).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → p ∣ d → p ∣ M_y) := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdp⟩
      exact Finset.mem_filter.mpr ⟨hdI, fun p hp hpd ↦
        Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hdp p hp hpd, hp⟩)⟩
    have hpf_eq : M_y.primeFactors = Nat.primesLE (yFn x) := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Nat.mem_primesLE]
      constructor
      · rintro ⟨hp, hpd, _⟩
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod_nat hp _ _ hpd
        have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hq)).mp hpq
        exact ⟨heq ▸ Nat.le_of_mem_primesLE hq, hp⟩
      · rintro ⟨hle, hp⟩; exact ⟨hp, Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hle, hp⟩), by omega⟩
    calc ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)
        ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_D (fun _ _ _ ↦ by positivity)
      _ ≤ (M_y : ℝ) / (M_y.totient : ℝ) := sum_smooth_inv_le_div_totient hMy_pos
      _ = ∏ p ∈ Nat.primesLE (yFn x), (p : ℝ) / ((p : ℝ) - 1) := by
          rw [← prod_primeFactors_div_sub_one_eq_div_totient hMy_pos, hpf_eq]
      _ ≤ CM * Real.log (yFn x : ℝ) := hMert (yFn x) (by omega)
  have hE_eq : E_all.card = diag.card + off.card := by
    have h := Finset.card_filter_add_card_filter_not (s := E_all) (p := fun nn : ℕ × ℕ ↦ nn.1 = nn.2)
    simpa [diag, off] using h.symm
  calc (E_all.card : ℝ)
      = (diag.card : ℝ) + (off.card : ℝ) := by exact_mod_cast hE_eq
    _ ≤ (x : ℝ) + ∑ d ∈ D_set, CI * (C1 + C2 + C3) * (x : ℝ) / ((d : ℝ) * Real.log (yFn x : ℝ)) :=
        add_le_add hdiag_le (hoff_le.trans (Finset.sum_le_sum hEd))
    _ = (x : ℝ) + (CI * (C1 + C2 + C3) * (x : ℝ) / Real.log (yFn x : ℝ)) * ∑ d ∈ D_set, (1 : ℝ) / d := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ (x : ℝ) + (CI * (C1 + C2 + C3) * (x : ℝ) / Real.log (yFn x : ℝ)) * (CM * Real.log (yFn x : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hD_sum (by positivity)) _
    _ = (1 + CM * (CI * (C1 + C2 + C3))) * (x : ℝ) := by
        field_simp [hlogy_pos.ne']

/-- Main theorem (`[GIL24]`, Theorem 1.2 / Erdős Problem `#822`):
the set `{n + φ(n) | n ∈ ℕ}` has positive lower density (pure Mathlib statement). -/
theorem erdos_822_main :
    0 < Filter.atTop.liminf fun (b : ℕ) ↦
      ((((Set.range fun n => n + Nat.totient n) ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) /
        ((Set.univ ∩ Set.Iio b).ncard : ℝ) := by
  classical
  obtain ⟨XA, hA⟩ := exists_goodA_card_ge
  obtain ⟨CE, XE, hCE_pos, hE⟩ := exists_energy_le
  let X₀ : ℕ := max (max XA XE) 3
  let c : ℝ := 1 / (640000 ^ 2 * CE)
  have hc_pos : 0 < c := by positivity
  -- Cauchy–Schwarz gives `|S_x| ≥ c * x` for every `x ≥ X₀`.
  have hS_ge : ∀ x : ℕ, X₀ ≤ x →
      c * (x : ℝ) ≤ (((goodA x).image (fun n ↦ n + n.totient)).card : ℝ) := by
    intro x hx
    have hxa : XA ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hxe : XE ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hx2 : 2 ≤ x := le_trans (by decide : 2 ≤ 3) ((le_max_right _ _).trans hx)
    let Sx := (goodA x).image (fun n ↦ n + n.totient)
    let r (u : ℕ) : ℕ := ((goodA x).filter (fun n ↦ n + n.totient = u)).card
    have hsum_r : ∑ u ∈ Sx, (r u : ℝ) = ((goodA x).card : ℝ) := by
      have hnat : ∑ u ∈ Sx, r u = (goodA x).card := by
        dsimp [r, Sx]
        rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun n h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext n; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun hn ↦ ⟨n + n.totient, ⟨n, hn, rfl⟩, hn, rfl⟩⟩
      exact_mod_cast hnat
    have hsum_r2 : ∑ u ∈ Sx, (r u : ℝ) ^ 2 =
        (((goodA x ×ˢ goodA x).filter (fun nn ↦ nn.1 + nn.1.totient = nn.2 + nn.2.totient)).card : ℝ) := by
      have hnat : ∑ u ∈ Sx, r u ^ 2 =
          ((goodA x ×ˢ goodA x).filter (fun nn ↦ nn.1 + nn.1.totient = nn.2 + nn.2.totient)).card := by
        have hterm : ∀ u ∈ Sx, r u ^ 2 =
            (((goodA x).filter (fun n ↦ n + n.totient = u)) ×ˢ
             ((goodA x).filter (fun n ↦ n + n.totient = u))).card := fun u _ ↦ by
          rw [Finset.card_product, sq]
        rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦
          Finset.disjoint_left.mpr fun nn h1 h2 ↦
            hne ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
                 (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2))]
        congr 1; ext ⟨n₁, n₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
        constructor
        · rintro ⟨u, _, ⟨hn₁, h1⟩, ⟨hn₂, h2⟩⟩; exact ⟨⟨hn₁, hn₂⟩, h1.trans h2.symm⟩
        · rintro ⟨⟨hn₁, hn₂⟩, heq⟩
          exact ⟨n₁ + n₁.totient, Finset.mem_image.mpr ⟨n₁, hn₁, rfl⟩, ⟨hn₁, rfl⟩, ⟨hn₂, heq.symm⟩⟩
      exact_mod_cast hnat
    have hCS : ((goodA x).card : ℝ) ^ 2 ≤ (Sx.card : ℝ) * (CE * (x : ℝ)) := by
      calc ((goodA x).card : ℝ) ^ 2
          = (∑ u ∈ Sx, (r u : ℝ)) ^ 2 := by rw [hsum_r]
        _ ≤ (Sx.card : ℝ) * ∑ u ∈ Sx, (r u : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = (Sx.card : ℝ) *
              (((goodA x ×ˢ goodA x).filter (fun nn ↦ nn.1 + nn.1.totient = nn.2 + nn.2.totient)).card : ℝ) := by
            rw [hsum_r2]
        _ ≤ (Sx.card : ℝ) * (CE * (x : ℝ)) := mul_le_mul_of_nonneg_left (hE x hxe) (Nat.cast_nonneg _)
    have hA_sq : ((x : ℝ) / 640000) ^ 2 ≤ ((goodA x).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hA x hxa) 2
    have hcomb : (x : ℝ) ^ 2 / 640000 ^ 2 ≤ (Sx.card : ℝ) * (CE * (x : ℝ)) := by
      calc (x : ℝ) ^ 2 / 640000 ^ 2 = ((x : ℝ) / 640000) ^ 2 := by ring
        _ ≤ ((goodA x).card : ℝ) ^ 2 := hA_sq
        _ ≤ (Sx.card : ℝ) * (CE * (x : ℝ)) := hCS
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
    dsimp [c]
    have : 1 / (640000 ^ 2 * CE) * (x : ℝ) * (CE * (x : ℝ)) = (x : ℝ) ^ 2 / 640000 ^ 2 := by
      field_simp [hCE_pos.ne']
    nlinarith [hcomb, this, mul_pos hCE_pos hx_pos]
  -- Convert `hS_ge` to `0 < c / 3 ≤ Set.lowerDensity`!
  let A : Set ℕ := Set.range fun n ↦ n + n.totient
  let pd (N : ℕ) : ℝ := (((A ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / ((Set.univ ∩ Set.Iio N).ncard : ℝ)
  have hpd_ge : ∀ N : ℕ, 2 * X₀ + 4 ≤ N → c / 3 ≤ pd N := by
    intro N hN
    let x := N / 2 - 1
    have hx_ge : X₀ ≤ x := by dsimp [x]; omega
    have h2x_lt : 2 * x < N := by dsimp [x]; omega
    have hN_le : N ≤ 2 * x + 3 := by dsimp [x]; omega
    let Sx := (goodA x).image (fun n ↦ n + n.totient)
    have hsub : (Sx : Set ℕ) ⊆ (A ∩ Set.univ) ∩ Set.Iio N := by
      intro u hu
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      have hnI := Finset.mem_Icc.mp (goodA_subset_Icc x hn)
      have htot_le : n.totient ≤ n := Nat.totient_le n
      have hlt_N : n + n.totient < N := by omega
      exact ⟨⟨⟨n, rfl⟩, Set.mem_univ _⟩, hlt_N⟩
    have hnum_ge : (Sx.card : ℝ) ≤ (((A ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) := by
      have hfin : ((A ∩ Set.univ) ∩ Set.Iio N).Finite :=
        (Set.finite_Iio N).subset Set.inter_subset_right
      have hcard := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at hcard
      exact_mod_cast hcard
    have hden_eq : ((Set.univ ∩ Set.Iio N).ncard : ℝ) = (N : ℝ) := by
      rw [Set.univ_inter, show Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) by
        ext k; simp, Set.ncard_coe_finset, Finset.card_range]
    change c / 3 ≤ (((A ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / ((Set.univ ∩ Set.Iio N).ncard : ℝ)
    rw [hden_eq, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N))]
    have hN_r : (N : ℝ) ≤ 3 * (x : ℝ) := by
      have hx3 : 3 ≤ x := (le_max_right _ _).trans hx_ge
      exact_mod_cast (by omega : N ≤ 3 * x)
    calc c / 3 * (N : ℝ) ≤ c / 3 * (3 * (x : ℝ)) := mul_le_mul_of_nonneg_left hN_r (by positivity)
      _ = c * (x : ℝ) := by ring
      _ ≤ (Sx.card : ℝ) := hS_ge x hx_ge
      _ ≤ (((A ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) := hnum_ge
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop pd := by
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
    change (((A ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / ((Set.univ ∩ Set.Iio N).ncard : ℝ) ≤ 1
    have hden : ((Set.univ ∩ Set.Iio N).ncard : ℝ) = (N : ℝ) := by
      rw [Set.univ_inter, show Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) by
        ext k; simp, Set.ncard_coe_finset, Finset.card_range]
    rw [hden, div_le_one (Nat.cast_pos.mpr (by omega : 0 < N))]
    have hfin : (Set.univ ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have := Set.ncard_le_ncard (show (A ∩ Set.univ) ∩ Set.Iio N ⊆ Set.univ ∩ Set.Iio N by
      intro x hx; exact ⟨Set.mem_univ _, hx.2⟩) hfin
    rw [← hden]; exact_mod_cast this
  have hlow : c / 3 ≤ Filter.liminf pd Filter.atTop :=
    Filter.le_liminf_of_le (hbdd.isCoboundedUnder_ge) (Filter.eventually_atTop.mpr ⟨2 * X₀ + 4, hpd_ge⟩)
  linarith [show 0 < c / 3 by positivity]

end JSP000678
