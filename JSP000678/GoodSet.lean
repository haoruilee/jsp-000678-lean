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

public import JSP000678.SieveTools

/-!
# Good Sets `goodM` and `goodA` for JSP-000678 (Erdős Problem #822)

Formalizes Lemmas 5.1–5.4 and the lower bound `|A| ≫ x` from
Gabdullin–Iudelevich–Luca (2024), Section 5.1:
- `yFn x = ⌊log₂ x / (100 log₃ x)⌋₊`
- `isGood51`: `D(m, y) ≤ log x` (Markov + Mertens)
- `isGood52_1`: `p^{2a} ∣ φ(m)` for every prime power `p^a ≤ y` (Brun's pure sieve + Siegel–Walfisz)
- `isGood52_2`: `P⁺(gcd(m, φ(m))) ≤ y` (Mertens on `(y, log₂ x]` + Brun–Titchmarsh on `p > log₂ x`)
- `isGood52_3`: `p^a ∤ m` for every `p ≤ y < p^a` (Brun–Titchmarsh at `k = 1`)
- `smoothPart_add_totient_eq`: `D(m + φ(m), y) = D(m, y)` (Lemma 5.2(4))
- `isGood53`: `∑_{p ∣ φ(m), p > log₂ x} 1/p ≤ 1` (Brun–Titchmarsh + Markov)
- `isGood54`: `∑_{p ∣ m + φ(m)} 1/p ≤ C₀` (`C₀ = 100000`) (Brun–Titchmarsh + Markov)
- `goodM x`, `goodA x`, unique factorization of `m = k r q` and `n = m p`, and `|goodA x| ≥ c * x`.
-/

public section

namespace JSP000678

open Finset Nat Classical

private lemma sum_biUnion_le_g {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-! ### 1. Parameters and predicates -/

/-- Smoothness cutoff `y(x) = ⌊log₂ x / (100 log₃ x)⌋₊`. -/
@[expose] noncomputable def yFn (x : ℕ) : ℕ :=
  ⌊Real.log (Real.log (x : ℝ)) / (100 * Real.log (Real.log (Real.log (x : ℝ))))⌋₊

/-- Concrete constant `C₀` for Lemma 5.4 (`∑_{π ∣ m + φ(m)} 1/π ≤ C₀`). -/
@[expose] def C0 : ℕ := 100000

@[expose] def isGood51 (x m : ℕ) : Prop :=
  (smoothPart m (yFn x) : ℝ) ≤ Real.log (x : ℝ)

@[expose] def isGood52_1 (x m : ℕ) : Prop :=
  ∀ p a : ℕ, p.Prime → 1 ≤ a → p ^ a ≤ yFn x → p ^ (2 * a) ∣ m.totient

@[expose] def isGood52_2 (x m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m.totient → p ≤ yFn x

@[expose] def isGood52_3 (x m : ℕ) : Prop :=
  ∀ p a : ℕ, p.Prime → p ≤ yFn x → yFn x < p ^ a → ¬ p ^ a ∣ m

@[expose] def isGood53 (x m : ℕ) : Prop :=
  (∑ p ∈ m.totient.primeFactors.filter (fun p : ℕ ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ)),
    (1 : ℝ) / p) ≤ 1

@[expose] def isGood54 (_x m : ℕ) : Prop :=
  (∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p) ≤ (C0 : ℝ)

@[expose] noncomputable def kRange (x : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / 120)⌋₊ ⌊(x : ℝ) ^ ((1 : ℝ) / 60)⌋₊

@[expose] noncomputable def rRange (x : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊ ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊).filter Nat.Prime

@[expose] noncomputable def qRange (x : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊).filter Nat.Prime

@[expose] def isGoodM (x m : ℕ) : Prop :=
  ∃ k ∈ kRange x, ∃ r ∈ rRange x, ∃ q ∈ qRange x,
    m = k * r * q ∧
    isGood52_1 x k ∧
    isGood52_3 x k ∧
    isGood51 x m ∧
    isGood52_1 x m ∧
    isGood52_2 x m ∧
    isGood52_3 x m ∧
    isGood53 x m ∧
    isGood54 x m

@[expose] noncomputable def goodM (x : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 ⌊(x : ℝ) ^ ((7 : ℝ) / 15)⌋₊).filter (isGoodM x)

@[expose] noncomputable def goodA (x : ℕ) : Finset ℕ :=
  (goodM x).biUnion fun m ↦
    ((Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime).image (m * ·)

/-! ### 2. Elementary arithmetic helpers (`φ` divisibility, prime reciprocal-square tail, Lemma 5.2(4)) -/

/-- For any `a ∣ b`, `a.totient ∣ b.totient`. -/
theorem totient_dvd_totient_of_dvd {a b : ℕ} (hd : a ∣ b) : a.totient ∣ b.totient := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have ha : a ≠ 0 := fun h0 ↦ hb (by rw [h0] at hd; exact zero_dvd_iff.mp hd)
    have hfa : a.totient = ∏ p ∈ a.primeFactors, (p - 1) * p ^ (a.factorization p - 1) := by
      rw [Nat.totient_eq_prod_factorization ha]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm]
    have hfb : b.totient = ∏ p ∈ b.primeFactors, (p - 1) * p ^ (b.factorization p - 1) := by
      rw [Nat.totient_eq_prod_factorization hb]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm]
    rw [hfa, hfb]
    have hsub : a.primeFactors ⊆ b.primeFactors := fun p hp ↦ by
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpa, _⟩
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpa.trans hd, hb⟩
    calc ∏ p ∈ a.primeFactors, (p - 1) * p ^ (a.factorization p - 1)
        ∣ ∏ p ∈ a.primeFactors, (p - 1) * p ^ (b.factorization p - 1) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
            mul_dvd_mul_left (p - 1) (Nat.pow_dvd_pow p (Nat.sub_le_sub_right
              (Nat.factorization_le_iff_dvd ha hb |>.mpr hd p) 1))
      _ ∣ ∏ p ∈ b.primeFactors, (p - 1) * p ^ (b.factorization p - 1) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- If `q₁, q₂` are distinct primes dividing `m` with `q₁ ≡ q₂ ≡ 1 [MOD t]`, then `t ^ 2 ∣ φ(m)`. -/
theorem sq_dvd_totient_of_two_primes_mod_one {m t q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hd₁ : q₁ ∣ m) (hd₂ : q₂ ∣ m) (hm₁ : q₁ ≡ 1 [MOD t]) (hm₂ : q₂ ≡ 1 [MOD t]) :
    t ^ 2 ∣ m.totient := by
  have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hdvd : q₁ * q₂ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have ht₁ : t ∣ q₁ - 1 := by
    have h := (Nat.modEq_iff_dvd' hq₁.pos).mp hm₁.symm
    exact h
  have ht₂ : t ∣ q₂ - 1 := by
    have h := (Nat.modEq_iff_dvd' hq₂.pos).mp hm₂.symm
    exact h
  have hphi_q : t ^ 2 ∣ (q₁ * q₂).totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hq₁, Nat.totient_prime hq₂, sq]
    exact mul_dvd_mul ht₁ ht₂
  exact hphi_q.trans (totient_dvd_totient_of_dvd hdvd)

/-- If a prime `p` divides both `m` and `φ(m)` (`m > 0`), then either `p ^ 2 ∣ m`
or there exists a prime `q ∣ m` with `q ≡ 1 [MOD p]` and `2 * p < q` (provided `3 ≤ p`). -/
theorem sq_dvd_or_exists_prime_mod_one {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hpm : p ∣ m) (hpphi : p ∣ m.totient) :
    p ^ 2 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 2 * p < q ∧ q ≡ 1 [MOD p] := by
  by_cases hsq : p ^ 2 ∣ m
  · exact Or.inl hsq
  · right
    have he1 : m.factorization p = 1 := by
      have hge : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm.ne').mp hpm
      have hlt : m.factorization p < 2 := by
        by_contra h2; push Not at h2
        exact hsq ((Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd m p))
      omega
    rw [Nat.totient_eq_prod_factorization hm.ne'] at hpphi
    obtain ⟨q, hq_pf, hq_dvd⟩ := prime_dvd_finset_prod_nat hp _ _ hpphi
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq_pf
    rcases hp.dvd_mul.mp hq_dvd with hpow | hq_sub
    · exfalso
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpow)
      subst heq
      rw [he1] at hpow; simp at hpow; exact hp.ne_one hpow
    · have hmod : q ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' hq_pr.pos).mpr hq_sub |>.symm
      have hp_lt_q : p < q := by
        have := Nat.le_of_dvd (by have := hq_pr.two_le; omega) hq_sub
        have := hq_pr.two_le; omega
      have h2p_lt_q : 2 * p < q := by
        have hp2 : p ≠ 2 := by omega
        have hdiff : p ∣ q - 1 := hq_sub
        obtain ⟨k, hk⟩ := hdiff
        have hk1 : 1 ≤ k := by
          by_contra h0; have : k = 0 := by omega
          subst this; simp at hk; have := hq_pr.two_le; omega
        have hk2 : 2 ≤ k := by
          by_contra h1; have : k = 1 := by omega
          subst this; simp at hk
          have heven : 2 ∣ q := by
            have : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
            omega
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hq_pr).mp heven
          omega
        have hpk : 2 * p ≤ p * k := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hk2
        have := hq_pr.two_le; omega
      exact ⟨q, hq_pr, hq_m, h2p_lt_q, hmod⟩

/-- Lemma 5.2(4): conditions (1) and (3) imply `D(m + φ(m), y) = D(m, y)`. -/
theorem smoothPart_add_totient_eq {x m : ℕ} (hm : 0 < m)
    (h1 : isGood52_1 x m) (h3 : isGood52_3 x m) :
    smoothPart (m + m.totient) (yFn x) = smoothPart m (yFn x) := by
  have hphi_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hsum_pos : 0 < m + m.totient := by omega
  have hval_eq : ∀ p : ℕ, p.Prime → p ≤ yFn x →
      (m + m.totient).factorization p = m.factorization p := by
    intro p hp hpy
    set e := m.factorization p
    have hpe_le : p ^ e ≤ yFn x := by
      by_contra hgt; push Not at hgt
      exact h3 p e hp hpy hgt (Nat.ordProj_dvd m p)
    have hpe1_dvd_phi : p ^ (e + 1) ∣ m.totient := by
      rcases eq_or_ne e 0 with he0 | hene
      · have h1p := h1 p 1 hp le_rfl (by simpa using hpy)
        have : p ^ 1 ∣ p ^ (2 * 1) := Nat.pow_dvd_pow p (by decide)
        rw [he0]; simpa using this.trans h1p
      · have h2e := h1 p e hp (Nat.pos_of_ne_zero hene) hpe_le
        exact (Nat.pow_dvd_pow p (by omega : e + 1 ≤ 2 * e)).trans h2e
    have hpe_dvd_sum : p ^ e ∣ m + m.totient :=
      dvd_add (Nat.ordProj_dvd m p) ((Nat.pow_dvd_pow p (Nat.le_succ e)).trans hpe1_dvd_phi)
    have hpe1_ndvd_sum : ¬ p ^ (e + 1) ∣ m + m.totient := fun hd ↦ by
      have hd_m : p ^ (e + 1) ∣ m := (Nat.dvd_add_left hpe1_dvd_phi).mp hd
      exact Nat.pow_succ_factorization_not_dvd hm.ne' hp hd_m
    have hge : e ≤ (m + m.totient).factorization p :=
      (hp.pow_dvd_iff_le_factorization hsum_pos.ne').mp hpe_dvd_sum
    have hlt : (m + m.totient).factorization p < e + 1 := by
      by_contra hge1; push Not at hge1
      exact hpe1_ndvd_sum ((hp.pow_dvd_iff_le_factorization hsum_pos.ne').mpr hge1)
    omega
  have hsets : (m + m.totient).primeFactors.filter (· ≤ yFn x) =
      m.primeFactors.filter (· ≤ yFn x) := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hsum_pos.ne', hm.ne',
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨hp, hd⟩, hpy⟩
      have hpos : 1 ≤ (m + m.totient).factorization p :=
        (hp.dvd_iff_one_le_factorization hsum_pos.ne').mp hd
      rw [hval_eq p hp hpy] at hpos
      exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hm.ne').mpr hpos⟩, hpy⟩
    · rintro ⟨⟨hp, hd⟩, hpy⟩
      have hpos : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm.ne').mp hd
      rw [← hval_eq p hp hpy] at hpos
      exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hsum_pos.ne').mpr hpos⟩, hpy⟩
  unfold smoothPart
  rw [hsets]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [hval_eq p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Finset.mem_filter.mp hp).2]

/-- Brun–Titchmarsh tail bound for `∑_{p ∈ (L, T], p prime} 1 / p^2 ≤ 28 / (L * log L)` (`L ≥ 2`). -/
theorem sum_prime_inv_sq_Ioc_le {L T : ℕ} (hL : 2 ≤ L) :
    (∑ p ∈ (Finset.Ioc L T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      28 / ((L : ℝ) * Real.log (L : ℝ)) := by
  by_cases hLT : T ≤ L
  · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity
  · push Not at hLT
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    let J := Nat.log 2 (T / L) + 1
    have hcov : (Finset.Ioc L T).filter Nat.Prime ⊆
        (Finset.range J).biUnion fun j ↦
          (Finset.Ioc (L * 2 ^ j) (L * 2 ^ (j + 1))).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      rcases Finset.mem_Ioc.mp hpI with ⟨hLp, hpT⟩
      let j := Nat.log 2 ((p - 1) / L)
      have hq1 : 1 ≤ (p - 1) / L := Nat.div_pos (by omega) (by omega)
      have hlo : L * 2 ^ j < p := by
        have h1 : L * 2 ^ j ≤ L * ((p - 1) / L) :=
          Nat.mul_le_mul_left L (Nat.pow_log_le_self 2 (by omega : (p - 1) / L ≠ 0))
        have h2 := Nat.mul_div_le (p - 1) L; omega
      have hhi : p ≤ L * 2 ^ (j + 1) := by
        have h1 := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < L)
        have h2 : L * ((p - 1) / L + 1) ≤ L * 2 ^ (j + 1) :=
          Nat.mul_le_mul_left L
            (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((p - 1) / L)))
        calc p = (p - 1) + 1 := by have := hpr.two_le; omega
          _ ≤ L * ((p - 1) / L + 1) := h1
          _ ≤ L * 2 ^ (j + 1) := h2
      have hj_lt : j < J := by
        have hmono : Nat.log 2 ((p - 1) / L) ≤ Nat.log 2 (T / L) :=
          Nat.log_mono_right (Nat.div_le_div_right (by omega))
        dsimp [J]; omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hpr⟩⟩
    have hpiece : ∀ j : ℕ,
        (∑ p ∈ (Finset.Ioc (L * 2 ^ j) (L * 2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
          (14 / ((L : ℝ) * Real.log (L : ℝ))) * ((1 : ℝ) / 2) ^ j := by
      intro j
      let u := L * 2 ^ j
      have hu_ge : L ≤ u := Nat.le_mul_of_pos_right L (by positivity)
      have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
      have hdiff : L * 2 ^ (j + 1) - u = u := by dsimp [u]; ring_nf; omega
      have hBT := brun_titchmarsh_Ioc (k := 1) (a := 1) (lo := u) (hi := L * 2 ^ (j + 1))
        le_rfl (Nat.coprime_one_left 1) (by rw [hdiff]; omega)
      rw [hdiff] at hBT
      simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one, Nat.ModEq, Nat.mod_one,
        and_true] at hBT
      have hlog_ge : Real.log (L : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log hL_pos (Nat.cast_le.mpr hu_ge)
      calc ∑ p ∈ (Finset.Ioc u (L * 2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ (Finset.Ioc u (L * 2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (u : ℝ) ^ 2 :=
            Finset.sum_le_sum fun p hp ↦
              one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_left₀ hu_pos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) 2)
        _ = (((Finset.Ioc u (L * 2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (1 / (u : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (14 * (u : ℝ) / Real.log (u : ℝ)) * (1 / (u : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hBT (by positivity)
        _ = 14 / ((u : ℝ) * Real.log (u : ℝ)) := by field_simp [hu_pos.ne']
        _ ≤ 14 / ((u : ℝ) * Real.log (L : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hu_pos hlogL_pos)
              (mul_le_mul_of_nonneg_left hlog_ge hu_pos.le)
        _ = (14 / ((L : ℝ) * Real.log (L : ℝ))) * ((1 : ℝ) / 2) ^ j := by
            dsimp [u]; push_cast; rw [one_div_pow]; field_simp [hL_pos.ne', hlogL_pos.ne']
    have hgeom : ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j ≤ 2 := by
      have := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) J
      rw [this, one_div_pow, show ((1 : ℝ) / 2 ^ J - 1) / (1 / 2 - 1) = 2 * (1 - 1 / 2 ^ J) by ring]
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ J := by positivity
      linarith
    calc ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (Finset.range J).biUnion (fun j ↦ (Finset.Ioc (L * 2 ^ j) (L * 2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ j ∈ Finset.range J,
            ∑ p ∈ (Finset.Ioc (L * 2 ^ j) (L * 2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_biUnion_le_g (Finset.range J) _ (fun _ ↦ by positivity)
      _ ≤ ∑ j ∈ Finset.range J, (14 / ((L : ℝ) * Real.log (L : ℝ))) * ((1 : ℝ) / 2) ^ j :=
          Finset.sum_le_sum fun j _ ↦ hpiece j
      _ = (14 / ((L : ℝ) * Real.log (L : ℝ))) * ∑ j ∈ Finset.range J, ((1 : ℝ) / 2) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (14 / ((L : ℝ) * Real.log (L : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 28 / ((L : ℝ) * Real.log (L : ℝ)) := by ring

/-- Explicit prime-counting upper bound `π(y) ≤ 14 * y / log y` for `y ≥ 4`. -/
theorem card_primesLE_le {y : ℕ} (hy : 4 ≤ y) :
    ((Nat.primesLE y).card : ℝ) ≤ 14 * (y : ℝ) / Real.log (y : ℝ) := by
  have hsub : Nat.primesLE y ⊆ (Finset.Ioc 0 y).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,
      Nat.le_of_mem_primesLE hp⟩, Nat.prime_of_mem_primesLE hp⟩
  have hBT := brun_titchmarsh_Ioc (k := 1) (a := 1) (lo := 0) (hi := y)
    le_rfl (Nat.coprime_one_left 1) (by omega)
  simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one, Nat.sub_zero, Nat.ModEq, Nat.mod_one,
    and_true] at hBT
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hBT

/-- Elementary growth bound for `yFn x` when `x` is sufficiently large. -/
theorem exists_yFn_bounds :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      16 ≤ yFn x ∧
      (10000 : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) ∧
      (yFn x : ℝ) ≤ Real.log (Real.log (x : ℝ)) / (100 * Real.log (Real.log (Real.log (x : ℝ)))) ∧
      Real.log (Real.log (x : ℝ)) / (200 * Real.log (Real.log (Real.log (x : ℝ)))) ≤ (yFn x : ℝ) := by
  let X₀ : ℕ := max 16 ⌈Real.exp (Real.exp (Real.exp 10000))⌉₊
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have h1 : Real.exp (Real.exp (Real.exp 10000)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have h2 : Real.exp (Real.exp 10000) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have h3 : Real.exp 10000 ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have h4 : (10000 : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
  set v : ℝ := Real.log (Real.log (Real.log (x : ℝ)))
  have hl2_eq : Real.log (Real.log (x : ℝ)) = Real.exp v :=
    (Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) h3)).symm
  have hratio_ge : 100 ≤ Real.log (Real.log (x : ℝ)) / (100 * v) := by
    rw [le_div_iff₀ (by linarith), hl2_eq]
    have hp : (1 + v / 4) ^ 4 ≤ Real.exp v := by
      have := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (v / 4)] : 1 + v / 4 ≤ Real.exp (v / 4)) 4
      rwa [← Real.exp_nat_mul, show (4 : ℕ) * (v / 4) = v by ring] at this
    have : (v / 4) ^ 4 ≤ (1 + v / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have : 10000 * v ≤ (v / 4) ^ 4 := by nlinarith [sq_nonneg v, sq_nonneg (v / 4)]
    linarith
  have hup : (yFn x : ℝ) ≤ Real.log (Real.log (x : ℝ)) / (100 * v) :=
    Nat.floor_le (by linarith)
  have hlo : Real.log (Real.log (x : ℝ)) / (200 * v) ≤ (yFn x : ℝ) := by
    have hf := Nat.sub_one_lt_floor (Real.log (Real.log (x : ℝ)) / (100 * v))
    change Real.log (Real.log (x : ℝ)) / (200 * v) ≤ _
    have : Real.log (Real.log (x : ℝ)) / (200 * v) =
        (Real.log (Real.log (x : ℝ)) / (100 * v)) / 2 := by ring
    dsimp [yFn]; linarith
  have hy16 : 16 ≤ yFn x := by
    have hhalf : (50 : ℝ) ≤ Real.log (Real.log (x : ℝ)) / (200 * v) := by
      have : Real.log (Real.log (x : ℝ)) / (200 * v) = (Real.log (Real.log (x : ℝ)) / (100 * v)) / 2 := by ring
      linarith
    have : (16 : ℝ) ≤ (yFn x : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hy16, h4, hup, hlo⟩

/-! ### 3. Counting bounds for Lemmas 5.1, 5.2(1–3), 5.3, and 5.4 -/

/-- Lemma 5.1 (Markov): `#{m ∈ [1, T] : D(m, y) > log x} ≤ C₁ * T * (log₃ x)^2 / log₂ x`. -/
theorem exists_bad51_card_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x →
      (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood51 x m)).card : ℝ) ≤
        (4 * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 2 / Real.log (Real.log (x : ℝ))) * (T : ℝ) := by
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  let L0 : ℝ := max 10000 (|B| + 20)
  let X₀ : ℕ := max Xy ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x T hx ↦ ?_⟩
  obtain ⟨hy16, hv10000, hy_up, _⟩ := hyb x ((le_max_left _ _).trans hx)
  set y := yFn x
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  have hv_ge : L0 ≤ v := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have hu_pos : 0 < u := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 : Real.exp (Real.exp L0) ≤ Real.log (x : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.exp L0 ≤ u := by
      have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    exact lt_of_lt_of_le (Real.exp_pos L0) h3
  -- Sum of `log (D(m, y))` over `m ∈ Icc 1 T`
  have hsum_log : (∑ m ∈ Finset.Icc 1 T, Real.log (smoothPart m y : ℝ)) ≤
      4 * v ^ 2 * (T : ℝ) := by
    have hlog_eq : ∀ m ∈ Finset.Icc 1 T,
        Real.log (smoothPart m y : ℝ) =
          ∑ p ∈ Nat.primesLE y, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      rw [smoothPart, Nat.cast_prod]
      simp_rw [Nat.cast_pow]
      rw [Real.log_prod (fun p hp ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos.ne'))]
      have hcongr : ∀ p ∈ m.primeFactors.filter (· ≤ y),
          Real.log ((p : ℝ) ^ m.factorization p) = (m.factorization p : ℝ) * Real.log (p : ℝ) :=
        fun p _ ↦ Real.log_pow _ _
      rw [Finset.sum_congr rfl hcongr]
      refine Finset.sum_subset (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpf, hpy⟩
        exact Nat.mem_primesLE.mpr ⟨hpy, Nat.prime_of_mem_primeFactors hpf⟩) fun p hp hnp ↦ ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      have hpy := Nat.le_of_mem_primesLE hp
      have hnd : ¬ p ∣ m := fun hd ↦
        hnp (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd, hm_pos.ne'⟩, hpy⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    have hsum_val : ∀ p ∈ Nat.primesLE y,
        (∑ m ∈ Finset.Icc 1 T, (m.factorization p : ℝ)) ≤ (T : ℝ) / ((p : ℝ) - 1) := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
      have hval_card : ∀ m ∈ Finset.Icc 1 T,
          m.factorization p = ((Finset.Icc 1 T).filter (fun e ↦ p ^ e ∣ m)).card := by
        intro m hm
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ T := (Finset.mem_Icc.mp hm).2
        have hset : (Finset.Icc 1 T).filter (fun e ↦ p ^ e ∣ m) =
            Finset.Icc 1 (m.factorization p) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_Icc,
            hpr.pow_dvd_iff_le_factorization hm_pos.ne']
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, ?_⟩, h2⟩
            have hle1 : e ≤ 2 ^ e := Nat.lt_two_pow_self.le
            have hle2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpr.two_le e
            have hle3 : p ^ e ≤ m := Nat.le_of_dvd hm_pos ((hpr.pow_dvd_iff_le_factorization hm_pos.ne').mpr h2)
            omega
        rw [hset, Nat.card_Icc]; omega
      have hswap : (∑ m ∈ Finset.Icc 1 T, (m.factorization p : ℝ)) =
          ∑ e ∈ Finset.Icc 1 T, (((Finset.Icc 1 T).filter (fun m ↦ p ^ e ∣ m)).card : ℝ) := by
        calc ∑ m ∈ Finset.Icc 1 T, (m.factorization p : ℝ)
            = ∑ m ∈ Finset.Icc 1 T, ∑ e ∈ Finset.Icc 1 T, if p ^ e ∣ m then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                rw [hval_card m hm, Finset.sum_boole]
          _ = ∑ e ∈ Finset.Icc 1 T, ∑ m ∈ Finset.Icc 1 T, if p ^ e ∣ m then (1 : ℝ) else 0 :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_boole]
      have hdiv_card : ∀ e ∈ Finset.Icc 1 T,
          (((Finset.Icc 1 T).filter (fun m ↦ p ^ e ∣ m)).card : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ e := by
        intro e _
        have hsub : (Finset.Icc 1 T).filter (fun m ↦ p ^ e ∣ m) ⊆
            (Finset.Icc 1 (T / p ^ e)).image (p ^ e * ·) := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmI, hd⟩
          have hm1 := (Finset.mem_Icc.mp hmI).1; have hm2 := (Finset.mem_Icc.mp hmI).2
          have hpos : 0 < p ^ e := Nat.pow_pos hpr.pos
          exact Finset.mem_image.mpr ⟨m / p ^ e, Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hm1 hd) hpos, Nat.div_le_div_right hm2⟩,
            Nat.mul_div_cancel' hd⟩
        have hc : ((Finset.Icc 1 T).filter (fun m ↦ p ^ e ∣ m)).card ≤ T / p ^ e :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
            rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1))
        calc (((Finset.Icc 1 T).filter _).card : ℝ) ≤ ((T / p ^ e : ℕ) : ℝ) := Nat.cast_le.mpr hc
          _ ≤ (T : ℝ) / (p : ℝ) ^ e := by
              rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hpr.pos) e)]
              exact_mod_cast Nat.div_mul_le_self T (p ^ e)
      have hgeom : ∑ e ∈ Finset.Icc 1 T, (1 : ℝ) / (p : ℝ) ^ e ≤ 1 / ((p : ℝ) - 1) := by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpr.two_le
        have hr_lt : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hsum_eq : ∑ e ∈ Finset.Icc 1 T, (1 : ℝ) / (p : ℝ) ^ e =
            ((1 : ℝ) / p) * ∑ k ∈ Finset.range T, ((1 : ℝ) / p) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun e _ ↦ e - 1) (fun e he ↦ by
              rcases Finset.mem_Icc.mp he with ⟨a, b⟩; exact Finset.mem_range.mpr (by omega))
            (fun a ha b hb h ↦ by
              have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
            (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun e he ↦ by
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              rw [one_div_pow, show (1 : ℝ) / (p : ℝ) * (1 / (p : ℝ) ^ (e - 1)) =
                1 / ((p : ℝ) ^ 1 * (p : ℝ) ^ (e - 1)) by ring, ← pow_add,
                show 1 + (e - 1) = e by omega])
        rw [hsum_eq, geom_sum_eq hr_lt.ne T,
          show (((1 : ℝ) / p) ^ T - 1) / ((1 : ℝ) / p - 1) =
            (1 - ((1 : ℝ) / p) ^ T) / (1 - (1 : ℝ) / p) by rw [← neg_div_neg_eq]; ring]
        have hnum : 1 - ((1 : ℝ) / p) ^ T ≤ 1 := by
          linarith [show (0 : ℝ) ≤ ((1 : ℝ) / p) ^ T by positivity]
        have hden : 1 - (1 : ℝ) / p = ((p : ℝ) - 1) / (p : ℝ) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith]
        rw [hden]
        calc ((1 : ℝ) / p) * ((1 - ((1 : ℝ) / p) ^ T) / (((p : ℝ) - 1) / (p : ℝ)))
            ≤ ((1 : ℝ) / p) * (1 / (((p : ℝ) - 1) / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum
                (div_nonneg (by linarith) (by linarith))) (by positivity)
          _ = 1 / ((p : ℝ) - 1) := by
              field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      calc (∑ m ∈ Finset.Icc 1 T, (m.factorization p : ℝ))
          = ∑ e ∈ Finset.Icc 1 T, _ := hswap
        _ ≤ ∑ e ∈ Finset.Icc 1 T, (T : ℝ) / (p : ℝ) ^ e := Finset.sum_le_sum hdiv_card
        _ = (T : ℝ) * ∑ e ∈ Finset.Icc 1 T, (1 : ℝ) / (p : ℝ) ^ e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ ≤ (T : ℝ) * (1 / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg T)
        _ = (T : ℝ) / ((p : ℝ) - 1) := by ring
    have hlogy_le : Real.log (y : ℝ) ≤ v := by
      have hy_le_u : (y : ℝ) ≤ u := by
        have : (1 : ℝ) ≤ 100 * v := by linarith
        exact hy_up.trans (div_le_self hu_pos.le this)
      exact Real.log_le_log (by positivity) hy_le_u
    have hmert_y : ∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ) ≤ 2 * v := by
      have hm := hB (y : ℝ) (by exact_mod_cast (by omega : 2 ≤ y))
      rw [Nat.floor_natCast] at hm
      have hlog_y_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ y))
      have hloglog_le : Real.log (Real.log (y : ℝ)) ≤ Real.log v :=
        Real.log_le_log (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_y_ge) hlogy_le
      have hlogv_le : Real.log v ≤ v / 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < v / 2)
        have hlog2 : Real.log (v / 2) = Real.log v - Real.log 2 := Real.log_div (by linarith) (by norm_num)
        linarith [Real.log_two_lt_d9]
      have hdiv : 12 / Real.log (y : ℝ) ≤ 18 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_y_ge)]
        linarith [Real.log_two_gt_d9]
      have hBv : |B| + 20 ≤ v := (le_max_right _ _).trans hv_ge
      linarith [(abs_le.mp hm).2, le_abs_self B]
    calc ∑ m ∈ Finset.Icc 1 T, Real.log (smoothPart m y : ℝ)
        = ∑ m ∈ Finset.Icc 1 T, ∑ p ∈ Nat.primesLE y, (m.factorization p : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_congr rfl hlog_eq
      _ = ∑ p ∈ Nat.primesLE y, (∑ m ∈ Finset.Icc 1 T, (m.factorization p : ℝ)) * Real.log (p : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ p ∈ Nat.primesLE y, ((T : ℝ) / ((p : ℝ) - 1)) * Real.log (y : ℝ) :=
          Finset.sum_le_sum fun p hp ↦
            mul_le_mul (hsum_val p hp)
              (Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos)
                (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)))
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos))
              (div_nonneg (Nat.cast_nonneg T) (by
                have : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le; linarith))
      _ ≤ ∑ p ∈ Nat.primesLE y, (2 * (T : ℝ) * Real.log (y : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
            have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            have hly_nn : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
            have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
            calc (T : ℝ) / ((p : ℝ) - 1) * Real.log (y : ℝ)
                = (T : ℝ) * Real.log (y : ℝ) * (1 / ((p : ℝ) - 1)) := by ring
              _ ≤ (T : ℝ) * Real.log (y : ℝ) * (2 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg hT_nn hly_nn)
              _ = 2 * (T : ℝ) * Real.log (y : ℝ) * (1 / (p : ℝ)) := by ring
      _ = (2 * (T : ℝ) * Real.log (y : ℝ)) * ∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (T : ℝ) * v) * (2 * v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogy_le (by positivity)) hmert_y
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 4 * v ^ 2 * (T : ℝ) := by ring
  -- Markov's inequality
  have hmark : (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood51 x m)).card : ℝ) * u ≤
      ∑ m ∈ Finset.Icc 1 T, Real.log (smoothPart m y : ℝ) := by
    calc (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood51 x m)).card : ℝ) * u
        = ∑ _m ∈ (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood51 x m), u := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood51 x m), Real.log (smoothPart m y : ℝ) :=
          Finset.sum_le_sum fun m hm ↦ by
            have hgt : Real.log (x : ℝ) < (smoothPart m y : ℝ) := by
              simpa [isGood51, y] using (Finset.mem_filter.mp hm).2
            exact (Real.log_le_log (by
              have : (0 : ℝ) < Real.exp u := Real.exp_pos u
              exact lt_of_lt_of_le (by linarith) (by
                have : Real.log (x : ℝ) = Real.exp u := (Real.exp_log (by
                  have hx16 : 16 ≤ x := by
                    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
                      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
                    have : (16 : ℝ) ≤ Real.exp (Real.exp (Real.exp L0)) := by
                      have hL16 : (16 : ℝ) ≤ L0 := by linarith [le_max_left (10000 : ℝ) (|B| + 20)]
                      linarith [Real.add_one_le_exp L0, Real.add_one_le_exp (Real.exp L0),
                        Real.add_one_le_exp (Real.exp (Real.exp L0))]
                    exact_mod_cast this.trans h1
                  exact Real.log_pos (by exact_mod_cast (by omega : 1 < x)))).symm
                exact le_of_eq this.symm)) hgt.le)
      _ ≤ ∑ m ∈ Finset.Icc 1 T, Real.log (smoothPart m y : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
            Real.log_nonneg (by exact_mod_cast smoothPart_pos m y)
  have hbound := hmark.trans hsum_log
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hu_pos).mpr (by linarith)

/-- Lemma 5.2(1): for `T ≥ 1`, `#{m ∈ [1, T] : ¬ isGood52_1 x m} ≤ 18 * T / log₂ x + log₂ x * x^{1/500}`. -/
theorem exists_bad52_1_card_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x →
      (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_1 x m)).card : ℝ) ≤
        18 * (T : ℝ) / Real.log (Real.log (x : ℝ)) +
          Real.log (Real.log (x : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 500) := by
  obtain ⟨Xsw, hSW⟩ := exists_sum_prime_inv_mod_one_ge
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  let L0 : ℝ := max 10000 (|B| + 30)
  let X₀ : ℕ := max (max Xsw Xy) ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x T hx ↦ ?_⟩
  have hx_sw : Xsw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  obtain ⟨hy16, _, hy_up, _⟩ := hyb x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  set y := yFn x
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  have hv_ge : L0 ≤ v := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have hv10000 : (10000 : ℝ) ≤ v := (le_max_left _ _).trans hv_ge
  have hu_ge : Real.exp 10000 ≤ u := by
    have := Real.exp_le_exp.mpr hv10000
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) h3
    rwa [Real.exp_log hu_pos] at this
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu_ge
  have hlogx_eq : Real.log (x : ℝ) = Real.exp u := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    exact (Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) h2)).symm
  have hx_pos : (0 : ℝ) < x := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  set y₁ : ℕ := ⌈Real.exp (Real.sqrt (Real.log (x : ℝ)))⌉₊
  set z : ℕ := ⌊Real.exp (Real.log (x : ℝ) / (10000 * u))⌋₊
  have hz_ge2 : 2 ≤ z := by
    have harg : 100 ≤ Real.log (x : ℝ) / (10000 * u) := by
      rw [le_div_iff₀ (by linarith), hlogx_eq]
      have hp : (1 + u / 4) ^ 4 ≤ Real.exp u := by
        have := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 4)] : 1 + u / 4 ≤ Real.exp (u / 4)) 4
        rwa [← Real.exp_nat_mul, show (4 : ℕ) * (u / 4) = u by ring] at this
      have : (u / 4) ^ 4 ≤ (1 + u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have : (1000000 : ℝ) * u ≤ (u / 4) ^ 4 := by
        have hu10000 : (10000 : ℝ) ≤ u := by
          have := Real.add_one_le_exp (10000 : ℝ); linarith
        nlinarith [sq_nonneg u, sq_nonneg (u / 4)]
      linarith
    have he : (10 : ℝ) ≤ Real.exp (Real.log (x : ℝ) / (10000 * u)) :=
      (by have := Real.add_one_le_exp (100 : ℝ); linarith : (10 : ℝ) ≤ Real.exp 100).trans
        (Real.exp_le_exp.mpr harg)
    have hf := Nat.sub_one_lt_floor (Real.exp (Real.log (x : ℝ) / (10000 * u)))
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (z : ℝ))
  -- Cover bad `m` by union over `t ∈ Icc 2 y` of `#{m ∈ [1, T] : (P_t.filter (· ∣ m)).card ≤ 1}`
  have hcov : (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_1 x m) ⊆
      (Finset.Icc 2 y).biUnion fun t ↦
        (Finset.Icc 1 T).filter (fun m ↦
          (((Finset.Ioc y₁ z).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD t])).filter (· ∣ m)).card ≤ 1) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hnb⟩
    dsimp [isGood52_1] at hnb
    push Not at hnb
    obtain ⟨p, a, hp, ha1, hpay, hndvd⟩ := hnb
    let t := p ^ a
    have ht2 : 2 ≤ t := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht2, hpay⟩,
      Finset.mem_filter.mpr ⟨hmI, ?_⟩⟩
    by_contra hgt; push Not at hgt
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁P, hq₁m⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂P, hq₂m⟩
    rcases (Finset.mem_filter.mp hq₁P).2 with ⟨hq₁_pr, hq₁_mod⟩
    rcases (Finset.mem_filter.mp hq₂P).2 with ⟨hq₂_pr, hq₂_mod⟩
    have htsq : t ^ 2 ∣ m.totient :=
      sq_dvd_totient_of_two_primes_mod_one hq₁_pr hq₂_pr hne hq₁m hq₂m hq₁_mod hq₂_mod
    have : p ^ (2 * a) = t ^ 2 := by dsimp [t]; rw [← pow_mul, mul_comm]
    exact hndvd (this ▸ htsq)
  have hS_upper : ∀ t ∈ Finset.Icc 2 y,
      (∑ q ∈ (Finset.Ioc y₁ z).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD t]), (1 : ℝ) / q) ≤ 2 * u := by
    intro t _
    have hsub : (Finset.Ioc y₁ z).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD t]) ⊆ Nat.primesLE z :=
      fun q hq ↦ Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2,
        (Finset.mem_filter.mp hq).2.1⟩
    have hm := hB (z : ℝ) (by exact_mod_cast hz_ge2)
    rw [Nat.floor_natCast] at hm
    have hlogz_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) := by
      have hz_le_x : (z : ℝ) ≤ (x : ℝ) := by
        have h1 : (z : ℝ) ≤ Real.exp (Real.log (x : ℝ) / (10000 * u)) := Nat.floor_le (Real.exp_pos _).le
        have h2 : Real.log (x : ℝ) / (10000 * u) ≤ Real.log (x : ℝ) :=
          div_le_self (by rw [hlogx_eq]; exact (Real.exp_pos _).le) (by
            have := Real.add_one_le_exp (10000 : ℝ); linarith)
        exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hx_pos))
      exact Real.log_le_log (by positivity) hz_le_x
    have hloglogz_le : Real.log (Real.log (z : ℝ)) ≤ u :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < z))) hlogz_le
    have hdiv : 12 / Real.log (z : ℝ) ≤ 18 := by
      rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < z)))]
      have : Real.log 2 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hz_ge2)
      linarith [Real.log_two_gt_d9]
    have hBu : |B| + 30 ≤ u := by
      have hBv : |B| + 30 ≤ v := (le_max_right _ _).trans hv_ge
      have : v ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
      linarith
    calc _ ≤ ∑ q ∈ Nat.primesLE z, (1 : ℝ) / q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * u := by linarith [(abs_le.mp hm).2, le_abs_self B]
  have hterm : ∀ t ∈ Finset.Icc 2 y,
      (((Finset.Icc 1 T).filter (fun m ↦
        (((Finset.Ioc y₁ z).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD t])).filter (· ∣ m)).card ≤ 1)).card : ℝ) ≤
        18 * (T : ℝ) / u ^ 2 + (x : ℝ) ^ ((1 : ℝ) / 500) := by
    intro t ht
    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have hty : (t : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2
    have ht_le_u : (t : ℝ) ≤ u := hty.trans (hy_up.trans (div_le_self hu_pos.le (by linarith)))
    set P := (Finset.Ioc y₁ z).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD t])
    set S := ∑ q ∈ P, (1 : ℝ) / q
    have hS_lo : 3 * v ≤ S := by
      have hsw := hSW x hx_sw t ht1 ht_le_u
      have hphi_le : (t.totient : ℝ) ≤ (y : ℝ) :=
        (Nat.cast_le.mpr (Nat.totient_le t)).trans hty
      have hphi_pos : (0 : ℝ) < t.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr ht1)
      have h3v : 3 * v ≤ u / (32 * (t.totient : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 32 * (t.totient : ℝ) * (3 * v) = 96 * v * (t.totient : ℝ) := by ring
        have h96 : 96 * v * (t.totient : ℝ) ≤ 100 * v * (y : ℝ) := by
          nlinarith [hv10000, hphi_le, hphi_pos]
        have hy100 : 100 * v * (y : ℝ) ≤ u := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 100 * v)).mp hy_up
          linarith
        linarith
      exact h3v.trans hsw
    have hS_hi : S ≤ 2 * u := hS_upper t ht
    let M : ℕ := ⌈2 * S⌉₊ + 1
    have hS_M : S ≤ (M : ℝ) / 2 := by
      have := Nat.le_ceil (2 * S); dsimp [M]; push_cast; linarith
    have hbrun := brun_pure_sieve_card_le_one (x := T) (M := M) (P := P)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2.1) hS_M
    have hmain : 6 * (1 + S) * Real.exp (-S) ≤ 18 / u ^ 2 := by
      have h1S : 1 + S ≤ 3 * Real.exp (S / 3) := by
        linarith [Real.add_one_le_exp (S / 3)]
      have hprod : (1 + S) * Real.exp (-S) ≤ 3 * Real.exp (-(2 * S / 3)) := by
        calc (1 + S) * Real.exp (-S)
            ≤ (3 * Real.exp (S / 3)) * Real.exp (-S) :=
              mul_le_mul_of_nonneg_right h1S (Real.exp_pos _).le
          _ = 3 * Real.exp (S / 3 + -S) := by rw [mul_assoc, ← Real.exp_add]
          _ = 3 * Real.exp (-(2 * S / 3)) := by congr 2; ring
      have hexp : Real.exp (-(2 * S / 3)) ≤ 1 / u ^ 2 := by
        calc Real.exp (-(2 * S / 3)) ≤ Real.exp (-(2 * v)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp v)⁻¹ ^ 2 := by
              rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul]
              norm_num
          _ = 1 / u ^ 2 := by rw [Real.exp_log hu_pos, inv_pow, one_div]
      calc 6 * (1 + S) * Real.exp (-S) = 6 * ((1 + S) * Real.exp (-S)) := by ring
        _ ≤ 6 * (3 * Real.exp (-(2 * S / 3))) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ ≤ 6 * (3 * (1 / u ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ = 18 / u ^ 2 := by ring
    have hrem : (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) ≤ (x : ℝ) ^ ((1 : ℝ) / 500) := by
      have hP_le_z : P.card ≤ z := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by
        rw [Nat.card_Ioc]; exact Nat.sub_le z y₁)
      have hbase_le : ((1 + P.card : ℕ) : ℝ) ≤ 2 * Real.exp (Real.log (x : ℝ) / (10000 * u)) := by
        have hfl : (z : ℝ) ≤ Real.exp (Real.log (x : ℝ) / (10000 * u)) := Nat.floor_le (Real.exp_pos _).le
        have he1 : (1 : ℝ) ≤ Real.exp (Real.log (x : ℝ) / (10000 * u)) :=
          Real.one_le_exp (div_nonneg (by rw [hlogx_eq]; exact (Real.exp_pos _).le) (by linarith))
        have hPc : (P.card : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hP_le_z
        push_cast; linarith
      have hM_le : (2 * M + 1 : ℕ) ≤ 10 * u := by
        have hc := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * S)).le
        have hu100 : (100 : ℝ) ≤ u := by
          have := Real.add_one_le_exp (10000 : ℝ); linarith
        change (2 * (⌈2 * S⌉₊ + 1) + 1 : ℕ) ≤ 10 * u
        push_cast; linarith
      have hlog_lhs : Real.log ((1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M)) ≤
          Real.log (x : ℝ) / 500 := by
        have hpow_eq : (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) =
            ((1 + P.card : ℕ) : ℝ) ^ (2 * M + 1) := by push_cast; rw [pow_succ]; ring
        rw [hpow_eq, Real.log_pow]
        have hlog_base : Real.log ((1 + P.card : ℕ) : ℝ) ≤
            Real.log (x : ℝ) / (10000 * u) + 1 := by
          have hP1 : (0 : ℝ) < ((1 + P.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_pos_left Nat.one_pos P.card
          have hl := Real.log_le_log hP1 hbase_le
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
          linarith [Real.log_two_lt_d9]
        have hu100 : (100 : ℝ) ≤ u := by
          have := Real.add_one_le_exp (10000 : ℝ); linarith
        have harg : (1 : ℝ) ≤ Real.log (x : ℝ) / (10000 * u) := by
          rw [le_div_iff₀ (by linarith), hlogx_eq]
          have hp : (1 + u / 4) ^ 4 ≤ Real.exp u := by
            have := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 4)] : 1 + u / 4 ≤ Real.exp (u / 4)) 4
            rwa [← Real.exp_nat_mul, show (4 : ℕ) * (u / 4) = u by ring] at this
          have : (u / 4) ^ 4 ≤ (1 + u / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          have : (10000 : ℝ) * u ≤ (u / 4) ^ 4 := by nlinarith [sq_nonneg u, sq_nonneg (u / 4)]
          linarith
        calc ((2 * M + 1 : ℕ) : ℝ) * Real.log ((1 + P.card : ℕ) : ℝ)
            ≤ (10 * u) * (2 * (Real.log (x : ℝ) / (10000 * u))) :=
              mul_le_mul hM_le (by linarith)
                (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 1 + P.card))) (by linarith)
          _ = Real.log (x : ℝ) / 500 := by field_simp [hu_pos.ne']; ring
      have hP1_pos : (0 : ℝ) < ((1 + P.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_pos_left Nat.one_pos P.card
      have hP_pos : (0 : ℝ) < (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) :=
        mul_pos (by have := Nat.cast_nonneg (α := ℝ) P.card; linarith) (pow_pos hP1_pos _)
      calc (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M)
          = Real.exp (Real.log ((1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M))) :=
            (Real.exp_log hP_pos).symm
        _ ≤ Real.exp (Real.log (x : ℝ) / 500) := Real.exp_le_exp.mpr hlog_lhs
        _ = (x : ℝ) ^ ((1 : ℝ) / 500) := by
            rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    calc _ ≤ (T : ℝ) * (6 * (1 + S) * Real.exp (-S)) +
              (1 + (P.card : ℝ)) * ((1 + P.card : ℕ) : ℝ) ^ (2 * M) := hbrun
      _ ≤ (T : ℝ) * (18 / u ^ 2) + (x : ℝ) ^ ((1 : ℝ) / 500) :=
          add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg T)) hrem
      _ = 18 * (T : ℝ) / u ^ 2 + (x : ℝ) ^ ((1 : ℝ) / 500) := by ring
  have hy_le_u : (y : ℝ) ≤ u := hy_up.trans (div_le_self hu_pos.le (by linarith))
  calc (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_1 x m)).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 2 y, (((Finset.Icc 1 T).filter _).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 2 y, (18 * (T : ℝ) / u ^ 2 + (x : ℝ) ^ ((1 : ℝ) / 500)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 y).card : ℝ) * (18 * (T : ℝ) / u ^ 2 + (x : ℝ) ^ ((1 : ℝ) / 500)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ u * (18 * (T : ℝ) / u ^ 2 + (x : ℝ) ^ ((1 : ℝ) / 500)) := by
        have hc : ((Finset.Icc 2 y).card : ℝ) ≤ (y : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 y).card ≤ y)
        exact mul_le_mul_of_nonneg_right (hc.trans hy_le_u) (by positivity)
    _ = 18 * (T : ℝ) / u + u * (x : ℝ) ^ ((1 : ℝ) / 500) := by field_simp [hu_pos.ne']

/-- Lemma 5.2(3): `#{m ∈ [1, T] : ¬ isGood52_3 x m} ≤ 14 * T / log y`. -/
theorem exists_bad52_3_card_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x →
      (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_3 x m)).card : ℝ) ≤
        14 * (T : ℝ) / Real.log (yFn x : ℝ) := by
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  refine ⟨Xy, fun x T hx ↦ ?_⟩
  obtain ⟨hy16, _, _, _⟩ := hyb x hx
  set y := yFn x
  let aOf (p : ℕ) : ℕ := Nat.log p y + 1
  have hcov : (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_3 x m) ⊆
      (Nat.primesLE y).biUnion fun p ↦ (Finset.Icc 1 T).filter (fun m ↦ p ^ aOf p ∣ m) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hnb⟩
    dsimp [isGood52_3] at hnb; push Not at hnb
    obtain ⟨p, a, hp, hpy, hgt, hdvd⟩ := hnb
    have ha_ge : aOf p ≤ a := by
      have : Nat.log p y < a := by
        by_contra hle; push Not at hle
        have := (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by omega))
        omega
      dsimp [aOf]; omega
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpy, hp⟩,
      Finset.mem_filter.mpr ⟨hmI, (Nat.pow_dvd_pow p ha_ge).trans hdvd⟩⟩
  have hterm : ∀ p ∈ Nat.primesLE y,
      (((Finset.Icc 1 T).filter (fun m ↦ p ^ aOf p ∣ m)).card : ℝ) ≤ (T : ℝ) / (y : ℝ) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hy_lt : y < p ^ aOf p := Nat.lt_pow_succ_log_self hpr.one_lt y
    have hsub : (Finset.Icc 1 T).filter (fun m ↦ p ^ aOf p ∣ m) ⊆
        (Finset.Icc 1 (T / p ^ aOf p)).image (p ^ aOf p * ·) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hd⟩
      exact Finset.mem_image.mpr ⟨m / p ^ aOf p, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hd) (Nat.pow_pos hpr.pos),
          Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, Nat.mul_div_cancel' hd⟩
    have hc : ((Finset.Icc 1 T).filter (fun m ↦ p ^ aOf p ∣ m)).card ≤ T / p ^ aOf p :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
        rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1))
    calc (((Finset.Icc 1 T).filter _).card : ℝ) ≤ ((T / p ^ aOf p : ℕ) : ℝ) := Nat.cast_le.mpr hc
      _ ≤ (T : ℝ) / (p ^ aOf p : ℝ) := by
          rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hpr.pos) _)]
          exact_mod_cast Nat.div_mul_le_self T (p ^ aOf p)
      _ ≤ (T : ℝ) / (y : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity) (by exact_mod_cast hy_lt.le)
  have hpi := card_primesLE_le (y := y) (by omega)
  calc (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_3 x m)).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE y, (((Finset.Icc 1 T).filter _).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Nat.primesLE y, (T : ℝ) / (y : ℝ) := Finset.sum_le_sum hterm
    _ = ((Nat.primesLE y).card : ℝ) * ((T : ℝ) / (y : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (14 * (y : ℝ) / Real.log (y : ℝ)) * ((T : ℝ) / (y : ℝ)) :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = 14 * (T : ℝ) / Real.log (y : ℝ) := by
        field_simp [show (y : ℝ) ≠ 0 by positivity]

/-- Shared tail bound for `∑_{m ∈ [1, T]} ∑_{p ∣ φ(m), p > L} 1 / p` when `L = ⌊log₂ x⌋₊`
and `T ≤ x`. -/
theorem exists_sum_large_prime_totient_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x → T ≤ x →
      (∑ m ∈ Finset.Icc 1 T,
        ∑ p ∈ m.totient.primeFactors.filter (fun p : ℕ ↦ Real.log (Real.log (x : ℝ)) < (p : ℝ)),
          (1 : ℝ) / (p : ℝ)) ≤
        (60000 / Real.log (Real.log (Real.log (x : ℝ)))) * (T : ℝ) := by
  let L0 : ℝ := 10000
  let X₀ : ℕ := max 16 ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x T hx hTx ↦ ?_⟩
  have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
  have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
  have h4 := Real.log_le_log (Real.exp_pos _) h3; rw [Real.log_exp] at h4
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  have hv_ge : (10000 : ℝ) ≤ v := h4
  have hu_ge : (10000 : ℝ) ≤ u := by
    have := Real.add_one_le_exp (10000 : ℝ); have := Real.exp_le_exp.mpr hv_ge
    rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) h3)] at this; linarith
  set L := ⌊u⌋₊
  have hL_ge : 16 ≤ L := by
    have := Nat.sub_one_lt_floor u; exact_mod_cast (by linarith : (16 : ℝ) ≤ (L : ℝ))
  have hL_half : u / 2 ≤ (L : ℝ) := by
    have := Nat.sub_one_lt_floor u; linarith
  have hlogL_ge : v / 2 ≤ Real.log (L : ℝ) := by
    have hl := Real.log_le_log (by linarith : 0 < u / 2) hL_half
    rw [Real.log_div (by linarith) (by norm_num)] at hl
    linarith [Real.log_two_lt_d9]
  -- Swap sums: for each prime `p ∈ (L, T]`, count `m ∈ [1, T]` with `p ∣ φ(m)`
  have hcount_p : ∀ p ∈ (Finset.Ioc L T).filter Nat.Prime,
      (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m.totient)).card : ℝ) ≤
        (T : ℝ) / (p : ℝ) ^ 2 +
          (240 * (T : ℝ) / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpL : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpT : p ≤ T := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp3 : 3 ≤ p := by omega
    have hcov : (Finset.Icc 1 T).filter (fun m ↦ p ∣ m.totient) ⊆
        ((Finset.Icc 1 T).filter (fun m ↦ p ^ 2 ∣ m)) ∪
          ((Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p])).biUnion
            fun q ↦ (Finset.Icc 1 T).filter (fun m ↦ q ∣ m) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpphi⟩
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
      have hm_le : m ≤ T := (Finset.mem_Icc.mp hmI).2
      rw [Nat.totient_eq_prod_factorization hm_pos.ne'] at hpphi
      obtain ⟨q, hq_pf, hqd⟩ := prime_dvd_finset_prod_nat hpr _ _ hpphi
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hq_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq_pf
      rcases hpr.dvd_mul.mp hqd with hpow | hqsub
      · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp (hpr.dvd_of_dvd_pow hpow)
        subst heq
        have he2 : 2 ≤ m.factorization p := by
          by_contra hlt; push Not at hlt
          have h1 := (hpr.dvd_iff_one_le_factorization hm_pos.ne').mp hq_m
          have : m.factorization p = 1 := by omega
          rw [this] at hpow; simp at hpow; exact hpr.ne_one hpow
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI,
          (Nat.pow_dvd_pow p he2).trans (Nat.ordProj_dvd m p)⟩)
      · have hmod : q ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hq_pr.pos).mpr hqsub).symm
        obtain ⟨k, hk⟩ := hqsub
        have hk1 : 1 ≤ k := by
          by_contra h0; have : k = 0 := by omega
          rw [this, mul_zero] at hk; have := hq_pr.two_le; omega
        have hk2 : 2 ≤ k := by
          by_contra h1; have : k = 1 := by omega
          rw [this, mul_one] at hk
          have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
          have h2q : 2 ∣ q := ⟨(p + 1) / 2, by have := hq_pr.two_le; omega⟩
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hq_pr).mp h2q; omega
        have h2p_lt_q : 2 * p < q := by
          have : 2 * p ≤ p * k := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hk2
          have := hq_pr.two_le; omega
        have hq_le : q ≤ T := (Nat.le_of_dvd hm_pos hq_m).trans hm_le
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2p_lt_q, hq_le⟩, hq_pr, hmod⟩,
          Finset.mem_filter.mpr ⟨hmI, hq_m⟩⟩)
    have hdiv_card : ∀ d : ℕ, 0 < d →
        (((Finset.Icc 1 T).filter (fun m ↦ d ∣ m)).card : ℝ) ≤ (T : ℝ) / (d : ℝ) := fun d hd ↦ by
      have hsub : (Finset.Icc 1 T).filter (fun m ↦ d ∣ m) ⊆
          (Finset.Icc 1 (T / d)).image (d * ·) := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
        exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdm) hd,
            Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, Nat.mul_div_cancel' hdm⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
        rw [Nat.card_Icc]))
      calc (((Finset.Icc 1 T).filter _).card : ℝ) ≤ ((T / d : ℕ) : ℝ) := Nat.cast_le.mpr hc
        _ ≤ (T : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; exact_mod_cast Nat.div_mul_le_self T d
    have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h2
    have hq_sum : (∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
        (1 : ℝ) / q) ≤ (240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by
      by_cases h2pT : T < 2 * p
      · rw [Finset.Ioc_eq_empty (by omega)]; simp
        have : 0 ≤ Real.log (Real.log (x : ℝ) + 2) := Real.log_nonneg (by linarith)
        positivity
      · push Not at h2pT
        have hbt := sum_prime_inv_Ioc_modEq_le_log_log (k := p) (a := 1) (lo := 2 * p) (hi := T)
          hpr.pos (Nat.coprime_one_left p) le_rfl h2pT
        have hTp_pos : (0 : ℝ) < (T : ℝ) / (p : ℝ) :=
          div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hpr.pos)
        have hlog_le : Real.log ((T : ℝ) / (p : ℝ)) ≤ Real.log (x : ℝ) :=
          Real.log_le_log hTp_pos
            ((div_le_self (Nat.cast_nonneg T) (by exact_mod_cast hpr.pos)).trans (Nat.cast_le.mpr hTx))
        have hlo : Real.log 2 ≤ Real.log ((T : ℝ) / (p : ℝ)) :=
          Real.log_le_log (by norm_num) ((le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)).mpr
            (by exact_mod_cast h2pT))
        have hlog_inner : Real.log (Real.log ((T : ℝ) / (p : ℝ)) + 2) ≤ Real.log (Real.log (x : ℝ) + 2) :=
          Real.log_le_log (by linarith [Real.log_pos one_lt_two]) (by linarith)
        have hphi : (p : ℝ) / 2 ≤ (p.totient : ℝ) := by
          rw [Nat.totient_prime hpr]; rw [Nat.cast_sub hpr.pos, Nat.cast_one]
          have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpr.two_le; linarith
        calc _ ≤ (120 / (p.totient : ℝ)) * (1 + Real.log (Real.log ((T : ℝ) / (p : ℝ)) + 2)) := hbt
          _ ≤ (120 / ((p : ℝ) / 2)) * (1 + Real.log (Real.log (x : ℝ) + 2)) :=
              mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hphi)
                (by linarith) (by
                  have : 0 ≤ Real.log (Real.log ((T : ℝ) / (p : ℝ)) + 2) :=
                    Real.log_nonneg (by linarith [Real.log_pos one_lt_two])
                  linarith) (by positivity)
          _ = (240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by ring
    have hsq := hdiv_card (p ^ 2) (Nat.pow_pos hpr.pos)
    push_cast at hsq
    calc _ ≤ (((Finset.Icc 1 T).filter (fun m ↦ p ^ 2 ∣ m)).card : ℝ) +
              ∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
                (((Finset.Icc 1 T).filter (fun m ↦ q ∣ m)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ ≤ (T : ℝ) / (p : ℝ) ^ 2 +
            (T : ℝ) * ∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
              (1 : ℝ) / q := by
            refine add_le_add hsq ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simpa [div_eq_mul_inv] using hdiv_card q (Finset.mem_filter.mp hq).2.1.pos
      _ ≤ (T : ℝ) / (p : ℝ) ^ 2 + (T : ℝ) * ((240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_sum (Nat.cast_nonneg T))
      _ = (T : ℝ) / (p : ℝ) ^ 2 + (240 * (T : ℝ) / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by ring
  have hswap : (∑ m ∈ Finset.Icc 1 T,
      ∑ p ∈ m.totient.primeFactors.filter (fun p : ℕ ↦ u < (p : ℝ)), (1 : ℝ) / p) ≤
      ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
        (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m.totient)).card : ℝ) * ((1 : ℝ) / p) := by
    have hsub : ∀ m ∈ Finset.Icc 1 T,
        m.totient.primeFactors.filter (fun p : ℕ ↦ u < (p : ℝ)) ⊆
          ((Finset.Ioc L T).filter Nat.Prime).filter (fun p ↦ p ∣ m.totient) := by
      intro m hm p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hup⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpd := Nat.dvd_of_mem_primeFactors hpf
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hp_le_T : p ≤ T :=
        (Nat.le_of_dvd (Nat.totient_pos.mpr hm_pos) hpd).trans
          ((Nat.totient_le m).trans (Finset.mem_Icc.mp hm).2)
      have hp_gt_L : L < p := by
        have hfl := Nat.floor_le (by linarith : 0 ≤ u)
        exact_mod_cast (lt_of_le_of_lt hfl hup)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_L, hp_le_T⟩, hpr⟩, hpd⟩
    calc _ ≤ ∑ m ∈ Finset.Icc 1 T,
            ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime, if p ∣ m.totient then (1 : ℝ) / p else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (hsub m hm) (fun _ _ _ ↦ by positivity)
      _ = ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
            ∑ m ∈ Finset.Icc 1 T, if p ∣ m.totient then (1 : ℝ) / p else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsq_tail := sum_prime_inv_sq_Ioc_le (L := L) (T := T) (by omega)
  have hlog_u2 : 1 + Real.log (Real.log (x : ℝ) + 2) ≤ 2 * u := by
    have hlogx_2 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
      have := Real.add_one_le_exp (10000 : ℝ); have := Real.add_one_le_exp (Real.exp 10000); linarith
    have : Real.log (Real.log (x : ℝ) + 2) ≤ Real.log (2 * Real.log (x : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith [Real.log_two_lt_d9]
  calc _ ≤ ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
            ((T : ℝ) / (p : ℝ) ^ 2 + (240 * (T : ℝ) / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2))) * ((1 : ℝ) / p) :=
          hswap.trans (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hcount_p p hp) (by positivity))
    _ ≤ ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
          (T : ℝ) * (1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2))) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hp_pos : (0 : ℝ) < p := by linarith
          have h1 : (T : ℝ) / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ≤ (T : ℝ) * (1 / (p : ℝ) ^ 2) := by
            rw [show (T : ℝ) / (p : ℝ) ^ 2 = (T : ℝ) * (1 / (p : ℝ) ^ 2) by ring]
            exact mul_le_of_le_one_right (by positivity) ((div_le_one hp_pos).mpr hp1)
          have h2 : (240 * (T : ℝ) / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) * (1 / (p : ℝ)) =
              (T : ℝ) * (240 * (1 + Real.log (Real.log (x : ℝ) + 2))) * (1 / (p : ℝ) ^ 2) := by ring
          linarith
    _ = (T : ℝ) * (1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2))) *
          ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (T : ℝ) * (481 * u) * (28 / ((L : ℝ) * Real.log (L : ℝ))) := by
        have h1 : 1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2)) ≤ 481 * u := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)) hsq_tail
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ ≤ (T : ℝ) * (481 * u) * (28 / ((u / 2) * (v / 2))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul hL_half hlogL_ge (by linarith) (by positivity))) (by positivity)
    _ = (53872 / v) * (T : ℝ) := by field_simp [show u ≠ 0 by linarith, show v ≠ 0 by linarith]; ring
    _ ≤ (60000 / v) * (T : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)

/-- Lemma 5.2(2) + 5.3 combined: for `T ≤ x`,
`#{m ∈ [1, T] : ¬ isGood52_2 x m} + #{m ∈ [1, T] : ¬ isGood53 x m} ≤ C * T / log₃ x`
(actually `o(T)`!). -/
theorem exists_bad52_2_and_53_card_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x → T ≤ x →
      (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_2 x m)).card : ℝ) ≤
        (100000 * Real.log (Real.log (Real.log (Real.log (x : ℝ)))) /
          Real.log (Real.log (Real.log (x : ℝ)))) * (T : ℝ) ∧
      (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood53 x m)).card : ℝ) ≤
        (60000 / Real.log (Real.log (Real.log (x : ℝ)))) * (T : ℝ) := by
  obtain ⟨X53, h53⟩ := exists_sum_large_prime_totient_le
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  let L0 : ℝ := max 10000 (|B| + 100)
  let X₀ : ℕ := max (max X53 Xy) ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x T hx hTx ↦ ?_⟩
  have hx53 : X53 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  obtain ⟨hy16, _, hy_up, hy_lo⟩ := hyb x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  set y := yFn x
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  set w := Real.log v
  have hv_ge : L0 ≤ v := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have h4 := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at h4
  have hv10000 : (10000 : ℝ) ≤ v := (le_max_left _ _).trans hv_ge
  have hw_ge1 : (1 : ℝ) ≤ w := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ v by
      have := Real.exp_one_lt_d9; linarith)
    rwa [Real.log_exp] at this
  have hu_ge : Real.exp 10000 ≤ u := by
    have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) h3
    calc Real.exp 10000 ≤ Real.exp v := Real.exp_le_exp.mpr hv10000
      _ = u := Real.exp_log hu_pos
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu_ge
  -- Part 2 (Lemma 5.3): Markov directly from `h53`
  have hbad53 : (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood53 x m)).card : ℝ) ≤
      (60000 / v) * (T : ℝ) := by
    have hmark : (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood53 x m)).card : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 T,
          ∑ p ∈ m.totient.primeFactors.filter (fun p : ℕ ↦ u < (p : ℝ)), (1 : ℝ) / p := by
      calc _ = ∑ _m ∈ (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood53 x m), (1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ m ∈ (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood53 x m),
              ∑ p ∈ m.totient.primeFactors.filter (fun p : ℕ ↦ u < (p : ℝ)), (1 : ℝ) / p :=
            Finset.sum_le_sum fun m hm ↦ by
              have h := (Finset.mem_filter.mp hm).2; dsimp [isGood53] at h; linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hmark.trans (h53 x T hx53 hTx)
  -- Part 1 (Lemma 5.2(2)): split bad prime `p > y` into `y < p ≤ L := ⌊u⌋₊` and `p > L`
  set L := ⌊u⌋₊
  have hy_le_L : y ≤ L := by
    have : (y : ℝ) ≤ u := hy_up.trans (div_le_self hu_pos.le (by linarith))
    exact Nat.le_floor this
  have hcov : (Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_2 x m) ⊆
      ((Finset.Ioc y L).filter Nat.Prime).biUnion (fun p ↦ (Finset.Icc 1 T).filter (fun m ↦ p ∣ m)) ∪
        ((Finset.Ioc L T).filter Nat.Prime).biUnion (fun p ↦
          (Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hnb⟩
    dsimp [isGood52_2] at hnb; push Not at hnb
    obtain ⟨p, hp, hpm, hpphi, hgt⟩ := hnb
    by_cases hpL : p ≤ L
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hpL⟩, hp⟩,
        Finset.mem_filter.mpr ⟨hmI, hpm⟩⟩)
    · have hpT : p ≤ T := (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hpm).trans (Finset.mem_Icc.mp hmI).2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpT⟩, hp⟩,
        Finset.mem_filter.mpr ⟨hmI, hpm, hpphi⟩⟩)
  -- Piece A: `∑_{p ∈ (y, L]} 1/p ≤ 64 * w / v`
  have hpieceA : (∑ p ∈ (Finset.Ioc y L).filter Nat.Prime, (1 : ℝ) / p) ≤ 64 * w / v := by
    have heq_sub : (Finset.Ioc y L).filter Nat.Prime = Nat.primesLE L \ Nat.primesLE y := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun h ↦ by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by by_contra hh; exact h3 ⟨by omega, h2⟩, h1⟩, h2⟩
    have hsd := Finset.sum_sdiff (f := fun p : ℕ ↦ (1 : ℝ) / p) (fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primesLE hp).trans hy_le_L, Nat.prime_of_mem_primesLE hp⟩)
    rw [heq_sub, show (∑ p ∈ Nat.primesLE L \ Nat.primesLE y, (1 : ℝ) / p) =
      (∑ p ∈ Nat.primesLE L, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p by linarith]
    have hmL := hB (L : ℝ) (by exact_mod_cast (by omega : 2 ≤ L))
    have hmy := hB (y : ℝ) (by exact_mod_cast (by omega : 2 ≤ y))
    rw [Nat.floor_natCast] at hmL hmy
    have hlogL_le : Real.log (L : ℝ) ≤ v :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < L)) (Nat.floor_le hu_pos.le)
    have hlog_y_ge : v / 2 ≤ Real.log (y : ℝ) := by
      have hl := Real.log_le_log (div_pos hu_pos (by linarith : (0 : ℝ) < 200 * v)) hy_lo
      have hdiv_eq : Real.log (u / (200 * v)) = v - Real.log (200 * v) :=
        Real.log_div hu_pos.ne' (by linarith)
      have h200v : Real.log (200 * v) ≤ v / 2 := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have hw_le : w ≤ v / 4 + 1 := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < v / 4)
          rw [Real.log_div (by linarith) (by norm_num)] at this
          have : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
          linarith
        have hlog200 : Real.log 200 ≤ 10 := by
          have := Real.log_le_log (by norm_num) (show (200 : ℝ) ≤ Real.exp 10 by
            have := Real.add_one_le_exp (10 : ℝ); have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (200 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
              _ ≤ (2 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) (by decide)
              _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
              _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num)
          rwa [Real.log_exp] at this
        linarith
      linarith
    have hloglog_diff : Real.log (Real.log (L : ℝ)) - Real.log (Real.log (y : ℝ)) ≤ 16 * w / v := by
      have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
      have hrat : Real.log (L : ℝ) / Real.log (y : ℝ) ≤ 1 + 2 * (Real.log (200 * v)) / v := by
        have hly_lo : v - Real.log (200 * v) ≤ Real.log (y : ℝ) := by
          have hl := Real.log_le_log (div_pos hu_pos (by linarith : (0 : ℝ) < 200 * v)) hy_lo
          rwa [Real.log_div hu_pos.ne' (by linarith)] at hl
        rw [div_le_iff₀ hlogy_pos]
        have hsmall : Real.log (200 * v) ≤ v / 2 := by
          have hl200 : Real.log 200 ≤ 10 := by
            have := Real.log_le_log (by norm_num) (show (200 : ℝ) ≤ Real.exp 10 by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              calc (200 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
                _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
                _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num)
            rwa [Real.log_exp] at this
          rw [Real.log_mul (by norm_num) (by linarith)]
          have hw_le : w ≤ v / 4 + 1 := by
            have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < v / 4)
            rw [Real.log_div (by linarith) (by norm_num)] at this
            have : Real.log 4 ≤ 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
            linarith
          linarith
        have h2c_nn : 0 ≤ Real.log (200 * v) := Real.log_nonneg (by linarith)
        have hmul_rhs : v ≤ (1 + 2 * Real.log (200 * v) / v) * (v - Real.log (200 * v)) := by
          have : (1 + 2 * Real.log (200 * v) / v) * (v - Real.log (200 * v)) - v =
              Real.log (200 * v) * (v - 2 * Real.log (200 * v)) / v := by
            field_simp [show v ≠ 0 by linarith]; ring
          have hnn : 0 ≤ Real.log (200 * v) * (v - 2 * Real.log (200 * v)) / v :=
            div_nonneg (mul_nonneg h2c_nn (by linarith)) (by linarith)
          linarith
        exact hlogL_le.trans (hmul_rhs.trans (mul_le_mul_of_nonneg_left hly_lo (by positivity)))
      have hlogL_pos : 0 < Real.log (L : ℝ) :=
        lt_of_lt_of_le hlogy_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < y)) (Nat.cast_le.mpr hy_le_L))
      have hlog_step := Real.log_le_sub_one_of_pos (div_pos hlogL_pos hlogy_pos)
      rw [Real.log_div hlogL_pos.ne' hlogy_pos.ne'] at hlog_step
      have hlog200v : Real.log (200 * v) ≤ 8 * w := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have hl200 : Real.log 200 ≤ 7 := by
          have h200_le : (200 : ℝ) ≤ 2 ^ 8 := by norm_num
          have hl := Real.log_le_log (by norm_num) h200_le
          rw [Real.log_pow] at hl; push_cast at hl
          linarith [Real.log_two_lt_d9]
        linarith
      calc Real.log (Real.log (L : ℝ)) - Real.log (Real.log (y : ℝ))
          ≤ Real.log (L : ℝ) / Real.log (y : ℝ) - 1 := hlog_step
        _ ≤ 2 * Real.log (200 * v) / v := by linarith
        _ ≤ 16 * w / v := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have herr_y : 12 / Real.log (y : ℝ) ≤ 24 / v := by
      have : 12 / Real.log (y : ℝ) ≤ 12 / (v / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_y_ge
      linarith [show 12 / (v / 2) = 24 / v by ring]
    have herr_L : 12 / Real.log (L : ℝ) ≤ 24 / v := by
      have hlogL_ge : v / 2 ≤ Real.log (L : ℝ) :=
        hlog_y_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hy_le_L))
      have : 12 / Real.log (L : ℝ) ≤ 12 / (v / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogL_ge
      linarith [show 12 / (v / 2) = 24 / v by ring]
    have h48 : (16 * w + 48) / v ≤ 64 * w / v :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hcomb_48 : 16 * w / v + 24 / v + 24 / v = (16 * w + 48) / v := by ring
    linarith [(abs_le.mp hmL).2, (abs_le.mp hmy).1, hloglog_diff, herr_y, herr_L, h48, hcomb_48]
  have hpieceB : (∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
      (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient)).card : ℝ)) ≤
      (60000 / v) * (T : ℝ) := by
    have hL_half : u / 2 ≤ (L : ℝ) := by
      have hu2 : (2 : ℝ) ≤ u := by have := Real.add_one_le_exp (10000 : ℝ); linarith
      have := Nat.sub_one_lt_floor u; linarith
    have hlogL_ge : v / 2 ≤ Real.log (L : ℝ) := by
      have hl := Real.log_le_log (by linarith : 0 < u / 2) hL_half
      rw [Real.log_div (by linarith) (by norm_num)] at hl; linarith [Real.log_two_lt_d9]
    have hdiv_card : ∀ d : ℕ, 0 < d →
        (((Finset.Icc 1 T).filter (fun m ↦ d ∣ m)).card : ℝ) ≤ (T : ℝ) / (d : ℝ) := fun d hd ↦ by
      have hsub : (Finset.Icc 1 T).filter (fun m ↦ d ∣ m) ⊆
          (Finset.Icc 1 (T / d)).image (d * ·) := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
        exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdm) hd,
            Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, Nat.mul_div_cancel' hdm⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
        rw [Nat.card_Icc]))
      calc (((Finset.Icc 1 T).filter _).card : ℝ) ≤ ((T / d : ℕ) : ℝ) := Nat.cast_le.mpr hc
        _ ≤ (T : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; exact_mod_cast Nat.div_mul_le_self T d
    have hlogx_pos : 0 < Real.log (x : ℝ) := by
      have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      exact lt_of_lt_of_le (Real.exp_pos _) h2
    have hterm : ∀ p ∈ (Finset.Ioc L T).filter Nat.Prime,
        (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient)).card : ℝ) ≤
          (T : ℝ) * (1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2))) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hpL : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : 3 ≤ p := by
        have hL16 : 16 ≤ L := by
          have := Nat.sub_one_lt_floor u; have := Real.add_one_le_exp (10000 : ℝ)
          exact_mod_cast (by linarith : (16 : ℝ) ≤ (L : ℝ))
        omega
      have hcovp : (Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient) ⊆
          ((Finset.Icc 1 T).filter (fun m ↦ p ^ 2 ∣ m)) ∪
            ((Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p])).biUnion
              fun q ↦ (Finset.Icc 1 T).filter (fun m ↦ p * q ∣ m) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hpm, hpphi⟩
        have hm_pos := (Finset.mem_Icc.mp hmI).1
        rcases sq_dvd_or_exists_prime_mod_one hm_pos hpr hp3 hpm hpphi with hsq | ⟨q, hq_pr, hqm, h2pq, hmod⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hsq⟩)
        · have hne : p ≠ q := by omega
          have hpqm : p * q ∣ m := ((Nat.coprime_primes hpr hq_pr).mpr hne).mul_dvd_of_dvd_of_dvd hpm hqm
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2pq,
              (Nat.le_of_dvd hm_pos hqm).trans (Finset.mem_Icc.mp hmI).2⟩, hq_pr, hmod⟩,
            Finset.mem_filter.mpr ⟨hmI, hpqm⟩⟩)
      have hq_sum : (∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
          (1 : ℝ) / q) ≤ (240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by
        by_cases h2pT : T < 2 * p
        · rw [Finset.Ioc_eq_empty (by omega)]; simp
          have : 0 ≤ Real.log (Real.log (x : ℝ) + 2) := Real.log_nonneg (by linarith)
          positivity
        · push Not at h2pT
          have hbt := sum_prime_inv_Ioc_modEq_le_log_log (k := p) (a := 1) (lo := 2 * p) (hi := T)
            hpr.pos (Nat.coprime_one_left p) le_rfl h2pT
          have hTp_pos : (0 : ℝ) < (T : ℝ) / (p : ℝ) :=
            div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hpr.pos)
          have hlog_le : Real.log ((T : ℝ) / (p : ℝ)) ≤ Real.log (x : ℝ) :=
            Real.log_le_log hTp_pos ((div_le_self (Nat.cast_nonneg T)
              (by exact_mod_cast hpr.pos)).trans (Nat.cast_le.mpr hTx))
          have hlo : Real.log 2 ≤ Real.log ((T : ℝ) / (p : ℝ)) :=
            Real.log_le_log (by norm_num) ((le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)).mpr
              (by exact_mod_cast h2pT))
          have hphi : (p : ℝ) / 2 ≤ (p.totient : ℝ) := by
            rw [Nat.totient_prime hpr, Nat.cast_sub hpr.pos, Nat.cast_one]
            have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpr.two_le; linarith
          calc _ ≤ (120 / ((p : ℝ) / 2)) * (1 + Real.log (Real.log (x : ℝ) + 2)) :=
                hbt.trans (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hphi)
                  (by linarith [Real.log_le_log (by linarith [Real.log_pos one_lt_two]) (by linarith : Real.log ((T : ℝ) / (p : ℝ)) + 2 ≤ Real.log (x : ℝ) + 2)])
                  (by linarith [Real.log_nonneg (by linarith [Real.log_pos one_lt_two] : (1 : ℝ) ≤ Real.log ((T : ℝ) / (p : ℝ)) + 2)])
                  (by positivity))
            _ = (240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2)) := by ring
      have hsq := hdiv_card (p ^ 2) (Nat.pow_pos hpr.pos)
      push_cast at hsq
      calc _ ≤ (T : ℝ) / (p : ℝ) ^ 2 +
              ∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
                (T : ℝ) / ((p : ℝ) * (q : ℝ)) := by
              have h1 : (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient)).card : ℝ) ≤
                  (((Finset.Icc 1 T).filter (fun m ↦ p ^ 2 ∣ m)).card : ℝ) +
                    ∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]),
                      (((Finset.Icc 1 T).filter (fun m ↦ p * q ∣ m)).card : ℝ) := by
                exact_mod_cast (Finset.card_le_card hcovp).trans
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
              refine h1.trans (add_le_add hsq (Finset.sum_le_sum fun q hq ↦ ?_))
              simpa [Nat.cast_mul] using hdiv_card (p * q) (Nat.mul_pos hpr.pos (Finset.mem_filter.mp hq).2.1.pos)
        _ = (T : ℝ) / (p : ℝ) ^ 2 +
              ((T : ℝ) / (p : ℝ)) * ∑ q ∈ (Finset.Ioc (2 * p) T).filter (fun q ↦ q.Prime ∧ q ≡ 1 [MOD p]), (1 : ℝ) / q := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        _ ≤ (T : ℝ) / (p : ℝ) ^ 2 + ((T : ℝ) / (p : ℝ)) * ((240 / (p : ℝ)) * (1 + Real.log (Real.log (x : ℝ) + 2))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_sum (by positivity))
        _ = (T : ℝ) * (1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2))) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
    have hlog_u2 : 1 + Real.log (Real.log (x : ℝ) + 2) ≤ 2 * u := by
      have hlogx_2 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
        have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
        have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
        have hL : (10000 : ℝ) ≤ L0 := le_max_left _ _
        linarith [Real.add_one_le_exp L0, Real.add_one_le_exp (Real.exp L0)]
      have : Real.log (Real.log (x : ℝ) + 2) ≤ Real.log (2 * Real.log (x : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have hu2 : (2 : ℝ) ≤ u := by linarith [Real.add_one_le_exp (10000 : ℝ)]
      linarith [Real.log_two_lt_d9, hu2]
    have hsq_tail := sum_prime_inv_sq_Ioc_le (L := L) (T := T) (by omega)
    calc _ ≤ (T : ℝ) * (1 + 240 * (1 + Real.log (Real.log (x : ℝ) + 2))) *
              ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (T : ℝ) * (481 * u) * (28 / ((u / 2) * (v / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by
              have hu1 : (1 : ℝ) ≤ u := by linarith [Real.add_one_le_exp (10000 : ℝ)]
              linarith) (Nat.cast_nonneg T))
            (hsq_tail.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul hL_half hlogL_ge (by linarith) (by positivity))))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (53872 / v) * (T : ℝ) := by field_simp [show u ≠ 0 by linarith, show v ≠ 0 by linarith]; ring
      _ ≤ (60000 / v) * (T : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by linarith)) (Nat.cast_nonneg T)
  have hdiv_card : ∀ d : ℕ, 0 < d →
      (((Finset.Icc 1 T).filter (fun m ↦ d ∣ m)).card : ℝ) ≤ (T : ℝ) / (d : ℝ) := fun d hd ↦ by
    have hsub : (Finset.Icc 1 T).filter (fun m ↦ d ∣ m) ⊆
        (Finset.Icc 1 (T / d)).image (d * ·) := fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
      exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdm) hd,
          Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩, Nat.mul_div_cancel' hdm⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
      rw [Nat.card_Icc]))
    calc (((Finset.Icc 1 T).filter _).card : ℝ) ≤ ((T / d : ℕ) : ℝ) := Nat.cast_le.mpr hc
      _ ≤ (T : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; exact_mod_cast Nat.div_mul_le_self T d
  refine ⟨?_, hbad53⟩
  have hA_card : ((((Finset.Ioc y L).filter Nat.Prime).biUnion
      (fun p ↦ (Finset.Icc 1 T).filter (fun m ↦ p ∣ m))).card : ℝ) ≤
      (64 * w / v) * (T : ℝ) := by
    calc _ ≤ ∑ p ∈ (Finset.Ioc y L).filter Nat.Prime,
              (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ioc y L).filter Nat.Prime, (T : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ hdiv_card p (Finset.mem_filter.mp hp).2.pos
      _ = (T : ℝ) * ∑ p ∈ (Finset.Ioc y L).filter Nat.Prime, (1 : ℝ) / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (T : ℝ) * (64 * w / v) := mul_le_mul_of_nonneg_left hpieceA (Nat.cast_nonneg T)
      _ = (64 * w / v) * (T : ℝ) := by ring
  have htot : (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_2 x m)).card : ℝ) ≤
      (64 * w / v) * (T : ℝ) + (60000 / v) * (T : ℝ) := by
    have h1 : (((Finset.Icc 1 T).filter (fun m ↦ ¬ isGood52_2 x m)).card : ℝ) ≤
        ((((Finset.Ioc y L).filter Nat.Prime).biUnion
          (fun p ↦ (Finset.Icc 1 T).filter (fun m ↦ p ∣ m))).card : ℝ) +
          ∑ p ∈ (Finset.Ioc L T).filter Nat.Prime,
            (((Finset.Icc 1 T).filter (fun m ↦ p ∣ m ∧ p ∣ m.totient)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact h1.trans (add_le_add hA_card hpieceB)
  calc _ ≤ (64 * w / v + 60000 / v) * (T : ℝ) := by linarith
    _ ≤ (100000 * w / v) * (T : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Lemma 5.4 on a dyadic range `(T, 2T]` of integers `m = l * q` with `q > x^{7/20}` prime,
`isGood52_1 x m`, and `isGood52_2 x m`: `#{m ∈ S : ¬ isGood54 x m} ≤ 10 * T / C₀`. -/
theorem exists_bad54_dyadic_card_le :
    ∃ X₀ : ℕ, ∀ x T : ℕ, X₀ ≤ x → (x : ℝ) ^ ((17 : ℝ) / 40) ≤ (T : ℝ) →
      (T : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) →
      ((((Finset.Ioc T (2 * T)).filter (fun m ↦
        isGood52_1 x m ∧ isGood52_2 x m ∧
        ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧
        m / q < q ∧ ¬ isGood54 x m)).card : ℝ)) ≤
        10 * (T : ℝ) / (C0 : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  let L0 : ℝ := max 10000 (|B| + 10000)
  let X₀ : ℕ := max Xy ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x T hx hT_lo hT_hi ↦ ?_⟩
  obtain ⟨hy16, hv10000, _, hy_lo⟩ := hyb x ((le_max_left _ _).trans hx)
  set y := yFn x
  have h1 : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have hx16 : 16 ≤ x := by
    have : (16 : ℝ) ≤ Real.exp (Real.exp (Real.exp L0)) := by
      have : (16 : ℝ) ≤ L0 := by linarith [le_max_left (10000 : ℝ) (|B| + 10000)]
      linarith [Real.add_one_le_exp L0, Real.add_one_le_exp (Real.exp L0),
        Real.add_one_le_exp (Real.exp (Real.exp L0))]
    exact_mod_cast this.trans h1
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hlogx_ge : Real.exp (Real.exp L0) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hlogx_big : (100000 : ℝ) ≤ Real.log (x : ℝ) := by
    have hL : (10000 : ℝ) ≤ L0 := le_max_left _ _
    have h1' : (100 : ℝ) ≤ Real.exp L0 := by
      have hp := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (L0 / 2)] : 1 + L0 / 2 ≤ Real.exp (L0 / 2)) 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (L0 / 2) = L0 by ring] at hp
      nlinarith
    have h2' := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (Real.exp L0 / 2)] : 1 + Real.exp L0 / 2 ≤ Real.exp (Real.exp L0 / 2)) 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.exp L0 / 2) = Real.exp L0 by ring] at h2'
    have h3' : (100000 : ℝ) ≤ Real.exp (Real.exp L0) := by
      have hp := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (Real.exp L0 / 4)] : 1 + Real.exp L0 / 4 ≤ Real.exp (Real.exp L0 / 4)) 4
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (Real.exp L0 / 4) = Real.exp L0 by ring] at hp
      calc (100000 : ℝ) ≤ 25 ^ 4 := by norm_num
        _ ≤ (1 + Real.exp L0 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        _ ≤ Real.exp (Real.exp L0) := hp
    linarith
  have hT_pos : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) :=
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)).trans hT_lo
    exact_mod_cast this
  have hy_big : (10000 : ℝ) ≤ (y : ℝ) := by
    set v := Real.log (Real.log (Real.log (x : ℝ)))
    have hu_pos : 0 < Real.log (Real.log (x : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) (by
      have := Real.log_le_log (Real.exp_pos _) hlogx_ge; rwa [Real.log_exp] at this)
    have hu_eq : Real.log (Real.log (x : ℝ)) = Real.exp v := (Real.exp_log hu_pos).symm
    have h : (10000 : ℝ) ≤ Real.log (Real.log (x : ℝ)) / (200 * v) := by
      rw [le_div_iff₀ (by linarith), hu_eq]
      have hp : (1 + v / 4) ^ 4 ≤ Real.exp v := by
        have := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (v / 4)] : 1 + v / 4 ≤ Real.exp (v / 4)) 4
        rwa [← Real.exp_nat_mul, show (4 : ℕ) * (v / 4) = v by ring] at this
      have : (v / 4) ^ 4 ≤ (1 + v / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have : (2000000 : ℝ) * v ≤ (v / 4) ^ 4 := by nlinarith [sq_nonneg v, sq_nonneg (v / 4)]
      linarith
    exact h.trans hy_lo
  set Ω := (Finset.Ioc T (2 * T)).filter (fun m ↦
    isGood52_1 x m ∧ isGood52_2 x m ∧
    ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧ m / q < q)
  set P1 := Nat.primesLE y
  set P2 := (Finset.Ioc y ⌊(x : ℝ) ^ ((1 : ℝ) / 5)⌋₊).filter Nat.Prime
  set P3 := (Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / 5)⌋₊ (4 * T)).filter Nat.Prime
  have hS_split : ∀ m ∈ Ω,
      (∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p) ≤
        (∑ p ∈ P1.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) +
        (∑ p ∈ P2.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) +
        (∑ p ∈ P3.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, _⟩
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hmI).1; omega
    have hm_le : m ≤ 2 * T := (Finset.mem_Ioc.mp hmI).2
    have hsub : (m + m.totient).primeFactors ⊆
        (P1.filter (fun p ↦ p ∣ m + m.totient)) ∪
        ((P2.filter (fun p ↦ p ∣ m + m.totient)) ∪
          (P3.filter (fun p ↦ p ∣ m + m.totient))) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ 4 * T := by
        have := Nat.totient_le m
        exact (Nat.le_of_dvd (by omega) hpd).trans (by omega)
      by_cases h1 : p ≤ y
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h1, hpr⟩, hpd⟩)
      · by_cases h2 : p ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / 5)⌋₊
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hpr⟩, hpd⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hple⟩, hpr⟩, hpd⟩))
    have hu_pair : ∀ (s t : Finset ℕ),
        (∑ p ∈ s ∪ t, (1 : ℝ) / p) ≤ (∑ p ∈ s, (1 : ℝ) / p) + ∑ p ∈ t, (1 : ℝ) / p := fun s t ↦ by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p : ℕ ↦ (1 : ℝ) / p)
      have hi : 0 ≤ ∑ p ∈ s ∩ t, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    calc _ ≤ ∑ p ∈ (P1.filter (fun p ↦ p ∣ m + m.totient)) ∪
              ((P2.filter (fun p ↦ p ∣ m + m.totient)) ∪ (P3.filter (fun p ↦ p ∣ m + m.totient))), (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ (∑ p ∈ P1.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) +
            ∑ p ∈ (P2.filter (fun p ↦ p ∣ m + m.totient)) ∪ (P3.filter (fun p ↦ p ∣ m + m.totient)), (1 : ℝ) / p :=
            hu_pair _ _
      _ ≤ _ := by linarith [hu_pair (P2.filter (fun p ↦ p ∣ m + m.totient)) (P3.filter (fun p ↦ p ∣ m + m.totient))]
  -- S1 ≤ 4 * T: for `m ∈ Ω` and `p ≤ y`, `p ∣ m + φ(m) → p ∣ m` (by `isGood52_1`).
  have hS1 : (∑ m ∈ Ω, ∑ p ∈ P1.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) ≤ 4 * (T : ℝ) := by
    calc _ ≤ ∑ m ∈ Ω, ∑ p ∈ P1, if p ∣ m then (1 : ℝ) / p else 0 := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have h521 := (Finset.mem_filter.mp hm).2.1
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
            rcases Finset.mem_filter.mp hp with ⟨hpP1, hpd⟩
            have hpr := Nat.prime_of_mem_primesLE hpP1
            have hpy := Nat.le_of_mem_primesLE hpP1
            have hp_phi : p ∣ m.totient :=
              (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using h521 p 1 hpr le_rfl (by simpa using hpy))
            exact Finset.mem_filter.mpr ⟨hpP1, (Nat.dvd_add_left hp_phi).mp hpd⟩
      _ = ∑ p ∈ P1, ∑ m ∈ Ω, if p ∣ m then (1 : ℝ) / p else 0 := Finset.sum_comm
      _ ≤ ∑ p ∈ P1, (2 * (T : ℝ) / (p : ℝ)) * ((1 : ℝ) / p) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpr := Nat.prime_of_mem_primesLE hp
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Ω.filter (fun m ↦ p ∣ m) ⊆ (Finset.Icc 1 (2 * T / p)).image (p * ·) :=
              fun m hm ↦ by
                rcases Finset.mem_filter.mp hm with ⟨hmΩ, hpm⟩
                have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmΩ).1
                exact Finset.mem_image.mpr ⟨m / p, Finset.mem_Icc.mpr
                  ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hpr.pos,
                    Nat.div_le_div_right hmI.2⟩, Nat.mul_div_cancel' hpm⟩
            have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
              rw [Nat.card_Icc]))
            calc ((Ω.filter _).card : ℝ) ≤ ((2 * T / p : ℕ) : ℝ) := Nat.cast_le.mpr hc
              _ ≤ 2 * (T : ℝ) / (p : ℝ) := by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)]
                  exact_mod_cast Nat.div_mul_le_self (2 * T) p
      _ = (2 * (T : ℝ)) * ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (2 * (T : ℝ)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩)
              (fun _ _ _ ↦ by positivity)).trans (sum_Icc_inv_sq_le_two y)
      _ = 4 * (T : ℝ) := by ring
  -- S2 ≤ T: write `m = l * q` (`q > x^{7/20}` prime, `l < q`), Brun–Titchmarsh mod `p ∈ P2`.
  have hS2 : (∑ m ∈ Ω, ∑ p ∈ P2.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) ≤ (T : ℝ) := by
    let lMax := 2 * T / (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ + 1)
    have hx_q_ge : 2 * (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
      have hsub : (x : ℝ) ^ ((7 : ℝ) / 20) = (x : ℝ) ^ ((1 : ℝ) / 5) * (x : ℝ) ^ ((3 : ℝ) / 20) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [hsub]
      have h320 : (2 : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith [Real.add_one_le_exp ((3 : ℝ) / 20 * Real.log (x : ℝ))]
      nlinarith [Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 5)]
    have hcount_lp : ∀ p ∈ P2, ∀ l ∈ Finset.Icc 1 lMax,
        ((Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
          (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q)).card : ℝ) ≤
          400 * (T : ℝ) / ((l : ℝ) * (p : ℝ) * Real.log (x : ℝ)) := by
      intro p hp l hl
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_y : y < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_hi : (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (by positivity))
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hl_le : l ≤ lMax := (Finset.mem_Icc.mp hl).2
      by_cases hndvd : p ∣ l + l.totient
      · -- Empty! If `p ∣ l + φ(l)` and `p ∣ (l + φ(l)) q - φ(l)`, then `p ∣ φ(l)` and `p ∣ l`, contradicting `isGood52_2`.
        have hempty : Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
            (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun m hm hcond ↦ ?_
          obtain ⟨hpm, q, hq_pr, _, rfl, hlq⟩ := hcond
          have h522 := (Finset.mem_filter.mp hm).2.2.1
          have hcop : l.Coprime q :=
            (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
              have := Nat.le_of_dvd (by omega : 0 < l) hd; omega).symm
          have hphi_eq : (l * q).totient = l.totient * (q - 1) := by
            rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr]
          have hlin : l * q + (l * q).totient + l.totient = (l + l.totient) * q := by
            rw [hphi_eq]
            have hq1 := Nat.sub_add_cancel hq_pr.pos
            zify [hq_pr.pos] at hq1 ⊢; nlinarith
          have hp_phil : p ∣ l.totient := by
            have h1' : p ∣ (l + l.totient) * q := hndvd.trans (dvd_mul_right _ _)
            exact (Nat.dvd_add_right hpm).mp (hlin ▸ h1')
          have hp_l : p ∣ l := (Nat.dvd_add_left hp_phil).mp hndvd
          have hp_m : p ∣ l * q := hp_l.trans (dvd_mul_right l q)
          have hp_phim : p ∣ (l * q).totient := hp_phil.trans (by rw [hphi_eq]; exact dvd_mul_right _ _)
          have := h522 p hpr hp_m hp_phim; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · -- `p ∤ l + φ(l)` ⇒ `q` lies in a unique residue class `a` mod `p`, coprime to `p`.
        have : Fact p.Prime := ⟨hpr⟩
        let aZ : ZMod p := (l.totient : ZMod p) * ((l + l.totient : ℕ) : ZMod p)⁻¹
        let a : ℕ := aZ.val
        have hunit_l : ((l + l.totient : ℕ) : ZMod p) ≠ 0 := by
          intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        have hq_mod : ∀ m ∈ Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
            (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q),
            m / l ∈ (Finset.Ioc 0 (2 * T / l)).filter (fun q ↦ q.Prime ∧ q ≡ a [MOD p]) := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmΩ, hpm, q, hq_pr, hq_gt, rfl, hlq⟩
          have hdiv_eq : l * q / l = q := Nat.mul_div_cancel_left q hl1
          rw [hdiv_eq]
          have hm_le : l * q ≤ 2 * T := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmΩ).1).2
          have hq_le : q ≤ 2 * T / l := (Nat.le_div_iff_mul_le hl1).mpr (by linarith)
          have hcop : l.Coprime q :=
            (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
              have := Nat.le_of_dvd (by omega : 0 < l) hd; omega).symm
          have hphi_eq : (l * q).totient = l.totient * (q - 1) := by
            rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr]
          have hlin : l * q + (l * q).totient + l.totient = (l + l.totient) * q := by
            rw [hphi_eq]; zify [hq_pr.pos]; ring
          have h0Z : ((l + l.totient : ℕ) : ZMod p) * (q : ZMod p) = (l.totient : ZMod p) := by
            have hd0 : ((l * q + (l * q).totient : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ p).mpr hpm
            have hcast : ((l * q + (l * q).totient + l.totient : ℕ) : ZMod p) =
                (((l + l.totient) * q : ℕ) : ZMod p) := congrArg Nat.cast hlin
            push_cast at hcast
            have hd0' : (l : ZMod p) * (q : ZMod p) + ((l * q).totient : ZMod p) = 0 := by
              simpa [Nat.cast_add, Nat.cast_mul] using hd0
            rw [hd0', zero_add] at hcast
            rw [Nat.cast_add]; exact hcast.symm
          have hqZ : (q : ZMod p) = aZ := by
            dsimp [aZ]; rw [← h0Z]; field_simp [hunit_l]
          have hmod : q ≡ a [MOD p] := by
            rw [← ZMod.natCast_eq_natCast_iff, hqZ]; exact (ZMod.natCast_zmod_val aZ).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_pr.pos, hq_le⟩, hq_pr, hmod⟩
        have hcop_a_of : (Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
              (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q)).Nonempty → a.Coprime p := by
          rintro ⟨m, hm⟩
          rcases Finset.mem_filter.mp hm with ⟨_, _, q, hq_pr, hq_gt, rfl, _⟩
          have hmod := (Finset.mem_filter.mp (hq_mod (l * q) hm)).2.2
          rw [Nat.mul_div_cancel_left q hl1] at hmod
          refine (hpr.coprime_iff_not_dvd).mpr (fun hd ↦ ?_) |>.symm
          have hpa : a % p = 0 := Nat.mod_eq_zero_of_dvd hd
          have hqp : p ∣ q := Nat.dvd_of_mod_eq_zero (by rw [hmod, hpa])
          have heq := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hqp
          have hq_lt : (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := heq ▸ hp_hi
          linarith
        by_cases hnonempty : (Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
            (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q)).Nonempty
        · have hcop_a := hcop_a_of hnonempty
          have h2Tl_ge : (x : ℝ) ^ ((7 : ℝ) / 20) ≤ ((2 * T / l : ℕ) : ℝ) := by
            have hq_fl : ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ + 1 ≤ 2 * T / l := by
              have hl_mul : l * (⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ + 1) ≤ 2 * T :=
                (Nat.mul_le_mul_right _ hl_le).trans (Nat.div_mul_le_self (2 * T) _)
              exact (Nat.le_div_iff_mul_le hl1).mpr (by rw [mul_comm]; exact hl_mul)
            exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hq_fl)
          have hlen : 2 * p ≤ 2 * T / l - 0 := by
            have : (2 * p : ℝ) ≤ ((2 * T / l : ℕ) : ℝ) := by linarith
            simp only [Nat.sub_zero]; exact_mod_cast this
          have hbt := brun_titchmarsh_Ioc (k := p) (a := a) (lo := 0) (hi := 2 * T / l)
            hpr.pos hcop_a hlen
          simp only [Nat.sub_zero] at hbt
          have hcard_le : ((Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
              (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q)).card : ℝ) ≤
              (((Finset.Ioc 0 (2 * T / l)).filter (fun q ↦ q.Prime ∧ q ≡ a [MOD p])).card : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun m ↦ m / l) hq_mod ?_)
            intro m₁ hm₁ m₂ hm₂ heq
            rcases (Finset.mem_filter.mp hm₁).2.2 with ⟨q₁, _, _, hm₁_eq, _⟩
            rcases (Finset.mem_filter.mp hm₂).2.2 with ⟨q₂, _, _, hm₂_eq, _⟩
            dsimp only at heq
            rw [hm₁_eq, hm₂_eq, Nat.mul_div_cancel_left q₁ hl1, Nat.mul_div_cancel_left q₂ hl1] at heq
            rw [hm₁_eq, hm₂_eq, heq]
          have hlog_ge : (3 : ℝ) / 20 * Real.log (x : ℝ) ≤
              Real.log (((2 * T / l : ℕ) : ℝ) / (p : ℝ)) := by
            have hrat : (x : ℝ) ^ ((3 : ℝ) / 20) ≤ ((2 * T / l : ℕ) : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)]
              have : (x : ℝ) ^ ((3 : ℝ) / 20) * (x : ℝ) ^ ((1 : ℝ) / 5) = (x : ℝ) ^ ((7 : ℝ) / 20) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              calc (x : ℝ) ^ ((3 : ℝ) / 20) * (p : ℝ)
                  ≤ (x : ℝ) ^ ((3 : ℝ) / 20) * (x : ℝ) ^ ((1 : ℝ) / 5) :=
                    mul_le_mul_of_nonneg_left hp_hi (by positivity)
                _ = (x : ℝ) ^ ((7 : ℝ) / 20) := this
                _ ≤ ((2 * T / l : ℕ) : ℝ) := h2Tl_ge
            have hl := Real.log_le_log (by positivity) hrat
            rwa [Real.log_rpow hx_pos] at hl
          have hphi_ge : (p : ℝ) / 2 ≤ (p.totient : ℝ) := by
            rw [Nat.totient_prime hpr, Nat.cast_sub hpr.pos, Nat.cast_one]
            have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hpr.two_le; linarith
          have h2Tl_le : ((2 * T / l : ℕ) : ℝ) ≤ 2 * (T : ℝ) / (l : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hl1)]; exact_mod_cast Nat.div_mul_le_self (2 * T) l
          calc _ ≤ 14 * ((2 * T / l : ℕ) : ℝ) /
                    ((p.totient : ℝ) * Real.log (((2 * T / l : ℕ) : ℝ) / (p : ℝ))) :=
                  hcard_le.trans hbt
            _ ≤ 14 * (2 * (T : ℝ) / (l : ℝ)) / (((p : ℝ) / 2) * ((3 : ℝ) / 20 * Real.log (x : ℝ))) :=
                div_le_div₀ (by positivity) (by linarith)
                  (mul_pos (div_pos (Nat.cast_pos.mpr hpr.pos) (by norm_num)) (mul_pos (by norm_num) hlogx_pos))
                  (mul_le_mul hphi_ge hlog_ge (by positivity) (by positivity))
            _ = (1120 / 3 : ℝ) * (T : ℝ) / ((l : ℝ) * (p : ℝ) * Real.log (x : ℝ)) := by
                field_simp [Nat.cast_ne_zero.mpr (by omega : l ≠ 0), Nat.cast_ne_zero.mpr hpr.pos.ne', hlogx_pos.ne']
                ring
            _ ≤ 400 * (T : ℝ) / ((l : ℝ) * (p : ℝ) * Real.log (x : ℝ)) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty, Nat.cast_zero]
          positivity
    have hswap : (∑ m ∈ Ω, ∑ p ∈ P2.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) ≤
        ∑ p ∈ P2, ((1 : ℝ) / p) * ∑ l ∈ Finset.Icc 1 lMax,
          ((Ω.filter (fun m ↦ p ∣ m + m.totient ∧ ∃ q : ℕ, q.Prime ∧
            (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q)).card : ℝ) := by
      calc _ = ∑ p ∈ P2, ((Ω.filter (fun m ↦ p ∣ m + m.totient)).card : ℝ) * ((1 : ℝ) / p) := by
                calc _ = ∑ m ∈ Ω, ∑ p ∈ P2, if p ∣ m + m.totient then (1 : ℝ) / p else 0 :=
                        Finset.sum_congr rfl fun m _ ↦ Finset.sum_filter _ _
                  _ = ∑ p ∈ P2, ∑ m ∈ Ω, if p ∣ m + m.totient then (1 : ℝ) / p else 0 :=
                        Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun p _ ↦ by
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcov : Ω.filter (fun m ↦ p ∣ m + m.totient) ⊆
                  (Finset.Icc 1 lMax).biUnion fun l ↦ Ω.filter (fun m ↦ p ∣ m + m.totient ∧
                    ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ m = l * q ∧ l < q) := by
                intro m hm
                rcases Finset.mem_filter.mp hm with ⟨hmΩ, hpm⟩
                rcases (Finset.mem_filter.mp hmΩ).2.2.2 with ⟨q, hq_pr, hq_gt, hqm, hltq⟩
                have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmΩ).1
                let l := m / q
                have hmq : l * q = m := Nat.div_mul_cancel hqm
                have hl1 : 1 ≤ l := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pr.pos
                have hq_fl : ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ + 1 ≤ q :=
                  Nat.succ_le_of_lt (Nat.floor_lt (by positivity) |>.mpr hq_gt)
                have hl_le : l ≤ lMax :=
                  (Nat.le_div_iff_mul_le (by omega : 0 < ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊ + 1)).mpr
                    ((Nat.mul_le_mul_left l hq_fl).trans (by linarith [hmI.2]))
                exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hl_le⟩,
                  Finset.mem_filter.mpr ⟨hmΩ, hpm, q, hq_pr, hq_gt, hmq.symm, hltq⟩⟩
              exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hl_sum : ∑ l ∈ Finset.Icc 1 lMax, (1 : ℝ) / l ≤ 2 * Real.log (x : ℝ) := by
      rcases eq_or_ne lMax 0 with h0 | hne
      · rw [h0]; simp; positivity
      · have hle_x : lMax ≤ x := (Nat.div_le_self _ _).trans (by
          have hx_r : (2 : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 15) ≤ (x : ℝ) := by
            have hsp : (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((8 : ℝ) / 15) := by
              rw [Real.rpow_def_of_pos hx_pos, mul_comm]
              linarith [Real.add_one_le_exp ((8 : ℝ) / 15 * Real.log (x : ℝ))]
            calc (2 : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 15)
                ≤ (x : ℝ) ^ ((8 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = (x : ℝ) := by rw [mul_comm, hsp]
          exact_mod_cast (by linarith : (2 * T : ℝ) ≤ (x : ℝ)))
        have h1' := sum_Icc_inv_le_one_add_log (Nat.pos_of_ne_zero hne)
        have h2' : Real.log (lMax : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hle_x)
        linarith
    have hp_sum : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (y : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
        (sum_Ioc_inv_sq_le (by omega))
    have h1_eq : ∀ p ∈ P2, ((1 : ℝ) / p) * ∑ l ∈ Finset.Icc 1 lMax,
          400 * (T : ℝ) / ((l : ℝ) * (p : ℝ) * Real.log (x : ℝ)) =
        (400 * (T : ℝ) / Real.log (x : ℝ)) *
          ((∑ l ∈ Finset.Icc 1 lMax, (1 : ℝ) / l) * ((1 : ℝ) / (p : ℝ) ^ 2)) := fun p _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    calc (∑ m ∈ Ω, ∑ p ∈ P2.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p)
        ≤ ∑ p ∈ P2, ((1 : ℝ) / p) * ∑ l ∈ Finset.Icc 1 lMax,
              400 * (T : ℝ) / ((l : ℝ) * (p : ℝ) * Real.log (x : ℝ)) :=
            hswap.trans (Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hcount_lp p hp)) (by positivity))
      _ = (400 * (T : ℝ) / Real.log (x : ℝ)) *
              (∑ l ∈ Finset.Icc 1 lMax, (1 : ℝ) / l) * (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [Finset.sum_congr rfl h1_eq, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
      _ ≤ (400 * (T : ℝ) / Real.log (x : ℝ)) * (2 * Real.log (x : ℝ)) * (1 / (y : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hl_sum (by positivity)) hp_sum
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 800 * (T : ℝ) / (y : ℝ) := by field_simp [hlogx_pos.ne', show (y : ℝ) ≠ 0 by positivity]; ring
      _ ≤ (T : ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith [hy_big, Nat.cast_nonneg (α := ℝ) T])
  -- S3 ≤ 5 * T: trivial bound `∑_{x^{1/5} < p ≤ x} 1/p ≤ log 6 + o(1) ≤ 5/2`, times `|Ω| ≤ 2T`.
  have hS3 : (∑ m ∈ Ω, ∑ p ∈ P3.filter (fun p ↦ p ∣ m + m.totient), (1 : ℝ) / p) ≤ 5 * (T : ℝ) := by
    have h4T_le_x : 4 * T ≤ x := by
      have h4 : (4 : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 15) ≤ (x : ℝ) := by
        have hsp : (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have h2 : (4 : ℝ) ≤ (x : ℝ) ^ ((8 : ℝ) / 15) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
          linarith [Real.add_one_le_exp ((8 : ℝ) / 15 * Real.log (x : ℝ))]
        calc (4 : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 15)
            ≤ (x : ℝ) ^ ((8 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 15) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (x : ℝ) := by rw [mul_comm, hsp]
      exact_mod_cast (by linarith : (4 * T : ℝ) ≤ (x : ℝ))
    set q5 := ⌊(x : ℝ) ^ ((1 : ℝ) / 5)⌋₊
    have hq5_ge2 : 2 ≤ q5 := by
      have hx15 : (10 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith [Real.add_one_le_exp ((1 : ℝ) / 5 * Real.log (x : ℝ))]
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 5))
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (q5 : ℝ))
    have hq5_le_x : q5 ≤ x := by
      have h1' : (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (x : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x) : (1 : ℝ) ≤ (x : ℝ))
          (by norm_num : (1 : ℝ) / 5 ≤ 1)
        simpa using this
      exact_mod_cast (Nat.floor_le (by positivity)).trans h1'
    have hp3_sum : ∑ p ∈ P3, (1 : ℝ) / p ≤ 5 / 2 := by
      have hsub : P3 ⊆ Nat.primesLE x \ Nat.primesLE q5 := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Ioc.mp hpI with ⟨hlo, hhi⟩
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi.trans h4T_le_x, hpr⟩,
          fun h ↦ by have := Nat.le_of_mem_primesLE h; omega⟩
      have hdiff_eq : (∑ p ∈ Nat.primesLE x \ Nat.primesLE q5, (1 : ℝ) / p) =
          (∑ p ∈ Nat.primesLE x, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE q5, (1 : ℝ) / p := by
        linarith [Finset.sum_sdiff (f := fun p : ℕ ↦ (1 : ℝ) / p) (fun p hp ↦ Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_mem_primesLE hp).trans hq5_le_x, Nat.prime_of_mem_primesLE hp⟩)]
      have hmx := hB (x : ℝ) (by exact_mod_cast (by omega : 2 ≤ x))
      have hm5 := hB (q5 : ℝ) (by exact_mod_cast hq5_ge2)
      rw [Nat.floor_natCast] at hmx hm5
      have hlog5_lo : Real.log (x : ℝ) / 10 ≤ Real.log (q5 : ℝ) := by
        have hx15 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
          linarith [Real.add_one_le_exp ((1 : ℝ) / 5 * Real.log (x : ℝ))]
        have hq5_half : (x : ℝ) ^ ((1 : ℝ) / 5) / 2 ≤ (q5 : ℝ) := by
          have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 5)); linarith
        have hl := Real.log_le_log (by positivity) hq5_half
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hl
        linarith [Real.log_two_lt_d9]
      have herr_x : 12 / Real.log (x : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ hlogx_pos]; linarith
      have herr_5 : 12 / Real.log (q5 : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hll_le : Real.log (Real.log (x : ℝ)) - Real.log (Real.log (q5 : ℝ)) ≤ 2 := by
        have hq5_ge : (x : ℝ) ^ ((1 : ℝ) / 5) / 2 ≤ (q5 : ℝ) := by
          have hx15 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith only [hlogx_big, Real.add_one_le_exp ((1 : ℝ) / 5 * Real.log (x : ℝ))]
          have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 5)); linarith only [this, hx15]
        have hlogq5 : Real.log (x : ℝ) / 5 - 1 ≤ Real.log (q5 : ℝ) := by
          have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx_pos _) (by norm_num)) hq5_ge
          rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num), Real.log_rpow hx_pos] at hl
          linarith only [hl, Real.log_two_lt_d9]
        have hlogq5_pos : 0 < Real.log (q5 : ℝ) := by linarith only [hlog5_lo, hlogx_big]
        have hlog_div : Real.log (x : ℝ) / Real.log (q5 : ℝ) ≤ 6 := by
          rw [div_le_iff₀ hlogq5_pos]; linarith only [hlogq5, hlogx_big]
        have hl := Real.log_le_log (div_pos hlogx_pos hlogq5_pos) hlog_div
        rw [Real.log_div hlogx_pos.ne' hlogq5_pos.ne'] at hl
        have hlog6 : Real.log 6 ≤ 2 := by
          have h6 : (6 : ℝ) ≤ Real.exp 2 := by
            have he := Real.exp_one_gt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [he]
          have := Real.log_le_log (by norm_num) h6; rwa [Real.log_exp] at this
        linarith only [hl, hlog6]
      calc _ ≤ ∑ p ∈ Nat.primesLE x \ Nat.primesLE q5, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = _ := hdiff_eq
        _ ≤ 5 / 2 := by linarith only [(abs_le.mp hmx).2, (abs_le.mp hm5).1, hll_le, herr_x, herr_5]
    have hΩ_card : (Ω.card : ℝ) ≤ 2 * (T : ℝ) := by
      have : Ω.card ≤ T := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by
        rw [Nat.card_Ioc]; omega)
      exact_mod_cast (by omega : Ω.card ≤ 2 * T)
    calc _ ≤ ∑ _m ∈ Ω, ∑ p ∈ P3, (1 : ℝ) / p :=
          Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ _m ∈ Ω, (5 / 2 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hp3_sum
      _ = (Ω.card : ℝ) * (5 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (T : ℝ) := by linarith only [hΩ_card]
  -- Combine S1 + S2 + S3 ≤ 9 * T ≤ 10 * T and apply Markov!
  have hbad_sub : (Finset.Ioc T (2 * T)).filter (fun m ↦
      isGood52_1 x m ∧ isGood52_2 x m ∧
      ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧
      m / q < q ∧ ¬ isGood54 x m) = Ω.filter (fun m ↦ ¬ isGood54 x m) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4, h4⟩
      exact ⟨Finset.mem_filter.mpr ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4⟩, h4⟩
    · rintro ⟨hmΩ, h4⟩
      rcases Finset.mem_filter.mp hmΩ with ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4⟩
      exact ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4, h4⟩
  rw [hbad_sub]
  have hmark : ((Ω.filter (fun m ↦ ¬ isGood54 x m)).card : ℝ) * (C0 : ℝ) ≤
      ∑ m ∈ Ω, ∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p := by
    calc _ = ∑ _m ∈ Ω.filter (fun m ↦ ¬ isGood54 x m), (C0 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Ω.filter (fun m ↦ ¬ isGood54 x m),
            ∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p :=
          Finset.sum_le_sum fun m hm ↦ by
            have := (Finset.mem_filter.mp hm).2; dsimp [isGood54] at this; linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
  have htot : (∑ m ∈ Ω, ∑ p ∈ (m + m.totient).primeFactors, (1 : ℝ) / p) ≤ 10 * (T : ℝ) := by
    have hsum := Finset.sum_le_sum hS_split
    simp only [Finset.sum_add_distrib] at hsum
    linarith only [hsum, hS1, hS2, hS3]
  exact (le_div_iff₀ (show (0 : ℝ) < C0 by dsimp [C0]; norm_num)).mpr (by linarith only [hmark, htot])

/-! ### 4. Unique factorization of `goodM`/`goodA` and lower bound `|goodA x| ≫ x` -/

/-- For `x ≥ 2^120`, `(k, r, q) ↦ k * r * q` is injective on `kRange x ×ˢ rRange x ×ˢ qRange x`. -/
theorem krq_injOn {x : ℕ} (hx : 2 ^ 120 ≤ x) :
    Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2)
      ((kRange x ×ˢ rRange x ×ˢ qRange x) : Set (ℕ × ℕ × ℕ)) := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by positivity)
  have hx120 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 120) := by
    have : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 120)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((120 : ℕ) : ℝ) * (1 / 120) = 1 by norm_num, Real.rpow_one] at h
  have hqr_gt : ∀ k ∈ kRange x, ∀ r ∈ rRange x, ∀ q ∈ qRange x, k * r < q := by
    intro k hk r hr q hq
    have hk_le : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hr_le : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans
        (Nat.floor_le (by positivity))
    have hq_gt : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
      Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hmul : (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) = (x : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hlt : (x : ℝ) ^ ((1 : ℝ) / 10) < (x : ℝ) ^ ((7 : ℝ) / 20) :=
      Real.rpow_lt_rpow_of_exponent_lt (by
        have h2x : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ 2 ^ 120) hx)
        linarith) (by norm_num)
    exact_mod_cast (show (k : ℝ) * (r : ℝ) < (q : ℝ) from
      calc (k : ℝ) * (r : ℝ)
          ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul hk_le hr_le (Nat.cast_nonneg r) (by positivity)
        _ = (x : ℝ) ^ ((1 : ℝ) / 10) := hmul
        _ < (x : ℝ) ^ ((7 : ℝ) / 20) := hlt
        _ < (q : ℝ) := hq_gt)
  have hkr_gt : ∀ k ∈ kRange x, ∀ r ∈ rRange x, k < r := by
    intro k hk r hr
    have hk_le : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hr_gt : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
      Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
    have hlt : (x : ℝ) ^ ((1 : ℝ) / 60) < (x : ℝ) ^ ((1 : ℝ) / 15) :=
      Real.rpow_lt_rpow_of_exponent_lt (by
        have h2x : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ 2 ^ 120) hx)
        linarith) (by norm_num)
    exact_mod_cast (hk_le.trans_lt (hlt.trans hr_gt))
  intro ⟨k₁, r₁, q₁⟩ h₁ ⟨k₂, r₂, q₂⟩ h₂ heq
  rcases Set.mem_prod.mp h₁ with ⟨hk₁, hrq₁⟩
  rcases Set.mem_prod.mp hrq₁ with ⟨hr₁, hq₁⟩
  rcases Set.mem_prod.mp h₂ with ⟨hk₂, hrq₂⟩
  rcases Set.mem_prod.mp hrq₂ with ⟨hr₂, hq₂⟩
  simp only [Finset.mem_coe] at hk₁ hr₁ hq₁ hk₂ hr₂ hq₂
  have hq₁_pr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
  have hq₂_pr : q₂.Prime := (Finset.mem_filter.mp hq₂).2
  have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁).2
  have hr₂_pr : r₂.Prime := (Finset.mem_filter.mp hr₂).2
  have hq_eq : q₁ = q₂ := by
    have hd : q₁ ∣ k₂ * r₂ * q₂ := ⟨k₁ * r₁, by linarith⟩
    rcases hq₁_pr.dvd_mul.mp hd with hkr | hq₂d
    · have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (by
        have := (Finset.mem_Ioc.mp hk₂).1; omega)) hr₂_pr.pos) hkr
      have := hqr_gt k₂ hk₂ r₂ hr₂ q₁ hq₁
      -- Wait: q₁ > k₂ * r₂ directly!
      have hk₂_le : (k₂ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk₂).2).trans (Nat.floor_le (by positivity))
      have hr₂_le : (r₂ : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).2).trans
          (Nat.floor_le (by positivity))
      have := hqr_gt k₂ hk₂ r₂ hr₂ q₁ hq₁
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hq₁_pr hq₂_pr).mp hq₂d
  subst hq_eq
  have hkr_eq : k₁ * r₁ = k₂ * r₂ := Nat.eq_of_mul_eq_mul_right hq₁_pr.pos heq
  have hr_eq : r₁ = r₂ := by
    have hd : r₁ ∣ k₂ * r₂ := ⟨k₁, by linarith⟩
    rcases hr₁_pr.dvd_mul.mp hd with hk₂d | hr₂d
    · have hle := Nat.le_of_dvd (by have := (Finset.mem_Ioc.mp hk₂).1; omega) hk₂d
      have := hkr_gt k₂ hk₂ r₁ hr₁
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hr₁_pr hr₂_pr).mp hr₂d
  subst hr_eq
  have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hr₁_pr.pos hkr_eq
  subst hk_eq; rfl

/-- For `x ≥ 2^120`, every `n ∈ goodA x` determines `(m, p)` uniquely, and `goodA x ⊆ Icc 1 x`. -/
theorem goodA_mp_inj {x m₁ m₂ p₁ p₂ : ℕ} (hx : 2 ^ 120 ≤ x)
    (hm₁ : m₁ ∈ goodM x) (hm₂ : m₂ ∈ goodM x)
    (hp₁ : p₁ ∈ (Finset.Ioc (x / (2 * m₁)) (x / m₁)).filter Nat.Prime)
    (hp₂ : p₂ ∈ (Finset.Ioc (x / (2 * m₂)) (x / m₂)).filter Nat.Prime)
    (heq : m₁ * p₁ = m₂ * p₂) : m₁ = m₂ ∧ p₁ = p₂ := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by positivity)
  have hm_lt_p : ∀ m ∈ goodM x, ∀ p ∈ (Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime,
      ∀ m' ∈ goodM x, m' < p := by
    intro m hm p hp m' hm'
    have hm_le : (m : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (by
        classical exact (Finset.mem_filter.mp hm).1)).2).trans (Nat.floor_le (by positivity))
    have hm'_le : (m' : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (by
        classical exact (Finset.mem_filter.mp hm').1)).2).trans (Nat.floor_le (by positivity))
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (by
      classical exact (Finset.mem_filter.mp hm).1)).1
    have hp_gt : x / (2 * m) < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hdiv_ge : (x : ℝ) / (2 * (m : ℝ)) - 1 < ((x / (2 * m) : ℕ) : ℝ) := by
      have h := Nat.lt_mul_div_succ x (by omega : 0 < 2 * m)
      have h' : (x : ℝ) < (2 * (m : ℝ)) * (((x / (2 * m) : ℕ) : ℝ) + 1) := by exact_mod_cast h
      have hpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      linarith [(div_lt_iff₀ hpos).mpr (by linarith : (x : ℝ) < (((x / (2 * m) : ℕ) : ℝ) + 1) * (2 * (m : ℝ)))]
    have hx_split : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((8 : ℝ) / 15) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hx_gap : (4 : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 15) ≤ (x : ℝ) ^ ((8 : ℝ) / 15) := by
      have : (x : ℝ) ^ ((8 : ℝ) / 15) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [this]
      have h4 : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
        have : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
        have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 15)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((120 : ℕ) : ℝ) * (1 / 15) = 8 by norm_num] at h
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
        linarith
      nlinarith [Real.rpow_pos_of_pos hx_pos ((7 : ℝ) / 15)]
    have hlow : (x : ℝ) ^ ((7 : ℝ) / 15) + 1 ≤ (x : ℝ) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (x : ℝ) ^ ((7 : ℝ) / 15) ≥ 2 := by
        have : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
        have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 7 / 15)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((120 : ℕ) : ℝ) * (7 / 15) = 56 by norm_num] at h
        linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (56 : ℝ) by norm_num]
      nlinarith [hm_le, hx_split, hx_gap]
    exact_mod_cast (by
      have hp_r : ((x / (2 * m) : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp_gt
      linarith : (m' : ℝ) < (p : ℝ))
  have hp₁_pr : p₁.Prime := (Finset.mem_filter.mp hp₁).2
  have hp₂_pr : p₂.Prime := (Finset.mem_filter.mp hp₂).2
  have hp_eq : p₁ = p₂ := by
    have hd : p₁ ∣ m₂ * p₂ := ⟨m₁, by linarith⟩
    rcases hp₁_pr.dvd_mul.mp hd with hm₂d | hp₂d
    · have hm₂_pos : 0 < m₂ := (Finset.mem_Icc.mp (by
        classical exact (Finset.mem_filter.mp hm₂).1)).1
      have hle := Nat.le_of_dvd hm₂_pos hm₂d
      have := hm_lt_p m₁ hm₁ p₁ hp₁ m₂ hm₂
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hp₁_pr hp₂_pr).mp hp₂d
  subst hp_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hp₁_pr.pos heq, rfl⟩

theorem goodA_subset_Icc (x : ℕ) : goodA x ⊆ Finset.Icc 1 x := by
  intro n hn
  obtain ⟨m, hm, hn'⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn'
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (by classical exact (Finset.mem_filter.mp hm).1)).1
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_le : p ≤ x / m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm_pos hp_pr.pos,
    (Nat.mul_le_mul_left m hp_le).trans (Nat.mul_div_le x m)⟩

/-- Helper: sum of `1 / m` over a range `(A, B]` failing a property with dyadic bad count `≤ ε * T`. -/
private lemma sum_inv_Ioc_dyadic_le {A B : ℕ} {P : ℕ → Prop} [DecidablePred P] {ε : ℝ}
    (hA : 1 ≤ A) (hAB_le : A ≤ B) (hε : 0 ≤ ε)
    (hbad : ∀ T : ℕ, A ≤ T → T ≤ B →
      (((Finset.Ioc T (2 * T)).filter P).card : ℝ) ≤ ε * (T : ℝ)) :
    (∑ m ∈ (Finset.Ioc A B).filter P, (1 : ℝ) / m) ≤
      ε * (1 + Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
    have hlog_nn : 0 ≤ Real.log ((B : ℝ) / (A : ℝ)) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hA)).mpr (Nat.cast_le.mpr hAB_le))
    exact mul_nonneg hε (by linarith [div_nonneg hlog_nn (Real.log_pos one_lt_two).le])
  · push Not at hAB
    have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let J := ⌊Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2⌋₊ + 1
    have hcov : (Finset.Ioc A B).filter P ⊆
        (Finset.range J).biUnion fun j ↦ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hPm⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hAm, hmB⟩
      let j := Nat.log 2 ((m - 1) / A)
      have hq1 : 1 ≤ (m - 1) / A := Nat.div_pos (by omega) hA
      have hlo : A * 2 ^ j < m := by
        have h1 : A * 2 ^ j ≤ A * ((m - 1) / A) :=
          Nat.mul_le_mul_left A (Nat.pow_log_le_self 2 (by omega : (m - 1) / A ≠ 0))
        have h2 := Nat.mul_div_le (m - 1) A; omega
      have hhi : m ≤ A * 2 ^ (j + 1) := by
        have h1 := Nat.lt_mul_div_succ (m - 1) hA
        have h2 : A * ((m - 1) / A + 1) ≤ A * 2 ^ (j + 1) :=
          Nat.mul_le_mul_left A
            (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((m - 1) / A)))
        calc m = (m - 1) + 1 := by omega
          _ ≤ A * ((m - 1) / A + 1) := h1
          _ ≤ A * 2 ^ (j + 1) := h2
      have hj_lt : j < J := by
        have h2j : (2 : ℝ) ^ j ≤ (B : ℝ) / (A : ℝ) := by
          rw [le_div_iff₀ hA_pos]; exact_mod_cast (by linarith [hlo.le.trans hmB] : 2 ^ j * A ≤ B)
        have hl := Real.log_le_log (by positivity) h2j
        rw [Real.log_pow] at hl
        have := Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr hl)
        dsimp [J]; omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hPm⟩⟩
    have hpiece : ∀ j ∈ Finset.range J,
        (∑ m ∈ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P, (1 : ℝ) / m) ≤ ε := by
      intro j hj
      let T := A * 2 ^ j
      have hT_lo : A ≤ T := Nat.le_mul_of_pos_right A (by positivity)
      have hT_hi : T ≤ B := by
        have hj_fl : j ≤ ⌊Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2⌋₊ := by
          have := Finset.mem_range.mp hj; dsimp [J] at this; omega
        have hdiv_nn : (0 : ℝ) ≤ Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg ((one_le_div hA_pos).mpr (Nat.cast_le.mpr hAB.le))) hlog2_pos.le
        have hl := (le_div_iff₀ hlog2_pos).mp ((Nat.cast_le.mpr hj_fl).trans (Nat.floor_le hdiv_nn))
        rw [← Real.log_pow] at hl
        have hexp := Real.exp_le_exp.mpr hl
        rw [Real.exp_log (by positivity), Real.exp_log (div_pos hB_pos hA_pos)] at hexp
        have : (T : ℝ) ≤ (B : ℝ) := by
          dsimp [T]; push_cast; linarith [(le_div_iff₀ hA_pos).mp hexp]
        exact_mod_cast this
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.mul_pos hA (by positivity))
      have h2T : A * 2 ^ (j + 1) = 2 * T := by dsimp [T]; ring
      rw [h2T]
      calc _ ≤ ∑ _m ∈ (Finset.Ioc T (2 * T)).filter P, (1 : ℝ) / (T : ℝ) :=
              Finset.sum_le_sum fun m hm ↦
                one_div_le_one_div_of_le hT_pos (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1.le)
        _ = (((Finset.Ioc T (2 * T)).filter P).card : ℝ) * (1 / (T : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (ε * (T : ℝ)) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_right (hbad T hT_lo hT_hi) (by positivity)
        _ = ε := by field_simp [hT_pos.ne']
    have hsum_bi : ∀ s : Finset ℕ, (∑ m ∈ s.biUnion (fun j ↦ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P),
        (1 : ℝ) / m) ≤ ∑ j ∈ s, ∑ m ∈ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P, (1 : ℝ) / m := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := (Finset.Ioc (A * 2 ^ a) (A * 2 ^ (a + 1))).filter P)
          (s₂ := u.biUnion (fun j ↦ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P))
          (f := fun m : ℕ ↦ (1 : ℝ) / m)
        have hi : 0 ≤ ∑ m ∈ ((Finset.Ioc (A * 2 ^ a) (A * 2 ^ (a + 1))).filter P) ∩
            (u.biUnion (fun j ↦ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P)), (1 : ℝ) / m :=
          Finset.sum_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
        linarith
    have hJ : (J : ℝ) ≤ 1 + Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2 := by
      have hf := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hA_pos).mpr (Nat.cast_le.mpr hAB.le))) hlog2_pos.le)
      dsimp [J]; push_cast; linarith
    calc (∑ m ∈ (Finset.Ioc A B).filter P, (1 : ℝ) / m)
        ≤ ∑ m ∈ (Finset.range J).biUnion (fun j ↦ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P), (1 : ℝ) / m :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ j ∈ Finset.range J, ∑ m ∈ (Finset.Ioc (A * 2 ^ j) (A * 2 ^ (j + 1))).filter P, (1 : ℝ) / m := hsum_bi _
      _ ≤ ∑ _j ∈ Finset.range J, ε := Finset.sum_le_sum hpiece
      _ = (J : ℝ) * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε * (1 + Real.log ((B : ℝ) / (A : ℝ)) / Real.log 2) := by
          nlinarith

/-- Step 1 helper for `exists_goodM_inv_sum_ge`:
`∑_{k ∈ kRange x, isGood52_1 ∧ isGood52_3} 1 / k ≥ log x / 150`. -/
private lemma exists_kRange_good_inv_sum_ge :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      Real.log (x : ℝ) / 150 ≤
        ∑ k ∈ (kRange x).filter (fun k ↦ isGood52_1 x k ∧ isGood52_3 x k), (1 : ℝ) / k := by
  classical
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  obtain ⟨X521, h521⟩ := exists_bad52_1_card_le
  obtain ⟨X523, h523⟩ := exists_bad52_3_card_le
  let L0 : ℝ := 10 ^ 13
  let X₀ : ℕ := max (max Xy (max X521 X523)) (max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp L0))⌉₊)
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hxy : Xy ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx521 : X521 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx523 : X523 ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx120 : 2 ^ 120 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hbig : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hx))
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hbig
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2 ^ 120) hx120)
  have hlogx_ge : Real.exp (Real.exp L0) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
  have hlog2_ge : Real.exp L0 ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge; rwa [Real.log_exp] at this
  have hlog3_ge : L0 ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos _) hlog2_ge; rwa [Real.log_exp] at this
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hlog2_ge
  have hv_pos : 0 < v := by dsimp [L0] at hlog3_ge; linarith
  have hlogx_big : (10000 : ℝ) ≤ Real.log (x : ℝ) := by
    have := Real.add_one_le_exp L0; have := Real.add_one_le_exp (Real.exp L0)
    dsimp [L0] at *; linarith
  set a := ⌊(x : ℝ) ^ ((1 : ℝ) / 120)⌋₊
  set b := ⌊(x : ℝ) ^ ((1 : ℝ) / 60)⌋₊
  have hx120_2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 120) := by
    have : (2 : ℝ) ^ (120 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx120
    have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 120)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((120 : ℕ) : ℝ) * (1 / 120) = 1 by norm_num, Real.rpow_one] at h
  have ha1 : 1 ≤ a := by
    have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 120))
    exact_mod_cast (by linarith only [this, hx120_2] : (1 : ℝ) ≤ (a : ℝ))
  have hab : a ≤ b :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num))
  have hk_tot : Real.log (x : ℝ) / 130 ≤ ∑ k ∈ kRange x, (1 : ℝ) / k := by
    have hdiff : ∑ k ∈ kRange x, (1 : ℝ) / k =
        (∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / k) - ∑ k ∈ Finset.Icc 1 a, (1 : ℝ) / k := by
      have hsp : Finset.Icc 1 b = Finset.Icc 1 a ∪ kRange x := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, kRange, Finset.mem_Ioc]; omega
      have hdj : Disjoint (Finset.Icc 1 a) (kRange x) := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hsp, Finset.sum_union hdj]; ring
    rw [hdiff]
    have h1 := log_succ_le_sum_Icc_inv b
    have h2 := sum_Icc_inv_le_one_add_log ha1
    have hlogb : Real.log (x : ℝ) / 60 ≤ Real.log ((b + 1 : ℕ) : ℝ) := by
      have hlt := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (Nat.lt_floor_add_one ((x : ℝ) ^ ((1 : ℝ) / 60))).le
      rw [Real.log_rpow hx_pos, show (1 : ℝ) / 60 * Real.log (x : ℝ) = Real.log (x : ℝ) / 60 by ring] at hlt
      have hbeq : (⌊(x : ℝ) ^ ((1 : ℝ) / 60)⌋₊ : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) := by push_cast; rfl
      rwa [hbeq] at hlt
    have hloga : Real.log (a : ℝ) ≤ Real.log (x : ℝ) / 120 := by
      have hlt := Real.log_le_log (Nat.cast_pos.mpr ha1) (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le)
      rwa [Real.log_rpow hx_pos, show (1 : ℝ) / 120 * Real.log (x : ℝ) = Real.log (x : ℝ) / 120 by ring] at hlt
    linarith only [h1, h2, hlogb, hloga, hlogx_big]
  have hlog_ba : 1 + Real.log ((b : ℝ) / (a : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 30 := by
    have ha_ge : (x : ℝ) ^ ((1 : ℝ) / 120) / 2 ≤ (a : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 120)); linarith only [this, hx120_2]
    have hba : (b : ℝ) / (a : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 120) := by
      have hb_le : (b : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) := Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le
      have hsp : (x : ℝ) ^ ((1 : ℝ) / 60) = (x : ℝ) ^ ((1 : ℝ) / 120) * (x : ℝ) ^ ((1 : ℝ) / 120) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [div_le_iff₀ (Nat.cast_pos.mpr ha1)]
      nlinarith only [ha_ge, hb_le, hsp, Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 120)]
    have hpos_ba : 0 < (b : ℝ) / (a : ℝ) := div_pos (Nat.cast_pos.mpr (ha1.trans hab)) (Nat.cast_pos.mpr ha1)
    have hl := Real.log_le_log hpos_ba hba
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at hl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_ge' : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : Real.log ((b : ℝ) / (a : ℝ)) / Real.log 2 ≤ (Real.log 2 + Real.log (x : ℝ) / 120) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith only [hl]) hlog2_pos.le
    rw [add_div, div_self hlog2_pos.ne'] at hdiv
    have hfrac : Real.log (x : ℝ) / 120 / Real.log 2 ≤ Real.log (x : ℝ) / 60 := by
      rw [div_div, div_le_div_iff₀ (mul_pos (by norm_num) hlog2_pos) (by norm_num)]
      nlinarith only [hlog2_ge', hlogx_pos]
    linarith only [hdiv, hfrac, hlogx_big]
  have hlog_ba_nn : 0 ≤ 1 + Real.log ((b : ℝ) / (a : ℝ)) / Real.log 2 := by
    have hpos : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
      Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha1)).mpr (Nat.cast_le.mpr hab))
    exact add_nonneg zero_le_one (div_nonneg hpos (Real.log_pos one_lt_two).le)
  have hbad_k1 : (∑ k ∈ (kRange x).filter (fun k ↦ ¬ isGood52_1 x k), (1 : ℝ) / k) ≤
      Real.log (x : ℝ) / 2000 := by
    refine (sum_inv_Ioc_dyadic_le (P := fun k ↦ ¬ isGood52_1 x k) (ε := 38 / u) ha1 hab
      (div_nonneg (by norm_num) hu_pos.le) ?_).trans ?_
    · intro T hT_lo _
      have ha_ge : (x : ℝ) ^ ((1 : ℝ) / 120) / 2 ≤ (a : ℝ) := by
        have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 120)); linarith only [this, hx120_2]
      have hT_ge : (x : ℝ) ^ ((1 : ℝ) / 120) / 4 ≤ (T : ℝ) := by
        have : (a : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT_lo
        linarith only [ha_ge, hx120_2, this]
      have hsub : (Finset.Ioc T (2 * T)).filter (fun k ↦ ¬ isGood52_1 x k) ⊆
          (Finset.Icc 1 (2 * T)).filter (fun k ↦ ¬ isGood52_1 x k) := fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkI, hP⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hkI).1; omega,
          (Finset.mem_Ioc.mp hkI).2⟩, hP⟩
      have hrem_le : u * (x : ℝ) ^ ((1 : ℝ) / 500) ≤ 2 * (T : ℝ) / u := by
        have h1' : u ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 500) := by
          have hvu : v ≤ u := by linarith only [Real.log_le_sub_one_of_pos hu_pos]
          have hulx : u ≤ Real.log (x : ℝ) / 1000 := by
            have h := pow_le_pow_left₀ (by linarith only [hu_pos])
              (by linarith only [Real.add_one_le_exp (u / 2)] : 1 + u / 2 ≤ Real.exp (u / 2)) 2
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring, Real.exp_log hlogx_pos] at h
            have hu1000 : (10000 : ℝ) ≤ u := by
              have := Real.add_one_le_exp L0; dsimp [L0] at hlog2_ge; linarith only [this, hlog2_ge]
            nlinarith only [h, hu1000]
          have hl : 2 * v ≤ Real.log (x : ℝ) / 500 := by linarith only [hvu, hulx]
          calc u ^ 2 = (Real.exp v) ^ 2 := by rw [Real.exp_log hu_pos]
            _ = Real.exp (2 * v) := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (Real.log (x : ℝ) / 500) := Real.exp_le_exp.mpr hl
            _ = (x : ℝ) ^ ((1 : ℝ) / 500) := by rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
        have hgap : u ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 500) ≤ (x : ℝ) ^ ((1 : ℝ) / 120) / 2 := by
          have hsp : (x : ℝ) ^ ((1 : ℝ) / 120) = (x : ℝ) ^ ((1 : ℝ) / 250) * (x : ℝ) ^ ((13 : ℝ) / 3000) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          have h2 : (2 : ℝ) ≤ (x : ℝ) ^ ((13 : ℝ) / 3000) := by
            rw [Real.rpow_def_of_pos hx_pos, mul_comm]
            linarith only [hlogx_big, Real.add_one_le_exp ((13 : ℝ) / 3000 * Real.log (x : ℝ))]
          calc u ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 500)
              ≤ (x : ℝ) ^ ((1 : ℝ) / 500) * (x : ℝ) ^ ((1 : ℝ) / 500) :=
                mul_le_mul_of_nonneg_right h1' (Real.rpow_pos_of_pos hx_pos _).le
            _ = (x : ℝ) ^ ((1 : ℝ) / 250) := by rw [← Real.rpow_add hx_pos]; norm_num
            _ ≤ (x : ℝ) ^ ((1 : ℝ) / 120) / 2 := by
                rw [hsp]; nlinarith only [h2, Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 250)]
        rw [le_div_iff₀ hu_pos]; nlinarith only [hgap, hT_ge]
      calc (((Finset.Ioc T (2 * T)).filter (fun k ↦ ¬ isGood52_1 x k)).card : ℝ)
          ≤ (((Finset.Icc 1 (2 * T)).filter (fun k ↦ ¬ isGood52_1 x k)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ 18 * ((2 * T : ℕ) : ℝ) / u + u * (x : ℝ) ^ ((1 : ℝ) / 500) := h521 x (2 * T) hx521
        _ = 36 * (T : ℝ) / u + u * (x : ℝ) ^ ((1 : ℝ) / 500) := by push_cast; ring
        _ ≤ 36 * (T : ℝ) / u + 2 * (T : ℝ) / u := add_le_add le_rfl hrem_le
        _ = (38 / u) * (T : ℝ) := by ring
    · have hu_rat : 38 / u ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hu_pos (by norm_num)]
        have := Real.add_one_le_exp L0; dsimp [L0] at hlog2_ge; linarith only [this, hlog2_ge]
      calc (38 / u) * (1 + Real.log ((b : ℝ) / (a : ℝ)) / Real.log 2)
          ≤ (1 / 1000) * (Real.log (x : ℝ) / 30) := mul_le_mul hu_rat hlog_ba hlog_ba_nn (by norm_num)
        _ ≤ Real.log (x : ℝ) / 2000 := by linarith only [hlogx_pos]
  have hbad_k3 : (∑ k ∈ (kRange x).filter (fun k ↦ ¬ isGood52_3 x k), (1 : ℝ) / k) ≤
      Real.log (x : ℝ) / 2000 := by
    obtain ⟨hy16, _, _, hy_lo⟩ := hyb x hxy
    have hly_pos : 0 < Real.log (yFn x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yFn x))
    refine (sum_inv_Ioc_dyadic_le (P := fun k ↦ ¬ isGood52_3 x k)
      (ε := 28 / Real.log (yFn x : ℝ)) ha1 hab (div_nonneg (by norm_num) hly_pos.le) ?_).trans ?_
    · intro T _ _
      have hsub : (Finset.Ioc T (2 * T)).filter (fun k ↦ ¬ isGood52_3 x k) ⊆
          (Finset.Icc 1 (2 * T)).filter (fun k ↦ ¬ isGood52_3 x k) := fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkI, hP⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hkI).1; omega,
          (Finset.mem_Ioc.mp hkI).2⟩, hP⟩
      calc (((Finset.Ioc T (2 * T)).filter (fun k ↦ ¬ isGood52_3 x k)).card : ℝ)
          ≤ (((Finset.Icc 1 (2 * T)).filter (fun k ↦ ¬ isGood52_3 x k)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ 14 * ((2 * T : ℕ) : ℝ) / Real.log (yFn x : ℝ) := h523 x (2 * T) hx523
        _ = (28 / Real.log (yFn x : ℝ)) * (T : ℝ) := by push_cast; ring
    · have hv13 : (10 ^ 13 : ℝ) ≤ v := hlog3_ge
      have he1 : Real.exp 30000 ≤ Real.exp (v / 2) := Real.exp_le_exp.mpr (by linarith only [hv13])
      have he2 : 200 * v ≤ Real.exp (v / 2) := by
        have h := pow_le_pow_left₀ (by linarith only [hv_pos])
          (by linarith only [Real.add_one_le_exp (v / 4)] : 1 + v / 4 ≤ Real.exp (v / 4)) 2
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (v / 4) = v / 2 by ring] at h
        have hsq : 200 * v ≤ (1 + v / 4) ^ 2 := by nlinarith only [hv13]
        linarith only [h, hsq]
      have hmul : (200 * v) * Real.exp 30000 ≤ u := by
        calc (200 * v) * Real.exp 30000
            ≤ Real.exp (v / 2) * Real.exp (v / 2) := mul_le_mul he2 he1 (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp v := by rw [← Real.exp_add]; congr 1; ring
          _ = u := Real.exp_log hu_pos
      have hy_ge : Real.exp 30000 ≤ (yFn x : ℝ) :=
        ((le_div_iff₀ (by linarith only [hv_pos] : (0 : ℝ) < 200 * v)).mpr (by linarith only [hmul])).trans hy_lo
      have hlogy_big : (30000 : ℝ) ≤ Real.log (yFn x : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hy_ge; rwa [Real.log_exp] at this
      have hrat2 : 28 / Real.log (yFn x : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hly_pos (by norm_num)]; linarith only [hlogy_big]
      calc (28 / Real.log (yFn x : ℝ)) * (1 + Real.log ((b : ℝ) / (a : ℝ)) / Real.log 2)
          ≤ (1 / 1000) * (Real.log (x : ℝ) / 30) := mul_le_mul hrat2 hlog_ba hlog_ba_nn (by norm_num)
        _ ≤ Real.log (x : ℝ) / 2000 := by linarith only [hlogx_pos]
  have hsub : kRange x ⊆
      (kRange x).filter (fun k ↦ isGood52_1 x k ∧ isGood52_3 x k) ∪
      ((kRange x).filter (fun k ↦ ¬ isGood52_1 x k) ∪
        (kRange x).filter (fun k ↦ ¬ isGood52_3 x k)) := fun k hk ↦ by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : isGood52_1 x k
    · by_cases h3 : isGood52_3 x k
      · exact Or.inl ⟨hk, h1, h3⟩
      · exact Or.inr (Or.inr ⟨hk, h3⟩)
    · exact Or.inr (Or.inl ⟨hk, h1⟩)
  have hu_pair : ∀ (s t : Finset ℕ),
      (∑ k ∈ s ∪ t, (1 : ℝ) / k) ≤ (∑ k ∈ s, (1 : ℝ) / k) + ∑ k ∈ t, (1 : ℝ) / k := fun s t ↦ by
    have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun k : ℕ ↦ (1 : ℝ) / k)
    have hi : 0 ≤ ∑ k ∈ s ∩ t, (1 : ℝ) / k :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
    linarith only [h, hi]
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ (1 : ℝ) / k) hsub
    (fun _ _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hle2 := hu_pair ((kRange x).filter (fun k ↦ isGood52_1 x k ∧ isGood52_3 x k))
    ((kRange x).filter (fun k ↦ ¬ isGood52_1 x k) ∪ (kRange x).filter (fun k ↦ ¬ isGood52_3 x k))
  have hle3 := hu_pair ((kRange x).filter (fun k ↦ ¬ isGood52_1 x k))
    ((kRange x).filter (fun k ↦ ¬ isGood52_3 x k))
  linarith only [hk_tot, hbad_k1, hbad_k3, hle1, hle2, hle3, hlogx_pos]

/-- Step 2 helper for `exists_goodM_inv_sum_ge`:
`∑_{r ∈ rRange x} 1 / r ≥ 1 / 6` and `∑_{q ∈ qRange x} 1 / q ≥ 1 / 25`. -/
private lemma exists_rRange_qRange_inv_sum_ge :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (1 : ℝ) / 6 ≤ ∑ r ∈ rRange x, (1 : ℝ) / r ∧
      (1 : ℝ) / 25 ≤ ∑ q ∈ qRange x, (1 : ℝ) / q := by
  obtain ⟨B, hB⟩ := exists_mertens_sum_inv_primes
  let L0 : ℝ := 10 ^ 13
  let X₀ : ℕ := max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp L0))⌉₊
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hx120 : 2 ^ 120 ≤ x := (le_max_left _ _).trans hx
  have hbig : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hx))
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hbig
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2 ^ 120) hx120)
  have hlogx_ge : Real.exp (Real.exp L0) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
  have hlogx_big : (100000 : ℝ) ≤ Real.log (x : ℝ) := by
    have h1 := Real.add_one_le_exp L0; have h2 := Real.add_one_le_exp (Real.exp L0)
    have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
    linarith only [h1, h2, hL, hlogx_ge]
  constructor
  · set r₁ := ⌊(x : ℝ) ^ ((1 : ℝ) / 15)⌋₊
    set r₂ := ⌊(x : ℝ) ^ ((1 : ℝ) / 12)⌋₊
    have hx15 : (10 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith only [hlogx_big, Real.add_one_le_exp ((1 : ℝ) / 15 * Real.log (x : ℝ))]
    have hr1_ge : (x : ℝ) ^ ((1 : ℝ) / 15) / 2 ≤ (r₁ : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 15)); linarith only [this, hx15]
    have hr1_2 : 2 ≤ r₁ := by exact_mod_cast (by linarith only [hr1_ge, hx15] : (2 : ℝ) ≤ (r₁ : ℝ))
    have hr12 : r₁ ≤ r₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num))
    have hdiff : ∑ r ∈ rRange x, (1 : ℝ) / r =
        (∑ p ∈ Nat.primesLE r₂, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE r₁, (1 : ℝ) / p := by
      have hsp : Nat.primesLE r₂ = Nat.primesLE r₁ ∪ rRange x := by
        ext p; simp only [Nat.mem_primesLE, Finset.mem_union, rRange, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hle, hp⟩; by_cases h : p ≤ r₁
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
        · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> exact ⟨by omega, hp⟩
      have hdj : Disjoint (Nat.primesLE r₁) (rRange x) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := Nat.le_of_mem_primesLE h1
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [hsp, Finset.sum_union hdj]; ring
    have hm1 := hB (r₁ : ℝ) (by exact_mod_cast hr1_2)
    have hm2 := hB (r₂ : ℝ) (by exact_mod_cast (hr1_2.trans hr12))
    rw [Nat.floor_natCast] at hm1 hm2
    have hlr1_hi : Real.log (r₁ : ℝ) ≤ Real.log (x : ℝ) / 15 := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < r₁)) (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le)
      rwa [Real.log_rpow hx_pos, show (1 : ℝ) / 15 * Real.log (x : ℝ) = Real.log (x : ℝ) / 15 by ring] at this
    have hlr1_lo : Real.log (x : ℝ) / 30 ≤ Real.log (r₁ : ℝ) := by
      have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx_pos _) (by norm_num)) hr1_ge
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num), Real.log_rpow hx_pos] at hl
      linarith only [hl, hlogx_big, Real.log_two_lt_d9]
    have hlr2_lo : Real.log (x : ℝ) / 12 - 1 ≤ Real.log (r₂ : ℝ) := by
      have hx12 : (10 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith only [hlogx_big, Real.add_one_le_exp ((1 : ℝ) / 12 * Real.log (x : ℝ))]
      have hr2_ge : (x : ℝ) ^ ((1 : ℝ) / 12) / 2 ≤ (r₂ : ℝ) := by
        have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((1 : ℝ) / 12)); linarith only [this, hx12]
      have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx_pos _) (by norm_num)) hr2_ge
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num), Real.log_rpow hx_pos] at hl
      linarith only [hl, Real.log_two_lt_d9]
    have hlr1_pos : 0 < Real.log (r₁ : ℝ) := by linarith only [hlr1_lo, hlogx_big]
    have hlr2_pos : 0 < Real.log (r₂ : ℝ) := by linarith only [hlr2_lo, hlogx_big]
    have hll : (1 : ℝ) / 5 - 1 / 100 ≤ Real.log (Real.log (r₂ : ℝ)) - Real.log (Real.log (r₁ : ℝ)) := by
      have hlog54 : (1 : ℝ) / 5 ≤ Real.log ((5 : ℝ) / 4) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
        rw [show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) by rw [← Real.log_inv]; norm_num] at h
        linarith only [h]
      have h99 : Real.log ((5 : ℝ) / 4 * (199 / 200)) ≤
          Real.log (Real.log (r₂ : ℝ)) - Real.log (Real.log (r₁ : ℝ)) := by
        rw [← Real.log_div hlr2_pos.ne' hlr1_pos.ne']
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hlr1_pos).mpr (by linarith only [hlr1_hi, hlr2_lo, hlogx_big]))
      rw [Real.log_mul (by norm_num) (by norm_num)] at h99
      have hl199 : -(1 : ℝ) / 100 ≤ Real.log (199 / 200 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 199)
        rw [show Real.log (200 / 199 : ℝ) = -Real.log (199 / 200 : ℝ) by rw [← Real.log_inv]; norm_num] at h
        linarith only [h]
      linarith only [hlog54, h99, hl199]
    have herr1 : 12 / Real.log (r₁ : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hlr1_pos]; linarith only [hlr1_lo, hlogx_big]
    have herr2 : 12 / Real.log (r₂ : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hlr2_pos]; linarith only [hlr2_lo, hlogx_big]
    rw [hdiff]; linarith only [(abs_le.mp hm2).1, (abs_le.mp hm1).2, hll, herr1, herr2]
  · set q₁ := ⌊(x : ℝ) ^ ((7 : ℝ) / 20)⌋₊
    set q₂ := ⌊(x : ℝ) ^ ((11 : ℝ) / 30)⌋₊
    have hx7 : (10 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith only [hlogx_big, Real.add_one_le_exp ((7 : ℝ) / 20 * Real.log (x : ℝ))]
    have hq1_ge : (x : ℝ) ^ ((7 : ℝ) / 20) / 2 ≤ (q₁ : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((7 : ℝ) / 20)); linarith only [this, hx7]
    have hq1_2 : 2 ≤ q₁ := by exact_mod_cast (by linarith only [hq1_ge, hx7] : (2 : ℝ) ≤ (q₁ : ℝ))
    have hq12 : q₁ ≤ q₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num))
    have hdiff : ∑ q ∈ qRange x, (1 : ℝ) / q =
        (∑ p ∈ Nat.primesLE q₂, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE q₁, (1 : ℝ) / p := by
      have hsp : Nat.primesLE q₂ = Nat.primesLE q₁ ∪ qRange x := by
        ext p; simp only [Nat.mem_primesLE, Finset.mem_union, qRange, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hle, hp⟩; by_cases h : p ≤ q₁
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
        · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> exact ⟨by omega, hp⟩
      have hdj : Disjoint (Nat.primesLE q₁) (qRange x) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := Nat.le_of_mem_primesLE h1
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [hsp, Finset.sum_union hdj]; ring
    have hm1 := hB (q₁ : ℝ) (by exact_mod_cast hq1_2)
    have hm2 := hB (q₂ : ℝ) (by exact_mod_cast (hq1_2.trans hq12))
    rw [Nat.floor_natCast] at hm1 hm2
    have hlq1_hi : Real.log (q₁ : ℝ) ≤ (7 : ℝ) / 20 * Real.log (x : ℝ) := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < q₁)) (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le)
      rwa [Real.log_rpow hx_pos] at this
    have hlq1_lo : Real.log (x : ℝ) / 4 ≤ Real.log (q₁ : ℝ) := by
      have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx_pos _) (by norm_num)) hq1_ge
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num), Real.log_rpow hx_pos] at hl
      linarith only [hl, hlogx_big, Real.log_two_lt_d9]
    have hlq2_lo : (11 : ℝ) / 30 * Real.log (x : ℝ) - 1 ≤ Real.log (q₂ : ℝ) := by
      have hx11 : (10 : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith only [hlogx_big, Real.add_one_le_exp ((11 : ℝ) / 30 * Real.log (x : ℝ))]
      have hq2_ge : (x : ℝ) ^ ((11 : ℝ) / 30) / 2 ≤ (q₂ : ℝ) := by
        have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((11 : ℝ) / 30)); linarith only [this, hx11]
      have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hx_pos _) (by norm_num)) hq2_ge
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num), Real.log_rpow hx_pos] at hl
      linarith only [hl, Real.log_two_lt_d9]
    have hlq1_pos : 0 < Real.log (q₁ : ℝ) := by linarith only [hlq1_lo, hlogx_big]
    have hlq2_pos : 0 < Real.log (q₂ : ℝ) := by linarith only [hlq2_lo, hlogx_big]
    have hll : (1 : ℝ) / 22 - 1 / 500 ≤ Real.log (Real.log (q₂ : ℝ)) - Real.log (Real.log (q₁ : ℝ)) := by
      have h99 : Real.log ((22 : ℝ) / 21 * (999 / 1000)) ≤
          Real.log (Real.log (q₂ : ℝ)) - Real.log (Real.log (q₁ : ℝ)) := by
        rw [← Real.log_div hlq2_pos.ne' hlq1_pos.ne']
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hlq1_pos).mpr (by linarith only [hlq1_hi, hlq2_lo, hlogx_big]))
      rw [Real.log_mul (by norm_num) (by norm_num)] at h99
      have hl22 : (1 : ℝ) / 22 ≤ Real.log (22 / 21 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 22)
        rw [show Real.log (21 / 22 : ℝ) = -Real.log (22 / 21 : ℝ) by rw [← Real.log_inv]; norm_num] at h
        linarith only [h]
      have hl999 : -(1 : ℝ) / 500 ≤ Real.log (999 / 1000 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 999)
        rw [show Real.log (1000 / 999 : ℝ) = -Real.log (999 / 1000 : ℝ) by rw [← Real.log_inv]; norm_num] at h
        linarith only [h]
      linarith only [h99, hl22, hl999]
    have herr1 : 12 / Real.log (q₁ : ℝ) ≤ 1 / 1000 := by
      rw [div_le_iff₀ hlq1_pos]; linarith only [hlq1_lo, hlogx_big]
    have herr2 : 12 / Real.log (q₂ : ℝ) ≤ 1 / 1000 := by
      rw [div_le_iff₀ hlq2_pos]; linarith only [hlq2_lo, hlogx_big]
    rw [hdiff]; linarith only [(abs_le.mp hm2).1, (abs_le.mp hm1).2, hll, herr1, herr2]

/-- Lower bound on `∑_{m ∈ goodM x} 1 / m ≥ (1 / 40000) * log x` for sufficiently large `x`. -/
theorem exists_goodM_inv_sum_ge :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      Real.log (x : ℝ) / 40000 ≤ ∑ m ∈ goodM x, (1 : ℝ) / (m : ℝ) := by
  classical
  obtain ⟨Xy, hyb⟩ := exists_yFn_bounds
  obtain ⟨X51, h51⟩ := exists_bad51_card_le
  obtain ⟨Xk, hk_lem⟩ := exists_kRange_good_inv_sum_ge
  obtain ⟨Xrq, hrq_lem⟩ := exists_rRange_qRange_inv_sum_ge
  obtain ⟨X522, h522⟩ := exists_bad52_2_and_53_card_le
  obtain ⟨X54, h54⟩ := exists_bad54_dyadic_card_le
  -- Choose `X₀` large enough so all `o(1)` terms are tiny (e.g. `log₃ x ≥ 10^13`, `log₄ x / log₃ x ≤ 10^{-11}`).
  let L0 : ℝ := 10 ^ 13
  let X₀ : ℕ := max (max (max Xy X51) (max Xk Xrq))
    (max (max X522 X54) (max (2 ^ 120) ⌈Real.exp (Real.exp (Real.exp L0))⌉₊))
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hxy : Xy ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hx51 : X51 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
  have hxk : Xk ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hxrq : Xrq ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx522 : X522 ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
  have hx54 : X54 ≤ x := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
  have hx120 : 2 ^ 120 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hbig : Real.exp (Real.exp (Real.exp L0)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx))
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hbig
  have hlogx_ge : Real.exp (Real.exp L0) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
  have hlog2_ge : Real.exp L0 ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge; rwa [Real.log_exp] at this
  have hlog3_ge : L0 ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos _) hlog2_ge; rwa [Real.log_exp] at this
  set u := Real.log (Real.log (x : ℝ))
  set v := Real.log u
  set w := Real.log v
  have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hlog2_ge
  have hv_pos : 0 < v := by dsimp [L0] at hlog3_ge; linarith
  have hw_pos : 0 < w := Real.log_pos (by dsimp [L0] at hlog3_ge; linarith)
  have hu_ge_v_sq : v ^ 2 ≤ u := by
    have h1 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (v / 4)) 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (v / 4) = v by ring, Real.exp_log hu_pos] at h1
    have h2 : (v / 4) ^ 4 ≤ (1 + v / 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h3 : v ^ 2 ≤ (v / 4) ^ 4 := by
      have : (256 : ℝ) ≤ v ^ 2 := by dsimp [L0] at hlog3_ge; nlinarith
      nlinarith [sq_nonneg v]
    linarith
  have hw_over_v : w / v ≤ 1 / 10 ^ 11 := by
    rw [div_le_iff₀ hv_pos]
    have hexp : v ≤ Real.exp (v / 10 ^ 11) := by
      have h1 : (1 + (v / 10 ^ 11) / 20) ^ 20 ≤ Real.exp (v / 10 ^ 11) := by
        have h := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((v / 10 ^ 11) / 20)] : 1 + (v / 10 ^ 11) / 20 ≤ Real.exp ((v / 10 ^ 11) / 20)) 20
        rwa [← Real.exp_nat_mul, show (20 : ℕ) * ((v / 10 ^ 11) / 20) = v / 10 ^ 11 by ring] at h
      have h2 : ((v / 10 ^ 11) / 20) ^ 20 ≤ (1 + (v / 10 ^ 11) / 20) ^ 20 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 20
      have h3 : v ≤ ((v / 10 ^ 11) / 20) ^ 20 := by
        have ht : (5 : ℝ) ≤ (v / 10 ^ 11) / 20 := by dsimp [L0] at hlog3_ge; linarith
        have hp : (5 : ℝ) ^ 19 ≤ ((v / 10 ^ 11) / 20) ^ 19 := pow_le_pow_left₀ (by norm_num) ht 19
        have hnum : (20 : ℝ) * 10 ^ 11 ≤ (5 : ℝ) ^ 19 := by norm_num
        calc v = (20 * 10 ^ 11) * ((v / 10 ^ 11) / 20) := by ring
          _ ≤ (5 : ℝ) ^ 19 * ((v / 10 ^ 11) / 20) := mul_le_mul_of_nonneg_right hnum (by linarith)
          _ ≤ ((v / 10 ^ 11) / 20) ^ 19 * ((v / 10 ^ 11) / 20) :=
              mul_le_mul_of_nonneg_right hp (by linarith)
          _ = ((v / 10 ^ 11) / 20) ^ 20 := by ring
      linarith
    have hl := Real.log_le_log hv_pos hexp
    rw [Real.log_exp] at hl; linarith
  -- Step 1: Lower bound `∑_{k ∈ kRange x, 52_1, 52_3} 1 / k ≥ log x / 150`
  have hk_good : Real.log (x : ℝ) / 150 ≤
      ∑ k ∈ (kRange x).filter (fun k ↦ isGood52_1 x k ∧ isGood52_3 x k), (1 : ℝ) / k :=
    hk_lem x hxk
  -- Step 2: Lower bounds on `∑_{r ∈ rRange x} 1/r ≥ 1/6` and `∑_{q ∈ qRange x} 1/q ≥ 1/25`
  obtain ⟨hr_sum, hq_sum⟩ := hrq_lem x hxrq
  -- Step 3: Total sum over `M_base = image krq (kGood × rRange × qRange)` is `≥ log x / 22500`
  let kGood := (kRange x).filter (fun k ↦ isGood52_1 x k ∧ isGood52_3 x k)
  let M_base := (kGood ×ˢ rRange x ×ˢ qRange x).image (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2)
  have hM_tot : Real.log (x : ℝ) / 22500 ≤ ∑ m ∈ M_base, (1 : ℝ) / m := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2)
        ((kGood ×ˢ rRange x ×ˢ qRange x : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) :=
      (krq_injOn hx120).mono (by
        intro t ht
        rcases Finset.mem_product.mp (Finset.mem_coe.mp ht) with ⟨hk, hrq⟩
        rcases Finset.mem_product.mp hrq with ⟨hr, hq⟩
        exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mp hk).1,
          Set.mem_prod.mpr ⟨Finset.mem_coe.mpr hr, Finset.mem_coe.mpr hq⟩⟩)
    have hfact : (∑ k ∈ kGood, ∑ rq ∈ rRange x ×ˢ qRange x, (1 : ℝ) / ((k * rq.1 * rq.2 : ℕ) : ℝ)) =
        (∑ k ∈ kGood, (1 : ℝ) / k) * (∑ r ∈ rRange x, (1 : ℝ) / r) * (∑ q ∈ qRange x, (1 : ℝ) / q) := by
      have hr_eq : ∀ k : ℕ, ∑ rq ∈ rRange x ×ˢ qRange x, (1 : ℝ) / ((k * rq.1 * rq.2 : ℕ) : ℝ) =
          ((1 : ℝ) / k) * ((∑ r ∈ rRange x, (1 : ℝ) / r) * (∑ q ∈ qRange x, (1 : ℝ) / q)) := fun k ↦ by
        calc ∑ rq ∈ rRange x ×ˢ qRange x, (1 : ℝ) / ((k * rq.1 * rq.2 : ℕ) : ℝ)
            = ∑ r ∈ rRange x, ∑ q ∈ qRange x, ((1 : ℝ) / k) * (((1 : ℝ) / r) * ((1 : ℝ) / q)) := by
                rw [Finset.sum_product]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
          _ = ∑ r ∈ rRange x, ((1 : ℝ) / k) * (((1 : ℝ) / r) * ∑ q ∈ qRange x, (1 : ℝ) / q) :=
                Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = ((1 : ℝ) / k) * ((∑ r ∈ rRange x, (1 : ℝ) / r) * (∑ q ∈ qRange x, (1 : ℝ) / q)) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun k _ ↦ hr_eq k), ← Finset.sum_mul, mul_assoc]
    rw [Finset.sum_image hinj, Finset.sum_product, hfact]
    calc Real.log (x : ℝ) / 22500 = (Real.log (x : ℝ) / 150) * (1 / 6) * (1 / 25) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hk_good hr_sum (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
            hq_sum (by norm_num) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_nonneg fun _ _ ↦ by positivity))
  -- Step 4: Every `m ∈ M_base` lies in `(⌊x^{17/40}⌋₊, ⌊x^{7/15}⌋₊]` and already satisfies `52_1`, `52_3`.
  set mLo := ⌊(x : ℝ) ^ ((17 : ℝ) / 40)⌋₊
  set mHi := ⌊(x : ℝ) ^ ((7 : ℝ) / 15)⌋₊
  have hM_sub_Ioc : M_base ⊆ Finset.Ioc mLo mHi := by
    intro m hm
    obtain ⟨⟨k, r, q⟩, ht, rfl⟩ := Finset.mem_image.mp hm
    rcases Finset.mem_product.mp ht with ⟨hk, hrq⟩
    rcases Finset.mem_product.mp hrq with ⟨hr, hq⟩
    have hkI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hlo_r : (x : ℝ) ^ ((17 : ℝ) / 40) < (k : ℝ) * (r : ℝ) * (q : ℝ) := by
      have hk_gt : (x : ℝ) ^ ((1 : ℝ) / 120) < (k : ℝ) := Nat.lt_of_floor_lt hkI.1
      have hr_gt : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) := Nat.lt_of_floor_lt hrI.1
      have hq_gt : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) := Nat.lt_of_floor_lt hqI.1
      have hprod : (x : ℝ) ^ ((1 : ℝ) / 120) * (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 20) =
          (x : ℝ) ^ ((17 : ℝ) / 40) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      calc (x : ℝ) ^ ((17 : ℝ) / 40)
          = (x : ℝ) ^ ((1 : ℝ) / 120) * (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 20) := hprod.symm
        _ < (k : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 15) * (x : ℝ) ^ ((7 : ℝ) / 20) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk_gt (Real.rpow_pos_of_pos hx_pos _))
              (Real.rpow_pos_of_pos hx_pos _)
        _ < (k : ℝ) * (r : ℝ) * (x : ℝ) ^ ((7 : ℝ) / 20) :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hr_gt (lt_trans (Real.rpow_pos_of_pos hx_pos _) hk_gt))
              (Real.rpow_pos_of_pos hx_pos _)
        _ < (k : ℝ) * (r : ℝ) * (q : ℝ) :=
            mul_lt_mul_of_pos_left hq_gt
              (mul_pos (lt_trans (Real.rpow_pos_of_pos hx_pos _) hk_gt)
                (lt_trans (Real.rpow_pos_of_pos hx_pos _) hr_gt))
    have hhi_r : (k : ℝ) * (r : ℝ) * (q : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := by
      have hk_le : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) := (Nat.cast_le.mpr hkI.2).trans (Nat.floor_le (by positivity))
      have hr_le : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) := (Nat.cast_le.mpr hrI.2).trans (Nat.floor_le (by positivity))
      have hq_le : (q : ℝ) ≤ (x : ℝ) ^ ((11 : ℝ) / 30) := (Nat.cast_le.mpr hqI.2).trans (Nat.floor_le (by positivity))
      have hprod : (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) * (x : ℝ) ^ ((11 : ℝ) / 30) =
          (x : ℝ) ^ ((7 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      calc (k : ℝ) * (r : ℝ) * (q : ℝ)
          ≤ (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) * (x : ℝ) ^ ((11 : ℝ) / 30) :=
            mul_le_mul (mul_le_mul hk_le hr_le (Nat.cast_nonneg r) (by positivity))
              hq_le (Nat.cast_nonneg q) (by positivity)
        _ = (x : ℝ) ^ ((7 : ℝ) / 15) := hprod
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hlo_r)
    · exact Nat.le_floor (by exact_mod_cast hhi_r)
  -- `M_base \ goodM x` is covered by bad `5.1`, `5.2(2)`, `5.3`, and `5.4`!
  have hM_bad_sub : M_base \ goodM x ⊆
      (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood51 x m) ∪
      (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood52_2 x m) ∪
      (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood53 x m) ∪
      (Finset.Ioc mLo mHi).filter (fun m ↦
        isGood52_1 x m ∧ isGood52_2 x m ∧
        (∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧ m / q < q) ∧
        ¬ isGood54 x m) := by
    intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hmB, hmnG⟩
    have hmI := hM_sub_Ioc hmB
    obtain ⟨⟨k, r, q⟩, ht, heq⟩ := Finset.mem_image.mp hmB
    rcases Finset.mem_product.mp ht with ⟨hk, hrq⟩
    rcases Finset.mem_product.mp hrq with ⟨hr, hq⟩
    subst heq
    have hk_521 : isGood52_1 x k := (Finset.mem_filter.mp hk).2.1
    have hk_523 : isGood52_3 x k := (Finset.mem_filter.mp hk).2.2
    have hm_521 : isGood52_1 x (k * r * q) := fun p a hp ha hpay ↦
      (hk_521 p a hp ha hpay).trans (totient_dvd_totient_of_dvd ⟨r * q, by ring⟩)
    have hy_lt : (yFn x : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 15) := by
      obtain ⟨_, _, hy_up, _⟩ := hyb x hxy
      have h1 : (yFn x : ℝ) ≤ Real.log (x : ℝ) :=
        hy_up.trans ((div_le_self hu_pos.le (by linarith only [hv_pos, hlog3_ge] : (1 : ℝ) ≤ 100 * v)).trans
          (by linarith only [Real.log_le_sub_one_of_pos hlogx_pos]))
      have h30 : (30 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 30) := by
        have hlogx_100 : (1000 : ℝ) ≤ Real.log (x : ℝ) := by
          have ha := Real.add_one_le_exp L0; have hb := Real.add_one_le_exp (Real.exp L0)
          have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
          linarith only [ha, hb, hL, hlogx_ge]
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith only [hlogx_100, Real.add_one_le_exp ((1 : ℝ) / 30 * Real.log (x : ℝ))]
      have hlog_le : Real.log (x : ℝ) < 30 * (x : ℝ) ^ ((1 : ℝ) / 30) := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 30))
        rw [Real.log_rpow hx_pos] at hl; linarith only [hl]
      have hsp : (x : ℝ) ^ ((1 : ℝ) / 30) * (x : ℝ) ^ ((1 : ℝ) / 30) = (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hmul : 30 * (x : ℝ) ^ ((1 : ℝ) / 30) ≤ (x : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [← hsp]; exact mul_le_mul_of_nonneg_right h30 (Real.rpow_pos_of_pos hx_pos _).le
      linarith only [h1, hlog_le, hmul]
    have hr_gt_y : yFn x < r := by
      have hr_gt : (x : ℝ) ^ ((1 : ℝ) / 15) < (r : ℝ) :=
        Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
      exact_mod_cast hy_lt.trans hr_gt
    have hq_gt_y : yFn x < q := by
      have hq_gt : (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) :=
        Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hlt : (x : ℝ) ^ ((1 : ℝ) / 15) < (x : ℝ) ^ ((7 : ℝ) / 20) :=
        Real.rpow_lt_rpow_of_exponent_lt (by have := hx120; exact_mod_cast (by omega : 1 < x)) (by norm_num)
      exact_mod_cast hy_lt.trans (hlt.trans hq_gt)
    have hm_523 : isGood52_3 x (k * r * q) := fun p a hp hpy hgt hdvd ↦ by
      have hcop_r : (p ^ a).Coprime r :=
        ((Nat.coprime_primes hp (Finset.mem_filter.mp hr).2).mpr
          (Nat.ne_of_lt (lt_of_le_of_lt hpy hr_gt_y))).pow_left a
      have hcop_q : (p ^ a).Coprime q :=
        ((Nat.coprime_primes hp (Finset.mem_filter.mp hq).2).mpr
          (Nat.ne_of_lt (lt_of_le_of_lt hpy hq_gt_y))).pow_left a
      exact hk_523 p a hp hpy hgt (hcop_r.dvd_of_dvd_mul_right (hcop_q.dvd_of_dvd_mul_right hdvd))
    by_cases h1 : isGood51 x (k * r * q)
    · by_cases h2 : isGood52_2 x (k * r * q)
      · by_cases h3 : isGood53 x (k * r * q)
        · have h4 : ¬ isGood54 x (k * r * q) := fun h4 ↦ hmnG (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hmI).1; omega, (Finset.mem_Ioc.mp hmI).2⟩,
              ⟨k, (Finset.mem_filter.mp hk).1, r, hr, q, hq, rfl, hk_521, hk_523, h1, hm_521, h2, hm_523, h3, h4⟩⟩)
          have hq_pr := (Finset.mem_filter.mp hq).2
          have hq_gt := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
          have hkr_lt_q : k * r * q / q < q := by
            rw [Nat.mul_div_cancel _ hq_pr.pos]
            have hk_le : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 60) :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2).trans (Nat.floor_le (by positivity))
            have hr_le : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 12) :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
            have hlt : (x : ℝ) ^ ((1 : ℝ) / 10) < (x : ℝ) ^ ((7 : ℝ) / 20) :=
              Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < x)) (by norm_num)
            have hmul : (x : ℝ) ^ ((1 : ℝ) / 60) * (x : ℝ) ^ ((1 : ℝ) / 12) = (x : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            exact_mod_cast (calc (k : ℝ) * (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
                                  rw [← hmul]
                                  exact mul_le_mul hk_le hr_le (Nat.cast_nonneg r) (by positivity)
              _ < (x : ℝ) ^ ((7 : ℝ) / 20) := hlt
              _ < (q : ℝ) := hq_gt)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmI, hm_521, h2, ⟨q, hq_pr, hq_gt, dvd_mul_left _ _, hkr_lt_q⟩, h4⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, h3⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, h1⟩)))
  -- Number of dyadic shells covering `(mLo, mHi]` is `≤ log x / 12`!
  have hmLo_ge1 : 1 ≤ mLo := by
    have hlogx_100 : (1000 : ℝ) ≤ Real.log (x : ℝ) := by
      have h1 := Real.add_one_le_exp L0; have h2 := Real.add_one_le_exp (Real.exp L0)
      have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
      linarith only [h1, h2, hL, hlogx_ge]
    have h10 : (10 : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith only [hlogx_100, Real.add_one_le_exp ((17 : ℝ) / 40 * Real.log (x : ℝ))]
    have hf := Nat.sub_one_lt_floor ((x : ℝ) ^ ((17 : ℝ) / 40))
    exact_mod_cast (by linarith only [h10, hf] : (1 : ℝ) ≤ (mLo : ℝ))
  have hmLo_lt_mHi : mLo + 1 ≤ mHi := by
    have hsp : (x : ℝ) ^ ((7 : ℝ) / 15) = (x : ℝ) ^ ((17 : ℝ) / 40) * (x : ℝ) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hlogx_100 : (1000 : ℝ) ≤ Real.log (x : ℝ) := by
      have h1 := Real.add_one_le_exp L0; have h2 := Real.add_one_le_exp (Real.exp L0)
      have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
      linarith only [h1, h2, hL, hlogx_ge]
    have h17 : (10 : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith only [hlogx_100, Real.add_one_le_exp ((17 : ℝ) / 40 * Real.log (x : ℝ))]
    have h24 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      linarith only [hlogx_100, Real.add_one_le_exp ((1 : ℝ) / 24 * Real.log (x : ℝ))]
    have hgap : (x : ℝ) ^ ((17 : ℝ) / 40) + 2 ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := by
      nlinarith only [hsp, h17, h24]
    have hlo_le : (mLo : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le
    have hhi_gt : (x : ℝ) ^ ((7 : ℝ) / 15) - 1 < (mHi : ℝ) := Nat.sub_one_lt_floor _
    exact_mod_cast (by push_cast; linarith only [hgap, hlo_le, hhi_gt] : ((mLo + 1 : ℕ) : ℝ) ≤ (mHi : ℝ))
  have hsh_nn : 0 ≤ 1 + Real.log ((mHi : ℝ) / (mLo : ℝ)) / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg
      (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hmLo_ge1)).mpr (Nat.cast_le.mpr (by omega : mLo ≤ mHi))))
      (Real.log_pos one_lt_two).le)
  have hm_shells : 1 + Real.log ((mHi : ℝ) / (mLo : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 12 := by
    have hlogx_big : (100000 : ℝ) ≤ Real.log (x : ℝ) := by
      have ha := Real.add_one_le_exp L0; have hb := Real.add_one_le_exp (Real.exp L0)
      have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
      linarith only [ha, hb, hL, hlogx_ge]
    have hrat : (mHi : ℝ) / (mLo : ℝ) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 24) := by
      have hx17 : (10 : ℝ) ≤ (x : ℝ) ^ ((17 : ℝ) / 40) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith only [hlogx_big, Real.add_one_le_exp ((17 : ℝ) / 40 * Real.log (x : ℝ))]
      have hlo_ge : (x : ℝ) ^ ((17 : ℝ) / 40) / 2 ≤ (mLo : ℝ) := by
        have := Nat.sub_one_lt_floor ((x : ℝ) ^ ((17 : ℝ) / 40)); linarith only [this, hx17]
      have hhi_le : (mHi : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le
      have hsp : (x : ℝ) ^ ((7 : ℝ) / 15) = (x : ℝ) ^ ((17 : ℝ) / 40) * (x : ℝ) ^ ((1 : ℝ) / 24) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [div_le_iff₀ (Nat.cast_pos.mpr hmLo_ge1)]
      nlinarith only [hlo_ge, hhi_le, hsp, Real.rpow_pos_of_pos hx_pos ((17 : ℝ) / 40)]
    have hpos_r : 0 < (mHi : ℝ) / (mLo : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega : 0 < mHi)) (Nat.cast_pos.mpr hmLo_ge1)
    have hl := Real.log_le_log hpos_r hrat
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at hl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv1 : Real.log ((mHi : ℝ) / (mLo : ℝ)) / Real.log 2 ≤ 1 + Real.log (x : ℝ) / 24 / Real.log 2 := by
      have hd := div_le_div_of_nonneg_right hl hlog2_pos.le
      rw [add_div, div_self hlog2_pos.ne'] at hd
      have hrew : (1 : ℝ) / 24 * Real.log (x : ℝ) / Real.log 2 = Real.log (x : ℝ) / 24 / Real.log 2 := by ring
      linarith only [hd, hrew]
    have hdiv2 : Real.log (x : ℝ) / 24 / Real.log 2 ≤ Real.log (x : ℝ) / 16 := by
      rw [div_div, div_le_div_iff₀ (mul_pos (by norm_num) hlog2_pos) (by norm_num)]
      nlinarith only [hlog2_gt, hlogx_pos]
    linarith only [hdiv1, hdiv2, hlogx_big]
  have hm_2T_le_x : ∀ T : ℕ, T ≤ mHi → 2 * T ≤ x := fun T hT ↦ by
    have hlogx_100 : (1000 : ℝ) ≤ Real.log (x : ℝ) := by
      have ha := Real.add_one_le_exp L0; have hb := Real.add_one_le_exp (Real.exp L0)
      have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
      linarith only [ha, hb, hL, hlogx_ge]
    have h1 : (2 * T : ℝ) ≤ 2 * (x : ℝ) ^ ((7 : ℝ) / 15) := by
      have : (T : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := (Nat.cast_le.mpr hT).trans (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le)
      linarith only [this]
    have h2 : 2 * (x : ℝ) ^ ((7 : ℝ) / 15) ≤ (x : ℝ) := by
      have hsp : (x : ℝ) = (x : ℝ) ^ ((7 : ℝ) / 15) * (x : ℝ) ^ ((8 : ℝ) / 15) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have h8 : (2 : ℝ) ≤ (x : ℝ) ^ ((8 : ℝ) / 15) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        linarith only [hlogx_100, Real.add_one_le_exp ((8 : ℝ) / 15 * Real.log (x : ℝ))]
      nlinarith only [hsp, h8, Real.rpow_pos_of_pos hx_pos ((7 : ℝ) / 15)]
    exact_mod_cast (by linarith only [h1, h2] : (2 * T : ℝ) ≤ (x : ℝ))
  have hbad_51_sum : (∑ m ∈ (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood51 x m), (1 : ℝ) / m) ≤
      Real.log (x : ℝ) / 1000000 := by
    refine (sum_inv_Ioc_dyadic_le (P := fun m ↦ ¬ isGood51 x m) (ε := 8 * v ^ 2 / u) hmLo_ge1 (by omega)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg v)) hu_pos.le)
      (fun T _ _ ↦ by
        have hsub : (Finset.Ioc T (2 * T)).filter (fun m ↦ ¬ isGood51 x m) ⊆
            (Finset.Icc 1 (2 * T)).filter (fun m ↦ ¬ isGood51 x m) := fun m hm ↦ by
          rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hmI).1; omega,
            (Finset.mem_Ioc.mp hmI).2⟩, hP⟩
        calc _ ≤ (((Finset.Icc 1 (2 * T)).filter _).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ ≤ (4 * v ^ 2 / u) * ((2 * T : ℕ) : ℝ) := h51 x (2 * T) hx51
          _ = (8 * v ^ 2 / u) * (T : ℝ) := by push_cast; ring)).trans ?_
    have heps : 8 * v ^ 2 / u ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]
      have h1 := pow_le_pow_left₀ (by linarith only [hv_pos])
        (by linarith only [Real.add_one_le_exp (v / 4)] : 1 + v / 4 ≤ Real.exp (v / 4)) 4
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (v / 4) = v by ring, Real.exp_log hu_pos] at h1
      have h2 : (v / 4) ^ 4 ≤ (1 + v / 4) ^ 4 := pow_le_pow_left₀ (by linarith only [hv_pos]) (by linarith only []) 4
      have hv13 : (10 ^ 13 : ℝ) ≤ v := hlog3_ge
      have h3 : (800000 : ℝ) * v ^ 2 ≤ (v / 4) ^ 4 := by
        have hv2 : (10 ^ 13 : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) hv13 2
        nlinarith only [hv2, sq_nonneg v]
      linarith only [h1, h2, h3]
    calc _ ≤ (1 / 100000) * (Real.log (x : ℝ) / 12) := mul_le_mul heps hm_shells hsh_nn (by norm_num)
      _ ≤ Real.log (x : ℝ) / 1000000 := by linarith only [hlogx_pos]
  have hbad_522_sum : (∑ m ∈ (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood52_2 x m), (1 : ℝ) / m) ≤
      Real.log (x : ℝ) / 1000000 := by
    refine (sum_inv_Ioc_dyadic_le (P := fun m ↦ ¬ isGood52_2 x m) (ε := 200000 * w / v) hmLo_ge1 (by omega)
      (div_nonneg (mul_nonneg (by norm_num) hw_pos.le) hv_pos.le)
      (fun T _ hThi ↦ by
        have hsub : (Finset.Ioc T (2 * T)).filter (fun m ↦ ¬ isGood52_2 x m) ⊆
            (Finset.Icc 1 (2 * T)).filter (fun m ↦ ¬ isGood52_2 x m) := fun m hm ↦ by
          rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hmI).1; omega,
            (Finset.mem_Ioc.mp hmI).2⟩, hP⟩
        calc _ ≤ (((Finset.Icc 1 (2 * T)).filter _).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ ≤ (100000 * w / v) * ((2 * T : ℕ) : ℝ) := (h522 x (2 * T) hx522 (hm_2T_le_x T hThi)).1
          _ = (200000 * w / v) * (T : ℝ) := by push_cast; ring)).trans ?_
    have heps : 200000 * w / v ≤ 2 / 1000000 := by
      have : 200000 * w / v = 200000 * (w / v) := by ring
      linarith only [this, hw_over_v]
    calc _ ≤ (2 / 1000000) * (Real.log (x : ℝ) / 12) := mul_le_mul heps hm_shells hsh_nn (by norm_num)
      _ ≤ Real.log (x : ℝ) / 1000000 := by linarith only [hlogx_pos]
  have hbad_53_sum : (∑ m ∈ (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood53 x m), (1 : ℝ) / m) ≤
      Real.log (x : ℝ) / 1000000 := by
    refine (sum_inv_Ioc_dyadic_le (P := fun m ↦ ¬ isGood53 x m) (ε := 120000 / v) hmLo_ge1 (by omega)
      (div_nonneg (by norm_num) hv_pos.le)
      (fun T _ hThi ↦ by
        have hsub : (Finset.Ioc T (2 * T)).filter (fun m ↦ ¬ isGood53 x m) ⊆
            (Finset.Icc 1 (2 * T)).filter (fun m ↦ ¬ isGood53 x m) := fun m hm ↦ by
          rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hmI).1; omega,
            (Finset.mem_Ioc.mp hmI).2⟩, hP⟩
        calc _ ≤ (((Finset.Icc 1 (2 * T)).filter _).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ ≤ (60000 / v) * ((2 * T : ℕ) : ℝ) := (h522 x (2 * T) hx522 (hm_2T_le_x T hThi)).2
          _ = (120000 / v) * (T : ℝ) := by push_cast; ring)).trans ?_
    have heps : 120000 / v ≤ 1 / 100000 := by
      have hv13 : (10 ^ 13 : ℝ) ≤ v := hlog3_ge
      rw [div_le_div_iff₀ hv_pos (by norm_num)]; linarith only [hv13]
    calc _ ≤ (1 / 100000) * (Real.log (x : ℝ) / 12) := mul_le_mul heps hm_shells hsh_nn (by norm_num)
      _ ≤ Real.log (x : ℝ) / 1000000 := by linarith only [hlogx_pos]
  have hbad_54_sum : (∑ m ∈ (Finset.Ioc mLo mHi).filter (fun m ↦
        isGood52_1 x m ∧ isGood52_2 x m ∧
        (∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧ m / q < q) ∧
        ¬ isGood54 x m), (1 : ℝ) / m) ≤ Real.log (x : ℝ) / 100000 := by
    let P54 (m : ℕ) : Prop := isGood52_1 x m ∧ isGood52_2 x m ∧
      (∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧ m / q < q) ∧
      ¬ isGood54 x m
    have hsp : (Finset.Ioc mLo mHi).filter P54 ⊆ {mLo + 1} ∪ (Finset.Ioc (mLo + 1) mHi).filter P54 := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨h1, h2⟩
      by_cases heq : m = mLo + 1
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr heq)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hP⟩)
    have htail : (∑ m ∈ (Finset.Ioc (mLo + 1) mHi).filter P54, (1 : ℝ) / m) ≤
        (10 / (C0 : ℝ)) * (1 + Real.log ((mHi : ℝ) / ((mLo + 1 : ℕ) : ℝ)) / Real.log 2) :=
      sum_inv_Ioc_dyadic_le (P := P54) (ε := 10 / (C0 : ℝ)) (Nat.succ_pos mLo) hmLo_lt_mHi
        (div_nonneg (by norm_num) (Nat.cast_nonneg C0))
        (fun T hT_lo hT_hi ↦ by
          have hT_lo_r : (x : ℝ) ^ ((17 : ℝ) / 40) ≤ (T : ℝ) :=
            (Nat.lt_floor_add_one ((x : ℝ) ^ ((17 : ℝ) / 40))).le.trans (by exact_mod_cast hT_lo)
          have hT_hi_r : (T : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) :=
            (Nat.cast_le.mpr hT_hi).trans (Nat.floor_le (Real.rpow_pos_of_pos hx_pos _).le)
          have hset_eq : (Finset.Ioc T (2 * T)).filter P54 =
              (Finset.Ioc T (2 * T)).filter (fun m ↦
                isGood52_1 x m ∧ isGood52_2 x m ∧
                ∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧
                m / q < q ∧ ¬ isGood54 x m) := by
            ext m; simp only [Finset.mem_filter, P54]
            constructor
            · rintro ⟨hI, h1, h2, ⟨q, hq1, hq2, hq3, hq4⟩, h4⟩
              exact ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4, h4⟩
            · rintro ⟨hI, h1, h2, q, hq1, hq2, hq3, hq4, h4⟩
              exact ⟨hI, h1, h2, ⟨q, hq1, hq2, hq3, hq4⟩, h4⟩
          rw [hset_eq]
          exact (h54 x T hx54 hT_lo_r hT_hi_r).trans_eq (by ring))
    have hratio : Real.log ((mHi : ℝ) / ((mLo + 1 : ℕ) : ℝ)) ≤ Real.log ((mHi : ℝ) / (mLo : ℝ)) :=
      Real.log_le_log
        (div_pos (Nat.cast_pos.mpr (by omega : 0 < mHi)) (Nat.cast_pos.mpr (Nat.succ_pos mLo)))
        (div_le_div_of_nonneg_left (Nat.cast_nonneg mHi) (Nat.cast_pos.mpr hmLo_ge1)
          (by exact_mod_cast Nat.le_succ mLo))
    have hsingle : (1 : ℝ) / ((mLo + 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / 1000000 := by
      have h1_le : (1 : ℝ) / ((mLo + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos mLo))).mpr (by exact_mod_cast Nat.succ_pos mLo)
      have hlogx : (1000000 : ℝ) ≤ Real.log (x : ℝ) := by
        have ha := Real.add_one_le_exp L0; have hb := Real.add_one_le_exp (Real.exp L0)
        have hL : (10 ^ 13 : ℝ) ≤ L0 := le_rfl
        linarith only [ha, hb, hL, hlogx_ge]
      linarith only [h1_le, hlogx]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ ↦ (1 : ℝ) / m) hsp
      (fun _ _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hu := Finset.sum_union_inter (s₁ := ({mLo + 1} : Finset ℕ))
      (s₂ := (Finset.Ioc (mLo + 1) mHi).filter P54) (f := fun m : ℕ ↦ (1 : ℝ) / m)
    have hi_nn : 0 ≤ ∑ m ∈ ({mLo + 1} : Finset ℕ) ∩ (Finset.Ioc (mLo + 1) mHi).filter P54, (1 : ℝ) / m :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hs1 : ∑ m ∈ ({mLo + 1} : Finset ℕ), (1 : ℝ) / m = (1 : ℝ) / ((mLo + 1 : ℕ) : ℝ) := Finset.sum_singleton _ _
    have htail_le : (10 / (C0 : ℝ)) * (1 + Real.log ((mHi : ℝ) / ((mLo + 1 : ℕ) : ℝ)) / Real.log 2) ≤
        Real.log (x : ℝ) / 120000 := by
      have hsh : 1 + Real.log ((mHi : ℝ) / ((mLo + 1 : ℕ) : ℝ)) / Real.log 2 ≤ Real.log (x : ℝ) / 12 := by
        linarith only [div_le_div_of_nonneg_right hratio (Real.log_pos one_lt_two).le, hm_shells]
      calc (10 / (C0 : ℝ)) * (1 + Real.log ((mHi : ℝ) / ((mLo + 1 : ℕ) : ℝ)) / Real.log 2)
          ≤ (10 / (C0 : ℝ)) * (Real.log (x : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hsh (div_nonneg (by norm_num) (Nat.cast_nonneg C0))
        _ = Real.log (x : ℝ) / 120000 := by dsimp [C0]; norm_num; ring
    linarith only [h1, hu, hi_nn, hs1, hsingle, htail, htail_le, hlogx_pos]
  have hdiff_le : ∑ m ∈ M_base, (1 : ℝ) / m ≤
      (∑ m ∈ goodM x, (1 : ℝ) / m) + ∑ m ∈ M_base \ goodM x, (1 : ℝ) / m := by
    have hsub : M_base ⊆ goodM x ∪ (M_base \ goodM x) := fun m hm ↦ by
      by_cases hg : m ∈ goodM x
      · exact Finset.mem_union_left _ hg
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, hg⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
      (by have h := Finset.sum_union_inter (s₁ := goodM x) (s₂ := M_base \ goodM x)
            (f := fun m : ℕ ↦ (1 : ℝ) / m)
          have hi : 0 ≤ ∑ m ∈ goodM x ∩ (M_base \ goodM x), (1 : ℝ) / m :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith)
  have hbad_tot : (∑ m ∈ M_base \ goodM x, (1 : ℝ) / m) ≤
      Real.log (x : ℝ) / 1000000 + Real.log (x : ℝ) / 1000000 +
      Real.log (x : ℝ) / 1000000 + Real.log (x : ℝ) / 100000 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hM_bad_sub (fun _ _ _ ↦ by positivity)).trans ?_
    have hu : ∀ (s t : Finset ℕ),
        (∑ m ∈ s ∪ t, (1 : ℝ) / m) ≤ (∑ m ∈ s, (1 : ℝ) / m) + ∑ m ∈ t, (1 : ℝ) / m := fun s t ↦ by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun m : ℕ ↦ (1 : ℝ) / m)
      have hi : 0 ≤ ∑ m ∈ s ∩ t, (1 : ℝ) / m := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    let S1 := (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood51 x m)
    let S2 := (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood52_2 x m)
    let S3 := (Finset.Ioc mLo mHi).filter (fun m ↦ ¬ isGood53 x m)
    let S4 := (Finset.Ioc mLo mHi).filter (fun m ↦
      isGood52_1 x m ∧ isGood52_2 x m ∧
      (∃ q : ℕ, q.Prime ∧ (x : ℝ) ^ ((7 : ℝ) / 20) < (q : ℝ) ∧ q ∣ m ∧ m / q < q) ∧
      ¬ isGood54 x m)
    linarith only [hu ((S1 ∪ S2) ∪ S3) S4, hu (S1 ∪ S2) S3, hu S1 S2,
      hbad_51_sum, hbad_522_sum, hbad_53_sum, hbad_54_sum]
  linarith

/-- Lower bound `|goodA x| ≥ x / 640000` for all sufficiently large `x` (`[GIL24]`, eq. `(5.4)`). -/
theorem exists_goodA_card_ge :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (x : ℝ) / 640000 ≤ ((goodA x).card : ℝ) := by
  obtain ⟨Xm, hM⟩ := exists_goodM_inv_sum_ge
  obtain ⟨Xp, hP⟩ := exists_prime_count_dyadic_ge
  let X₀ : ℕ := max (max Xm (2 ^ 120)) (max ⌈(2 * (Xp : ℝ) + 4) ^ 2⌉₊ 16)
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hxm : Xm ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx120 : 2 ^ 120 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_xp : (2 * (Xp : ℝ) + 4) ^ 2 ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hx))
  have hx16 : 16 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hcard_eq : (goodA x).card = ∑ m ∈ goodM x,
      ((Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime).card := by
    dsimp [goodA]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (by classical exact (Finset.mem_filter.mp hm).1)).1
      exact Finset.card_image_of_injective _ (mul_right_injective₀ hm_pos.ne')
    · intro m₁ hm₁ m₂ hm₂ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hn₂
      exact hne (goodA_mp_inj hx120 hm₁ hm₂ hp₁ hp₂ heq.symm).1
  rw [hcard_eq, Nat.cast_sum]
  have hterm : ∀ m ∈ goodM x,
      (x : ℝ) / (16 * (m : ℝ) * Real.log (x : ℝ)) ≤
        (((Finset.Ioc (x / (2 * m)) (x / m)).filter Nat.Prime).card : ℝ) := by
    intro m hm
    have hmI := Finset.mem_Icc.mp (by classical exact (Finset.mem_filter.mp hm).1)
    have hm_pos : 0 < m := hmI.1
    have hm_le_sq : (m : ℝ) ≤ Real.sqrt (x : ℝ) := by
      have h1 : (m : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 15) := (Nat.cast_le.mpr hmI.2).trans (Nat.floor_le (by positivity))
      have h2 : (x : ℝ) ^ ((7 : ℝ) / 15) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
      rw [Real.sqrt_eq_rpow]; exact h1.trans h2
    set N := x / (2 * m)
    have hN_ge_r : (x : ℝ) / (2 * (m : ℝ)) - 1 < (N : ℝ) := by
      have h := Nat.lt_mul_div_succ x (by omega : 0 < 2 * m)
      have h' : (x : ℝ) < ((N : ℝ) + 1) * (2 * (m : ℝ)) := by
        have : (x : ℝ) < (2 * (m : ℝ)) * ((N : ℝ) + 1) := by exact_mod_cast h
        linarith
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr h']
    have hsqrt_ge : 2 * (Xp : ℝ) + 4 ≤ Real.sqrt (x : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (Xp : ℝ) + 4)]
      exact Real.sqrt_le_sqrt hx_xp
    have hdiv_ge_sq : Real.sqrt (x : ℝ) / 2 ≤ (x : ℝ) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
      nlinarith [hm_le_sq]
    have hN_Xp : Xp ≤ N := by
      have : (Xp : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hN_ge_qtr : (x : ℝ) / (4 * (m : ℝ)) ≤ (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (x : ℝ) / (4 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 8 * (m : ℝ) ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := by
          have : (8 : ℝ) ≤ Real.sqrt (x : ℝ) := by
            have : (8 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 120 := by norm_num
            have h120 : (2 : ℝ) ^ 120 ≤ (x : ℝ) := by exact_mod_cast hx120
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
            exact Real.sqrt_le_sqrt (this.trans h120)
          nlinarith [hm_le_sq]
        linarith [Real.mul_self_sqrt hx_pos.le]
      have hhalf : (x : ℝ) / (2 * (m : ℝ)) = 2 * ((x : ℝ) / (4 * (m : ℝ))) := by ring
      linarith
    have h2N_le : 2 * N ≤ x / m := by
      have : 2 * N * m ≤ x := by
        have := Nat.div_mul_le_self x (2 * m)
        exact (by ring : 2 * N * m = N * (2 * m)) ▸ this
      exact (Nat.le_div_iff_mul_le hm_pos).mpr this
    have hsub : (Finset.Ioc N (2 * N)).filter Nat.Prime ⊆ (Finset.Ioc N (x / m)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right h2N_le)
    have hsqrt_8 : (8 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      have : (8 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 120 := by norm_num
      have h120 : (2 : ℝ) ^ 120 ≤ (x : ℝ) := by exact_mod_cast hx120
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (this.trans h120)
    have hlog2N_le : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by
        have : (1 : ℝ) ≤ (N : ℝ) := by linarith
        have : 1 ≤ N := by exact_mod_cast this
        exact_mod_cast (by omega : 0 < 2 * N))
        (by exact_mod_cast (h2N_le.trans (Nat.div_le_self x m)))
    have hlog2N_pos : 0 < Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_pos (by
        have : (2 : ℝ) ≤ (N : ℝ) := by linarith
        have : 2 ≤ N := by exact_mod_cast this
        exact_mod_cast (by omega : 1 < 2 * N))
    calc (x : ℝ) / (16 * (m : ℝ) * Real.log (x : ℝ))
        = ((x : ℝ) / (4 * (m : ℝ))) / (4 * Real.log (x : ℝ)) := by ring
      _ ≤ (N : ℝ) / (4 * Real.log ((2 * N : ℕ) : ℝ)) :=
          div_le_div₀ (Nat.cast_nonneg N) hN_ge_qtr (by positivity) (by linarith)
      _ ≤ (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := hP N hN_Xp
      _ ≤ (((Finset.Ioc N (x / m)).filter Nat.Prime).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc (x : ℝ) / 640000
      = ((x : ℝ) / (16 * Real.log (x : ℝ))) * (Real.log (x : ℝ) / 40000) := by
          field_simp [hlogx_pos.ne']; ring
    _ ≤ ((x : ℝ) / (16 * Real.log (x : ℝ))) * ∑ m ∈ goodM x, (1 : ℝ) / (m : ℝ) :=
        mul_le_mul_of_nonneg_left (hM x hxm) (by positivity)
    _ = ∑ m ∈ goodM x, (x : ℝ) / (16 * (m : ℝ) * Real.log (x : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum hterm

end JSP000678