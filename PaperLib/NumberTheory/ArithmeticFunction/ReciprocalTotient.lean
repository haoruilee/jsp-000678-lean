module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Supermultiplicativity and Landau's Reciprocal Totient Bound

This module develops elementary divisor-quotient bounds from the supermultiplicativity of Euler's
totient function $\varphi$ (`Nat.totient`) together with Landau's logarithmic upper bound for the
partial sums of reciprocal totients
\[
  \sum_{\ell = 1}^{N} \frac{1}{\varphi(\ell)} \le 4\,(1 + \log N)
  = 4 \log(e N) \qquad (N \ge 1).
\]
The proof is completely elementary: Euler's product formula gives
\[
  \frac{\ell}{\varphi(\ell)}
  = \prod_{p \in \mathcal{P}(\ell)} \frac{p}{p - 1}
  \le \prod_{p \in \mathcal{P}(\ell)} \Bigl(1 + \frac{2}{p}\Bigr)
  \le \sum_{d \mid \ell} \frac{\tau(d)}{d},
\]
and summing over $1 \le \ell \le N$ via a bilinear divisor-convolution bound reduces the estimate
to $\sum_{a = 1}^{N} a^{-2} \le 2$, $\sum_{d = 1}^{N} \tau(d) / d^2 \le 4$, and the harmonic sum
bound $\sum_{m = 1}^{N} m^{-1} \le 1 + \log N$.

## Main declarations

- `Nat.totient_mul_le`, `Nat.totient_mul_dvd_le`, `Nat.totient_dvd_mul_le`,
  `Nat.cast_totient_div_le_div_totient`: supermultiplicativity and divisor-quotient bounds for
  `Nat.totient`.
- `Nat.reciprocalTotientSum`, `Nat.reciprocalTotientSum_def`, `Nat.reciprocalTotientSum_zero`,
  `Nat.reciprocalTotientSum_one`, `Nat.reciprocalTotientSum_succ`,
  `Nat.reciprocalTotientSum_nonneg`, `Nat.reciprocalTotientSum_pos`,
  `Nat.reciprocalTotientSum_mono`: partial sum $\sum_{\ell = 1}^{N} 1 / \varphi(\ell)$ and its
  basic API.
- `Nat.div_totient_le_sum_divisors_card_div`: pointwise divisor-count bound
  $\ell / \varphi(\ell) \le \sum_{d \mid \ell} \tau(d) / d$ for $\ell \neq 0$.
- `Nat.reciprocalTotientSum_le`, `Nat.reciprocalTotientSum_le_mul_log_exp_mul`,
  `Nat.sum_Icc_inv_totient_floor_le`, `Nat.exists_const_sum_Icc_inv_totient_floor_le`:
  Landau's logarithmic upper bound with explicit constant $4$ for natural and real cutoffs.
- `Nat.totient_mul_lt_two_two`, `Nat.reciprocalTotientSum_four`: concrete non-vacuity and
  strict-inequality witnesses.
-/

@[expose] public section

namespace Nat

/-! ### Supermultiplicativity and Divisor-Quotient Bounds -/

section Supermultiplicative

/-- Supermultiplicativity of Euler's totient function: `a.totient * b.totient ≤ (a * b).totient`
for all `a b : ℕ`. -/
theorem totient_mul_le (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient :=
  Nat.totient_super_multiplicative a b

/-- If `l ∣ n`, then `(n / l).totient * l.totient ≤ n.totient`. -/
theorem totient_mul_dvd_le {l n : ℕ} (h : l ∣ n) :
    (n / l).totient * l.totient ≤ n.totient := by
  simpa [Nat.div_mul_cancel h] using totient_mul_le (n / l) l

/-- If `l ∣ n`, then `l.totient * (n / l).totient ≤ n.totient`. -/
theorem totient_dvd_mul_le {l n : ℕ} (h : l ∣ n) :
    l.totient * (n / l).totient ≤ n.totient := by
  rw [mul_comm]
  exact totient_mul_dvd_le h

/-- Real divisor-quotient bound for Euler's totient: if `l ∣ n`, then
`((n / l).totient : ℝ) ≤ (n.totient : ℝ) / (l.totient : ℝ)`. At `l = 0`, divisibility forces
`n = 0` and both sides equal `0`. -/
theorem cast_totient_div_le_div_totient {l n : ℕ} (h : l ∣ n) :
    ((n / l).totient : ℝ) ≤ (n.totient : ℝ) / (l.totient : ℝ) := by
  rcases eq_or_ne l 0 with rfl | hl
  · obtain rfl : n = 0 := zero_dvd_iff.mp h
    simp
  · have hl_pos : (0 : ℝ) < (l.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl))
    rw [le_div_iff₀ hl_pos]
    exact_mod_cast totient_mul_dvd_le h

end Supermultiplicative

/-! ### Partial Sums of Reciprocal Totients -/

section PartialSum

/-- The partial sum $\sum_{\ell = 1}^{N} 1 / \varphi(\ell)$ of reciprocal Euler totients up to
`N : ℕ`. -/
noncomputable def reciprocalTotientSum (N : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 N, 1 / (l.totient : ℝ)

/-- Definitional unfolding of `Nat.reciprocalTotientSum`. -/
lemma reciprocalTotientSum_def (N : ℕ) :
    reciprocalTotientSum N = ∑ l ∈ Finset.Icc 1 N, 1 / (l.totient : ℝ) := rfl

@[simp, grind =]
lemma reciprocalTotientSum_zero : reciprocalTotientSum 0 = 0 := by
  simp [reciprocalTotientSum_def]

@[simp, grind =]
lemma reciprocalTotientSum_one : reciprocalTotientSum 1 = 1 := by
  simp [reciprocalTotientSum_def]

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Recurrence for `Nat.reciprocalTotientSum` at `N + 1`. -/
lemma reciprocalTotientSum_succ (N : ℕ) :
    reciprocalTotientSum (N + 1) = reciprocalTotientSum N + 1 / ((N + 1).totient : ℝ) := by
  rw [reciprocalTotientSum_def, reciprocalTotientSum_def, Icc_one_succ,
    Finset.sum_insert (by simp), add_comm]

/-- `Nat.reciprocalTotientSum N` is always nonnegative. -/
lemma reciprocalTotientSum_nonneg (N : ℕ) : 0 ≤ reciprocalTotientSum N :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For `1 ≤ N`, `Nat.reciprocalTotientSum N` is strictly positive. -/
lemma reciprocalTotientSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < reciprocalTotientSum N := by
  rw [reciprocalTotientSum_def]
  have h1 : (1 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 N, 1 / (l.totient : ℝ) := by
    simpa using Finset.single_le_sum (f := fun l : ℕ ↦ 1 / (l.totient : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  linarith

/-- Monotonicity of `Nat.reciprocalTotientSum`. -/
lemma reciprocalTotientSum_mono : Monotone reciprocalTotientSum := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun _ _ _ ↦ by positivity

end PartialSum

/-! ### Elementary Proof of Landau's Reciprocal Totient Bound -/

section LandauBound

private lemma primeFactors_prod_of_forall_prime {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert q S hq ih =>
    have hq_p := hT q (Finset.mem_insert_self q S)
    have hS_p : ∀ p ∈ S, p.Prime := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS_p p hp).ne_zero
    rw [Finset.prod_insert hq, Nat.primeFactors_mul hq_p.ne_zero hne, hq_p.primeFactors, ih hS_p]
    ext p; simp [Finset.mem_insert]

private lemma card_divisors_prod_of_forall_prime {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).divisors.card = 2 ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert q S hq ih =>
    have hq_p := hT q (Finset.mem_insert_self q S)
    have hS_p : ∀ p ∈ S, p.Prime := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes hq_p (hS_p p hp)).mpr fun h ↦ hq (h ▸ hp)
    rw [Finset.prod_insert hq, hcop.card_divisors_mul, hq_p.divisors,
      Finset.card_pair hq_p.ne_one.symm, ih hS_p, Finset.card_insert_of_notMem hq, pow_succ']

/-- Pointwise divisor-count upper bound for the Euler totient ratio:
for every nonzero natural number `l`,
`(l : ℝ) / (l.totient : ℝ) ≤ ∑ d ∈ l.divisors, (d.divisors.card : ℝ) / (d : ℝ)`. -/
theorem div_totient_le_sum_divisors_card_div {l : ℕ} (hl : l ≠ 0) :
    (l : ℝ) / (l.totient : ℝ) ≤ ∑ d ∈ l.divisors, (d.divisors.card : ℝ) / (d : ℝ) := by
  classical
  have htot_eq : (l : ℝ) / (l.totient : ℝ) =
      ∏ p ∈ l.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have hcast : ((l.totient * ∏ p ∈ l.primeFactors, p : ℕ) : ℝ) =
        ((l * ∏ p ∈ l.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by simp [Nat.totient_mul_prod_primeFactors] :
        l.totient * ∏ p ∈ l.primeFactors, p = l * ∏ p ∈ l.primeFactors, (p - 1))
    push_cast at hcast
    have hreal : (l.totient : ℝ) * ∏ p ∈ l.primeFactors, (p : ℝ) =
        (l : ℝ) * ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
      rw [hcast]; congr 1
      exact Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    have htot_ne : (l.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl)).ne'
    have hden_ne : (∏ p ∈ l.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hden_ne]; linarith
  have hstep1 : ∏ p ∈ l.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ p ∈ l.primeFactors, (1 + 2 / (p : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by positivity) (by linarith)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
      have hmul : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + ((p : ℝ) - 2) / (p : ℝ) := by
        field_simp [hp_pos.ne']; ring
      have hnn : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) := div_nonneg (by linarith) hp_pos.le
      linarith
  have hstep2 : ∏ p ∈ l.primeFactors, (1 + 2 / (p : ℝ)) =
      ∑ T ∈ l.primeFactors.powerset, ((2 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun T _ ↦ by
      rw [Finset.prod_div_distrib, Finset.prod_const, cast_prod]
  let g : Finset ℕ → ℕ := fun T ↦ ∏ p ∈ T, p
  have hg_mem : ∀ T ∈ l.primeFactors.powerset, g T ∈ l.divisors := fun T hT ↦
    Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset T l.primeFactors id
      (Finset.mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd l), hl⟩
  have hg_inj : Set.InjOn g (l.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hpf := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_forall_prime fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp),
        primeFactors_prod_of_forall_prime fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)] at hpf
  have hstep3 : ∑ T ∈ l.primeFactors.powerset, ((2 : ℝ) ^ T.card) / ((g T : ℕ) : ℝ) =
      ∑ T ∈ l.primeFactors.powerset, ((g T).divisors.card : ℝ) / ((g T : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun T hT ↦ by
      rw [card_divisors_prod_of_forall_prime fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)]
      norm_cast
  have hstep4 : ∑ T ∈ l.primeFactors.powerset, ((g T).divisors.card : ℝ) / ((g T : ℕ) : ℝ) ≤
      ∑ d ∈ l.divisors, (d.divisors.card : ℝ) / (d : ℝ) := by
    rw [← Finset.sum_image (f := fun d : ℕ ↦ (d.divisors.card : ℝ) / (d : ℝ)) hg_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    rintro d hd; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd; exact hg_mem T hT
  exact htot_eq.trans_le (hstep1.trans (by rw [hstep2, hstep3]; exact hstep4))

/-- Bilinear divisor-convolution bound on `Finset.Icc 1 N` for nonnegative functions `f, g`. -/
private lemma sum_Icc_sum_divisors_mul_le (N : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) ≤
      (∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma fun n ↦ n.divisors
  let ψ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 / p.2)
  have hψ_maps : ∀ p ∈ S, ψ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨hn1, hnN⟩, ⟨hdvd, _⟩⟩ := hp
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩,
       Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos,
         (Nat.div_le_self p.1 p.2).trans hnN⟩⟩
  have hψ_inj : Set.InjOn ψ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ S := hp₁; have hp₂' : p₂ ∈ S := hp₂
    simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hp₁' hp₂'
    have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
    have h1 : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' hp₁'.2.1, hq, h2, Nat.mul_div_cancel' hp₂'.2.1]
    cases p₁; cases p₂; simp only at h1 h2; subst h1 h2; rfl
  calc ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d)
      = ∑ p ∈ S, f (ψ p).1 * g (ψ p).2 := by rw [Finset.sum_sigma']
    _ = ∑ q ∈ S.image ψ, f q.1 * g q.2 := by rw [Finset.sum_image hψ_inj]
    _ ≤ ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f q.1 * g q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ mul_nonneg (hf q.1) (hg q.2)
        rintro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hψ_maps p hp
    _ = (∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

/-- Elementary telescoping bound `∑ a ∈ Icc 1 N, 1 / (a : ℝ) ^ 2 ≤ 2`. -/
private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, 1 / ((a : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ a ∈ Finset.Icc 1 n, 1 / ((a : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        rw [Icc_one_succ, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by push_cast; field_simp [hr_pos.ne']; ring
        have hstep : 1 / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [hdiff]
          exact one_div_le_one_div_of_le (mul_pos hr_pos hr1_pos) (by push_cast; nlinarith)
        linarith
    have hbound := htele N (Nat.one_le_iff_ne_zero.mpr hN0)
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- Elementary bound `∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) / (d : ℝ) ^ 2 ≤ 4`. -/
private lemma sum_Icc_card_divisors_div_sq_le_four (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / ((d : ℝ) ^ 2) ≤ 4 := by
  have hrewrite : ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) / ((d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ d.divisors,
        (1 / ((a : ℝ) ^ 2)) * (1 / (((d / a : ℕ) : ℝ) ^ 2)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hterm : ∀ a ∈ d.divisors,
        (1 / ((a : ℝ) ^ 2)) * (1 / (((d / a : ℕ) : ℝ) ^ 2)) = 1 / ((d : ℝ) ^ 2) := fun a ha ↦ by
      have hmul : (a : ℝ) * ((d / a : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      calc (1 / ((a : ℝ) ^ 2)) * (1 / (((d / a : ℕ) : ℝ) ^ 2))
          = 1 / (((a : ℝ) * ((d / a : ℕ) : ℝ)) ^ 2) := by ring
        _ = 1 / ((d : ℝ) ^ 2) := by rw [hmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hrewrite]
  have hconv := sum_Icc_sum_divisors_mul_le N
    (f := fun a ↦ 1 / ((a : ℝ) ^ 2)) (g := fun b ↦ 1 / ((b : ℝ) ^ 2))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsq := sum_Icc_inv_sq_le_two N
  have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, 1 / ((a : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact hconv.trans ((mul_le_mul hsq hsq hnn (by norm_num)).trans_eq (by norm_num))

/-- Elementary harmonic sum bound `∑ m ∈ Icc 1 N, 1 / (m : ℝ) ≤ 1 + Real.log (N : ℝ)` (`1 ≤ N`). -/
private lemma sum_Icc_one_div_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
    have hdiv_eq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -(1 / ((k + 1 : ℕ) : ℝ)) + 1 := by
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [← hdiv_eq] at hexp
    have hlog := Real.log_le_log (_root_.div_pos hk_pos hk1_pos) hexp
    rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
    linarith

/-- Landau's explicit upper bound for reciprocal totient partial sums:
for every `N ≥ 1`, `reciprocalTotientSum N ≤ 4 * (1 + Real.log (N : ℝ))`. -/
theorem reciprocalTotientSum_le {N : ℕ} (hN : 1 ≤ N) :
    reciprocalTotientSum N ≤ 4 * (1 + Real.log (N : ℝ)) := by
  have hstep1 : reciprocalTotientSum N ≤
      ∑ l ∈ Finset.Icc 1 N,
        ∑ d ∈ l.divisors, ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * (1 / (((l / d : ℕ) : ℝ))) := by
    rw [reciprocalTotientSum_def]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hdiv : 1 / (l.totient : ℝ) = ((l : ℝ) / (l.totient : ℝ)) / (l : ℝ) := by
      field_simp [hl_pos.ne']
    rw [hdiv]
    calc ((l : ℝ) / (l.totient : ℝ)) / (l : ℝ)
        ≤ (∑ d ∈ l.divisors, (d.divisors.card : ℝ) / (d : ℝ)) / (l : ℝ) :=
          div_le_div_of_nonneg_right (div_totient_le_sum_divisors_card_div (by omega)) hl_pos.le
      _ = ∑ d ∈ l.divisors, ((d.divisors.card : ℝ) / (d : ℝ)) / (l : ℝ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ = ∑ d ∈ l.divisors,
            ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * (1 / (((l / d : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_dvd := Nat.dvd_of_mem_divisors hd
          have hd_pos := Nat.pos_of_mem_divisors hd
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hq_ne : ((l / d : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hl1 hd_dvd) hd_pos).ne'
          have hmul : (d : ℝ) * ((l / d : ℕ) : ℝ) = (l : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hd_dvd
          rw [← hmul]; field_simp [hd_ne, hq_ne]
  have hstep2 := sum_Icc_sum_divisors_mul_le N
    (f := fun d ↦ (d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) (g := fun m ↦ 1 / (m : ℝ))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact hstep1.trans (hstep2.trans (mul_le_mul (sum_Icc_card_divisors_div_sq_le_four N)
    (sum_Icc_one_div_le_one_add_log hN) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)))

/-- Landau's explicit upper bound in `log (exp 1 * N)` form:
for every `N ≥ 1`, `reciprocalTotientSum N ≤ 4 * Real.log (Real.exp 1 * (N : ℝ))`. -/
theorem reciprocalTotientSum_le_mul_log_exp_mul {N : ℕ} (hN : 1 ≤ N) :
    reciprocalTotientSum N ≤ 4 * Real.log (Real.exp 1 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Real.log (Real.exp 1 * (N : ℝ)) = 1 + Real.log (N : ℝ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) hN_ne, Real.log_exp]
  rw [hlog]
  exact reciprocalTotientSum_le hN

/-- Real-cutoff Landau upper bound: for every `x ≥ 1`,
`∑ l ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (l.totient : ℝ) ≤ 4 * Real.log (Real.exp 1 * x)`. -/
theorem sum_Icc_inv_totient_floor_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ l ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (l.totient : ℝ) ≤ 4 * Real.log (Real.exp 1 * x) := by
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hfloor_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr hfloor1
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  calc ∑ l ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (l.totient : ℝ)
      = reciprocalTotientSum ⌊x⌋₊ := (reciprocalTotientSum_def ⌊x⌋₊).symm
    _ ≤ 4 * Real.log (Real.exp 1 * (⌊x⌋₊ : ℝ)) :=
        reciprocalTotientSum_le_mul_log_exp_mul hfloor1
    _ ≤ 4 * Real.log (Real.exp 1 * x) := by
        gcongr

/-- Existential form of Landau's bound: there exists `c > 0` such that for all `x ≥ 1`,
`∑ l ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (l.totient : ℝ) ≤ c * Real.log (Real.exp 1 * x)`. -/
theorem exists_const_sum_Icc_inv_totient_floor_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {x : ℝ}, 1 ≤ x →
      ∑ l ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (l.totient : ℝ) ≤ c * Real.log (Real.exp 1 * x) :=
  ⟨4, by norm_num, fun hx ↦ sum_Icc_inv_totient_floor_le hx⟩

end LandauBound

/-! ### Concrete Witnesses -/

section Witnesses

/-- Strict supermultiplicativity witness at `a = b = 2`: `φ(2) * φ(2) = 1 < 2 = φ(4)`. -/
theorem totient_mul_lt_two_two : Nat.totient 2 * Nat.totient 2 < Nat.totient (2 * 2) := by
  decide

/-- Concrete partial-sum witness at `N = 4`: `reciprocalTotientSum 4 = 1 + 1 + 1/2 + 1/2 = 3`. -/
theorem reciprocalTotientSum_four : reciprocalTotientSum 4 = 3 := by
  rw [reciprocalTotientSum_succ, reciprocalTotientSum_succ, reciprocalTotientSum_succ,
    reciprocalTotientSum_one]
  have h2 : Nat.totient 2 = 1 := by decide
  have h3 : Nat.totient 3 = 2 := by decide
  have h4 : Nat.totient 4 = 2 := by decide
  rw [h2, h3, h4]
  norm_num

end Witnesses

end Nat
