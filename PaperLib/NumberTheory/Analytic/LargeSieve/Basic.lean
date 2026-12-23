module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Well-Spaced Frequencies, Sifted Sets, and Gallagher's Sobolev–Fourier Inequality

This module establishes the foundational definitions and analytic core for the large sieve:

- **Well-spaced frequencies, sifted sets, and progression prime counts**: `IsWellSpacedModOne`,
  `IsSiftedUpTo`, `largeSieveDenom`, and `primeCountMod`, with nontrivial positive/negative
  witnesses (`exists_isWellSpacedModOne_fin_two`, `exists_not_isWellSpacedModOne_fin_two`,
  `exists_isSiftedUpTo`, `exists_not_isSiftedUpTo`).
- **Gallagher's Sobolev–Fourier inequality**: `gallagher_sobolev_fourier` for $C^1$ functions with
  $1$-periodic modulus and derivative modulus at $\delta$-well-spaced frequencies modulo $1$.

## Main declarations

- `LargeSieve.IsWellSpacedModOne`, `LargeSieve.IsSiftedUpTo`, `LargeSieve.largeSieveDenom`,
  `LargeSieve.primeCountMod`.
- `LargeSieve.gallagher_sobolev_fourier`.
-/

public section

open scoped Finset

namespace LargeSieve

/-! ### Well-spaced frequencies, sifted sets, and progression prime counts -/

/-- A family $\alpha : \iota \to \mathbb{R}$ is $\delta$-well-spaced modulo $1$ if
$\|\alpha_i - \alpha_j\| \ge \delta$ for all distinct indices $i \ne j$. -/
def IsWellSpacedModOne {ι : Type*} (δ : ℝ) (α : ι → ℝ) : Prop :=
  Pairwise fun i j ↦ δ ≤ Real.distInt (α i - α j)

/-- Definitional equality for `LargeSieve.IsWellSpacedModOne`. -/
theorem isWellSpacedModOne_def {ι : Type*} (δ : ℝ) (α : ι → ℝ) :
    IsWellSpacedModOne δ α = Pairwise fun i j ↦ δ ≤ Real.distInt (α i - α j) := by rfl

/-- Explicit pairwise characterization of `LargeSieve.IsWellSpacedModOne`. -/
@[simp, grind =]
theorem isWellSpacedModOne_iff {ι : Type*} {δ : ℝ} {α : ι → ℝ} :
    IsWellSpacedModOne δ α ↔ ∀ ⦃i j : ι⦄, i ≠ j → δ ≤ Real.distInt (α i - α j) := by rfl

/-- Monotonicity of `LargeSieve.IsWellSpacedModOne` in the spacing parameter $\delta$. -/
theorem IsWellSpacedModOne.mono {ι : Type*} {δ₁ δ₂ : ℝ} {α : ι → ℝ}
    (h : IsWellSpacedModOne δ₂ α) (hδ : δ₁ ≤ δ₂) : IsWellSpacedModOne δ₁ α :=
  fun _ _ hij ↦ hδ.trans (h hij)

/-- Precomposition with an injective index map preserves `LargeSieve.IsWellSpacedModOne`. -/
theorem IsWellSpacedModOne.comp_injective {ι κ : Type*} {δ : ℝ} {α : ι → ℝ}
    (h : IsWellSpacedModOne δ α) {f : κ → ι} (hf : Function.Injective f) :
    IsWellSpacedModOne δ (α ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

private lemma half_le_distInt_half : (1 / 2 : ℝ) ≤ Real.distInt (1 / 2) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (1 / 2)
  have h1 : (1 : ℝ) ≤ |(1 : ℝ) - 2 * (m : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
  rw [hm, show (1 / 2 : ℝ) - (m : ℝ) = ((1 : ℝ) - 2 * (m : ℝ)) / 2 by ring, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- Non-vacuity witness: $(0, 1/2)$ on `Fin 2` is $(1/2)$-well-spaced modulo $1$. -/
theorem exists_isWellSpacedModOne_fin_two :
    ∃ α : Fin 2 → ℝ, IsWellSpacedModOne (1 / 2) α := by
  refine ⟨fun i ↦ (i.val : ℝ) / 2, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using half_le_distInt_half
  · simpa using half_le_distInt_half
  · exact absurd rfl hij

/-- Non-tautology witness: the constant family $0$ on `Fin 2` fails $(1/2)$-well-spacing modulo
$1$. -/
theorem exists_not_isWellSpacedModOne_fin_two :
    ∃ α : Fin 2 → ℝ, ¬ IsWellSpacedModOne (1 / 2) α := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  simp only [sub_self, Real.distInt_zero] at h01; linarith

/-- A finite subset $A \subseteq \mathbb{Z}$ is $\omega$-sifted up to $Q$ on $(M, M + N]$ if
$A \subseteq (M, M + N]$ and for every prime $p \le Q$ we have $\omega(p) < p$ and at least
$\omega(p)$ residue classes in $\mathbb{Z}/p\mathbb{Z}$ avoid $A \bmod p$. -/
def IsSiftedUpTo (M : ℤ) (N Q : ℕ) (ω : ℕ → ℕ) (A : Finset ℤ) : Prop :=
  (∀ n ∈ A, n ∈ Finset.Ioc M (M + N)) ∧
    ∀ p ≤ Q, p.Prime → ω p < p ∧ ω p ≤ Nat.card {h : ZMod p // ∀ n ∈ A, (n : ZMod p) ≠ h}

/-- Definitional equality for `LargeSieve.IsSiftedUpTo`. -/
theorem isSiftedUpTo_def (M : ℤ) (N Q : ℕ) (ω : ℕ → ℕ) (A : Finset ℤ) :
    IsSiftedUpTo M N Q ω A = ((∀ n ∈ A, n ∈ Finset.Ioc M (M + N)) ∧
      ∀ p ≤ Q, p.Prime → ω p < p ∧ ω p ≤ Nat.card {h : ZMod p // ∀ n ∈ A, (n : ZMod p) ≠ h}) := by
  rfl

/-- Equivalence expansion of `LargeSieve.IsSiftedUpTo`. -/
@[simp, grind =]
theorem isSiftedUpTo_iff {M : ℤ} {N Q : ℕ} {ω : ℕ → ℕ} {A : Finset ℤ} :
    IsSiftedUpTo M N Q ω A ↔ (∀ n ∈ A, n ∈ Finset.Ioc M (M + N)) ∧
      ∀ p ≤ Q, p.Prime → ω p < p ∧ ω p ≤ Nat.card {h : ZMod p // ∀ n ∈ A, (n : ZMod p) ≠ h} := by
  rfl

/-- For nonzero $p$, `LargeSieve.IsSiftedUpTo` bounds `#{h : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ h}`
from below by $\omega(p)$. -/
theorem IsSiftedUpTo.omega_le_card_filter {M : ℤ} {N Q p : ℕ} [NeZero p] {ω : ℕ → ℕ}
    {A : Finset ℤ} (hA : IsSiftedUpTo M N Q ω A) (hpQ : p ≤ Q) (hp : p.Prime) :
    ω p ≤ #{h : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ h} := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using (hA.2 p hpQ hp).2

/-- Non-vacuity witness: $\{1, 3\} \subseteq (0, 4]$ is $1$-sifted up to $3$. -/
theorem exists_isSiftedUpTo :
    ∃ A : Finset ℤ, #A = 2 ∧ IsSiftedUpTo 0 4 3 (fun _ ↦ 1) A := by
  refine ⟨{1, 3}, by decide, ⟨by decide, fun p hpQ hp ↦ ?_⟩⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp.two_le, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain rfl | rfl : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  · exact Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  · exact Finset.one_le_card.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩

/-- Non-tautology witness: $\{1, 2\} \subseteq (0, 4]$ is not $1$-sifted up to $2$ because it
covers every residue class modulo $2$. -/
theorem exists_not_isSiftedUpTo :
    ∃ A : Finset ℤ, #A = 2 ∧ (∀ n ∈ A, n ∈ Finset.Ioc (0 : ℤ) 4) ∧
      ¬ IsSiftedUpTo 0 4 2 (fun _ ↦ 1) A := by
  refine ⟨{1, 2}, by decide, by decide, fun h ↦ ?_⟩
  have h2 := h.omega_le_card_filter (p := 2) le_rfl Nat.prime_two
  have h0 : #{h : ZMod 2 | ∀ n ∈ ({1, 2} : Finset ℤ), (n : ZMod 2) ≠ h} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; push Not; fin_cases x <;> [exact ⟨2, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩]
  omega

/-- The large-sieve denominator
$L(Q; \omega) = \sum_{1 \le q \le Q,\, \mu(q) \ne 0} \prod_{p \mid q} \omega(p)/(p - \omega(p))$. -/
noncomputable def largeSieveDenom (Q : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)

/-- Definitional equality for `LargeSieve.largeSieveDenom`. -/
theorem largeSieveDenom_def (Q : ℕ) (ω : ℕ → ℕ) :
    largeSieveDenom Q ω = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) := by rfl

/-- At threshold $Q = 0$, the large-sieve denominator `LargeSieve.largeSieveDenom` vanishes. -/
@[simp, grind =]
theorem largeSieveDenom_zero (ω : ℕ → ℕ) : largeSieveDenom 0 ω = 0 := by simp [largeSieveDenom]

/-- When $Q \ge 1$ and $\omega(p) < p$ for every prime $p \le Q$, the $q = 1$ summand gives
$1 \le L(Q; \omega)$. -/
theorem one_le_largeSieveDenom {Q : ℕ} (hQ : 1 ≤ Q) {ω : ℕ → ℕ}
    (hω : ∀ p ≤ Q, p.Prime → ω p < p) :
    1 ≤ largeSieveDenom Q ω := by
  rw [largeSieveDenom_def]
  have hle := Finset.single_le_sum
    (f := fun q : ℕ ↦ ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)) (fun q hq ↦ ?_)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩)
  · simpa using hle
  · refine Finset.prod_nonneg fun p hp ↦ div_nonneg (Nat.cast_nonneg _) ?_
    have hlt : (ω p : ℝ) < p := by
      exact_mod_cast hω p ((Nat.le_of_mem_primeFactors hp).trans
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2) (Nat.prime_of_mem_primeFactors hp)
    linarith

/-- Arithmetic-progression prime-counting function
$\pi(x; k, a) = \#\{1 \le p \le \lfloor x \rfloor : p \text{ prime},\ p \equiv a \pmod k\}$. -/
noncomputable def primeCountMod (k : ℕ) (a : ZMod k) (x : ℝ) : ℕ :=
  #{p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod k) = a}

/-- Definitional equality for `LargeSieve.primeCountMod`. -/
theorem primeCountMod_def (k : ℕ) (a : ZMod k) (x : ℝ) :
    primeCountMod k a x = #{p ∈ Finset.Icc 1 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod k) = a} := by rfl

/-- For $x < 2$, `LargeSieve.primeCountMod` vanishes since no prime is at most $\lfloor x \rfloor$.
-/
@[simp, grind =]
theorem primeCountMod_of_lt_two {k : ℕ} (a : ZMod k) {x : ℝ} (hx : x < 2) :
    primeCountMod k a x = 0 := by
  rw [primeCountMod_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp; rw [Finset.mem_Icc] at hp
  have hfl : ⌊x⌋₊ < 2 := by
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [Nat.floor_eq_zero.mpr (hx0.trans zero_lt_one)]; omega
    · exact (Nat.floor_lt hx0).mpr (by exact_mod_cast hx)
  exact fun ⟨hp_p, _⟩ ↦ absurd (hp_p.two_le.trans hp.2) (by omega)

/-- Monotonicity of `LargeSieve.primeCountMod` in the upper threshold $x$. -/
theorem primeCountMod_mono {k : ℕ} (a : ZMod k) {x y : ℝ} (hxy : x ≤ y) :
    primeCountMod k a x ≤ primeCountMod k a y := by
  rw [primeCountMod_def, primeCountMod_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-! ### Gallagher's Sobolev–Fourier inequality -/

private lemma integral_mul_le_rpow_half_mul_rpow_half {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t) :
    ∫ t in (0 : ℝ)..1, f t * g t ≤
      (∫ t in (0 : ℝ)..1, f t ^ 2) ^ (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..1, g t ^ 2) ^ (1 / 2 : ℝ) := by
  have hm : ∀ {h : ℝ → ℝ}, Continuous h →
      MeasureTheory.MemLp h (ENNReal.ofReal 2) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    intro h hh
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hh.continuousOn
    refine MeasureTheory.memLp_of_bounded (a := -C) (b := C) ?_ hh.aestronglyMeasurable _
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      abs_le.mp (by simpa using hC x (Set.Ioc_subset_Icc_self hx))
  simp only [intervalIntegral.integral_of_le zero_le_one, ← Real.rpow_two]
  exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall hg_nn)
    (hm hf_cont) (hm hg_cont)

private lemma local_gallagher_bound {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    ‖F x‖ ^ 2 ≤
      δ⁻¹ * (∫ t in (x - δ / 2)..(x + δ / 2), ‖F t‖ ^ 2) +
        ∫ t in (x - δ / 2)..(x + δ / 2), ‖F t‖ * ‖deriv F t‖ := by
  set h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ0
  set g : ℝ → ℝ := fun t ↦ ‖F t‖ ^ 2
  have hg_cd : ContDiff ℝ 1 g := ContDiff.norm_sq ℂ hF
  have hg_cont : Continuous g := hg_cd.continuous
  have hg'_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv g t) t :=
    fun t ↦ (hg_cd.differentiable one_ne_zero t).hasDerivAt
  have hg'_le : ∀ t : ℝ, |deriv g t| ≤ 2 * (‖F t‖ * ‖deriv F t‖) := fun t ↦ by
    rw [(HasDerivAt.norm_sq ((hF.differentiable one_ne_zero t).hasDerivAt)).deriv,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F t) (deriv F t)) zero_le_two
  have hw_cont : Continuous fun t ↦ ‖F t‖ * ‖deriv F t‖ :=
    (continuous_norm.comp hF.continuous).mul (continuous_norm.comp (hF.continuous_deriv le_rfl))
  set U : ℝ → ℝ := fun t ↦ g t + 2 * h * (‖F t‖ * ‖deriv F t‖)
  have hU_cont : Continuous U := hg_cont.add (continuous_const.mul hw_cont)
  have hleft : h * g x ≤ ∫ t in (x - h)..x, U t := by
    have hd1 : ∀ t ∈ Set.uIcc (x - h) x,
        HasDerivAt (fun s ↦ (s - (x - h)) * g s) (g t + (t - (x - h)) * deriv g t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - (x - h)) 1 t := (hasDerivAt_id t).sub_const (x - h)
      convert hlin.mul (hg_deriv t) using 1; ring
    have hint1 : IntervalIntegrable (fun t ↦ g t + (t - (x - h)) * deriv g t)
        MeasureTheory.volume (x - h) x :=
      (hg_cont.add ((continuous_id.sub continuous_const).mul hg'_cont)).intervalIntegrable _ _
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint1
    have hm1 := intervalIntegral.integral_mono_on (by linarith) hint1
      (hU_cont.intervalIntegrable _ _) fun t ht ↦ by
        have h1 : (t - (x - h)) * deriv g t ≤ h * |deriv g t| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [ht.1])).trans
            (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _))
        dsimp [U]; linarith [mul_le_mul_of_nonneg_left (hg'_le t) hh_pos.le]
    linarith [show (x - (x - h)) * g x - (x - h - (x - h)) * g (x - h) = h * g x by ring]
  have hright : h * g x ≤ ∫ t in x..(x + h), U t := by
    have hd2 : ∀ t ∈ Set.uIcc x (x + h),
        HasDerivAt (fun s ↦ -(x + h - s) * g s) (g t - (x + h - t) * deriv g t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(x + h - s)) (-(-1)) t :=
        ((hasDerivAt_id t).const_sub (x + h)).neg
      convert hlin.mul (hg_deriv t) using 1; ring
    have hint2 : IntervalIntegrable (fun t ↦ g t - (x + h - t) * deriv g t)
        MeasureTheory.volume x (x + h) :=
      (hg_cont.sub ((continuous_const.sub continuous_id).mul hg'_cont)).intervalIntegrable _ _
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint2
    have hm2 := intervalIntegral.integral_mono_on (by linarith) hint2
      (hU_cont.intervalIntegrable _ _) fun t ht ↦ by
        have h2 : -((x + h - t) * deriv g t) ≤ h * |deriv g t| := by
          rw [show -((x + h - t) * deriv g t) = (x + h - t) * (-deriv g t) by ring]
          exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith [ht.2])).trans
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _))
        dsimp [U]; linarith [mul_le_mul_of_nonneg_left (hg'_le t) hh_pos.le]
    linarith [show -(x + h - (x + h)) * g (x + h) - -(x + h - x) * g x = h * g x by ring]
  have hcomb : δ * g x ≤ (∫ t in (x - h)..(x + h), g t) +
      δ * ∫ t in (x - h)..(x + h), ‖F t‖ * ‖deriv F t‖ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hU_cont.intervalIntegrable (x - h) x) (hU_cont.intervalIntegrable x (x + h))
    have hsplit : ∫ t in (x - h)..(x + h), U t = (∫ t in (x - h)..(x + h), g t) +
        δ * ∫ t in (x - h)..(x + h), ‖F t‖ * ‖deriv F t‖ := by
      dsimp [U]; rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
        ((hw_cont.intervalIntegrable _ _).const_mul (2 * h)),
        intervalIntegral.integral_const_mul, show (2 * h : ℝ) = δ by dsimp [h]; ring]
    linarith [show δ * g x = h * g x + h * g x by dsimp [h]; ring]
  have hdiv := (le_div_iff₀' hδ0).mpr hcomb
  rwa [add_div, mul_div_cancel_left₀ _ hδ0.ne', div_eq_inv_mul] at hdiv

private lemma wrapped_interval_integral_eq {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (α₀ : ℝ) :
    ∫ t in (α₀ - δ / 2)..(α₀ + δ / 2), w t =
      ∫ u in {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α₀) < δ / 2}, w u := by
  set h : ℝ := δ / 2
  set D : Set ℝ := {u : ℝ | Real.distInt (u - α₀) < h}
  have hmeas_D : MeasurableSet D :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.distInt (u - α₀)).measurable measurableSet_Iio
  set φ : ℝ → ℝ := D.indicator w
  have hφ_per : Function.Periodic φ 1 := fun u ↦ by
    have hd : Real.distInt (u + 1 - α₀) = Real.distInt (u - α₀) := by
      rw [show u + 1 - α₀ = (u - α₀) + 1 by ring, Real.distInt_add_one]
    simp [φ, D, Set.indicator_apply, hd, hw_per u]
  have hφ_shift : ∫ u in (0 : ℝ)..1, φ u = ∫ u in (α₀ - h)..(α₀ - h + 1), φ u := by
    simpa [zero_add] using hφ_per.intervalIntegral_add_eq 0 (α₀ - h)
  have hinter : Set.Ioo (α₀ - h) (α₀ - h + 1) ∩ D = Set.Ioo (α₀ - h) (α₀ + h) := by
    ext u; simp only [D, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hu1, hu2⟩, hd⟩ ↦ ⟨hu1, ?_⟩,
      fun ⟨hu1, hu2⟩ ↦ ⟨⟨hu1, by dsimp [h] at *; linarith⟩, ?_⟩⟩
    · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (u - α₀)
      have habs := abs_lt.mp (hk ▸ hd)
      have hk_le : k ≤ 0 := by
        by_contra! hc; dsimp [h] at *; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hc]
      have hk_ge : (0 : ℤ) ≤ k := by
        by_contra! hc
        dsimp [h] at *; linarith [show (k : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hc]
      obtain rfl : k = 0 := by omega
      simp only [Int.cast_zero, sub_zero] at habs; linarith
    · refine (Real.distInt_le_abs_sub_int (u - α₀) 0).trans_lt ?_
      rw [Int.cast_zero, sub_zero, abs_lt]; exact ⟨by linarith, by linarith⟩
  calc ∫ t in (α₀ - h)..(α₀ + h), w t
      = ∫ u in Set.Ioo (α₀ - h) (α₀ + h), w u := by
          rw [intervalIntegral.integral_of_le (by dsimp [h]; linarith),
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    _ = ∫ u in (α₀ - h)..(α₀ - h + 1), φ u := by
          rw [← hinter, ← MeasureTheory.setIntegral_indicator hmeas_D,
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith)]
    _ = ∫ u in (0 : ℝ)..1, φ u := hφ_shift.symm
    _ = ∫ u in {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α₀) < h}, w u := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
            MeasureTheory.setIntegral_indicator hmeas_D]
          rfl

private lemma sum_integral_le_of_isWellSpacedModOne {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) (hw_per : Function.Periodic w 1) :
    ∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), w t ≤ ∫ t in (0 : ℝ)..1, w t := by
  set S : ι → Set ℝ := fun i ↦ {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α i) < δ / 2}
  have hS_sub : ∀ i, S i ⊆ Set.Ico 0 1 := fun _ _ h ↦ h.1
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ measurableSet_Ico.inter
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.distInt (u - α i)).measurable measurableSet_Iio)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.mpr fun u hui huj ↦ by
      have hspac := hα hij
      have hui2 : Real.distInt (u - α i) < δ / 2 := hui.2
      have huj2 : Real.distInt (u - α j) < δ / 2 := huj.2
      have htri : Real.distInt (α i - α j) ≤
          Real.distInt (u - α i) + Real.distInt (u - α j) := by
        rw [← Real.distInt_sub_comm (α i) u]; exact Real.distInt_sub_le (α i) u (α j)
      linarith
  have hw_Ico : MeasureTheory.IntegrableOn w (Set.Ico 0 1) :=
    (hw_cont.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  simp_rw [fun i ↦ wrapped_interval_integral_eq hw_per hδ0 hδ1 (α i)]
  rw [← MeasureTheory.integral_iUnion_fintype hS_meas hS_disj (fun i ↦ hw_Ico.mono_set (hS_sub i))]
  have hmono := MeasureTheory.setIntegral_mono_set hw_Ico (Filter.Eventually.of_forall hw_nn)
    (Filter.Eventually.of_forall fun _ hu ↦ by
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩; exact hS_sub i hi)
  rwa [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hmono

/-- **Gallagher's Sobolev–Fourier inequality**: for any $\delta$-well-spaced family
$(\alpha_i)_{i \in \iota}$ modulo $1$ with $\delta \in (0, 1]$ and any $C^1$ function
$F : \mathbb{R} \to \mathbb{C}$ whose modulus and derivative modulus are $1$-periodic,
$\sum_i \|F(\alpha_i)\|^2 \le \delta^{-1} \int_0^1 \|F\|^2 +
(\int_0^1 \|F\|^2)^{1/2} (\int_0^1 \|F'\|^2)^{1/2}$. -/
theorem gallagher_sobolev_fourier {ι : Type*} [Fintype ι] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : ∀ t : ℝ, ‖F (t + 1)‖ = ‖F t‖) (hper' : ∀ t : ℝ, ‖deriv F (t + 1)‖ = ‖deriv F t‖) :
    ∑ i : ι, ‖F (α i)‖ ^ 2 ≤
      δ⁻¹ * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) +
        (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ t in (0 : ℝ)..1, ‖deriv F t‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hloc : ∑ i : ι, ‖F (α i)‖ ^ 2 ≤
      δ⁻¹ * (∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), ‖F t‖ ^ 2) +
        ∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), ‖F t‖ * ‖deriv F t‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ local_gallagher_bound hF hδ0 (α i)
  have hF_c := continuous_norm.comp hF.continuous
  have hF'_c := continuous_norm.comp (hF.continuous_deriv le_rfl)
  have hsum1 := sum_integral_le_of_isWellSpacedModOne hδ0 hδ1 hα (hF_c.pow 2)
    (fun _ ↦ sq_nonneg _) (fun t ↦ by simp [hper t])
  have hsum2 := sum_integral_le_of_isWellSpacedModOne hδ0 hδ1 hα (hF_c.mul hF'_c)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun t ↦ by simp [hper t, hper' t])
  have hcs := integral_mul_le_rpow_half_mul_rpow_half (f := fun t ↦ ‖F t‖)
    (g := fun t ↦ ‖deriv F t‖) hF_c hF'_c (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  exact hloc.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hδ0.le))
    hsum2).trans (add_le_add_right hcs _))

end LargeSieve
