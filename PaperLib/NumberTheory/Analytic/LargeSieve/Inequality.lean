module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Additive, Rational, Multiplicative, and Bilinear Large Sieve Inequalities

This module establishes the additive, Farey-rational, primitive-multiplicative, and bilinear large
sieve inequalities from Gallagher's Sobolev–Fourier inequality:

- **Additive and rational large sieve**: `additive_large_sieve` for $\delta$-well-spaced
  frequencies modulo $1$ and `farey_large_sieve` for reduced Farey fractions $a/q$ with
  $1 \le q \le Q$.
- **Multiplicative and bilinear large sieve**: `multiplicative_large_sieve` for primitive
  Dirichlet character sums via Gauss sums and character orthogonality, together with the
  Cauchy–Schwarz dispersion bound `bilinear_large_sieve`.

## Main declarations

- `DirichletCharacter.instDecidablePredIsPrimitive`.
- `LargeSieve.additive_large_sieve`, `LargeSieve.farey_large_sieve`,
  `LargeSieve.multiplicative_large_sieve`, `LargeSieve.bilinear_large_sieve`.
-/

public section

open scoped Finset

namespace DirichletCharacter

/-- Decidability of `DirichletCharacter.IsPrimitive` via conductor comparison. -/
noncomputable scoped instance instDecidablePredIsPrimitive
    {R : Type*} [CommMonoidWithZero R] {n : ℕ} :
    DecidablePred (fun χ : DirichletCharacter R n ↦ χ.IsPrimitive) :=
  fun χ ↦ decidable_of_iff (χ.conductor = n) (isPrimitive_def χ).symm

end DirichletCharacter

open scoped DirichletCharacter

namespace LargeSieve

/-! ### Additive, rational, multiplicative, and bilinear large sieve inequalities -/

private lemma integral_stdExp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, CircleMethod.stdExp ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c⁻¹ * CircleMethod.stdExp ((k : ℝ) * s))
          (CircleMethod.stdExp ((k : ℝ) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h3 := ((CircleMethod.hasDerivAt_stdExp ((k : ℝ) * t)).scomp t h1).const_mul c⁻¹
      have hval : c⁻¹ * ((k : ℝ) • (2 * Real.pi * Complex.I * CircleMethod.stdExp ((k : ℝ) * t))) =
          CircleMethod.stdExp ((k : ℝ) * t) := by
        rw [Complex.real_smul, Complex.ofReal_intCast,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp ((k : ℝ) * t)) =
            c * CircleMethod.stdExp ((k : ℝ) * t) by dsimp [c]; ring,
          inv_mul_cancel_left₀ hc_ne]
      rwa [hval] at h3
    have hcont : Continuous fun t : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      mul_one, mul_zero, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero, sub_self]

private lemma integral_norm_shiftedStdExp_sum_sq (I : Finset ℤ) (d : ℤ → ℂ) (μ₀ : ℝ) :
    ∫ t in (0 : ℝ)..1, ‖∑ n ∈ I, d n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t)‖ ^ 2 =
      ∑ n ∈ I, ‖d n‖ ^ 2 := by
  have hG_sq : (fun t : ℝ ↦ ‖∑ n ∈ I, d n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t)‖ ^ 2) =
      fun t ↦ Complex.reCLM (∑ n ∈ I, ∑ m ∈ I,
        d n * star (d m) * CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t)) := funext fun t ↦ by
    have hexp : ((‖∑ n ∈ I, d n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ I, ∑ m ∈ I, d n * star (d m) * CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul, CircleMethod.star_stdExp,
        show (d n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t)) *
            (CircleMethod.stdExp (-(((m : ℝ) - μ₀) * t)) * star (d m)) =
          d n * star (d m) * (CircleMethod.stdExp (-(((m : ℝ) - μ₀) * t)) *
            CircleMethod.stdExp (((n : ℝ) - μ₀) * t)) by ring,
        ← CircleMethod.stdExp_add]
      congr 2; push_cast; ring
    have hre := congrArg Complex.re hexp; rwa [Complex.ofReal_re] at hre
  have hC_cont : Continuous fun t : ℝ ↦
      ∑ n ∈ I, ∑ m ∈ I, d n * star (d m) * CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t) := by
    fun_prop
  rw [hG_sq, Complex.reCLM.intervalIntegral_comp_comm
    (hC_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
  have hsum_int : ∫ t in (0 : ℝ)..1,
      (∑ n ∈ I, ∑ m ∈ I, d n * star (d m) * CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t)) =
      ∑ n ∈ I, ((‖d n‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · trans ∑ m ∈ I, d n * star (d m) * (if n - m = 0 then (1 : ℂ) else 0)
        · exact Finset.sum_congr rfl fun m _ ↦ by
            rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul]
        · rw [Finset.sum_eq_single n]
          · simp only [sub_self, ↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj']
            norm_cast
          · intro m _ hmn; simp [sub_ne_zero.mpr (Ne.symm hmn)]
          · intro hnot; exact absurd hn hnot
      · intro m _
        exact (by fun_prop : Continuous fun t : ℝ ↦ d n * star (d m) *
          CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t)).intervalIntegrable 0 1
    · intro n _
      exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ m ∈ I, d n * star (d m) *
        CircleMethod.stdExp (((n - m : ℤ) : ℝ) * t)).intervalIntegrable 0 1
  rw [hsum_int]
  change (∑ n ∈ I, ((‖d n‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- **Additive large sieve inequality**: for any $\delta$-well-spaced family
$(\alpha_i)_{i \in \iota}$ modulo $1$ ($\delta \in (0, 1]$) and any trigonometric polynomial
$S_c(M, N; \alpha)$ ($N \ge 1$),
$\sum_i |S_c(M, N; \alpha_i)|^2 \le (\delta^{-1} + \pi(N - 1)) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem additive_large_sieve {ι : Type*} [Fintype ι] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) (c : ℤ → ℂ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2 ≤
      (δ⁻¹ + Real.pi * ((N : ℝ) - 1)) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  set I : Finset ℤ := Finset.Ioc M (M + N)
  set μ₀ : ℝ := (M : ℝ) + ((N : ℝ) + 1) / 2
  set F : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (-μ₀ * t) * CircleMethod.trigPoly c M N t
  have hF_sum : ∀ t : ℝ, F t = ∑ n ∈ I, c n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t) := fun t ↦ by
    dsimp [F, I]; rw [CircleMethod.trigPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_left_comm, ← CircleMethod.stdExp_add]; congr 2; ring
  have hF_norm : ∀ t : ℝ, ‖F t‖ = ‖CircleMethod.trigPoly c M N t‖ := fun t ↦ by
    dsimp [F]; rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
  set d' : ℤ → ℂ := fun n ↦ c n * (2 * Real.pi * Complex.I * (((n : ℝ) - μ₀) : ℝ))
  set F' : ℝ → ℂ := fun t ↦ ∑ n ∈ I, d' n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    rw [funext hF_sum]
    simpa [Finset.sum_fn] using HasDerivAt.sum fun n (_ : n ∈ I) ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - μ₀) * s) ((n : ℝ) - μ₀) t := by
        simpa using (hasDerivAt_id t).const_mul ((n : ℝ) - μ₀)
      have h3 := ((CircleMethod.hasDerivAt_stdExp (((n : ℝ) - μ₀) * t)).scomp t h1).const_mul (c n)
      rwa [Complex.real_smul, show c n * ((((n : ℝ) - μ₀ : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (((n : ℝ) - μ₀) * t))) =
          d' n * CircleMethod.stdExp (((n : ℝ) - μ₀) * t) by dsimp [d']; ring] at h3
  have hderiv_eq : deriv F = F' := funext fun t ↦ (hF_deriv t).deriv
  have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_deriv t).differentiableAt, by rw [hderiv_eq]; dsimp [F']; fun_prop⟩
  have hper : ∀ t : ℝ, ‖F (t + 1)‖ = ‖F t‖ := fun t ↦ by
    rw [hF_norm, hF_norm, CircleMethod.trigPoly_periodic c M N t]
  have hper' : ∀ t : ℝ, ‖deriv F (t + 1)‖ = ‖deriv F t‖ := fun t ↦ by
    rw [hderiv_eq, show F' (t + 1) = CircleMethod.stdExp (-μ₀) * F' t by
      dsimp [F']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show ((n : ℝ) - μ₀) * (t + 1) = (-μ₀ + ((n : ℝ) - μ₀) * t) + (n : ℝ) by ring,
        CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add]; ring,
      norm_mul, CircleMethod.norm_stdExp, one_mul]
  have hint_F : ∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2 = ∑ n ∈ I, ‖c n‖ ^ 2 := by
    simp_rw [hF_sum]; exact integral_norm_shiftedStdExp_sum_sq I c μ₀
  have hint_F' : ∫ t in (0 : ℝ)..1, ‖deriv F t‖ ^ 2 ≤
      (Real.pi * ((N : ℝ) - 1)) ^ 2 * ∑ n ∈ I, ‖c n‖ ^ 2 := by
    rw [hderiv_eq]; dsimp [F']; rw [integral_norm_shiftedStdExp_sum_sq I d' μ₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_b := Finset.mem_Ioc.mp hn
    have hlo : (M : ℝ) + 1 ≤ n := by exact_mod_cast (show M + 1 ≤ n by omega)
    have hhi : (n : ℝ) ≤ (M : ℝ) + N := by exact_mod_cast hn_b.2
    have hdiff : |(n : ℝ) - μ₀| ≤ ((N : ℝ) - 1) / 2 := by
      rw [abs_le]; dsimp [μ₀]; exact ⟨by linarith, by linarith⟩
    rw [show ‖d' n‖ = 2 * Real.pi * |(n : ℝ) - μ₀| * ‖c n‖ by
      rw [show d' n = c n * (((2 * Real.pi * ((n : ℝ) - μ₀) : ℝ) : ℂ) * Complex.I) by
          dsimp [d']; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]; ring, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hdiff (mul_nonneg zero_le_two Real.pi_pos.le)]
  set S : ℝ := ∑ n ∈ I, ‖c n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN1_nn : 0 ≤ Real.pi * ((N : ℝ) - 1) :=
    mul_nonneg Real.pi_pos.le (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
  have hgal := gallagher_sobolev_fourier hδ0 hδ1 hα hF_cd hper hper'
  rw [hint_F] at hgal; simp_rw [hF_norm] at hgal
  have hrpow_le := Real.rpow_le_rpow
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) hint_F'
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hprod_le : S ^ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv F t‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      Real.pi * ((N : ℝ) - 1) * S :=
    (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hS_nn _)).trans_eq <| by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _) S,
        Real.sqrt_sq hN1_nn, mul_comm (Real.sqrt S), mul_assoc, Real.mul_self_sqrt hS_nn]
  linarith

/-- **Farey rational large sieve inequality**: summing $|S_c(M, N; a/q)|^2$ over all reduced
fractions $a/q$ with $1 \le q \le Q$ and $1 \le a \le q$ ($Q \ge 1$, $N \ge 1$) is bounded by
$(Q^2 + \pi N) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem farey_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  set idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hQ2_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hα : IsWellSpacedModOne (((Q : ℝ) ^ 2)⁻¹)
      (fun p : {p // p ∈ idxSet} ↦ (p.1.2 : ℝ) / p.1.1) :=
    isWellSpacedModOne_iff.mpr fun p p' hne ↦ by
    obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp p.2
    obtain ⟨hq', ha'⟩ := Finset.mem_sigma.mp p'.2
    obtain ⟨ha_I, hcop⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha'_I, hcop'⟩ := Finset.mem_filter.mp ha'
    rw [Finset.mem_Icc] at hq hq' ha_I ha'_I
    have hne_pair : (p.1.1, p.1.2) ≠ (p'.1.1, p'.1.2) := fun heq ↦
      hne (Subtype.ext (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)))
    have hqq'_le : (p.1.1 : ℝ) * p'.1.1 ≤ (Q : ℝ) ^ 2 := by
      have : (p.1.1 : ℝ) ≤ Q := by exact_mod_cast hq.2
      have : (p'.1.1 : ℝ) ≤ Q := by exact_mod_cast hq'.2
      nlinarith
    exact (one_div ((p.1.1 : ℝ) * p'.1.1) ▸ inv_anti₀
      (mul_pos (Nat.cast_pos.mpr hq.1) (Nat.cast_pos.mpr hq'.1)) hqq'_le).trans
      (CircleMethod.inv_mul_le_distInt_div_sub_div
        hq.1 hq'.1 ha_I.1 ha_I.2 ha'_I.1 ha'_I.2 hcop hcop' hne_pair)
  have hadd := additive_large_sieve (inv_pos.mpr (by positivity))
    (inv_le_one_of_one_le₀ hQ2_ge1) hα c M hN
  rw [Finset.univ_eq_attach,
    Finset.sum_attach idxSet (fun p ↦ ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / p.1)‖ ^ 2),
    inv_inv] at hadd
  dsimp [idxSet] at hadd; rw [Finset.sum_sigma] at hadd
  exact hadd.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos])
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_coprime_Icc_eq_sum_units {q : ℕ} [NeZero q] (hq1 : 1 ≤ q)
    {M : Type*} [AddCommMonoid M] {f : ℝ → M} (hf : Function.Periodic f 1) :
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), f ((a : ℝ) / q) =
      ∑ u : (ZMod q)ˣ, f (((u : ZMod q).val : ℝ) / q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · rw [show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
      Finset.sum_singleton, Fintype.sum_unique,
      Nat.lt_one_iff.mp (ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1))]
    simpa using hf 0
  · refine Finset.sum_bij (fun a ha ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr
        (Finset.mem_filter.mp ha).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      have hv : (a₁ : ZMod q) = (a₂ : ZMod q) := by
        simpa [IsUnit.unit_spec] using congrArg (Units.val : (ZMod q)ˣ → ZMod q) heq
      have hlt : ∀ {a}, a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q) → a < q := fun ha ↦
        lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
          fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
      rw [← ZMod.val_natCast_of_lt (hlt ha₁), ← ZMod.val_natCast_of_lt (hlt ha₂), hv]
    · intro u _
      have hcop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have hpos : 1 ≤ (u : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      exact ⟨(u : ZMod q).val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, (ZMod.val_lt _).le⟩, hcop⟩, by ext; simp⟩
    · intro a ha
      have hlt : a < q := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
        fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
      simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]

private lemma gaussSum_shift_sum_eq_units_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q)) := by
  rw [gaussSum, show (∑ x : ZMod q, χ⁻¹ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ IsUnit x),
        χ⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [MulChar.map_nonunit _ hx, zero_mul]]
  symm
  refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ ↦ Units.ext)
    (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
    fun u _ ↦ ?_
  rw [show (n : ℝ) * (((u : ZMod q).val : ℝ) / q) =
        ((n * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / q by push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar]
  push_cast; rw [ZMod.natCast_zmod_val]

private lemma norm_dirichletChar_eq_one_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) ?_ Fintype.card_ne_zero
  rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
    map_one]

private lemma star_inv_dirichletChar_eq_self_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) :
    star (χ⁻¹ x) = χ x := by
  have hnorm : ‖χ⁻¹ x‖ = 1 := norm_dirichletChar_eq_one_of_isUnit χ⁻¹ hx
  have hne : χ⁻¹ x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ⁻¹ x) * χ⁻¹ x = 1 := by rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have h2 : χ x * χ⁻¹ x = 1 := by rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]
  exact h1.trans h2.symm

private lemma orthogonal_norm_sq_sum {ι α : Type*} [Fintype α] [DecidableEq ι]
    (S : Finset ι) (w : ι → ℂ) (K : α → ι → ℂ) {C : ℝ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∑ x : α, K x a * star (K x b) = if a = b then (C : ℂ) else 0) :
    ∑ x : α, ‖∑ a ∈ S, K x a * w a‖ ^ 2 = C * ∑ a ∈ S, ‖w a‖ ^ 2 := by
  have hC : (∑ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ)) =
      (C : ℂ) * ∑ a ∈ S, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x : α, ((‖∑ a ∈ S, K x a * w a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, (w a * star (w b)) * (K x a * star (K x b)) := fun x ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [star_mul]; ring
    simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ b ∈ S, (w a * star (w b)) * (if a = b then (C : ℂ) else 0)
    · exact Finset.sum_congr rfl fun b hb ↦ by rw [← Finset.mul_sum, hK a ha b hb]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj', mul_comm]
      · intro b _ hba; simp [Ne.symm hba]
      · intro hnot; exact absurd ha hnot
  exact_mod_cast hC

private lemma dirichletChar_units_parseval {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  refine orthogonal_norm_sq_sum Finset.univ w
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) ↦ χ⁻¹ u) fun u _ v _ ↦ ?_
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ⁻¹ u * star (χ⁻¹ v) = χ (u : ZMod q)⁻¹ * χ v := fun χ ↦ by
    have hu_ne : χ u ≠ 0 := fun h0 ↦ by
      have hn := norm_dirichletChar_eq_one_of_isUnit χ u.isUnit
      rw [h0, norm_zero] at hn; norm_num at hn
    have hinv : χ⁻¹ u = χ (u : ZMod q)⁻¹ := mul_right_cancel₀ hu_ne <| by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit, ← map_mul,
        ZMod.inv_mul_of_unit _ u.isUnit, map_one]
    rw [star_inv_dirichletChar_eq_self_of_isUnit χ v.isUnit, hinv]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
  simp [Units.val_inj]

private lemma local_multiplicative_to_farey {q : ℕ} (hq1 : 1 ≤ q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  rw [sum_coprime_Icc_eq_sum_units hq1 (f := fun α ↦ ‖CircleMethod.trigPoly c M N α‖ ^ 2)
    (fun α ↦ by simp only [CircleMethod.trigPoly_periodic c M N α])]
  set w : (ZMod q)ˣ → ℂ := fun u ↦ CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q)
  have hprim_id : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 =
        ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 := fun χ hχ ↦ by
    have hg_sq : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
      rw [hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]
    have hsum_eq : (∑ n ∈ Finset.Ioc M (M + N), c n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ u : (ZMod q)ˣ, χ⁻¹ u * w u := by
      rw [Finset.sum_mul]
      trans ∑ n ∈ Finset.Ioc M (M + N), c n * ∑ u : (ZMod q)ˣ,
          χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)
        rw [inv_inv] at hshift; rw [mul_assoc, ← hshift, gaussSum_shift_sum_eq_units_sum χ n]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [w]; rw [CircleMethod.trigPoly_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum_eq, norm_mul, mul_pow, hg_sq, mul_comm]
  rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)),
    Finset.mul_sum, ← dirichletChar_units_parseval w]
  exact (Finset.sum_congr rfl fun χ hχ ↦ hprim_id χ (Finset.mem_filter.mp hχ).2).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)

/-- **Multiplicative large sieve inequality**: averaging the squared moduli of primitive Dirichlet
character sums with weights $q / \varphi(q)$ over $1 \le q \le Q$ ($Q \ge 1$, $N \ge 1$) is bounded
by $(Q^2 + \pi N) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem multiplicative_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 :=
  (Finset.sum_le_sum fun _ hq ↦ local_multiplicative_to_farey (Finset.mem_Icc.mp hq).1 c M N).trans
    (farey_large_sieve hQ c M hN)

/-- **Bilinear large sieve inequality**: primitive Dirichlet character twists of bilinear forms
$\sum_{m, n} a_m b_n \chi(m n)$ weighted by $q / \varphi(q)$ over $1 \le q \le Q$ satisfy the
Cauchy–Schwarz dispersion bound with factor $(Q^2 + \pi N_1)^{1/2} (Q^2 + \pi N_2)^{1/2}$. -/
theorem bilinear_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (a b : ℤ → ℂ) (M₁ M₂ : ℤ) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖ ≤
      ((Q : ℝ) ^ 2 + Real.pi * N₁) ^ (1 / 2 : ℝ) *
        ((Q : ℝ) ^ 2 + Real.pi * N₂) ^ (1 / 2 : ℝ) *
        (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) ^ (1 / 2 : ℝ) := by
  set S : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma fun q ↦
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)
  have hsq : ∀ (u : ℤ → ℂ) (M₀ : ℤ) {N₀ : ℕ}, 1 ≤ N₀ →
      (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) *
        ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * p.2 k‖) ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * N₀) * ∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), ‖u k‖ ^ 2 :=
    fun u M₀ {_} hN₀ ↦ by
    rw [show (∑ p ∈ S, (Real.sqrt ((p.1 : ℝ) / p.1.totient) *
          ‖∑ k ∈ Finset.Ioc M₀ (M₀ + _), u k * p.2 k‖) ^ 2) =
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
            ‖∑ k ∈ Finset.Ioc M₀ (M₀ + _), u k * χ k‖ ^ 2 by
      dsimp [S]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact multiplicative_large_sieve hQ u M₀ hN₀
  set f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * p.2 m‖
  set g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * p.2 n‖
  have hlhs : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖) = ∑ p ∈ S, f p * g p := by
    dsimp [S]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hfac : (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
        a m * b n * χ (m * n)) = (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m) *
          (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
    dsimp [f, g]; rw [hfac, norm_mul]
    have hrt := Real.mul_self_sqrt (by positivity : 0 ≤ (q : ℝ) / q.totient)
    linear_combination -hrt * (‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m‖ *
      ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n‖)
  have hA1_nn : 0 ≤ (Q : ℝ) ^ 2 + Real.pi * N₁ := by positivity
  have hA2_nn : 0 ≤ (Q : ℝ) ^ 2 + Real.pi * N₂ := by positivity
  have hSa_nn : 0 ≤ ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_le := (Finset.sum_mul_sq_le_sq_mul_sq S f g).trans
    (mul_le_mul (hsq a M₁ hN₁) (hsq b M₂ hN₂)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hA1_nn hSa_nn))
  rw [hlhs]; simp only [← Real.sqrt_eq_rpow]
  rw [show Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * N₁) * Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * N₂) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) =
      Real.sqrt ((((Q : ℝ) ^ 2 + Real.pi * N₁) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        (((Q : ℝ) ^ 2 + Real.pi * N₂) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2)) by
    rw [Real.sqrt_mul (mul_nonneg hA1_nn hSa_nn), Real.sqrt_mul hA1_nn, Real.sqrt_mul hA2_nn]; ring]
  exact Real.le_sqrt_of_sq_le hprod_le

end LargeSieve
