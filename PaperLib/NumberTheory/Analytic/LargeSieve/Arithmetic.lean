module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic

import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality

/-!
# Montgomery's Arithmetic Large Sieve and the Explicit Brun–Titchmarsh Bound

This module establishes Montgomery's local and global arithmetic large sieve inequalities and
derives the explicit Brun–Titchmarsh upper bound for primes in arithmetic progressions:

- **Montgomery's arithmetic large sieve**: `montgomery_local_lower_bound` for squarefree moduli via
  Chinese Remainder Theorem factorization and finite Fourier Parseval, and
  `montgomery_arithmetic_large_sieve` combining the local lower bound with the Farey large sieve.
- **Explicit Brun–Titchmarsh bound**: `sum_inv_totient_squarefree_coprime_gt` lower-bounding the
  reciprocal totient sum over coprime squarefree moduli, and `brun_titchmarsh_bound` giving the
  explicit upper bound on $\pi(x + y; k, a) - \pi(x; k, a)$.

## Main declarations

- `LargeSieve.montgomery_local_lower_bound`, `LargeSieve.montgomery_arithmetic_large_sieve`.
- `LargeSieve.sum_inv_totient_squarefree_coprime_gt`, `LargeSieve.brun_titchmarsh_bound`.
-/

public section

open scoped Finset

namespace LargeSieve

/-! ### Montgomery's arithmetic large sieve and the explicit Brun–Titchmarsh bound -/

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

private lemma montgomery_prime_step {M : ℤ} {N Q p : ℕ} {ω : ℕ → ℕ} {A : Finset ℤ}
    (hA : IsSiftedUpTo M N Q ω A) (hpQ : p ≤ Q) (hp : p.Prime) (β : ℝ) :
    ((ω p : ℝ) / ((p : ℝ) - ω p)) *
        ‖CircleMethod.trigPoly (fun n ↦ if n ∈ A then 1 else 0) M N β‖ ^ 2 ≤
      ∑ c ∈ Finset.Icc 1 (p - 1),
        ‖CircleMethod.trigPoly (fun n ↦ if n ∈ A then 1 else 0) M N (β + (c : ℝ) / p)‖ ^ 2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
  have hω_lt : ω p < p := ((isSiftedUpTo_iff.mp hA).2 p hpQ hp).1
  have hω_card : ω p ≤ #{h : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ h} :=
    hA.omega_le_card_filter hpQ hp
  have htrig_A : ∀ γ : ℝ,
      CircleMethod.trigPoly cA M N γ = ∑ n ∈ A, CircleMethod.stdExp ((n : ℝ) * γ) := fun γ ↦ by
    rw [CircleMethod.trigPoly_def]; dsimp [cA]; simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (isSiftedUpTo_iff.mp hA).1]
  set Y : ZMod p → ℂ := fun h ↦
    ∑ n ∈ A.filter (fun n : ℤ ↦ (n : ZMod p) = h), CircleMethod.stdExp ((n : ℝ) * β)
  let U : Finset (ZMod p) := Finset.univ.filter (fun h : ZMod p ↦ ¬ ∀ n ∈ A, (n : ZMod p) ≠ h)
  have hU_le : #U ≤ p - ω p := by
    have hc : #{h : ZMod p | ∀ n ∈ A, (n : ZMod p) ≠ h} + #U = p := by
      simpa [U, ZMod.card] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ZMod p))) (p := fun h : ZMod p ↦ ∀ n ∈ A, (n : ZMod p) ≠ h)
    omega
  have hY_sum : ∀ c : ℕ, CircleMethod.trigPoly cA M N (β + (c : ℝ) / p) =
      ∑ h : ZMod p, ZMod.stdAddChar (h * (c : ZMod p)) * Y h := fun c ↦ by
    rw [htrig_A, show A = Finset.univ.biUnion (fun h : ZMod p ↦
      A.filter (fun n : ℤ ↦ (n : ZMod p) = h)) by ext n; simp, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp [Y]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [show (n : ℝ) * (β + (c : ℝ) / p) = ((n * (c : ℤ) : ℤ) : ℝ) / p + (n : ℝ) * β by
        push_cast; ring, CircleMethod.stdExp_add, CircleMethod.stdExp_div_eq_stdAddChar]
      push_cast; rw [(Finset.mem_filter.mp hn).2]
    · intro _ _ _ _ hne; refine Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ?_
      exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
  have hY_zero : CircleMethod.trigPoly cA M N β = ∑ h ∈ U, Y h := by
    have h0 := hY_sum 0
    simp only [CharP.cast_eq_zero, zero_div, add_zero] at h0
    rw [h0, show (∑ h : ZMod p, ZMod.stdAddChar (h * ((0 : ℕ) : ZMod p)) * Y h) =
        ∑ h : ZMod p, Y h from Finset.sum_congr rfl fun h _ ↦ by
      rw [Nat.cast_zero, mul_zero, AddChar.map_zero_eq_one, one_mul]]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot ↦ ?_
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hnot
    dsimp [Y]; rw [Finset.filter_eq_empty_iff.mpr fun n hn ↦ hnot n hn, Finset.sum_empty]
  have hpω_pos : 0 < (p : ℝ) - ω p := by
    have : (ω p : ℝ) < p := by exact_mod_cast hω_lt
    linarith
  have hcs_U : ‖CircleMethod.trigPoly cA M N β‖ ^ 2 ≤
      (∑ h : ZMod p, ‖Y h‖ ^ 2) * ((p : ℝ) - ω p) := by
    have hcard_R : (#U : ℝ) ≤ (p : ℝ) - ω p := by
      have : (#U : ℝ) ≤ ((p - ω p : ℕ) : ℝ) := by exact_mod_cast hU_le
      rwa [Nat.cast_sub hω_lt.le] at this
    calc ‖CircleMethod.trigPoly cA M N β‖ ^ 2
        ≤ (∑ h ∈ U, 1 * ‖Y h‖) ^ 2 := by
          rw [hY_zero]; simp only [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U Y) 2
      _ ≤ (∑ _h ∈ U, (1 : ℝ) ^ 2) * ∑ h ∈ U, ‖Y h‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq U (fun _ ↦ 1) (fun h ↦ ‖Y h‖)
      _ = (∑ h ∈ U, ‖Y h‖ ^ 2) * (#U : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _) hcard_R (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hparseval : ‖CircleMethod.trigPoly cA M N β‖ ^ 2 +
      ∑ c ∈ Finset.Icc 1 (p - 1), ‖CircleMethod.trigPoly cA M N (β + (c : ℝ) / p)‖ ^ 2 =
      (p : ℝ) * ∑ h : ZMod p, ‖Y h‖ ^ 2 := by
    rw [show ‖CircleMethod.trigPoly cA M N β‖ ^ 2 +
          ∑ c ∈ Finset.Icc 1 (p - 1), ‖CircleMethod.trigPoly cA M N (β + (c : ℝ) / p)‖ ^ 2 =
        ∑ c ∈ Finset.range p, ‖CircleMethod.trigPoly cA M N (β + (c : ℝ) / p)‖ ^ 2 by
      rw [show Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) by
        ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have := hp.two_le; omega, Finset.sum_insert (by simp)]; simp]
    have hbij : (∑ c ∈ Finset.range p,
          ‖CircleMethod.trigPoly cA M N (β + (c : ℝ) / p)‖ ^ 2) =
        ∑ x : ZMod p, ‖∑ h : ZMod p, ZMod.stdAddChar (h * x) * Y h‖ ^ 2 := by
      simp_rw [hY_sum]
      refine Finset.sum_bij (fun c _ ↦ (c : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_
        (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
        (fun _ _ ↦ rfl)
      intro c₁ hc₁ c₂ hc₂ heq
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hc₁),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hc₂), heq]
    rw [hbij]
    refine orthogonal_norm_sq_sum Finset.univ Y (fun x h ↦ ZMod.stdAddChar (h * x))
      fun h₁ _ h₂ _ ↦ ?_
    have hterm : ∀ x : ZMod p,
        ZMod.stdAddChar (h₁ * x) * star (ZMod.stdAddChar (h₂ * x)) =
          ZMod.stdAddChar (x * (h₁ - h₂)) := fun x ↦ by
      rw [Complex.star_def, AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact hp.pos),
        AddChar.inv_apply, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hterm]
    rw [AddChar.sum_mulShift (h₁ - h₂) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases hh : h₁ = h₂
    · subst hh; simp
    · simp [hh, sub_ne_zero.mpr hh]
  have hp_mul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpω_pos).mpr hcs_U) (Nat.cast_nonneg p)
  rw [← hparseval] at hp_mul
  linarith [show (p : ℝ) * (‖CircleMethod.trigPoly cA M N β‖ ^ 2 / ((p : ℝ) - ω p)) -
      ‖CircleMethod.trigPoly cA M N β‖ ^ 2 =
      ((ω p : ℝ) / ((p : ℝ) - ω p)) * ‖CircleMethod.trigPoly cA M N β‖ ^ 2 by
    field_simp [hpω_pos.ne']; ring]

private lemma sum_coprime_mul_prime_trigPoly {r p : ℕ} (hr1 : 1 ≤ r) (hp : p.Prime)
    (hcop_rp : Nat.Coprime r p) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ a ∈ (Finset.Icc 1 (r * p)).filter (Nat.Coprime · (r * p)),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / (r * p : ℕ))‖ ^ 2 =
      ∑ b ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
        ∑ d ∈ Finset.Icc 1 (p - 1),
          ‖CircleMethod.trigPoly c M N ((b : ℝ) / r + (d : ℝ) / p)‖ ^ 2 := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (r * p) := ⟨(Nat.mul_pos hr1 hp.pos).ne'⟩
  have hp_flt : (Finset.Icc 1 p).filter (Nat.Coprime · p) = Finset.Icc 1 (p - 1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hd1, _⟩, hdc⟩ ↦ ⟨hd1, ?_⟩, fun ⟨hd1, hdp⟩ ↦ ⟨⟨hd1, by omega⟩, ?_⟩⟩
    · have : d ≠ p := fun h ↦ hp.ne_one ((Nat.coprime_self p).mp (h ▸ hdc)); omega
    · exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by have := Nat.le_of_dvd hd1 hdvd; omega).symm
  simp_rw [← hp_flt]
  have h1 := sum_coprime_Icc_eq_sum_units (q := r * p) (Nat.mul_pos hr1 hp.pos)
    (f := fun α ↦ ‖CircleMethod.trigPoly c M N α‖ ^ 2)
    (fun α ↦ by simp only [CircleMethod.trigPoly_periodic c M N α])
  have h2 := sum_coprime_Icc_eq_sum_units (q := r) hr1
    (f := fun β ↦ ∑ d ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
      ‖CircleMethod.trigPoly c M N (β + (d : ℝ) / p)‖ ^ 2)
    (fun β ↦ Finset.sum_congr rfl fun d _ ↦ by
      simp only [add_right_comm β 1, CircleMethod.trigPoly_periodic c M N _])
  have h3 : ∀ β : ℝ, ∑ d ∈ (Finset.Icc 1 p).filter (Nat.Coprime · p),
      ‖CircleMethod.trigPoly c M N (β + (d : ℝ) / p)‖ ^ 2 =
      ∑ u : (ZMod p)ˣ, ‖CircleMethod.trigPoly c M N (β + ((u : ZMod p).val : ℝ) / p)‖ ^ 2 :=
    fun β ↦ sum_coprime_Icc_eq_sum_units (q := p) hp.one_le
      (f := fun γ ↦ ‖CircleMethod.trigPoly c M N (β + γ)‖ ^ 2)
      (fun γ ↦ by simp only [← add_assoc, CircleMethod.trigPoly_periodic c M N _])
  rw [h1, h2]; simp_rw [h3]
  let up : (ZMod r)ˣ := IsUnit.unit ((ZMod.isUnit_iff_coprime p r).mpr hcop_rp.symm)
  let ur : (ZMod p)ˣ := IsUnit.unit ((ZMod.isUnit_iff_coprime r p).mpr hcop_rp)
  let eqv : (ZMod r)ˣ × (ZMod p)ˣ ≃ (ZMod (r * p))ˣ :=
    ((Equiv.mulRight up).prodCongr (Equiv.mulRight ur)).trans
      (((Units.mapEquiv (ZMod.chineseRemainder hcop_rp).toMulEquiv).trans
        MulEquiv.prodUnits).toEquiv.symm)
  rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
  refine Fintype.sum_congr _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  congr 2; rw [CircleMethod.trigPoly_def, CircleMethod.trigPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [show (n : ℝ) * ((((u₁ : ZMod r).val : ℝ) / r) + (((u₂ : ZMod p).val : ℝ) / p)) =
        ((n * (((u₁ : ZMod r).val * p + (u₂ : ZMod p).val * r : ℕ) : ℤ) : ℤ) : ℝ) / (r * p : ℕ) by
      push_cast; field_simp [hr_ne, hp_ne],
    show (n : ℝ) * (((eqv (u₁, u₂) : ZMod (r * p)).val : ℝ) / (r * p : ℕ)) =
        ((n * ((eqv (u₁, u₂) : ZMod (r * p)).val : ℤ) : ℤ) : ℝ) / (r * p : ℕ) by push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar, CircleMethod.stdExp_div_eq_stdAddChar]
  congr 1
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  apply (ZMod.chineseRemainder hcop_rp).injective
  have hcrt : ZMod.chineseRemainder hcop_rp (eqv (u₁, u₂) : ZMod (r * p)) =
      (((u₁ : ZMod r) * (up : ZMod r)), ((u₂ : ZMod p) * (ur : ZMod p))) :=
    (ZMod.chineseRemainder hcop_rp).apply_symm_apply
      (((u₁ * up : (ZMod r)ˣ) : ZMod r), ((u₂ * ur : (ZMod p)ˣ) : ZMod p))
  have hlhs_crt : ZMod.chineseRemainder hcop_rp
      (((u₁ : ZMod r).val * p + (u₂ : ZMod p).val * r : ℕ) : ZMod (r * p)) =
      ((u₁ : ZMod r) * (p : ZMod r), (u₂ : ZMod p) * (r : ZMod p)) := by
    push_cast; simp only [map_add, map_mul, map_natCast]
    ext <;> simp [Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul]
  rw [hlhs_crt, hcrt]; ext <;> simp [up, ur, IsUnit.unit_spec]

/-- **Montgomery's local exponential-sum lower bound**: for any $\omega$-sifted set
$A \subseteq (M, M + N]$ up to $Q$ and any squarefree integer $q \ge 1$ whose prime divisors are
all $\le Q$, the sum of $|S_{\mathbf{1}_A}(M, N; a/q)|^2$ over reduced residues $a \bmod q$ is at
least $|A|^2 \prod_{p \mid q} \frac{\omega(p)}{p - \omega(p)}$. -/
theorem montgomery_local_lower_bound {M : ℤ} {N Q q : ℕ} {ω : ℕ → ℕ} {A : Finset ℤ}
    (hA : IsSiftedUpTo M N Q ω A) (hq_pos : 1 ≤ q) (hq_sq : Squarefree q)
    (hq_pf : ∀ p ∈ q.primeFactors, p ≤ Q) :
    ((#A : ℝ) ^ 2) * (∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)) ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly (fun n ↦ if n ∈ A then 1 else 0) M N ((a : ℝ) / q)‖ ^ 2 := by
  suffices hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≤ Q) →
      ((#A : ℝ) ^ 2) * (∏ p ∈ s, (ω p : ℝ) / ((p : ℝ) - ω p)) ≤
        ∑ a ∈ (Finset.Icc 1 (∏ p ∈ s, p)).filter (Nat.Coprime · (∏ p ∈ s, p)),
          ‖CircleMethod.trigPoly (fun n ↦ if n ∈ A then 1 else 0) M N
            ((a : ℝ) / (∏ p ∈ s, p : ℕ))‖ ^ 2 by
    have hprod_eq : ∏ p ∈ q.primeFactors, p = q :=
      (Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.factorization_eq_one_of_squarefree hq_sq (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp), pow_one]).trans
        (Nat.prod_primeFactors_pow_factorization (Nat.pos_iff_ne_zero.mp hq_pos)).symm
    simpa [hprod_eq] using hgen q.primeFactors
      fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hq_pf p hp⟩
  intro s; classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, mul_one, show (∏ p ∈ (∅ : Finset ℕ), p) = 1 from Finset.prod_empty,
      show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
      Finset.sum_singleton, Nat.cast_one, div_one,
      show CircleMethod.trigPoly (fun n ↦ if n ∈ A then 1 else 0) M N 1 = (#A : ℂ) by
        rw [CircleMethod.trigPoly_def]; simp_rw [mul_one, CircleMethod.stdExp_intCast, mul_one]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (isSiftedUpTo_iff.mp hA).1,
          Finset.sum_const, nsmul_one], Complex.norm_natCast]
  | @insert p s hp_not_mem ih =>
    intro hs
    have hp_i := hs p (Finset.mem_insert_self p s)
    have hs_s : ∀ x ∈ s, x.Prime ∧ x ≤ Q := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    set r : ℕ := ∏ x ∈ s, x
    have hcop_rp : Nat.Coprime r p := Nat.Coprime.prod_left fun x hx ↦
      (hs_s x hx).1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp_not_mem (((Nat.prime_dvd_prime_iff_eq (hs_s x hx).1 hp_i.1).mp hdvd) ▸ hx)
    rw [Finset.prod_insert hp_not_mem, show (∏ x ∈ insert p s, x) = r * p by
      rw [Finset.prod_insert hp_not_mem, mul_comm],
      sum_coprime_mul_prime_trigPoly (Finset.prod_pos fun x hx ↦ (hs_s x hx).1.pos) hp_i.1 hcop_rp]
    have hω_nn : 0 ≤ (ω p : ℝ) / ((p : ℝ) - ω p) := by
      have hlt : (ω p : ℝ) < p := by
        exact_mod_cast ((isSiftedUpTo_iff.mp hA).2 p hp_i.2 hp_i.1).1
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [mul_left_comm ((#A : ℝ) ^ 2)]
    exact (mul_le_mul_of_nonneg_left (ih hs_s) hω_nn).trans
      ((Finset.mul_sum _ _ _).trans_le
        (Finset.sum_le_sum fun b _ ↦ montgomery_prime_step hA hp_i.2 hp_i.1 ((b : ℝ) / r)))

/-- **Montgomery's arithmetic large sieve inequality**: if $A \subseteq (M, M + N]$ is
$\omega$-sifted up to $Q$ ($N \ge 1$, $Q \ge 1$), then $|A| \le (Q^2 + \pi N) / L(Q; \omega)$. -/
theorem montgomery_arithmetic_large_sieve {M : ℤ} {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {ω : ℕ → ℕ} {A : Finset ℤ} (hA : IsSiftedUpTo M N Q ω A) :
    (#A : ℝ) ≤ ((Q : ℝ) ^ 2 + Real.pi * N) / largeSieveDenom Q ω := by
  have hL_pos : 0 < largeSieveDenom Q ω :=
    lt_of_lt_of_le zero_lt_one
      (one_le_largeSieveDenom hQ fun p hpQ hp ↦ ((isSiftedUpTo_iff.mp hA).2 p hpQ hp).1)
  rcases Nat.eq_zero_or_pos #A with hA0 | hA_pos
  · rw [hA0, Nat.cast_zero]; positivity
  · set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
    have hnorm : ∑ n ∈ Finset.Ioc M (M + N), ‖cA n‖ ^ 2 = (#A : ℝ) := by
      simp_rw [show ∀ n : ℤ, ‖cA n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 from fun n ↦ by
        dsimp [cA]; split_ifs <;> simp]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (isSiftedUpTo_iff.mp hA).1,
        Finset.sum_const, nsmul_one]
    have hlo : ((#A : ℝ) ^ 2) * largeSieveDenom Q ω ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly cA M N ((a : ℝ) / q)‖ ^ 2 := by
      rw [largeSieveDenom_def, Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      obtain ⟨hq_I, hq_sq⟩ := Finset.mem_filter.mp hq
      exact montgomery_local_lower_bound hA (Finset.mem_Icc.mp hq_I).1 hq_sq
        fun p hp ↦ (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hq_I).2
    have hcomb := hlo.trans (hnorm ▸ farey_large_sieve hQ cA M hN)
    have hA_R_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_pos
    exact (le_div_iff₀ hL_pos).mpr (by nlinarith)

private lemma sum_inv_primeFactors_bounded_le {S P : Finset ℕ} {M e₀ : ℕ}
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (he₀ : ∀ n ∈ S, ∀ p ∈ P, e₀ ≤ n.factorization p)
    (hM : ∀ n ∈ S, ∀ p ∈ P, n.factorization p ≤ M)
    (hP : ∀ n ∈ S, n.primeFactors ⊆ P) :
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤
      ∏ p ∈ P, ∑ e ∈ Finset.Icc e₀ M, ((p ^ e : ℕ) : ℝ)⁻¹ := by
  classical
  rw [Finset.prod_sum]
  set F : (∀ p ∈ P, ℕ) → ℕ := fun f ↦ ∏ p ∈ P.attach, p.1 ^ f p.1 p.2
  have hsub : S ⊆ (P.pi fun _ ↦ Finset.Icc e₀ M).image F := fun n hn ↦ by
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp (hpos n hn)
    refine Finset.mem_image.mpr ⟨fun p _ ↦ n.factorization p,
      Finset.mem_pi.mpr fun p hp ↦ Finset.mem_Icc.mpr ⟨he₀ n hn p hp, hM n hn p hp⟩, ?_⟩
    dsimp [F]; rw [Finset.prod_attach P (fun p ↦ p ^ n.factorization p),
      ← Finset.prod_subset (hP n hn) fun p _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]]
    exact (Nat.prod_primeFactors_pow_factorization hn_ne).symm
  calc ∑ n ∈ S, (n : ℝ)⁻¹
      ≤ ∑ n ∈ (P.pi fun _ ↦ Finset.Icc e₀ M).image F, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ f ∈ P.pi fun _ ↦ Finset.Icc e₀ M, (F f : ℝ)⁻¹ :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        dsimp [F]; rw [Nat.cast_prod, Finset.prod_inv_distrib]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih hs0 fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg hs0) (ha0.trans hag)

private lemma factorization_le_self {n : ℕ} (hn : 1 ≤ n) (p : ℕ) : n.factorization p ≤ n := by
  by_cases hp : p ∈ n.primeFactors
  · exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans
        (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)))
  · rw [Finsupp.notMem_support_iff.mp hp]; omega

private lemma sum_range_inv_pow_le {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ e ∈ Finset.range M, ((p ^ e : ℕ) : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set r : ℝ := (p : ℝ)⁻¹
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsum_eq : (∑ e ∈ Finset.range M, ((p ^ e : ℕ) : ℝ)⁻¹) = ∑ e ∈ Finset.range M, r ^ e :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [r]; rw [Nat.cast_pow, inv_pow]
  rw [hsum_eq, geom_sum_eq hr_lt1.ne, show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
    rw [show r ^ M - 1 = -(1 - r ^ M) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq],
    ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le M]) (by linarith)

private lemma prod_inv_sub_one_ge_sum_rad {q Q : ℕ} (hq_pos : 1 ≤ q) (hq_sq : Squarefree q) :
    ∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ ∏ p ∈ n.primeFactors, p = q), (n : ℝ)⁻¹ ≤
      (q.totient : ℝ)⁻¹ := by
  have htot_prod : (q.totient : ℝ)⁻¹ = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)⁻¹ := by
    have htot := Nat.totient_eq_div_primeFactors_mul q
    rw [Nat.prod_primeFactors_of_squarefree hq_sq, Nat.div_self hq_pos, one_mul] at htot
    rw [htot, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hpf_eq : ∀ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ ∏ p ∈ n.primeFactors, p = q),
      n.primeFactors = q.primeFactors := fun n hn ↦ by
    rw [← (Finset.mem_filter.mp hn).2, Nat.primeFactors_prod_primeFactors]
  rw [htot_prod]
  refine (sum_inv_primeFactors_bounded_le (P := q.primeFactors) (e₀ := 1) (M := Q)
    (fun _ hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
    (fun n hn p hp ↦ by
      have hpn : p ∈ n.primeFactors := (hpf_eq n hn) ▸ hp
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpn)
        (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
        (Nat.dvd_of_mem_primeFactors hpn))
    (fun n hn p _ ↦
      (factorization_le_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 p).trans
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
    (fun n hn ↦ (hpf_eq n hn).le)).trans
    (finset_prod_le_prod_nonneg _
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_)
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
  rw [← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range (fun e ↦ ((p ^ e : ℕ) : ℝ)⁻¹) 1 (Q + 1), Nat.add_sub_cancel,
    show (∑ j ∈ Finset.range Q, ((p ^ (1 + j) : ℕ) : ℝ)⁻¹) =
      (p : ℝ)⁻¹ * ∑ j ∈ Finset.range Q, ((p ^ j : ℕ) : ℝ)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j, pow_succ', Nat.cast_mul, mul_inv]]
  refine (mul_le_mul_of_nonneg_left
    (sum_range_inv_pow_le hp_pr.two_le Q) (by positivity)).trans_eq ?_
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma harmonic_strict_lower_bound {Q : ℕ} (hQ : 1 ≤ Q) :
    Real.log ((Q : ℝ) + 1) < ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ := by
  have hsum : Real.log ((Q : ℝ) + 1) =
      ∑ m ∈ Finset.Icc 1 Q, (Real.log ((m : ℝ) + 1) - Real.log m) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hQ
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        ← ih (Nat.le_add_right 1 r)]; push_cast; ring
  rw [hsum]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hQ) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
  have hlog := Real.log_lt_sub_one_of_pos (x := ((m : ℝ) + 1) / m) (by positivity)
    (by rw [show ((m : ℝ) + 1) / m = 1 + (m : ℝ)⁻¹ by field_simp]; linarith [inv_pos.mpr hm_pos])
  rw [Real.log_div (by positivity) hm_pos.ne',
    show ((m : ℝ) + 1) / m - 1 = (m : ℝ)⁻¹ by field_simp; ring] at hlog
  linarith

/-- **Reciprocal totient bound over coprime squarefree integers**: for all integers $k \ge 1$ and
$Q \ge 1$, $\sum_{1 \le q \le Q,\, \mu(q) \ne 0,\, \gcd(q, k) = 1} \varphi(q)^{-1} >
\frac{\varphi(k)}{k} \log(Q + 1)$. -/
theorem sum_inv_totient_squarefree_coprime_gt {k Q : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) :
    (k.totient : ℝ) / k * Real.log ((Q : ℝ) + 1) <
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k),
        ((q.totient : ℝ)⁻¹) := by
  set SqCop : Finset ℕ := (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k)
  set NCop : Finset ℕ := (Finset.Icc 1 Q).filter (fun n ↦ Nat.Coprime n k)
  have hstep1 : ∑ n ∈ NCop, (n : ℝ)⁻¹ ≤ ∑ q ∈ SqCop, (q.totient : ℝ)⁻¹ := by
    set rad : ℕ → ℕ := fun n ↦ ∏ p ∈ n.primeFactors, p
    have hpart : NCop = SqCop.biUnion (fun q ↦ (Finset.Icc 1 Q).filter (fun n ↦ rad n = q)) := by
      ext n; simp only [NCop, SqCop, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, hnQ⟩, hcop⟩
        exact ⟨rad n, ⟨⟨Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos,
          (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)).trans hnQ⟩,
          Nat.squarefree_prod_primeFactors n,
          Nat.Coprime.prod_left fun _ hp ↦ hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩,
          ⟨hn1, hnQ⟩, rfl⟩
      · rintro ⟨q, ⟨_, _, hcop_qk⟩, ⟨hn1, hnQ⟩, hrad_eq⟩
        refine ⟨⟨hn1, hnQ⟩, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
        rw [← hrad_eq, Nat.coprime_iff_gcd_eq_one] at hcop_qk
        by_contra hne1
        obtain ⟨p, hp_p, hp_d⟩ := Nat.exists_prime_and_dvd hne1
        exact hp_p.not_dvd_one (hcop_qk ▸ Nat.dvd_gcd (Finset.dvd_prod_of_mem _
          (Nat.mem_primeFactors.mpr ⟨hp_p, hp_d.trans (Nat.gcd_dvd_left n k), by omega⟩))
          (hp_d.trans (Nat.gcd_dvd_right n k)))
    rw [hpart, Finset.sum_biUnion]
    · exact Finset.sum_le_sum fun q hq ↦ prod_inv_sub_one_ge_sum_rad
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (Finset.mem_filter.mp hq).2.1
    · intro _ _ _ _ hne; refine Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ?_
      exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
  set Sk : Finset ℕ := (Finset.Icc 1 Q).filter (fun d ↦ d.primeFactors ⊆ k.primeFactors)
  have hSk_le : ∑ d ∈ Sk, (d : ℝ)⁻¹ ≤ (k : ℝ) / k.totient := by
    have hreal : (k.totient : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa [Rat.cast_mul, Rat.cast_prod] using
        congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors k)
    have htot_ne : (k.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk).ne'
    have hprod_ne : (∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
    have hk_tot : (k : ℝ) / k.totient = ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [Finset.prod_inv_distrib (f := fun p : ℕ ↦ 1 - (p : ℝ)⁻¹), div_eq_iff htot_ne, hreal,
        mul_left_comm, inv_mul_cancel₀ hprod_ne, mul_one]
    rw [hk_tot]
    refine (sum_inv_primeFactors_bounded_le (P := k.primeFactors) (e₀ := 0) (M := Q)
      (fun _ hd ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1) (fun _ _ _ _ ↦ Nat.zero_le _)
      (fun d hd p _ ↦
        (factorization_le_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 p).trans
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
      (fun _ hd ↦ (Finset.mem_filter.mp hd).2)).trans
      (finset_prod_le_prod_nonneg _
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_)
    rw [← Nat.range_succ_eq_Icc_zero]
    exact sum_range_inv_pow_le (Nat.prime_of_mem_primeFactors hp).two_le (Q + 1)
  have hharm_cover : ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ ≤
      (∑ d ∈ Sk, (d : ℝ)⁻¹) * (∑ n ∈ NCop, (n : ℝ)⁻¹) := by
    set mulPair : ℕ × ℕ → ℕ := fun dn ↦ dn.1 * dn.2
    have hcov : Finset.Icc 1 Q ⊆ (Sk ×ˢ NCop).image mulPair := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; have hm_ne : m ≠ 0 := by omega
      set d : ℕ := ∏ p ∈ m.primeFactors.filter (· ∈ k.primeFactors), p ^ m.factorization p
      set n : ℕ := ∏ p ∈ m.primeFactors.filter (· ∉ k.primeFactors), p ^ m.factorization p
      have hdn : d * n = m := (Finset.prod_filter_mul_prod_filter_not m.primeFactors
        (· ∈ k.primeFactors) _).trans (Nat.prod_primeFactors_pow_factorization hm_ne).symm
      have hd_pos : 1 ≤ d := Finset.prod_pos fun _ hp ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hn_pos : 1 ≤ n := Finset.prod_pos fun _ hp ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hd_pf : d.primeFactors ⊆ k.primeFactors := fun q hq ↦ by
        have hq_p := Nat.prime_of_mem_primeFactors hq
        obtain ⟨p, hp_m, hqd⟩ :=
          Prime.exists_mem_finset_dvd hq_p.prime (Nat.dvd_of_mem_primeFactors hq)
        exact ((Nat.prime_dvd_prime_iff_eq hq_p
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_m).1)).mp
          (hq_p.dvd_of_dvd_pow hqd)) ▸ (Finset.mem_filter.mp hp_m).2
      have hn_cop : n.Coprime k := Nat.Coprime.prod_left fun p hp ↦ by
        obtain ⟨hp_m, hp_nk⟩ := Finset.mem_filter.mp hp
        have hp_p := Nat.prime_of_mem_primeFactors hp_m
        exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd ↦
          hp_nk (Nat.mem_primeFactors.mpr ⟨hp_p, hdvd, by omega⟩)).pow_left _
      exact Finset.mem_image.mpr ⟨(d, n), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hd_pos, (Nat.le_of_dvd hm.1 ⟨n, hdn.symm⟩).trans hm.2⟩, hd_pf⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hn_pos, (Nat.le_of_dvd hm.1 ⟨d, by rw [mul_comm, hdn]⟩).trans hm.2⟩, hn_cop⟩⟩, hdn⟩
    calc ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹
        ≤ ∑ m ∈ (Sk ×ˢ NCop).image mulPair, (m : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ dn ∈ Sk ×ˢ NCop, (mulPair dn : ℝ)⁻¹ :=
          Finset.sum_image_le_of_nonneg (f := fun m : ℕ ↦ (m : ℝ)⁻¹) fun _ _ ↦ by positivity
      _ = _ := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [mulPair]; rw [Nat.cast_mul, mul_inv]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htot_pos : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  have hprod_gt := (harmonic_strict_lower_bound hQ).trans_le (hharm_cover.trans
    (mul_le_mul hSk_le hstep1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)))
  have hmul := mul_lt_mul_of_pos_left hprod_gt (div_pos htot_pos hk_pos)
  rwa [← mul_assoc, show ((k.totient : ℝ) / k) * ((k : ℝ) / k.totient) = 1 by
    field_simp [hk_pos.ne', htot_pos.ne'], one_mul] at hmul

private noncomputable def siftedCoprimeDensity (k ℓ : ℕ) : ℕ :=
  if ℓ ∣ k then 0 else 1

private lemma largeSieveDenom_siftedCoprimeDensity (k Q : ℕ) :
    largeSieveDenom Q (siftedCoprimeDensity k) =
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k),
        ((q.totient : ℝ)⁻¹) := by
  rw [largeSieveDenom_def, show (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k) =
    ((Finset.Icc 1 Q).filter Squarefree).filter (fun q ↦ Nat.Coprime q k) by ext; simp [and_assoc]]
  have hsub_flt : ((Finset.Icc 1 Q).filter Squarefree).filter (fun q ↦ Nat.Coprime q k) ⊆
      (Finset.Icc 1 Q).filter Squarefree := Finset.filter_subset _ _
  refine (Finset.sum_subset hsub_flt ?_).symm.trans ?_
  · intro q hq hnc
    have hncop : q.gcd k ≠ 1 := Nat.coprime_iff_gcd_eq_one.not.mp
      fun hc ↦ hnc (Finset.mem_filter.mpr ⟨hq, hc⟩)
    obtain ⟨p, hp_p, hp_d⟩ := Nat.exists_prime_and_dvd hncop
    have hp_m : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp_p, hp_d.trans (Nat.gcd_dvd_left q k),
        by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega⟩
    refine Finset.prod_eq_zero hp_m ?_
    have hpk : p ∣ k := hp_d.trans (Nat.gcd_dvd_right q k)
    dsimp [siftedCoprimeDensity]; simp [hpk]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq_sf, hq_c⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_I, hq_sq⟩ := Finset.mem_filter.mp hq_sf
    rw [Nat.totient_eq_div_primeFactors_mul q, Nat.prod_primeFactors_of_squarefree hq_sq,
      Nat.div_self (Finset.mem_Icc.mp hq_I).1, one_mul, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hp_nk : ¬ p ∣ k := fun hd ↦ hp_p.not_dvd_one
      (hq_c.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
    dsimp [siftedCoprimeDensity]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp_nk), Nat.cast_one, one_div,
      Nat.cast_sub hp_p.one_le, Nat.cast_one]

private lemma brun_titchmarsh_sifted_card {k : ℕ} [NeZero k] (a : ZMod k) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (Q : ℕ) :
    ∃ A : Finset ℤ,
      IsSiftedUpTo ⌊(x - a.val) / k⌋ ⌈y / k⌉₊ Q (siftedCoprimeDensity k) A ∧
        (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) ≤ (Q : ℝ) + (#A : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set Pdiff : Finset ℕ :=
    (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod k) = a) \
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod k) = a)
  set Plarge : Finset ℕ := Pdiff.filter (fun p ↦ ¬ p ≤ Q)
  set A : Finset ℤ := (Finset.Ioc ⌊(x - a.val) / k⌋ (⌊(x - a.val) / k⌋ + ⌈y / k⌉₊)).filter
    (fun m : ℤ ↦ ∃ p ∈ Plarge, (p : ℤ) = (k : ℤ) * m + a.val)
  refine ⟨A, isSiftedUpTo_iff.mpr
    ⟨fun _ hm ↦ (Finset.mem_filter.mp hm).1, fun ℓ hℓQ hℓ_p ↦ ?_⟩, ?_⟩
  · have : NeZero ℓ := ⟨hℓ_p.ne_zero⟩
    dsimp [siftedCoprimeDensity]; split_ifs with hℓk
    · exact ⟨hℓ_p.pos, Nat.zero_le _⟩
    · refine ⟨hℓ_p.two_le, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hk_u : IsUnit (k : ZMod ℓ) :=
        (ZMod.isUnit_iff_coprime k ℓ).mpr (hℓ_p.coprime_iff_not_dvd.mpr hℓk).symm
      refine Finset.one_le_card.mpr ⟨-(a.val : ZMod ℓ) * (k : ZMod ℓ)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm hm_eq ↦ ?_⟩⟩
      obtain ⟨_, p, hp_l, hp_eq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hp_d, hp_gtQ⟩ := Finset.mem_filter.mp hp_l
      have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_d).1).2.1
      have hp_zmod : (p : ZMod ℓ) = 0 := by
        have hc : ((p : ℤ) : ZMod ℓ) = (k : ZMod ℓ) * (m : ZMod ℓ) + (a.val : ZMod ℓ) := by
          rw [hp_eq]; push_cast; rfl
        rw [Int.cast_natCast] at hc
        rw [hc, hm_eq, show (k : ZMod ℓ) * (-(a.val : ZMod ℓ) * (k : ZMod ℓ)⁻¹) + (a.val : ZMod ℓ) =
          -((a.val : ZMod ℓ) * ((k : ZMod ℓ)⁻¹ * (k : ZMod ℓ))) + (a.val : ZMod ℓ) by ring,
          ZMod.inv_mul_of_unit _ hk_u, mul_one, neg_add_cancel]
      exact hp_gtQ (((Nat.prime_dvd_prime_iff_eq hℓ_p hp_pr).mp
        ((ZMod.natCast_eq_zero_iff p ℓ).mp hp_zmod)) ▸ hℓQ)
  · have hsub_P : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod k) = a) ⊆
        (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod k) = a) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    have hPsmall_le : #(Pdiff.filter (· ≤ Q)) ≤ Q := by
      refine (Finset.card_le_card (t := Finset.Icc 1 Q) fun p hp ↦ ?_).trans_eq (by simp)
      obtain ⟨hp_d, hpQ⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_d).1).1).1, hpQ⟩
    have hdecomp_p : ∀ p ∈ Plarge, p = k * ((p - a.val) / k) + a.val := fun p hp ↦ by
      obtain ⟨hp_d, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, _, hp_mod⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_d).1
      have ha₀_le_p : a.val ≤ p := by
        by_contra! hlt
        have hv : (p : ZMod k).val = p := ZMod.val_natCast_of_lt (hlt.trans (ZMod.val_lt a))
        rw [hp_mod] at hv; omega
      have hk_dvd : k ∣ p - a.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha₀_le_p, hp_mod, ZMod.natCast_zmod_val,
          sub_self]
      have := Nat.mul_div_cancel' hk_dvd; omega
    have hPlarge_le_A : #Plarge ≤ #A := by
      refine Finset.card_le_card_of_injOn (fun p : ℕ ↦ (((p - a.val : ℕ) / k : ℕ) : ℤ))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rw [hdecomp_p p₁ hp₁, hdecomp_p p₂ hp₂, Int.ofNat.inj heq])
      have hp_eq := hdecomp_p p hp
      obtain ⟨hp_hi, hp_nlo⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp_Icc, hp_pr, hp_m⟩ := Finset.mem_filter.mp hp_hi
      rw [Finset.mem_Icc] at hp_Icc
      have hp_gt_x : x < p := by
        by_contra! hpx
        exact hp_nlo (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_Icc.1, Nat.le_floor hpx⟩, hp_pr, hp_m⟩)
      have hp_le_xy : (p : ℝ) ≤ x + y :=
        (Nat.cast_le.mpr hp_Icc.2).trans (Nat.floor_le (by linarith))
      set m : ℕ := (p - a.val) / k
      have hpR : (p : ℝ) = (k : ℝ) * m + a.val := by exact_mod_cast hp_eq
      have hm_gt : ⌊(x - a.val) / k⌋ < (m : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast ((div_lt_iff₀ hk_pos).mpr (by linarith)))
      have hm_le : (m : ℤ) ≤ ⌊(x - a.val) / k⌋ + ⌈y / k⌉₊ := by
        have h1 : (m : ℝ) ≤ (x - a.val) / k + y / k := by
          rw [show (x - a.val) / k + y / k = (x + y - a.val) / k by ring, le_div_iff₀ hk_pos]
          linarith
        have hltR : ((m : ℤ) : ℝ) < ((⌊(x - a.val) / k⌋ + ⌈y / k⌉₊ : ℤ) : ℝ) + 1 := by
          push_cast; linarith [Int.sub_one_lt_floor ((x - a.val) / k), Nat.le_ceil (y / k)]
        have hltZ : (m : ℤ) < ⌊(x - a.val) / k⌋ + ⌈y / k⌉₊ + 1 := by exact_mod_cast hltR
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, p, hp, ?_⟩
      dsimp [m]; exact_mod_cast hp_eq
    rw [primeCountMod_def, primeCountMod_def, ← Nat.cast_sub (Finset.card_le_card hsub_P),
      ← Finset.inter_eq_left.mpr hsub_P, ← Finset.card_sdiff]
    have hsplit : #Pdiff = #(Pdiff.filter (· ≤ Q)) + #Plarge :=
      (Finset.card_filter_add_card_filter_not _).symm
    exact_mod_cast (hsplit ▸ Nat.add_le_add hPsmall_le hPlarge_le_A)

/-- **Explicit Brun–Titchmarsh upper bound**: for any nonzero modulus $k \ge 1$, any invertible
residue class $a \in (\mathbb{Z}/k\mathbb{Z})^\times$, and all reals $x \ge 0$ and $y \ge 2k$,
$\pi(x + y; k, a) - \pi(x; k, a) < \frac{(3\pi + 4)\, y}{\varphi(k)\, \log(y / k)}$. -/
theorem brun_titchmarsh_bound {k : ℕ} [NeZero k] {a : ZMod k} (ha : IsUnit a)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 2 * (k : ℝ) ≤ y) :
    (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) <
      (3 * Real.pi + 4) * y / ((k.totient : ℝ) * Real.log (y / k)) := by
  have hk1 : 1 ≤ k := NeZero.pos k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have htot_pos : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk1)
  have ha_cop : a.val.Coprime k :=
    (ZMod.isUnit_iff_coprime a.val k).mp (by rw [ZMod.natCast_zmod_val]; exact ha)
  have hu_ge2 : 2 ≤ y / k := (le_div_iff₀ hk_pos).mpr hy
  have hu_pos : 0 < y / k := by linarith
  have hlog_u_pos : 0 < Real.log (y / k) := Real.log_pos (by linarith)
  have hs_gt1 : 1 < Real.sqrt (y / k) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hQ1 : 1 ≤ ⌊Real.sqrt (y / k)⌋₊ := Nat.floor_pos.mpr hs_gt1.le
  have hQ_le_s : (⌊Real.sqrt (y / k)⌋₊ : ℝ) ≤ Real.sqrt (y / k) := Nat.floor_le (by positivity)
  have hQ2_le_u : (⌊Real.sqrt (y / k)⌋₊ : ℝ) ^ 2 ≤ y / k :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_s 2).trans_eq (Real.sq_sqrt hu_pos.le)
  have hN_lt_32u : (⌈y / k⌉₊ : ℝ) < (3 / 2 : ℝ) * (y / k) := by
    linarith [Nat.ceil_lt_add_one hu_pos.le]
  obtain ⟨A, hA_sifted, hcard_le⟩ :=
    brun_titchmarsh_sifted_card a (y := y) hx (by linarith) ⌊Real.sqrt (y / k)⌋₊
  have hL_gt : (k.totient : ℝ) / (2 * k) * Real.log (y / k) <
      largeSieveDenom ⌊Real.sqrt (y / k)⌋₊ (siftedCoprimeDensity k) := by
    have hlog_Q1 : (1 / 2 : ℝ) * Real.log (y / k) <
        Real.log ((⌊Real.sqrt (y / k)⌋₊ : ℝ) + 1) := by
      rw [show (1 / 2 : ℝ) * Real.log (y / k) = Real.log (Real.sqrt (y / k)) by
        rw [Real.log_sqrt hu_pos.le]; ring]
      exact Real.log_lt_log (by positivity) (Nat.lt_floor_add_one _)
    calc (k.totient : ℝ) / (2 * k) * Real.log (y / k)
        = ((k.totient : ℝ) / k) * ((1 / 2 : ℝ) * Real.log (y / k)) := by ring
      _ < ((k.totient : ℝ) / k) * Real.log ((⌊Real.sqrt (y / k)⌋₊ : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hlog_Q1 (div_pos htot_pos hk_pos)
      _ < _ := largeSieveDenom_siftedCoprimeDensity k ⌊Real.sqrt (y / k)⌋₊ ▸
          sum_inv_totient_squarefree_coprime_gt hk1 hQ1
  have hA_bound : (#A : ℝ) < (3 * Real.pi + 2) * y / ((k.totient : ℝ) * Real.log (y / k)) := by
    have hmont := montgomery_arithmetic_large_sieve (Nat.ceil_pos.mpr hu_pos) hQ1 hA_sifted
    have h1 := div_lt_div₀ (show (⌊Real.sqrt (y / k)⌋₊ : ℝ) ^ 2 + Real.pi * (⌈y / k⌉₊ : ℝ) <
        (1 + (3 / 2 : ℝ) * Real.pi) * (y / k) by nlinarith [Real.pi_pos]) hL_gt.le (by positivity)
      (mul_pos (div_pos htot_pos (by positivity)) hlog_u_pos)
    exact hmont.trans_lt (h1.trans_eq (by
      field_simp [hk_pos.ne', htot_pos.ne', hlog_u_pos.ne']; ring))
  have hQ_bound : (⌊Real.sqrt (y / k)⌋₊ : ℝ) <
      2 * y / ((k.totient : ℝ) * Real.log (y / k)) := by
    have hlog_u_2s : Real.log (y / k) < 2 * Real.sqrt (y / k) := by
      linarith [Real.log_lt_sub_one_of_pos (by positivity) hs_gt1.ne', Real.log_sqrt hu_pos.le]
    have hs_lt : Real.sqrt (y / k) < 2 * (y / k) / Real.log (y / k) :=
      (lt_div_iff₀ hlog_u_pos).mpr (by nlinarith [Real.mul_self_sqrt hu_pos.le, hs_gt1])
    have htot_le_k : (k.totient : ℝ) ≤ k := by
      rcases Nat.eq_zero_or_pos a.val with h0 | _
      · have hk1' : k = 1 := by simpa [h0] using ha_cop
        rw [hk1']; simp
      · exact_mod_cast Nat.totient_le k
    have hy_ge : (y / k) * (k.totient : ℝ) ≤ y :=
      (mul_le_mul_of_nonneg_left htot_le_k (by positivity)).trans_eq (div_mul_cancel₀ y hk_pos.ne')
    exact (hQ_le_s.trans_lt hs_lt).trans_le
      ((div_le_div_iff₀ hlog_u_pos (mul_pos htot_pos hlog_u_pos)).mpr (by nlinarith))
  linarith [show (3 * Real.pi + 2) * y / ((k.totient : ℝ) * Real.log (y / k)) +
      2 * y / ((k.totient : ℝ) * Real.log (y / k)) =
      (3 * Real.pi + 4) * y / ((k.totient : ℝ) * Real.log (y / k)) by ring]

end LargeSieve
