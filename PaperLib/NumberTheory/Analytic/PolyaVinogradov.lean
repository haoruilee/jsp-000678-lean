module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Twisted Chebyshev Sums and the Pólya–Vinogradov Inequality

This module formalizes twisted and arithmetic-progression Chebyshev sums together with character
orthogonality, primitive-conductor reduction, and the Pólya–Vinogradov character sum inequality:

- **Twisted and progression Chebyshev sums**: the Dirichlet-character twist `Chebyshev.psiTwist`,
  the arithmetic-progression sum `Chebyshev.psiMod`, and the maximal coprime progression
  discrepancy `Chebyshev.psiModError`.
- **Orthogonality and primitive reduction**: Fourier expansion of `Chebyshev.psiMod` over the
  group of Dirichlet characters modulo $q$ (`Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist`) and
  the prime-power discrepancy bound `Chebyshev.norm_psiTwist_sub_primitiveCharacter_le` between a
  character and its primitive inducing character.
- **Pólya–Vinogradov inequalities**: uniform $\sqrt{d}(1 + \log d)$ cancellation for incomplete
  character sums (`DirichletCharacter.IsPrimitive.norm_sum_Ioc_le_polyaVinogradov`), its
  logarithmically weighted companion
  (`DirichletCharacter.IsPrimitive.norm_sum_Icc_log_mul_le_polyaVinogradov`), and nontrivial
  primitivity witnesses modulo $3$ (`DirichletCharacter.exists_isPrimitive_mod_three`,
  `DirichletCharacter.exists_not_isPrimitive_mod_three`).

## Main declarations

- `Chebyshev.psiTwist`, `Chebyshev.psiMod`, `Chebyshev.psiModError`: twisted Chebyshev sum,
  progression Chebyshev sum, and maximal coprime progression discrepancy.
- `Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist`: orthogonality identity expressing
  `Chebyshev.psiMod` in terms of `Chebyshev.psiTwist`.
- `Chebyshev.norm_psiTwist_sub_primitiveCharacter_le`: upper bound on the difference between
  `Chebyshev.psiTwist` for $\chi$ and for its primitive inducing character $\chi^\ast$.
- `DirichletCharacter.IsPrimitive.norm_sum_Ioc_le_polyaVinogradov`: the Pólya–Vinogradov bound for
  primitive Dirichlet character sums over intervals.
- `DirichletCharacter.IsPrimitive.norm_sum_Icc_log_mul_le_polyaVinogradov`: logarithmically
  weighted Pólya–Vinogradov bound via finite telescoping.
- `DirichletCharacter.exists_isPrimitive_mod_three`,
  `DirichletCharacter.exists_not_isPrimitive_mod_three`: nontrivial positive and negative
  primitivity witnesses modulo $3$.
-/

public section

private lemma norm_dirichletCharacter_eq_one_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    ‖ψ y‖ = 1 := by
  have hpow : (ψ y) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
      map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

private lemma norm_dirichletCharacter_le_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (y : ZMod m) :
    ‖ψ y‖ ≤ 1 := by
  by_cases hy : IsUnit y
  · exact (norm_dirichletCharacter_eq_one_of_isUnit ψ hy).le
  · rw [MulChar.map_nonunit ψ hy, norm_zero]
    exact zero_le_one

private lemma star_dirichletCharacter_eq_inv_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    star (ψ y) = ψ y⁻¹ := by
  have hnorm : ‖ψ y‖ = 1 := norm_dirichletCharacter_eq_one_of_isUnit ψ hy
  have hne : ψ y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (ψ y) * ψ y = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : ψ y⁻¹ * ψ y = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
  exact h1.trans h2.symm

namespace Chebyshev

/-- The twisted Chebyshev function $\psi(x, \chi) = \sum_{1 \le n \le x} \Lambda(n)\,\chi(n)$ for a
complex Dirichlet character $\chi$ modulo $q$ and a real threshold $x$. -/
noncomputable def psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

/-- Definitional expansion of `Chebyshev.psiTwist`. -/
theorem psiTwist_def {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiTwist χ x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n := by
  rfl

/-- For $x < 1$, the twisted Chebyshev sum `Chebyshev.psiTwist` is empty and equals $0$. -/
@[simp, grind =]
theorem psiTwist_of_lt_one {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : x < 1) :
    psiTwist χ x = 0 := by
  rw [psiTwist_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At level $1$, twisting by the trivial Dirichlet character recovers the untwisted Chebyshev
function $\psi(x)$. -/
@[simp, grind =]
theorem psiTwist_modOne (x : ℝ) :
    psiTwist (1 : DirichletCharacter ℂ 1) x = (Chebyshev.psi x : ℂ) := by
  rw [psiTwist_def, Chebyshev.psi, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
  rw [MulChar.one_apply hu, mul_one]

/-- The arithmetic-progression Chebyshev function
$\psi(x; q, a) = \sum_{1 \le n \le x,\, n \equiv a \pmod q} \Lambda(n)$. -/
noncomputable def psiMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, ArithmeticFunction.vonMangoldt n

/-- Definitional expansion of `Chebyshev.psiMod`. -/
theorem psiMod_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiMod q a x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, ArithmeticFunction.vonMangoldt n := by
  rfl

/-- For $x < 1$, the progression Chebyshev sum `Chebyshev.psiMod` vanishes. -/
@[simp, grind =]
theorem psiMod_of_lt_one (q : ℕ) (a : ZMod q) {x : ℝ} (hx : x < 1) :
    psiMod q a x = 0 := by
  rw [psiMod_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- The progression Chebyshev sum `Chebyshev.psiMod` is nonnegative for all $q$, $a$, and $x$. -/
theorem psiMod_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiMod q a x :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- The maximal coprime progression discrepancy
$E(x; q) = \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times} |\psi(x; q, u) - x / \varphi(q)|$
for $q \ne 0$. -/
noncomputable def psiModError (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : (ZMod q)ˣ ↦
    |psiMod q (u : ZMod q) x - x / q.totient|

/-- Definitional expansion of `Chebyshev.psiModError`. -/
theorem psiModError_def (q : ℕ) [NeZero q] (x : ℝ) :
    psiModError q x =
      Finset.univ.sup' Finset.univ_nonempty fun u : (ZMod q)ˣ ↦
        |psiMod q (u : ZMod q) x - x / q.totient| := by
  rfl

/-- Every invertible residue class $a \in (\mathbb{Z}/q\mathbb{Z})^\times$ has progression
discrepancy bounded above by `Chebyshev.psiModError`. -/
theorem abs_psiMod_sub_le_psiModError {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (x : ℝ) :
    |psiMod q a x - x / q.totient| ≤ psiModError q x := by
  rw [psiModError_def, ← ha.unit_spec]
  exact Finset.le_sup' (fun u : (ZMod q)ˣ ↦ |psiMod q (u : ZMod q) x - x / q.totient|)
    (Finset.mem_univ ha.unit)

/-- The maximal coprime progression discrepancy `Chebyshev.psiModError` is nonnegative. -/
theorem psiModError_nonneg (q : ℕ) [NeZero q] (x : ℝ) : 0 ≤ psiModError q x :=
  (abs_nonneg _).trans (abs_psiMod_sub_le_psiModError isUnit_one x)

/-- Character orthogonality decomposes $\psi(x; q, a)$ for any unit residue class
$a \in (\mathbb{Z}/q\mathbb{Z})^\times$ ($q \ne 0$) as the average of $\overline{\chi}(a)\,\psi(x,
\chi)$ over all complex Dirichlet characters modulo $q$. -/
theorem psiMod_eq_inv_totient_mul_sum_psiTwist {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (x : ℝ) :
    (psiMod q a x : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a) * psiTwist χ x := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hsum :
      ∑ χ : DirichletCharacter ℂ q, star (χ a) * psiTwist χ x =
        (q.totient : ℂ) * (psiMod q a x : ℂ) := by
    simp_rw [psiTwist_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (n : ℕ) :
        ∑ χ : DirichletCharacter ℂ q,
            star (χ a) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) =
          if ((n : ℕ) : ZMod q) = a then (q.totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
          else 0 := by
      calc
        ∑ χ : DirichletCharacter ℂ q,
            star (χ a) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
          = (ArithmeticFunction.vonMangoldt n : ℂ) *
              ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [star_dirichletCharacter_eq_inv_of_isUnit χ ha]
            ring
        _ = (ArithmeticFunction.vonMangoldt n : ℂ) *
              (if a = (n : ZMod q) then (q.totient : ℂ) else 0) := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)]
        _ = if ((n : ℕ) : ZMod q) = a then (q.totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
            else 0 := by
            by_cases hna : ((n : ℕ) : ZMod q) = a
            · simp [hna, mul_comm]
            · have han : a ≠ (n : ZMod q) := Ne.symm hna
              simp [hna, han]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum, psiMod_def, Complex.ofReal_sum]
  rw [hsum, inv_mul_cancel_left₀ htot_ne]

private lemma primeFactors_card_le_two_mul_log {q : ℕ} (hq : 2 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  have h2pow : 2 ^ q.primeFactors.card ≤ q :=
    calc
      2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hlog_le : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
    have hcast : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast h2pow
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hcast
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hcard_nonneg : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private lemma sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n ≤
      2 * Real.log q * Real.log x := by
  let S := Finset.filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n) (Finset.Ioc 0 ⌊x⌋₊)
  have hS_eq :
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
    · simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [S, Finset.mem_filter] at hn hnot
      have hnotpp : ¬ IsPrimePow n := fun hpp ↦ hnot ⟨hn.1, hn.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  let B : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).image (p ^ ·)
  have hS_sub : S ⊆ q.primeFactors.biUnion B := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨_, hn_le⟩, hncop, hpp⟩ := hn
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpq : p ∣ q := by
      by_contra hndvd
      exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    refine Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt hn_le
  have hdisj : (q.primeFactors : Set ℕ).PairwiseDisjoint B := by
    intro p₁ hp₁ p₂ hp₂ hpne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hpne ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hm₂
    have hk₁_ne : k₁ ≠ 0 := by
      have := (Finset.mem_Icc.mp hk₁).1
      omega
    have hk₂_ne : k₂ ≠ 0 := by
      have := (Finset.mem_Icc.mp hk₂).1
      omega
    have hmin₁ : (p₁ ^ k₁).minFac = p₁ := by
      rw [Nat.pow_minFac hk₁_ne, (Nat.prime_of_mem_primeFactors hp₁).minFac_eq]
    have hmin₂ : (p₂ ^ k₂).minFac = p₂ := by
      rw [Nat.pow_minFac hk₂_ne, (Nat.prime_of_mem_primeFactors hp₂).minFac_eq]
    calc
      p₁ = (p₁ ^ k₁).minFac := hmin₁.symm
      _ = (p₂ ^ k₂).minFac := by rw [heq]
      _ = p₂ := hmin₂
  have hfloor_ne : ⌊x⌋₊ ≠ 0 :=
    (Nat.floor_pos.mpr (by linarith : 1 ≤ x)).ne'
  have hx_pos : 0 ≤ x := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := hS_eq
    _ ≤ ∑ n ∈ q.primeFactors.biUnion B, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ B p, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_biUnion hdisj
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log x := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [Finset.sum_image (Nat.pow_right_injective hprime.two_le).injOn]
      have hinner :
          ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), ArithmeticFunction.vonMangoldt (p ^ k) =
            (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p := by
        calc
          ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), ArithmeticFunction.vonMangoldt (p ^ k)
            = ∑ _k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Real.log p := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_ne : k ≠ 0 := by
                have := (Finset.mem_Icc.mp hk).1
                omega
              rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
                ArithmeticFunction.vonMangoldt_apply_prime hprime]
          _ = (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p := by simp
      rw [hinner, ← Real.log_pow]
      have hpow_le : ((p : ℝ) ^ Nat.log p ⌊x⌋₊) ≤ x := by
        calc
          ((p : ℝ) ^ Nat.log p ⌊x⌋₊) = ((p ^ Nat.log p ⌊x⌋₊ : ℕ) : ℝ) := by norm_cast
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hfloor_ne
          _ ≤ x := Nat.floor_le hx_pos
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p ⌊x⌋₊ :=
        pow_pos (Nat.cast_pos.mpr hprime.pos) _
      exact Real.log_le_log hp_pos hpow_le
    _ = (q.primeFactors.card : ℝ) * Real.log x := by simp
    _ ≤ 2 * Real.log q * Real.log x :=
      mul_le_mul_of_nonneg_right (primeFactors_card_le_two_mul_log hq) hlogx_nonneg

/-- Replacing a complex Dirichlet character $\chi$ modulo $q \ne 0$ by its primitive inducing
character $\chi^\ast$ modulo $\mathrm{cond}(\chi)$ changes $\psi(x, \chi)$ by at most
$2\,(\log q)(\log x)$ for every $x \ge 2$. -/
theorem norm_psiTwist_sub_primitiveCharacter_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 2 ≤ x) :
    ‖psiTwist χ x - psiTwist χ.primitiveCharacter x‖ ≤ 2 * Real.log q * Real.log x := by
  by_cases hq : q = 1
  · subst hq
    have hzero : psiTwist χ x - psiTwist χ.primitiveCharacter x = 0 := by
      rw [psiTwist_def, psiTwist_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hchar : χ n = χ.primitiveCharacter n := by
        simpa using
          (χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) isCoprime_one_right).symm
      rw [hchar, sub_self]
    rw [hzero, norm_zero, Nat.cast_one, Real.log_one]
    norm_num
  · have hq2 : 2 ≤ q := by
      have hq0 : q ≠ 0 := NeZero.ne q
      omega
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    rw [psiTwist_def, psiTwist_def, ← Finset.sum_sub_distrib]
    calc
      ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ.primitiveCharacter n)‖
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (χ n - χ.primitiveCharacter n)‖ := by
          simpa [mul_sub] using
            norm_sum_le (Finset.Ioc 0 ⌊x⌋₊) fun n ↦
              (ArithmeticFunction.vonMangoldt n : ℂ) * (χ n - χ.primitiveCharacter n)
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            if ¬ n.Coprime q then ArithmeticFunction.vonMangoldt n else 0 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          by_cases hcop : n.Coprime q
          · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
            have hchar : χ.primitiveCharacter n = χ n := by
              simpa using χ.primitiveCharacter_apply_of_isCoprime hcopZ
            simp [hcop, hchar]
          · have hnotcopZ : ¬ IsCoprime (n : ℤ) (q : ℤ) := by
              rwa [Nat.isCoprime_iff_coprime]
            have hχ0 : χ n = 0 := by
              simpa using (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr hnotcopZ
            simp only [hcop, not_false_eq_true, ↓reduceIte, hχ0, zero_sub, norm_mul, norm_neg,
              Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
              (norm_dirichletCharacter_le_one χ.primitiveCharacter n)
      _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_filter]
      _ ≤ 2 * Real.log q * Real.log x := sum_vonMangoldt_not_coprime_le hq2 hx

end Chebyshev

namespace DirichletCharacter

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hk1]

private lemma norm_exp_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin α| := by
  have hfactor :
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((α : ℂ) * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by
    have hdiff :
        Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((-(α : ℂ)) * Complex.I) =
          2 * (Real.sin α : ℂ) * Complex.I := by
      have h1 : Complex.exp ((α : ℂ) * Complex.I) =
          (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (α : ℂ)
      have h2 : Complex.exp ((-(α : ℂ)) * Complex.I) =
          (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
        have := Complex.exp_mul_I (-(α : ℂ))
        rw [Complex.cos_neg, Complex.sin_neg] at this
        simpa [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg, neg_mul] using this
      rw [h1, h2]
      ring
    calc
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1
        = Complex.exp ((α : ℂ) * Complex.I + (α : ℂ) * Complex.I) -
            Complex.exp ((α : ℂ) * Complex.I + (-(α : ℂ)) * Complex.I) := by
          congr 1
          · congr 1
            push_cast
            ring
          · have hz : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
            rw [hz, Complex.exp_zero]
      _ = Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((-(α : ℂ)) * Complex.I)) := by
          rw [Complex.exp_add, Complex.exp_add, mul_sub]
      _ = Complex.exp ((α : ℂ) * Complex.I) * (2 * (Real.sin α : ℂ) * Complex.I) := by
          rw [hdiff]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma norm_stdAddChar (d : ℕ) [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma norm_sum_Ioc_stdAddChar_le_inv_sin {d : ℕ} [NeZero d] {a : ℕ}
    (ha1 : 1 ≤ a) (had : a ≤ d - 1) (A B : ℤ) :
    ‖∑ n ∈ Finset.Ioc A B, ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d))‖ ≤
      (Real.sin (Real.pi * a / d))⁻¹ := by
  have hd2 : 2 ≤ d := by
    have hd0 : d ≠ 0 := NeZero.ne d
    omega
  have hα_pos : 0 < Real.pi * a / d := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  have hα_lt : Real.pi * a / d < Real.pi := by
    have had_lt : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hd_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * a / d) := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  by_cases hAB : B ≤ A
  · rw [Finset.Ioc_eq_empty_of_le hAB, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hAB
    let N : ℕ := (B - A).toNat
    have hreindex :
        ∑ n ∈ Finset.Ioc A B, ZMod.stdAddChar ((n : ZMod d) * (a : ZMod d)) =
          ZMod.stdAddChar (((A + 1 : ℤ) : ZMod d) * (a : ZMod d)) *
            ∑ k ∈ Finset.range N, (ZMod.stdAddChar (a : ZMod d)) ^ k := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun k : ℕ ↦ A + 1 + (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, N] at hk
        simp only [Finset.mem_Ioc]
        omega
      · intro k₁ _ k₂ _ heq
        dsimp only at heq
        omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hn
        refine ⟨(n - (A + 1)).toNat, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range, N]
          omega
        · dsimp only
          omega
      · intro k _
        have hcast :
            (((A + 1 + (k : ℤ) : ℤ) : ZMod d) * (a : ZMod d)) =
              ((A + 1 : ℤ) : ZMod d) * (a : ZMod d) + k • (a : ZMod d) := by
          rw [nsmul_eq_mul]
          push_cast
          ring
        rw [hcast, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
    have hea_ne : ZMod.stdAddChar (a : ZMod d) ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := d)).map_zero_eq_one] at h1
      have ha0 : (a : ZMod d) = 0 := ZMod.injective_stdAddChar h1
      have hdvd : d ∣ a := (ZMod.natCast_eq_zero_iff a d).mp ha0
      have hle : d ≤ a := Nat.le_of_dvd (by omega) hdvd
      omega
    have hdenom :
        ‖ZMod.stdAddChar (a : ZMod d) - 1‖ = 2 * Real.sin (Real.pi * a / d) := by
      have hexp : ZMod.stdAddChar (a : ZMod d) =
          Complex.exp (((2 * (Real.pi * a / d) : ℝ) : ℂ) * Complex.I) := by
        rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      rw [hexp, norm_exp_two_mul_I_sub_one, abs_of_pos hsin_pos]
    rw [hreindex, norm_mul, norm_stdAddChar, one_mul, geom_sum_eq hea_ne, norm_div, hdenom]
    have hnum : ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖ ≤ 2 := by
      calc
        ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖
          ≤ ‖(ZMod.stdAddChar (a : ZMod d)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [norm_pow, norm_stdAddChar, one_pow, norm_one]
          norm_num
    calc
      ‖(ZMod.stdAddChar (a : ZMod d)) ^ N - 1‖ / (2 * Real.sin (Real.pi * a / d))
        ≤ 2 / (2 * Real.sin (Real.pi * a / d)) := by gcongr
      _ = (Real.sin (Real.pi * a / d))⁻¹ := by field_simp

private lemma sum_Icc_inv_sin_le {d : ℕ} (hd : 2 ≤ d) :
    ∑ a ∈ Finset.Icc 1 (d - 1), (Real.sin (Real.pi * a / d))⁻¹ ≤
      d * (1 + Real.log d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsplit :
      Finset.Icc 1 (d - 1) = Finset.Icc 1 (d / 2) ∪ Finset.Icc (d / 2 + 1) (d - 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (d / 2)) (Finset.Icc (d / 2 + 1) (d - 1)) := by
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  have hupper :
      ∑ a ∈ Finset.Icc (d / 2 + 1) (d - 1), (Real.sin (Real.pi * a / d))⁻¹ ≤
        ∑ b ∈ Finset.Icc 1 (d / 2), (Real.sin (Real.pi * b / d))⁻¹ := by
    have hbij :
        ∑ a ∈ Finset.Icc (d / 2 + 1) (d - 1), (Real.sin (Real.pi * a / d))⁻¹ =
          ∑ b ∈ Finset.Icc 1 (d - 1 - d / 2), (Real.sin (Real.pi * b / d))⁻¹ := by
      refine Finset.sum_nbij (fun a ↦ d - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Icc] at ha ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
        dsimp only at heq
        omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        refine ⟨d - b, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · dsimp only
          omega
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        have hsub : Real.pi * ((d - a : ℕ) : ℝ) / d = Real.pi - Real.pi * a / d := by
          rw [Nat.cast_sub (by omega)]
          field_simp
        rw [hsub, Real.sin_pi_sub]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) (fun b hb _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hb ⊢
      omega
    · simp only [Finset.mem_Icc] at hb
      have hb_pos : 0 < Real.pi * b / d := by
        have : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
        positivity
      have hb_le : Real.pi * b / d ≤ Real.pi := by
        have : (b : ℝ) ≤ d := by exact_mod_cast (by omega : b ≤ d)
        rw [div_le_iff₀ hd_pos]
        nlinarith [Real.pi_pos]
      exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hb_pos.le hb_le)
  have hjordan :
      ∑ a ∈ Finset.Icc 1 (d / 2), (Real.sin (Real.pi * a / d))⁻¹ ≤
        ∑ a ∈ Finset.Icc 1 (d / 2), (d : ℝ) / (2 * a) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hx0 : 0 ≤ Real.pi * a / d := by positivity
    have hx_half : Real.pi * a / d ≤ Real.pi / 2 := by
      have h2a : (2 : ℝ) * a ≤ d := by exact_mod_cast (by omega : 2 * a ≤ d)
      rw [div_le_div_iff₀ hd_pos two_pos]
      nlinarith [Real.pi_pos]
    have hsin_ge : 2 * (a : ℝ) / d ≤ Real.sin (Real.pi * a / d) := by
      have h := Real.mul_le_sin hx0 hx_half
      have hlin : 2 / Real.pi * (Real.pi * a / d) = 2 * (a : ℝ) / d := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hpos : 0 < 2 * (a : ℝ) / d := by positivity
    have hinv := inv_anti₀ hpos hsin_ge
    rwa [inv_div] at hinv
  have hM1 : 1 ≤ d / 2 := by omega
  have hlog_le : Real.log ((d / 2 : ℕ) : ℝ) ≤ Real.log d := by
    have hpos : (0 : ℝ) < (d / 2 : ℕ) := Nat.cast_pos.mpr hM1
    have hle : ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 2
    exact Real.log_le_log hpos hle
  calc
    ∑ a ∈ Finset.Icc 1 (d - 1), (Real.sin (Real.pi * a / d))⁻¹
      = (∑ a ∈ Finset.Icc 1 (d / 2), (Real.sin (Real.pi * a / d))⁻¹) +
          ∑ a ∈ Finset.Icc (d / 2 + 1) (d - 1), (Real.sin (Real.pi * a / d))⁻¹ := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 (d / 2), (Real.sin (Real.pi * a / d))⁻¹ := by linarith
    _ ≤ 2 * ∑ a ∈ Finset.Icc 1 (d / 2), (d : ℝ) / (2 * a) := by gcongr
    _ = (d : ℝ) * ∑ a ∈ Finset.Icc 1 (d / 2), (a : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
    _ ≤ (d : ℝ) * (1 + Real.log ((d / 2 : ℕ) : ℝ)) := by
        gcongr
        exact sum_Icc_inv_le_one_add_log hM1
    _ ≤ (d : ℝ) * (1 + Real.log d) := by gcongr

/-- **Pólya–Vinogradov inequality**: for any integer $d \ge 2$, any primitive complex Dirichlet
character $\chi$ modulo $d$, and all integers $A, B \in \mathbb{Z}$, the character sum over
$(A, B] \cap \mathbb{Z}$ satisfies
$\left|\sum_{A < n \le B} \chi(n)\right| \le \sqrt{d}\,(1 + \log d)$. -/
theorem IsPrimitive.norm_sum_Ioc_le_polyaVinogradov {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (A B : ℤ) :
    ‖∑ n ∈ Finset.Ioc A B, χ n‖ ≤ Real.sqrt d * (1 + Real.log d) := by
  have : NeZero d := ⟨by omega⟩
  let e : AddChar (ZMod d) ℂ := ZMod.stdAddChar
  have he : e.IsPrimitive := ZMod.isPrimitive_stdAddChar d
  have hg_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt d := hχ.inv.norm_gaussSum he
  have hident :
      (∑ n ∈ Finset.Ioc A B, χ n) * gaussSum χ⁻¹ e =
        ∑ a ∈ Finset.Icc 1 (d - 1),
          χ⁻¹ a * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d)) := by
    have hpt (n : ℤ) :
        χ n * gaussSum χ⁻¹ e = ∑ x : ZMod d, χ⁻¹ x * e ((n : ZMod d) * x) := by
      have hgs := gaussSum_mulShift_of_isPrimitive e hχ.inv (n : ZMod d)
      rw [inv_inv] at hgs
      simpa [gaussSum, AddChar.mulShift_apply] using hgs.symm
    calc
      (∑ n ∈ Finset.Ioc A B, χ n) * gaussSum χ⁻¹ e
        = ∑ n ∈ Finset.Ioc A B, χ n * gaussSum χ⁻¹ e := Finset.sum_mul _ _ _
      _ = ∑ n ∈ Finset.Ioc A B, ∑ x : ZMod d, χ⁻¹ x * e ((n : ZMod d) * x) := by
          simp_rw [hpt]
      _ = ∑ x : ZMod d, χ⁻¹ x * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ Finset.range d,
            χ⁻¹ a * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d)) := by
          refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
          · intro x _
            exact Finset.mem_range.mpr (ZMod.val_lt x)
          · intro x₁ _ x₂ _ hval
            exact ZMod.val_injective d hval
          · intro a ha
            exact ⟨(a : ZMod d), Finset.mem_coe.mpr (Finset.mem_univ _),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp ha))⟩
          · intro x _
            rw [ZMod.natCast_zmod_val]
      _ = ∑ a ∈ Finset.Icc 1 (d - 1),
            χ⁻¹ a * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d)) := by
          have hrange : Finset.range d = insert 0 (Finset.Icc 1 (d - 1)) := by
            ext a
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hrange, Finset.sum_insert (by simp)]
          have h0 : χ⁻¹ (0 : ZMod d) = 0 := DirichletCharacter.map_zero' χ⁻¹ (by omega)
          simp [h0]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine le_of_mul_le_mul_right ?_ hsqrt_pos
  calc
    ‖∑ n ∈ Finset.Ioc A B, χ n‖ * Real.sqrt d
      = ‖(∑ n ∈ Finset.Ioc A B, χ n) * gaussSum χ⁻¹ e‖ := by
        rw [norm_mul, hg_norm]
    _ = ‖∑ a ∈ Finset.Icc 1 (d - 1),
          χ⁻¹ a * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d))‖ := by
        rw [hident]
    _ ≤ ∑ a ∈ Finset.Icc 1 (d - 1),
          ‖χ⁻¹ a * ∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 (d - 1), (Real.sin (Real.pi * a / d))⁻¹ := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        simp only [Finset.mem_Icc] at ha
        rw [norm_mul]
        calc
          ‖χ⁻¹ (a : ZMod d)‖ * ‖∑ n ∈ Finset.Ioc A B, e ((n : ZMod d) * (a : ZMod d))‖
            ≤ 1 * (Real.sin (Real.pi * a / d))⁻¹ := by
              gcongr
              · exact norm_dirichletCharacter_le_one χ⁻¹ a
              · exact norm_sum_Ioc_stdAddChar_le_inv_sin ha.1 ha.2 A B
          _ = (Real.sin (Real.pi * a / d))⁻¹ := one_mul _
    _ ≤ (d : ℝ) * (1 + Real.log d) := sum_Icc_inv_sin_le hd
    _ = (Real.sqrt d * Real.sqrt d) * (1 + Real.log d) := by
        nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg d)]
    _ = Real.sqrt d * (1 + Real.log d) * Real.sqrt d := by ring

private lemma log_natCast_eq_sum_Icc_sub {m : ℕ} (hm : 1 ≤ m) :
    Real.log m = ∑ k ∈ Finset.Icc 1 (m - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
      ring

/-- **Logarithmically weighted Pólya–Vinogradov inequality**: for any integer $d \ge 2$, any
primitive complex Dirichlet character $\chi$ modulo $d$, and any real threshold $Y \ge 1$,
$\left|\sum_{1 \le m \le Y} (\log m)\,\chi(m)\right| \le \sqrt{d}\,(1 + \log d)\,\log Y$. -/
theorem IsPrimitive.norm_sum_Icc_log_mul_le_polyaVinogradov {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {Y : ℝ} (hY : 1 ≤ Y) :
    ‖∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (Real.log m : ℂ) * χ m‖ ≤
      Real.sqrt d * (1 + Real.log d) * Real.log Y := by
  let M : ℕ := ⌊Y⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hY
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, (Real.log m : ℂ) * χ m =
        ∑ k ∈ Finset.Icc 1 (M - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log k : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (k + 1) M, χ m := by
    calc
      ∑ m ∈ Finset.Icc 1 M, (Real.log m : ℂ) * χ m
        = ∑ m ∈ Finset.Icc 1 M,
            ∑ k ∈ Finset.Icc 1 (M - 1),
              if k + 1 ≤ m then ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log k : ℝ) : ℂ) * χ m
              else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Icc] at hm
          rw [log_natCast_eq_sum_Icc_sub hm.1, Complex.ofReal_sum, Finset.sum_mul,
            ← Finset.sum_filter]
          have hfilt :
              Finset.filter (fun k ↦ k + 1 ≤ m) (Finset.Icc 1 (M - 1)) =
                Finset.Icc 1 (m - 1) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hfilt]
      _ = ∑ k ∈ Finset.Icc 1 (M - 1),
            ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log k : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc (k + 1) M, χ m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [Finset.mem_Icc] at hk
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hfilt :
              Finset.filter (fun m ↦ k + 1 ≤ m) (Finset.Icc 1 M) = Finset.Icc (k + 1) M := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hfilt]
  have hinner (k : ℕ) :
      ‖∑ m ∈ Finset.Icc (k + 1) M, χ m‖ ≤ Real.sqrt d * (1 + Real.log d) := by
    have hbij :
        ∑ m ∈ Finset.Icc (k + 1) M, χ m = ∑ n ∈ Finset.Ioc (k : ℤ) (M : ℤ), χ n := by
      refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_Ioc]
        omega
      · intro m₁ _ m₂ _ heq
        exact Int.ofNat.inj heq
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hn
        refine ⟨n.toNat, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · dsimp only
          omega
      · intro m _
        simp
    rw [hbij]
    exact hχ.norm_sum_Ioc_le_polyaVinogradov hd k M
  have hC_nonneg : 0 ≤ Real.sqrt d * (1 + Real.log d) := by
    have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    positivity
  have hlogM_le : Real.log M ≤ Real.log Y :=
    Real.log_le_log (Nat.cast_pos.mpr hM1) (Nat.floor_le (by linarith))
  calc
    ‖∑ m ∈ Finset.Icc 1 M, (Real.log m : ℂ) * χ m‖
      = ‖∑ k ∈ Finset.Icc 1 (M - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log k : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (k + 1) M, χ m‖ := by rw [hswap]
    _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1),
          ‖((Real.log ((k + 1 : ℕ) : ℝ) - Real.log k : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (k + 1) M, χ m‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1),
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) * (Real.sqrt d * (1 + Real.log d)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [Finset.mem_Icc] at hk
        have hdiff_nonneg : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
          have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
          exact sub_nonneg.mpr (Real.log_le_log hk_pos hk_le)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
        gcongr
        exact hinner k
    _ = Real.sqrt d * (1 + Real.log d) *
          ∑ k ∈ Finset.Icc 1 (M - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
        rw [← Finset.sum_mul, mul_comm]
    _ = Real.sqrt d * (1 + Real.log d) * Real.log M := by
        rw [← log_natCast_eq_sum_Icc_sub hM1]
    _ ≤ Real.sqrt d * (1 + Real.log d) * Real.log Y :=
        mul_le_mul_of_nonneg_left hlogM_le hC_nonneg

/-- There exists a primitive complex Dirichlet character modulo $3$, witnessing non-vacuity of
the primitivity hypothesis in `DirichletCharacter.IsPrimitive.norm_sum_Ioc_le_polyaVinogradov`. -/
theorem exists_isPrimitive_mod_three : ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive := by
  obtain ⟨χ, hχ2⟩ :=
    exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 3) (a := (2 : ZMod 3)) (by decide)
  refine ⟨χ, ?_⟩
  rw [isPrimitive_def]
  rcases Nat.prime_three.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | h3
  · exfalso
    have hχ1 : χ = 1 := eq_one_iff_conductor_eq_one.mpr h1
    rw [hχ1, MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))] at hχ2
    exact hχ2 rfl
  · exact h3

/-- There exists a non-primitive complex Dirichlet character modulo $3$ (namely the principal
character), witnessing non-tautology of `DirichletCharacter.IsPrimitive` on a nontrivial character
group. -/
theorem exists_not_isPrimitive_mod_three : ∃ ψ : DirichletCharacter ℂ 3, ¬ ψ.IsPrimitive := by
  refine ⟨1, ?_⟩
  rw [isPrimitive_def, conductor_one]
  omega

end DirichletCharacter
