module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Squarefree Reciprocal Totient Sums, Shifted Totients, and Prime-Tail Bounds

This module develops elementary and multiplicative estimates under standard Lean axioms for sums
of reciprocals of Euler's totient function over squarefree integers coprime to a modulus $W$,
shifted totient weights $\varphi_2(u) = \prod_{p \mid u} (p - 2)$, least-common-multiple
diagonalization identities, and prime-tail Euler-product bounds:

1. **Squarefree coprime finsets and reciprocal totient sums** (`Nat.sqfreeCoprimeFinset`,
   `Nat.sqfreeTotientSum`): membership, monotonicity, positivity, and boundary properties for
   $S_W(x) = \sum_{1 \le u \le \lfloor x \rfloor_+,\, \mu^2(u)=1,\, \gcd(u,W)=1} \varphi(u)^{-1}$.
2. **Logarithmic asymptotic with $O_W(1)$ error**
   (`Nat.exists_abs_sqfreeTotientSum_sub_log_le`): via finite Dirichlet convolution in
   `ArithmeticFunction ℝ` and cube-free smooth parameterization (without infinite Euler products),
   $|S_W(x) - (\varphi(W)/W) \log x| \le K$ uniformly for all $x \ge 1$ when $W \ge 1$.
3. **Shifted totient $\varphi_2$ and LCM diagonalization identities** (`Nat.totientShiftTwo`,
   `Nat.sum_divisors_totientShiftTwo_eq_totient`, `Nat.inv_lcm_eq_sum_dvd_gcd`,
   `Nat.inv_totient_lcm_eq_sum_dvd_gcd`): divisor-sum inversion of $\varphi_2$ on odd squarefree
   integers and exact diagonalizations of $\mathrm{lcm}(d, e)^{-1}$ and
   $\varphi(\mathrm{lcm}(d, e))^{-1}$ over common divisors $u \mid \gcd(d, e)$.
4. **Comparison inequalities and prime-tail Euler-product bounds**
   (`Nat.inv_totient_le_totientShiftTwo_mul_sq_div_pow_four`,
   `Nat.sum_sqfreeCoprimeFinset_inv_totient_sq_le`,
   `Nat.sum_sqfreeCoprimeFinset_totientShiftTwo_le`,
   `Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le`,
   `Nat.sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le`,
   `Nat.sum_sqfreeCoprimeFinset_sq_div_totient_pow_four_le`): upper and lower moment comparisons
   between $\varphi(u)^{-1}$ and $\varphi_2(u) u^2 / \varphi(u)^4$, quantitative $O(B_0^{-1})$
   tail bounds when all primes $p \le B_0$ divide $W$, and concrete witnesses.

## Main declarations

- `Nat.sqfreeCoprimeFinset`, `Nat.sqfreeTotientSum`: squarefree $W$-coprime integers up to $N$
  and their reciprocal totient sum up to $\lfloor x \rfloor_+$.
- `Nat.exists_abs_sqfreeTotientSum_sub_log_le`: uniform $O_W(1)$ asymptotic
  $|S_W(x) - (\varphi(W)/W) \log x| \le K$ for $W \ge 1$ and $x \ge 1$.
- `Nat.totientShiftTwo`, `Nat.sum_divisors_totientShiftTwo_eq_totient`,
  `Nat.inv_lcm_eq_sum_dvd_gcd`, `Nat.inv_totient_lcm_eq_sum_dvd_gcd`: shifted totient weight
  $\prod_{p \mid u} (p - 2)$ and LCM reciprocal diagonalizations.
- `Nat.inv_totient_le_totientShiftTwo_mul_sq_div_pow_four`,
  `Nat.sum_sqfreeCoprimeFinset_inv_totient_sq_le`,
  `Nat.sum_sqfreeCoprimeFinset_totientShiftTwo_le`,
  `Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le`,
  `Nat.sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le`,
  `Nat.sum_sqfreeCoprimeFinset_sq_div_totient_pow_four_le`,
  `Nat.sqfreeCoprimeFinset_two_five`, `Nat.totientShiftTwo_fifteen`: comparison bounds,
  prime-tail Euler-product estimates, and explicit evaluation witnesses.
-/

public section

namespace Nat

/-! ### 1. Squarefree coprime finset and reciprocal totient sum -/

/-- The finite set of squarefree integers $u \in [1, N]$ that are coprime to $W$. -/
def sqfreeCoprimeFinset (W N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun u ↦ Squarefree u ∧ u.Coprime W)

/-- Definitional unfolding of `Nat.sqfreeCoprimeFinset`. -/
theorem sqfreeCoprimeFinset_def (W N : ℕ) :
    sqfreeCoprimeFinset W N = (Finset.Icc 1 N).filter (fun u ↦ Squarefree u ∧ u.Coprime W) := by
  rfl

/-- Membership characterization for `Nat.sqfreeCoprimeFinset`. -/
@[simp, grind =]
theorem mem_sqfreeCoprimeFinset_iff {W N u : ℕ} :
    u ∈ sqfreeCoprimeFinset W N ↔ 1 ≤ u ∧ u ≤ N ∧ Squarefree u ∧ u.Coprime W := by
  simp only [sqfreeCoprimeFinset_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- At upper bound $N = 0$, `Nat.sqfreeCoprimeFinset W 0` is empty. -/
@[simp, grind =]
theorem sqfreeCoprimeFinset_zero_right (W : ℕ) : sqfreeCoprimeFinset W 0 = ∅ := by
  ext u
  simp only [mem_sqfreeCoprimeFinset_iff, Finset.notMem_empty, iff_false]
  omega

/-- Whenever $1 \le N$, the unit $1$ belongs to `Nat.sqfreeCoprimeFinset W N`. -/
theorem one_mem_sqfreeCoprimeFinset {W N : ℕ} (hN : 1 ≤ N) : 1 ∈ sqfreeCoprimeFinset W N := by
  simp [hN]

/-- Monotonicity of `Nat.sqfreeCoprimeFinset W` in the cutoff $N$. -/
theorem sqfreeCoprimeFinset_mono {W M N : ℕ} (h : M ≤ N) :
    sqfreeCoprimeFinset W M ⊆ sqfreeCoprimeFinset W N := by
  intro u hu
  rw [mem_sqfreeCoprimeFinset_iff] at hu ⊢
  exact ⟨hu.1, hu.2.1.trans h, hu.2.2⟩

/-- Sum of reciprocals of Euler's totient function over squarefree integers $u \le x$ coprime
to $W$. -/
noncomputable def sqfreeTotientSum (W : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W ⌊x⌋₊, (u.totient : ℝ)⁻¹

/-- Definitional unfolding of `Nat.sqfreeTotientSum`. -/
theorem sqfreeTotientSum_def (W : ℕ) (x : ℝ) :
    sqfreeTotientSum W x = ∑ u ∈ sqfreeCoprimeFinset W ⌊x⌋₊, (u.totient : ℝ)⁻¹ := by
  rfl

/-- For $x < 1$, `Nat.sqfreeTotientSum W x` vanishes because $\lfloor x \rfloor_+ = 0$. -/
theorem sqfreeTotientSum_of_lt_one {W : ℕ} {x : ℝ} (hx : x < 1) : sqfreeTotientSum W x = 0 := by
  rw [sqfreeTotientSum_def, Nat.floor_eq_zero.mpr hx, sqfreeCoprimeFinset_zero_right,
    Finset.sum_empty]

/-- Nonnegativity of `Nat.sqfreeTotientSum W x` for all $W \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem sqfreeTotientSum_nonneg (W : ℕ) (x : ℝ) : 0 ≤ sqfreeTotientSum W x :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For $x \ge 1$, the $u = 1$ summand gives $1 \le \mathrm{sqfreeTotientSum}\,W\,x$. -/
theorem one_le_sqfreeTotientSum {W : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ sqfreeTotientSum W x := by
  have h1 : 1 ∈ sqfreeCoprimeFinset W ⌊x⌋₊ :=
    one_mem_sqfreeCoprimeFinset ((Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx))
  simpa [sqfreeTotientSum_def] using
    Finset.single_le_sum (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity) h1

/-- Monotonicity of `Nat.sqfreeTotientSum W` on $\mathbb{R}$. -/
theorem sqfreeTotientSum_mono {W : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    sqfreeTotientSum W x ≤ sqfreeTotientSum W y :=
  Finset.sum_le_sum_of_subset_of_nonneg (sqfreeCoprimeFinset_mono (Nat.floor_mono hxy))
    fun _ _ _ ↦ by positivity

/-! ### 2. Logarithmic asymptotic via finite Dirichlet convolution -/

section LogarithmicAsymptotic

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def fW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun u ↦ if 1 ≤ u ∧ Squarefree u ∧ u.Coprime W then (u.totient : ℝ)⁻¹ else 0, by simp⟩

private noncomputable def gW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if 1 ≤ n ∧ n.Coprime W then (n : ℝ)⁻¹ else 0, by simp⟩

private noncomputable def muW (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if 1 ≤ d ∧ d.Coprime W then (μ d : ℝ) / (d : ℝ) else 0, by simp⟩

private noncomputable def convW (W : ℕ) : ArithmeticFunction ℝ :=
  fW W * muW W

private lemma isMultiplicative_fW (W : ℕ) : (fW W).IsMultiplicative := by
  refine ⟨by simp [fW], fun {a b} hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0; · simp [fW]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [fW]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  simp only [fW, ArithmeticFunction.coe_mk, ha1, hb1, hab1, true_and,
    Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, Nat.totient_mul hab, Nat.cast_mul]
  split_ifs <;> simp_all [mul_comm]

private lemma isMultiplicative_muW (W : ℕ) : (muW W).IsMultiplicative := by
  refine ⟨by simp [muW], fun {a b} hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0; · simp [muW]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [muW]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [muW, ArithmeticFunction.coe_mk, ha1, hb1, hab1, true_and,
    Nat.coprime_mul_iff_left, hmu, Nat.cast_mul]
  split_ifs <;> simp_all; ring

private lemma isMultiplicative_convW (W : ℕ) : (convW W).IsMultiplicative :=
  (isMultiplicative_fW W).mul (isMultiplicative_muW W)

private lemma muW_mul_gW (W : ℕ) : muW W * gW W = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  by_cases hcop : n.Coprime W
  · rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        muW W x.1 * gW W x.2 = ((μ x.1 : ℝ) * (ζ x.2 : ℝ)) * (n : ℝ)⁻¹ := by
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx10 : x.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
      have hx20 : x.2 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, mul_zero])
      have hcop' : x.1.Coprime W ∧ x.2.Coprime W :=
        Nat.coprime_mul_iff_left.mp (hmul ▸ hcop)
      have hz : ((ζ : ArithmeticFunction ℕ) x.2 : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply_ne hx20]
      change (if 1 ≤ x.1 ∧ x.1.Coprime W then (μ x.1 : ℝ) / (x.1 : ℝ) else 0) *
          (if 1 ≤ x.2 ∧ x.2.Coprime W then (x.2 : ℝ)⁻¹ else 0) = _
      rw [ite_eq_left ⟨Nat.pos_of_ne_zero hx10, hcop'.1⟩,
        ite_eq_left ⟨Nat.pos_of_ne_zero hx20, hcop'.2⟩, hz, mul_one,
        div_eq_mul_inv, mul_assoc, ← mul_inv, ← Nat.cast_mul, hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hmz : (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (ζ x.2 : ℝ)) =
        (1 : ArithmeticFunction ℝ) n := by
      rw [← ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ), ArithmeticFunction.mul_apply]
      rfl
    rw [hmz]
    rcases eq_or_ne n 1 with rfl | hn1 <;> simp [*]
  · have hn1 : n ≠ 1 := fun h ↦ hcop (h ▸ Nat.coprime_one_left W)
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne hn1]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hnot : ¬ (x.1.Coprime W ∧ x.2.Coprime W) := fun hc ↦
      hcop (hmul ▸ Nat.coprime_mul_iff_left.mpr hc)
    change (if 1 ≤ x.1 ∧ x.1.Coprime W then (μ x.1 : ℝ) / (x.1 : ℝ) else 0) *
        (if 1 ≤ x.2 ∧ x.2.Coprime W then (x.2 : ℝ)⁻¹ else 0) = 0
    by_cases hc1 : x.1.Coprime W
    · have hc2 : ¬ x.2.Coprime W := fun h2 ↦ hnot ⟨hc1, h2⟩
      rw [ite_eq_right (fun h : 1 ≤ x.2 ∧ x.2.Coprime W ↦ hc2 h.2), mul_zero]
    · rw [ite_eq_right (fun h : 1 ≤ x.1 ∧ x.1.Coprime W ↦ hc1 h.2), zero_mul]

private lemma convW_mul_gW (W : ℕ) : convW W * gW W = fW W := by
  rw [convW, mul_assoc, muW_mul_gW, mul_one]

private lemma not_coprime_pow_of_dvd {W p k : ℕ} (hp : p.Prime) (hdvd : p ∣ W) (hk : 1 ≤ k) :
    ¬ (p ^ k).Coprime W := fun hc ↦
  hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) hdvd)

private lemma convW_prime_pow_of_dvd {W p e : ℕ} (hp : p.Prime) (hdvd : p ∣ W) (he : 1 ≤ e) :
    convW W (p ^ e) = 0 := by
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp
  rw [Nat.pow_div hi_le hp.pos]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [muW, not_coprime_pow_of_dvd hp hdvd he]
  · simp [fW, not_coprime_pow_of_dvd hp hdvd (Nat.pos_of_ne_zero hi0)]

private lemma convW_prime_of_not_dvd {W p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ W) :
    convW W p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hcop : p.Coprime W := hp.coprime_iff_not_dvd.mpr hndvd
  conv_lhs => rw [← pow_one p]
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp
  rw [pow_one, Nat.div_one, Nat.div_self hp.pos]
  have hf1 : fW W 1 = 1 := (isMultiplicative_fW W).map_one
  have hm1 : muW W 1 = 1 := (isMultiplicative_muW W).map_one
  have hfp : fW W p = ((p : ℝ) - 1)⁻¹ := by
    change (if 1 ≤ p ∧ Squarefree p ∧ p.Coprime W then (p.totient : ℝ)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hp.squarefree, hcop⟩, totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  have hmp : muW W p = -1 / (p : ℝ) := by
    change (if 1 ≤ p ∧ p.Coprime W then (μ p : ℝ) / (p : ℝ) else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hcop⟩, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one]
  rw [hf1, hm1, hfp, hmp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private lemma convW_prime_sq_of_not_dvd {W p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ W) :
    convW W (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hcop : p.Coprime W := hp.coprime_iff_not_dvd.mpr hndvd
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp
  have hdiv1 : p ^ 2 / p ^ 1 = p := by rw [sq, pow_one, Nat.mul_div_right p hp.pos]
  rw [Nat.div_one, hdiv1, pow_one, Nat.div_self (pow_pos hp.pos 2)]
  have hnsq : ¬ Squarefree (p ^ 2) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by norm_num)]; omega
  have hmu2 : μ (p ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by norm_num)]; simp
  have hfp2 : fW W (p ^ 2) = 0 := by simp [fW, hnsq]
  have hmp2 : muW W (p ^ 2) = 0 := by simp [muW, hmu2]
  have hfp : fW W p = ((p : ℝ) - 1)⁻¹ := by
    change (if 1 ≤ p ∧ Squarefree p ∧ p.Coprime W then (p.totient : ℝ)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hp.squarefree, hcop⟩, totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  have hmp : muW W p = -1 / (p : ℝ) := by
    change (if 1 ≤ p ∧ p.Coprime W then (μ p : ℝ) / (p : ℝ) else 0) = _
    rw [ite_eq_left ⟨hp.one_le, hcop⟩, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one]
  rw [hfp2, hmp2, hfp, hmp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private lemma convW_prime_pow_of_three_le {W p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    convW W (p ^ e) = 0 := by
  rw [convW, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ fW W a * muW W b,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp
  rw [Nat.pow_div hi_le hp.pos]
  by_cases hi2 : 2 ≤ i
  · have hnsq : ¬ Squarefree (p ^ i) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
    simp [fW, hnsq]
  · have hmu : μ (p ^ (e - i)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]; omega
    simp [muW, hmu]

private def coprimePrimesLE (W P : ℕ) : Finset ℕ :=
  (Finset.Icc 2 P).filter (fun p ↦ p.Prime ∧ ¬ p ∣ W)

private def cubeFreeExps (W P : ℕ) : Finset (coprimePrimesLE W P → ℕ) :=
  Fintype.piFinset (fun _ : coprimePrimesLE W P ↦ ({0, 1, 2} : Finset ℕ))

private def evalPrimeExps {W P : ℕ} (e : coprimePrimesLE W P → ℕ) : ℕ :=
  ∏ p : coprimePrimesLE W P, p.1 ^ e p

private lemma prime_of_mem_coprimePrimesLE {W P p : ℕ} (hp : p ∈ coprimePrimesLE W P) :
    p.Prime := ((Finset.mem_filter.mp hp).2).1

private lemma not_dvd_of_mem_coprimePrimesLE {W P p : ℕ} (hp : p ∈ coprimePrimesLE W P) :
    ¬ p ∣ W := ((Finset.mem_filter.mp hp).2).2

private lemma evalPrimeExps_pos {W P : ℕ} (e : coprimePrimesLE W P → ℕ) :
    0 < evalPrimeExps e :=
  Finset.prod_pos fun p _ ↦ pow_pos (prime_of_mem_coprimePrimesLE p.2).pos (e p)

private lemma evalPrimeExps_injective (W P : ℕ) :
    Function.Injective (evalPrimeExps (W := W) (P := P)) := by
  intro e₁ e₂ h
  funext q
  have hfact : ∀ e : coprimePrimesLE W P → ℕ, (evalPrimeExps e).factorization q.1 = e q := by
    intro e
    unfold evalPrimeExps
    rw [Nat.factorization_prod_apply
      (fun p _ ↦ (pow_pos (prime_of_mem_coprimePrimesLE p.2).pos _).ne')]
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ ?_) (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    · rw [(prime_of_mem_coprimePrimesLE q.2).factorization_pow, Finsupp.single_eq_same]
    · rw [(prime_of_mem_coprimePrimesLE p.2).factorization_pow,
        Finsupp.single_eq_of_ne (fun hv ↦ hpq (Subtype.ext hv.symm))]
  rw [← hfact e₁, h, hfact e₂]

private lemma convW_evalPrimeExps {W P : ℕ} (e : coprimePrimesLE W P → ℕ) :
    convW W (evalPrimeExps e) = ∏ p : coprimePrimesLE W P, convW W (p.1 ^ e p) := by
  unfold evalPrimeExps
  refine (isMultiplicative_convW W).map_prod (fun p : coprimePrimesLE W P ↦ p.1 ^ e p)
    Finset.univ fun p _ q _ hpq ↦ ?_
  have hne : p.1 ≠ q.1 := fun hv ↦ hpq (Subtype.ext hv)
  exact ((Nat.coprime_primes (prime_of_mem_coprimePrimesLE p.2)
    (prime_of_mem_coprimePrimesLE q.2)).mpr hne).pow (e p) (e q)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_cubeFreeExps_convW (W P : ℕ) :
    ∑ e ∈ cubeFreeExps W P, convW W (evalPrimeExps e) = 1 := by
  simp_rw [convW_evalPrimeExps, cubeFreeExps]
  rw [Finset.sum_prod_piFinset ({0, 1, 2} : Finset ℕ)
    (fun (p : coprimePrimesLE W P) (k : ℕ) ↦ convW W (p.1 ^ k))]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  have hp : p.1.Prime := prime_of_mem_coprimePrimesLE p.2
  have hnd : ¬ p.1 ∣ W := not_dvd_of_mem_coprimePrimesLE p.2
  have h012 : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
  rw [h012, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    pow_zero, pow_one, (isMultiplicative_convW W).map_one,
    convW_prime_of_not_dvd hp hnd, convW_prime_sq_of_not_dvd hp hnd]
  ring

private noncomputable def convMomentConst : ℝ :=
  Real.exp (∑' n : ℕ, 4 * ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹)

private lemma convMomentConst_pos : 0 < convMomentConst :=
  Real.exp_pos _

private lemma prime_rpow_term_le {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) ^ (1 / 3 : ℝ) + (p : ℝ) ^ (2 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hc_pos : 0 < (p : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hab : (p : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hbc : (p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (4 / 3 : ℝ) = (p : ℝ) ^ 2 := by
    rw [← Real.rpow_add hp_pos]; norm_num
  rw [show 4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹ = 4 / (p : ℝ) ^ (4 / 3 : ℝ) by ring,
    div_le_div_iff₀ (mul_pos hp_pos hp1_pos) hc_pos]
  nlinarith [hc_pos.le]

private lemma sum_cubeFreeExps_abs_convW_mul_rpow_le (W P : ℕ) :
    ∑ e ∈ cubeFreeExps W P, |convW W (evalPrimeExps e)| * (evalPrimeExps e : ℝ) ^ (1 / 3 : ℝ) ≤
      convMomentConst := by
  have hterm : ∀ e ∈ cubeFreeExps W P,
      |convW W (evalPrimeExps e)| * (evalPrimeExps e : ℝ) ^ (1 / 3 : ℝ) =
        ∏ p : coprimePrimesLE W P,
          |convW W (p.1 ^ e p)| * ((p.1 ^ e p : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    intro e _
    rw [convW_evalPrimeExps, Finset.abs_prod]
    unfold evalPrimeExps
    rw [Nat.cast_prod, finset_prod_rpow_nonneg _ _ (fun _ _ ↦ by positivity),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, cubeFreeExps,
    Finset.sum_prod_piFinset ({0, 1, 2} : Finset ℕ)
      (fun (p : coprimePrimesLE W P) (k : ℕ) ↦
        |convW W (p.1 ^ k)| * ((p.1 ^ k : ℕ) : ℝ) ^ (1 / 3 : ℝ))]
  have hprod_le : (∏ p : coprimePrimesLE W P, ∑ k ∈ ({0, 1, 2} : Finset ℕ),
        |convW W (p.1 ^ k)| * ((p.1 ^ k : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
      ∏ p : coprimePrimesLE W P, Real.exp (4 * ((p.1 : ℝ) ^ (4 / 3 : ℝ))⁻¹) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun p _ ↦ ?_
    have hp : p.1.Prime := prime_of_mem_coprimePrimesLE p.2
    have hnd : ¬ p.1 ∣ W := not_dvd_of_mem_coprimePrimesLE p.2
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp.two_le
    have hden : 0 < (p.1 : ℝ) * ((p.1 : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    have hpos_div : 0 < 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) := _root_.div_pos one_pos hden
    have h012 : ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 {2}) := rfl
    rw [h012, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, pow_zero, pow_one, (isMultiplicative_convW W).map_one, abs_one,
      Nat.cast_one, Real.one_rpow, mul_one, convW_prime_of_not_dvd hp hnd,
      convW_prime_sq_of_not_dvd hp hnd, abs_of_pos hpos_div,
      show (-1 : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) = -(1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) by
        ring,
      abs_neg, abs_of_pos hpos_div]
    have hrpow2 : (((p.1 ^ 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = (p.1 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hrpow2, show 1 + (1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) * (p.1 : ℝ) ^ (1 / 3 : ℝ) +
        1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) * (p.1 : ℝ) ^ (2 / 3 : ℝ)) =
        1 + ((p.1 : ℝ) ^ (1 / 3 : ℝ) + (p.1 : ℝ) ^ (2 / 3 : ℝ)) /
          ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) by ring]
    exact (add_le_add_right (prime_rpow_term_le hp) 1).trans
      (by linarith [Real.add_one_le_exp (4 * ((p.1 : ℝ) ^ (4 / 3 : ℝ))⁻¹)])
  refine hprod_le.trans ?_
  rw [← Real.exp_sum, Finset.sum_coe_sort (coprimePrimesLE W P)
    (fun p ↦ 4 * ((p : ℝ) ^ (4 / 3 : ℝ))⁻¹)]
  exact Real.exp_le_exp.mpr <|
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)).mul_left 4).sum_le_tsum
      (coprimePrimesLE W P) fun _ _ ↦ by positivity

private lemma mem_image_cubeFreeExps_of_convW_ne_zero {W P m : ℕ} (hm1 : 1 ≤ m) (hmP : m ≤ P)
    (hne : convW W m ≠ 0) :
    m ∈ (cubeFreeExps W P).image evalPrimeExps := by
  have hm0 : m ≠ 0 := by omega
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm0
  have hmult : convW W m = ∏ p ∈ m.primeFactors, convW W (p ^ m.factorization p) := by
    conv_lhs => rw [← hprod]
    refine (isMultiplicative_convW W).map_prod (fun p ↦ p ^ m.factorization p) m.primeFactors
      fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hp_mem : ∀ p ∈ m.primeFactors, p ∈ coprimePrimesLE W P ∧ m.factorization p ≤ 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hfac_pos : 1 ≤ m.factorization p := hpp.factorization_pos_of_dvd hm0 hdvd
    have hp_ne : convW W (p ^ m.factorization p) ≠ 0 := fun hz ↦
      hne (by rw [hmult, Finset.prod_eq_zero hp hz])
    have hnd : ¬ p ∣ W := fun hdW ↦ hp_ne (convW_prime_pow_of_dvd hpp hdW hfac_pos)
    have hle2 : m.factorization p ≤ 2 := by
      by_contra hgt; exact hp_ne (convW_prime_pow_of_three_le hpp (by omega))
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpp.two_le, (Nat.le_of_dvd hm1 hdvd).trans hmP⟩, hpp, hnd⟩, hle2⟩
  let e : coprimePrimesLE W P → ℕ := fun p ↦ m.factorization p.1
  have hz_not_mem : ∀ p : ℕ, p.Prime → p ∉ m.primeFactors → m.factorization p = 0 :=
    fun p hp hnot ↦ Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
      hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
  refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
  · rw [cubeFreeExps, Fintype.mem_piFinset]
    intro p
    by_cases hp : p.1 ∈ m.primeFactors
    · have h2 := (hp_mem p.1 hp).2
      simp only [e, Finset.mem_insert, Finset.mem_singleton]; omega
    · simp [e, hz_not_mem p.1 (prime_of_mem_coprimePrimesLE p.2) hp]
  · unfold evalPrimeExps
    rw [Finset.prod_coe_sort (coprimePrimesLE W P) (fun p ↦ p ^ m.factorization p)]
    exact (Finset.prod_subset (fun p hp ↦ (hp_mem p hp).1) fun p hpP hp ↦ by
      simp [hz_not_mem p (prime_of_mem_coprimePrimesLE hpP) hp]).symm.trans hprod

private lemma log_le_three_mul_rpow_one_third {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 3 * t ^ (1 / 3 : ℝ) := by
  set u := t ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu3 : u ^ (3 : ℕ) = t := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [← hu3, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma convW_partial_bounds (W : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, |convW W m| ≤ convMomentConst) ∧
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, |convW W m| * Real.log (m : ℝ) ≤ 3 * convMomentConst) ∧
    |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, convW W m - 1) * Real.log x| ≤ 3 * convMomentConst := by
  set P := ⌊x⌋₊
  set S := (cubeFreeExps W P).image evalPrimeExps
  have hS_sum : ∑ m ∈ S, convW W m = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ evalPrimeExps_injective W P h)]
    exact sum_cubeFreeExps_convW W P
  have hS_mom : ∑ m ∈ S, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) ≤ convMomentConst := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ evalPrimeExps_injective W P h)]
    exact sum_cubeFreeExps_abs_convW_mul_rpow_le W P
  have hS_pos : ∀ m ∈ S, 1 ≤ m := by
    rintro m hm; rcases Finset.mem_image.mp hm with ⟨e, _, rfl⟩; exact evalPrimeExps_pos e
  set Sle := S.filter (· ≤ P)
  set Sgt := S.filter (fun m ↦ ¬ m ≤ P)
  have hSle_sub : Sle ⊆ Finset.Icc 1 P := fun m hm ↦
    Finset.mem_Icc.mpr ⟨hS_pos m (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hIcc_eq_Sle : ∑ m ∈ Finset.Icc 1 P, convW W m = ∑ m ∈ Sle, convW W m := by
    symm; refine Finset.sum_subset hSle_sub fun m hm hmnot ↦ ?_
    by_contra hne; rcases Finset.mem_Icc.mp hm with ⟨hm1, hmP⟩
    exact hmnot (Finset.mem_filter.mpr
      ⟨mem_image_cubeFreeExps_of_convW_ne_zero hm1 hmP hne, hmP⟩)
  have hIcc_mom :
      ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) ≤ convMomentConst := by
    have heq : ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) =
        ∑ m ∈ Sle, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) := by
      symm; refine Finset.sum_subset hSle_sub fun m hm hmnot ↦ ?_
      by_cases hne : convW W m = 0
      · simp [hne]
      · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmP⟩
        exact absurd (Finset.mem_filter.mpr
          ⟨mem_image_cubeFreeExps_of_convW_ne_zero hm1 hmP hne, hmP⟩) hmnot
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      fun _ _ _ ↦ by positivity).trans hS_mom
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hIcc_mom
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hm1 (by norm_num))
  · calc ∑ m ∈ Finset.Icc 1 P, |convW W m| * Real.log (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 P, 3 * (|convW W m| * (m : ℝ) ^ (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
          have hlog := mul_le_mul_of_nonneg_left (log_le_three_mul_rpow_one_third hm_pos)
            (abs_nonneg (convW W m))
          linarith
      _ = 3 * ∑ m ∈ Finset.Icc 1 P, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * convMomentConst := mul_le_mul_of_nonneg_left hIcc_mom (by norm_num)
  · have hsplit : ∑ m ∈ Sle, convW W m + ∑ m ∈ Sgt, convW W m = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hS_sum]
    have hdiff : ∑ m ∈ Finset.Icc 1 P, convW W m - 1 = - ∑ m ∈ Sgt, convW W m := by
      rw [hIcc_eq_Sle]; linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [hdiff, neg_mul, abs_neg, abs_mul, abs_of_nonneg hlogx_nn]
    calc |∑ m ∈ Sgt, convW W m| * Real.log x
        ≤ (∑ m ∈ Sgt, |convW W m|) * Real.log x :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hlogx_nn
      _ = ∑ m ∈ Sgt, |convW W m| * Real.log x := Finset.sum_mul _ _ _
      _ ≤ ∑ m ∈ Sgt, 3 * (|convW W m| * (m : ℝ) ^ (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hnotP : ¬ m ≤ P := (Finset.mem_filter.mp hm).2
          have hxm : x < (m : ℝ) := by
            by_contra hle; push Not at hle
            exact hnotP ((Nat.le_floor_iff (by linarith)).mpr hle)
          have hlog_le : Real.log x ≤ 3 * (m : ℝ) ^ (1 / 3 : ℝ) :=
            (Real.log_le_log (by linarith) hxm.le).trans
              (log_le_three_mul_rpow_one_third (by linarith))
          have hmul := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg (convW W m))
          linarith
      _ = 3 * ∑ m ∈ Sgt, |convW W m| * (m : ℝ) ^ (1 / 3 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * convMomentConst := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
            fun _ _ _ ↦ by positivity).trans hS_mom) (by norm_num)

private lemma log_succ_le_harmonic {M : ℕ} :
    Real.log ((M : ℝ) + 1) ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hq : (((M + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) + 1) = 1 + ((M + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hm1.ne']
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (((M + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) + 1))
    rw [Real.log_div (by positivity) hm1.ne', hq] at hlog
    linarith

private lemma harmonic_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ ≤ Real.log (M : ℝ) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := ((1 + k : ℕ) : ℝ)
    set b : ℝ := ((1 + k + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
    have hsub : a / b - 1 = -b⁻¹ := by field_simp [hb.ne']; linarith
    rw [Real.log_div ha.ne' hb.ne', hsub] at hlog
    have hcast : ((1 + (k + 1) : ℕ) : ℝ) = b := by dsimp [b]; push_cast; ring
    rw [hcast]
    linarith [ih (by omega)]

private lemma abs_harmonic_floor_div_sub_log_le {d : ℕ} {y : ℝ} (hd : 1 ≤ d) (hy : 1 ≤ y) :
    |(∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y| ≤ 1 + Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  by_cases hdy : (d : ℝ) ≤ y
  · set M := ⌊y⌋₊ / d
    have hM1 : 1 ≤ M := Nat.div_pos ((Nat.le_floor_iff (by linarith)).mpr hdy) hd
    have hMy : (M : ℝ) ≤ y / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ d : (M : ℝ) * d ≤ ⌊y⌋₊).trans
        (Nat.floor_le (by linarith))
    have hyM1 : y / (d : ℝ) ≤ (M : ℝ) + 1 := by
      rw [div_le_iff₀ hd_pos]
      have hdiv_lt : ⌊y⌋₊ + 1 ≤ (M + 1) * d := by
        have hmod : d * M + ⌊y⌋₊ % d = ⌊y⌋₊ := Nat.div_add_mod ⌊y⌋₊ d
        have hrem : ⌊y⌋₊ % d < d := Nat.mod_lt ⌊y⌋₊ hd
        nlinarith
      exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hdiv_lt)
    have hlow : Real.log (y / (d : ℝ)) ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ :=
      (Real.log_le_log (_root_.div_pos (by linarith) hd_pos) hyM1).trans log_succ_le_harmonic
    have hhigh : ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ ≤ Real.log (y / (d : ℝ)) + 1 := by
      linarith [harmonic_le_log_add_one hM1, Real.log_le_log (Nat.cast_pos.mpr hM1) hMy]
    rw [Real.log_div (by linarith) hd_pos.ne'] at hlow hhigh
    rw [abs_le]; constructor <;> linarith
  · push Not at hdy
    have hfl_lt : ⌊y⌋₊ < d := by
      by_contra hge; push Not at hge
      linarith [(by exact_mod_cast hge : (d : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))]
    rw [Nat.div_eq_of_lt hfl_lt]
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (Real.log_nonneg hy)]
    linarith [Real.log_le_log (by linarith) hdy.le]

private noncomputable def coprimeHarmonic (W : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (·.Coprime W), (n : ℝ)⁻¹

private lemma sum_divisors_moebius_div_eq_totient_div {W : ℕ} (hW : 1 ≤ W) :
    ∑ d ∈ W.divisors, (μ d : ℝ) / (d : ℝ) = (W.totient : ℝ) / (W : ℝ) := by
  have hW0 : W ≠ 0 := by omega
  let invId : ArithmeticFunction ℝ := ⟨fun d ↦ (d : ℝ)⁻¹, by simp⟩
  have hmult : invId.IsMultiplicative :=
    ⟨by simp [invId], fun {_ _} _ ↦ by simp [invId, Nat.cast_mul, mul_comm]⟩
  have hsub := hmult.prodPrimeFactors_one_sub invId hW0
  have htotR : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congr_arg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors W)
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using this
  have hdiv : (W.totient : ℝ) / (W : ℝ) = ∏ p ∈ W.primeFactors, (1 - invId p) := by
    rw [htotR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hW0)]
    rfl
  rw [hdiv, hsub]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [invId, div_eq_mul_inv]

private lemma coprimeHarmonic_eq_sum_divisors {W : ℕ} (hW : 1 ≤ W) (y : ℝ) :
    coprimeHarmonic W y =
      ∑ d ∈ W.divisors, ((μ d : ℝ) / (d : ℝ)) * ∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹ := by
  have hW0 : W ≠ 0 := by omega
  unfold coprimeHarmonic
  rw [Finset.sum_filter]
  have hind : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (if n.Coprime W then (n : ℝ)⁻¹ else 0) =
        ∑ d ∈ W.divisors, if d ∣ n then (μ d : ℝ) * (n : ℝ)⁻¹ else 0 := by
    intro n _
    have hgcd0 : Nat.gcd n W ≠ 0 := Nat.gcd_ne_zero_right hW0
    have hmz : ∑ d ∈ (Nat.gcd n W).divisors, (μ d : ℝ) = if n.Coprime W then 1 else 0 := by
      have h1 : (∑ d ∈ (Nat.gcd n W).divisors, (μ d : ℝ)) =
          ((μ * ζ : ArithmeticFunction ℝ) (Nat.gcd n W)) := by
        rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
      rw [h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    have hflt : (Nat.gcd n W).divisors = W.divisors.filter (· ∣ n) := by
      ext d; simp [Nat.mem_divisors, hW0, hgcd0, Nat.dvd_gcd_iff]; tauto
    calc (if n.Coprime W then (n : ℝ)⁻¹ else 0)
        = (if n.Coprime W then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by split_ifs <;> ring
      _ = (∑ d ∈ W.divisors.filter (· ∣ n), (μ d : ℝ)) * (n : ℝ)⁻¹ := by rw [← hflt, hmz]
      _ = ∑ d ∈ W.divisors, if d ∣ n then (μ d : ℝ) * (n : ℝ)⁻¹ else 0 := by
          rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_congr rfl hind, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  have himg : (Finset.Icc 1 ⌊y⌋₊).filter (d ∣ ·) = (Finset.Icc 1 (⌊y⌋₊ / d)).image (d * ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hny⟩, ⟨l, rfl⟩⟩
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun hl0 ↦ by simp [hl0] at hn1
      exact ⟨l, ⟨hl1, (Nat.le_div_iff_mul_le hd_pos).mpr (mul_comm d l ▸ hny)⟩, rfl⟩
    · rintro ⟨l, ⟨hl1, hly⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd_pos hl1, mul_comm d l ▸ (Nat.le_div_iff_mul_le hd_pos).mp hly⟩,
        dvd_mul_right d l⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd_pos.ne' h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_mul, mul_inv, div_eq_mul_inv]; ring

private lemma abs_coprimeHarmonic_sub_log_le {W : ℕ} (hW : 1 ≤ W) {y : ℝ} (hy : 1 ≤ y) :
    |coprimeHarmonic W y - (W.totient : ℝ) / (W : ℝ) * Real.log y| ≤
      (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ)) := by
  have heq : coprimeHarmonic W y - (W.totient : ℝ) / (W : ℝ) * Real.log y =
      ∑ d ∈ W.divisors, ((μ d : ℝ) / (d : ℝ)) *
        ((∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y) := by
    rw [coprimeHarmonic_eq_sum_divisors hW y, ← sum_divisors_moebius_div_eq_totient_div hW,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ W.divisors, |((μ d : ℝ) / (d : ℝ)) *
          ((∑ l ∈ Finset.Icc 1 (⌊y⌋₊ / d), (l : ℝ)⁻¹) - Real.log y)|
      ≤ ∑ _d ∈ W.divisors, (1 + Real.log (W : ℝ)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ W := Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)
        have hmu_le : |(μ d : ℝ) / (d : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d)]
          have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (div_le_one (by positivity)).mpr (h1.trans (by exact_mod_cast hd_pos))
        have hharm := abs_harmonic_floor_div_sub_log_le hd_pos hy
        have hlog_le : Real.log (d : ℝ) ≤ Real.log (W : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast hd_le)
        rw [abs_mul]
        exact (mul_le_mul hmu_le (hharm.trans (by linarith)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    _ = (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hm, Nat.le_floor_iff hx, Nat.cast_mul, ← le_div_iff₀ hm_pos]
    exact Nat.floor_le (div_nonneg hx hm_pos.le)
  · rw [Nat.le_floor_iff (div_nonneg hx hm_pos.le), le_div_iff₀ hm_pos, ← Nat.cast_mul]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ m : ((⌊x⌋₊ / m * m : ℕ) : ℝ) ≤ ⌊x⌋₊).trans
      (Nat.floor_le hx)

private lemma sqfreeTotientSum_eq_sum_convW_mul_coprimeHarmonic (W : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    sqfreeTotientSum W x =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, convW W m * coprimeHarmonic W (x / (m : ℝ)) := by
  set N := ⌊x⌋₊
  have hfW_sum : sqfreeTotientSum W x = ∑ u ∈ Finset.Icc 1 N, fW W u := by
    rw [sqfreeTotientSum_def, sqfreeCoprimeFinset_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u hu ↦ by
      simp only [fW, ArithmeticFunction.coe_mk, (Finset.mem_Icc.mp hu).1, true_and]
  rw [hfW_sum, ← convW_mul_gW W]
  have hconv : ∑ u ∈ Finset.Icc 1 N, (convW W * gW W) u =
      ∑ u ∈ Finset.Icc 1 N, ∑ m ∈ u.divisors, convW W m * gW W (u / m) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal fun a b ↦ convW W a * gW W b]
  rw [hconv]
  have hswap : (∑ u ∈ Finset.Icc 1 N, ∑ m ∈ u.divisors, convW W m * gW W (u / m)) =
      ∑ m ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / m), convW W m * gW W q := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ⟨u, m⟩ ↦ ⟨m, u / m⟩) (fun ⟨m, q⟩ ↦ ⟨m * q, m⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, m⟩ hum
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hum ⊢
      rcases hum with ⟨⟨hu1, huN⟩, hm_dvd, hu0⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hu0 (by simpa [h0] using hm_dvd)
      exact ⟨⟨hm1, (Nat.le_of_dvd hu1 hm_dvd).trans huN⟩,
        Nat.div_pos (Nat.le_of_dvd hu1 hm_dvd) hm1, Nat.div_le_div_right huN⟩
    · rintro ⟨m, q⟩ hmq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmq ⊢
      rcases hmq with ⟨⟨hm1, _⟩, hq1, hqN⟩
      exact ⟨⟨Nat.mul_pos hm1 hq1, mul_comm m q ▸ (Nat.le_div_iff_mul_le hm1).mp hqN⟩,
        dvd_mul_right m q, (Nat.mul_pos hm1 hq1).ne'⟩
    · rintro ⟨u, m⟩ hum
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hum
      exact Sigma.ext (Nat.mul_div_cancel' hum.2.1) HEq.rfl
    · rintro ⟨m, q⟩ hmq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hmq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hmq.1.1))
    · rintro ⟨_, _⟩ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  unfold coprimeHarmonic
  rw [floor_div_natCast_eq hx (Finset.mem_Icc.mp hm).1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun q hq ↦ by simp [gW, (Finset.mem_Icc.mp hq).1]

/-- For every modulus $W \ge 1$, the squarefree coprime reciprocal totient sum satisfies
`sqfreeTotientSum W x = (φ(W) / W) * log x + O_W(1)` uniformly for all $x \ge 1$. -/
theorem exists_abs_sqfreeTotientSum_sub_log_le {W : ℕ} (hW : 1 ≤ W) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K := by
  let MW : ℝ := (W.divisors.card : ℝ) * (1 + Real.log (W : ℝ))
  have hMW_nn : 0 ≤ MW := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (Real.log_natCast_nonneg W))
  refine ⟨convMomentConst * MW + 6 * convMomentConst + 1,
    by positivity [convMomentConst_pos, hMW_nn], fun x hx ↦ ?_⟩
  set N := ⌊x⌋₊
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_nn : 0 ≤ cW := by positivity
  have hcW_le : cW ≤ 1 := by
    dsimp [cW]; rw [div_le_one (Nat.cast_pos.mpr hW)]; exact_mod_cast Nat.totient_le W
  obtain ⟨h_sum_abs, h_sum_log, h_tail⟩ := convW_partial_bounds W hx
  rw [sqfreeTotientSum_eq_sum_convW_mul_coprimeHarmonic W (by linarith)]
  have hdecomp : (∑ m ∈ Finset.Icc 1 N, convW W m * coprimeHarmonic W (x / (m : ℝ))) -
        cW * Real.log x =
      (∑ m ∈ Finset.Icc 1 N, convW W m * (coprimeHarmonic W (x / (m : ℝ)) -
        cW * Real.log (x / (m : ℝ)))) -
      cW * (∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)) +
      cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x) := by
    have hlog_eq : ∀ m ∈ Finset.Icc 1 N,
        convW W m * (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ))) =
          convW W m * coprimeHarmonic W (x / (m : ℝ)) - cW * (convW W m * Real.log x) +
            cW * (convW W m * Real.log (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      rw [Real.log_div (by linarith) hm_pos.ne']; ring
    rw [Finset.sum_congr rfl hlog_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hdecomp]
  have hp1 : |∑ m ∈ Finset.Icc 1 N, convW W m *
        (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))| ≤
      convMomentConst * MW := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 N, |convW W m *
          (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 N, |convW W m| * MW := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hmx : (m : ℝ) ≤ x :=
            (by exact_mod_cast hmN : (m : ℝ) ≤ N).trans (Nat.floor_le (by linarith))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_coprimeHarmonic_sub_log_le hW ((one_le_div hm_pos).mpr hmx)) (abs_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 N, |convW W m|) * MW := (Finset.sum_mul _ _ _).symm
      _ ≤ convMomentConst * MW := mul_le_mul_of_nonneg_right h_sum_abs hMW_nn
  have hp2 : |cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)| ≤ 3 * convMomentConst := by
    rw [abs_mul, abs_of_nonneg hcW_nn]
    have h_in : |∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ)| ≤ 3 * convMomentConst :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg m)]).trans h_sum_log
    nlinarith [abs_nonneg (∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))]
  have hp3 : |cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x)| ≤
      3 * convMomentConst := by
    rw [abs_mul, abs_of_nonneg hcW_nn]
    nlinarith [abs_nonneg ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x)]
  have htri1 := abs_add_le
    ((∑ m ∈ Finset.Icc 1 N, convW W m *
        (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ)))) -
      cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))
    (cW * ((∑ m ∈ Finset.Icc 1 N, convW W m - 1) * Real.log x))
  have htri2 := abs_sub
    (∑ m ∈ Finset.Icc 1 N, convW W m *
      (coprimeHarmonic W (x / (m : ℝ)) - cW * Real.log (x / (m : ℝ))))
    (cW * ∑ m ∈ Finset.Icc 1 N, convW W m * Real.log (m : ℝ))
  linarith

end LogarithmicAsymptotic

/-! ### 3. Shifted totient `totientShiftTwo` and LCM diagonalization identities -/

/-- Shifted prime-factor totient $\varphi_2(u) = \prod_{p \mid u} (p - 2)$. -/
def totientShiftTwo (u : ℕ) : ℕ :=
  ∏ p ∈ u.primeFactors, (p - 2)

/-- Definitional unfolding of `Nat.totientShiftTwo`. -/
theorem totientShiftTwo_def (u : ℕ) :
    totientShiftTwo u = ∏ p ∈ u.primeFactors, (p - 2) := by
  rfl

/-- At $u = 1$, `Nat.totientShiftTwo 1 = 1`. -/
@[simp, grind =]
theorem totientShiftTwo_one : totientShiftTwo 1 = 1 := by
  simp [totientShiftTwo_def]

/-- For any prime $p$, `Nat.totientShiftTwo p = p - 2`. -/
theorem totientShiftTwo_prime {p : ℕ} (hp : p.Prime) : totientShiftTwo p = p - 2 := by
  rw [totientShiftTwo_def, hp.primeFactors, Finset.prod_singleton]

/-- Multiplicativity of `Nat.totientShiftTwo` on coprime natural numbers. -/
theorem totientShiftTwo_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    totientShiftTwo (a * b) = totientShiftTwo a * totientShiftTwo b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [(Nat.coprime_zero_left b).mp hab]; simp [totientShiftTwo_def]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [(Nat.coprime_zero_right a).mp hab]; simp [totientShiftTwo_def]
  rw [totientShiftTwo_def, totientShiftTwo_def, totientShiftTwo_def, hab.primeFactors_mul,
    Finset.prod_union hab.disjoint_primeFactors]

private lemma totient_eq_prod_primeFactors_sub_one_of_squarefree {u : ℕ} (hu : Squarefree u) :
    u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
  have hdiv : u / ∏ p ∈ u.primeFactors, p = 1 := by
    rw [Nat.prod_primeFactors_of_squarefree hu, Nat.div_self (Nat.pos_of_ne_zero hu.ne_zero)]
  rw [Nat.totient_eq_div_primeFactors_mul u, hdiv, one_mul]

private lemma three_le_of_mem_primeFactors_of_coprime_two {u p : ℕ} (hodd : u.Coprime 2)
    (hp : p ∈ u.primeFactors) : 3 ≤ p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ u := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := fun h2 ↦ by
    have : 2 ∣ Nat.gcd u 2 := Nat.dvd_gcd (h2 ▸ hdvd) dvd_rfl
    rw [hodd.gcd_eq_one] at this; omega
  have := hpp.two_le; omega

/-- For every odd squarefree integer $m$, summing `Nat.totientShiftTwo` over the divisors of $m$
recovers Euler's totient $\varphi(m)$. -/
theorem sum_divisors_totientShiftTwo_eq_totient {m : ℕ} (hm : Squarefree m)
    (hodd : m.Coprime 2) :
    ∑ d ∈ m.divisors, totientShiftTwo d = m.totient := by
  let t : ArithmeticFunction ℕ := ⟨fun d ↦ if d = 0 then 0 else totientShiftTwo d, rfl⟩
  have hmult : t.IsMultiplicative := by
    refine ⟨by simp [t], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [t]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [t]
    simp [t, ha0, hb0, mul_ne_zero ha0 hb0, totientShiftTwo_mul_of_coprime hab]
  have hsum : ∑ d ∈ m.divisors, totientShiftTwo d = ∑ d ∈ m.divisors, t d :=
    Finset.sum_congr rfl fun d hd ↦ by simp [t, (Nat.pos_of_mem_divisors hd).ne']
  rw [hsum, ← hmult.prodPrimeFactors_one_add_of_squarefree hm,
    totient_eq_prod_primeFactors_sub_one_of_squarefree hm]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp3 : 3 ≤ p := three_le_of_mem_primeFactors_of_coprime_two hodd hp
  simp only [t, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte, totientShiftTwo_prime hpp]
  omega

/-- Diagonalization of $\mathrm{lcm}(d, e)^{-1}$ as
$(d e)^{-1} \sum_{u \mid \gcd(d, e)} \varphi(u)$ for nonzero $d, e \in \mathbb{N}$. -/
theorem inv_lcm_eq_sum_dvd_gcd {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    ((Nat.lcm d e : ℕ) : ℝ)⁻¹ =
      ((d : ℝ)⁻¹ * (e : ℝ)⁻¹) * ∑ u ∈ (Nat.gcd d e).divisors, (u.totient : ℝ) := by
  have hsum : (∑ u ∈ (Nat.gcd d e).divisors, (u.totient : ℝ)) = ((Nat.gcd d e : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd d e)
  have hmul : ((Nat.gcd d e : ℕ) : ℝ) * ((Nat.lcm d e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hlcm : ((Nat.lcm d e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hd he)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
  rw [hsum]; field_simp; linarith

private lemma totient_gcd_mul_totient_lcm (a b : ℕ) :
    (Nat.gcd a b).totient * (Nat.lcm a b).totient = a.totient * b.totient := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  have hdvd : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  refine Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)) ?_
  calc (Nat.gcd a b).totient * (Nat.lcm a b).totient * Nat.gcd a b
      = (Nat.gcd a b).totient * (Nat.gcd a b * (Nat.lcm a b).totient) := by ring
    _ = (Nat.gcd a b).totient * (a * b).totient := by
        rw [← Nat.totient_mul_of_dvd hdvd, Nat.gcd_mul_lcm]
    _ = a.totient * b.totient * Nat.gcd a b := Nat.totient_gcd_mul_totient_mul a b

/-- Diagonalization of $\varphi(\mathrm{lcm}(d, e))^{-1}$ as
$(\varphi(d) \varphi(e))^{-1} \sum_{u \mid \gcd(d, e)} \varphi_2(u)$ when $d$ is odd and
squarefree and $e \ne 0$. -/
theorem inv_totient_lcm_eq_sum_dvd_gcd {d e : ℕ} (hd : Squarefree d) (hd2 : d.Coprime 2)
    (he : e ≠ 0) :
    ((Nat.lcm d e).totient : ℝ)⁻¹ =
      ((d.totient : ℝ)⁻¹ * (e.totient : ℝ)⁻¹) *
        ∑ u ∈ (Nat.gcd d e).divisors, (totientShiftTwo u : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hgcd_sq : Squarefree (Nat.gcd d e) := hd.squarefree_of_dvd (Nat.gcd_dvd_left d e)
  have hgcd_odd : (Nat.gcd d e).Coprime 2 := hd2.coprime_dvd_left (Nat.gcd_dvd_left d e)
  have hsum : (∑ u ∈ (Nat.gcd d e).divisors, (totientShiftTwo u : ℝ)) =
      ((Nat.gcd d e).totient : ℝ) := by
    exact_mod_cast sum_divisors_totientShiftTwo_eq_totient hgcd_sq hgcd_odd
  have hmul : ((Nat.gcd d e).totient : ℝ) * ((Nat.lcm d e).totient : ℝ) =
      (d.totient : ℝ) * (e.totient : ℝ) := by
    exact_mod_cast totient_gcd_mul_totient_lcm d e
  have hlcmR : ((Nat.lcm d e).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 he))).ne'
  have hdR : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)).ne'
  have heR : (e.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero he)).ne'
  rw [hsum]; field_simp; linarith

/-! ### 4. Comparison inequalities and prime-tail Euler-product bounds -/

/-- Pointwise lower bound $\varphi(u)^{-1} \le \varphi_2(u) u^2 / \varphi(u)^4$ for every odd
squarefree integer $u$. -/
theorem inv_totient_le_totientShiftTwo_mul_sq_div_pow_four {u : ℕ} (hu : Squarefree u)
    (hodd : u.Coprime 2) :
    (u.totient : ℝ)⁻¹ ≤ (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 := by
  have htotR : (0 : ℝ) < u.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hu.ne_zero))
  rw [le_div_iff₀ (_root_.pow_pos htotR 4),
    show (u.totient : ℝ)⁻¹ * (u.totient : ℝ) ^ 4 = (u.totient : ℝ) ^ 3 by
      field_simp [htotR.ne']]
  have hnat : u.totient ^ 3 ≤ totientShiftTwo u * u ^ 2 := by
    have hu_sq : u ^ 2 = (∏ p ∈ u.primeFactors, p) ^ 2 := by
      rw [Nat.prod_primeFactors_of_squarefree hu]
    rw [hu_sq, totient_eq_prod_primeFactors_sub_one_of_squarefree hu, totientShiftTwo_def,
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp3 : 3 ≤ p := three_le_of_mem_primeFactors_of_coprime_two hodd hp
    zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
    have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    nlinarith
  exact_mod_cast hnat

private lemma primeFactors_prod_of_prime {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ ht q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun h ↦ hp_not (h ▸ hq)
    rw [Finset.prod_insert hp_not, hcop.primeFactors_mul, hp.primeFactors, ih hs,
      Finset.singleton_union]

private lemma sum_squarefree_le_prod_one_add {S P : Finset ℕ} {F g : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hS : ∀ u ∈ S, Squarefree u ∧ u.primeFactors ⊆ P ∧ F u = ∏ p ∈ u.primeFactors, g p) :
    ∑ u ∈ S, F u ≤ ∏ p ∈ P, (1 + g p) := by
  have hinj : Set.InjOn (fun t : Finset ℕ ↦ ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ h; dsimp at h
    have ht₁p : ∀ p ∈ t₁, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp ht₁ hp)
    have ht₂p : ∀ p ∈ t₂, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp ht₂ hp)
    rw [← primeFactors_prod_of_prime ht₁p, h, primeFactors_prod_of_prime ht₂p]
  have hsub : S ⊆ P.powerset.image (fun t ↦ ∏ p ∈ t, p) := fun u hu ↦
    Finset.mem_image.mpr ⟨u.primeFactors, Finset.mem_powerset.mpr (hS u hu).2.1,
      Nat.prod_primeFactors_of_squarefree (hS u hu).1⟩
  rw [Finset.sum_congr rfl fun u hu ↦ (hS u hu).2.2, Finset.prod_one_add]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ ?_).trans ?_
  · rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have htP := Finset.mem_powerset.mp ht
    rw [primeFactors_prod_of_prime (fun q hq ↦ hP q (htP hq))]
    exact Finset.prod_nonneg fun p hp ↦ hg p (htP hp)
  · rw [Finset.sum_image hinj]
    exact le_of_eq (Finset.sum_congr rfl fun t ht ↦ by
      rw [primeFactors_prod_of_prime (fun q hq ↦ hP q (Finset.mem_powerset.mp ht hq))])

private lemma sum_squarefree_erase_one_le_prod_one_add_sub_one {S P : Finset ℕ} {F g : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hS : ∀ u ∈ S, Squarefree u ∧ u.primeFactors ⊆ P ∧ F u = ∏ p ∈ u.primeFactors, g p) :
    ∑ u ∈ S.erase 1, F u ≤ (∏ p ∈ P, (1 + g p)) - 1 := by
  have hinj : Set.InjOn (fun t : Finset ℕ ↦ ∏ p ∈ t, p)
      ((P.powerset.erase ∅ : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ h; dsimp at h
    have ht₁p : ∀ p ∈ t₁, p.Prime := fun p hp ↦
      hP p (Finset.mem_powerset.mp (Finset.mem_erase.mp ht₁).2 hp)
    have ht₂p : ∀ p ∈ t₂, p.Prime := fun p hp ↦
      hP p (Finset.mem_powerset.mp (Finset.mem_erase.mp ht₂).2 hp)
    rw [← primeFactors_prod_of_prime ht₁p, h, primeFactors_prod_of_prime ht₂p]
  have hsub : S.erase 1 ⊆ (P.powerset.erase ∅).image (fun t ↦ ∏ p ∈ t, p) := by
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hu1, huS⟩
    rcases hS u huS with ⟨hsq, hpf, _⟩
    have hne : u.primeFactors ≠ ∅ := fun hemp ↦ hu1 (by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, hemp, Finset.prod_empty])
    exact Finset.mem_image.mpr ⟨u.primeFactors,
      Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hpf⟩,
      Nat.prod_primeFactors_of_squarefree hsq⟩
  rw [Finset.sum_congr rfl fun u hu ↦ (hS u (Finset.mem_erase.mp hu).2).2.2, Finset.prod_one_add]
  have h1 : (∑ t ∈ P.powerset, ∏ p ∈ t, g p) - 1 = ∑ t ∈ P.powerset.erase ∅, ∏ p ∈ t, g p := by
    have := Finset.add_sum_erase P.powerset (fun t ↦ ∏ p ∈ t, g p) (Finset.empty_mem_powerset P)
    simp only [Finset.prod_empty] at this; linarith
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ ?_).trans ?_
  · rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have htP := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
    rw [primeFactors_prod_of_prime (fun q hq ↦ hP q (htP hq))]
    exact Finset.prod_nonneg fun p hp ↦ hg p (htP hp)
  · rw [Finset.sum_image hinj]
    exact le_of_eq (Finset.sum_congr rfl fun t ht ↦ by
      have htP := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
      rw [primeFactors_prod_of_prime (fun q hq ↦ hP q (htP hq))])

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∏ i ∈ s, (1 + g i) ≤ Real.exp (∑ i ∈ s, g i) := by
  calc ∏ i ∈ s, (1 + g i)
      ≤ ∏ i ∈ s, Real.exp (g i) := Finset.prod_le_prod₀
        (fun i hi ↦ add_nonneg zero_le_one (hg i hi))
        (fun i _ ↦ by linarith [Real.add_one_le_exp (g i)])
    _ = Real.exp (∑ i ∈ s, g i) := (Real.exp_sum s g).symm

private lemma sum_Icc_succ_inv_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc (M + 1) N, 1 / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hsub : Finset.Icc (M + 1) N ⊆
      (Finset.range (N - M)).map ⟨(· + (M + 1)), add_left_injective (M + 1)⟩ := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact Finset.mem_map.mpr ⟨k - (M + 1), Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_map _ _ (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2))
  have h2 : ∑ j ∈ Finset.range (N - M), 1 / (((j + (M + 1) : ℕ) : ℝ) ^ 2) ≤
      1 / (((0 + M : ℕ) : ℝ)) - 1 / (((N - M + M : ℕ) : ℝ)) := by
    rw [← Finset.sum_range_sub' (fun j ↦ 1 / (((j + M : ℕ) : ℝ))) (N - M)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a : ℝ := ((j + M : ℕ) : ℝ)
    set b : ℝ := ((j + (M + 1) : ℕ) : ℝ)
    have ha : 0 < a := Nat.cast_pos.mpr (by omega)
    have hb : 0 < b := Nat.cast_pos.mpr (by omega)
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hj_eq : ((j + 1 + M : ℕ) : ℝ) = b := by dsimp [b]; push_cast; ring
    rw [hj_eq, show 1 / a - 1 / b = 1 / (a * b) by field_simp [ha.ne', hb.ne']; linarith,
      div_le_div_iff₀ (_root_.pow_pos hb 2) (mul_pos ha hb)]
    nlinarith
  simp only [zero_add] at h2
  linarith [h1.trans h2, (by positivity : (0 : ℝ) ≤ 1 / (((N - M + M : ℕ) : ℝ)))]

private lemma sum_primes_Icc_inv_sub_one_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ (Finset.Icc (M + 2) N).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 / (M : ℝ) := by
  set P := (Finset.Icc (M + 2) N).filter Nat.Prime
  let sh : ℕ → ℕ := fun p ↦ p - 1
  have hinj : Set.InjOn sh (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ h; dsimp [sh] at h
    have h1 : M + 2 ≤ p₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
    have h2 : M + 2 ≤ p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).1
    omega
  have himg : P.image sh ⊆ Finset.Icc (M + 1) N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hpM, hpN⟩
    exact Finset.mem_Icc.mpr ⟨by dsimp [sh]; omega, by dsimp [sh]; omega⟩
  calc ∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2
      = ∑ k ∈ P.image sh, 1 / (k : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sh]; ring
    _ ≤ ∑ k ∈ Finset.Icc (M + 1) N, 1 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
    _ ≤ 1 / (M : ℝ) := sum_Icc_succ_inv_sq_le hM

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.one_le_exp ht0]

/-- For any even modulus $W$, the second moment $\sum_{s \in \mathrm{sqfreeCoprimeFinset}\,W\,N}
\varphi(s)^{-2}$ is at most $3$. -/
theorem sum_sqfreeCoprimeFinset_inv_totient_sq_le {W N : ℕ} (h2W : 2 ∣ W) :
    (∑ s ∈ sqfreeCoprimeFinset W N, ((s.totient : ℝ)⁻¹) ^ 2) ≤ 3 := by
  set P := (Finset.Icc 3 N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hle_prod : (∑ s ∈ sqfreeCoprimeFinset W N, ((s.totient : ℝ)⁻¹) ^ 2) ≤
      ∏ p ∈ P, (1 + (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) := by
    refine sum_squarefree_le_prod_one_add hP (fun _ _ ↦ by positivity) fun s hs ↦ ?_
    rw [mem_sqfreeCoprimeFinset_iff] at hs
    rcases hs with ⟨hs1, hsN, hsq, hcop⟩
    refine ⟨hsq, fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨three_le_of_mem_primeFactors_of_coprime_two (hcop.coprime_dvd_right h2W) hp,
        (Nat.le_of_dvd hs1 (Nat.dvd_of_mem_primeFactors hp)).trans hsN⟩,
      Nat.prime_of_mem_primeFactors hp⟩, ?_⟩
    rw [totient_eq_prod_primeFactors_sub_one_of_squarefree hsq, Nat.cast_prod,
      ← Finset.prod_inv_distrib, Finset.prod_pow]
  have hsum_le : ∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 := by
    simpa [P] using sum_primes_Icc_inv_sub_one_sq_le (M := 1) (N := N) le_rfl
  calc (∑ s ∈ sqfreeCoprimeFinset W N, ((s.totient : ℝ)⁻¹) ^ 2)
      ≤ Real.exp (∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
        hle_prod.trans (prod_one_add_le_exp_sum P fun _ _ ↦ by positivity)
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum_le
    _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)

/-- For any even modulus $W$, the shifted-totient sum over `Nat.sqfreeCoprimeFinset W N` satisfies
$\sum_u \varphi_2(u) u^2 / \varphi(u)^4 \le 4 \, \mathrm{sqfreeTotientSum}\,W\,N$. -/
theorem sum_sqfreeCoprimeFinset_totientShiftTwo_le {W N : ℕ} (h2W : 2 ∣ W) :
    (∑ u ∈ sqfreeCoprimeFinset W N,
      (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4) ≤
      4 * sqfreeTotientSum W (N : ℝ) := by
  have hpt : ∀ u ∈ sqfreeCoprimeFinset W N,
      (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 ≤
        ∑ b ∈ u.divisors, (((u / b).totient : ℝ)⁻¹ * ((b.totient : ℝ)⁻¹) ^ 2) := by
    intro u hu
    rw [mem_sqfreeCoprimeFinset_iff] at hu
    rcases hu with ⟨_, _, hsq, hcop⟩
    have hodd : u.Coprime 2 := hcop.coprime_dvd_right h2W
    have hprod_le : (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4 ≤
        (u.totient : ℝ)⁻¹ * ∏ p ∈ u.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) := by
      have hu_eq : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        rw [Nat.cast_prod]
      rw [hu_eq, totientShiftTwo_def, totient_eq_prod_primeFactors_sub_one_of_squarefree hsq,
        Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hp3 : 3 ≤ p := three_le_of_mem_primeFactors_of_coprime_two hodd hp
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpoly : ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤
          ((p - 1 : ℕ) : ℝ) ^ 3 + ((p - 1 : ℕ) : ℝ) ^ 2 := by
        have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; nlinarith
      rw [show ((p - 1 : ℕ) : ℝ)⁻¹ * (1 + ((p - 1 : ℕ) : ℝ)⁻¹) =
          (((p - 1 : ℕ) : ℝ) ^ 3 + ((p - 1 : ℕ) : ℝ) ^ 2) / ((p - 1 : ℕ) : ℝ) ^ 4 by
        field_simp [hp1_pos.ne']]
      exact div_le_div_of_nonneg_right hpoly (by positivity)
    let invTot : ArithmeticFunction ℝ :=
      ⟨fun b ↦ if b = 0 then 0 else (b.totient : ℝ)⁻¹, rfl⟩
    have hmult : invTot.IsMultiplicative := by
      refine ⟨by simp [invTot], fun {a b} hab ↦ ?_⟩
      rcases eq_or_ne a 0 with rfl | ha0; · simp [invTot]
      rcases eq_or_ne b 0 with rfl | hb0; · simp [invTot]
      simp [invTot, ha0, hb0, mul_ne_zero ha0 hb0, Nat.totient_mul hab, Nat.cast_mul, mul_comm]
    have hexp : ∏ p ∈ u.primeFactors, (1 + ((p - 1 : ℕ) : ℝ)⁻¹) =
        ∑ b ∈ u.divisors, (b.totient : ℝ)⁻¹ := by
      have hp_eq : ∀ p ∈ u.primeFactors, (1 : ℝ) + ((p - 1 : ℕ) : ℝ)⁻¹ = 1 + invTot p := by
        intro p hp; have hpp := Nat.prime_of_mem_primeFactors hp
        simp [invTot, hpp.ne_zero, totient_prime hpp]
      rw [Finset.prod_congr rfl hp_eq, hmult.prodPrimeFactors_one_add_of_squarefree hsq]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [invTot, (Nat.pos_of_mem_divisors hb).ne']
    refine hprod_le.trans_eq ?_
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hdvd : b ∣ u := Nat.dvd_of_mem_divisors hb
    have hmul_ab : u / b * b = u := Nat.div_mul_cancel hdvd
    have hcop_ab : (u / b).Coprime b := (Nat.squarefree_mul_iff.mp (hmul_ab.symm ▸ hsq)).1
    have htot_u : u.totient = (u / b).totient * b.totient := by
      conv_lhs => rw [← hmul_ab]
      exact Nat.totient_mul hcop_ab
    rw [htot_u, Nat.cast_mul, mul_inv]; ring
  set S := sqfreeCoprimeFinset W N
  have hsigma :
      (∑ u ∈ S, ∑ b ∈ u.divisors, (((u / b).totient : ℝ)⁻¹ * ((b.totient : ℝ)⁻¹) ^ 2)) ≤
      (∑ a ∈ S, (a.totient : ℝ)⁻¹) * ∑ b ∈ S, ((b.totient : ℝ)⁻¹) ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
    let ψ : (u : ℕ) × ℕ → ℕ × ℕ := fun x ↦ (x.1 / x.2, x.2)
    have hinj : Set.InjOn ψ ((S.sigma Nat.divisors : Finset ((u : ℕ) × ℕ)) : Set _) := by
      rintro ⟨u₁, b₁⟩ h₁ ⟨u₂, b₂⟩ h₂ h
      simp only [ψ, Prod.mk.injEq] at h; rcases h with ⟨hdiv, rfl⟩
      have hd₁ : b₁ ∣ u₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₁).2
      have hd₂ : b₁ ∣ u₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₂).2
      exact Sigma.ext (by rw [← Nat.div_mul_cancel hd₁, hdiv, Nat.div_mul_cancel hd₂]) HEq.rfl
    have hsub : (S.sigma Nat.divisors).image ψ ⊆ S ×ˢ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨u, b⟩, hub, rfl⟩
      rcases Finset.mem_sigma.mp hub with ⟨huS, hb_div⟩
      rw [mem_sqfreeCoprimeFinset_iff] at huS
      rcases huS with ⟨hu1, huN, hsq, hcop⟩
      have hdvd : b ∣ u := Nat.dvd_of_mem_divisors hb_div
      have hmul_ab : u / b * b = u := Nat.div_mul_cancel hdvd
      have hb1 : 1 ≤ b := Nat.pos_of_mem_divisors hb_div
      have ha1 : 1 ≤ u / b := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hb1
      have hcopW := Nat.coprime_mul_iff_left.mp (hmul_ab.symm ▸ hcop)
      have hsq_ab := Nat.squarefree_mul_iff.mp (hmul_ab.symm ▸ hsq)
      exact Finset.mem_product.mpr
        ⟨mem_sqfreeCoprimeFinset_iff.mpr ⟨ha1, (Nat.div_le_self u b).trans huN,
            hsq_ab.2.1, hcopW.1⟩,
          mem_sqfreeCoprimeFinset_iff.mpr ⟨hb1, (Nat.le_of_dvd hu1 hdvd).trans huN,
            hsq_ab.2.2, hcopW.2⟩⟩
    calc ∑ x ∈ S.sigma Nat.divisors, (((x.1 / x.2).totient : ℝ)⁻¹ * ((x.2.totient : ℝ)⁻¹) ^ 2)
        = ∑ p ∈ (S.sigma Nat.divisors).image ψ,
            ((p.1.totient : ℝ)⁻¹ * ((p.2.totient : ℝ)⁻¹) ^ 2) :=
          (Finset.sum_image
            (f := fun p : ℕ × ℕ ↦ (p.1.totient : ℝ)⁻¹ * ((p.2.totient : ℝ)⁻¹) ^ 2) hinj).symm
      _ ≤ ∑ p ∈ S ×ˢ S, ((p.1.totient : ℝ)⁻¹ * ((p.2.totient : ℝ)⁻¹) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hS_eq : ∑ a ∈ S, (a.totient : ℝ)⁻¹ = sqfreeTotientSum W (N : ℝ) := by
    rw [sqfreeTotientSum_def, Nat.floor_natCast]
  have hS_nn : 0 ≤ sqfreeTotientSum W (N : ℝ) := sqfreeTotientSum_nonneg W (N : ℝ)
  have hsq_le := sum_sqfreeCoprimeFinset_inv_totient_sq_le (N := N) h2W
  calc ∑ u ∈ S, (totientShiftTwo u : ℝ) * (u : ℝ) ^ 2 / (u.totient : ℝ) ^ 4
      ≤ ∑ u ∈ S, ∑ b ∈ u.divisors, (((u / b).totient : ℝ)⁻¹ * ((b.totient : ℝ)⁻¹) ^ 2) :=
        Finset.sum_le_sum hpt
    _ ≤ sqfreeTotientSum W (N : ℝ) * ∑ b ∈ S, ((b.totient : ℝ)⁻¹) ^ 2 := by
        simpa [hS_eq] using hsigma
    _ ≤ sqfreeTotientSum W (N : ℝ) * 3 := mul_le_mul_of_nonneg_left hsq_le hS_nn
    _ ≤ 4 * sqfreeTotientSum W (N : ℝ) := by linarith

private lemma mem_tail_primes_of_primeFactors {B₀ W N s p : ℕ}
    (hW_primes : ∀ q : ℕ, q.Prime → q ≤ B₀ → q ∣ W)
    (hs1 : 1 ≤ s) (hsN : s ≤ N) (hcop : s.Coprime W) (hp : p ∈ s.primeFactors) :
    p ∈ (Finset.Icc (B₀ + 1) N).filter Nat.Prime := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
  have hp_gt : B₀ < p := by
    by_contra hle; push Not at hle
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (hW_primes p hpp hle))
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hs1 hdvd).trans hsN⟩, hpp⟩

private lemma sum_tail_primes_inv_sub_one_sq_le {B₀ N : ℕ} (hB₀ : 3 ≤ B₀) :
    ∑ p ∈ (Finset.Icc (B₀ + 1) N).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤
      1 / ((B₀ : ℝ) - 1) := by
  have heq : B₀ + 1 = (B₀ - 1) + 2 := by omega
  rw [heq]
  calc ∑ p ∈ (Finset.Icc ((B₀ - 1) + 2) N).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2
      ≤ 1 / (((B₀ - 1 : ℕ) : ℝ)) := sum_primes_Icc_inv_sub_one_sq_le (by omega)
    _ = 1 / ((B₀ : ℝ) - 1) := by rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- When every prime $p \le B_0$ ($B_0 \ge 3$) divides $W$, summing $\varphi(s)^{-2}$ over
nontrivial squarefree $W$-coprime integers $s \in [2, N]$ is at most $2 / (B_0 - 1)$. -/
theorem sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le {B₀ W N : ℕ} (hB₀ : 3 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, ((s.totient : ℝ)⁻¹) ^ 2) ≤
      2 / ((B₀ : ℝ) - 1) := by
  set P := (Finset.Icc (B₀ + 1) N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hle_prod : (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, ((s.totient : ℝ)⁻¹) ^ 2) ≤
      (∏ p ∈ P, (1 + (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2)) - 1 := by
    refine sum_squarefree_erase_one_le_prod_one_add_sub_one hP (fun _ _ ↦ by positivity)
      fun s hs ↦ ?_
    rw [mem_sqfreeCoprimeFinset_iff] at hs
    rcases hs with ⟨hs1, hsN, hsq, hcop⟩
    refine ⟨hsq, fun p hp ↦ mem_tail_primes_of_primeFactors hW_primes hs1 hsN hcop hp, ?_⟩
    rw [totient_eq_prod_primeFactors_sub_one_of_squarefree hsq, Nat.cast_prod,
      ← Finset.prod_inv_distrib, Finset.prod_pow]
  have hexp : (∏ p ∈ P, (1 + (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2)) - 1 ≤
      Real.exp (1 / ((B₀ : ℝ) - 1)) - 1 := by
    have hp_exp : ∏ p ∈ P, (1 + (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) ≤
        Real.exp (∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
      prod_one_add_le_exp_sum P fun _ _ ↦ by positivity
    linarith [hp_exp, Real.exp_le_exp.mpr (sum_tail_primes_inv_sub_one_sq_le (N := N) hB₀)]
  have hB₀R : (3 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  have ht0 : 0 ≤ 1 / ((B₀ : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have ht_half : 1 / ((B₀ : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, ((s.totient : ℝ)⁻¹) ^ 2)
      ≤ Real.exp (1 / ((B₀ : ℝ) - 1)) - 1 := hle_prod.trans hexp
    _ ≤ 2 * (1 / ((B₀ : ℝ) - 1)) := exp_sub_one_le_two_mul ht0 ht_half
    _ = 2 / ((B₀ : ℝ) - 1) := by ring

/-- When every prime $p \le B_0$ ($B_0 \ge 9$) divides $W$, summing $s^2 / \varphi(s)^4$ over
nontrivial squarefree $W$-coprime integers $s \in [2, N]$ is at most $8 / (B_0 - 1)$. -/
theorem sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le {B₀ W N : ℕ} (hB₀ : 9 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, (s : ℝ) ^ 2 / (s.totient : ℝ) ^ 4) ≤
      8 / ((B₀ : ℝ) - 1) := by
  set P := (Finset.Icc (B₀ + 1) N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hle_prod : (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, (s : ℝ) ^ 2 / (s.totient : ℝ) ^ 4) ≤
      (∏ p ∈ P, (1 + (p : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 4)) - 1 := by
    refine sum_squarefree_erase_one_le_prod_one_add_sub_one hP (fun _ _ ↦ by positivity)
      fun s hs ↦ ?_
    rw [mem_sqfreeCoprimeFinset_iff] at hs
    rcases hs with ⟨hs1, hsN, hsq, hcop⟩
    refine ⟨hsq, fun p hp ↦ mem_tail_primes_of_primeFactors hW_primes hs1 hsN hcop hp, ?_⟩
    have hs_eq : (s : ℝ) = ∏ p ∈ s.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    rw [hs_eq, totient_eq_prod_primeFactors_sub_one_of_squarefree hsq, Nat.cast_prod,
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hprod4 : (∏ p ∈ P, (1 + (p : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 4)) ≤
      ∏ p ∈ P, (1 + 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hpp : p.Prime := hP p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hpp.two_le; omega)
    have hp_le : (p : ℝ) ^ 2 ≤ 4 * ((p - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sub hpp.one_le, Nat.cast_one]; nlinarith
    have hdiv_le : (p : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 4 ≤ 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
      rw [show 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 =
          (4 * ((p - 1 : ℕ) : ℝ) ^ 2) / ((p - 1 : ℕ) : ℝ) ^ 4 by field_simp [hp1_pos.ne']]
      exact div_le_div_of_nonneg_right hp_le (by positivity)
    linarith
  have hsum4 : ∑ p ∈ P, 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 4 / ((B₀ : ℝ) - 1) := by
    rw [← Finset.mul_sum]
    calc 4 * ∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2
        ≤ 4 * (1 / ((B₀ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_tail_primes_inv_sub_one_sq_le (by omega)) (by norm_num)
      _ = 4 / ((B₀ : ℝ) - 1) := by ring
  have hexp : (∏ p ∈ P, (1 + (p : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 4)) - 1 ≤
      Real.exp (4 / ((B₀ : ℝ) - 1)) - 1 := by
    have hp_exp : ∏ p ∈ P, (1 + 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) ≤
        Real.exp (∑ p ∈ P, 4 * (((p - 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
      prod_one_add_le_exp_sum P fun _ _ ↦ by positivity
    linarith [hprod4, hp_exp, Real.exp_le_exp.mpr hsum4]
  have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  have ht0 : 0 ≤ 4 / ((B₀ : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have ht_half : 4 / ((B₀ : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc (∑ s ∈ (sqfreeCoprimeFinset W N).erase 1, (s : ℝ) ^ 2 / (s.totient : ℝ) ^ 4)
      ≤ Real.exp (4 / ((B₀ : ℝ) - 1)) - 1 := hle_prod.trans hexp
    _ ≤ 2 * (4 / ((B₀ : ℝ) - 1)) := exp_sub_one_le_two_mul ht0 ht_half
    _ = 8 / ((B₀ : ℝ) - 1) := by ring

/-- When every prime $p \le B_0$ ($B_0 \ge 9$) divides $W$, the full squarefree moment
$\sum_{s \in \mathrm{sqfreeCoprimeFinset}\,W\,N} s^2 / \varphi(s)^4$ is at most $2$. -/
theorem sum_sqfreeCoprimeFinset_sq_div_totient_pow_four_le {B₀ W N : ℕ} (hB₀ : 9 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ s ∈ sqfreeCoprimeFinset W N, (s : ℝ) ^ 2 / (s.totient : ℝ) ^ 4) ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0; · simp
  have h1 : 1 ∈ sqfreeCoprimeFinset W N := one_mem_sqfreeCoprimeFinset (Nat.pos_of_ne_zero hN0)
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [Nat.cast_one, totient_one, one_pow, div_one]
  have htail := sum_sqfreeCoprimeFinset_erase_one_sq_div_totient_pow_four_le
    (N := N) hB₀ hW_primes
  have hB₀R : (9 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  have h8 : 8 / ((B₀ : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

/-! ### 5. Concrete evaluation witnesses -/

/-- Explicit evaluation witness: the odd squarefree integers in $[1, 5]$ are $\{1, 3, 5\}$. -/
theorem sqfreeCoprimeFinset_two_five : sqfreeCoprimeFinset 2 5 = {1, 3, 5} := by
  ext u
  rw [mem_sqfreeCoprimeFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu1, hu5, _, hcop⟩
    have hodd : u % 2 = 1 := by
      by_contra h; have h0 : u % 2 = 0 := by omega
      have h2 : 2 ∣ Nat.gcd u 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      rw [hcop.gcd_eq_one] at h2; omega
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, by decide, squarefree_one, by decide⟩
    · exact ⟨by decide, by decide, (by decide : Nat.Prime 3).squarefree, by decide⟩
    · exact ⟨by decide, by decide, (by decide : Nat.Prime 5).squarefree, by decide⟩

/-- Explicit evaluation witness: $\varphi_2(15) = (3 - 2)(5 - 2) = 3$. -/
theorem totientShiftTwo_fifteen : totientShiftTwo 15 = 3 := by
  have h15 : (15 : ℕ) = 3 * 5 := rfl
  have hcop : (3 : ℕ).Coprime 5 := by decide
  rw [h15, totientShiftTwo_mul_of_coprime hcop, totientShiftTwo_prime (by decide),
    totientShiftTwo_prime (by decide)]

end Nat
