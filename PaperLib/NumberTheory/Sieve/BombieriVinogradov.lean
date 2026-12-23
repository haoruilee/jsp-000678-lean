module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import PaperLib.NumberTheory.Sieve.BilinearLargeSieve
public import PaperLib.NumberTheory.Sieve.VaughanCharacterSum

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Prime-Modulus Bombieri–Vinogradov Equidistribution

Combining Vaughan's four-term character-sum decomposition
(`DirichletCharacter.vonMangoldt_sum_eq_vaughan`) with the global dyadic hyperbolic bilinear Large
Sieve (`LargeSieve.primeModulus_globalBilinear_le`), this module establishes unconditional
Bombieri–Vinogradov mean-value theorems over prime moduli $p \in (P_0, Q_0]$ ($Q_0 \le \sqrt{x}$)
and polylogarithmic windows $(\log x)^B < p \le \sqrt{x} / (\log x)^B$ for $\psi(x; p, a)$ and
$\vartheta(x; p, a)$.

## Main declarations

- `Chebyshev.psiIntMod`, `Chebyshev.thetaMod`, `Chebyshev.thetaIntMod`: progression Chebyshev
  functions bridged to `Chebyshev.psiMod` via `Chebyshev.psiIntMod_eq_psiMod`.
- `Chebyshev.maxPsiModError`, `Chebyshev.maxThetaModError`: maximum coprime progression errors
  modulo $q$, with prime-modulus reduction
  `Chebyshev.maxPsiModError_le_sum_primitive_of_prime`.
- `Chebyshev.sum_prime_Ioc_maxPsiModError_le`, `Chebyshev.sum_prime_Ioc_maxThetaModError_le`,
  `Chebyshev.exists_sum_prime_rpow_window_maxPsiModError_le`,
  `Chebyshev.exists_sum_prime_rpow_window_maxThetaModError_le`: Bombieri–Vinogradov bounds.
-/

public section

open Finset DirichletCharacter ArithmeticFunction LargeSieve

namespace Chebyshev

/-! ### Progression Chebyshev functions and maximum coprime progression errors -/

/-- Integer-residue progression Chebyshev function $\psi(x; q, a)$. -/
noncomputable def psiIntMod (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), vonMangoldt n

/-- Definitional formula for `Chebyshev.psiIntMod`. -/
theorem psiIntMod_def (x : ℝ) (q : ℕ) (a : ℤ) :
    psiIntMod x q a =
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), vonMangoldt n := by rfl

/-- Bridge identifying `Chebyshev.psiIntMod` with `Chebyshev.psiMod` on `ZMod q`. -/
@[simp, grind =]
theorem psiIntMod_eq_psiMod (x : ℝ) (q : ℕ) (a : ℤ) :
    psiIntMod x q a = psiMod q (a : ZMod q) x := by
  rw [psiIntMod_def, psiMod_def]
  refine sum_congr (ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

/-- Modular progression Chebyshev prime-log function $\vartheta(x; q, a)$ on `ZMod q`. -/
noncomputable def thetaMod (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p

/-- Definitional formula for `Chebyshev.thetaMod`. -/
theorem thetaMod_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaMod q a x =
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p := by
  rfl

/-- Integer-residue progression Chebyshev prime-log function $\vartheta(x; q, a)$. -/
noncomputable def thetaIntMod (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p

/-- Definitional formula for `Chebyshev.thetaIntMod`. -/
theorem thetaIntMod_def (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaIntMod x q a =
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p := by rfl

/-- Bridge identifying `Chebyshev.thetaIntMod` with `Chebyshev.thetaMod` on `ZMod q`. -/
@[simp, grind =]
theorem thetaIntMod_eq_thetaMod (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaIntMod x q a = thetaMod q (a : ZMod q) x := by
  rw [thetaIntMod_def, thetaMod_def]
  refine sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

/-- Maximum coprime progression error $E_\psi(x; q)$ relative to $\psi(x)/\varphi(q)$. -/
noncomputable def maxPsiModError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup
    fun a : ℕ ↦ Real.toNNReal |psiIntMod x q a - Chebyshev.psi x / q.totient| : NNReal) : ℝ)

/-- Definitional formula for `Chebyshev.maxPsiModError`. -/
theorem maxPsiModError_def (x : ℝ) (q : ℕ) : maxPsiModError x q =
    ((((range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal |psiIntMod x q a - Chebyshev.psi x / q.totient| : NNReal) : ℝ) := by rfl

/-- Maximum coprime progression error $E_\vartheta(x; q)$ relative to $\vartheta(x)/\varphi(q)$. -/
noncomputable def maxThetaModError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup
    fun a : ℕ ↦ Real.toNNReal |thetaIntMod x q a - Chebyshev.theta x / q.totient| : NNReal) : ℝ)

/-- Definitional formula for `Chebyshev.maxThetaModError`. -/
theorem maxThetaModError_def (x : ℝ) (q : ℕ) : maxThetaModError x q =
    ((((range q).filter (·.Coprime q)).sup fun a : ℕ ↦
      Real.toNNReal |thetaIntMod x q a - Chebyshev.theta x / q.totient| : NNReal) : ℝ) := by rfl

/-- At modulus $q = 0$, `Chebyshev.maxPsiModError` vanishes. -/
@[simp, grind =] theorem maxPsiModError_zero_right (x : ℝ) : maxPsiModError x 0 = 0 := by
  simp [maxPsiModError_def]

/-- At modulus $q = 0$, `Chebyshev.maxThetaModError` vanishes. -/
@[simp, grind =] theorem maxThetaModError_zero_right (x : ℝ) : maxThetaModError x 0 = 0 := by
  simp [maxThetaModError_def]

/-- Nonnegativity of `Chebyshev.maxPsiModError`. -/
@[simp] theorem maxPsiModError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxPsiModError x q :=
  NNReal.coe_nonneg _

/-- Nonnegativity of `Chebyshev.maxThetaModError`. -/
@[simp] theorem maxThetaModError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxThetaModError x q :=
  NNReal.coe_nonneg _

/-- Residue congruence invariance of `Chebyshev.psiIntMod`. -/
theorem psiIntMod_congr (x : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    psiIntMod x q a = psiIntMod x q b := by
  simp only [psiIntMod_eq_psiMod, (ZMod.intCast_eq_intCast_iff a b q).mpr hab]

/-- Residue congruence invariance of `Chebyshev.thetaIntMod`. -/
theorem thetaIntMod_congr (x : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    thetaIntMod x q a = thetaIntMod x q b := by
  simp only [thetaIntMod_eq_thetaMod, (ZMod.intCast_eq_intCast_iff a b q).mpr hab]

/-- Canonical coprime representative in $[0, q)$ for $a \in \mathbb{Z}$ coprime to $q \ge 1$. -/
theorem exists_mem_range_coprime_modEq {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    ∃ r ∈ (range q).filter (·.Coprime q), (r : ℤ) ≡ a [ZMOD q] := by
  have hq_pos : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  let r : ℕ := (a % (q : ℤ)).toNat
  have hr_mod : (r : ℤ) ≡ a [ZMOD q] :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hq_pos.ne') ▸ Int.mod_modEq a q
  refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (by have := Int.emod_lt_of_pos a hq_pos; omega), ?_⟩,
    hr_mod⟩
  have hcast : ((r : ℕ) : ZMod q) = (a : ZMod q) := by
    simpa using (ZMod.intCast_eq_intCast_iff (r : ℤ) a q).mpr hr_mod
  rw [← ZMod.isUnit_iff_coprime, hcast]
  rcases hc with ⟨u, v, huv⟩
  have hcast2 := congr_arg (Int.cast : ℤ → ZMod q) huv
  push_cast at hcast2
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast2
  exact IsUnit.of_mul_eq_one (u : ZMod q) hcast2

private lemma le_maxPsiModError_of_mem {x : ℝ} {q a : ℕ} (ha : a ∈ (range q).filter (·.Coprime q)) :
    |psiIntMod x q a - Chebyshev.psi x / q.totient| ≤ maxPsiModError x q := by
  rw [maxPsiModError_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |psiIntMod x q b - Chebyshev.psi x / q.totient|) ha)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Pointwise progression error bound for `Chebyshev.psiIntMod` on coprime classes ($q \ge 1$). -/
theorem abs_psiIntMod_sub_le_maxPsiModError (x : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |psiIntMod x q a - Chebyshev.psi x / q.totient| ≤ maxPsiModError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  exact psiIntMod_congr x q hr_mod ▸ le_maxPsiModError_of_mem hr_mem

/-- Pointwise progression error bound for `Chebyshev.thetaIntMod` on coprime classes ($q \ge 1$). -/
theorem abs_thetaIntMod_sub_le_maxThetaModError (x : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |thetaIntMod x q a - Chebyshev.theta x / q.totient| ≤ maxThetaModError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← thetaIntMod_congr x q hr_mod, maxThetaModError_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |thetaIntMod x q b - Chebyshev.theta x / q.totient|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Upper-bound criterion for `Chebyshev.maxPsiModError`. -/
theorem maxPsiModError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q),
      |psiIntMod x q a - Chebyshev.psi x / q.totient| ≤ B) :
    maxPsiModError x q ≤ B := by
  rw [maxPsiModError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

/-- Upper-bound criterion for `Chebyshev.maxThetaModError`. -/
theorem maxThetaModError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q),
      |thetaIntMod x q a - Chebyshev.theta x / q.totient| ≤ B) :
    maxThetaModError x q ≤ B := by
  rw [maxThetaModError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

private lemma psiIntMod_sub_thetaIntMod_eq_sum_not_prime (x : ℝ) (q : ℕ) (a : ℤ) :
    psiIntMod x q a - thetaIntMod x q a =
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ n.Prime ∧ (n : ℤ) ≡ a [ZMOD q]), vonMangoldt n := by
  rw [psiIntMod_def, thetaIntMod_def, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hmod : (n : ℤ) ≡ a [ZMOD q]
  · by_cases hp : n.Prime <;> simp [hmod, hp, vonMangoldt_apply_prime]
  · simp [hmod]

/-- Monotonicity $\vartheta(x; q, a) \le \psi(x; q, a)$ on every residue class. -/
theorem thetaIntMod_le_psiIntMod (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaIntMod x q a ≤ psiIntMod x q a := by
  rw [← sub_nonneg, psiIntMod_sub_thetaIntMod_eq_sum_not_prime]
  exact Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

/-- Prime-power excess bound $\psi(x; q, a) - \vartheta(x; q, a) \le \psi(x) - \vartheta(x)$. -/
theorem psiIntMod_sub_thetaIntMod_le_psi_sub_theta (x : ℝ) (q : ℕ) (a : ℤ) :
    psiIntMod x q a - thetaIntMod x q a ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiIntMod_sub_thetaIntMod_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn ↦ by simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
    fun _ _ _ ↦ vonMangoldt_nonneg

/-- Transition bound $E_\vartheta(x; q) \le E_\psi(x; q) + 4\sqrt{x}\log x$ ($x, q \ge 1$). -/
theorem maxThetaModError_le_maxPsiModError_add {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    maxThetaModError x q ≤ maxPsiModError x q + 4 * Real.sqrt x * Real.log x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdiff_le := Chebyshev.psi_sub_theta_le hx
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  refine maxThetaModError_le (add_nonneg (maxPsiModError_nonneg x q) (by positivity)) fun a ha ↦ ?_
  have ha_mem := abs_le.mp (le_maxPsiModError_of_mem (x := x) ha)
  have hlo : 0 ≤ psiIntMod x q a - thetaIntMod x q a :=
    sub_nonneg.mpr (thetaIntMod_le_psiIntMod x q a)
  have hhi := psiIntMod_sub_thetaIntMod_le_psi_sub_theta x q a
  have hdiv_le := (div_le_self (hlo.trans hhi) htot1).trans hdiff_le
  have hdiv_nn : 0 ≤ (Chebyshev.psi x - Chebyshev.theta x) / q.totient :=
    div_nonneg (hlo.trans hhi) (by positivity)
  rw [show thetaIntMod x q a - Chebyshev.theta x / q.totient =
    (psiIntMod x q a - Chebyshev.psi x / q.totient) - (psiIntMod x q a - thetaIntMod x q a) +
      (Chebyshev.psi x - Chebyshev.theta x) / q.totient by ring, abs_le]
  have h1 := hhi.trans hdiff_le
  constructor <;> linarith

/-- Sum of $\Lambda(n)$ over multiples of a prime $p$ up to $N$ is at most $\log N$. -/
theorem sum_Icc_vonMangoldt_dvd_prime_le_log {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  let K : ℕ := Nat.log p N
  have hsub :
      (Icc 1 N).filter (fun n ↦ p ∣ n ∧ vonMangoldt n ≠ 0) ⊆ (Icc 1 K).image (fun k ↦ p ^ k) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hp_dvd, hΛ⟩
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨q, k, hq_pr, hk_pos, rfl⟩ := hΛ
    rcases hq_pr.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd) with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk_pos, Nat.le_log_of_pow_le hp.one_lt
        (mem_Icc.mp hnI).2⟩, rfl⟩
  have heq : (∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), vonMangoldt n) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
    rw [sum_filter, sum_filter]
    exact sum_congr rfl fun n _ ↦ by by_cases hΛ : vonMangoldt n = 0 <;> simp [hΛ]
  rw [heq]
  calc (∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n ∧ vonMangoldt n ≠ 0), vonMangoldt n)
      ≤ ∑ n ∈ (Icc 1 K).image (fun k ↦ p ^ k), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ = ∑ k ∈ Icc 1 K, vonMangoldt (p ^ k) :=
        Finset.sum_image fun _ _ _ _ hk ↦ Nat.pow_right_injective hp.one_lt hk
    _ = ∑ _k ∈ Icc 1 K, Real.log p := Finset.sum_congr rfl fun k hk ↦ by
        rw [vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega), vonMangoldt_apply_prime hp]
    _ = Real.log ((p ^ K : ℕ) : ℝ) := by simp [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log N := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp.pos K))
        (Nat.cast_le.mpr (Nat.pow_log_le_self p hN_pos.ne'))

/-- Character orthogonality reduction of `Chebyshev.maxPsiModError` at a prime modulus $p$ via
`Chebyshev.psiMod_eq_inv_totient_mul_sum_psiTwist`. -/
theorem maxPsiModError_le_sum_primitive_of_prime {p : ℕ} (hp : p.Prime) (x : ℝ) :
    maxPsiModError x p ≤
      (((p - 1 : ℕ) : ℝ)⁻¹) *
        (Real.log ⌊x⌋₊ +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
            ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod p)‖) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let N : ℕ := ⌊x⌋₊
  let prim := (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive
  have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hB_nn : 0 ≤ (((p - 1 : ℕ) : ℝ)⁻¹) *
      (Real.log N + ∑ χ ∈ prim, ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p)‖) :=
    mul_nonneg (inv_nonneg.mpr hp1_pos.le)
      (add_nonneg (Real.log_natCast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine maxPsiModError_le hB_nn fun a ha ↦ ?_
  have ha₀_unit : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr (mem_filter.mp ha).2
  have hIoc_eq : Ioc 0 N = Icc 1 N := by ext n; simp [mem_Ioc, mem_Icc]; omega
  have horth : (psiIntMod x p a : ℂ) = (((p - 1 : ℕ) : ℂ)⁻¹) * ∑ χ : DirichletCharacter ℂ p,
      star (χ (a : ZMod p)) * ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p) := by
    rw [psiIntMod_eq_psiMod, Int.cast_natCast, psiMod_eq_inv_totient_mul_sum_psiTwist ha₀_unit x,
      Nat.totient_prime hp]
    congr 1; exact Finset.sum_congr rfl fun χ _ ↦ by rw [psiTwist_def, hIoc_eq]
  have hnot_prim : (univ : Finset (DirichletCharacter ℂ p)).filter (fun χ ↦ ¬ IsPrimitive χ) =
      {1} := by ext χ; simp [DirichletCharacter.isPrimitive_iff_ne_one_of_prime hp χ]
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ p,
      star (χ (a : ZMod p)) * ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p)) =
      (star ((1 : DirichletCharacter ℂ p) (a : ZMod p)) *
        ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ p) (n : ZMod p)) +
      ∑ χ ∈ prim, star (χ (a : ZMod p)) * ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ IsPrimitive, hnot_prim, sum_singleton, add_comm]
  have hone_sum : (∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ p) (n : ZMod p)) =
      (Chebyshev.psi x : ℂ) - ∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (vonMangoldt n : ℂ) := by
    have hpsi_eq : (Chebyshev.psi x : ℂ) = ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) := by
      rw [Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),
        ArithmeticFunction.map_zero, zero_add, hIoc_eq, Complex.ofReal_sum]
    rw [hpsi_eq, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hdvd : p ∣ n
    · have hnu : ¬ IsUnit (n : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact not_not.mpr hdvd
      simp [hdvd, MulChar.map_nonunit _ hnu]
    · have hu : IsUnit (n : ZMod p) := by
        rwa [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      simp [hdvd, MulChar.one_apply hu]
  have hdiff_c : ((psiIntMod x p a - Chebyshev.psi x / p.totient : ℝ) : ℂ) =
      (((p - 1 : ℕ) : ℂ)⁻¹) * (-(∑ n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (vonMangoldt n : ℂ)) +
        ∑ χ ∈ prim,
          star (χ (a : ZMod p)) * ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p)) := by
    rw [Nat.totient_prime hp, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      horth, hsplit_chi, MulChar.one_apply ha₀_unit, star_one, one_mul, hone_sum]; ring
  have hnorm := congr_arg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    (inv_nonneg.mpr hp1_pos.le)
  · rw [norm_neg, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)]
    exact sum_Icc_vonMangoldt_dvd_prime_le_log hp N
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/-! ### Piecewise prime-modulus Vaughan bounds and dyadic logarithm estimates -/

/-- Global prime-modulus bilinear Large Sieve bound for Vaughan's long Type I sum across primes
$p \in (P_0, Q_0]$. -/
theorem sum_prime_vaughanLongTypeI_le {N P₀ Q₀ U : ℕ} (hP₀ : 1 ≤ P₀)
    (hU1 : 1 ≤ U) {L : ℝ} (hL : 0 ≤ L) (hlogN_le : Real.log N ≤ L) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
        ‖∑ b ∈ Ioc U (min N (U ^ 2)),
          (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod p) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod p)‖) ≤
      64 * ((Nat.log 2 (max (U ^ 2) (N / U)) + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) * L *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * max (U ^ 2) (N / U)) +
          (Q₀ : ℝ) * Real.sqrt N) := by
  let M_star : ℕ := max (U ^ 2) (N / U)
  let α₃ : ℕ → ℂ := fun b ↦
    if U < b ∧ b ≤ min N (U ^ 2) then (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) else 0
  let β₃ : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ N / U then 1 else 0
  have hS3_eq : ∀ {p : ℕ} (χ : DirichletCharacter ℂ p),
      (∑ b ∈ Ioc U (min N (U ^ 2)), (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod p) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod p)) =
      ∑ b ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m ↦ b * m ≤ N),
        α₃ b * β₃ m * χ ((b * m : ℕ) : ZMod p) := fun {p} χ ↦ by
    have hdom : Ioc U (min N (U ^ 2)) = (Icc 1 N).filter (fun b ↦ U < b ∧ b ≤ min N (U ^ 2)) := by
      ext b; simp only [mem_Ioc, mem_filter, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h2.trans (min_le_left _ _)⟩, h1, h2⟩,
        fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hdom, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb_cond : U < b ∧ b ≤ min N (U ^ 2)
    · simp only [hb_cond, and_self, ↓reduceIte]
      have hb_pos : 0 < b := by omega
      have hm_dom : Icc 1 (N / b) = (Icc 1 N).filter (fun m ↦ b * m ≤ N) := by
        ext m; simp only [mem_Icc, mem_filter, Nat.le_div_iff_mul_le hb_pos, mul_comm m b]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Nat.le_mul_of_pos_left m hb_pos).trans h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hm_dom, Finset.mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      rcases mem_filter.mp hm with ⟨hmI, hbm⟩
      have hm_divU : m ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
        (mul_comm m U ▸ (Nat.mul_le_mul_right m hb_cond.1.le).trans hbm)
      simp only [α₃, β₃, hb_cond, and_self, ↓reduceIte, (mem_Icc.mp hmI).1, hm_divU,
        Nat.cast_mul, map_mul]; ring
    · simp only [hb_cond, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun m _ ↦ by
        dsimp only [α₃]; rw [ite_eq_right_iff.mpr fun h ↦ (hb_cond h).elim, zero_mul, zero_mul]
  simp_rw [hS3_eq]
  have hα_supp : ∀ b, b ≤ U ∨ M_star < b → α₃ b = 0 := fun b hb ↦ by
    simp only [α₃, ite_eq_right_iff]; rintro ⟨h1, h2⟩
    have : b ≤ M_star := (h2.trans (min_le_right _ _)).trans (le_max_left _ _)
    rcases hb with _ | _ <;> omega
  have hβ_supp : ∀ m, M_star < m → β₃ m = 0 := fun m hm ↦ by
    simp only [β₃, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; omega
  have hα_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₃ m‖ ^ 2) ≤ L ^ 2 * M := fun M _ ↦ by
    calc (∑ m ∈ Icc 1 M, ‖α₃ m‖ ^ 2) ≤ ∑ _m ∈ Icc 1 M, L ^ 2 := Finset.sum_le_sum fun m _ ↦ by
          dsimp [α₃]; split_ifs with hc
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_vaughanWeightA_le_log_nat (U : ℝ) (U : ℝ) m).trans
                ((Real.log_le_log (Nat.cast_pos.mpr (by omega))
                  (Nat.cast_le.mpr (hc.2.trans (min_le_left _ _)))).trans hlogN_le)) 2
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      _ = L ^ 2 * M := by simp [mul_comm]
  have hβ_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₃ k‖ ^ 2) ≤ 1 * (K : ℝ) := fun K _ ↦ by
    calc (∑ k ∈ Icc 1 K, ‖β₃ k‖ ^ 2) ≤ ∑ _k ∈ Icc 1 K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by dsimp [β₃]; split_ifs <;> simp
      _ = 1 * (K : ℝ) := by simp
  refine (primeModulus_globalBilinear_le hP₀ hU1 α₃ β₃ (by positivity) (by norm_num)
    hα_supp hβ_supp hα_l2 hβ_l2).trans_eq ?_
  rw [mul_one, Real.sqrt_sq hL]

/-- Global prime-modulus bilinear Large Sieve bound for Vaughan's long Type II sum across primes
$p \in (P_0, Q_0]$. -/
theorem sum_prime_vaughanLongTypeII_le {N P₀ Q₀ U : ℕ} (hP₀ : 1 ≤ P₀)
    (hU1 : 1 ≤ U) (hN1 : 1 ≤ N) {L : ℝ} (hL1 : 1 ≤ L) (hlogN_le : Real.log N ≤ L) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
        ‖∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod p)‖) ≤
      64 * ((Nat.log 2 (max (U ^ 2) (N / U)) + 2 : ℕ) : ℝ) *
        (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) * (9 * L ^ 3) *
        ((N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * max (U ^ 2) (N / U)) +
          (Q₀ : ℝ) * Real.sqrt N) := by
  let M_star : ℕ := max (U ^ 2) (N / U)
  let α₄ : ℕ → ℂ := fun m ↦ if U < m ∧ m ≤ N / U then (vaughanWeightB (U : ℝ) m : ℂ) else 0
  let β₄ : ℕ → ℂ := fun r ↦ if U < r ∧ r ≤ N / U then (vonMangoldt r : ℂ) else 0
  have hS4_eq : ∀ {p : ℕ} (χ : DirichletCharacter ℂ p),
      (∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
        (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod p)) =
      ∑ m ∈ Icc 1 N, ∑ r ∈ (Icc 1 N).filter (fun r ↦ m * r ≤ N),
        α₄ m * β₄ r * χ ((m * r : ℕ) : ZMod p) := fun {p} χ ↦ by
    have hm_dom : Ioc U N = (Icc 1 N).filter (fun m ↦ U < m) := by
      ext m; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
    nth_rw 1 [hm_dom]; rw [sum_filter]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hmU : U < m
    · simp only [hmU, ↓reduceIte]
      have hr_dom : (Ioc U N).filter (fun r ↦ m * r ≤ N) =
          (Icc 1 N).filter (fun r ↦ m * r ≤ N ∧ U < r) := by
        ext r; simp only [mem_filter, mem_Ioc, mem_Icc]; omega
      rw [hr_dom, ← Finset.filter_filter, sum_filter]
      refine sum_congr rfl fun r hr ↦ ?_
      have hmr : m * r ≤ N := (mem_filter.mp hr).2
      by_cases hrU : U < r
      · have hm_div : m ≤ N / U :=
          (Nat.le_div_iff_mul_le hU1).mpr ((Nat.mul_le_mul_left m hrU.le).trans hmr)
        have hr_div : r ≤ N / U := (Nat.le_div_iff_mul_le hU1).mpr
          (mul_comm r U ▸ (Nat.mul_le_mul_right r hmU.le).trans hmr)
        simp [α₄, β₄, hmU, hrU, hm_div, hr_div]
      · simp [β₄, hrU]
    · simp only [hmU, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [α₄, hmU]
  simp_rw [hS4_eq]
  have h1log2N : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1))]
    linarith [Real.log_two_lt_d9]
  have hBα4_le : (1 + Real.log (2 * (N : ℝ))) ^ 3 ≤ 27 * L ^ 3 := by
    have hnn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      linarith [Real.log_nonneg (x := 2 * (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 2 * N))]
    exact (pow_le_pow_left₀ hnn h1log2N 3).trans_eq (by ring)
  have hα_supp : ∀ m, m ≤ U ∨ M_star < m → α₄ m = 0 := fun m hm ↦ by
    simp only [α₄, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; rcases hm with _ | _ <;> omega
  have hβ_supp : ∀ r, M_star < r → β₄ r = 0 := fun r hr ↦ by
    simp only [β₄, ite_eq_right_iff]; rintro ⟨_, _⟩
    have : N / U ≤ M_star := le_max_right _ _; omega
  have hα_le_N : ∀ M, 1 ≤ M → M ≤ N → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * L ^ 3 * M :=
    fun M hM1 hMN ↦ by
      calc (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2)
          ≤ ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
              dsimp [α₄]; split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (abs_vaughanWeightB_le_card_divisors (U : ℝ) m) 2
              · simp
        _ ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 :=
            Nat.sum_Icc_card_divisors_sq_le_two_mul hM1
        _ ≤ (M : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 3 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (Nat.cast_nonneg _)
            · linarith [Real.log_nonneg (x := 2 * (M : ℝ))
                (by exact_mod_cast (by omega : 1 ≤ 2 * M))]
            · exact add_le_add_right (Real.log_le_log (by positivity)
                (by exact_mod_cast Nat.mul_le_mul_left 2 hMN)) 1
        _ ≤ 27 * L ^ 3 * M :=
            (mul_le_mul_of_nonneg_left hBα4_le (Nat.cast_nonneg M)).trans_eq (mul_comm _ _)
  have hα_l2 : ∀ M, 1 ≤ M → (∑ m ∈ Icc 1 M, ‖α₄ m‖ ^ 2) ≤ 27 * L ^ 3 * M := fun M hM1 ↦ by
    by_cases hMN : M ≤ N
    · exact hα_le_N M hM1 hMN
    · rw [← Finset.sum_subset (Icc_subset_Icc_right (not_le.mp hMN).le) fun m hm1 hm2 ↦ by
        have h1 : ¬ m ≤ N / U := not_le.mpr ((Nat.div_le_self N U).trans_lt
          (by simp only [mem_Icc] at hm1 hm2; omega))
        simp [α₄, h1]]
      exact (hα_le_N N hN1 le_rfl).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_le.mp hMN).le) (by positivity))
  have hβ_l2 : ∀ K, 1 ≤ K → (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ L ^ 2 * K := fun K _ ↦ by
    calc (∑ k ∈ Icc 1 K, ‖β₄ k‖ ^ 2) ≤ ∑ _k ∈ Icc 1 K, L ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          dsimp [β₄]; split_ifs with hc
          · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact pow_le_pow_left₀ vonMangoldt_nonneg (vonMangoldt_le_log.trans
              ((Real.log_le_log (Nat.cast_pos.mpr (by omega))
                (Nat.cast_le.mpr (hc.2.trans (Nat.div_le_self N U)))).trans hlogN_le)) 2
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
      _ = L ^ 2 * K := by simp [mul_comm]
  refine (primeModulus_globalBilinear_le hP₀ hU1 α₄ β₄ (by positivity) (by positivity)
    hα_supp hβ_supp hα_l2 hβ_l2).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  calc Real.sqrt (27 * L ^ 3 * L ^ 2)
      ≤ Real.sqrt ((9 * L ^ 3) ^ 2) := Real.sqrt_le_sqrt (by
        have h56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by decide)
        nlinarith [pow_nonneg (zero_le_one.trans hL1) 5])
    _ = 9 * L ^ 3 := Real.sqrt_sq (by positivity)

/-- Combined prime-modulus bound on $(P_0, Q_0]$ for the principal-character defect and the short
Vaughan pieces. -/
theorem sum_prime_vaughanShort_le (N P₀ Q₀ U : ℕ) {x w : ℝ} (hw1 : 1 ≤ w)
    (hw20 : w ^ 20 = x) (hQ_w10 : (Q₀ : ℝ) ≤ w ^ 10) (hU_le : (U : ℝ) ≤ 2 * w ^ 4)
    (hlog3 : 1 ≤ Real.log x) (hlogN_le : Real.log N ≤ Real.log x) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) * Real.log N) +
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive,
          (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ +
            ‖vaughanTypeISum U U N χ‖)) ≤
      20 * w ^ 19 * (Real.log x) ^ 7 := by
  have hw_pos : 0 < w := by linarith
  let primesPQ := (Ioc P₀ Q₀).filter Nat.Prime
  let prim (p : ℕ) := (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive
  have hcard_Q : (primesPQ.card : ℝ) ≤ Q₀ :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans ((Nat.card_Ioc P₀ Q₀).le.trans (Nat.sub_le _ _)))
  have hprinc_sum : (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) * Real.log N) ≤
      4 * w ^ 19 * (Real.log x) ^ 7 := by
    calc (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) * Real.log N)
        ≤ ∑ _p ∈ primesPQ, Real.log x := Finset.sum_le_sum fun p hp ↦ by
          have hp2 : 2 ≤ p := (mem_filter.mp hp).2.two_le
          have hp1_ge : (1 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
          exact (mul_le_mul (inv_le_one_of_one_le₀ hp1_ge) hlogN_le
            (Real.log_natCast_nonneg N) zero_le_one).trans_eq (one_mul _)
      _ = (primesPQ.card : ℝ) * Real.log x := by simp
      _ ≤ w ^ 10 * Real.log x :=
          (mul_le_mul_of_nonneg_right hcard_Q (by positivity)).trans
            (mul_le_mul_of_nonneg_right hQ_w10 (by positivity))
      _ ≤ 4 * w ^ 19 * (Real.log x) ^ 7 := by
          have hmul := mul_le_mul (pow_le_pow_right₀ hw1 (by decide : 10 ≤ 19))
            (le_self_pow₀ hlog3 (by decide : 7 ≠ 0)) (by positivity) (by positivity)
          linarith [hmul, show (0 : ℝ) ≤ w ^ 19 * (Real.log x) ^ 7 by positivity]
  have hS12_sum : (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) *
      ∑ χ ∈ prim p, (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ +
        ‖vaughanTypeISum U U N χ‖)) ≤ 16 * w ^ 19 * (Real.log x) ^ 7 := by
    have hper_p : ∀ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) *
        (∑ χ ∈ prim p, (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ +
          ‖vaughanTypeISum U U N χ‖)) ≤ 8 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := by
      intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      have hp_le_w10 : (p : ℝ) ≤ w ^ 10 :=
        (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans hQ_w10
      have hsqrt_p : Real.sqrt p ≤ w ^ 5 := (Real.sqrt_le_sqrt hp_le_w10).trans_eq
        (by rw [show w ^ 10 = (w ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)])
      have hlogp_le : Real.log p ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
        (hp_le_w10.trans ((pow_le_pow_right₀ hw1 (by decide : 10 ≤ 20)).trans (by rw [hw20])))
      have hcard_prim : ((prim p).card : ℝ) ≤ (p - 1 : ℕ) := by
        have h1 : (prim p).card ≤ Fintype.card (DirichletCharacter ℂ p) := card_filter_le _ _
        have : NeZero p := ⟨hpr.ne_zero⟩
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p,
          Nat.totient_prime hpr] at h1
        exact_mod_cast h1
      have hchi_bd : ∀ χ ∈ prim p,
          ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ +
            ‖vaughanTypeISum U U N χ‖ ≤ 8 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := fun χ hχ ↦ by
        have : NeZero p := ⟨hpr.ne_zero⟩
        have hχ_ne := (DirichletCharacter.isPrimitive_iff_ne_one_of_prime hpr χ).mp
          (mem_filter.mp hχ).2
        have hS1 : ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ ≤
            2 * w ^ 4 * Real.log x := by
          calc ‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖
              ≤ ∑ _n ∈ Icc 1 (min N U), Real.log x :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
                  exact (mul_le_of_le_one_right vonMangoldt_nonneg
                    (DirichletCharacter.norm_le_one χ _)).trans (vonMangoldt_le_log.trans
                      ((Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
                        (Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans (min_le_left _ _)))).trans
                        hlogN_le)))
            _ = ((min N U : ℕ) : ℝ) * Real.log x := by simp
            _ ≤ 2 * w ^ 4 * Real.log x :=
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U))
                  (by positivity)).trans (mul_le_mul_of_nonneg_right hU_le (by positivity))
        have hS2 : ‖vaughanTypeISum U U N χ‖ ≤ 6 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := by
          refine (norm_vaughanTypeISum_le_mul_sqrt_mul_log hpr hχ_ne N U U).trans ?_
          calc (2 * (U : ℝ) + U) * Real.log N * (Real.sqrt p * Real.log p)
              ≤ (6 * w ^ 4) * Real.log x * (w ^ 5 * Real.log x) :=
                mul_le_mul (mul_le_mul (by linarith only [hU_le]) hlogN_le
                  (Real.log_natCast_nonneg N) (by positivity))
                  (mul_le_mul hsqrt_p hlogp_le (Real.log_natCast_nonneg p) (by positivity))
                  (by positivity) (by positivity)
            _ = 6 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2 := by ring
        have h1L := mul_le_mul (one_le_pow₀ hw1 : 1 ≤ w ^ 5) hlog3 zero_le_one (by positivity)
        have hmul4 := mul_le_mul_of_nonneg_left h1L
          (by positivity : (0 : ℝ) ≤ 2 * w ^ 4 * Real.log x)
        linarith only [hS1, hS2, hmul4]
      have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := by
        have := hpr.two_le; exact_mod_cast (by omega : 0 < p - 1)
      have hns := Finset.sum_le_card_nsmul _ _ _ hchi_bd
      rw [nsmul_eq_mul] at hns
      refine (mul_le_mul_of_nonneg_left
        (hns.trans (mul_le_mul_of_nonneg_right hcard_prim (by positivity)))
        (inv_nonneg.mpr hp1_pos.le)).trans_eq (inv_mul_cancel_left₀ hp1_pos.ne' _)
    have hns_p := Finset.sum_le_card_nsmul _ _ _ hper_p
    rw [nsmul_eq_mul] at hns_p
    calc (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p,
            (‖∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)‖ +
              ‖vaughanTypeISum U U N χ‖))
        ≤ (Q₀ : ℝ) * (8 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2) :=
          hns_p.trans (mul_le_mul_of_nonneg_right hcard_Q (by positivity))
      _ ≤ w ^ 10 * (8 * w ^ 4 * w ^ 5 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right hQ_w10 (by positivity)
      _ = 8 * w ^ 19 * (Real.log x) ^ 2 := by ring
      _ ≤ 16 * w ^ 19 * (Real.log x) ^ 7 := by
          have hmul := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hlog3 (by decide : 2 ≤ 7)) (by positivity : (0 : ℝ) ≤ 8 * w ^ 19)
          linarith [hmul, show (0 : ℝ) ≤ w ^ 19 * (Real.log x) ^ 7 by positivity]
  linarith only [hprinc_sum, hS12_sum]

private lemma nat_log_two_le_two_mul_log {x : ℝ} {K : ℕ} (hx : 3 ≤ x)
    (hKx : (K : ℝ) ≤ x) : (Nat.log 2 K : ℝ) ≤ 2 * Real.log x := by
  have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have : 0 < Real.log x := Real.log_pos (by linarith)
    simp only [Nat.log_zero_right, Nat.cast_zero]; positivity
  have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ x := by
    have h1 : ((2 ^ Nat.log 2 K : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hK_pos.ne')
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1.trans hKx
  have hlog_pow := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog_pow; nlinarith

private lemma floor_pow4_add_one_le {w : ℝ} (hw1 : 1 ≤ w) :
    ((⌊w ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * w ^ 4 := by
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ w ^ 4), one_le_pow₀ hw1 (n := 4)]

private lemma vaughanMax_le {x : ℝ} (hx : 3 ≤ x) :
    ((max ((⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1) ^ 2)
      (⌊x⌋₊ / (⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1)) : ℕ) : ℝ) ≤
      4 * (x ^ (1 / 20 : ℝ)) ^ 16 := by
  let w : ℝ := x ^ (1 / 20 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw_pos : 0 < w := by linarith
  have hw20 : w ^ 20 = x := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hNx : (⌊x⌋₊ : ℝ) ≤ w ^ 20 := (Nat.floor_le (by linarith)).trans_eq hw20.symm
  let U : ℕ := ⌊w ^ 4⌋₊ + 1
  have hU_gt : w ^ 4 < U := by dsimp [U]; push_cast; exact Nat.lt_floor_add_one (w ^ 4)
  have hU_le : (U : ℝ) ≤ 2 * w ^ 4 := floor_pow4_add_one_le hw1
  rw [Nat.cast_max, max_le_iff]
  refine ⟨?_, ?_⟩
  · have hU2 : ((U ^ 2 : ℕ) : ℝ) ≤ 4 * w ^ 8 := by push_cast; nlinarith [hw_pos]
    linarith [pow_le_pow_right₀ hw1 (by decide : 8 ≤ 16)]
  · have hNU : (⌊x⌋₊ : ℝ) / U ≤ w ^ 16 := (div_le_iff₀ (by positivity)).mpr
      (calc (⌊x⌋₊ : ℝ) ≤ w ^ 20 := hNx
        _ = w ^ 16 * w ^ 4 := by ring
        _ ≤ w ^ 16 * U := mul_le_mul_of_nonneg_left hU_gt.le (by positivity))
    exact (Nat.cast_div_le.trans hNU).trans (by linarith [show (0 : ℝ) ≤ w ^ 16 by positivity])

/-- Square-root cutoff bound $\sqrt{N M_*} \le 2 x^{19/20}$ at $N = \lfloor x \rfloor_+$ and
$U = \lfloor (x^{1/20})^4 \rfloor_+ + 1$ for $x \ge 3$. -/
theorem sqrt_mul_vaughanMax_le {x : ℝ} (hx : 3 ≤ x) :
    Real.sqrt ((⌊x⌋₊ : ℝ) *
      (max ((⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1) ^ 2)
        (⌊x⌋₊ / (⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1)) : ℕ)) ≤
      2 * x ^ (19 / 20 : ℝ) := by
  let w : ℝ := x ^ (1 / 20 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw20 : w ^ 20 = x := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw19 : w ^ 19 = x ^ (19 / 20 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hNw20 : (⌊x⌋₊ : ℝ) ≤ w ^ 20 := (Nat.floor_le (by linarith)).trans_eq hw20.symm
  rw [← hw19]
  calc Real.sqrt ((⌊x⌋₊ : ℝ) *
        (max ((⌊w ^ 4⌋₊ + 1) ^ 2) (⌊x⌋₊ / (⌊w ^ 4⌋₊ + 1)) : ℕ))
      ≤ Real.sqrt ((2 * w ^ 18) ^ 2) := Real.sqrt_le_sqrt
        ((mul_le_mul hNw20 (vaughanMax_le hx) (Nat.cast_nonneg _)
          (by positivity)).trans_eq (by ring))
    _ = 2 * w ^ 18 := Real.sqrt_sq (by positivity)
    _ ≤ 2 * w ^ 19 := by linarith [pow_le_pow_right₀ hw1 (by decide : 18 ≤ 19)]

/-- Dyadic-logarithm product bound $(\lfloor \log_2 M_* \rfloor + 2)(\lfloor \log_2 N \rfloor + 2)^2
(\lfloor \log_2 Q_0 \rfloor + 1) \le 288 (\log x)^4$ for $x \ge 3$ and $Q_0 \le \sqrt{x}$. -/
theorem nat_log_vaughan_prod_le {x : ℝ} (hx : 3 ≤ x) {Q₀ : ℕ} (hQ₀ : (Q₀ : ℝ) ≤ Real.sqrt x) :
    ((Nat.log 2 (max ((⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1) ^ 2)
      (⌊x⌋₊ / (⌊(x ^ (1 / 20 : ℝ)) ^ 4⌋₊ + 1))) + 2 : ℕ) : ℝ) *
      (((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ)) ≤
      288 * (Real.log x) ^ 4 := by
  let w : ℝ := x ^ (1 / 20 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw20 : w ^ 20 = x := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlog3 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  let M_star : ℕ := max ((⌊w ^ 4⌋₊ + 1) ^ 2) (⌊x⌋₊ / (⌊w ^ 4⌋₊ + 1))
  have hMs_4x : (M_star : ℝ) ≤ 4 * x := (vaughanMax_le hx).trans
    (by linarith [pow_le_pow_right₀ hw1 (by decide : 16 ≤ 20), hw20])
  have hlogQ_le : ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    have hQx : (Q₀ : ℝ) ≤ x := hQ₀.trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    push_cast; linarith [nat_log_two_le_two_mul_log hx hQx]
  have hlogN2_le : ((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ≤ 4 * Real.log x := by
    push_cast; linarith [nat_log_two_le_two_mul_log hx (Nat.floor_le (by linarith))]
  have hlogMstar_le : ((Nat.log 2 M_star + 2 : ℕ) : ℝ) ≤ 6 * Real.log x := by
    rcases Nat.eq_zero_or_pos M_star with h0 | hMs_pos
    · simp [h0]; linarith
    have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow : (2 : ℝ) ^ Nat.log 2 M_star ≤ 4 * x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hMs_pos.ne' :
        (2 ^ Nat.log 2 M_star : ℝ) ≤ M_star).trans hMs_4x
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlp
    push_cast at hlp ⊢; nlinarith [Real.log_two_lt_d9]
  have hsq : ((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ^ 2 ≤ 16 * (Real.log x) ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlogN2_le 2).trans_eq (by ring)
  have h23 : ((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q₀ + 1 : ℕ) : ℝ) ≤
      48 * (Real.log x) ^ 3 :=
    (mul_le_mul hsq hlogQ_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul hlogMstar_le h23 (by positivity) (by positivity)).trans_eq (by ring)

private lemma bilinear_piece_scale_le {P L_fac Core X : ℝ} (hP : P ≤ 288 * L_fac)
    (hL_nn : 0 ≤ L_fac) (hCore_nn : 0 ≤ Core) (hCore : Core ≤ 4 * X) {W : ℝ} (hW : 0 ≤ W) :
    64 * P * W * Core ≤ 73728 * X * (L_fac * W) := by
  have hstep1 : 64 * P * W ≤ 64 * (288 * L_fac) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hW
  exact (mul_le_mul hstep1 hCore hCore_nn (by positivity)).trans_eq (by ring)

/-! ### Unconditional prime-modulus Bombieri–Vinogradov theorems -/

/-- **Unconditional prime-modulus Bombieri–Vinogradov bound for `Chebyshev.maxPsiModError`** over
primes $p \in (P_0, Q_0]$ with $Q_0 \le \sqrt{x}$. -/
theorem sum_prime_Ioc_maxPsiModError_le {x : ℝ} (hx : 3 ≤ x) {P₀ Q₀ : ℕ}
    (hP₀ : 1 ≤ P₀) (hQ₀ : (Q₀ : ℝ) ≤ Real.sqrt x) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxPsiModError x p) ≤
      (2 ^ 20 : ℝ) * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 := by
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := by have : 3 ≤ N := Nat.le_floor hx; omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog3 : (1 : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  let w : ℝ := x ^ (1 / 20 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw20 : w ^ 20 = x := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw10 : w ^ 10 = Real.sqrt x := by
    rw [← show (w ^ 10) ^ 2 = x by rw [← pow_mul]; exact hw20, Real.sqrt_sq (by positivity)]
  have hw19 : w ^ 19 = x ^ (19 / 20 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  let U : ℕ := ⌊w ^ 4⌋₊ + 1
  have hU_le : (U : ℝ) ≤ 2 * w ^ 4 := floor_pow4_add_one_le hw1
  have hU1 : 1 ≤ U := Nat.succ_pos _
  let M_star : ℕ := max (U ^ 2) (N / U)
  have hlogN_le : Real.log N ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hN1) hNx
  let primesPQ := (Ioc P₀ Q₀).filter Nat.Prime
  let prim (p : ℕ) := (univ : Finset (DirichletCharacter ℂ p)).filter IsPrimitive
  have hshort_sum := sum_prime_vaughanShort_le N P₀ Q₀ U hw1 hw20 (by rwa [hw10]) hU_le hlog3
    hlogN_le
  let termA {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
    ∑ n ∈ Icc 1 (min N U), (vonMangoldt n : ℂ) * χ (n : ZMod p)
  let termC {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
    ∑ b ∈ Ioc U (min N (U ^ 2)), (vaughanWeightA (U : ℝ) (U : ℝ) b : ℂ) * χ (b : ZMod p) *
      ∑ m ∈ Icc 1 (N / b), χ (m : ZMod p)
  let termD {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
    ∑ m ∈ Ioc U N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
      (vaughanWeightB (U : ℝ) m : ℂ) * (vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod p)
  have hvaughan_pt : ∀ p ∈ primesPQ, maxPsiModError x p ≤
      (((p - 1 : ℕ) : ℝ)⁻¹) * Real.log N +
      (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p, (‖termA χ‖ + ‖vaughanTypeISum U U N χ‖) +
      (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p, ‖termC χ‖ +
      (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p, ‖termD χ‖ := by
    intro p hp
    refine (maxPsiModError_le_sum_primitive_of_prime (mem_filter.mp hp).2 x).trans ?_
    have hsum_chi : (∑ χ ∈ prim p, ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * χ (n : ZMod p)‖) ≤
        (∑ χ ∈ prim p, (‖termA χ‖ + ‖vaughanTypeISum U U N χ‖)) +
        (∑ χ ∈ prim p, ‖termC χ‖) + (∑ χ ∈ prim p, ‖termD χ‖) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      rw [vonMangoldt_sum_eq_vaughan U U N χ, show U * U = U ^ 2 by ring]
      exact (norm_add_le _ _).trans (add_le_add_left
        ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    have hmul := mul_le_mul_of_nonneg_left hsum_chi (by positivity : 0 ≤ (((p - 1 : ℕ) : ℝ)⁻¹))
    linarith only [hmul]
  let X₀ : ℝ := x / P₀ + w ^ 19 + (Q₀ : ℝ) * Real.sqrt x
  have hfac1 : 0 ≤ X₀ := by dsimp [X₀]; positivity
  have hlog_prod4 := nat_log_vaughan_prod_le hx hQ₀
  have hsqrt_NM : Real.sqrt ((N : ℝ) * M_star) ≤ 2 * w ^ 19 := by
    rw [hw19]; exact sqrt_mul_vaughanMax_le hx
  have hcore_le :
      (N : ℝ) / P₀ + 2 * Real.sqrt ((N : ℝ) * M_star) + (Q₀ : ℝ) * Real.sqrt N ≤ 4 * X₀ := by
    have h1 : (N : ℝ) / P₀ ≤ x / P₀ := div_le_div_of_nonneg_right hNx (Nat.cast_nonneg P₀)
    have h3 : (Q₀ : ℝ) * Real.sqrt N ≤ (Q₀ : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNx) (Nat.cast_nonneg Q₀)
    dsimp [X₀]
    linarith [h1, h3, hsqrt_NM, show 0 ≤ x / P₀ by positivity,
      show 0 ≤ (Q₀ : ℝ) * Real.sqrt x by positivity]
  have hS3_final : (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p, ‖termC χ‖) ≤
      73728 * X₀ * (Real.log x) ^ 7 := by
    refine (sum_prime_vaughanLongTypeI_le (P₀ := P₀) (Q₀ := Q₀) hP₀ hU1
      (by positivity : 0 ≤ Real.log x) hlogN_le).trans ?_
    rw [mul_assoc (64 : ℝ)]
    refine (bilinear_piece_scale_le hlog_prod4 (by positivity) (by positivity) hcore_le
      (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (Real.log x) ^ 4 * Real.log x = (Real.log x) ^ 5 by ring]
    exact pow_le_pow_right₀ hlog3 (by decide)
  have hS4_final : (∑ p ∈ primesPQ, (((p - 1 : ℕ) : ℝ)⁻¹) * ∑ χ ∈ prim p, ‖termD χ‖) ≤
      663552 * X₀ * (Real.log x) ^ 7 := by
    refine (sum_prime_vaughanLongTypeII_le (P₀ := P₀) (Q₀ := Q₀) hP₀ hU1 hN1 hlog3
      hlogN_le).trans ?_
    rw [mul_assoc (64 : ℝ)]
    exact (bilinear_piece_scale_le hlog_prod4 (by positivity) (by positivity) hcore_le
      (by positivity)).trans_eq (by ring)
  have hsum_all := Finset.sum_le_sum hvaughan_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have htot := hsum_all.trans (add_le_add (add_le_add hshort_sum hS3_final) hS4_final)
  rw [← hw19]
  refine htot.trans ?_
  have hw_le : w ^ 19 ≤ X₀ := by
    dsimp [X₀]
    linarith [show 0 ≤ x / P₀ by positivity, show 0 ≤ (Q₀ : ℝ) * Real.sqrt x by positivity]
  have h12 : 20 * w ^ 19 * (Real.log x) ^ 7 ≤ 20 * X₀ * (Real.log x) ^ 7 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (by norm_num)) (by positivity)
  have hlin : 20 * w ^ 19 * (Real.log x) ^ 7 + 73728 * X₀ * (Real.log x) ^ 7 +
      663552 * X₀ * (Real.log x) ^ 7 ≤ (20 + 73728 + 663552) * X₀ * (Real.log x) ^ 7 := by
    linarith only [h12]
  exact hlin.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (20 + 73728 + 663552 : ℝ) ≤ 2 ^ 20) hfac1)
    (by positivity))

/-- Existential-constant prime-modulus Bombieri–Vinogradov bound for `Chebyshev.maxPsiModError`. -/
theorem exists_sum_prime_Ioc_maxPsiModError_le :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 3 ≤ x → ∀ (P₀ Q₀ : ℕ), 1 ≤ P₀ → (Q₀ : ℝ) ≤ Real.sqrt x →
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxPsiModError x p) ≤
        C * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 :=
  ⟨2 ^ 20, by positivity, fun _ hx _ _ hP₀ hQ₀ ↦ sum_prime_Ioc_maxPsiModError_le hx hP₀ hQ₀⟩

/-- **Unconditional prime-modulus Bombieri–Vinogradov bound for `Chebyshev.maxThetaModError`** over
primes $p \in (P_0, Q_0]$ with $Q_0 \le \sqrt{x}$. -/
theorem sum_prime_Ioc_maxThetaModError_le {x : ℝ} (hx : 3 ≤ x) {P₀ Q₀ : ℕ}
    (hP₀ : 1 ≤ P₀) (hQ₀ : (Q₀ : ℝ) ≤ Real.sqrt x) :
    (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxThetaModError x p) ≤
      ((2 ^ 20 + 4 : ℝ)) * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) *
        (Real.log x) ^ 7 := by
  let primesPQ := (Ioc P₀ Q₀).filter Nat.Prime
  have hcard : (primesPQ.card : ℝ) ≤ Q₀ :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans ((Nat.card_Ioc P₀ Q₀).le.trans (Nat.sub_le _ _)))
  have hlog3 : (1 : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hl1_7 : Real.log x ≤ (Real.log x) ^ 7 := le_self_pow₀ hlog3 (by omega)
  have htail : (primesPQ.card : ℝ) * (4 * Real.sqrt x * Real.log x) ≤
      4 * ((Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 :=
    (mul_le_mul hcard (mul_le_mul_of_nonneg_left hl1_7 (by positivity)) (by positivity)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  calc (∑ p ∈ primesPQ, maxThetaModError x p)
      ≤ ∑ p ∈ primesPQ, (maxPsiModError x p + 4 * Real.sqrt x * Real.log x) :=
        Finset.sum_le_sum fun p hp ↦
          maxThetaModError_le_maxPsiModError_add (by linarith) (mem_filter.mp hp).2.one_lt.le
    _ = (∑ p ∈ primesPQ, maxPsiModError x p) +
          (primesPQ.card : ℝ) * (4 * Real.sqrt x * Real.log x) := by
        rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ 20 : ℝ) * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 +
          4 * ((Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 :=
        add_le_add (sum_prime_Ioc_maxPsiModError_le hx hP₀ hQ₀) htail
    _ ≤ ((2 ^ 20 + 4 : ℝ)) * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) *
          (Real.log x) ^ 7 := by
        nlinarith [show 0 ≤ x / P₀ by positivity,
          show 0 ≤ x ^ (19 / 20 : ℝ) from Real.rpow_nonneg (by linarith) _,
          show 0 ≤ (Real.log x) ^ 7 by positivity]

/-- Existential prime-modulus Bombieri–Vinogradov bound for `Chebyshev.maxThetaModError`. -/
theorem exists_sum_prime_Ioc_maxThetaModError_le :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 3 ≤ x → ∀ (P₀ Q₀ : ℕ), 1 ≤ P₀ → (Q₀ : ℝ) ≤ Real.sqrt x →
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxThetaModError x p) ≤
        C * (x / P₀ + x ^ (19 / 20 : ℝ) + (Q₀ : ℝ) * Real.sqrt x) * (Real.log x) ^ 7 :=
  ⟨2 ^ 20 + 4, by positivity, fun _ hx _ _ hP₀ hQ₀ ↦ sum_prime_Ioc_maxThetaModError_le hx hP₀ hQ₀⟩

/-- Generic transfer from a three-term prime-modulus Bombieri–Vinogradov bound on $(P_0, Q_0]$ to
an arbitrary polylogarithmic saving on $(\log x)^B < p \le \sqrt{x} / (\log x)^B$. -/
theorem exists_sum_prime_rpow_window_le_of_sum_Ioc_le {E : ℝ → ℕ → ℝ}
    (hE_nn : ∀ x p, 0 ≤ E x p) {K : ℝ} (hK : 0 < K)
    (hbv : ∀ (x : ℝ), 3 ≤ x → ∀ (P₀ Q₀ : ℕ), 1 ≤ P₀ → (Q₀ : ℝ) ≤ Real.sqrt x →
      (∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, E x p) ≤
        K * (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) * (Real.log x) ^ 7)
    (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        E x p) ≤ C * x / (Real.log x) ^ A := by
  let m : ℕ := ⌈A + 7⌉₊ + 1
  have hm_ge : A + 7 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil (A + 7)]
  let C₀ : ℝ := (20 : ℝ) ^ m * (m.factorial : ℝ)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let B : ℝ := A + 7
  refine ⟨B, by positivity, ⟨K * (3 + C₀), by positivity, fun x hx ↦ ?_⟩⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlog_pos : 0 < Real.log x := by linarith
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlog1 (by positivity)
  let P₀ : ℕ := max 1 ⌊(Real.log x) ^ B⌋₊
  let Q₀ : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have hP₀_1 : 1 ≤ P₀ := le_max_left _ _
  have hQ₀_le_div : (Q₀ : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B := Nat.floor_le (by positivity)
  have hQ₀_sqrt : (Q₀ : ℝ) ≤ Real.sqrt x :=
    hQ₀_le_div.trans (div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
  have hsub : (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B) ⊆
      (Ioc P₀ Q₀).filter Nat.Prime := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨_, hpr, hgt, hle⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt hpr.one_lt ?_, Nat.le_floor hle⟩, hpr⟩
    by_contra hc
    exact absurd (hgt.trans_le ((Nat.cast_le.mpr (not_lt.mp hc)).trans
      (Nat.floor_le (by positivity)))) (lt_irrefl _)
  have hP₀_ge : (Real.log x) ^ B / 2 ≤ (P₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((Real.log x) ^ B),
      show (⌊(Real.log x) ^ B⌋₊ : ℝ) ≤ P₀ from Nat.cast_le.mpr (le_max_right _ _),
      show (1 : ℝ) ≤ P₀ from Nat.one_le_cast.mpr hP₀_1]
  have hB_split : (Real.log x) ^ B = (Real.log x) ^ A * (Real.log x) ^ 7 := by
    dsimp [B]; rw [Real.rpow_add hlog_pos]; norm_cast
  have ht1 : x / (P₀ : ℝ) * (Real.log x) ^ 7 ≤ 2 * x / (Real.log x) ^ A := by
    have hdiv : x / (P₀ : ℝ) ≤ 2 * x / (Real.log x) ^ B :=
      (div_le_div_iff₀ (Nat.cast_pos.mpr hP₀_1) (by positivity)).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by rw [hB_split]; field_simp)
  have ht2 : x ^ (19 / 20 : ℝ) * (Real.log x) ^ 7 ≤ C₀ * x / (Real.log x) ^ A := by
    have hpow_le : (Real.log x) ^ B ≤ (Real.log x) ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
    have hexp : ((Real.log x / 20) ^ m) / (m.factorial : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log x / 20) (by positivity) m
      rwa [show Real.exp (Real.log x / 20) = x ^ (1 / 20 : ℝ) by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring] at h1
    have hlog_m : (Real.log x) ^ m ≤ C₀ * x ^ (1 / 20 : ℝ) := by
      rw [div_pow] at hexp
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h2 := (div_le_iff₀ (by positivity)).mp ((div_le_iff₀ hfac_pos).mp hexp)
      linarith [show x ^ (1 / 20 : ℝ) * (m.factorial : ℝ) * (20 : ℝ) ^ m = C₀ * x ^ (1 / 20 : ℝ) by
        dsimp [C₀]; ring]
    have hx_split : x ^ (19 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    calc x ^ (19 / 20 : ℝ) * (Real.log x) ^ 7 * (Real.log x) ^ A
        = x ^ (19 / 20 : ℝ) * (Real.log x) ^ B := by rw [hB_split]; ring
      _ ≤ x ^ (19 / 20 : ℝ) * (C₀ * x ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hlog_m) (by positivity)
      _ = C₀ * x := by rw [mul_left_comm, hx_split]
  have ht3 : (Q₀ : ℝ) * Real.sqrt x * (Real.log x) ^ 7 ≤ x / (Real.log x) ^ A :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ₀_le_div (Real.sqrt_nonneg x))
      (by positivity)).trans_eq (by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx_pos.le, hB_split]; field_simp)
  calc (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        E x p)
      ≤ ∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, E x p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hE_nn x p
    _ ≤ K * (x / P₀ + x ^ (19 / 20 : ℝ) + Q₀ * Real.sqrt x) * (Real.log x) ^ 7 :=
        hbv x hx P₀ Q₀ hP₀_1 hQ₀_sqrt
    _ = K * (x / P₀ * (Real.log x) ^ 7 + x ^ (19 / 20 : ℝ) * (Real.log x) ^ 7 +
          (Q₀ : ℝ) * Real.sqrt x * (Real.log x) ^ 7) := by ring
    _ ≤ K * (2 * x / (Real.log x) ^ A + C₀ * x / (Real.log x) ^ A + x / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) hK.le
    _ = (K * (3 + C₀)) * x / (Real.log x) ^ A := by ring

/-- **Polylogarithmic-window prime-modulus Bombieri–Vinogradov theorem** for
`Chebyshev.maxPsiModError`. -/
theorem exists_sum_prime_rpow_window_maxPsiModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        maxPsiModError x p) ≤ C * x / (Real.log x) ^ A :=
  exists_sum_prime_rpow_window_le_of_sum_Ioc_le maxPsiModError_nonneg (by positivity)
    (fun _ hx _ _ hP hQ ↦ sum_prime_Ioc_maxPsiModError_le hx hP hQ) A hA

/-- **Polylogarithmic-window prime-modulus Bombieri–Vinogradov theorem** for
`Chebyshev.maxThetaModError`. -/
theorem exists_sum_prime_rpow_window_maxThetaModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
        maxThetaModError x p) ≤ C * x / (Real.log x) ^ A :=
  exists_sum_prime_rpow_window_le_of_sum_Ioc_le maxThetaModError_nonneg (by positivity)
    (fun _ hx _ _ hP hQ ↦ sum_prime_Ioc_maxThetaModError_le hx hP hQ) A hA

end Chebyshev
