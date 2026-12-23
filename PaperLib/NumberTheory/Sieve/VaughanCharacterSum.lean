module

public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Vaughan's Character-Sum Decomposition and Prime-Modulus Type I Bounds

Building on `PaperLib.NumberTheory.Analytic.VaughanIdentity`,
`PaperLib.NumberTheory.Analytic.PolyaVinogradov`, and
`PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`, this module establishes:

- Natural-cutoff support and tail identities for `ArithmeticFunction.vaughanWeightA` and
  `ArithmeticFunction.vaughanWeightB` together with pointwise Vaughan evaluation for $n > U$.
- Cumulative first and second divisor-moment bounds (`Nat.sum_Icc_card_divisors_le`,
  `Nat.sum_Icc_card_divisors_sq_le_two_mul`).
- Characterization of primitive Dirichlet characters modulo a prime
  (`DirichletCharacter.isPrimitive_iff_ne_one_of_prime`) and sharp prime-modulus Pólya–Vinogradov
  bounds (`DirichletCharacter.norm_sum_Icc_le_sqrt_mul_log_of_prime`,
  `DirichletCharacter.norm_sum_Icc_log_mul_le_of_prime`).
- Hyperbolic convolution twisting (`ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq`),
  Vaughan's short Type I character sum `DirichletCharacter.vaughanTypeISum`, the four-piece
  twisted von Mangoldt decomposition (`DirichletCharacter.vonMangoldt_sum_eq_vaughan`), and the
  prime-modulus short Type I bound (`DirichletCharacter.norm_vaughanTypeISum_le_mul_sqrt_mul_log`).

## Main declarations

- `ArithmeticFunction.vonMangoldt_apply_of_gt`,
  `ArithmeticFunction.vaughanWeightA_natCast_eq_zero_of_gt`,
  `ArithmeticFunction.abs_vaughanWeightA_le_log_nat`,
  `ArithmeticFunction.vaughanWeightB_eq_one_sub`.
- `Nat.sum_Icc_inv_le_one_add_log_two_mul`, `Nat.sum_Icc_card_divisors_le`,
  `Nat.sum_Icc_card_divisors_sq_le_two_mul`.
- `DirichletCharacter.isPrimitive_iff_ne_one_of_prime`,
  `DirichletCharacter.norm_sum_Icc_le_sqrt_mul_log_of_prime`,
  `DirichletCharacter.norm_sum_Icc_log_mul_le_of_prime`.
- `ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq`,
  `DirichletCharacter.vaughanTypeISum`, `DirichletCharacter.vonMangoldt_sum_eq_vaughan`,
  `DirichletCharacter.norm_vaughanTypeISum_le_mul_sqrt_mul_log`.
-/

public section

open Finset

namespace ArithmeticFunction

/-- Commuted convolution formula $a_{U,V} = \Lambda_{\le U} * \mu_{\le V}$ for
`ArithmeticFunction.vaughanWeightA`. -/
theorem vaughanWeightA_eq_mul_comm (U V : ℝ) :
    vaughanWeightA U V = vonMangoldtTrunc U * moebiusTrunc V := by
  rw [vaughanWeightA_def, mul_comm]

/-- Identity $b_V = 1 - \mu_{\le V} * \zeta$ for `ArithmeticFunction.vaughanWeightB`. -/
theorem vaughanWeightB_eq_one_sub (V : ℝ) :
    vaughanWeightB V = 1 - moebiusTrunc V * (zeta : ArithmeticFunction ℝ) := by
  rw [vaughanWeightB_def, moebiusRem_def, mul_sub, coe_zeta_mul_coe_moebius, mul_comm]

/-- Pointwise Vaughan identity for $n > U$, where the leading short term vanishes. -/
theorem vonMangoldt_apply_of_gt (U V : ℝ) {n : ℕ} (hn : U < (n : ℝ)) :
    vonMangoldt n =
      (moebiusTrunc V * ArithmeticFunction.log) n -
        (vaughanWeightA U V * (zeta : ArithmeticFunction ℝ)) n +
        (vonMangoldtRem U * vaughanWeightB V) n := by
  have h := DFunLike.congr_fun (vonMangoldt_eq_vaughan_decomp U V) n
  rw [mul_comm (vaughanWeightB V) (vonMangoldtRem U)] at h
  simp only [add_apply, sub_apply, vonMangoldtTrunc_apply, not_le.mpr hn, ↓reduceIte] at h
  linarith

/-- For all natural cutoffs $U, V \in \mathbb{N}$ (including $0$), $a_{U,V}(b) = 0$ whenever
$U V < b$. -/
theorem vaughanWeightA_natCast_eq_zero_of_gt {U V b : ℕ} (hb : U * V < b) :
    vaughanWeightA (U : ℝ) (V : ℝ) b = 0 := by
  rw [vaughanWeightA_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hprod : x.1 * x.2 = b := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rcases eq_or_ne x.1 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne x.2 0 with h2 | h2
  · simp [h2]
  rw [moebiusTrunc_apply, vonMangoldtTrunc_apply]
  split_ifs with hx1 hx2
  · exfalso
    have hx1' : x.1 ≤ V := Nat.cast_le.mp hx1
    have hx2' : x.2 ≤ U := Nat.cast_le.mp hx2
    exact hb.not_ge (hprod ▸ mul_comm U V ▸ Nat.mul_le_mul hx1' hx2')
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

/-- Pointwise logarithmic bound $|a_{U,V}(b)| \le \log b$ for all $U, V \in \mathbb{R}$ and
$b \in \mathbb{N}$ (with $\log 0 = 0$). -/
theorem abs_vaughanWeightA_le_log_nat (U V : ℝ) (b : ℕ) :
    |vaughanWeightA U V b| ≤ Real.log b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · exact abs_vaughanWeightA_le_log U V (Nat.pos_of_ne_zero hb0)

/-- Hyperbolic Fubini identity for a Dirichlet convolution $f * g$ twisted by a Dirichlet character
$\chi$ on $[1, N]$. -/
theorem sum_Icc_mul_dirichletCharacter_eq (f g : ArithmeticFunction ℝ) (N : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Icc 1 N, (((f * g) n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ∑ a ∈ Icc 1 N, (f a : ℂ) * χ (a : ZMod q) *
        ∑ b ∈ Icc 1 (N / a), (g b : ℂ) * χ (b : ZMod q) := by
  simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨_, ab⟩ _ ↦ ⟨ab.1, ab.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, a, b⟩ h
    rcases mem_sigma.mp h with ⟨hn, hab⟩
    dsimp at hn hab ⊢
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hprod; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hprod; omega
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha_pos, (Nat.le_mul_of_pos_right a hb_pos).trans
      (hprod.le.trans hnN)⟩, mem_Icc.mpr ⟨hb_pos, ?_⟩⟩
    rw [Nat.le_div_iff_mul_le ha_pos, mul_comm]; exact hprod.le.trans hnN
  · rintro ⟨n₁, a₁, b₁⟩ h₁ ⟨n₂, a₂, b₂⟩ h₂ heq
    simp only [Sigma.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have hp1 : a₁ * b₁ = n₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h₁).2).1
    have hp2 : a₁ * b₁ = n₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h₂).2).1
    subst hp1 hp2; rfl
  · rintro ⟨a, b⟩ h
    rcases mem_sigma.mp h with ⟨ha, hb⟩
    rcases mem_Icc.mp ha with ⟨ha1, _⟩
    rcases mem_Icc.mp hb with ⟨hb1, hb_div⟩
    have hab_le : a * b ≤ N := by rw [Nat.le_div_iff_mul_le ha1, mul_comm] at hb_div; exact hb_div
    have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    exact ⟨⟨a * b, (a, b)⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hab_pos, hab_le⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.pos_iff_ne_zero.mp hab_pos⟩⟩, rfl⟩
  · rintro ⟨n, a, b⟩ h
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    subst hprod; push_cast; rw [map_mul]; ring

end ArithmeticFunction

namespace Nat

/-- Harmonic sum bound $\sum_{d=1}^M d^{-1} \le 1 + \log(2 M)$ for $M \ge 1$. -/
theorem sum_Icc_inv_le_one_add_log_two_mul {M : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ Icc 1 M, (d : ℝ)⁻¹) ≤ 1 + Real.log (2 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  linarith [sum_Icc_inv_le_log_add_one hM, Real.log_le_log hM_pos (by linarith : (M : ℝ) ≤ 2 * M)]

/-- Cumulative first divisor moment $\sum_{m=1}^M \tau(m) \le M (1 + \log(2 M))$ for $M \ge 1$. -/
theorem sum_Icc_card_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ)) ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) := by
  have heq : (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ)) = ∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ) := by
    calc (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ))
        = ∑ m ∈ Icc 1 M, ∑ _d ∈ m.divisors, (1 : ℝ) := by simp
      _ = ∑ d ∈ Icc 1 M, ∑ _q ∈ Icc 1 (M / d), (1 : ℝ) :=
          sum_Icc_sum_divisors M fun _ _ ↦ (1 : ℝ)
      _ = ∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ) := by simp
  rw [heq]
  calc (∑ d ∈ Icc 1 M, ((M / d : ℕ) : ℝ))
      ≤ ∑ d ∈ Icc 1 M, (M : ℝ) * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum fun d _ ↦ by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = (M : ℝ) * ∑ d ∈ Icc 1 M, (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log_two_mul hM) (Nat.cast_nonneg M)

/-- Cumulative second divisor moment $\sum_{m=1}^M \tau(m)^2 \le M (1 + \log(2 M))^3$ for
$M \ge 1$. -/
theorem sum_Icc_card_divisors_sq_le_two_mul {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 2) ≤ (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbase := ArithmeticFunction.sum_Icc_card_divisors_sq_le hM1
  rw [Nat.floor_natCast] at hbase
  refine hbase.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (Nat.cast_nonneg M))
  · linarith [Real.log_nonneg hM1]
  · linarith [Real.log_le_log hM_pos (by linarith : (M : ℝ) ≤ 2 * M)]

end Nat

namespace DirichletCharacter

/-- Modulo a prime $p$, a Dirichlet character $\chi$ is primitive if and only if $\chi \ne 1$. -/
@[simp, grind =]
theorem isPrimitive_iff_ne_one_of_prime {R : Type*} [CommMonoidWithZero R] {p : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter R p) : χ.IsPrimitive ↔ χ ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.IsPrimitive]
  refine ⟨fun h hc ↦ ?_, fun hne ↦ ?_⟩
  · rw [hc, conductor_one] at h; exact hp.ne_one h.symm
  · rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp'
    · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hne
    · exact hp'

/-- The principal complex Dirichlet character modulo $3$ is not primitive. -/
theorem not_isPrimitive_one_mod_three : ¬ (1 : DirichletCharacter ℂ 3).IsPrimitive := by
  rw [isPrimitive_iff_ne_one_of_prime Nat.prime_three]; exact not_not.mpr rfl

private lemma three_le_of_prime_of_ne_one {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : 3 ≤ p := by
  by_contra hlt
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have hx1 : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
  refine hχ (MulChar.ext fun x ↦ ?_)
  rw [hx1 x, Units.val_one, map_one, MulChar.one_apply isUnit_one]

private lemma sum_Icc_inv_half_prime_le_log {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ ≤ Real.log p := by
  have hodd : 2 * (p / 2) + 1 = p := by
    rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  have hstep : ∀ {a : ℕ}, 1 ≤ a →
      (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨ht0, ht1⟩ ↦ by
      have h1p : 1 + t ≠ 0 := by linarith
      have h1m : 1 - t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using (((hasDerivAt_id t).const_add 1).log h1p)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa [neg_div] using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m)
      have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p, h1m, hprod]; ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hg_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rcases Set.Ioo_subset_Icc_self ht with ⟨ht0, ht1⟩
          rw [(hg_deriv t ⟨ht0, ht1⟩).deriv]
          exact div_nonneg (by positivity) (by nlinarith)
    intro a ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    set t : ℝ := (2 * (a : ℝ))⁻¹
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩
    have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
    have hg0_val : g 0 = 0 := by simp [g]
    have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
      dsimp [g, t]
      have h2a_pos : (0 : ℝ) < 2 * a := by positivity
      have h1pt : 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) := by field_simp
      have h1mt : 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) := by field_simp
      rw [h1pt, h1mt, Real.log_div (by linarith) h2a_pos.ne',
        Real.log_div (by linarith) h2a_pos.ne']
      field_simp [ha_pos.ne']; ring
    linarith
  have htele : ∀ K : ℕ,
      ∑ a ∈ Icc 1 K, (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) =
        Real.log (2 * (K : ℝ) + 1) := fun K ↦ by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]
      ring_nf
  calc ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹
      ≤ ∑ a ∈ Icc 1 (p / 2), (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) :=
        Finset.sum_le_sum fun a ha ↦ hstep (mem_Icc.mp ha).1
    _ = Real.log (2 * ((p / 2 : ℕ) : ℝ) + 1) := htele (p / 2)
    _ = Real.log p := by exact_mod_cast congr_arg Real.log (by exact_mod_cast hodd)

private lemma norm_sum_Icc_stdAddChar_le_inv_sin {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, ZMod.stdAddChar ((n : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have hp2 : 2 ≤ p := by omega
  have htheta_pos : 0 < Real.pi * a / p := by
    have : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    have : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    positivity
  have htheta_lt : Real.pi * a / p < Real.pi := by
    have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    exact (div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) :=
    Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_lt
  have hreindex : ∑ n ∈ Icc 1 M, ZMod.stdAddChar ((n : ZMod p) * (a : ZMod p)) =
      ZMod.stdAddChar (a : ZMod p) * ∑ k ∈ range M, (ZMod.stdAddChar (a : ZMod p)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (· - 1) (fun n hn ↦ mem_range.mpr (by have := mem_Icc.mp hn; omega))
      (fun n₁ h₁ n₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun k hk ↦ ⟨k + 1, mem_Icc.mpr
        ⟨by omega, by have := mem_range.mp (mem_coe.mp hk); omega⟩, by dsimp⟩)
      fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1
    have hn_eq : (n : ZMod p) = 1 + ((n - 1 : ℕ) : ZMod p) := by
      nth_rw 1 [← Nat.add_sub_of_le hn1]; push_cast; ring
    rw [hn_eq]; ring
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := by
    intro h1
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1)
    have := Nat.le_of_dvd ha1 hdvd; omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ∀ x : ZMod p, ‖ZMod.stdAddChar x‖ = 1 := fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast x.val, ZMod.stdAddChar_coe,
      Int.cast_natCast,
      show 2 * ↑Real.pi * Complex.I * (↑(ZMod.val x) : ℂ) / ↑p =
        (((2 * Real.pi * ZMod.val x / p : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hreindex, norm_mul, hnorm1, one_mul, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ M - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

/-- **Sharp prime-modulus Pólya–Vinogradov inequality**: for every prime $p$, nonprincipal
Dirichlet character $\chi \ne 1$ modulo $p$, and $M \in \mathbb{N}$,
$\bigl\|\sum_{n=1}^M \chi(n)\bigr\| \le \sqrt{p}\,\log p$. -/
theorem norm_sum_Icc_le_sqrt_mul_log_of_prime {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, χ (n : ZMod p)‖ ≤ Real.sqrt p * Real.log p := by
  have hp3 : 3 ≤ p := three_le_of_prime_of_ne_one hp hχ
  have : NeZero p := ⟨hp.ne_zero⟩
  have hprim : χ.IsPrimitive := (isPrimitive_iff_ne_one_of_prime hp χ).mpr hχ
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hg_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt p := hprim.inv.norm_gaussSum
    (ZMod.isPrimitive_stdAddChar p)
  have hident : (∑ n ∈ Icc 1 M, χ (n : ZMod p)) * gaussSum χ⁻¹ e =
      ∑ a ∈ Icc 1 (p - 1), χ⁻¹ (a : ZMod p) * ∑ n ∈ Icc 1 M, e ((n : ZMod p) * (a : ZMod p)) := by
    have hpt (n : ℕ) : χ (n : ZMod p) * gaussSum χ⁻¹ e =
        ∑ x : ZMod p, χ⁻¹ x * e ((n : ZMod p) * x) := by
      have hgs := gaussSum_mulShift_of_isPrimitive e hprim.inv (n : ZMod p)
      rw [inv_inv] at hgs
      simpa [gaussSum, AddChar.mulShift_apply] using hgs.symm
    calc (∑ n ∈ Icc 1 M, χ (n : ZMod p)) * gaussSum χ⁻¹ e
        = ∑ n ∈ Icc 1 M, ∑ x : ZMod p, χ⁻¹ x * e ((n : ZMod p) * x) := by
          rw [Finset.sum_mul]; simp_rw [hpt]
      _ = ∑ x : ZMod p, χ⁻¹ x * ∑ n ∈ Icc 1 M, e ((n : ZMod p) * x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ range p, χ⁻¹ (a : ZMod p) * ∑ n ∈ Icc 1 M, e ((n : ZMod p) * (a : ZMod p)) := by
          refine Finset.sum_nbij ZMod.val (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
            (fun _ _ _ _ h ↦ ZMod.val_injective p h)
            (fun a ha ↦ ⟨(a : ZMod p), mem_coe.mpr (mem_univ _),
              ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp ha))⟩)
            fun _ _ ↦ by rw [ZMod.natCast_zmod_val]
      _ = _ := by
          have hr : range p = insert 0 (Icc 1 (p - 1)) := by
            ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
          rw [hr, sum_insert (by simp), Nat.cast_zero,
            DirichletCharacter.map_zero' χ⁻¹ (by omega)]
          simp
  have hsin_sum : ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤ p * Real.log p := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hsp : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
    have hup : ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
        ∑ b ∈ Icc 1 (p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
      have hbij : ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ =
          ∑ b ∈ Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * b / p))⁻¹ :=
        Finset.sum_nbij (p - ·) (fun a ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
          (fun a₁ h₁ a₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
          (fun b hb ↦ ⟨p - b, by simp only [mem_coe, mem_Icc] at hb ⊢; omega, by
            simp only [mem_coe, mem_Icc] at hb; dsimp; omega⟩)
          fun a ha ↦ by
            simp only [mem_Icc] at ha
            rw [show Real.pi * ((p - a : ℕ) : ℝ) / p = Real.pi - Real.pi * a / p by
              rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb ↦ by simp only [mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
      simp only [mem_Icc] at hb
      have hb0 : 0 ≤ Real.pi * b / p := by positivity
      have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
      have hbpi : Real.pi * b / p ≤ Real.pi := (div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])
      exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hb0 hbpi)
    have hjord : ∑ a ∈ Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
        ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := Finset.sum_le_sum fun a ha ↦ by
      simp only [mem_Icc] at ha
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
      have h2ap : 2 * (a : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
      have hx2 : Real.pi * a / p ≤ Real.pi / 2 :=
        (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
      have hs : 2 * (a : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
        linarith [Real.mul_le_sin (by positivity) hx2,
          show 2 / Real.pi * (Real.pi * a / p) = 2 * (a : ℝ) / p by field_simp [Real.pi_ne_zero]]
      simpa only [inv_div] using inv_anti₀ (by positivity) hs
    calc ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹
        = (∑ a ∈ Icc 1 (p / 2), _) + ∑ a ∈ Icc (p / 2 + 1) (p - 1), _ := by
          rw [hsp, Finset.sum_union hdisj]
      _ ≤ 2 * ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := by linarith
      _ = (p : ℝ) * ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (p : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_half_prime_le_log hp hp3) hp_pos.le
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  refine le_of_mul_le_mul_right ?_ hsqrt_pos
  calc ‖∑ n ∈ Icc 1 M, χ (n : ZMod p)‖ * Real.sqrt p
      = ‖(∑ n ∈ Icc 1 M, χ (n : ZMod p)) * gaussSum χ⁻¹ e‖ := by rw [norm_mul, hg_norm]
    _ ≤ ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ := by
        rw [hident]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [norm_mul]
        exact (mul_le_mul (DirichletCharacter.norm_le_one χ⁻¹ _)
          (norm_sum_Icc_stdAddChar_le_inv_sin (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 M)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ (p : ℝ) * Real.log p := hsin_sum
    _ = Real.sqrt p * Real.log p * Real.sqrt p := by
        nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring

/-- Logarithmically weighted character-sum bound modulo a prime $p$: for $\chi \ne 1 \pmod p$ and
$M \in \mathbb{N}$,
$\bigl\|\sum_{m=1}^M (\log m)\,\chi(m)\bigr\| \le 2 \sqrt{p}\,(\log p)(\log M)$. -/
theorem norm_sum_Icc_log_mul_le_of_prime {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, (Real.log m : ℂ) * χ (m : ZMod p)‖ ≤
      2 * Real.sqrt p * Real.log p * Real.log M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have hp3 : 3 ≤ p := three_le_of_prime_of_ne_one hp hχ
  have hprim : χ.IsPrimitive := (isPrimitive_iff_ne_one_of_prime hp χ).mpr hχ
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM0)
  have hpv := hprim.norm_sum_Icc_log_mul_le_polyaVinogradov hp.two_le hM1
  rw [Nat.floor_natCast] at hpv
  have hlogp1 : 1 ≤ Real.log p :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hp3))
  refine hpv.trans ?_
  have h12 : 1 + Real.log p ≤ 2 * Real.log p := by linarith
  calc Real.sqrt p * (1 + Real.log p) * Real.log M
      ≤ Real.sqrt p * (2 * Real.log p) * Real.log M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg _)) (Real.log_natCast_nonneg M)
    _ = 2 * Real.sqrt p * Real.log p * Real.log M := by ring

private lemma sum_Icc_eq_sum_Icc_min_of_gt_eq_zero {M : Type*} [AddCommMonoid M]
    {N K : ℕ} {f : ℕ → M} (hf : ∀ n, K < n → f n = 0) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Icc 1 (min N K), f n :=
  (Finset.sum_subset (Icc_subset_Icc_right (min_le_left _ _)) fun n hn hnot ↦
    hf n (by simp only [mem_Icc] at hn hnot; omega)).symm

private lemma sum_Icc_eq_sum_Ioc_of_le_eq_zero {M : Type*} [AddCommMonoid M]
    {N K : ℕ} {f : ℕ → M} (hf : ∀ n, n ≤ K → f n = 0) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Ioc K N, f n :=
  (Finset.sum_subset (fun n hn ↦ by simp only [mem_Ioc, mem_Icc] at hn ⊢; omega) fun n hn hnot ↦
    hf n (by simp only [mem_Icc, mem_Ioc] at hn hnot; omega)).symm

/-- Short logarithmically weighted Vaughan Type I character sum $S_{\mathrm{I}}(U, V, N; \chi)$. -/
noncomputable def vaughanTypeISum (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ a ∈ Icc 1 (min N V), ((ArithmeticFunction.moebius a : ℤ) : ℂ) * χ (a : ZMod q) *
      ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod q)) -
    (∑ b ∈ Icc 1 (min N U),
      (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod q) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q))

/-- Definitional unfolding of `DirichletCharacter.vaughanTypeISum`. -/
theorem vaughanTypeISum_def (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    vaughanTypeISum U V N χ =
      (∑ a ∈ Icc 1 (min N V), ((ArithmeticFunction.moebius a : ℤ) : ℂ) * χ (a : ZMod q) *
          ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod q)) -
        (∑ b ∈ Icc 1 (min N U),
          (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod q) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q)) := by rfl

/-- At cutoff $N = 0$, `DirichletCharacter.vaughanTypeISum` vanishes. -/
@[simp, grind =] theorem vaughanTypeISum_zero_third (U V : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : vaughanTypeISum U V 0 χ = 0 := by
  simp [vaughanTypeISum_def]

/-- **Twisted four-term Vaughan character-sum identity** on $[1, N]$. -/
theorem vonMangoldt_sum_eq_vaughan (U V N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      (∑ n ∈ Icc 1 (min N U), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
        vaughanTypeISum U V N χ -
        (∑ b ∈ Ioc U (min N (U * V)),
          (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod q) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q)) +
        (∑ m ∈ Ioc V N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
          (ArithmeticFunction.vaughanWeightB (V : ℝ) m : ℂ) *
            (ArithmeticFunction.vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod q)) := by
  have hpt : ∀ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
      (ArithmeticFunction.vonMangoldtTrunc (U : ℝ) n : ℂ) * χ (n : ZMod q) +
      (((ArithmeticFunction.moebiusTrunc (V : ℝ) * ArithmeticFunction.log) n : ℝ) : ℂ) *
        χ (n : ZMod q) -
      (((ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ (n : ZMod q) +
      (((ArithmeticFunction.vaughanWeightB (V : ℝ) *
        ArithmeticFunction.vonMangoldtRem (U : ℝ)) n : ℝ) : ℂ) * χ (n : ZMod q) := fun n _ ↦ by
    have h4 := DFunLike.congr_fun
      (ArithmeticFunction.vonMangoldt_eq_vaughan_decomp (U : ℝ) (V : ℝ)) n
    simp only [add_apply, sub_apply] at h4
    rw [h4]; push_cast; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have ht1 : (∑ n ∈ Icc 1 N,
      (ArithmeticFunction.vonMangoldtTrunc (U : ℝ) n : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Icc 1 (min N U), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) := by
    rw [sum_Icc_eq_sum_Icc_min_of_gt_eq_zero (K := U) fun n hn ↦ by
      simp [ArithmeticFunction.vonMangoldtTrunc_apply, Nat.cast_le, not_le.mpr hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by
      simp [ArithmeticFunction.vonMangoldtTrunc_apply, Nat.cast_le,
        (mem_Icc.mp hn).2.trans (min_le_right _ _)]
  have ht2 : (∑ n ∈ Icc 1 N,
      (((ArithmeticFunction.moebiusTrunc (V : ℝ) * ArithmeticFunction.log) n : ℝ) : ℂ) *
        χ (n : ZMod q)) =
      ∑ a ∈ Icc 1 (min N V), ((ArithmeticFunction.moebius a : ℤ) : ℂ) * χ (a : ZMod q) *
        ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod q) := by
    rw [ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq,
      sum_Icc_eq_sum_Icc_min_of_gt_eq_zero (K := V) fun a ha ↦ by
        simp [ArithmeticFunction.moebiusTrunc_apply, Nat.cast_le, not_le.mpr ha]]
    exact Finset.sum_congr rfl fun a ha ↦ by
      simp [ArithmeticFunction.moebiusTrunc_apply, Nat.cast_le,
        (mem_Icc.mp ha).2.trans (min_le_right _ _), ArithmeticFunction.log_apply]
  have ht3 : (∑ n ∈ Icc 1 N,
      (((ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ (n : ZMod q)) =
      (∑ b ∈ Icc 1 (min N U),
        (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod q) *
          ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q)) +
      (∑ b ∈ Ioc U (min N (U * V)),
        (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod q) *
          ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q)) := by
    rw [ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq]
    have hzeta : ∀ b ∈ Icc 1 N,
        (∑ m ∈ Icc 1 (N / b),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)) =
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod q) := fun _ _ ↦
      Finset.sum_congr rfl fun m hm ↦ by
        simp [ArithmeticFunction.zeta_apply, Nat.ne_of_gt (mem_Icc.mp hm).1]
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hzeta a ha],
      sum_Icc_eq_sum_Icc_min_of_gt_eq_zero (K := U * V) fun b hb ↦ by
        rw [ArithmeticFunction.vaughanWeightA_natCast_eq_zero_of_gt hb]; simp]
    by_cases hV0 : V = 0
    · subst hV0
      rw [mul_zero, _root_.min_zero, Icc_eq_empty_of_lt Nat.zero_lt_one,
        Ioc_eq_empty (Nat.not_lt_zero U), sum_empty, add_zero]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [ArithmeticFunction.vaughanWeightA_natCast_eq_zero_of_gt
        (by have := (mem_Icc.mp hb).1; omega : U * 0 < b)]; simp
    · have hsp2 : Icc 1 (min N (U * V)) = Icc 1 (min N U) ∪ Ioc (min N U) (min N (U * V)) := by
        have := min_le_min_left N (Nat.le_mul_of_pos_right U (Nat.pos_of_ne_zero hV0))
        ext b; simp only [mem_Icc, mem_union, mem_Ioc]; omega
      rw [hsp2, Finset.sum_union (Finset.disjoint_left.mpr fun b h1 h2 ↦ by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega)]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext b; simp only [mem_Ioc]; omega
  have ht4 : (∑ n ∈ Icc 1 N,
      (((ArithmeticFunction.vaughanWeightB (V : ℝ) *
        ArithmeticFunction.vonMangoldtRem (U : ℝ)) n : ℝ) : ℂ) * χ (n : ZMod q)) =
      ∑ m ∈ Ioc V N, ∑ r ∈ (Ioc U N).filter (fun r ↦ m * r ≤ N),
        (ArithmeticFunction.vaughanWeightB (V : ℝ) m : ℂ) *
          (ArithmeticFunction.vonMangoldt r : ℂ) * χ ((m * r : ℕ) : ZMod q) := by
    rw [ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq,
      sum_Icc_eq_sum_Ioc_of_le_eq_zero (K := V) fun m hm ↦ by
        rw [ArithmeticFunction.vaughanWeightB_eq_zero_of_le (Nat.cast_le.mpr hm)]; simp]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : 0 < m := by have := (mem_Ioc.mp hm).1; omega
    rw [Finset.mul_sum, sum_Icc_eq_sum_Ioc_of_le_eq_zero (K := U) fun r hr ↦ by
      simp [ArithmeticFunction.vonMangoldtRem_apply, not_lt.mpr (Nat.cast_le.mpr hr)]]
    have hr_dom : Ioc U (N / m) = (Ioc U N).filter (fun r ↦ m * r ≤ N) := by
      ext r; simp only [mem_Ioc, mem_filter, Nat.le_div_iff_mul_le hm_pos, mul_comm r m]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (Nat.le_mul_of_pos_left r hm_pos).trans h2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hr_dom]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrU : (U : ℝ) < r := Nat.cast_lt.mpr (mem_Ioc.mp (mem_filter.mp hr).1).1
    rw [ArithmeticFunction.vonMangoldtRem_apply, ite_eq_left hrU, Nat.cast_mul, map_mul]; ring
  rw [ht1, ht2, ht3, ht4, vaughanTypeISum_def]; ring

/-- **Short Type I Pólya–Vinogradov bound** modulo a prime $p$: for $\chi \ne 1 \pmod p$ and
$N, U, V \in \mathbb{N}$,
$\|S_{\mathrm{I}}(U, V, N; \chi)\| \le (2 V + U)(\log N)(\sqrt{p}\,\log p)$. -/
theorem norm_vaughanTypeISum_le_mul_sqrt_mul_log {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (N U V : ℕ) :
    ‖vaughanTypeISum U V N χ‖ ≤
      (2 * (V : ℝ) + U) * Real.log N * (Real.sqrt p * Real.log p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [vaughanTypeISum_def]
  have hlogN_nn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hb1 : ‖∑ a ∈ Icc 1 (min N V), ((ArithmeticFunction.moebius a : ℤ) : ℂ) * χ (a : ZMod p) *
      ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod p)‖ ≤
      2 * (V : ℝ) * Real.log N * (Real.sqrt p * Real.log p) := by
    calc ‖∑ a ∈ Icc 1 (min N V), ((ArithmeticFunction.moebius a : ℤ) : ℂ) * χ (a : ZMod p) *
          ∑ m ∈ Icc 1 (N / a), (Real.log m : ℂ) * χ (m : ZMod p)‖
        ≤ ∑ _a ∈ Icc 1 (min N V), (2 * Real.sqrt p * Real.log p * Real.log N) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hmu : ‖(ArithmeticFunction.moebius a : ℝ)‖ ≤ 1 := by
            rw [Real.norm_eq_abs, ← Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hcoef : ‖(ArithmeticFunction.moebius a : ℝ)‖ * ‖χ (a : ZMod p)‖ ≤ 1 :=
            (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans hmu
          have hpv := norm_sum_Icc_log_mul_le_of_prime hp hχ (N / a)
          have hlog_div : Real.log (N / a : ℕ) ≤ Real.log N := by
            rcases Nat.eq_zero_or_pos (N / a) with h0 | hpos
            · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogN_nn
            · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (Nat.div_le_self N a))
          exact (mul_le_mul hcoef hpv (norm_nonneg _) zero_le_one).trans
            ((one_mul _).trans_le (mul_le_mul_of_nonneg_left hlog_div (by positivity)))
      _ = ((min N V : ℕ) : ℝ) * (2 * Real.sqrt p * Real.log p * Real.log N) := by simp
      _ ≤ (V : ℝ) * (2 * Real.sqrt p * Real.log p * Real.log N) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N V)) (by positivity)
      _ = 2 * (V : ℝ) * Real.log N * (Real.sqrt p * Real.log p) := by ring
  have hb2 : ‖∑ b ∈ Icc 1 (min N U),
      (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod p) *
        ∑ m ∈ Icc 1 (N / b), χ (m : ZMod p)‖ ≤
      (U : ℝ) * Real.log N * (Real.sqrt p * Real.log p) := by
    calc ‖∑ b ∈ Icc 1 (min N U),
          (ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b : ℂ) * χ (b : ZMod p) *
            ∑ m ∈ Icc 1 (N / b), χ (m : ZMod p)‖
        ≤ ∑ _b ∈ Icc 1 (min N U), (Real.log N * (Real.sqrt p * Real.log p)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb1_le : 1 ≤ b := (mem_Icc.mp hb).1
          have hbN_le : b ≤ N := (mem_Icc.mp hb).2.trans (min_le_left _ _)
          have hc_le : |ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b| ≤ Real.log N :=
            (ArithmeticFunction.abs_vaughanWeightA_le_log (U : ℝ) (V : ℝ) hb1_le).trans
              (Real.log_le_log (Nat.cast_pos.mpr hb1_le) (Nat.cast_le.mpr hbN_le))
          have hcoef : |ArithmeticFunction.vaughanWeightA (U : ℝ) (V : ℝ) b| *
              ‖χ (b : ZMod p)‖ ≤ Real.log N :=
            (mul_le_of_le_one_right (abs_nonneg _)
              (DirichletCharacter.norm_le_one χ _)).trans hc_le
          exact mul_le_mul hcoef (norm_sum_Icc_le_sqrt_mul_log_of_prime hp hχ (N / b))
            (norm_nonneg _) hlogN_nn
      _ = ((min N U : ℕ) : ℝ) * (Real.log N * (Real.sqrt p * Real.log p)) := by simp
      _ ≤ (U : ℝ) * (Real.log N * (Real.sqrt p * Real.log p)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right N U)) (by positivity)
      _ = (U : ℝ) * Real.log N * (Real.sqrt p * Real.log p) := by ring
  exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

end DirichletCharacter
