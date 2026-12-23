module

public import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Maynard Simplex Step Weights and Product-Measure Concentration

This module constructs one-dimensional logarithmic step weights and symmetric Maynard simplex
tuple weights over squarefree $W$-coprime integers, and establishes product-measure concentration
bounds for the quadratic forms arising in multidimensional Selberg sieves under standard Lean
axioms.

## Main declarations

- `Nat.simplexStepWeight`: one-dimensional logarithmic step weight $f_{k,R}(u) \in [0, 1]$.
- `Nat.maynardSimplexTuple`: symmetric $k$-tuple weight $y_{k,W,R}(u)$ supported on squarefree
  $W$-coprime tuples with product $< R$.
- `Nat.exists_maynardSimplexTuple_concentration`: quantitative concentration and ratio lower bound
  for the diagonal Maynard sieve forms $D$ and $N_{\mathrm{diag}}$ when $d \ge 7$.
-/

public section

namespace Nat

/-! ### 1. One-dimensional logarithmic step weight -/

/-- One-dimensional logarithmic step weight for Maynard's simplex sieve tuple weights. -/
noncomputable def simplexStepWeight (k R u : ℕ) : ℝ :=
  if u = 0 then 0
  else if u = 1 then 1
  else if k < 2 ∨ R < 2 then 0
  else
    let A := 40 * k * ⌈Real.log (k : ℝ)⌉₊
    let j := ⌈(A : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊
    if j ≤ k - 1 then 1 / ((j : ℝ) + 1) else 0

/-- Definitional unfolding of `Nat.simplexStepWeight`. -/
theorem simplexStepWeight_def (k R u : ℕ) :
    simplexStepWeight k R u =
      if u = 0 then 0
      else if u = 1 then 1
      else if k < 2 ∨ R < 2 then 0
      else
        let A := 40 * k * ⌈Real.log (k : ℝ)⌉₊
        let j := ⌈(A : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊
        if j ≤ k - 1 then 1 / ((j : ℝ) + 1) else 0 := by
  rfl

/-- At $u = 0$, `Nat.simplexStepWeight k R 0` vanishes. -/
@[simp, grind =]
theorem simplexStepWeight_zero_right (k R : ℕ) : simplexStepWeight k R 0 = 0 := by
  simp [simplexStepWeight_def]

/-- At $u = 1$, `Nat.simplexStepWeight k R 1 = 1`. -/
@[simp, grind =]
theorem simplexStepWeight_one_right (k R : ℕ) : simplexStepWeight k R 1 = 1 := by
  simp [simplexStepWeight_def]

/-- Nonnegativity of `Nat.simplexStepWeight` for all $k, R, u \in \mathbb{N}$. -/
theorem simplexStepWeight_nonneg (k R u : ℕ) : 0 ≤ simplexStepWeight k R u := by
  rw [simplexStepWeight_def]; split_ifs <;> first | exact le_rfl | exact zero_le_one |
    (dsimp only; split_ifs <;> positivity)

/-- Upper bound `Nat.simplexStepWeight k R u ≤ 1` for all $k, R, u \in \mathbb{N}$. -/
theorem simplexStepWeight_le_one (k R u : ℕ) : simplexStepWeight k R u ≤ 1 := by
  rw [simplexStepWeight_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · dsimp only; split_ifs
    · exact div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤
        (⌈((40 * k * ⌈Real.log (k : ℝ)⌉₊ : ℕ) : ℝ) * Real.log (u : ℝ) /
          Real.log (R : ℝ)⌉₊ : ℝ) by positivity]) (by positivity)
    · exact zero_le_one

/-- Antitonicity of `Nat.simplexStepWeight k R u` in $u \ge 1$ whenever $R \ge 2$. -/
theorem simplexStepWeight_antitone {k R u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu : u₁ ≤ u₂) (hR : 2 ≤ R) :
    simplexStepWeight k R u₂ ≤ simplexStepWeight k R u₁ := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁_gt
  · rw [simplexStepWeight_one_right]; exact simplexStepWeight_le_one k R u₂
  · have hu₂_gt : 1 < u₂ := hu₁_gt.trans_le hu
    rw [simplexStepWeight_def k R u₂, simplexStepWeight_def k R u₁]
    simp only [show u₂ ≠ 0 by omega, show u₂ ≠ 1 by omega, show u₁ ≠ 0 by omega,
      show u₁ ≠ 1 by omega, ↓reduceIte]
    by_cases hkR : k < 2 ∨ R < 2
    · rw [ite_eq_left hkR, ite_eq_left hkR]
    · rw [ite_eq_right hkR, ite_eq_right hkR]
      set A := 40 * k * ⌈Real.log (k : ℝ)⌉₊
      have hlog_le : Real.log (u₁ : ℝ) ≤ Real.log (u₂ : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hu)
      have hj_le :
          ⌈(A : ℝ) * Real.log (u₁ : ℝ) / Real.log (R : ℝ)⌉₊ ≤
            ⌈(A : ℝ) * Real.log (u₂ : ℝ) / Real.log (R : ℝ)⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hlogR.le)
      split_ifs with hj₂ hj₁
      · exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hj_le 1)
      · exact absurd (hj_le.trans hj₂) hj₁
      · positivity
      · exact le_rfl

/-! ### 2. Symmetric Maynard simplex tuple weight -/

/-- Symmetric Maynard simplex tuple weight on `Fin k → ℕ` supported on squarefree $W$-coprime
products strictly below $R$. -/
noncomputable def maynardSimplexTuple (k W R : ℕ) (u : Fin k → ℕ) : ℝ :=
  if (∏ i, u i) < R ∧ Squarefree (∏ i, u i) ∧ (∏ i, u i).Coprime W then
    ∏ i, simplexStepWeight k R (u i)
  else 0

/-- Definitional unfolding of `Nat.maynardSimplexTuple`. -/
theorem maynardSimplexTuple_def (k W R : ℕ) (u : Fin k → ℕ) :
    maynardSimplexTuple k W R u =
      if (∏ i, u i) < R ∧ Squarefree (∏ i, u i) ∧ (∏ i, u i).Coprime W then
        ∏ i, simplexStepWeight k R (u i)
      else 0 := by
  rfl

/-- Support property of `Nat.maynardSimplexTuple`: any tuple with nonzero weight has product
$< R$, squarefree, and coprime to $W$. -/
theorem maynardSimplexTuple_support {k W R : ℕ} {u : Fin k → ℕ}
    (h : maynardSimplexTuple k W R u ≠ 0) :
    (∏ i, u i) < R ∧ Squarefree (∏ i, u i) ∧ (∏ i, u i).Coprime W := by
  rw [maynardSimplexTuple_def] at h; by_contra hc; exact h (ite_eq_right hc)

/-- Nonnegativity of `Nat.maynardSimplexTuple` for all $k, W, R$ and tuples $u$. -/
theorem maynardSimplexTuple_nonneg (k W R : ℕ) (u : Fin k → ℕ) :
    0 ≤ maynardSimplexTuple k W R u := by
  rw [maynardSimplexTuple_def]; split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg k R (u i)
  · exact le_rfl

/-- Upper bound `Nat.maynardSimplexTuple k W R u ≤ 1` for all $k, W, R$ and tuples $u$. -/
theorem maynardSimplexTuple_le_one (k W R : ℕ) (u : Fin k → ℕ) :
    maynardSimplexTuple k W R u ≤ 1 := by
  rw [maynardSimplexTuple_def]; split_ifs
  · exact Finset.prod_le_one₀ (fun i _ ↦ simplexStepWeight_nonneg k R (u i))
      fun i _ ↦ simplexStepWeight_le_one k R (u i)
  · exact zero_le_one

private lemma fin_prod_map_insertNth_eq_snoc {M : Type*} [CommMonoid M] {d : ℕ} (g : ℕ → M)
    (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    (∏ i : Fin (d + 1), g ((j.insertNth r₀ u' : Fin (d + 1) → ℕ) i)) =
      ∏ i : Fin (d + 1), g ((Fin.snoc u' r₀ : Fin (d + 1) → ℕ) i) := by
  let ins : Fin (d + 1) → ℕ := j.insertNth r₀ u'
  let sn : Fin (d + 1) → ℕ := Fin.snoc u' r₀
  change (∏ i : Fin (d + 1), g (ins i)) = ∏ i : Fin (d + 1), g (sn i)
  rw [Fin.prod_univ_succAbove (fun i ↦ g (ins i)) j,
    Fin.prod_univ_castSucc (fun i ↦ g (sn i))]
  simp [ins, sn, mul_comm]

/-- Coordinate-insertion symmetry of `Nat.maynardSimplexTuple`: inserting $r_0$ at any index $j$
gives the same weight as appending $r_0$ via `Fin.snoc`. -/
theorem maynardSimplexTuple_insertNth {d W R : ℕ} (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    maynardSimplexTuple (d + 1) W R (j.insertNth r₀ u') =
      maynardSimplexTuple (d + 1) W R (Fin.snoc u' r₀) := by
  have h1 := fin_prod_map_insertNth_eq_snoc id j r₀ u'
  dsimp only [id] at h1
  have h2 := fin_prod_map_insertNth_eq_snoc (simplexStepWeight (d + 1) R) j r₀ u'
  rw [maynardSimplexTuple_def, maynardSimplexTuple_def, h1, h2]

/-! ### 3. Product-measure concentration for Maynard simplex weights -/

section ConcentrationHelpers

private noncomputable def simplexGridA (k : ℕ) : ℕ := 40 * k * ⌈Real.log (k : ℝ)⌉₊

private noncomputable def xGrid (k R j : ℕ) : ℝ := (R : ℝ) ^ ((j : ℝ) / (simplexGridA k : ℝ))

private lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have hexp1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) (by nlinarith [Real.exp_pos 1])

private lemma simplexGridA_bounds {k : ℕ} (hk : 8 ≤ k) :
    (2 : ℝ) < Real.log (k : ℝ) ∧ 0 < simplexGridA k ∧
    40 * (k : ℝ) * Real.log (k : ℝ) ≤ (simplexGridA k : ℝ) ∧
    (simplexGridA k : ℝ) ≤ 80 * (k : ℝ) * Real.log (k : ℝ) := by
  have hlogk : (2 : ℝ) < Real.log (k : ℝ) :=
    two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hceil_ge : Real.log (k : ℝ) ≤ (⌈Real.log (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceil_pos : 0 < ⌈Real.log (k : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hceil_lt : (⌈Real.log (k : ℝ)⌉₊ : ℝ) < Real.log (k : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hcast : (simplexGridA k : ℝ) = 40 * (k : ℝ) * (⌈Real.log (k : ℝ)⌉₊ : ℝ) := by
    unfold simplexGridA; push_cast; ring
  exact ⟨hlogk, by unfold simplexGridA; positivity, by rw [hcast]; nlinarith,
    by rw [hcast]; nlinarith⟩

private lemma sum_Icc_succ_inv_bounds (d : ℕ) :
    Real.log ((d + 2 : ℕ) : ℝ) - 1 ≤ ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ∧
    ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ≤ Real.log ((d + 1 : ℕ) : ℝ) := by
  induction d with
  | zero =>
    have he : Finset.Icc 1 0 = ∅ := rfl
    rw [he, Finset.sum_empty]
    simp only [Nat.zero_add, Nat.cast_ofNat, Nat.cast_one, Real.log_one]
    exact ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)], le_rfl⟩
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := ((d + 1 : ℕ) : ℝ)
    set b : ℝ := ((d + 2 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hb_eq : ((d + 1 : ℕ) : ℝ) + 1 = b := by dsimp [b]; push_cast; ring
    have hc_eq : ((d + 1 + 2 : ℕ) : ℝ) = b + 1 := by dsimp [b]; push_cast; ring
    have hlow := Real.log_le_sub_one_of_pos (_root_.div_pos (by positivity : 0 < b + 1) hb)
    rw [Real.log_div (by positivity) hb.ne',
      show (b + 1) / b - 1 = 1 / b by field_simp [hb.ne']; ring] at hlow
    have hhigh := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne',
      show a / b - 1 = -(1 / b) by dsimp [a, b]; field_simp [hb.ne']; push_cast; ring] at hhigh
    rw [hb_eq, hc_eq]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma half_log_le_sum_Icc_succ_inv {d : ℕ} (hd : 7 ≤ d) :
    (1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) := by
  have hlog2 := (simplexGridA_bounds (k := d + 1) (by omega)).1
  have hmon : Real.log ((d + 1 : ℕ) : ℝ) ≤ Real.log ((d + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : d + 1 ≤ d + 2))
  linarith [(sum_Icc_succ_inv_bounds d).1]

private lemma sum_Icc_succ_inv_sq_le_sub (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((d : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    set a : ℝ := (d : ℝ) + 1
    set b : ℝ := ((d + 1 : ℕ) : ℝ) + 1
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hstep : 1 / b ^ 2 ≤ 1 / a - 1 / b := by
      rw [show 1 / a - 1 / b = 1 / (a * b) by field_simp [ha.ne', hb.ne']; linarith,
        div_le_div_iff₀ (_root_.pow_pos hb 2) (mul_pos ha hb)]
      nlinarith
    linarith

private lemma sum_chain_eq_add_sum_sdiff {α : Type*} [DecidableEq α] (F : ℕ → Finset α)
    (hmono : ∀ j, F j ⊆ F (j + 1)) (g : α → ℝ) (m : ℕ) :
    ∑ u ∈ F m, g u =
      (∑ u ∈ F 0, g u) + ∑ j ∈ Finset.Icc 1 m, ∑ u ∈ F j \ F (j - 1), g u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    linarith [Finset.sum_sdiff (f := g) (hmono m)]

private lemma ceil_log_ratio_le_iff {k R u j : ℕ} (hk : 8 ≤ k) (hR : 2 ≤ R) (hu : 2 ≤ u) :
    ⌈(simplexGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ j ↔
      u ≤ ⌊xGrid k R j⌋₊ := by
  have hA_pos : (0 : ℝ) < simplexGridA k := Nat.cast_pos.mpr (simplexGridA_bounds hk).2.1
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu_pos : (0 : ℝ) < u := by positivity
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hx_pos : 0 < xGrid k R j := Real.rpow_pos_of_pos hR_pos _
  rw [Nat.ceil_le, div_le_iff₀ hlogR,
    show (j : ℝ) * Real.log (R : ℝ) = (simplexGridA k : ℝ) * Real.log (xGrid k R j) by
      unfold xGrid; rw [Real.log_rpow hR_pos]; field_simp [hA_pos.ne'],
    mul_le_mul_iff_right₀ hA_pos, Real.log_le_log_iff hu_pos hx_pos, Nat.le_floor_iff hx_pos.le]

private lemma sqfreeCoprimeFinset_one_right (W : ℕ) : sqfreeCoprimeFinset W 1 = {1} := by
  ext u
  rw [mem_sqfreeCoprimeFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, h, _, _⟩ ↦ by omega,
    by rintro rfl; exact ⟨le_rfl, le_rfl, squarefree_one, Nat.coprime_one_left W⟩⟩

private lemma xGrid_mono {k R : ℕ} (hR : 1 ≤ R) {i j : ℕ} (hij : i ≤ j) :
    xGrid k R i ≤ xGrid k R j :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR)
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

private lemma xGrid_zero (k R : ℕ) : xGrid k R 0 = 1 := by simp [xGrid]

private lemma xGrid_d_le_R {d R : ℕ} (hd : 7 ≤ d) (hR : 2 ≤ xGrid (d + 1) R 1) :
    2 ≤ R ∧ ⌊xGrid (d + 1) R d⌋₊ ≤ R := by
  have hA_pos : 0 < simplexGridA (d + 1) := (simplexGridA_bounds (by omega)).2.1
  have hR2 : 2 ≤ R := by
    by_contra hlt
    rcases eq_or_ne R 0 with rfl | hR0
    · unfold xGrid at hR
      rw [Nat.cast_zero, Nat.cast_one,
        Real.zero_rpow (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hA_pos.ne'))] at hR
      linarith
    · obtain rfl : R = 1 := by omega
      unfold xGrid at hR; simp at hR
  have hd_le_A : d ≤ simplexGridA (d + 1) := by
    have hlog2 := (simplexGridA_bounds (k := d + 1) (by omega)).1
    have hceil_pos : 1 ≤ ⌈Real.log ((d + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    unfold simplexGridA; nlinarith
  have hxd_le : xGrid (d + 1) R d ≤ (R : ℝ) := by
    have h1 := xGrid_mono (k := d + 1) (R := R) (by omega) hd_le_A
    unfold xGrid at h1 ⊢
    rwa [div_self (Nat.cast_ne_zero.mpr hA_pos.ne'), Real.rpow_one] at h1
  exact ⟨hR2, (Nat.floor_mono hxd_le).trans_eq (Nat.floor_natCast R)⟩

private lemma simplexStepWeight_on_sdiff {d W R j u : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) (hj : j ∈ Finset.Icc 1 d)
    (hu : u ∈ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R j⌋₊ \
      sqfreeCoprimeFinset W ⌊xGrid (d + 1) R (j - 1)⌋₊) :
    simplexStepWeight (d + 1) R u = 1 / ((j : ℝ) + 1) ∧
    Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (j : ℝ) / (simplexGridA (d + 1) : ℝ) := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd⟩
  rcases Finset.mem_sdiff.mp hu with ⟨hu_in, hu_not⟩
  rw [mem_sqfreeCoprimeFinset_iff] at hu_in hu_not
  rcases hu_in with ⟨hu1, hu_le_j, hsq, hcop⟩
  have hu_gt_prev : ¬ u ≤ ⌊xGrid (d + 1) R (j - 1)⌋₊ := fun hle ↦ hu_not ⟨hu1, hle, hsq, hcop⟩
  have hx0_le : 1 ≤ ⌊xGrid (d + 1) R (j - 1)⌋₊ := by
    have h1 : (1 : ℝ) ≤ xGrid (d + 1) R (j - 1) := by
      rw [← xGrid_zero (d + 1) R]; exact xGrid_mono (by omega) (Nat.zero_le _)
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1)
  have hu2 : 2 ≤ u := by omega
  have hceil_le := (ceil_log_ratio_le_iff (by omega) hR2 hu2).mpr hu_le_j
  have hA_pos : (0 : ℝ) < simplexGridA (d + 1) :=
    Nat.cast_pos.mpr (simplexGridA_bounds (by omega)).2.1
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
  have hceil_eq :
      ⌈(simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ = j := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have hlogu : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu2)
      have hge1 : 1 ≤ ⌈(simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (by positivity)
      omega
    · have hnot_le :
          ¬ ⌈(simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ j - 1 :=
        fun hle ↦ hu_gt_prev ((ceil_log_ratio_le_iff (by omega) hR2 hu2).mp hle)
      omega
  refine ⟨?_, ?_⟩
  · rw [simplexStepWeight_def]
    simp only [show u ≠ 0 by omega, show u ≠ 1 by omega,
      show ¬ (d + 1 < 2 ∨ R < 2) by omega, ↓reduceIte]
    have hceil_eq' :
        ⌈((40 * (d + 1) * ⌈Real.log ((d + 1 : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) * Real.log (u : ℝ) /
          Real.log (R : ℝ)⌉₊ = j := hceil_eq
    rw [hceil_eq', Nat.add_sub_cancel, ite_eq_left hjd]
  · have h1 : (simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (j : ℝ) := by
      rw [← hceil_eq]; exact Nat.le_ceil _
    rw [div_le_div_iff₀ hlogR hA_pos]
    rwa [div_le_iff₀ hlogR, mul_comm (simplexGridA (d + 1) : ℝ)] at h1

private lemma simplexStepWeight_eq_zero_of_not_mem_top {d W R u : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1)
    (huR : u ∈ sqfreeCoprimeFinset W R)
    (hu_not : u ∉ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R d⌋₊) :
    simplexStepWeight (d + 1) R u = 0 := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  rw [mem_sqfreeCoprimeFinset_iff] at huR hu_not
  rcases huR with ⟨hu1, _, hsq, hcop⟩
  have hu_gt : ¬ u ≤ ⌊xGrid (d + 1) R d⌋₊ := fun hle ↦ hu_not ⟨hu1, hle, hsq, hcop⟩
  have hx0_le : 1 ≤ ⌊xGrid (d + 1) R d⌋₊ := by
    have h1 : (1 : ℝ) ≤ xGrid (d + 1) R d := by
      rw [← xGrid_zero (d + 1) R]; exact xGrid_mono (by omega) (Nat.zero_le _)
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1)
  have hnot_le :
      ¬ ⌈(simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ d :=
    fun hle ↦ hu_gt ((ceil_log_ratio_le_iff (by omega) hR2 (by omega)).mp hle)
  rw [simplexStepWeight_def]
  simp only [show u ≠ 0 by omega, show u ≠ 1 by omega,
    show ¬ (d + 1 < 2 ∨ R < 2) by omega, ↓reduceIte]
  change (if ⌈(simplexGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤
      (d + 1) - 1 then _ else 0) = 0
  rw [Nat.add_sub_cancel, ite_eq_right hnot_le]

private lemma sum_sqfreeCoprimeFinset_eq_one_add_sdiff {d W R : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) {g : ℕ → ℝ}
    (hg_zero : ∀ u ∈ sqfreeCoprimeFinset W R, simplexStepWeight (d + 1) R u = 0 → g u = 0) :
    ∑ u ∈ sqfreeCoprimeFinset W R, g u =
      g 1 + ∑ j ∈ Finset.Icc 1 d,
        ∑ u ∈ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R j⌋₊ \
          sqfreeCoprimeFinset W ⌊xGrid (d + 1) R (j - 1)⌋₊, g u := by
  obtain ⟨hR2, htop_le⟩ := xGrid_d_le_R hd hR_grid
  let F : ℕ → Finset ℕ := fun j ↦ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R j⌋₊
  have hred : ∑ u ∈ sqfreeCoprimeFinset W R, g u = ∑ u ∈ F d, g u :=
    (Finset.sum_subset (sqfreeCoprimeFinset_mono htop_le) fun u huR hu_not ↦
      hg_zero u huR (simplexStepWeight_eq_zero_of_not_mem_top hd hR_grid huR hu_not)).symm
  have hmono : ∀ j, F j ⊆ F (j + 1) := fun j ↦
    sqfreeCoprimeFinset_mono (Nat.floor_mono (xGrid_mono (by omega) (Nat.le_succ j)))
  have hF0 : F 0 = {1} := by
    dsimp [F]; rw [xGrid_zero, Nat.floor_one, sqfreeCoprimeFinset_one_right]
  rw [hred, sum_chain_eq_add_sum_sdiff F hmono g d, hF0, Finset.sum_singleton]

private lemma sum_sdiff_inv_totient_eq_sub {d W R j : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) (hj : 1 ≤ j) :
    (∑ u ∈ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R j⌋₊ \
        sqfreeCoprimeFinset W ⌊xGrid (d + 1) R (j - 1)⌋₊, (u.totient : ℝ)⁻¹) =
      sqfreeTotientSum W (xGrid (d + 1) R j) -
        sqfreeTotientSum W (xGrid (d + 1) R (j - 1)) := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  have hs := Finset.sum_sdiff (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
    (sqfreeCoprimeFinset_mono (W := W)
      (Nat.floor_mono (xGrid_mono (k := d + 1) (R := R) (by omega) (by omega : j - 1 ≤ j))))
  rw [sqfreeTotientSum_def, sqfreeTotientSum_def]; linarith

private noncomputable def mu1Weight (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R, simplexStepWeight k R u / (u.totient : ℝ)

private noncomputable def mu2Weight (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R, (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)

private noncomputable def muLogWeight (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R,
    (Real.log (u : ℝ) / Real.log (R : ℝ)) * (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)

private lemma xGrid_totient_diff_bounds {d W R j : ℕ} {K_W : ℝ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) (hj : 1 ≤ j)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hLA : 20 * K_W + 20 ≤
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (simplexGridA (d + 1) : ℝ)) :
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    let A : ℝ := (simplexGridA (d + 1) : ℝ)
    let Δ := sqfreeTotientSum W (xGrid (d + 1) R j) -
      sqfreeTotientSum W (xGrid (d + 1) R (j - 1))
    (9 / 10 : ℝ) * (L / A) ≤ Δ ∧ Δ ≤ (11 / 10 : ℝ) * (L / A) := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  have hR_pos : (0 : ℝ) < R := by positivity
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  set A : ℝ := (simplexGridA (d + 1) : ℝ)
  have hx_ge1 : ∀ m : ℕ, 1 ≤ xGrid (d + 1) R m := fun m ↦ by
    rw [← xGrid_zero (d + 1) R]; exact xGrid_mono (by omega) (Nat.zero_le m)
  have hlog_x : ∀ m : ℕ, (W.totient : ℝ) / (W : ℝ) * Real.log (xGrid (d + 1) R m) =
      (m : ℝ) * (L / A) := fun m ↦ by dsimp [L, A]; unfold xGrid; rw [Real.log_rpow hR_pos]; ring
  have hb1 := hKW (xGrid (d + 1) R j) (hx_ge1 j)
  have hb2 := hKW (xGrid (d + 1) R (j - 1)) (hx_ge1 (j - 1))
  rw [hlog_x j, abs_le] at hb1
  rw [hlog_x (j - 1), Nat.cast_sub hj, Nat.cast_one, abs_le] at hb2
  dsimp only; constructor <;> linarith

private lemma one_dim_moment_bounds {d W R : ℕ} {K_W : ℝ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) (hKW_pos : 0 < K_W)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hLA : 20 * K_W + 20 ≤
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (simplexGridA (d + 1) : ℝ)) :
    let k := d + 1
    let A : ℝ := (simplexGridA k : ℝ)
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
    sqfreeTotientSum W (R : ℝ) ≤ 2 * L ∧
    (Real.log (k : ℝ) / (3 * A)) * L ≤ mu1Weight W k R ∧
    (1 / (5 * A)) * L ≤ mu2Weight W k R ∧
    mu2Weight W k R ≤ (2 / A) * L ∧
    muLogWeight W k R ≤ (1 / (4 * (k : ℝ))) * mu2Weight W k R := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  obtain ⟨hlogk, hA_pos_nat, hA_low, _⟩ := simplexGridA_bounds (k := d + 1) (by omega)
  set k := d + 1
  set A : ℝ := (simplexGridA k : ℝ)
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA_pos_nat
  have hA_pos : 0 < A := by positivity
  have hLA_pos : 0 < L / A := by linarith
  have hL_ge : (20 * K_W + 20) * A ≤ L := (le_div_iff₀ hA_pos).mp hLA
  have hS_bound : (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
      sqfreeTotientSum W (R : ℝ) ≤ 2 * L := by
    have hb := abs_le.mp (hKW (R : ℝ) (by exact_mod_cast (by omega : 1 ≤ R)))
    have hK_le : K_W ≤ (1 / 20 : ℝ) * L := by nlinarith
    exact ⟨by linarith, by linarith⟩
  let Sdiff : ℕ → Finset ℕ := fun j ↦
    sqfreeCoprimeFinset W ⌊xGrid k R j⌋₊ \ sqfreeCoprimeFinset W ⌊xGrid k R (j - 1)⌋₊
  let Δ : ℕ → ℝ := fun j ↦
    sqfreeTotientSum W (xGrid k R j) - sqfreeTotientSum W (xGrid k R (j - 1))
  have hΔ_bounds : ∀ j ∈ Finset.Icc 1 d,
      (9 / 10 : ℝ) * (L / A) ≤ Δ j ∧ Δ j ≤ (11 / 10 : ℝ) * (L / A) := fun j hj ↦
    xGrid_totient_diff_bounds hd hR_grid (Finset.mem_Icc.mp hj).1 hKW hLA
  have hmu1 : (Real.log (k : ℝ) / (3 * A)) * L ≤ mu1Weight W k R := by
    unfold mu1Weight
    rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
      change simplexStepWeight k R u = 0 at hz; simp [hz])]
    simp only [simplexStepWeight_one_right, totient_one, Nat.cast_one, div_one]
    have hinner : ∀ j ∈ Finset.Icc 1 d,
        (∑ u ∈ Sdiff j, simplexStepWeight k R u / (u.totient : ℝ)) =
          (1 / ((j : ℝ) + 1)) * Δ j := fun j hj ↦ by
      have hterm : ∀ u ∈ Sdiff j, simplexStepWeight k R u / (u.totient : ℝ) =
          (1 / ((j : ℝ) + 1)) * (u.totient : ℝ)⁻¹ := fun u hu ↦ by
        rw [(simplexStepWeight_on_sdiff hd hR_grid hj hu).1, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
    change _ ≤ (1 : ℝ) + ∑ j ∈ Finset.Icc 1 d,
      ∑ u ∈ Sdiff j, simplexStepWeight k R u / (u.totient : ℝ)
    rw [Finset.sum_congr rfl hinner]
    have hsum_low : (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1)) * ((9 / 10 : ℝ) * (L / A)) ≤
        ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1)) * Δ j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΔ_bounds j hj).1 (by positivity)
    have hprod_harm := mul_le_mul_of_nonneg_right (half_log_le_sum_Icc_succ_inv hd)
      (by positivity : 0 ≤ (9 / 10 : ℝ) * (L / A))
    have halg : (Real.log (k : ℝ) / (3 * A)) * L ≤
        1 + ((1 / 2 : ℝ) * Real.log (k : ℝ)) * ((9 / 10 : ℝ) * (L / A)) := by
      rw [show (Real.log (k : ℝ) / (3 * A)) * L =
          (1 / 3 : ℝ) * (Real.log (k : ℝ) * (L / A)) by ring,
        show ((1 / 2 : ℝ) * Real.log (k : ℝ)) * ((9 / 10 : ℝ) * (L / A)) =
          (9 / 20 : ℝ) * (Real.log (k : ℝ) * (L / A)) by ring]
      nlinarith
    linarith
  have hmu2_eq : mu2Weight W k R =
      1 + ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1) ^ 2) * Δ j := by
    unfold mu2Weight
    rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
      change simplexStepWeight k R u = 0 at hz; simp [hz])]
    simp only [simplexStepWeight_one_right, one_pow, totient_one, Nat.cast_one, div_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hterm : ∀ u ∈ Sdiff j, (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ) =
        (1 / ((j : ℝ) + 1) ^ 2) * (u.totient : ℝ)⁻¹ := fun u hu ↦ by
      rw [(simplexStepWeight_on_sdiff hd hR_grid hj hu).1, one_div_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
  have hmu2_low : (1 / (5 * A)) * L ≤ mu2Weight W k R := by
    rw [hmu2_eq, show (1 / (5 * A)) * L = (1 / 5 : ℝ) * (L / A) by ring]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun j : ℕ ↦ (1 / ((j : ℝ) + 1) ^ 2) * Δ j)
      (fun j hj ↦ mul_nonneg (by positivity) (by linarith [(hΔ_bounds j hj).1])) h1_mem
    have h1_val : (1 / (((1 : ℕ) : ℝ) + 1) ^ 2) * Δ 1 = (1 / 4 : ℝ) * Δ 1 := by norm_num
    linarith [(hΔ_bounds 1 h1_mem).1]
  have hmu2_high : mu2Weight W k R ≤ (2 / A) * L := by
    rw [hmu2_eq, show (2 / A) * L = 2 * (L / A) by ring]
    have hsum_up : ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1) ^ 2) * Δ j ≤
        (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2) * ((11 / 10 : ℝ) * (L / A)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΔ_bounds j hj).2 (by positivity)
    have hsq_sum : ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 :=
      (sum_Icc_succ_inv_sq_le_sub d).trans
        (by linarith [show (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) by positivity])
    linarith [mul_le_mul_of_nonneg_right hsq_sum (by positivity : 0 ≤ (11 / 10 : ℝ) * (L / A))]
  have hmuLog : muLogWeight W k R ≤ (1 / (4 * (k : ℝ))) * mu2Weight W k R := by
    have hmuLog_up : muLogWeight W k R ≤ (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) := by
      unfold muLogWeight
      rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
        change simplexStepWeight k R u = 0 at hz; simp [hz])]
      simp only [Nat.cast_one, Real.log_one, zero_div, zero_mul, zero_add]
      have hinner : ∀ j ∈ Finset.Icc 1 d,
          (∑ u ∈ Sdiff j, (Real.log (u : ℝ) / Real.log (R : ℝ)) *
            (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)) ≤
            ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j := fun j hj ↦ by
        calc ∑ u ∈ Sdiff j, (Real.log (u : ℝ) / Real.log (R : ℝ)) *
                (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)
            ≤ ∑ u ∈ Sdiff j, ((1 / A) * (1 / ((j : ℝ) + 1))) * (u.totient : ℝ)⁻¹ :=
              Finset.sum_le_sum fun u hu ↦ by
                obtain ⟨hf, ht⟩ := simplexStepWeight_on_sdiff hd hR_grid hj hu
                have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
                have hj_le : ((j : ℝ) / A) * (1 / ((j : ℝ) + 1)) ^ 2 ≤
                    (1 / A) * (1 / ((j : ℝ) + 1)) := by
                  rw [show ((j : ℝ) / A) * (1 / ((j : ℝ) + 1)) ^ 2 =
                      (j : ℝ) / (A * ((j : ℝ) + 1) ^ 2) by field_simp [hA_pos.ne', hj1_pos.ne'],
                    show (1 / A) * (1 / ((j : ℝ) + 1)) =
                      ((j : ℝ) + 1) / (A * ((j : ℝ) + 1) ^ 2) by
                        field_simp [hA_pos.ne', hj1_pos.ne']]
                  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
                rw [hf, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_right ht (by positivity)).trans hj_le) (by positivity)
          _ = ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j := by
              rw [← Finset.mul_sum,
                sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
      have hsum1 := Finset.sum_le_sum hinner
      have hsum2 : ∑ j ∈ Finset.Icc 1 d, ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j ≤
          (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1)) * ((1 / A) * ((11 / 10 : ℝ) * (L / A))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ by
          have := mul_le_mul_of_nonneg_left (hΔ_bounds j hj).2
            (by positivity : 0 ≤ (1 / A) * (1 / ((j : ℝ) + 1)))
          linarith
      have hharm_up := mul_le_mul_of_nonneg_right (sum_Icc_succ_inv_bounds d).2
        (by positivity : 0 ≤ (1 / A) * ((11 / 10 : ℝ) * (L / A)))
      have hgoal_eq : Real.log (k : ℝ) * ((1 / A) * ((11 / 10 : ℝ) * (L / A))) =
          (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) := by ring
      linarith
    have hlog_div_A : Real.log (k : ℝ) / A ≤ 1 / (40 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hA_pos (by positivity)]; linarith
    have hstep1 : (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) ≤
        (1 / (4 * (k : ℝ))) * ((1 / (5 * A)) * L) := by
      rw [show (1 / (4 * (k : ℝ))) * ((1 / (5 * A)) * L) =
          (2 : ℝ) * (1 / (40 * (k : ℝ))) * (L / A) by ring]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [show (0 : ℝ) ≤ 1 / (40 * (k : ℝ)) by positivity]) hLA_pos.le
    exact hmuLog_up.trans (hstep1.trans (mul_le_mul_of_nonneg_left hmu2_low (by positivity)))
  exact ⟨hS_bound.1, hS_bound.2, hmu1, hmu2_low, hmu2_high, hmuLog⟩

private lemma sum_sqfreeCoprimeFinset_dvd_le {W R p : ℕ} {g : ℕ → ℝ} (hp : p.Prime)
    (hg_nn : ∀ u, 0 ≤ g u) (hg_anti : ∀ u₁ u₂, 1 ≤ u₁ → u₁ ≤ u₂ → g u₂ ≤ g u₁) :
    (∑ u ∈ (sqfreeCoprimeFinset W R).filter (p ∣ ·), g u / (u.totient : ℝ)) ≤
      (p.totient : ℝ)⁻¹ * ∑ a ∈ sqfreeCoprimeFinset W R, g a / (a.totient : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  set Sp := S.filter (p ∣ ·)
  have hinj : Set.InjOn (· / p) (Sp : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hdiv
    dsimp at hdiv
    have hd₁ : p ∣ u₁ := (Finset.mem_filter.mp hu₁).2
    have hd₂ : p ∣ u₂ := (Finset.mem_filter.mp hu₂).2
    rw [← Nat.div_mul_cancel hd₁, hdiv, Nat.div_mul_cancel hd₂]
  have himg : Sp.image (· / p) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
    rw [mem_sqfreeCoprimeFinset_iff] at huS ⊢
    rcases huS with ⟨hu1, huR, hsq, hcop⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    have ha1 : 1 ≤ u / p := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos
    exact ⟨ha1, (Nat.div_le_self u p).trans huR,
      (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.1,
      (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)).1⟩
  have hterm : ∀ u ∈ Sp,
      g u / (u.totient : ℝ) ≤ (p.totient : ℝ)⁻¹ * (g (u / p) / ((u / p).totient : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
    rw [mem_sqfreeCoprimeFinset_iff] at huS
    rcases huS with ⟨hu1, _, hsq, _⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    have ha1 : 1 ≤ u / p := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos
    have hcop_ap : (u / p).Coprime p := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
    have htot : u.totient = (u / p).totient * p.totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop_ap
    have hg_le : g u ≤ g (u / p) := hg_anti (u / p) u ha1 (Nat.div_le_self u p)
    rw [htot, Nat.cast_mul, div_eq_mul_inv, mul_inv,
      show g (u / p) / ((u / p).totient : ℝ) = g (u / p) * ((u / p).totient : ℝ)⁻¹ by
        rw [div_eq_mul_inv],
      show g u * (((u / p).totient : ℝ)⁻¹ * (p.totient : ℝ)⁻¹) =
        (p.totient : ℝ)⁻¹ * (g u * ((u / p).totient : ℝ)⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hg_le (by positivity)) (by positivity)
  calc ∑ u ∈ Sp, g u / (u.totient : ℝ)
      ≤ ∑ u ∈ Sp, (p.totient : ℝ)⁻¹ * (g (u / p) / ((u / p).totient : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (p.totient : ℝ)⁻¹ * ∑ u ∈ Sp, g (u / p) / ((u / p).totient : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (p.totient : ℝ)⁻¹ * ∑ a ∈ Sp.image (· / p), g a / (a.totient : ℝ) := by
        rw [Finset.sum_image (f := fun a : ℕ ↦ g a / (a.totient : ℝ)) hinj]
    _ ≤ (p.totient : ℝ)⁻¹ * ∑ a ∈ S, g a / (a.totient : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg fun a _ _ ↦
            div_nonneg (hg_nn a) (by positivity))
          (by positivity)

private lemma sum_piFinset_prod_eq_pow {m : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin m ↦ S), ∏ i : Fin m, w (u i)) =
      (∑ a ∈ S, w a) ^ m := by
  rw [Finset.sum_prod_piFinset S (fun (_ : Fin m) (a : ℕ) ↦ w a), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma sum_piFinset_coord_le {m : ℕ} {S : Finset ℕ} {w h : ℕ → ℝ} {c : ℝ}
    (hw : ∀ a ∈ S, 0 ≤ w a) (hh : ∑ a ∈ S, h a * w a ≤ c * ∑ a ∈ S, w a) (i₀ : Fin m) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin m ↦ S), h (u i₀) * ∏ i : Fin m, w (u i)) ≤
      c * (∑ a ∈ S, w a) ^ m := by
  have hrewrite : ∀ u : Fin m → ℕ,
      h (u i₀) * (∏ i : Fin m, w (u i)) =
        ∏ i : Fin m, (if i = i₀ then h (u i) * w (u i) else w (u i)) := fun u ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w (u i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ if i = i₀ then h (u i) * w (u i) else w (u i)) (Finset.mem_univ i₀),
      ite_eq_left rfl, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.mem_erase.mp hi).1).symm
  simp_rw [hrewrite]
  rw [Finset.sum_prod_piFinset S
      (fun (i : Fin m) (a : ℕ) ↦ if i = i₀ then h a * w a else w a),
    ← sum_piFinset_prod_eq_pow S w,
    Finset.sum_prod_piFinset S (fun (_ : Fin m) (a : ℕ) ↦ w a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun _ : Fin m ↦ ∑ a ∈ S, w a) (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have hrest_eq :
      (∏ x ∈ Finset.univ.erase i₀, ∑ a ∈ S, if x = i₀ then h a * w a else w a) =
        ∏ _x ∈ Finset.univ.erase i₀, ∑ a ∈ S, w a :=
    Finset.prod_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun a _ ↦ ite_eq_right (Finset.mem_erase.mp hi).1
  rw [hrest_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh
    (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun a ha ↦ hw a ha)

private lemma sum_piFinset_pair_filter_le {m : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} {P : ℕ → Prop}
    [DecidablePred P] {c : ℝ} (hw : ∀ a ∈ S, 0 ≤ w a) (hc : 0 ≤ c)
    (hP : ∑ a ∈ S.filter P, w a ≤ c * ∑ a ∈ S, w a) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    (∑ u ∈ (Fintype.piFinset (fun _ : Fin m ↦ S)).filter (fun u ↦ P (u i₁) ∧ P (u i₂)),
        ∏ i : Fin m, w (u i)) ≤
      c ^ 2 * (∑ a ∈ S, w a) ^ m := by
  rw [Finset.sum_filter]
  have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin m)).erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  have hrewrite : ∀ u : Fin m → ℕ,
      (if P (u i₁) ∧ P (u i₂) then ∏ i : Fin m, w (u i) else 0) =
        ∏ i : Fin m, (if i = i₁ ∨ i = i₂ then (if P (u i) then w (u i) else 0) else w (u i)) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ if i = i₁ ∨ i = i₂ then (if P (u i) then w (u i) else 0) else w (u i))
        (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂_mem]
    have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂,
        (if i = i₁ ∨ i = i₂ then (if P (u i) then w (u i) else 0) else w (u i))) =
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w (u i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rcases Finset.mem_erase.mp hi with ⟨hi2, hi1⟩
        exact ite_eq_right (not_or.mpr ⟨(Finset.mem_erase.mp hi1).1, hi2⟩)
    rw [hrest]
    have hfull : (∏ i : Fin m, w (u i)) =
        w (u i₁) * (w (u i₂) * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w (u i)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w (u i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ w (u i)) hi₂_mem]
    rw [hfull]
    simp only [true_or, or_true, ↓reduceIte]
    by_cases hp1 : P (u i₁) <;> by_cases hp2 : P (u i₂) <;> simp [hp1, hp2]
  simp_rw [hrewrite]
  rw [Finset.sum_prod_piFinset S
      (fun (i : Fin m) (a : ℕ) ↦ if i = i₁ ∨ i = i₂ then (if P a then w a else 0) else w a),
    ← sum_piFinset_prod_eq_pow S w,
    Finset.sum_prod_piFinset S (fun (_ : Fin m) (a : ℕ) ↦ w a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂_mem,
    ← Finset.mul_prod_erase Finset.univ (fun _ : Fin m ↦ ∑ a ∈ S, w a) (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun _ : Fin m ↦ ∑ a ∈ S, w a) hi₂_mem]
  simp only [true_or, or_true, ↓reduceIte, ← Finset.sum_filter]
  have hrest_eq :
      (∏ x ∈ (Finset.univ.erase i₁).erase i₂,
          ∑ a ∈ S, if x = i₁ ∨ x = i₂ then (if P a then w a else 0) else w a) =
        ∏ _x ∈ (Finset.univ.erase i₁).erase i₂, ∑ a ∈ S, w a :=
    Finset.prod_congr rfl fun i hi ↦ Finset.sum_congr rfl fun a _ ↦ by
      rcases Finset.mem_erase.mp hi with ⟨hi2, hi1⟩
      exact ite_eq_right (not_or.mpr ⟨(Finset.mem_erase.mp hi1).1, hi2⟩)
  rw [hrest_eq]
  set X := ∑ a ∈ S.filter P, w a
  set Y := ∑ a ∈ S, w a
  set Z := ∏ _x ∈ (Finset.univ.erase i₁).erase i₂, Y
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun a ha ↦ hw a (Finset.mem_filter.mp ha).1
  have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun a ha ↦ hw a ha
  have hZ_nn : 0 ≤ Z := Finset.prod_nonneg fun _ _ ↦ hY_nn
  have hXX : X * X ≤ (c * Y) * (c * Y) := mul_le_mul hP hP hX_nn (mul_nonneg hc hY_nn)
  calc X * (X * Z) = (X * X) * Z := by ring
    _ ≤ ((c * Y) * (c * Y)) * Z := mul_le_mul_of_nonneg_right hXX hZ_nn
    _ = c ^ 2 * (Y * (Y * Z)) := by ring

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (t a) (s.biUnion t) hf).trans (add_le_add_right ih _)

private def isGoodSimplexTuple (R m : ℕ) (u : Fin m → ℕ) : Prop :=
  Pairwise (fun i j : Fin m ↦ (u i).Coprime (u j)) ∧
  (∑ i : Fin m, Real.log (u i : ℝ) / Real.log (R : ℝ)) < 3 / 4 ∧
  (∑ i : Fin m, ∑ p ∈ (u i).primeFactors, ((p.totient : ℝ)⁻¹)) ≤ 1 / 2

private lemma bad_prime_factors_mass_le {k B₀ W R m : ℕ} (hk : 1 ≤ k) (hB₀1 : 1 ≤ B₀)
    (hm : (m : ℝ) ≤ k) (hB₀_tail : (k : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) ≤ 1 / 20)
    (hPS_sum : ∑ p ∈ ((sqfreeCoprimeFinset W R).erase 1).filter Nat.Prime,
      ((p.totient : ℝ)⁻¹) ^ 2 ≤ 2 / ((B₀ : ℝ) - 1))
    (hp_dvd_le : ∀ p : ℕ, p.Prime →
      ∑ a ∈ (sqfreeCoprimeFinset W R).filter (p ∣ ·),
        (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ) ≤
          (p.totient : ℝ)⁻¹ * mu2Weight W k R) :
    let S := sqfreeCoprimeFinset W R
    let w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
    let Ω := Fintype.piFinset (fun _ : Fin m ↦ S)
    (∑ u ∈ Ω.filter (fun u : Fin m → ℕ ↦
        (1 / 2 : ℝ) < ∑ i : Fin m, ∑ p ∈ (u i).primeFactors, ((p.totient : ℝ)⁻¹)),
      ∏ i : Fin m, w (u i)) ≤ (1 / 10 : ℝ) * (mu2Weight W k R) ^ m := by
  classical
  set S := sqfreeCoprimeFinset W R
  set w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
  set Ω := Fintype.piFinset (fun _ : Fin m ↦ S)
  set μ₂ := mu2Weight W k R
  set PS := (S.erase 1).filter Nat.Prime
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ by dsimp [w]; positivity
  have hW_nn : ∀ u : Fin m → ℕ, 0 ≤ ∏ i : Fin m, w (u i) :=
    fun u ↦ Finset.prod_nonneg fun i _ ↦ hw_nn (u i)
  have hμ₂_eq : ∑ a ∈ S, w a = μ₂ := rfl
  have hμ₂_nn : 0 ≤ μ₂ := Finset.sum_nonneg fun a _ ↦ hw_nn a
  let B₃ := Ω.filter (fun u : Fin m → ℕ ↦
    (1 / 2 : ℝ) < ∑ i : Fin m, ∑ p ∈ (u i).primeFactors, ((p.totient : ℝ)⁻¹))
  have h1d_pf : ∑ a ∈ S, (∑ p ∈ a.primeFactors, ((p.totient : ℝ)⁻¹)) * w a ≤
      (2 / ((B₀ : ℝ) - 1)) * μ₂ := by
    have hterm : ∀ a ∈ S,
        (∑ p ∈ a.primeFactors, ((p.totient : ℝ)⁻¹)) * w a =
          ∑ p ∈ PS, if p ∣ a then ((p.totient : ℝ)⁻¹) * w a else 0 := fun a ha ↦ by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hflt : PS.filter (· ∣ a) = a.primeFactors := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, mem_sqfreeCoprimeFinset_iff,
          Nat.mem_primeFactors]
        rcases mem_sqfreeCoprimeFinset_iff.mp ha with ⟨ha1, haR, _, hcop⟩
        exact ⟨fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, by omega⟩, fun ⟨hp, hdvd, _⟩ ↦
          ⟨⟨⟨hp.ne_one, hp.one_le, (Nat.le_of_dvd ha1 hdvd).trans haR, hp.squarefree,
            hcop.coprime_dvd_left hdvd⟩, hp⟩, hdvd⟩⟩
      rw [hflt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    calc ∑ p ∈ PS, ∑ a ∈ S, (if p ∣ a then ((p.totient : ℝ)⁻¹) * w a else 0)
        = ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) * ∑ a ∈ S.filter (p ∣ ·), w a :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) * (((p.totient : ℝ)⁻¹) * μ₂) :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
            (hp_dvd_le p (Finset.mem_filter.mp hp).2) (by positivity)
      _ = (∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2) * μ₂ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 / ((B₀ : ℝ) - 1)) * μ₂ := mul_le_mul_of_nonneg_right hPS_sum hμ₂_nn
  have hmarkov : (1 / 2 : ℝ) * ∑ u ∈ B₃, ∏ i : Fin m, w (u i) ≤ (1 / 20 : ℝ) * μ₂ ^ m := by
    calc (1 / 2 : ℝ) * ∑ u ∈ B₃, ∏ i : Fin m, w (u i)
        = ∑ u ∈ B₃, (1 / 2 : ℝ) * ∏ i : Fin m, w (u i) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ B₃,
            (∑ j : Fin m, ∑ p ∈ (u j).primeFactors, ((p.totient : ℝ)⁻¹)) *
              ∏ i : Fin m, w (u i) :=
          Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hu).2.le (hW_nn u)
      _ ≤ ∑ u ∈ Ω,
            (∑ j : Fin m, ∑ p ∈ (u j).primeFactors, ((p.totient : ℝ)⁻¹)) *
              ∏ i : Fin m, w (u i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
              (hW_nn u)
      _ = ∑ j : Fin m, ∑ u ∈ Ω,
            (∑ p ∈ (u j).primeFactors, ((p.totient : ℝ)⁻¹)) * ∏ i : Fin m, w (u i) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ ≤ ∑ _j : Fin m, (2 / ((B₀ : ℝ) - 1)) * μ₂ ^ m :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa [Ω, hμ₂_eq] using sum_piFinset_coord_le (fun a _ ↦ hw_nn a) h1d_pf j
      _ = (m : ℝ) * (2 / ((B₀ : ℝ) - 1)) * μ₂ ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ (k : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) * μ₂ ^ m := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have hB1 : (1 : ℝ) ≤ B₀ := by exact_mod_cast hB₀1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith)
              (div_nonneg (by norm_num) (by linarith))) (pow_nonneg hμ₂_nn m)
      _ ≤ (1 / 20 : ℝ) * μ₂ ^ m := mul_le_mul_of_nonneg_right hB₀_tail (pow_nonneg hμ₂_nn m)
  change ∑ u ∈ B₃, ∏ i : Fin m, w (u i) ≤ (1 / 10 : ℝ) * μ₂ ^ m
  linarith

private lemma exists_good_tuples_mass_ge_half {d B₀ W R m : ℕ} (hd : 7 ≤ d)
    (hB₀ : 100 * (d + 1) ^ 2 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (hR2 : 2 ≤ R) (hm : m ≤ d + 1)
    (hmuLog : muLogWeight W (d + 1) R ≤ (1 / (4 * ((d + 1 : ℕ) : ℝ))) * mu2Weight W (d + 1) R) :
    let k := d + 1
    let S := sqfreeCoprimeFinset W R
    let w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
    let Ω := Fintype.piFinset (fun _ : Fin m ↦ S)
    ∃ Good : Finset (Fin m → ℕ), Good ⊆ Ω ∧
      (∀ u ∈ Good, isGoodSimplexTuple R m u) ∧
      (1 / 2 : ℝ) * (mu2Weight W k R) ^ m ≤
        ∑ u ∈ Good, ∏ i : Fin m, w (u i) := by
  classical
  set k := d + 1
  set S := sqfreeCoprimeFinset W R
  set w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
  set Ω := Fintype.piFinset (fun _ : Fin m ↦ S)
  set μ₂ := mu2Weight W k R
  refine ⟨Ω.filter (isGoodSimplexTuple R m), Finset.filter_subset _ _,
    fun u hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩
  change (1 / 2 : ℝ) * μ₂ ^ m ≤ ∑ u ∈ Ω.filter (isGoodSimplexTuple R m), ∏ i : Fin m, w (u i)
  have hk8_nat : 8 ≤ k := by omega
  have hB₀_ge : 6400 ≤ B₀ := by nlinarith
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ by dsimp [w]; positivity
  have hW_nn : ∀ u : Fin m → ℕ, 0 ≤ ∏ i : Fin m, w (u i) :=
    fun u ↦ Finset.prod_nonneg fun i _ ↦ hw_nn (u i)
  have hμ₂_eq : ∑ a ∈ S, w a = μ₂ := rfl
  have hμ₂_nn : 0 ≤ μ₂ := Finset.sum_nonneg fun a _ ↦ hw_nn a
  have htotal : (∑ u ∈ Ω, ∏ i : Fin m, w (u i)) = μ₂ ^ m := by
    simpa [Ω, hμ₂_eq] using sum_piFinset_prod_eq_pow (m := m) S w
  have hg_anti : ∀ u₁ u₂, 1 ≤ u₁ → u₁ ≤ u₂ →
      (simplexStepWeight k R u₂) ^ 2 ≤ (simplexStepWeight k R u₁) ^ 2 := fun u₁ u₂ hu₁ hu ↦
    pow_le_pow_left₀ (simplexStepWeight_nonneg k R u₂)
      (simplexStepWeight_antitone hu₁ hu hR2) 2
  have hp_dvd_le : ∀ p : ℕ, p.Prime →
      ∑ a ∈ S.filter (p ∣ ·), w a ≤ (p.totient : ℝ)⁻¹ * μ₂ := fun p hp ↦
    sum_sqfreeCoprimeFinset_dvd_le hp (fun u ↦ sq_nonneg _) hg_anti
  set PS := (S.erase 1).filter Nat.Prime
  have hPS_sum : ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2 ≤ 2 / ((B₀ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans
      (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le (by omega) hW_primes)
  have hB₀_tail : (k : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) ≤ 1 / 20 := by
    have hk8 : (8 : ℝ) ≤ k := by exact_mod_cast hk8_nat
    have hB₀R : 100 * (k : ℝ) ^ 2 ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
    have hden : 0 < (B₀ : ℝ) - 1 := by nlinarith
    rw [show (k : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) = (2 * (k : ℝ) ^ 2) / ((B₀ : ℝ) - 1) by ring,
      div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  have hm_le_k : (m : ℝ) ≤ k := by exact_mod_cast hm
  let B₁ := Ω.filter (fun u : Fin m → ℕ ↦ ¬ Pairwise (fun i j : Fin m ↦ (u i).Coprime (u j)))
  have hB₁ : (∑ u ∈ B₁, ∏ i : Fin m, w (u i)) ≤ (1 / 20 : ℝ) * μ₂ ^ m := by
    let pairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin m))).filter (fun q ↦ q.1 ≠ q.2)
    have hsub : B₁ ⊆ pairs.biUnion (fun q ↦
        PS.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huΩ, hnpair⟩
      unfold Pairwise at hnpair; push Not at hnpair
      rcases hnpair with ⟨i₁, i₂, hne, hncop⟩
      obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd
        (by rwa [ne_eq, ← Nat.coprime_iff_gcd_eq_one])
      have hd1 : p ∣ u i₁ := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
      have hd2 : p ∣ u i₂ := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
      rcases mem_sqfreeCoprimeFinset_iff.mp ((Fintype.mem_piFinset.mp huΩ) i₁) with
        ⟨hu1, huR, _, hcop⟩
      have hpS : p ∈ PS := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hp.ne_one, mem_sqfreeCoprimeFinset_iff.mpr
          ⟨hp.one_le, (Nat.le_of_dvd hu1 hd1).trans huR, hp.squarefree,
            hcop.coprime_dvd_left hd1⟩⟩, hp⟩
      exact Finset.mem_biUnion.mpr ⟨(i₁, i₂),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
        Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨huΩ, hd1, hd2⟩⟩⟩
    calc ∑ u ∈ B₁, ∏ i : Fin m, w (u i)
        ≤ ∑ u ∈ pairs.biUnion (fun q ↦
            PS.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))),
              ∏ i : Fin m, w (u i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hW_nn u
      _ ≤ ∑ q ∈ pairs, ∑ p ∈ PS,
            ∑ u ∈ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2), ∏ i : Fin m, w (u i) :=
          (finset_sum_biUnion_le pairs _ hW_nn).trans
            (Finset.sum_le_sum fun _ _ ↦ finset_sum_biUnion_le PS _ hW_nn)
      _ ≤ ∑ _q ∈ pairs, ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2 * μ₂ ^ m :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun p hp ↦ by
            simpa [Ω, hμ₂_eq] using
              sum_piFinset_pair_filter_le (fun a _ ↦ hw_nn a) (by positivity)
                (hp_dvd_le p (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hq).2
      _ = (pairs.card : ℝ) * (∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2) * μ₂ ^ m := by
          rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (k : ℝ) ^ 2 * (2 / ((B₀ : ℝ) - 1)) * μ₂ ^ m := by
          have hc : pairs.card ≤ m * m := (Finset.card_filter_le _ _).trans_eq (by simp)
          have hcard_k : (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 :=
            ((by exact_mod_cast hc : (pairs.card : ℝ) ≤ ((m * m : ℕ) : ℝ)).trans_eq
              (by push_cast; ring)).trans (pow_le_pow_left₀ (by positivity) hm_le_k 2)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hcard_k hPS_sum (by positivity) (by positivity)) (pow_nonneg hμ₂_nn m)
      _ ≤ (1 / 20 : ℝ) * μ₂ ^ m := mul_le_mul_of_nonneg_right hB₀_tail (pow_nonneg hμ₂_nn m)
  let B₂ := Ω.filter (fun u : Fin m → ℕ ↦
    (3 / 4 : ℝ) ≤ ∑ i : Fin m, Real.log (u i : ℝ) / Real.log (R : ℝ))
  have hB₂ : (∑ u ∈ B₂, ∏ i : Fin m, w (u i)) ≤ (1 / 3 : ℝ) * μ₂ ^ m := by
    have hmarkov : (3 / 4 : ℝ) * ∑ u ∈ B₂, ∏ i : Fin m, w (u i) ≤ (1 / 4 : ℝ) * μ₂ ^ m := by
      calc (3 / 4 : ℝ) * ∑ u ∈ B₂, ∏ i : Fin m, w (u i)
          = ∑ u ∈ B₂, (3 / 4 : ℝ) * ∏ i : Fin m, w (u i) := Finset.mul_sum _ _ _
        _ ≤ ∑ u ∈ B₂,
              (∑ j : Fin m, Real.log (u j : ℝ) / Real.log (R : ℝ)) * ∏ i : Fin m, w (u i) :=
            Finset.sum_le_sum fun u hu ↦
              mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hu).2 (hW_nn u)
        _ ≤ ∑ u ∈ Ω,
              (∑ j : Fin m, Real.log (u j : ℝ) / Real.log (R : ℝ)) * ∏ i : Fin m, w (u i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Real.log_natCast_nonneg _)
                (Real.log_pos (by exact_mod_cast hR2)).le) (hW_nn u)
        _ = ∑ j : Fin m, ∑ u ∈ Ω,
              (Real.log (u j : ℝ) / Real.log (R : ℝ)) * ∏ i : Fin m, w (u i) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ ∑ _j : Fin m, (1 / (4 * (k : ℝ))) * μ₂ ^ m := Finset.sum_le_sum fun j _ ↦ by
            have h1 : ∑ a ∈ S, (Real.log (a : ℝ) / Real.log (R : ℝ)) * w a = muLogWeight W k R :=
              Finset.sum_congr rfl fun a _ ↦ by dsimp [w]; ring
            simpa [Ω, hμ₂_eq] using
              sum_piFinset_coord_le (fun a _ ↦ hw_nn a) (h1.trans_le hmuLog) j
        _ = (m : ℝ) * ((1 / (4 * (k : ℝ))) * μ₂ ^ m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((1 / (4 * (k : ℝ))) * μ₂ ^ m) :=
            mul_le_mul_of_nonneg_right hm_le_k (mul_nonneg (by positivity) (pow_nonneg hμ₂_nn m))
        _ = (1 / 4 : ℝ) * μ₂ ^ m := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk0]
    linarith
  let B₃ := Ω.filter (fun u : Fin m → ℕ ↦
    (1 / 2 : ℝ) < ∑ i : Fin m, ∑ p ∈ (u i).primeFactors, ((p.totient : ℝ)⁻¹))
  have hB₃ : (∑ u ∈ B₃, ∏ i : Fin m, w (u i)) ≤ (1 / 10 : ℝ) * μ₂ ^ m :=
    bad_prime_factors_mass_le (by omega) (by omega) hm_le_k hB₀_tail hPS_sum hp_dvd_le
  have hcover : Ω ⊆ Ω.filter (isGoodSimplexTuple R m) ∪ (B₁ ∪ B₂ ∪ B₃) := by
    intro u huΩ
    by_cases hg : isGoodSimplexTuple R m u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huΩ, hg⟩)
    · refine Finset.mem_union_right _ ?_
      unfold isGoodSimplexTuple at hg
      by_cases h1 : Pairwise (fun i j : Fin m ↦ (u i).Coprime (u j))
      · by_cases h2 : (∑ i : Fin m, Real.log (u i : ℝ) / Real.log (R : ℝ)) < 3 / 4
        · have h3 : (1 / 2 : ℝ) < ∑ i : Fin m, ∑ p ∈ (u i).primeFactors, ((p.totient : ℝ)⁻¹) := by
            by_contra hle; exact hg ⟨h1, h2, not_lt.mp hle⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huΩ, h3⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huΩ, not_lt.mp h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨huΩ, h1⟩))
  have hcov_sum : μ₂ ^ m ≤
      (∑ u ∈ Ω.filter (isGoodSimplexTuple R m), ∏ i : Fin m, w (u i)) +
        ((∑ u ∈ B₁, ∏ i : Fin m, w (u i)) +
         (∑ u ∈ B₂, ∏ i : Fin m, w (u i)) +
         (∑ u ∈ B₃, ∏ i : Fin m, w (u i))) := by
    have hu1 := finset_sum_union_le (Ω.filter (isGoodSimplexTuple R m)) (B₁ ∪ B₂ ∪ B₃) hW_nn
    have hu2 := finset_sum_union_le (B₁ ∪ B₂) B₃ hW_nn
    have hu3 := finset_sum_union_le B₁ B₂ hW_nn
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hcover fun u _ _ ↦ hW_nn u]
  linarith [pow_nonneg hμ₂_nn m]

private lemma nat_coprime_prod_right {ι : Type*} {a : ℕ} {s : Finset ι} {u : ι → ℕ}
    (h : ∀ i ∈ s, a.Coprime (u i)) : a.Coprime (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul_right
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma squarefree_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    (hsq : ∀ i ∈ s, Squarefree (u i))
    (hcop : (s : Set ι).Pairwise (fun i j ↦ (u i).Coprime (u j))) :
    Squarefree (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    exact ⟨nat_coprime_prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun heq ↦ ha (heq ▸ hi)),
      hsq a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))
        (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)⟩

private lemma log_prod_fin_eq_sum {m : ℕ} {u : Fin m → ℕ} (hu : ∀ i, 1 ≤ u i) :
    Real.log ((∏ i : Fin m, u i : ℕ) : ℝ) = ∑ i : Fin m, Real.log (u i : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (by have := hu i; omega)]

private lemma log_ratio_lt_quarter_of_ne_zero {d W R r₀ : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) (hr₀ : r₀ ∈ sqfreeCoprimeFinset W R)
    (hne : simplexStepWeight (d + 1) R r₀ ≠ 0) :
    Real.log (r₀ : ℝ) / Real.log (R : ℝ) < 1 / 4 := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  have hmem_top : r₀ ∈ sqfreeCoprimeFinset W ⌊xGrid (d + 1) R d⌋₊ := by
    by_contra hnot; exact hne (simplexStepWeight_eq_zero_of_not_mem_top hd hR_grid hr₀ hnot)
  rcases mem_sqfreeCoprimeFinset_iff.mp hmem_top with ⟨hr1, hr_le, _, _⟩
  obtain ⟨hlogk, hA_pos_nat, hA_low, _⟩ := simplexGridA_bounds (k := d + 1) (by omega)
  have hA_pos : (0 : ℝ) < simplexGridA (d + 1) := Nat.cast_pos.mpr hA_pos_nat
  have hR_pos : (0 : ℝ) < R := by positivity
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
  have hx_pos : 0 < xGrid (d + 1) R d := Real.rpow_pos_of_pos hR_pos _
  have hr_le_x : (r₀ : ℝ) ≤ xGrid (d + 1) R d :=
    (by exact_mod_cast hr_le : (r₀ : ℝ) ≤ ⌊xGrid (d + 1) R d⌋₊).trans (Nat.floor_le hx_pos.le)
  have hlog_le :
      Real.log (r₀ : ℝ) ≤ ((d : ℝ) / (simplexGridA (d + 1) : ℝ)) * Real.log (R : ℝ) := by
    refine (Real.log_le_log (by positivity) hr_le_x).trans_eq ?_
    unfold xGrid; rw [Real.log_rpow hR_pos]
  have hd_div_A : (d : ℝ) / (simplexGridA (d + 1) : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hA_pos (by norm_num)]
    have hdk : (d : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self d
    nlinarith
  exact ((div_le_iff₀ hlogR).mpr hlog_le).trans_lt hd_div_A

private lemma primeFactors_prod_subset_biUnion {m : ℕ} {u : Fin m → ℕ} (hu : ∀ i, 1 ≤ u i) :
    (∏ i : Fin m, u i).primeFactors ⊆
      Finset.univ.biUnion (fun i : Fin m ↦ (u i).primeFactors) := by
  intro p hp
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hdvd, _⟩
  obtain ⟨i, _, hdvd_i⟩ := Prime.exists_mem_finset_dvd hpp.prime hdvd
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Nat.mem_primeFactors.mpr ⟨hpp, hdvd_i, (by have := hu i; omega)⟩⟩

private lemma inner_snoc_sum_ge {d W R : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1) {u' : Fin d → ℕ}
    (hu'_mem : u' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R))
    (hu'_good : isGoodSimplexTuple R d u') :
    (1 / 2 : ℝ) * mu1Weight W (d + 1) R *
        (∏ i : Fin d, simplexStepWeight (d + 1) R (u' i)) ≤
      ∑ r₀ ∈ sqfreeCoprimeFinset W R,
        maynardSimplexTuple (d + 1) W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) := by
  classical
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  set k := d + 1
  set S := sqfreeCoprimeFinset W R
  set U' := ∏ i : Fin d, u' i
  rcases hu'_good with ⟨hpair, hlen, hpf_le⟩
  have hu'_S : ∀ i : Fin d, u' i ∈ S := Fintype.mem_piFinset.mp hu'_mem
  have hu'_ge1 : ∀ i : Fin d, 1 ≤ u' i := fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu'_S i)).1
  have hu'_sq : ∀ i : Fin d, Squarefree (u' i) :=
    fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu'_S i)).2.2.1
  have hu'_copW : ∀ i : Fin d, (u' i).Coprime W :=
    fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu'_S i)).2.2.2
  have hU'_sq : Squarefree U' := squarefree_prod_of_pairwise_coprime Finset.univ u'
    (fun i _ ↦ hu'_sq i) (fun i _ j _ hij ↦ hpair hij)
  have hU'_copW : U'.Coprime W := (nat_coprime_prod_right fun i _ ↦ (hu'_copW i).symm).symm
  have hU'_pos : 0 < U' := Finset.prod_pos fun i _ ↦ hu'_ge1 i
  have hsnoc_eq : ∀ r₀ ∈ S.filter (·.Coprime U'),
      maynardSimplexTuple k W R (Fin.snoc u' r₀) =
        (∏ i : Fin d, simplexStepWeight k R (u' i)) * simplexStepWeight k R r₀ := by
    intro r₀ hr₀
    rcases Finset.mem_filter.mp hr₀ with ⟨hr₀S, hcop_rU⟩
    rcases mem_sqfreeCoprimeFinset_iff.mp hr₀S with ⟨hr1, _, hrsq, hrcopW⟩
    by_cases hf0 : simplexStepWeight k R r₀ = 0
    · rw [hf0, mul_zero, maynardSimplexTuple_def]; split_ifs
      · rw [Fin.prod_univ_castSucc
            (fun i ↦ simplexStepWeight k R ((Fin.snoc u' r₀ : Fin k → ℕ) i)),
          Fin.snoc_last (α := fun _ ↦ ℕ), hf0, mul_zero]
      · rfl
    · have hr_log := log_ratio_lt_quarter_of_ne_zero hd hR_grid hr₀S hf0
      have hU'_log : Real.log (U' : ℝ) / Real.log (R : ℝ) < 3 / 4 := by
        dsimp [U']; rw [log_prod_fin_eq_sum hu'_ge1, div_eq_mul_inv, Finset.sum_mul]
        simpa [div_eq_mul_inv] using hlen
      have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
      have hprod_lt : U' * r₀ < R := by
        have hsum_lt : (Real.log (U' : ℝ) + Real.log (r₀ : ℝ)) / Real.log (R : ℝ) < 1 := by
          rw [add_div]; linarith
        have hlog_mul : Real.log ((U' * r₀ : ℕ) : ℝ) < Real.log (R : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
          exact (div_lt_one hlogR).mp hsum_lt
        have hltR : ((U' * r₀ : ℕ) : ℝ) < (R : ℝ) := by
          by_contra hge
          exact not_le_of_gt hlog_mul (Real.log_le_log (by positivity) (not_lt.mp hge))
        exact_mod_cast hltR
      have hsnoc_prod_nat : (∏ i : Fin k, (Fin.snoc u' r₀ : Fin k → ℕ) i) = U' * r₀ := by
        rw [Fin.prod_univ_castSucc (fun i ↦ (Fin.snoc u' r₀ : Fin k → ℕ) i)]; simp [U']
      have hsnoc_prod_f :
          (∏ i : Fin k, simplexStepWeight k R ((Fin.snoc u' r₀ : Fin k → ℕ) i)) =
            (∏ i : Fin d, simplexStepWeight k R (u' i)) * simplexStepWeight k R r₀ := by
        rw [Fin.prod_univ_castSucc
            (fun i ↦ simplexStepWeight k R ((Fin.snoc u' r₀ : Fin k → ℕ) i))]; simp
      rw [maynardSimplexTuple_def, hsnoc_prod_nat, hsnoc_prod_f, ite_eq_left]
      exact ⟨hprod_lt,
        Nat.squarefree_mul_iff.mpr ⟨hcop_rU.symm, hU'_sq, hrsq⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hU'_copW, hrcopW⟩⟩
  have hf_nn : ∀ r₀, 0 ≤ simplexStepWeight k R r₀ / (r₀.totient : ℝ) :=
    fun r₀ ↦ div_nonneg (simplexStepWeight_nonneg k R r₀) (by positivity)
  have hbad_r₀ :
      (∑ r₀ ∈ S.filter (fun r₀ ↦ ¬ r₀.Coprime U'),
          simplexStepWeight k R r₀ / (r₀.totient : ℝ)) ≤
        (1 / 2 : ℝ) * mu1Weight W k R := by
    have hsub : S.filter (fun r₀ ↦ ¬ r₀.Coprime U') ⊆
        U'.primeFactors.biUnion (fun p ↦ S.filter (p ∣ ·)) := fun r₀ hr₀ ↦ by
      rcases Finset.mem_filter.mp hr₀ with ⟨hr₀S, hncop⟩
      obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd
        (by rwa [ne_eq, ← Nat.coprime_iff_gcd_eq_one])
      exact Finset.mem_biUnion.mpr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp, hdvd_gcd.trans (Nat.gcd_dvd_right _ _), hU'_pos.ne'⟩,
        Finset.mem_filter.mpr ⟨hr₀S, hdvd_gcd.trans (Nat.gcd_dvd_left _ _)⟩⟩
    calc ∑ r₀ ∈ S.filter (fun r₀ ↦ ¬ r₀.Coprime U'),
            simplexStepWeight k R r₀ / (r₀.totient : ℝ)
        ≤ (∑ p ∈ U'.primeFactors, ((p.totient : ℝ)⁻¹)) * mu1Weight W k R := by
          rw [Finset.sum_mul]
          exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun r₀ _ _ ↦ hf_nn r₀).trans
            (finset_sum_biUnion_le U'.primeFactors _ hf_nn)).trans
            (Finset.sum_le_sum fun p hp ↦ sum_sqfreeCoprimeFinset_dvd_le
              (Nat.prime_of_mem_primeFactors hp) (simplexStepWeight_nonneg k R)
              (fun u₁ u₂ hu₁ hu ↦ simplexStepWeight_antitone hu₁ hu hR2))
      _ ≤ (∑ i : Fin d, ∑ p ∈ (u' i).primeFactors, ((p.totient : ℝ)⁻¹)) * mu1Weight W k R :=
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg
              (primeFactors_prod_subset_biUnion hu'_ge1) fun _ _ _ ↦ by positivity).trans
              (finset_sum_biUnion_le Finset.univ _ fun _ ↦ by positivity))
            (Finset.sum_nonneg fun a _ ↦ hf_nn a)
      _ ≤ (1 / 2 : ℝ) * mu1Weight W k R :=
          mul_le_mul_of_nonneg_right hpf_le (Finset.sum_nonneg fun a _ ↦ hf_nn a)
  have hgood_r₀ :
      (1 / 2 : ℝ) * mu1Weight W k R ≤
        ∑ r₀ ∈ S.filter (·.Coprime U'), simplexStepWeight k R r₀ / (r₀.totient : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (·.Coprime U')
      (fun r₀ ↦ simplexStepWeight k R r₀ / (r₀.totient : ℝ))
    change _ + _ = mu1Weight W k R at hsplit; linarith
  calc (1 / 2 : ℝ) * mu1Weight W k R * (∏ i : Fin d, simplexStepWeight k R (u' i))
      = (∏ i : Fin d, simplexStepWeight k R (u' i)) * ((1 / 2 : ℝ) * mu1Weight W k R) := by ring
    _ ≤ (∏ i : Fin d, simplexStepWeight k R (u' i)) *
          ∑ r₀ ∈ S.filter (·.Coprime U'), simplexStepWeight k R r₀ / (r₀.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hgood_r₀
          (Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg k R (u' i))
    _ = ∑ r₀ ∈ S.filter (·.Coprime U'),
          maynardSimplexTuple k W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₀ hr₀ ↦ by rw [hsnoc_eq r₀ hr₀, mul_div_assoc]
    _ ≤ ∑ r₀ ∈ S, maynardSimplexTuple k W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r₀ _ _ ↦
          div_nonneg (maynardSimplexTuple_nonneg k W R _) (by positivity)

private lemma good_tuples_form_lower_bounds {d B₀ W R : ℕ} (hd : 7 ≤ d)
    (hB₀ : 100 * (d + 1) ^ 2 ≤ B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (hR_grid : 2 ≤ xGrid (d + 1) R 1)
    (hmuLog : muLogWeight W (d + 1) R ≤ (1 / (4 * ((d + 1 : ℕ) : ℝ))) * mu2Weight W (d + 1) R) :
    let k := d + 1
    let y := maynardSimplexTuple k W R
    let S := sqfreeCoprimeFinset W R
    let D := ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
      (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ)
    let N_diag := ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
      (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
        (∑ r₀ ∈ S, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2
    (1 / 2 : ℝ) * (mu2Weight W k R) ^ k ≤ D ∧
    (1 / 8 : ℝ) * (mu1Weight W k R) ^ 2 * (mu2Weight W k R) ^ d ≤ N_diag := by
  have hR2 : 2 ≤ R := (xGrid_d_le_R hd hR_grid).1
  set k := d + 1
  set y := maynardSimplexTuple k W R
  set S := sqfreeCoprimeFinset W R
  set w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
  set μ₁ := mu1Weight W k R
  set μ₂ := mu2Weight W k R
  have hμ₁_nn : 0 ≤ μ₁ := Finset.sum_nonneg fun a _ ↦
    div_nonneg (simplexStepWeight_nonneg k R a) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨GoodK, hGoodK_sub, hGoodK_prop, hGoodK_mass⟩ :=
      exists_good_tuples_mass_ge_half hd hB₀ hW_primes hR2 le_rfl hmuLog
    refine hGoodK_mass.trans ?_
    have hpt_eq : ∀ u ∈ GoodK,
        ∏ i : Fin k, w (u i) = (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) := fun u hu ↦ by
      have huS : ∀ i : Fin k, u i ∈ S := Fintype.mem_piFinset.mp (hGoodK_sub hu)
      rcases hGoodK_prop u hu with ⟨hpair, hlen, _⟩
      have hu_ge1 : ∀ i : Fin k, 1 ≤ u i := fun i ↦ (mem_sqfreeCoprimeFinset_iff.mp (huS i)).1
      have hsq : Squarefree (∏ i : Fin k, u i) :=
        squarefree_prod_of_pairwise_coprime Finset.univ u
          (fun i _ ↦ (mem_sqfreeCoprimeFinset_iff.mp (huS i)).2.2.1) (fun _ _ _ _ hij ↦ hpair hij)
      have hcopW : (∏ i : Fin k, u i).Coprime W := (nat_coprime_prod_right fun i _ ↦
        (mem_sqfreeCoprimeFinset_iff.mp (huS i)).2.2.2.symm).symm
      have hprod_lt : (∏ i : Fin k, u i) < R := by
        have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
        have h1 : (∑ i : Fin k, Real.log (u i : ℝ)) / Real.log (R : ℝ) < 1 := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact (by simpa [div_eq_mul_inv] using hlen :
            ∑ i : Fin k, Real.log (u i : ℝ) * (Real.log (R : ℝ))⁻¹ < 3 / 4).trans (by norm_num)
        have hlog_lt : Real.log ((∏ i : Fin k, u i : ℕ) : ℝ) < Real.log (R : ℝ) := by
          rw [log_prod_fin_eq_sum hu_ge1]; exact (div_lt_one hlogR).mp h1
        have hltR : ((∏ i : Fin k, u i : ℕ) : ℝ) < (R : ℝ) := by
          by_contra hge
          exact not_le_of_gt hlog_lt (Real.log_le_log (by positivity) (not_lt.mp hge))
        exact_mod_cast hltR
      have hy_eq : y u = ∏ i : Fin k, simplexStepWeight k R (u i) := by
        dsimp [y]; rw [maynardSimplexTuple_def, ite_eq_left ⟨hprod_lt, hsq, hcopW⟩]
      dsimp [w]; rw [hy_eq, Finset.prod_div_distrib, Finset.prod_pow]
    rw [Finset.sum_congr rfl hpt_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGoodK_sub fun _ _ _ ↦ by positivity
  · obtain ⟨GoodD, hGoodD_sub, hGoodD_prop, hGoodD_mass⟩ :=
      exists_good_tuples_mass_ge_half hd hB₀ hW_primes hR2 (Nat.le_succ d) hmuLog
    have hpt_N : ∀ u' ∈ GoodD, ((1 / 4 : ℝ) * μ₁ ^ 2) * (∏ i : Fin d, w (u' i)) ≤
        (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ S, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := fun u' hu' ↦ by
      have hsq_in := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num) hμ₁_nn)
          (Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg k R (u' i)))
        (inner_snoc_sum_ge hd hR_grid (hGoodD_sub hu') (hGoodD_prop u' hu')) 2
      have hrew : ((1 / 4 : ℝ) * μ₁ ^ 2) * (∏ i : Fin d, w (u' i)) =
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
            ((1 / 2 : ℝ) * μ₁ * ∏ i : Fin d, simplexStepWeight k R (u' i)) ^ 2 := by
        dsimp [w]; rw [Finset.prod_div_distrib, mul_pow, Finset.prod_pow]; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hsq_in (by positivity)
    calc (1 / 8 : ℝ) * μ₁ ^ 2 * μ₂ ^ d
        = ((1 / 4 : ℝ) * μ₁ ^ 2) * ((1 / 2 : ℝ) * μ₂ ^ d) := by ring
      _ ≤ ((1 / 4 : ℝ) * μ₁ ^ 2) * ∑ u' ∈ GoodD, ∏ i : Fin d, w (u' i) :=
          mul_le_mul_of_nonneg_left hGoodD_mass (by positivity)
      _ = ∑ u' ∈ GoodD, ((1 / 4 : ℝ) * μ₁ ^ 2) * ∏ i : Fin d, w (u' i) := Finset.mul_sum _ _ _
      _ ≤ ∑ u' ∈ GoodD, (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
            (∑ r₀ ∈ S, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := Finset.sum_le_sum hpt_N
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hGoodD_sub fun _ _ _ ↦ by positivity

end ConcentrationHelpers

/-- Product-measure concentration and diagonal sieve ratio lower bound for symmetric Maynard
simplex tuple weights when $d \ge 7$. -/
theorem exists_maynardSimplexTuple_concentration {d : ℕ} (hd : 7 ≤ d) :
    ∃ c_base : ℝ, 0 < c_base ∧
      ∀ {B₀ W : ℕ}, 100 * (d + 1) ^ 2 ≤ B₀ → 2 ≤ W →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ {R : ℕ}, R₀ ≤ R →
          let y := maynardSimplexTuple (d + 1) W R
          let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
          let D := ∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ sqfreeCoprimeFinset W R),
            (y u) ^ 2 / ∏ i : Fin (d + 1), ((u i).totient : ℝ)
          let N_diag := ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
            (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
              (∑ r₀ ∈ sqfreeCoprimeFinset W R,
                y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2
          c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) ≤ D ∧
          c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) ≤ N_diag ∧
          (Real.log ((d + 1 : ℕ) : ℝ) / 40000) * L * D ≤ ((d + 1 : ℕ) : ℝ) * N_diag := by
  set k := d + 1
  obtain ⟨hlogk, hA_pos_nat, hA_low, hA_high⟩ := simplexGridA_bounds (k := k) (by omega)
  set A : ℝ := (simplexGridA k : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr hA_pos_nat
  let c₁ : ℝ := (1 / 2 : ℝ) * (1 / (10 * A)) ^ k
  let c₂ : ℝ := (1 / 8 : ℝ) * (Real.log (k : ℝ) / (6 * A)) ^ 2 * (1 / (10 * A)) ^ d
  refine ⟨min c₁ c₂, lt_min (by positivity) (by positivity), fun {B₀ W} hB₀ hW hW_primes ↦ ?_⟩
  obtain ⟨K_W, hKW_pos, hKW⟩ := exists_abs_sqfreeTotientSum_sub_log_le (W := W) (by omega)
  let M_req : ℝ := (20 * K_W + 20) * A * (W : ℝ)
  let R₀ : ℕ := max (2 ^ simplexGridA k) (⌈Real.exp M_req⌉₊ + 2)
  refine ⟨R₀, (by omega : 2 ≤ ⌈Real.exp M_req⌉₊ + 2).trans (le_max_right _ _), fun {R} hR_ge ↦ ?_⟩
  have hR_pow : 2 ^ simplexGridA k ≤ R := (le_max_left _ _).trans hR_ge
  have hR_exp : ⌈Real.exp M_req⌉₊ + 2 ≤ R := (le_max_right _ _).trans hR_ge
  have hR2 : 2 ≤ R := by omega
  have hR_grid : 2 ≤ xGrid k R 1 := by
    unfold xGrid
    have hpowR : (2 : ℝ) ^ (simplexGridA k : ℝ) ≤ (R : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hR_pow
    have h1 := Real.rpow_le_rpow (by positivity) hpowR (by positivity : 0 ≤ (1 : ℝ) / A)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hA_pos.ne', Real.rpow_one] at h1
    simpa using h1
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hLA : 20 * K_W + 20 ≤ L / A := by
    have hexp_le : Real.exp M_req ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp M_req⌉₊ ≤ R))
    have hlog_ge : M_req ≤ Real.log (R : ℝ) := by
      rw [← Real.log_exp M_req]; exact Real.log_le_log (Real.exp_pos _) hexp_le
    have htotW_ge1 : (1 : ℝ) ≤ (W.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have hW_pos : (0 : ℝ) < W := by positivity
    rw [le_div_iff₀ hA_pos]
    calc (20 * K_W + 20) * A = M_req / (W : ℝ) := by dsimp [M_req]; field_simp [hW_pos.ne']
      _ ≤ Real.log (R : ℝ) / (W : ℝ) := div_le_div_of_nonneg_right hlog_ge hW_pos.le
      _ ≤ (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ) := by
          rw [show Real.log (R : ℝ) / (W : ℝ) = (1 / (W : ℝ)) * Real.log (R : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htotW_ge1 hW_pos.le)
            (Real.log_pos (by exact_mod_cast hR2)).le
  obtain ⟨hS_low, hS_high, hmu1_low, hmu2_low, hmu2_high, hmuLog⟩ :=
    one_dim_moment_bounds hd hR_grid hKW_pos hKW hLA
  obtain ⟨hD_low_μ, hN_low_μ⟩ := good_tuples_form_lower_bounds hd hB₀ hW_primes hR_grid hmuLog
  set y := maynardSimplexTuple k W R
  set S := sqfreeCoprimeFinset W R
  set D := ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
    (y u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ)
  set N_diag := ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
    (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
      (∑ r₀ ∈ S, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2
  set w : ℕ → ℝ := fun a ↦ (simplexStepWeight k R a) ^ 2 / (a.totient : ℝ)
  set μ₁ := mu1Weight W k R
  set μ₂ := mu2Weight W k R
  have hL_pos : 0 < L :=
    (div_pos_iff_of_pos_right hA_pos).mp ((by linarith : 0 < 20 * K_W + 20).trans_le hLA)
  have hμ₂_pos : 0 < μ₂ := (by positivity : 0 < (1 / (5 * A)) * L).trans_le hmu2_low
  have hD_up : D ≤ μ₂ ^ k := by
    refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq (sum_piFinset_prod_eq_pow S w)
    rw [Finset.prod_div_distrib, Finset.prod_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (maynardSimplexTuple_nonneg k W R u) ?_ 2)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
    rw [maynardSimplexTuple_def]; split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg k R (u i)
  have hS_nn : 0 ≤ sqfreeTotientSum W (R : ℝ) := sqfreeTotientSum_nonneg W (R : ℝ)
  have hS_half_L : (1 / 2 : ℝ) * sqfreeTotientSum W (R : ℝ) ≤ L := by linarith
  have h10A : (1 / (10 * A)) * sqfreeTotientSum W (R : ℝ) ≤ μ₂ := by
    refine (?_ : _ ≤ (1 / (5 * A)) * L).trans hmu2_low
    rw [show (1 / (10 * A)) * sqfreeTotientSum W (R : ℝ) =
        (1 / (5 * A)) * ((1 / 2 : ℝ) * sqfreeTotientSum W (R : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hS_half_L (by positivity)
  have h6A : (Real.log (k : ℝ) / (6 * A)) * sqfreeTotientSum W (R : ℝ) ≤ μ₁ := by
    refine (?_ : _ ≤ (Real.log (k : ℝ) / (3 * A)) * L).trans hmu1_low
    rw [show (Real.log (k : ℝ) / (6 * A)) * sqfreeTotientSum W (R : ℝ) =
        (Real.log (k : ℝ) / (3 * A)) * ((1 / 2 : ℝ) * sqfreeTotientSum W (R : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hS_half_L (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc min c₁ c₂ * (sqfreeTotientSum W (R : ℝ)) ^ k
        ≤ c₁ * (sqfreeTotientSum W (R : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hS_nn k)
      _ = (1 / 2 : ℝ) * ((1 / (10 * A)) * sqfreeTotientSum W (R : ℝ)) ^ k := by
          dsimp [c₁]; rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) * μ₂ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h10A k) (by norm_num)
      _ ≤ D := hD_low_μ
  · calc min c₁ c₂ * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2)
        ≤ c₂ * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hS_nn _)
      _ = (1 / 8 : ℝ) * ((Real.log (k : ℝ) / (6 * A)) * sqfreeTotientSum W (R : ℝ)) ^ 2 *
            ((1 / (10 * A)) * sqfreeTotientSum W (R : ℝ)) ^ d := by
          dsimp [c₂]; rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ (1 / 8 : ℝ) * μ₁ ^ 2 * μ₂ ^ d :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6A 2)
              (by norm_num)) (pow_le_pow_left₀ (by positivity) h10A d)
            (pow_nonneg (by positivity) d) (by positivity)
      _ ≤ N_diag := hN_low_μ
  · have hL_ge_μ₂ : (A / 2) * μ₂ ≤ L := by
      have h1 := mul_le_mul_of_nonneg_left hmu2_high (by positivity : 0 ≤ A / 2)
      rwa [show (A / 2) * ((2 / A) * L) = L by field_simp [hA_pos.ne']] at h1
    have hμ₁_sq : ((Real.log (k : ℝ)) ^ 2 / (18 * A)) * L * μ₂ ≤ μ₁ ^ 2 := by
      refine (?_ : _ ≤ ((Real.log (k : ℝ) / (3 * A)) * L) ^ 2).trans
        (pow_le_pow_left₀ (by positivity) hmu1_low 2)
      rw [show ((Real.log (k : ℝ) / (3 * A)) * L) ^ 2 =
          ((Real.log (k : ℝ)) ^ 2 / (9 * A ^ 2)) * L * L by ring,
        show ((Real.log (k : ℝ)) ^ 2 / (18 * A)) * L * μ₂ =
          ((Real.log (k : ℝ)) ^ 2 / (9 * A ^ 2)) * L * ((A / 2) * μ₂) by
          field_simp [hA_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left hL_ge_μ₂ (by positivity)
    have hcoef : Real.log (k : ℝ) / 40000 ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ 2 / (144 * A) := by
      have hk_pos : (0 : ℝ) < k := by positivity
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hprod : Real.log (k : ℝ) * (144 * A) ≤
          Real.log (k : ℝ) * (11520 * (k : ℝ) * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [mul_pos hk_pos (sq_pos_of_pos (by linarith : 0 < Real.log (k : ℝ)))]
    calc (Real.log (k : ℝ) / 40000) * L * D
        ≤ ((k : ℝ) * (Real.log (k : ℝ)) ^ 2 / (144 * A)) * L * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hL_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ ≤ ((k : ℝ) * (Real.log (k : ℝ)) ^ 2 / (144 * A)) * L * μ₂ ^ k :=
          mul_le_mul_of_nonneg_left hD_up (by positivity)
      _ = ((k : ℝ) / 8) * (((Real.log (k : ℝ)) ^ 2 / (18 * A)) * L * μ₂) * μ₂ ^ d := by
          rw [show μ₂ ^ k = μ₂ ^ d * μ₂ from pow_succ μ₂ d]; ring
      _ ≤ ((k : ℝ) / 8) * μ₁ ^ 2 * μ₂ ^ d := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hμ₁_sq (by positivity)) (pow_nonneg hμ₂_pos.le d)
      _ = (k : ℝ) * ((1 / 8 : ℝ) * μ₁ ^ 2 * μ₂ ^ d) := by ring
      _ ≤ (k : ℝ) * N_diag := mul_le_mul_of_nonneg_left hN_low_μ (by positivity)

/-! ### 4. Concrete evaluation and sharpness witnesses -/

/-- Explicit evaluation witness: at $u = 1$, `Nat.simplexStepWeight 8 4 1 = 1`. -/
theorem simplexStepWeight_eight_four_one : simplexStepWeight 8 4 1 = 1 :=
  simplexStepWeight_one_right 8 4

/-- Explicit evaluation witness: the unit tuple `![1, 1]` has product $1 < 10$, squarefree and
coprime to $2$, so `Nat.maynardSimplexTuple 2 2 10 ![1, 1] = 1`. -/
theorem maynardSimplexTuple_two_two_ten_ones : maynardSimplexTuple 2 2 10 ![1, 1] = 1 := by
  have hprod : (∏ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) = 1 := by decide
  rw [maynardSimplexTuple_def, hprod, ite_eq_left ⟨by decide, squarefree_one, by decide⟩,
    Fin.prod_univ_two]; simp

/-- Coprimality-sharpness witness: the tuple `![2, 1]` has product $2 < 10$ and is squarefree,
but $\gcd(2, 2) \ne 1$, so `Nat.maynardSimplexTuple 2 2 10 ![2, 1] = 0`. -/
theorem maynardSimplexTuple_two_two_ten_two_one : maynardSimplexTuple 2 2 10 ![2, 1] = 0 := by
  have hprod : (∏ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) = 2 := by decide
  rw [maynardSimplexTuple_def, hprod, ite_eq_right]
  rintro ⟨_, _, hcop⟩; exact absurd hcop (by decide)

end Nat
