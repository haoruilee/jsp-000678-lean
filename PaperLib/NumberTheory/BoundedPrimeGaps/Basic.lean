module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.NumberTheory.Primorial

import Mathlib.Combinatorics.Pigeonhole

/-!
# Prime-Admissible Finite Sets, Primorial Pigeonhole Extraction, and Prime Difference Sets

This module develops the arithmetic and combinatorial foundations of prime-admissible finite subsets
of `ℕ` and the integer prime difference set `Int.primeSet - Int.primeSet` in Lean with standard
axioms:
* **Prime-admissible finite sets (`Finset.IsPrimeAdmissible`)**: finite subsets `H ⊆ ℕ` omitting at
  least one residue class modulo every prime `p`, finite-prime reduction to
  `p ∈ Finset.Icc 2 H.card` and computable `DecidablePred` instance, downward subset heredity,
  rightward additive translation invariance, positive witnesses (`∅`, `{a}`, `{0, 2}`), and
  non-admissible discrete intervals (`{0, 1}` and `Finset.range m` for `2 ≤ m`);
* **Arbitrarily large prime-admissible sets and primorial pigeonhole extraction**: unconditional
  existence of prime-admissible sets of every cardinality `k : ℕ` via primes strictly above `k`, and
  pigeonhole extraction modulo `primorial k` of a `k`-element subset `T ⊆ S` whose minimum-shifted
  translate `T.image (· - t₀)` is prime-admissible whenever `primorial k * (k - 1) + 1 ≤ S.card`;
* **Integer prime set and prime difference set (`Int.primeSet`)**: membership characterizations for
  `Int.primeSet` and `Int.primeSet - Int.primeSet`, negation symmetry, small differences `0, 1, 2`,
  the parity obstruction `7 ∉ Int.primeSet - Int.primeSet`, and the `2`-element counterexample
  `S = {1, 8}` avoiding `Int.primeSet - Int.primeSet`;
* **Unconditional prime-cluster base cases and sharpness**: unconditional validity of the
  prime-cluster property at `m = 0` and `m = 1`, local congruence obstruction on non-admissible sets
  and `Finset.range m` (`2 ≤ m`), failure of universal cluster existence without
  `Finset.IsPrimeAdmissible`, and necessity of `m ≤ H.card`.

## Main declarations

* `Finset.IsPrimeAdmissible`, `Finset.isPrimeAdmissible_def`, `Finset.isPrimeAdmissible_iff`,
  `Finset.isPrimeAdmissible_iff_le_card`, `Finset.instDecidablePredIsPrimeAdmissible`:
  prime-admissibility of finite subsets of `ℕ`, finite-prime characterization, and decidability.
* `Finset.IsPrimeAdmissible.subset`, `Finset.card_image_add_right_mod`,
  `Finset.isPrimeAdmissible_image_add_right`, `Finset.isPrimeAdmissible_empty`,
  `Finset.isPrimeAdmissible_singleton`, `Finset.isPrimeAdmissible_zero_two`,
  `Finset.not_isPrimeAdmissible_zero_one`, `Finset.not_isPrimeAdmissible_range`: closure properties
  and small positive/negative benchmarks.
* `Nat.exists_isPrimeAdmissible_card_eq`, `Finset.exists_translate_isPrimeAdmissible_of_primorial`:
  existence of prime-admissible sets of every cardinality and primorial pigeonhole extraction.
* `Int.primeSet`, `Int.primeSet_def`, `Int.mem_primeSet_iff`, `Int.mem_primeSet_sub_self_iff`,
  `Int.zero_mem_primeSet_sub_self`, `Int.neg_primeSet_sub_self`, `Int.one_mem_primeSet_sub_self`,
  `Int.two_mem_primeSet_sub_self`, `Int.seven_notMem_primeSet_sub_self`,
  `Int.exists_finset_card_two_diff_notMem_primeSet_sub_self`: integer prime set, prime difference
  set, small elements, and parity obstruction at `7`.
* `Nat.admissible_prime_clusters_zero`, `Nat.admissible_prime_clusters_one`,
  `Nat.not_prime_clusters_card_of_not_isPrimeAdmissible`, `Nat.not_prime_clusters_range_of_two_le`,
  `Nat.not_forall_prime_clusters_without_admissible`, `Nat.not_prime_clusters_of_card_lt`:
  unconditional `m = 0, 1` base cases and hypothesis-sharpness counterexamples.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Prime-Admissible Finite Subsets of `ℕ` -/

namespace Finset

/-- A finite set `H ⊆ ℕ` is *prime-admissible* if for every prime `p`, the reductions of `H` modulo
`p` occupy strictly fewer than `p` residue classes. -/
def IsPrimeAdmissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p

/-- Definitional equality for `Finset.IsPrimeAdmissible`. -/
theorem isPrimeAdmissible_def (H : Finset ℕ) :
    H.IsPrimeAdmissible = (∀ p : ℕ, p.Prime → (H.image (· % p)).card < p) :=
  rfl

/-- Unfolding characterization of `Finset.IsPrimeAdmissible` in terms of residue counts modulo
primes. -/
@[grind =]
theorem isPrimeAdmissible_iff {H : Finset ℕ} :
    H.IsPrimeAdmissible ↔ ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p :=
  Iff.rfl

/-- Finite-prime characterization of `Finset.IsPrimeAdmissible`: it suffices to check primes `p`
with `2 ≤ p ≤ H.card`, since `H.card < p` automatically implies `(H.image (· % p)).card < p`. -/
theorem isPrimeAdmissible_iff_le_card (H : Finset ℕ) :
    H.IsPrimeAdmissible ↔ ∀ p ∈ Finset.Icc 2 H.card, p.Prime → (H.image (· % p)).card < p := by
  refine ⟨fun h p _ hp ↦ h p hp, fun h p hp ↦ ?_⟩
  rcases le_or_gt p H.card with hle | hgt
  · exact h p (mem_Icc.mpr ⟨hp.two_le, hle⟩) hp
  · exact card_image_le.trans_lt hgt

/-- Computable decidability of `Finset.IsPrimeAdmissible` via bounded quantification over
`Finset.Icc 2 H.card`. -/
instance instDecidablePredIsPrimeAdmissible : DecidablePred Finset.IsPrimeAdmissible :=
  fun H ↦ decidable_of_iff _ (isPrimeAdmissible_iff_le_card H).symm

/-- Hereditary closure of `Finset.IsPrimeAdmissible` under subset inclusion. -/
theorem IsPrimeAdmissible.subset {H₁ H₂ : Finset ℕ} (h : H₂.IsPrimeAdmissible)
    (hsub : H₁ ⊆ H₂) : H₁.IsPrimeAdmissible :=
  fun p hp ↦ (card_le_card (image_subset_image hsub)).trans_lt (h p hp)

/-- Rightward additive translation by `c` preserves the number of occupied residue classes modulo
every `p : ℕ`. -/
theorem card_image_add_right_mod (H : Finset ℕ) (c p : ℕ) :
    ((H.image (· + c)).image (· % p)).card = (H.image (· % p)).card := by
  have himg : (H.image (· + c)).image (· % p) =
      (H.image (· % p)).image (fun r ↦ (r + c) % p) := by
    rw [image_image, image_image]
    exact image_congr fun x _ ↦ Nat.mod_add_mod x p c |>.symm
  rw [himg]
  refine card_image_of_injOn fun r₁ hr₁ r₂ hr₂ hmod ↦ ?_
  obtain ⟨x₁, _, rfl⟩ := mem_image.mp hr₁
  obtain ⟨x₂, _, rfl⟩ := mem_image.mp hr₂
  have hcancel : (x₁ % p) % p = (x₂ % p) % p :=
    Nat.ModEq.add_right_cancel' c hmod
  simpa only [Nat.mod_mod] using hcancel

/-- Rightward additive translation `h ↦ h + c` preserves and reflects prime-admissibility. -/
theorem isPrimeAdmissible_image_add_right (H : Finset ℕ) (c : ℕ) :
    (H.image (· + c)).IsPrimeAdmissible ↔ H.IsPrimeAdmissible := by
  simp only [isPrimeAdmissible_iff, card_image_add_right_mod]

/-- The empty `Finset ℕ` is prime-admissible. -/
@[simp]
theorem isPrimeAdmissible_empty : (∅ : Finset ℕ).IsPrimeAdmissible :=
  fun _ hp ↦ by simpa using hp.pos

/-- Every singleton `{a}` in `ℕ` is prime-admissible. -/
@[simp]
theorem isPrimeAdmissible_singleton (a : ℕ) : ({a} : Finset ℕ).IsPrimeAdmissible :=
  fun _ hp ↦ by simpa using hp.one_lt

/-- The twin-prime shift set `{0, 2}` is prime-admissible. -/
theorem isPrimeAdmissible_zero_two : ({0, 2} : Finset ℕ).IsPrimeAdmissible := by
  decide

/-- The consecutive pair `{0, 1}` covers both residue classes modulo `2` and is not
prime-admissible. -/
theorem not_isPrimeAdmissible_zero_one : ¬ ({0, 1} : Finset ℕ).IsPrimeAdmissible := by
  decide

/-- For every `m ≥ 2`, `Finset.range m` contains `{0, 1}` and is therefore not prime-admissible. -/
theorem not_isPrimeAdmissible_range {m : ℕ} (hm : 2 ≤ m) :
    ¬ (Finset.range m).IsPrimeAdmissible := by
  intro h
  refine not_isPrimeAdmissible_zero_one (h.subset fun x hx ↦ ?_)
  simp only [mem_insert, mem_singleton, mem_range] at hx ⊢
  omega

/-! ### 2. Primorial Pigeonhole Extraction -/

/-- **Primorial pigeonhole extraction**: if `1 ≤ k` and `primorial k * (k - 1) + 1 ≤ S.card`, then
`S` contains an element `t₀ ∈ S` and a `k`-element subset `T ⊆ S` bounded below by `t₀` whose
shifted set `T.image (· - t₀)` is prime-admissible. -/
theorem exists_translate_isPrimeAdmissible_of_primorial {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : primorial k * (k - 1) + 1 ≤ S.card) :
    ∃ t₀ ∈ S, ∃ T ⊆ S, T.card = k ∧ (∀ t ∈ T, t₀ ≤ t) ∧
      (T.image (· - t₀)).IsPrimeAdmissible := by
  let P := primorial k
  have hP : 0 < P := primorial_pos k
  have hmap : ∀ a ∈ S, a % P ∈ Finset.range P :=
    fun a _ ↦ mem_range.mpr (Nat.mod_lt a hP)
  have hmul : (Finset.range P).card * (k - 1) < S.card := by
    rw [card_range]
    exact lt_of_lt_of_le (Nat.lt_succ_self (P * (k - 1))) hS
  obtain ⟨r, _, hr_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hmul
  have hk_fiber : k ≤ (S.filter (fun x ↦ x % P = r)).card := by omega
  obtain ⟨T, hTF, hTcard⟩ := exists_subset_card_eq hk_fiber
  have hTS : T ⊆ S := hTF.trans (filter_subset _ S)
  have hTne : T.Nonempty := card_pos.mp (by omega)
  let t₀ := T.min' hTne
  have ht₀T : t₀ ∈ T := min'_mem T hTne
  refine ⟨t₀, hTS ht₀T, T, hTS, hTcard, fun t ht ↦ min'_le T t ht, ?_⟩
  intro p hp
  rcases le_or_gt p k with hpk | hkp
  · have hp_dvd_P : p ∣ P := hp.dvd_primorial_iff.mpr hpk
    have hsub_zero : (T.image (· - t₀)).image (· % p) ⊆ {0} := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      obtain ⟨t, htT, rfl⟩ := mem_image.mp hy
      have ht_mod : t % P = r := (mem_filter.mp (hTF htT)).2
      have ht₀_mod : t₀ % P = r := (mem_filter.mp (hTF ht₀T)).2
      have hmodEq : t₀ ≡ t [MOD P] := ht₀_mod.trans ht_mod.symm
      have hP_dvd : P ∣ t - t₀ := (Nat.modEq_iff_dvd' (min'_le T t htT)).mp hmodEq
      exact mem_singleton.mpr (Nat.mod_eq_zero_of_dvd (hp_dvd_P.trans hP_dvd))
    exact (card_le_card hsub_zero).trans_lt (by simpa using hp.one_lt)
  · exact card_image_le.trans_lt (card_image_le.trans_lt (hTcard ▸ hkp))

end Finset

/-! ### 3. Unconditional Existence of Prime-Admissible Sets of Every Cardinality -/

namespace Nat

private lemma exists_finset_primes_gt (B : ℕ) :
    ∀ m : ℕ, ∃ H : Finset ℕ, H.card = m ∧ ∀ q ∈ H, q.Prime ∧ B < q
  | 0 => ⟨∅, Finset.card_empty, by simp⟩
  | m + 1 => by
    obtain ⟨H, hcard, hH⟩ := exists_finset_primes_gt B m
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max B (H.sup id) + 1)
    have hBp : B < p := lt_of_le_of_lt (le_max_left B (H.sup id)) (by omega)
    have hp_notMem : p ∉ H := by
      intro hpH
      have hp_le : p ≤ H.sup id := Finset.le_sup (f := id) hpH
      have hmax : p ≤ max B (H.sup id) := hp_le.trans (le_max_right B _)
      omega
    refine ⟨insert p H, by rw [Finset.card_insert_of_notMem hp_notMem, hcard], fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqH
    · exact ⟨hp, hBp⟩
    · exact hH q hqH

/-- For every `k : ℕ`, there exists a prime-admissible finite set `H ⊆ ℕ` with `H.card = k`
(constructed from `k` distinct primes strictly larger than `k`). -/
theorem exists_isPrimeAdmissible_card_eq (k : ℕ) :
    ∃ H : Finset ℕ, H.card = k ∧ H.IsPrimeAdmissible := by
  obtain ⟨H, hcard, hH⟩ := exists_finset_primes_gt k k
  refine ⟨H, hcard, (Finset.isPrimeAdmissible_iff_le_card H).mpr fun p hp_mem hp ↦ ?_⟩
  have hpk : p ≤ k := hcard ▸ (Finset.mem_Icc.mp hp_mem).2
  have hsub : H.image (· % p) ⊆ Finset.Ico 1 p := by
    intro r hr
    obtain ⟨q, hqH, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hq, hkq⟩ := hH q hqH
    have hmod_lt : q % p < p := Nat.mod_lt q hp.pos
    have hmod_ne : q % p ≠ 0 := by
      intro hzero
      have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hzero
      have hqp : p = q := (hq.dvd_iff_eq hp.ne_one).mp hdvd |>.symm
      omega
    exact Finset.mem_Ico.mpr ⟨by omega, hmod_lt⟩
  have hcard_le : (H.image (· % p)).card ≤ (Finset.Ico 1 p).card := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard_le
  have hp_pos : 0 < p := hp.pos
  omega

end Nat

/-! ### 4. Integer Prime Set and Prime Difference Set -/

namespace Int

/-- The set `{p : ℤ | ∃ q : ℕ, q.Prime ∧ (q : ℤ) = p}` of natural-number primes embedded in `ℤ`. -/
def primeSet : Set ℤ :=
  (Nat.cast : ℕ → ℤ) '' {p : ℕ | p.Prime}

/-- Definitional unfolding of `Int.primeSet`. -/
theorem primeSet_def : Int.primeSet = (Nat.cast : ℕ → ℤ) '' {p : ℕ | p.Prime} :=
  rfl

/-- Membership characterization for `Int.primeSet`. -/
@[simp, grind =]
theorem mem_primeSet_iff {z : ℤ} : z ∈ Int.primeSet ↔ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = z := by
  simp [primeSet_def]

/-- An integer `d` lies in the pointwise prime difference set `Int.primeSet - Int.primeSet` if and
only if `d = (p : ℤ) - (q : ℤ)` for some prime natural numbers `p` and `q`. -/
theorem mem_primeSet_sub_self_iff {d : ℤ} :
    d ∈ Int.primeSet - Int.primeSet ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) - (q : ℤ) = d := by
  rw [Set.mem_sub]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_primeSet_iff.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_primeSet_iff.mp hy
    exact ⟨p, q, hp, hq, rfl⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p, mem_primeSet_iff.mpr ⟨p, hp, rfl⟩, q, mem_primeSet_iff.mpr ⟨q, hq, rfl⟩, rfl⟩

/-- Zero is a difference of two primes (`2 - 2 = 0`). -/
theorem zero_mem_primeSet_sub_self : (0 : ℤ) ∈ Int.primeSet - Int.primeSet :=
  mem_primeSet_sub_self_iff.mpr ⟨2, 2, Nat.prime_two, Nat.prime_two, sub_self _⟩

/-- The prime difference set `Int.primeSet - Int.primeSet` is symmetric under negation. -/
theorem neg_primeSet_sub_self : -(Int.primeSet - Int.primeSet) = Int.primeSet - Int.primeSet :=
  neg_sub Int.primeSet Int.primeSet

/-- One is a difference of two primes (`3 - 2 = 1`). -/
theorem one_mem_primeSet_sub_self : (1 : ℤ) ∈ Int.primeSet - Int.primeSet :=
  mem_primeSet_sub_self_iff.mpr ⟨3, 2, Nat.prime_three, Nat.prime_two, by norm_num⟩

/-- Two is a difference of two primes (`5 - 3 = 2`). -/
theorem two_mem_primeSet_sub_self : (2 : ℤ) ∈ Int.primeSet - Int.primeSet :=
  mem_primeSet_sub_self_iff.mpr ⟨5, 3, by decide, Nat.prime_three, by norm_num⟩

/-- Parity obstruction: `7` cannot be written as the difference of two prime natural numbers. -/
theorem seven_notMem_primeSet_sub_self : (7 : ℤ) ∉ Int.primeSet - Int.primeSet := by
  rw [mem_primeSet_sub_self_iff]
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp_eq : p = q + 7 := by omega
  subst hp_eq
  rcases hq.eq_two_or_odd with rfl | hq_odd
  · exact absurd hp (by decide)
  · have hmod : (q + 7) % 2 = 0 := by omega
    have hdvd : 2 ∣ q + 7 := Nat.dvd_of_mod_eq_zero hmod
    have heq : q + 7 = 2 := (hp.dvd_iff_eq (by decide)).mp hdvd
    omega

/-- There exists a `2`-element subset `S ⊆ ℕ` (witnessed by `S = {1, 8}`) whose positive pairwise
difference does not belong to `Int.primeSet - Int.primeSet`. -/
theorem exists_finset_card_two_diff_notMem_primeSet_sub_self :
    ∃ S : Finset ℕ, S.card = 2 ∧
      ∀ s ∈ S, ∀ t ∈ S, t < s → ((s : ℤ) - (t : ℤ)) ∉ Int.primeSet - Int.primeSet := by
  refine ⟨{1, 8}, by decide, fun s hs t ht hts ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  have hdiff : (s : ℤ) - (t : ℤ) = 7 := by omega
  rw [hdiff]
  exact seven_notMem_primeSet_sub_self

end Int

/-! ### 5. Unconditional Prime-Cluster Base Cases (`m = 0, 1`) and Hypothesis Sharpness -/

namespace Nat

/-- Unconditional `m = 0` base case of the prime-cluster property (with `k = 0`). -/
theorem admissible_prime_clusters_zero :
    ∃ k : ℕ, 0 ≤ k ∧ ∀ H : Finset ℕ, H.card = k → H.IsPrimeAdmissible →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card :=
  ⟨0, Nat.zero_le 0, fun _ _ _ N ↦ ⟨N, le_rfl, Nat.zero_le _⟩⟩

/-- Unconditional `m = 1` base case of the prime-cluster property (with `k = 1`, proved from
Euclid's theorem on the infinitude of primes). -/
theorem admissible_prime_clusters_one :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ H : Finset ℕ, H.card = k → H.IsPrimeAdmissible →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  refine ⟨1, le_rfl, fun H hcard _ N ↦ ?_⟩
  obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + h₀)
  refine ⟨p - h₀, by omega, ?_⟩
  have hmem : h₀ ∈ H.filter (fun h ↦ Nat.Prime ((p - h₀) + h)) := by
    rw [Finset.mem_filter, hh₀]
    refine ⟨Finset.mem_singleton_self h₀, ?_⟩
    have heq : p - h₀ + h₀ = p := by omega
    rwa [heq]
  exact Finset.card_pos.mpr ⟨h₀, hmem⟩

/-- Local congruence obstruction: if `H : Finset ℕ` is not prime-admissible, then `n + H` cannot
consist entirely of primes for arbitrarily large `n`. -/
theorem not_prime_clusters_card_of_not_isPrimeAdmissible {H : Finset ℕ}
    (hH : ¬ H.IsPrimeAdmissible) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ H.card ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  rw [Finset.isPrimeAdmissible_iff] at hH
  push Not at hH
  obtain ⟨p, hp, hp_card⟩ := hH
  have hsub_range : H.image (· % p) ⊆ Finset.range p :=
    fun r hr ↦ by
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt h hp.pos)
  have himg_eq : H.image (· % p) = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub_range (by simpa only [Finset.card_range] using hp_card)
  intro hall
  obtain ⟨n, hn_ge, hn_card⟩ := hall (p + 1)
  have hfilt_eq : H.filter (fun h ↦ Nat.Prime (n + h)) = H :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ H) hn_card
  have hr_mem : (p - n % p) % p ∈ H.image (· % p) := by
    rw [himg_eq, Finset.mem_range]
    exact Nat.mod_lt _ hp.pos
  obtain ⟨h, hhH, hh_mod⟩ := Finset.mem_image.mp hr_mem
  have hprime_nh : Nat.Prime (n + h) := by
    have hh_filt : h ∈ H.filter (fun x ↦ Nat.Prime (n + x)) := by rwa [hfilt_eq]
    exact (Finset.mem_filter.mp hh_filt).2
  have hn_lt : n % p < p := Nat.mod_lt n hp.pos
  have hsum_mod : (n + h) % p = 0 := by
    rw [Nat.add_mod, hh_mod, Nat.add_mod_mod]
    have hsum : n % p + (p - n % p) = p := by omega
    rw [hsum, Nat.mod_self]
  have hdvd : p ∣ n + h := Nat.dvd_of_mod_eq_zero hsum_mod
  have heq : p = n + h := (hprime_nh.dvd_iff_eq hp.ne_one).mp hdvd |>.symm
  omega

/-- For `2 ≤ m`, the discrete interval `Finset.range m` cannot contain `m` primes in
`n + Finset.range m` for arbitrarily large `n`. -/
theorem not_prime_clusters_range_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      m ≤ ((Finset.range m).filter (fun h ↦ Nat.Prime (n + h))).card := by
  have hnot := not_prime_clusters_card_of_not_isPrimeAdmissible
    (Finset.not_isPrimeAdmissible_range hm)
  rwa [Finset.card_range] at hnot

/-- Sharpness of `Finset.IsPrimeAdmissible`: for every `2 ≤ m`, it is false that every
`H : Finset ℕ` with `m ≤ H.card` produces `m` primes in `n + H` for arbitrarily large `n`. -/
theorem not_forall_prime_clusters_without_admissible {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ H : Finset ℕ, m ≤ H.card →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  intro hall
  exact not_prime_clusters_range_of_two_le hm
    (hall (Finset.range m) (by rw [Finset.card_range]))

/-- Sharpness of `m ≤ H.card`: if `H.card < m`, then `n + H` never contains `m` primes. -/
theorem not_prime_clusters_of_card_lt {H : Finset ℕ} {m : ℕ} (hcard : H.card < m) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card := by
  intro hall
  obtain ⟨n, _, hm_le⟩ := hall 0
  exact not_le_of_gt ((Finset.card_filter_le H _).trans_lt hcard) hm_le

end Nat
