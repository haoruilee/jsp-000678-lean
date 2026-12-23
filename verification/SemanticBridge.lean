/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

import Solution

@[expose] public section

/-!
# Semantic Bridge for JSP-000678 / Erdős Problem #822

Connects `Erdos822.erdos_822` (stated with `Set.lowerDensity` and `Set.partialDensity`)
to an unfolded pure-Mathlib lower-density statement using only `Finset.range`, `Finset.filter`,
`Nat.totient`, and `Filter.liminf`.
-/

namespace JSP000678Bridge

open Classical in
/-- Unfolded pure-Mathlib form of `Erdos822.erdos_822`:
`liminf_{b → ∞} #{m < b : ∃ n, n + φ(n) = m} / b > 0`. -/
theorem erdos_822_unfolded :
    0 < Filter.atTop.liminf fun (b : ℕ) ↦
      (((Finset.range b).filter (fun m ↦ ∃ n : ℕ, n + Nat.totient n = m)).card : ℝ) / (b : ℝ) := by
  have h := Erdos822.erdos_822
  have heq : (fun b : ℕ ↦
      (Set.range fun n => n + Nat.totient n).partialDensity Set.univ b) =
      (fun b : ℕ ↦
        (((Finset.range b).filter (fun m ↦ ∃ n : ℕ, n + Nat.totient n = m)).card : ℝ) /
          (b : ℝ)) := by
    funext b
    dsimp [Set.partialDensity]
    have hnum : (((Set.range fun n => n + Nat.totient n) ∩ Set.univ) ∩ Set.Iio b) =
        (((Finset.range b).filter (fun m ↦ ∃ n : ℕ, n + Nat.totient n = m) : Finset ℕ) : Set ℕ) := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_univ, and_true, Set.mem_Iio,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      tauto
    have hden : (Set.univ ∩ Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext m; simp
    rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  change 0 < Filter.atTop.liminf (fun b : ℕ ↦
    (Set.range fun n => n + Nat.totient n).partialDensity Set.univ b) at h
  rwa [heq] at h

end JSP000678Bridge
