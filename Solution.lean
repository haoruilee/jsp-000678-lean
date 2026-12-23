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

import JSP000678

@[expose] public section

/-!
# JSP-000678 / Erdős Problem #822 (Palomar Solution)

Exact statement of `Erdos822.erdos_822` matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/822.lean` in `google-deepmind/formal-conjectures`, with
`Set.partialDensity` and `Set.lowerDensity` reproduced verbatim from
`FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

open Filter

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos822

/--
Does the set of integers of the form $n + \varphi(n)$ have positive (lower) density?

[GIL24] proved this was true.
-/
theorem erdos_822 :
    0 < (Set.range fun n => n + Nat.totient n).lowerDensity :=
  JSP000678.erdos_822_proof

end Erdos822
