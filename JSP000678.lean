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

import JSP000678.Energy

/-!
# JSP-000678 / Erdős Problem #822 Root Proof Module

Clean-room Lean 4.36 formalization of Gabdullin–Iudelevich–Luca (2024),
Theorem 1.2 (`arXiv:2306.16035`): the set `{n + φ(n) : n ∈ ℕ}` has positive lower density.
-/

@[expose] public section

namespace JSP000678

/-- Re-exported pure-Mathlib lower-density positivity theorem for `{n + φ(n) : n ∈ ℕ}`. -/
theorem erdos_822_proof :
    0 < Filter.atTop.liminf fun (b : ℕ) ↦
      ((((Set.range fun n => n + Nat.totient n) ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) /
        ((Set.univ ∩ Set.Iio b).ncard : ℝ) :=
  erdos_822_main

end JSP000678
