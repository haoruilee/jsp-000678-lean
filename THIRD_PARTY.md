# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Formal Library Dependencies (Vendored Minimal Pure-Mathlib Slices)

- **`leanprover-community/mathlib4`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `v4.36.0`)
  - License: Apache License 2.0.
- **`google-deepmind/formal-papers`** (`PaperLib`) at commit `91adefe6461210c45db016e24d90cbff62062886`
  - License: Apache License 2.0 (`licenses/FormalPapers-Apache-2.0.txt`).
  - Scope: **25** unmodified `.lean` files providing the unconditional Maynard–Tao multidimensional Selberg sieve, simplex concentration, and composite-modulus Bombieri–Vinogradov lemmas.
- **`TauCetiProject/TauCeti`** at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
  - License: Apache License 2.0 (`licenses/TauCeti-Apache-2.0.txt`).
  - Scope: **70** unmodified `.lean` files (transitive `TauCeti` import closure of the vendored `PaperLib` modules).
- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/822.lean`, `FormalConjecturesForMathlib/Data/Set/Density.lean`)
  - License: Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors).
  - Reference specification for `Erdos822.erdos_822`, `Set.partialDensity`, and `Set.lowerDensity`.

## Mathematical Source

- **Mikhail R. Gabdullin, Vitalii V. Iudelevich, and Florian Luca**, *Numbers of the form $k + f(k)$*, J. Number Theory 262 (2024), 58–85 (`arXiv:2306.16035`, `[GIL24]`).
  Clean-room formalization of Section 5.1 proving that `{n + φ(n) : n ∈ ℕ}` has positive lower natural density (`Erdos822.erdos_822`).
