/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import MaxwellThreeEqualCharges

@[expose] public section

/-!
# Proved Solution

Supplies a complete, sorry-free Lean 4 proof of
`Arxiv.«2607.27197».maxwell_conjecture.variants.three_equal_magnitudes` matching `Challenge.lean`
verbatim and using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

Combines:
- 3D-to-planar reduction and collinear bound (`MaxwellThreeEqualCharges.Reduction`, adapted from
  `open-math-agents` PR `#4101` by `@brandonyee-cs`),
- planar mixed-sign bound (`MaxwellThreeEqualCharges.MixedSignsH2`, adapted from
  `open-math-agents` PR `#18825` by Pedro Bessa `@nijv`),
- planar equal-sign bound (`MaxwellThreeEqualCharges.EqualSignsH1`, from `open-math-agents`
  PR `#26131` by Eonwoo Yoo `@yooeonwoo`).
-/

namespace MaxwellConjecture

open Arxiv.«2607.27197»

theorem maxwell_conjecture.variants.three_equal_magnitudes (q : Fin 3 → ℝ)
    (a : Fin 3 → EuclideanSpace ℝ (Fin 3)) (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (hq' : ∀ i j, |q i| = |q j|)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).encard ≤ 4 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.main
    OMA.MaxwellH1Astra.H1_proof
    OMA.MaxwellH2.H2_proof
    q a ha hq hq' hnd

end MaxwellConjecture
