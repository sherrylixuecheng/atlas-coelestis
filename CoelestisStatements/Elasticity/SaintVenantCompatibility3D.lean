import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saint-Venant compatibility of a small strain in three dimensions

**Theory.** If a displacement field `u : ℝ³ → ℝ³` is of class `C³`, its small strain
`ε_ij = ½ (∂_j u_i + ∂_i u_j)` satisfies the Saint-Venant compatibility identities
`ε_ij,kl + ε_kl,ij − ε_ik,jl − ε_jl,ik = 0`, equivalently the incompatibility tensor
`(inc ε)_ij = e_ikl e_jmn ∂_k ∂_m ε_ln` (the double curl `∇ × ε × ∇`) vanishes.

**Setting and assumptions** (explicit hypotheses):
* Coordinates: `Vector 3 = Fin 3 → ℝ` from the vendored LeanSolid library (the same coordinates as
  the plane case in `Elasticity.AiryStressFunction`, EA-57.2), not `EuclideanSpace ℝ (Fin 3)`.
  Partial derivatives are LeanSolid's `partialDeriv f j x = fderiv ℝ f x (Pi.single j 1)`, and the
  strain is LeanSolid's `strainField u x i j`, reused verbatim.
* The strain component `ε_ij` is the scalar field `fun y => strainField u y i j`, and `ε_ij,kl` is
  written `partialDeriv (partialDeriv ε_ij k) l`.
* Regularity: every displacement component `fun x => u x i` is `C³` on all of `ℝ³` (hypothesis
  `hu`); this gives symmetry of all third partials.
* Index form: the identity is proved for **all 81** index choices `i j k l : Fin 3`; the six
  classical independent equations are instances.
* Incompatibility form: the Levi-Civita symbol is `leviCivita3 a b c = (b − a)(c − a)(c − b)/2` on
  the index values `0, 1, 2`, which is `+1` on even permutations of `(0,1,2)`, `−1` on odd ones and
  `0` on repeated indices. The sign convention `e_ikl e_jmn ε_ln,km` is one of several in the
  literature; vanishing does not depend on it.

Version: necessity of compatibility for smooth displacements on the whole space.

Proof sketch: each second partial of the strain is half the sum of two third partials of the
displacement components; third partials of a `C³` function are symmetric in all three directions
(two applications of LeanSolid's `partial_partial_comm`), so the four strain terms cancel in pairs.
For `inc ε`, one half is a contraction of the symbol `e_jmn` (antisymmetric in `m n`) with a tensor
symmetric in `m n`, the other a contraction of `e_ikl` with a tensor symmetric in `k l`.

Not covered: the converse (a `C²` symmetric field with `inc ε = 0` on a simply connected domain is
the strain of some displacement, unique up to rigid motion); multiply connected domains and the
Cesàro–Volterra path integral; strains defined only on open subsets; finite (Green–Lagrange)
strain and the Riemann-curvature form of compatibility. Sources to be checked.

Catalogue id: EA-61 (extension of EA-57). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

/-- Levi-Civita symbol on `Fin 3`, `e_abc = (b − a)(c − a)(c − b)/2` on the index values. -/
noncomputable def leviCivita3 (a b c : Fin 3) : ℝ :=
  (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) * (((c : ℕ) : ℝ) - ((a : ℕ) : ℝ)) *
    (((c : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / 2

/-- Incompatibility tensor `(inc ε)_ij = Σ e_ikl e_jmn ∂_m ∂_k ε_ln` of a symmetric-tensor field
given by its components `ε a b : LeanSolid.Math.Vector 3 → ℝ`. -/
noncomputable def incompatibility3 (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (i j : Fin 3) (x : LeanSolid.Math.Vector 3) : ℝ :=
  ∑ k, ∑ l, ∑ m, ∑ n, leviCivita3 i k l * leviCivita3 j m n *
    partialDeriv (partialDeriv (ε l n) k) m x

/-- **Saint-Venant compatibility, component form.** For a `C³` displacement of `ℝ³`, the small
strain satisfies `ε_ij,kl + ε_kl,ij − ε_ik,jl − ε_jl,ik = 0` for all 81 index choices. -/
theorem saintVenant_compatibility_3d (u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (hu : ∀ i, ContDiff ℝ 3 (fun x => u x i)) (i j k l : Fin 3) (x : LeanSolid.Math.Vector 3) :
    partialDeriv (partialDeriv (fun y => strainField u y i j) k) l x +
        partialDeriv (partialDeriv (fun y => strainField u y k l) i) j x -
        partialDeriv (partialDeriv (fun y => strainField u y i k) j) l x -
        partialDeriv (partialDeriv (fun y => strainField u y j l) i) k x = 0 := by
  sorry

/-- **Saint-Venant compatibility, incompatibility form.** For a `C³` displacement of `ℝ³`, the
incompatibility `inc ε = ∇ × ε × ∇` of its small strain vanishes identically. -/
theorem saintVenant_incompatibility_3d (u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (hu : ∀ i, ContDiff ℝ 3 (fun x => u x i)) (i j : Fin 3) (x : LeanSolid.Math.Vector 3) :
    incompatibility3 (fun a b y => strainField u y a b) i j x = 0 := by
  sorry

end Coelestis.Elasticity
