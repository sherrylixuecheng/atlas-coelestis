import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-!
# MF-01 · Hartree self-consistent field on a finite lattice

Real orbitals on a finite orthonormal site basis are independently normalized.
The one-body matrix is real symmetric and the pair interaction is a real symmetric
site density–density kernel. The product energy uses one term per unordered pair
of distinct particle labels. The field acting on an orbital uses the densities of
the other orbitals, with its own density omitted.

Freezing the other orbitals makes the energy a quadratic form plus a constant.
Its derivative along tangent directions gives the coupled Hartree eigenvalue
equations, and conversely those equations give constrained stationarity. This
product ansatz imposes no inter-orbital orthogonality or exchange, and the theorem
concerns first-order stationarity without a claim of minimization or iteration
convergence. The continuum Coulomb problem is outside this setting.
-/

namespace Coelestis.MeanField

open Matrix

set_option autoImplicit false

variable {site particle : Type*} [Fintype site] [Fintype particle]
variable [DecidableEq site] [DecidableEq particle]

/-- Direct density–density interaction between two distinct factors of the product state. -/
noncomputable def hartreePair (W : Matrix site site ℝ) (u v : site → ℝ) : ℝ :=
  ∑ x, ∑ y, (u x)^2 * W x y * (v y)^2

/-- Energy expectation of the normalized product state, extended polynomially off the
normalization constraint. The factor one half compensates for the ordered pair sum. -/
noncomputable def hartreeEnergy (H W : Matrix site site ℝ) (u : particle → site → ℝ) : ℝ :=
  (∑ i, u i ⬝ᵥ (H *ᵥ u i)) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then 0 else hartreePair W (u i) (u j)

/-- One-body matrix in the direct field of the other orbitals. -/
noncomputable def hartreeField (H W : Matrix site site ℝ) (u : particle → site → ℝ)
    (i : particle) : Matrix site site ℝ :=
  H + diagonal (fun x => ∑ j ∈ Finset.univ.erase i, ∑ y, W x y * (u j y)^2)

/-- **MF-01.1.** Varying one orbital changes the energy by the change of its direct-field
quadratic form. The normalization constraint is needed only for stationarity. -/
theorem hartreeEnergy_update (H W : Matrix site site ℝ) (hW : W.IsSymm)
    (u : particle → site → ℝ) (i : particle) (v : site → ℝ) :
    hartreeEnergy H W (Function.update u i v) - hartreeEnergy H W u =
      v ⬝ᵥ (hartreeField H W u i *ᵥ v) - u i ⬝ᵥ (hartreeField H W u i *ᵥ u i) := by
  sorry

/-- First-order stationarity for each orbital in every direction tangent to its unit sphere. -/
def hartreeStationary (H W : Matrix site site ℝ) (u : particle → site → ℝ) : Prop :=
  ∀ i d, u i ⬝ᵥ d = 0 →
    HasDerivAt (fun t : ℝ => hartreeEnergy H W (Function.update u i (u i + t • d))) 0 0

/-- **MF-01.2.** Independently normalized real product orbitals are stationary for the product
energy exactly when each is an eigenvector of its own direct-field matrix. -/
theorem hartreeStationary_iff (H W : Matrix site site ℝ) (hH : H.IsSymm) (hW : W.IsSymm)
    (u : particle → site → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    hartreeStationary H W u ↔
      ∀ i, ∃ ε : ℝ, hartreeField H W u i *ᵥ u i = ε • u i := by
  sorry

end Coelestis.MeanField
