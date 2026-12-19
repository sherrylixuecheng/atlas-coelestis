import CoelestisStatements.CondensedMatter.OneHoleSpinLift

/-!
# CD-11 · Symmetric hopping on the one-hole configuration graph

Lift a scalar site hopping matrix to configurations containing one
hole and a spin at each occupied site. The inverse hop restores
every occupied spin, so the configuration matrix is symmetric and
keeps the row sum of the scalar matrix. This constructs the
configuration-space matrix used in the sign-definite argument.
The Hubbard sign reduction and connectedness within magnetization
sectors remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem oneHole_spin_hop_inverse {ι : Type*} [DecidableEq ι] (i j : ι)
    (σ : oneHoleSpinConfig i) :
    oneHoleSpinHop j i (oneHoleSpinHop i j σ) = σ := by
  sorry

noncomputable def oneHoleConfigWeight {ι : Type*} [DecidableEq ι] (W : ι → ι → ℝ)
    (x y : (i : ι) × oneHoleSpinConfig i) : ℝ := by
  classical
  exact if y.2 = oneHoleSpinHop x.1 y.1 x.2 then W x.1 y.1 else 0

theorem oneHole_config_weight_symmetric {ι : Type*} [DecidableEq ι] (W : ι → ι → ℝ)
    (hW : ∀ i j, W i j = W j i) (x y : (i : ι) × oneHoleSpinConfig i) :
    oneHoleConfigWeight W x y = oneHoleConfigWeight W y x := by
  sorry

theorem oneHole_config_weight_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) (x : (i : ι) × oneHoleSpinConfig i) (j : ι) :
    ∑ τ : oneHoleSpinConfig j, oneHoleConfigWeight W x ⟨j, τ⟩ = W x.1 j := by
  sorry

end Coelestis.CondensedMatter
