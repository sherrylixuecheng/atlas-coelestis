import Coelestis.CondensedMatter.OneHoleSpinLift

/-!
# CD-77 · Symmetric hopping on the one-hole configuration graph (part of CD-11)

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

private lemma oneHole_spin_hop_inverse {ι : Type*} [DecidableEq ι] (i j : ι)
    (σ : oneHoleSpinConfig i) :
    oneHoleSpinHop j i (oneHoleSpinHop i j σ) = σ := by
  have he : oneHoleOccupiedSwap j i = (oneHoleOccupiedSwap i j).symm := by
    ext k
    change Equiv.swap j i k.val = Equiv.swap i j k.val
    rw [Equiv.swap_comm]
  funext k
  simp [oneHoleSpinHop, he]

noncomputable def oneHoleConfigWeight {ι : Type*} [DecidableEq ι] (W : ι → ι → ℝ)
    (x y : (i : ι) × oneHoleSpinConfig i) : ℝ := by
  classical
  exact if y.2 = oneHoleSpinHop x.1 y.1 x.2 then W x.1 y.1 else 0

theorem oneHole_config_weight_symmetric {ι : Type*} [DecidableEq ι] (W : ι → ι → ℝ)
    (hW : ∀ i j, W i j = W j i) (x y : (i : ι) × oneHoleSpinConfig i) :
    oneHoleConfigWeight W x y = oneHoleConfigWeight W y x := by
  classical
  have h : y.2 = oneHoleSpinHop x.1 y.1 x.2 ↔
      x.2 = oneHoleSpinHop y.1 x.1 y.2 := by
    constructor
    · intro h
      rw [h, oneHole_spin_hop_inverse]
    · intro h
      rw [h, oneHole_spin_hop_inverse]
  unfold oneHoleConfigWeight
  rw [h, hW x.1 y.1]

theorem oneHole_config_weight_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) (x : (i : ι) × oneHoleSpinConfig i) (j : ι) :
    ∑ τ : oneHoleSpinConfig j, oneHoleConfigWeight W x ⟨j, τ⟩ = W x.1 j := by
  classical
  unfold oneHoleConfigWeight
  simp

end Coelestis.CondensedMatter