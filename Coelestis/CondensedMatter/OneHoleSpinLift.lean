import Mathlib

/-!
# CD-11 · One-hole spin configurations and scalar eigenvector lift

Fix a hole and assign spin bits only to occupied sites. Hopping exchanges
the hole and the spin at the destination. This induces a bijection of
the spin configurations of the two hole fibers and fixes the uniform
spin configuration. For sign-definite hopping that depends only on
the two hole sites, an eigenvector of the scalar hopping matrix lifts
to an eigenvector constant on the spin fibers. Deriving the fermionic
sign from the projected Hubbard operator and sector connectivity
remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

abbrev oneHoleSpinConfig {ι : Type*} (i : ι) := {j : ι // j ≠ i} → Bool

def oneHoleOccupiedSwap {ι : Type*} [DecidableEq ι] (i j : ι) :
    {k : ι // k ≠ i} ≃ {k : ι // k ≠ j} :=
  (Equiv.swap i j).subtypeEquiv (fun k => by
    constructor
    · exact fun h he =>
        h ((Equiv.swap i j).injective (he.trans (Equiv.swap_apply_left i j).symm))
    · exact fun h he =>
        h ((congrArg (Equiv.swap i j) he).trans (Equiv.swap_apply_left i j)))

def oneHoleSpinHop {ι : Type*} [DecidableEq ι] (i j : ι) (σ : oneHoleSpinConfig i) :
    oneHoleSpinConfig j :=
  σ ∘ (oneHoleOccupiedSwap i j).symm

theorem oneHole_spin_hop_bijective {ι : Type*} [DecidableEq ι] (i j : ι) :
    Function.Bijective (oneHoleSpinHop i j) := by
  constructor
  · intro σ τ h
    funext a
    have ha := congrFun h (oneHoleOccupiedSwap i j a)
    simpa [oneHoleSpinHop] using ha
  · intro τ
    refine ⟨τ ∘ oneHoleOccupiedSwap i j, ?_⟩
    funext a
    simp [oneHoleSpinHop]

theorem oneHole_spin_hop_uniform {ι : Type*} [DecidableEq ι] (i j : ι) (b : Bool) :
    oneHoleSpinHop i j (fun _ => b) = fun _ => b := by
  rfl

theorem oneHole_scalar_eigenvector_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) (p : ι → ℝ) («λ» : ℝ)
    (he : ∀ i, ∑ j, W i j * p j = «λ» * p i) :
    let lift := fun (j : ι) (_σ : oneHoleSpinConfig j) => p j
    ∀ (i : ι) (σ : oneHoleSpinConfig i),
      (∑ j, W i j * lift j (oneHoleSpinHop i j σ)) = «λ» * lift i σ := by
  intro lift i σ
  exact he i

end Coelestis.CondensedMatter
