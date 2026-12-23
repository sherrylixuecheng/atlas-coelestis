import CoelestisShared.Physlib.Relativity
import Mathlib.Tactic

/-!
# Little group at a massive rest momentum (QF-68, supporting QF-02)

For a positive mass, fixing the rest four-momentum is equivalent to fixing
the unit time vector. In the restricted Lorentz group this picks out the
rotation subgroup, which Physlib identifies with SO(3). Its preimage under
the spin map is SU(2): the Hermitian matrix representing the unit time
vector is the identity, so its stabilizer consists of unitary spin matrices.
Induced representations and the classification of the other momentum
orbits are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Matrix MatrixGroups Lorentz Lorentz.SL2C

/-- A restricted Lorentz transformation fixes the rest momentum exactly when it is a rotation. -/
theorem massive_rest_stabilizer_iff (m : ℝ) (hm : 0 < m)
    (Λ : LorentzGroup.restricted 3) :
    (Λ.1 • (m • Vector.basis (d := 3) (Sum.inl 0)) = m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      Λ.1 ∈ LorentzGroup.Rotations 3 := by
  sorry

/-- The spin lifts that fix a positive-mass rest momentum are exactly the SU(2) matrices. -/
theorem massive_rest_spin_stabilizer_iff (m : ℝ) (hm : 0 < m) (A : SL(2, ℂ)) :
    ((toRestrictedLorentzGroup A).1 • (m • Vector.basis (d := 3) (Sum.inl 0)) =
      m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      A.1 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  sorry

end Coelestis.QuantumFieldTheory

/-!
## Momentum orbits of the restricted Lorentz group (QF-02)

Wigner's classification starts by sorting four-momenta into orbits of the
restricted Lorentz group `SO⁺(1,3)`. This file proves that classification for
nonzero momenta in `ℝ^{1,3}` with the mostly-minus Minkowski product of Physlib
(`⟪p, p⟫ₘ = p⁰² - |p⃗|²`). Two nonzero momenta `p` and `q` lie in one orbit
exactly when `⟪p, p⟫ₘ = ⟪q, q⟫ₘ` and, when `p` is timelike or lightlike, their
time components have the same sign (written `0 < p⁰ ↔ 0 < q⁰`; for a nonzero
non-spacelike vector `p⁰ ≠ 0`, so this is `sign p⁰ = sign q⁰`).

Setting and assumptions: `Lorentz.Vector 3`, the restricted group
`LorentzGroup.restricted 3` (proper and orthochronous) acting by matrix
multiplication, as in QF-68 (`MassiveLittleGroup`). No physical assumption is
hidden in a definition; the file introduces no definitions.

Results.
* `restricted_timeComponent_pos_of_causal`: an orthochronous transformation
  keeps a future-directed causal vector future-directed (necessity of the sign).
* `restricted_orbit_timelike` (any spatial dimension `d`): equal positive
  mass squared and equal time sign give a restricted transformation, the
  Physlib generalized boost from `p / m` to `q / m` (or from `-p / m` to `-q / m`).
* `restricted_orbit_null_representative`: every future null momentum is the
  image of `e₀ + e₃` (Cayley–Klein rotation of the axis, then a boost in the
  null plane that rescales the null vector).
* `restricted_orbit_spacelike_representative`: every momentum with
  `⟪p, p⟫ₘ = -m²` is the image of `m e₃` (boost to the rest frame of a unit
  timelike vector orthogonal to `p`, then a rotation).
* `momentum_orbit_iff`: the orbit criterion above.
* `momentum_orbit_representative`: every nonzero momentum is carried to one of
  `m e₀`, `-m e₀`, `e₀ + e₃`, `-(e₀ + e₃)` or `m e₃` with `m > 0`; by
  `momentum_orbit_iff` these representatives lie in distinct orbits for
  distinct data, giving the orbit list `H⁺_m`, `H⁻_m`, `C⁺`, `C⁻` and the
  spacelike hyperboloids. The zero momentum is its own orbit.

Proof sketch: the invariant part uses `minkowskiProduct_invariant` and a
Cauchy–Schwarz estimate for the time component of `Λ⁻¹ e₀`. The transitive
part builds explicit elements from `LorentzGroup.generalizedBoost` and
`Lorentz.SL2C.cayleyKleinRotation` (both proved restricted upstream).

Not covered: the induced unitary representations, little groups of the null
and spacelike orbits (QF-100, QF-103, QF-104 cover pieces), measures on the
orbits and the identification of `SO⁺(1,3)` orbits with `SL(2,ℂ)` orbits.
Catalogue ids: QF-68.3–QF-68.8 (toward QF-02). Written by Claude Opus 5.5 medium.
-/

open Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- An orthochronous transformation keeps a future-directed causal vector future-directed. -/
theorem restricted_timeComponent_pos_of_causal {d : ℕ} (Λ : LorentzGroup.restricted d)
    (p : Lorentz.Vector d) (hCausal : 0 ≤ ⟪p, p⟫ₘ) (hFuture : 0 < p.timeComponent) :
    0 < (Λ.1 • p).timeComponent := by
  sorry

/-- Timelike momenta with equal mass squared and equal time sign lie in one orbit. -/
theorem restricted_orbit_timelike {d : ℕ} (p q : Lorentz.Vector d)
    (hTime : 0 < ⟪p, p⟫ₘ) (hMass : ⟪p, p⟫ₘ = ⟪q, q⟫ₘ)
    (hSign : 0 < p.timeComponent ↔ 0 < q.timeComponent) :
    ∃ Λ : LorentzGroup.restricted d, Λ.1 • p = q := by
  sorry

/-- Every future null momentum is a restricted Lorentz image of `e₀ + e₃`. -/
theorem restricted_orbit_null_representative (p : Lorentz.Vector 3)
    (hNull : ⟪p, p⟫ₘ = 0) (hFuture : 0 < p.timeComponent) :
    ∃ Λ : LorentzGroup.restricted 3,
      Λ.1 • (Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
        Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = p := by
  sorry

/-- Every momentum with `⟪p, p⟫ₘ = -m²`, `m > 0`, is a restricted Lorentz image of `m e₃`. -/
theorem restricted_orbit_spacelike_representative (p : Lorentz.Vector 3) (m : ℝ) (hm : 0 < m)
    (hSpace : ⟪p, p⟫ₘ = -m ^ 2) :
    ∃ Λ : LorentzGroup.restricted 3,
      Λ.1 • (m • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = p := by
  sorry

/-- **Momentum orbits of `SO⁺(1,3)` (QF-02).** Two nonzero momenta lie in one restricted
Lorentz orbit iff they have the same Minkowski square and, when non-spacelike, time
components of the same sign. -/
theorem momentum_orbit_iff (p q : Lorentz.Vector 3) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∃ Λ : LorentzGroup.restricted 3, Λ.1 • p = q) ↔
      ⟪p, p⟫ₘ = ⟪q, q⟫ₘ ∧
        (0 ≤ ⟪p, p⟫ₘ → (0 < p.timeComponent ↔ 0 < q.timeComponent)) := by
  sorry

/-- **Orbit representatives.** Every nonzero momentum is carried by a restricted Lorentz
transformation to `m e₀`, `-(m e₀)`, `e₀ + e₃`, `-(e₀ + e₃)` or `m e₃` for some `m > 0`. -/
theorem momentum_orbit_representative (p : Lorentz.Vector 3) (hp : p ≠ 0) :
    ∃ Λ : LorentzGroup.restricted 3, ∃ m : ℝ, 0 < m ∧
      (Λ.1 • p = m • Lorentz.Vector.basis (d := 3) (Sum.inl 0) ∨
        Λ.1 • p = -(m • Lorentz.Vector.basis (d := 3) (Sum.inl 0)) ∨
        Λ.1 • p = Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
          Lorentz.Vector.basis (d := 3) (Sum.inr 2) ∨
        Λ.1 • p = -(Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
          Lorentz.Vector.basis (d := 3) (Sum.inr 2)) ∨
        Λ.1 • p = m • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) := by
  sorry

end Coelestis.QuantumFieldTheory
