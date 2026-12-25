import CoelestisStatements.QuantumFieldTheory.SchwingerGordonMoment
import Mathlib.LinearAlgebra.CrossProduct

/-!
# QF-03 · Static magnetic coupling of the vertex in the Breit frame: `g = 2(F₁ + F₂)`

Setting. Three mutually anticommuting spatial gamma matrices `γ₀, γ₁, γ₂`
(indexed by `Fin 3`) lie in a real algebra `R`. In the Breit frame of a static
magnetic field the transfer has no time component, so `q̸ = p̸' - p̸ = Σ qⱼ γⱼ`.
The static vector-potential amplitude is spatial, `a̸ = Σ aᵢ γᵢ`, and it is
orthogonal to `p + p'`: `a·p' + a·p = 0`. In the Breit frame this holds for
every spatial `a`. The on-shell map `f` satisfies both Dirac equations.

The spin generators are the rotation generators
`Jₗ = ½ γᵢ γⱼ` for cyclic `(i, j, l)`. When `γᵢ² = s` for one sign `s` with
`s² = 1`, they satisfy `[J₀, J₁] = -s J₂` (and cyclically) and
`Σ Jₗ² = -3/4`. So they form the real form of a spin-½ representation, with
`S = ±iJ` and `S² = 3/4` (`schwinger_spin_generator_algebra`).

Derived.
* `schwinger_spatial_commutator_cross`:
  `a̸ q̸ - q̸ a̸ = 4 Σₗ (a × q)ₗ Jₗ`. Hence the Pauli structure `iσ^{μν}q_ν/2`
  contracted with `a` is `Σₗ (q × a)ₗ Jₗ`. The magnetic field amplitude of the
  static potential is proportional to `q × a`.
* `schwinger_breit_magnetic_coupling`: in the Breit frame the convective term of
  the Gordon decomposition vanishes. The static current
  `ū' (F₁ a̸ + F₂ iσ^{μν}a_μ q_ν/(2m)) u` is then exactly
  `((F₁ + F₂)/m) ū' (q × a)·J u`, with no nonrelativistic approximation. Write
  this coupling as `(g/2m) ū' (q × a)·J u`, which is the magnetic moment
  `μ = g (e/2m) S` with the Bohr-magneton normalization `e/2m` and spin-½
  generators. If the spin matrix element is nonzero, then `g = 2(F₁ + F₂)`.
  At tree level (`F₁ = 1`, `F₂ = 0`) this is Dirac's `g = 2`.

Not covered: the charge `e`, the factor `i` and the sign convention that relate
`q × a` to the field `B = ∇ × A`, and the reduction of the on-shell spinor
space to two-component Pauli spinors (`S = σ/2`).
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rotation (spin) generators `Jₗ = ½ γᵢ γⱼ` for cyclic `(i, j, l)`. -/
noncomputable def schwingerSpinGenerator (gam : Fin 3 → R) : Fin 3 → R :=
  ![(1 / 2 : ℝ) • (gam 1 * gam 2), (1 / 2 : ℝ) • (gam 2 * gam 0),
    (1 / 2 : ℝ) • (gam 0 * gam 1)]

/-- Spin operator coupled to a vector `b`: `Σₗ bₗ Jₗ`. -/
noncomputable def schwingerSpinField (gam : Fin 3 → R) (b : Fin 3 → ℝ) : R :=
  ∑ l, b l • schwingerSpinGenerator gam l

/-- Slashed spatial vector `Σᵢ aᵢ γᵢ`. -/
def schwingerSpatialSlash (gam : Fin 3 → R) (a : Fin 3 → ℝ) : R :=
  ∑ i, a i • gam i

/-- The commutator of two slashed spatial vectors is four times the spin
operator coupled to their cross product. -/
theorem schwinger_spatial_commutator_cross (gam : Fin 3 → R) (a q : Fin 3 → ℝ)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0) :
    schwingerSpatialSlash gam a * schwingerSpatialSlash gam q -
        schwingerSpatialSlash gam q * schwingerSpatialSlash gam a =
      (4 : ℝ) • schwingerSpinField gam (a ⨯₃ q) :=
  sorry

/-- The spin generators form the real form of spin ½: when `γᵢ² = s` with
`s² = 1`, `[J₀, J₁] = -s J₂` (cyclically) and `Σ Jₗ² = -3/4`. -/
theorem schwinger_spin_generator_algebra (gam : Fin 3 → R) (s : ℝ)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0)
    (hSq : ∀ i, gam i * gam i = s • (1 : R)) (hs : s * s = 1) :
    let J := schwingerSpinGenerator gam
    J 0 * J 1 - J 1 * J 0 = (-s) • J 2 ∧
      J 1 * J 2 - J 2 * J 1 = (-s) • J 0 ∧
      J 2 * J 0 - J 0 * J 2 = (-s) • J 1 ∧
      J 0 * J 0 + J 1 * J 1 + J 2 * J 2 = (-(3 / 4) : ℝ) • (1 : R) :=
  sorry

/-- Breit-frame static magnetic coupling. When the transfer is spatial and
`a·(p + p') = 0`, the on-shell current of the vertex `F₁ a̸ + F₂ iσ^{μν}a_μq_ν/(2m)`
is `((F₁ + F₂)/m)` times the spin operator coupled to `q × a`. Writing that
coupling as `(g/2m) (q × a)·J` with a nonzero spin matrix element gives
`g = 2(F₁ + F₂)`. -/
theorem schwinger_breit_magnetic_coupling (f : R →ₗ[ℝ] V) (P Q : R) (gam : Fin 3 → R)
    (a q : Fin 3 → ℝ) (m u v F₁ F₂ gMag : ℝ) (hm : m ≠ 0)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : schwingerSpatialSlash gam a * P + P * schwingerSpatialSlash gam a = (2 * u) • (1 : R))
    (hGQ : schwingerSpatialSlash gam a * Q + Q * schwingerSpatialSlash gam a = (2 * v) • (1 : R))
    (hStatic : P - Q = schwingerSpatialSlash gam q)
    (hBreit : u + v = 0)
    (hSpinNonzero : f (schwingerSpinField gam (q ⨯₃ a)) ≠ 0)
    (hMagnetic : f (F₁ • schwingerSpatialSlash gam a +
        (F₂ / m) • schwingerPauliStructure P Q (schwingerSpatialSlash gam a)) =
      (gMag / (2 * m)) • f (schwingerSpinField gam (q ⨯₃ a))) :
    f (F₁ • schwingerSpatialSlash gam a +
        (F₂ / m) • schwingerPauliStructure P Q (schwingerSpatialSlash gam a)) =
      ((F₁ + F₂) / m) • f (schwingerSpinField gam (q ⨯₃ a)) ∧
      gMag = 2 * (F₁ + F₂) :=
  sorry

end Coelestis.QuantumFieldTheory
