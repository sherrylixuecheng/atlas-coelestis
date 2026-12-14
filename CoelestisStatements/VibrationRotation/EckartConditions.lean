import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# VR-02 · Eckart conditions (statement)

**Theory.** Eckart (1935) fixes the molecule-fixed frame of a vibrating, rotating molecule by two
conditions relative to a reference (equilibrium) geometry. The *translational* condition puts the
frame origin at the centre of mass. The *rotational* condition chooses the frame orientation so that
the displacements carry no first-order rotational angular momentum about the reference structure:
`Σ_α m_α a_α × (Cᵀ (r_α − R_cm)) = 0`. Writing `A = Σ_α m_α (r_α − R_cm) a_αᵀ` (the Eckart matrix),
the rotational condition for `C` is equivalent to `CᵀA` being symmetric. The orientation that
minimises the mass-weighted deviation `Σ_α m_α |Cᵀ(r_α − R_cm) − a_α|²` (the Kabsch problem)
satisfies the Eckart condition; it is unique when `det A > 0`, where it is also the unique rotation
with `CᵀA` positive definite (the rotation factor of the polar decomposition of `A`).

**Setting.** A finite molecule with `N` atoms indexed by `Fin N`, in Cartesian `ℝ³` written as
`Fin 3 → ℝ`.
* Masses `m α`, reference positions `a α` and instantaneous positions `r α`. The mass positivity and
  the reference condition `Σ_α m_α a_α = 0` of the physical setting are not needed for these
  algebraic results and are therefore not hypotheses; the translational condition only needs
  `Σ_α m_α ≠ 0`. With a centred reference, the reference frame's origin is its centre of mass, so
  the translational condition matches body-frame and reference origins.
* `centreOfMass m r = (Σ m_α)⁻¹ Σ m_α r_α`.
* A frame orientation is a real `3 × 3` matrix `C` with `C ∈ SO3`, Mathlib's
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (`C Cᵀ = 1`, `det C = 1`). Body-frame coordinates of a
  displacement `d` are `Cᵀ d`.
* `a ⨯₃ b` is Mathlib's cross product on `Fin 3 → ℝ`; `IsSymm`, `PosDef`, `trace`, `vecMulVec`
  (`u vᵀ`), `IsMinOn` are Mathlib's.

**What is proved.**
1. Translational condition: `Σ m_α (r_α − R_cm) = 0` (`sum_mass_smul_sub_centreOfMass`).
2. Rotational condition ⇔ `CᵀA` symmetric, for every matrix `C` (`rotationalEckart_iff_isSymm`).
3. Kabsch identity and characterisation: for orthogonal `C`,
   `Σ m |Cᵀd − a|² = Σ m |d|² + Σ m |a|² − 2 tr(CᵀA)` (`eckartDeviation_eq`), so a rotation minimises
   the deviation over `SO(3)` iff it maximises `tr(CᵀA)` (`isMinOn_eckartDeviation_iff`).
4. Existence: a minimiser over `SO(3)` exists for every configuration
   (`exists_isMinOn_eckartDeviation`), every minimiser satisfies the rotational Eckart condition
   (`rotationalEckart_of_isMinOn`), so an Eckart frame always exists (`exists_rotationalEckart`).
5. Uniqueness: if `C₀ᵀA` is positive definite then `C₀` is the strict unique maximiser of `tr(CᵀA)`
   and strict unique minimiser of the deviation (`trace_lt_of_posDef`,
   `eckartDeviation_lt_of_posDef`); if `det A > 0` the minimiser has `CᵀA` positive definite
   (`posDef_of_isMinOn`), and both the minimiser and the rotation with `CᵀA` positive definite are
   unique (`existsUnique_isMinOn_eckartDeviation`, `existsUnique_posDef`).

**Not covered here.** Uniqueness when `det A ≤ 0`: for `det A < 0` the minimiser is unique only
when the smallest singular value of `A` is simple (e.g. `A = diag(1, 1, −1)` has several
minimisers), and for singular `A` (linear or planar configurations) uniqueness depends on the rank;
neither case is stated. The rotational Eckart condition alone does not single out a frame: it has
several solutions (stationary points of `tr(CᵀA)`, generically four), of which only the minimiser
is characterised here. Not covered either: the Eckart–Sayvetz conditions for large-amplitude
motion, the Eckart Hamiltonian (Watson Hamiltonian), the separation of vibration and rotation,
the time dependence of the frame, and linear molecules' reduced rotational condition.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/VibrationRotation/EckartConditions.lean` under the same names.
-/

namespace Coelestis.VibrationRotation

open Matrix

variable {N : ℕ}

/-- The rotation group `SO(3)` as a set of real `3 × 3` matrices. -/
abbrev SO3 : Set (Matrix (Fin 3) (Fin 3) ℝ) := (specialOrthogonalGroup (Fin 3) ℝ : Set _)

/-- Centre of mass `R_cm = (Σ_α m_α)⁻¹ Σ_α m_α r_α` of `N` atoms. -/
noncomputable def centreOfMass (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∑ α, m α)⁻¹ • ∑ α, m α • r α

/-- Left-hand side of the rotational Eckart condition, `Σ_α m_α a_α × (Cᵀ (r_α − R_cm))`. -/
noncomputable def eckartRotationalSum (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ∑ α, m α • (a α ⨯₃ (Cᵀ *ᵥ (r α - centreOfMass m r)))

/-- The rotational Eckart condition for the body frame given by the rotation `C`. -/
def RotationalEckart (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  eckartRotationalSum m a r C = 0

/-- The Eckart matrix `A = Σ_α m_α (r_α − R_cm) a_αᵀ`. -/
noncomputable def eckartMatrix (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • vecMulVec (r α - centreOfMass m r) (a α)

/-- Mass-weighted squared deviation `Σ_α m_α |Cᵀ (r_α − R_cm) − a_α|²` of the rotated
instantaneous geometry from the reference geometry. -/
noncomputable def eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ α, m α * ((Cᵀ *ᵥ (r α - centreOfMass m r) - a α) ⬝ᵥ (Cᵀ *ᵥ (r α - centreOfMass m r) - a α))

/-- **Translational Eckart condition.** With the origin at the centre of mass,
`Σ_α m_α (r_α − R_cm) = 0`. -/
theorem sum_mass_smul_sub_centreOfMass (m : Fin N → ℝ) (r : Fin N → Fin 3 → ℝ)
    (hM : ∑ α, m α ≠ 0) : ∑ α, m α • (r α - centreOfMass m r) = 0 := by
  sorry

/-- **Rotational Eckart condition as a symmetry condition.** For any `3 × 3` matrix `C`,
`Σ_α m_α a_α × (Cᵀ (r_α − R_cm)) = 0` iff `Cᵀ A` is symmetric. -/
theorem rotationalEckart_iff_isSymm (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) :
    RotationalEckart m a r C ↔ (Cᵀ * eckartMatrix m a r).IsSymm := by
  sorry

/-- **Kabsch identity.** For orthogonal `C`,
`Σ m |Cᵀd − a|² = Σ m |d|² + Σ m |a|² − 2 tr(Cᵀ A)` with `d_α = r_α − R_cm`. -/
theorem eckartDeviation_eq (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ orthogonalGroup (Fin 3) ℝ) :
    eckartDeviation m a r C =
      ∑ α, m α * ((r α - centreOfMass m r) ⬝ᵥ (r α - centreOfMass m r)) +
        ∑ α, m α * (a α ⬝ᵥ a α) - 2 * (Cᵀ * eckartMatrix m a r).trace := by
  sorry

/-- **Kabsch characterisation.** A rotation minimises the mass-weighted deviation over `SO(3)`
iff it maximises `tr(Cᵀ A)` over `SO(3)`. -/
theorem isMinOn_eckartDeviation_iff (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) :
    IsMinOn (eckartDeviation m a r) SO3 C ↔
      IsMaxOn (fun C : Matrix (Fin 3) (Fin 3) ℝ => (Cᵀ * eckartMatrix m a r).trace) SO3 C := by
  sorry

/-- **Existence of a best-fit rotation.** The deviation has a minimiser on `SO(3)`. -/
theorem exists_isMinOn_eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    ∃ C ∈ SO3, IsMinOn (eckartDeviation m a r) SO3 C := by
  sorry

/-- **The best-fit frame is an Eckart frame.** A minimiser of the deviation over `SO(3)`
satisfies the rotational Eckart condition. -/
theorem rotationalEckart_of_isMinOn (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmin : IsMinOn (eckartDeviation m a r) SO3 C) : RotationalEckart m a r C := by
  sorry

/-- **Existence of an Eckart frame.** For every configuration some rotation satisfies the
rotational Eckart condition. -/
theorem exists_rotationalEckart (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ) :
    ∃ C ∈ SO3, RotationalEckart m a r C := by
  sorry

/-- **Strict optimality of the positive-definite frame.** If `C₀ᵀ A` is positive definite, every
other rotation gives a strictly smaller `tr(Cᵀ A)`. -/
theorem trace_lt_of_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC₀ : C₀ ∈ SO3) (hP : (C₀ᵀ * eckartMatrix m a r).PosDef)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) (hne : C ≠ C₀) :
    (Cᵀ * eckartMatrix m a r).trace < (C₀ᵀ * eckartMatrix m a r).trace := by
  sorry

/-- **Strict Kabsch optimality.** If `C₀ᵀ A` is positive definite, every other rotation gives a
strictly larger mass-weighted deviation. -/
theorem eckartDeviation_lt_of_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    {C₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC₀ : C₀ ∈ SO3) (hP : (C₀ᵀ * eckartMatrix m a r).PosDef)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3) (hne : C ≠ C₀) :
    eckartDeviation m a r C₀ < eckartDeviation m a r C := by
  sorry

/-- **Positivity at the best fit.** If `det A > 0`, a minimiser `C` of the deviation has `Cᵀ A`
positive definite. -/
theorem posDef_of_isMinOn (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ SO3)
    (hmin : IsMinOn (eckartDeviation m a r) SO3 C) : (Cᵀ * eckartMatrix m a r).PosDef := by
  sorry

/-- **Uniqueness of the best-fit Eckart frame.** If `det A > 0`, the deviation has exactly one
minimiser on `SO(3)`. -/
theorem existsUnique_isMinOn_eckartDeviation (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) :
    ∃! C, C ∈ SO3 ∧ IsMinOn (eckartDeviation m a r) SO3 C := by
  sorry

/-- **Uniqueness of the polar rotation.** If `det A > 0`, exactly one rotation `C` makes `Cᵀ A`
positive definite. -/
theorem existsUnique_posDef (m : Fin N → ℝ) (a r : Fin N → Fin 3 → ℝ)
    (hdet : 0 < (eckartMatrix m a r).det) :
    ∃! C, C ∈ SO3 ∧ (Cᵀ * eckartMatrix m a r).PosDef := by
  sorry

end Coelestis.VibrationRotation
