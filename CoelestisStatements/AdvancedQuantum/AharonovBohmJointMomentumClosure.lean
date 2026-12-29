import CoelestisStatements.AdvancedQuantum.AharonovBohmKineticEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QA-11 · The jointly closed magnetic momentum and integer winding

Use the Hilbert sum of two copies of the punctured-plane L² space as
the target of the two Cartesian magnetic momenta. The actual
smooth compact core determines a densely defined complex linear
partial map to this sum. Its adjoint domain contains the dense
product core, since on that core the sum of the two coordinate
momenta is a formal adjoint witness. Thus the joint graph is
closable. The phase unitary acts componentwise on the target,
and transports the actual graph and its closure under an integer
flux shift.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The closed joint graph supplies a form
domain. The self-adjoint operator represented by that form and
its radial boundary condition are separate results.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set Filter WithLp
open scoped ComplexConjugate ContDiff InnerProductSpace LinearPMap
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The Hilbert sum of the two wave-function components. -/
noncomputable abbrev ABMomentumL2 := PiLp 2 (fun _ : Fin 2 => ABPlaneL2)

/-- The two real unit coordinate directions of the complex plane. -/
noncomputable def abMomentumDirection (i : Fin 2) : ℂ := if i = 0 then 1 else I

/-- Exact L² representatives of both momentum components of a single core wave function. -/
def abCartesianJointMomentumGraph (α : ℝ) : Set (ABPlaneL2 × ABMomentumL2) :=
  {p | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
    (p.1 : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
    ∀ i, (p.2 i : ℂ → ℂ) =ᵐ[abPuncturedVolume]
      fun z => abCartesianMomentum α ψ z (abMomentumDirection i)}

/-- The same wave-function unitary acting in each coordinate of the Hilbert sum. -/
noncomputable def abCartesianJointGauge (U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2) :
    ABMomentumL2 ≃ₗᵢ[ℂ] ABMomentumL2 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => U)

theorem ab_cartesian_joint_momentum_closable (α : ℝ) :
    ∃ D : ABPlaneL2 →ₗ.[ℂ] ABMomentumL2,
      (D.graph : Set (ABPlaneL2 × ABMomentumL2)) = abCartesianJointMomentumGraph α ∧
      D.HasDenseDomain ∧ D.adjoint.HasDenseDomain ∧ D.IsClosable := by
  sorry

theorem ab_cartesian_joint_momentum_gauge_transport (α : ℝ) (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (fun p : ABPlaneL2 × ABMomentumL2 => (U p.1, abCartesianJointGauge U p.2)) ''
        abCartesianJointMomentumGraph α = abCartesianJointMomentumGraph (α + (m : ℝ)) ∧
      (fun p : ABPlaneL2 × ABMomentumL2 => (U p.1, abCartesianJointGauge U p.2)) ''
        closure (abCartesianJointMomentumGraph α) =
          closure (abCartesianJointMomentumGraph (α + (m : ℝ))) := by
  sorry

end Coelestis.AdvancedQuantum
