import CoelestisStatements.ParticlePhysics.PartonImpulseScalingParent
import Mathlib.Analysis.Matrix.Spectrum

/-!
# PP-22.7–9 · Massless spin completeness for the tagged impulse model

The two free massless spin states are obtained by diagonalizing the
positive-energy projector in the Physlib chiral representation. Their
normalization is twice the positive energy. The resulting physical
vector-current spin product supplies the on-shell input for the
tagged spectator shell limit. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Filter MeasureTheory
open scoped Lorentz.Vector minkowskiMatrix Topology Matrix

namespace Coelestis.ParticlePhysics

/-- A normalized pair of massless one-particle spinors in the Physlib chiral
basis. Columns solve the free Dirac equation and have squared norm
`2p^0`. Their Dirac outer products resolve the slash matrix. -/
noncomputable def PartonMasslessSpinPair (p : Lorentz.Vector)
    (U : Matrix (Fin 4) (Fin 2) ℂ) : Prop :=
  let S := LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix p)
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  S * U = 0 ∧ Uᴴ * U = (2 * (p (Sum.inl 0) : ℂ)) • 1 ∧ U * Uᴴ * G = S

/-- The vector-current matrix element with initial spin `s` and final
spin `t`, with the Dirac adjoint of the outgoing one-particle state. -/
noncomputable def partonMasslessCurrent (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (μ : Fin 1 ⊕ Fin 3) (s t : Fin 2) : ℂ :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  let A := LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)
  (Vᴴ * G * A * U) t s

/-- Every future-directed nonzero null momentum has an actual normalized
two-spinor resolution of its free Dirac equation. -/
theorem parton_massless_spin_pair_exists (p : Lorentz.Vector)
    (hp : ⟪p, p⟫ₘ = 0) (hE : 0 < p (Sum.inl 0)) :
    ∃ U : Matrix (Fin 4) (Fin 2) ℂ, PartonMasslessSpinPair p U := by
  sorry

/-- The actual unpolarized one-body current product has the normalization of
the reduced spin-half numerator used by the hadronic shell theorem. -/
theorem parton_massless_spin_pair_current_response (p p' : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hU : PartonMasslessSpinPair p U)
    (hV : PartonMasslessSpinPair p' V) (μ ν : Fin 1 ⊕ Fin 3) :
    partonImpulseSpinResponse (partonMasslessCurrent U V μ) (partonMasslessCurrent U V ν) =
      2 * spinHalfPartonNumerator (fun k => p k) (fun k => p' k) μ ν := by
  sorry

/-- In the tagged spectator model the Bjorken shell can use actual normalized
free massless spinors at both one-body momenta. Constant extensions of those
shell amplitudes suffice to take the regulated limit. The positive-energy
conditions specify the particle branches of both null momenta. -/
theorem parton_impulse_free_spin_hadronic_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ) (a b : ℝ) (hw : ∀ i, Continuous (w i))
    (hSupport : ∀ i ξ, ξ ∉ Set.Icc a b → w i ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0)) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * (ξ * w i ξ)
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonImpulseHadronicResponse e w
        (fun _ => partonMasslessCurrent U V μ) (fun _ => partonMasslessCurrent U V ν) P q) (𝓝[>] 0)
        (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
