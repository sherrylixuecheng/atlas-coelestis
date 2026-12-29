import CoelestisStatements.ParticlePhysics.PartonSpinCompletenessParent


/-!
# PP-22.10 · Integrable momentum densities in the tagged impulse model

Take ordinary L¹ fraction densities, with local continuity on a closed
neighbourhood of the interior Bjorken shell and zero density at negative
fractions. A shell-normalized incoming massless spinor at fraction x
scales by the square root of ξ/x on the positive collinear ray. This gives
a continuation of the actual on-shell amplitude with fixed outgoing
spinors. Its product cancels the inverse fraction in the flux. The affine jump is a scaled Cauchy peak kernel. Its unit-mass
approximation property on the whole line gives the transverse response
for an L¹ density using continuity at the shell.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Lorentz.Vector
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- Continue the on-shell amplitude by scaling the incoming spinor
along the positive collinear ray while holding the outgoing spinor fixed. -/
noncomputable def partonRayCurrent (x : ℝ) (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (μ : Fin 1 ⊕ Fin 3) (ξ : ℝ) (s t : Fin 2) : ℂ :=
  (Real.sqrt (ξ / x) : ℂ) * partonMasslessCurrent U V μ s t

/-- The tagged hadronic response with actual on-shell Dirac amplitudes
has Bjorken scaling and the Callan–Gross relation for integrable ordinary
densities that are continuous locally around the interior shell. -/
theorem parton_impulse_integrable_density_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i))
    (hSupport : ∀ i ξ, ξ ≤ 0 → f i ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0))
    (d : ℝ) (hd : 0 < d)
    (hLocal : let x := -disDot q q / (2 * disDot P q)
      ∀ i, ContinuousOn (f i) (Icc (x - 2 * d) (x + 2 * d))) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * f i ξ
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonImpulseHadronicResponse e
        (fun i ξ => f i ξ / ξ) (partonRayCurrent x U V μ) (partonRayCurrent x U V ν) P q)
        (𝓝[>] 0) (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
