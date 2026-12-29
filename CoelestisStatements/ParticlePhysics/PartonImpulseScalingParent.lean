import CoelestisStatements.ParticlePhysics.PartonImpulseIncoherence
import CoelestisStatements.ParticlePhysics.NaivePartonConvolution

/-!
# PP-22 · The inclusive one-body current in the massless parton model

A finite family of labelled constituents starts in a fixed product configuration.
The outgoing channel records the struck coordinate and its outgoing spin, and
spectators remain in their incoming state. The initial spin is averaged and the
outgoing spin is summed. For the real symmetric unpolarized tensor, a common
free spin-1/2 current is supplied at each constituent. Its on-shell spin response
has the usual free-current normalization. The fractional flux weights are
continuous and compactly supported, and the ordinary density is the fraction
times the flux weight. These assumptions yield the inclusive hadronic tensor
by the outgoing null-shell limit for a null reference momentum and spacelike
transfer. The structure coefficients depend on the Bjorken fraction and obey
the Callan–Gross identity.

This is a finite spectator model for the naive impulse approximation. It leaves
the derivation of this channel model, its one-body spin normalization, and its
fraction densities from a continuum hadron as separate steps. Catalogue PP-22.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- The initial product has no outgoing tag. Only the struck coordinate carries an outgoing spin. -/
noncomputable def partonImpulseTaggedCurrent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (v : Fin 2 → ℂ) (i : ι) (t : Fin 2) : ℂ :=
  partonImpulseCurrent ({fun _ : ι => (none : Option (Fin 2))}) (fun _ => 1) e
    (fun _ f _ => f.elim 0 v) (fun j => if j = i then some t else none)

/-- The real symmetric part of the free-current spin product with initial spin averaging. -/
noncomputable def partonImpulseSpinResponse (v₁ v₂ : Fin 2 → Fin 2 → ℂ) : ℝ :=
  ((∑ s, ∑ t, star (v₁ s t) * v₂ s t) / 2).re

/-- The regulated inclusive response, summed over these exclusive spectator channels and spins. -/
noncomputable def partonImpulseHadronicResponse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ)
    (v₁ v₂ : ℝ → Fin 2 → Fin 2 → ℂ) (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) : ℂ :=
  (Complex.I / (4 * Real.pi)) * ∫ ξ : ℝ,
    scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
      ((∑ i, w i ξ *
        ((∑ s, ∑ t, star (partonImpulseTaggedCurrent e (v₁ ξ s) i t) *
          partonImpulseTaggedCurrent e (v₂ ξ s) i t) / 2).re : ℝ) : ℂ)

/-- The inclusive spin sum of the actual one-body currents is charge-diagonal in these channels. -/
theorem parton_impulse_tagged_spin_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e w : ι → ℝ) (v₁ v₂ : Fin 2 → Fin 2 → ℂ) :
    (∑ i, w i * ((∑ s, ∑ t, star (partonImpulseTaggedCurrent e (v₁ s) i t) *
      partonImpulseTaggedCurrent e (v₂ s) i t) / 2).re) =
      (∑ i, e i ^ 2 * w i) * partonImpulseSpinResponse v₁ v₂ := by
  sorry

/-- The inclusive current-product shell limit gives Bjorken scaling and Callan–Gross. -/
theorem parton_impulse_hadronic_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ) (v₁ v₂ : ℝ → Fin 2 → Fin 2 → ℂ)
    (a b : ℝ) (hw : ∀ i, Continuous (w i))
    (hSupport : ∀ i ξ, ξ ∉ Set.Icc a b → w i ξ = 0)
    (hv₁ : ∀ s t, Continuous (fun ξ => v₁ ξ s t))
    (hv₂ : ∀ s t, Continuous (fun ξ => v₂ ξ s t))
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (μ ν : Fin 1 ⊕ Fin 3)
    (hSpin : let x := -disDot q q / (2 * disDot P q)
      partonImpulseSpinResponse (v₁ x) (v₂ x) =
        2 * spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν) :
    let x := -disDot q q / (2 * disDot P q)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * (ξ * w i ξ)
    Tendsto (partonImpulseHadronicResponse e w v₁ v₂ P q) (𝓝[>] 0)
      (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ)) ∧
    x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
