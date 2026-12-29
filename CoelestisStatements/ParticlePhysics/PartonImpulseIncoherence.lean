import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# PP-22 · Incoherent responses for a finite one-body current

Consider a product basis for finitely many labelled partons and an incoming
superposition on a finite set of configurations. A one-body current acts on
one parton and as the identity on the spectators. For each selected outgoing
configuration, assume there is a parton whose outgoing state is absent at
that coordinate throughout the incoming support. Only the current acting
on that parton can reach this configuration. The weighted inclusive sum of
current products therefore contains a charge-squared term for each parton.

This finite-state implication concerns the incoherent sum used in the naive
parton picture (Manohar, arXiv:hep-ph/9204208, §8). The existence of such
outgoing channels for a QCD hadron and the continuum phase-space and density
identifications require separate arguments.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.ParticlePhysics

/-- The one-body matrix element is the active current times the spectator overlaps. -/
noncomputable def partonImpulseMatrixElement {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (J : ι → σ → σ → ℂ) (g f : ι → σ) (i : ι) : ℂ :=
  J i (f i) (g i) * ∏ j ∈ Finset.univ.erase i, if f j = g j then 1 else 0

/-- The contribution of one active parton from the incoming superposition. -/
noncomputable def partonImpulseAmplitude {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (initial : Finset (ι → σ)) (ψ : (ι → σ) → ℂ) (J : ι → σ → σ → ℂ)
    (f : ι → σ) (i : ι) : ℂ :=
  ∑ g ∈ initial, ψ g * partonImpulseMatrixElement J g f i

/-- The charge-weighted one-body current matrix element to the specified final state. -/
noncomputable def partonImpulseCurrent {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (initial : Finset (ι → σ)) (ψ : (ι → σ) → ℂ) (e : ι → ℝ)
    (J : ι → σ → σ → ℂ) (f : ι → σ) : ℂ :=
  ∑ i, (e i : ℂ) * partonImpulseAmplitude initial ψ J f i

/-- An outgoing state with a distinguished new coordinate has a charge-diagonal response. -/
theorem parton_impulse_current_product {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] (initial : Finset (ι → σ)) (ψ : (ι → σ) → ℂ) (e : ι → ℝ)
    (J₁ J₂ : ι → σ → σ → ℂ) (f : ι → σ)
    (hNew : ∃ k, ∀ g ∈ initial, f k ≠ g k) :
    star (partonImpulseCurrent initial ψ e J₁ f) * partonImpulseCurrent initial ψ e J₂ f =
      ∑ i, (e i : ℂ) ^ 2 *
        (star (partonImpulseAmplitude initial ψ J₁ f i) * partonImpulseAmplitude initial ψ J₂ f i) := by
  sorry

/-- Summing the current products over selected outgoing configurations gives a one-parton sum. -/
theorem parton_impulse_inclusive_incoherence {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] (initial final : Finset (ι → σ)) (ψ w : (ι → σ) → ℂ) (e : ι → ℝ)
    (J₁ J₂ : ι → σ → σ → ℂ)
    (hNew : ∀ f ∈ final, ∃ k, ∀ g ∈ initial, f k ≠ g k) :
    (∑ f ∈ final, w f *
      (star (partonImpulseCurrent initial ψ e J₁ f) * partonImpulseCurrent initial ψ e J₂ f)) =
      ∑ i, (e i : ℂ) ^ 2 * ∑ f ∈ final, w f *
        (star (partonImpulseAmplitude initial ψ J₁ f i) * partonImpulseAmplitude initial ψ J₂ f i) := by
  sorry

end Coelestis.ParticlePhysics
