import Mathlib

/-!
# QF-31 · Incoming Gell-Mann–Low propagator from the switched dynamics

Units with ħ = 1. Let `H₀` and `V` be bounded operators on a complex Hilbert space `E`,
with `H₀` self-adjoint. Finite-dimensional spaces, where `E →L[ℂ] E` is the matrix algebra, are
included. The interaction picture is `V_I(t) = exp (i t H₀) V exp (-i t H₀)`. The interaction is
switched on as `g exp (-ε |t|)` with `ε > 0`. The propagator `U(t, t₀)` solves
`i ∂ₜ U = g exp (-ε |t|) V_I(t) U` with `U(t₀, t₀) = 1`.

**Goal 1.** The propagator exists on `t₀ ≤ t ≤ 0` (`switchedPropagator_exists`).
It has an incoming limit `U(t, -∞) = lim_{t₀ → -∞} U(t, t₀)` for `t ≤ 0`, with an
explicit error bound (`switchedPropagator_incoming`). The error is at most
`exp (K e^{ε t}) (exp (K e^{ε t₀}) - 1)` with `K = |g| ‖V‖ / ε`. The limit solves the same equation.
The abstract versions hold in any complete normed real algebra for a continuous generator `A`
with `‖A t‖ ≤ M exp (ε t)`:
- existence on compact intervals, by chaining Picard–Lindelöf steps (`forwardPropagator_exists`);
- uniqueness (`linearSolution_eqOn`);
- a Grönwall estimate in the time variable `s = exp (ε t)` (`norm_le_of_switched_deriv_bound`);
- the incoming limit (`incomingPropagator_limit`).

**Goal 2.** Let `S_g = U_{ε,g}(0, -∞)` for coupling `g > 0`, and let `H₀ Φ₀ = E₀ Φ₀`. Then
`g ↦ S_g Φ₀` is differentiable and `i ε g ∂_g (S_g Φ₀) = (H₀ + g V - E₀) S_g Φ₀`
(`gellMannLow_incoming_identity`). The proof uses the shift `τ = log g / ε`. This shift turns coupling `g`
at time `t` into coupling `1` at time `t + τ`. So `S_g = e^{-i H₀ τ} U₁(τ, -∞) e^{i H₀ τ}`, where `U₁`
is the unit-coupling propagator of the ramp `exp (ε t)`. At `g = 1` this is the exact switching
identity that the endpoint theorem QF-137 takes as an input.

Not covered:
- nondegeneracy of `Φ₀` and the limit `ε → 0` of the overlap-normalized state;
- control of the scaled `g`-derivative of that state;
- identification of the limit with the interacting ground state;
- unbounded Hamiltonians and field-theoretic versions.

Catalogue: QF-31.
-/

set_option autoImplicit false

open Filter Set NormedSpace

open scoped Topology NNReal

namespace Coelestis.QuantumFieldTheory

section Abstract

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- `U` solves `dU/dt = A t * U` on `[t₀, T]` with `U t₀ = 1`; one-sided derivatives at the ends. -/
def IsForwardPropagator (A : ℝ → B) (t₀ T : ℝ) (U : ℝ → B) : Prop :=
  U t₀ = 1 ∧ ∀ t ∈ Icc t₀ T, HasDerivWithinAt U (A t * U t) (Icc t₀ T) t

/-- A linear equation with continuous generator has a propagator on every compact interval. -/
theorem forwardPropagator_exists (A : ℝ → B) (hA : Continuous A) {t₀ T : ℝ} (hT : t₀ ≤ T) :
    ∃ U : ℝ → B, IsForwardPropagator A t₀ T U := by
  sorry

omit [CompleteSpace B] in
/-- Two solutions of the same linear equation on `[t₀, T]` with equal initial value agree. -/
theorem linearSolution_eqOn (A : ℝ → B) (hA : Continuous A) {t₀ T : ℝ} {U V : ℝ → B}
    (hU : ∀ t ∈ Icc t₀ T, HasDerivWithinAt U (A t * U t) (Icc t₀ T) t)
    (hV : ∀ t ∈ Icc t₀ T, HasDerivWithinAt V (A t * V t) (Icc t₀ T) t)
    (hInit : U t₀ = V t₀) : EqOn U V (Icc t₀ T) := by
  sorry

end Abstract

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Grönwall bound for a coefficient decaying like `exp (ε t)`: the logarithmic time change
`s = exp (ε t)` turns it into a constant coefficient `M / ε`. -/
theorem norm_le_of_switched_deriv_bound {W W' : ℝ → F} {ε M c a b : ℝ} (hε : 0 < ε)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (W' t) (Icc a b) t)
    (hBound : ∀ t ∈ Icc a b, ‖W' t‖ ≤ M * Real.exp (ε * t) * (‖W t‖ + c)) :
    ∀ t ∈ Icc a b, ‖W t‖ ≤
      (‖W a‖ + c) * Real.exp (M / ε * (Real.exp (ε * t) - Real.exp (ε * a))) - c := by
  sorry

end Gronwall

section Incoming

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- **Incoming limit.** If the generator obeys `‖A t‖ ≤ M exp (ε t)` up to the horizon `T`, the
propagators `U(t, t₀)` from `t₀` have a limit `U(t, -∞)` as `t₀ → -∞`, with an explicit error
bound. The limit composes with the finite propagators and solves the same equation. -/
theorem incomingPropagator_limit (A : ℝ → B) (hA : Continuous A) {ε M T : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hBound : ∀ t ≤ T, ‖A t‖ ≤ M * Real.exp (ε * t))
    (U : ℝ → ℝ → B) (hU : ∀ t₀ ≤ T, IsForwardPropagator A t₀ T (fun t => U t t₀)) :
    ∃ Uinf : ℝ → B,
      (∀ t ≤ T, Tendsto (fun t₀ => U t t₀) atBot (𝓝 (Uinf t))) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ T → ‖Uinf t - U t t₀‖ ≤
        Real.exp (M / ε * Real.exp (ε * t)) * (Real.exp (M / ε * Real.exp (ε * t₀)) - 1)) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ T → Uinf t = U t t₀ * Uinf t₀) ∧
      (∀ t ≤ T, HasDerivWithinAt Uinf (A t * Uinf t) (Iic T) t) := by
  sorry

end Incoming

section Concrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Free evolution `exp (i t H₀)`. -/
noncomputable def freeEvolution (H₀ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (Complex.I • H₀))

/-- Interaction picture `V_I(t) = exp (i t H₀) V exp (-i t H₀)`. -/
noncomputable def interactionPicture (H₀ V : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  freeEvolution H₀ t * V * freeEvolution H₀ (-t)

/-- Generator of `i ∂ₜ U = g exp (-ε |t|) V_I(t) U`, written as `∂ₜ U = A(t) U`. -/
noncomputable def switchedGenerator (H₀ V : E →L[ℂ] E) (ε g t : ℝ) : E →L[ℂ] E :=
  (-(Complex.I * ((g * Real.exp (-(ε * |t|)) : ℝ) : ℂ))) • interactionPicture H₀ V t

/-- **Goal 1, existence.** The switched interaction-picture propagator `U(t, t₀)` exists
on `t₀ ≤ t ≤ 0`. -/
theorem switchedPropagator_exists (H₀ V : E →L[ℂ] E) (ε g : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    ∃ U : ℝ → E →L[ℂ] E, IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 U := by
  sorry

/-- **Goal 1, incoming limit.** For self-adjoint `H₀`, `U(t, t₀)` converges as `t₀ → -∞` for
every `t ≤ 0`, with error at most `exp (K e^{ε t}) (exp (K e^{ε t₀}) - 1)` where
`K = |g| ‖V‖ / ε`, and the limit `U(t, -∞)` solves the same equation. -/
theorem switchedPropagator_incoming [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) (U : ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ t₀ ≤ 0, IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U t t₀)) :
    ∃ Uinf : ℝ → E →L[ℂ] E,
      (∀ t ≤ 0, Tendsto (fun t₀ => U t t₀) atBot (𝓝 (Uinf t))) ∧
      (∀ t₀ t, t₀ ≤ t → t ≤ 0 → ‖Uinf t - U t t₀‖ ≤
        Real.exp (|g| * ‖V‖ / ε * Real.exp (ε * t)) *
          (Real.exp (|g| * ‖V‖ / ε * Real.exp (ε * t₀)) - 1)) ∧
      (∀ t ≤ 0, HasDerivWithinAt Uinf (switchedGenerator H₀ V ε g t * Uinf t) (Iic 0) t) := by
  sorry

/-- **Goal 2: the incoming Gell-Mann–Low identity.** With `S_g = U_{ε,g}(0, -∞)` the incoming
switched propagator at coupling `g > 0`, and `H₀ Φ₀ = E₀ Φ₀`,
`(H₀ + g V - E₀) S_g Φ₀ = i ε g ∂_g (S_g Φ₀)`. -/
theorem gellMannLow_incoming_identity [Nontrivial E] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℂ) (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀) {ε : ℝ} (hε : 0 < ε)
    (U : ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U g t t₀)) :
    ∃ S : ℝ → E →L[ℂ] E,
      (∀ g, 0 < g → Tendsto (fun t₀ => U g 0 t₀) atBot (𝓝 (S g))) ∧
      ∀ g, 0 < g → ∃ d : E, HasDerivAt (fun g' => S g' Φ₀) d g ∧
        (Complex.I * ((ε * g : ℝ) : ℂ)) • d =
          H₀ (S g Φ₀) + (g : ℂ) • V (S g Φ₀) - E₀ • S g Φ₀ := by
  sorry

end Concrete

end Coelestis.QuantumFieldTheory
