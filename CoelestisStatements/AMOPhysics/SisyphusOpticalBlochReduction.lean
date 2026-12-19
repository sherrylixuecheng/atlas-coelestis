import Mathlib

/-!
# AM-24 · Weak optical pumping from radiatively damped Bloch equations

For one weak circular absorption channel, solve the steady coherence
and excitation equations with a fixed total population. The squared
Rabi coupling contains the weak dipole strength 1/3; the probability
of spontaneous decay to the opposite ground sublevel is 2/3. Their
product gives the prescribed Sisyphus pumping rate to first order
in saturation, with a one-sided quadratic error bound. The angular
momentum coefficients and polarization intensity are inputs; coupled
multilevel adiabatic following and light shifts remain separate.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

/-- The steady coherence (u,v) and excited occupation e of one damped transition. -/
def SisyphusChannelSteady (Γ δ Ω p u v e : ℝ) : Prop :=
  Γ / 2 * u = δ * v ∧
  Γ / 2 * v = -δ * u + Ω * (p - 2 * e) ∧
  Γ * e = Ω * v / 2

/-- Eliminating the coherence gives the exactly saturated excitation. -/
theorem sisyphus_channel_excitation (Γ δ Ω p u v e : ℝ) (hΓ : 0 < Γ)
    (h : SisyphusChannelSteady Γ δ Ω p u v e) :
    e = Ω ^ 2 * p / (Γ ^ 2 + 4 * δ ^ 2 + 2 * Ω ^ 2) := by
  sorry

/-- For weak saturation q, branching 2/3 gives the linear pumping law
with a correction bounded by Γ p q²/3. -/
theorem sisyphus_weak_channel_pumping (Γ δ Ω p u v e q : ℝ)
    (hΓ : 0 < Γ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hDrive : 2 * Ω ^ 2 = q * (Γ ^ 2 + 4 * δ ^ 2))
    (h : SisyphusChannelSteady Γ δ Ω p u v e) :
    (2 / 3) * Γ * e = Γ * p * q / (3 * (1 + q)) ∧
    0 ≤ Γ * p * q / 3 - (2 / 3) * Γ * e ∧
    Γ * p * q / 3 - (2 / 3) * Γ * e ≤ Γ * p * q ^ 2 / 3 := by
  sorry

/-- The weak dipole strength and the local circular intensity recover the
coefficient Γ s (1 ± cos θ)/9 used in the two-population equations. -/
theorem sisyphus_circular_pumping_error (Γ δ Ω p u v e s θ σ : ℝ)
    (hΓ : 0 < Γ) (hp : 0 ≤ p) (hs : 0 ≤ s) (hσ : σ = 1 ∨ σ = -1)
    (hDrive : 2 * Ω ^ 2 = (s * (1 + σ * Real.cos θ) / 3) *
      (Γ ^ 2 + 4 * δ ^ 2))
    (h : SisyphusChannelSteady Γ δ Ω p u v e) :
    0 ≤ Γ * s * (1 + σ * Real.cos θ) * p / 9 - (2 / 3) * Γ * e ∧
    Γ * s * (1 + σ * Real.cos θ) * p / 9 - (2 / 3) * Γ * e ≤
      Γ * p * (s * (1 + σ * Real.cos θ)) ^ 2 / 27 := by
  sorry

end Coelestis.AMOPhysics
