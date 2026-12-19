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
  obtain ⟨hu, hv, he⟩ := h
  have hv' : (Γ ^ 2 + 4 * δ ^ 2) * v = 2 * Γ * Ω * (p - 2 * e) := by
    linear_combination (2 * Γ) * (hv) - (4 * δ) * hu
  have he' : Γ * ((Γ ^ 2 + 4 * δ ^ 2 + 2 * Ω ^ 2) * e - Ω ^ 2 * p) = 0 := by
    linear_combination (Γ ^ 2 + 4 * δ ^ 2) * he + (Ω / 2) * hv'
  have hzero := (mul_eq_zero.mp he').resolve_left hΓ.ne'
  have hden : 0 < Γ ^ 2 + 4 * δ ^ 2 + 2 * Ω ^ 2 := by positivity
  apply (eq_div_iff hden.ne').mpr
  nlinarith only [hzero]

/-- For weak saturation q, branching 2/3 gives the linear pumping law
with a correction bounded by Γ p q²/3. -/
theorem sisyphus_weak_channel_pumping (Γ δ Ω p u v e q : ℝ)
    (hΓ : 0 < Γ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hDrive : 2 * Ω ^ 2 = q * (Γ ^ 2 + 4 * δ ^ 2))
    (h : SisyphusChannelSteady Γ δ Ω p u v e) :
    (2 / 3) * Γ * e = Γ * p * q / (3 * (1 + q)) ∧
    0 ≤ Γ * p * q / 3 - (2 / 3) * Γ * e ∧
    Γ * p * q / 3 - (2 / 3) * Γ * e ≤ Γ * p * q ^ 2 / 3 := by
  have hD : 0 < Γ ^ 2 + 4 * δ ^ 2 := by positivity
  have hq1 : 0 < 1 + q := by positivity
  have hExact : (2 / 3) * Γ * e = Γ * p * q / (3 * (1 + q)) := by
    rw [sisyphus_channel_excitation Γ δ Ω p u v e hΓ h,
      show Γ ^ 2 + 4 * δ ^ 2 + 2 * Ω ^ 2 =
        (Γ ^ 2 + 4 * δ ^ 2) * (1 + q) by rw [hDrive]; ring]
    have hΩ : Ω ^ 2 = q * (Γ ^ 2 + 4 * δ ^ 2) / 2 := by linarith only [hDrive]
    rw [hΩ]
    field_simp [hD.ne', hq1.ne'] <;> ring
  have hDiff : Γ * p * q / 3 - (2 / 3) * Γ * e =
      (Γ * p * q ^ 2 / 3) / (1 + q) := by
    rw [hExact]
    field_simp [hq1.ne'] <;> ring
  have hQuad : 0 ≤ Γ * p * q ^ 2 / 3 := by positivity
  refine ⟨hExact, ?_, ?_⟩
  · rw [hDiff]
    exact div_nonneg hQuad hq1.le
  · rw [hDiff]
    exact div_le_self hQuad (by linarith)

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
  have hI : 0 ≤ 1 + σ * Real.cos θ := by
    rcases hσ with rfl | rfl
    · nlinarith [Real.neg_one_le_cos θ]
    · nlinarith [Real.cos_le_one θ]
  have hq : 0 ≤ s * (1 + σ * Real.cos θ) / 3 := by positivity
  obtain ⟨_, hl, hu⟩ :=
    sisyphus_weak_channel_pumping Γ δ Ω p u v e _ hΓ hp hq hDrive h
  constructor <;> nlinarith only [hl, hu]

end Coelestis.AMOPhysics
