import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Rayleigh–Taylor normal modes (FL-18)

For two inviscid incompressible fluids in unbounded half-spaces with no surface
tension, use a planar interface mode with real growth exponent σ, horizontal
wavenumber k > 0, and unit displacement amplitude. The decaying harmonic velocity
potentials below and above the interface have normal derivatives k a and -k b.
The kinematic conditions identify each with σ. Linear Bernoulli with downward
gravity g gives continuity of ρ(σ φ + g) at the displaced interface.
Eliminating the two potential amplitudes gives the squared growth rate.
The modal conditions are supplied explicitly.
-/

namespace Coelestis.ContinuumMechanics

/-- The kinematic and dynamic interface equations give the Atwood growth rate. -/
theorem rayleigh_taylor_growth_sq_iff {ρl ρu g k σ : ℝ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k) :
    (∃ a b : ℝ, k * a = σ ∧ -k * b = σ ∧
      ρl * (σ * a + g) = ρu * (σ * b + g)) ↔
    σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k := by
  have hsum : ρu + ρl ≠ 0 := ne_of_gt (add_pos hu hl)
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    have hka := congrArg (fun z : ℝ ↦ σ * z) ha
    have hkb := congrArg (fun z : ℝ ↦ σ * z) hb
    have hkp := congrArg (fun z : ℝ ↦ k * z) hp
    field_simp
    linear_combination hkp - ρl * hka - ρu * hkb
  · intro h
    refine ⟨σ / k, -σ / k, by field_simp [hk.ne'], by field_simp [hk.ne'], ?_⟩
    field_simp
    field_simp at h
    linear_combination h

end Coelestis.ContinuumMechanics
