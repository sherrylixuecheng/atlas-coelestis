import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Uniform electric drift and first-order magnetic-gradient drift (PL-18)

For constant perpendicular fields, subtracting E×B/|B|² transforms the
Lorentz velocity equation into gyromotion with no electric force. For a
straight field with transverse gradient, averaging the first-order
force along the unperturbed circular orbit gives the magnetic-moment
force. A force balance yields the corresponding grad-B drift. The
gyroaverage uses the leading-order orbit and field variation.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix
open scoped Matrix

/-- Uniform electric drift velocity. -/
noncomputable def electricDrift (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (B ⬝ᵥ B)⁻¹ • (E ⨯₃ B)

/-- First-order drift associated with the perpendicular magnetic-moment force. -/
noncomputable def gradBDrift (q μ : ℝ) (B grad : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (μ / (q * (B ⬝ᵥ B))) • (B ⨯₃ grad)

/-- The electric drift cancels the perpendicular electric force. -/
theorem electric_drift_force_balance {E B : Fin 3 → ℝ}
    (hB : B ⬝ᵥ B ≠ 0) (hEB : E ⬝ᵥ B = 0) :
    E + electricDrift E B ⨯₃ B = 0 := by
  unfold electricDrift
  rw [LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul, hEB, zero_smul, zero_sub,
    smul_neg, smul_smul, inv_mul_cancel₀ hB, one_smul, add_neg_cancel]

/-- Subtracting the time-independent drift is an exact change of frame
for the uniform-field velocity equation. -/
theorem uniform_lorentz_equiv_gyromotion {E B : Fin 3 → ℝ}
    (hB : B ⬝ᵥ B ≠ 0) (hEB : E ⬝ᵥ B = 0)
    (c : ℝ) (v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt v (c • (E + v t ⨯₃ B)) t ↔
    HasDerivAt (fun s => v s - electricDrift E B)
      (c • ((v t - electricDrift E B) ⨯₃ B)) t := by
  have hForce : E + v t ⨯₃ B = (v t - electricDrift E B) ⨯₃ B := by
    have hd : electricDrift E B ⨯₃ B = -E :=
      eq_neg_of_add_eq_zero_right (electric_drift_force_balance hB hEB)
    rw [LinearMap.map_sub₂, hd, sub_neg_eq_add, add_comm]
  rw [hForce]
  constructor
  · intro h
    simpa only [sub_zero] using h.fun_sub (hasDerivAt_const t (electricDrift E B))
  · intro h
    simpa only [sub_add_cancel, add_zero] using h.fun_add (hasDerivAt_const t (electricDrift E B))

/-- The transverse linear-gradient force in a slab has gyroaverage
−m v⊥² g/(2B). Here g is the signed transverse derivative of |B|,
and the first-order force along the reference orbit is proportional to cos². -/
theorem slab_gradB_gyroaverage {m B vperp g : ℝ} (hB : 0 < B) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(m * vperp ^ 2 * g / B) * Real.cos θ ^ 2) =
      -(m * vperp ^ 2 / (2 * B)) * g := by
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp [Real.sin_two_pi, Real.sin_zero]
  field_simp [Real.pi_ne_zero, hB.ne']

/-- On the reference orbit let r be a signed radius, with displacement
r cos θ and transverse velocity −v⊥ cos θ. The linearized change g r cos θ
in the axial field produces the magnetic-moment force after averaging. -/
theorem slab_gradB_gyroaverage_of_circular_orbit {q m B r vperp g : ℝ}
    (hB : 0 < B) (hRadius : q * B * r = m * vperp) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        q * (-vperp * Real.cos θ) * (g * r * Real.cos θ)) =
      -(m * vperp ^ 2 / (2 * B)) * g := by
  have hr : q * r = m * vperp / B := by
    apply (eq_div_iff hB.ne').2
    calc
      q * r * B = q * B * r := by ring
      _ = m * vperp := hRadius
  have hF : (fun θ : ℝ => q * (-vperp * Real.cos θ) * (g * r * Real.cos θ)) =
      (fun θ : ℝ => -(m * vperp ^ 2 * g / B) * Real.cos θ ^ 2) := by
    funext θ
    calc
      _ = -(q * r * vperp * g) * Real.cos θ ^ 2 := by ring
      _ = _ := by rw [hr]; ring
  rw [hF]
  exact slab_gradB_gyroaverage hB

/-- A perpendicular field gradient gives force balance between −μ∇B
and the Lorentz force of the first-order drift. -/
theorem gradB_drift_force_balance {q μ : ℝ} {B grad : Fin 3 → ℝ}
    (hq : q ≠ 0) (hB : B ⬝ᵥ B ≠ 0) (hBG : B ⬝ᵥ grad = 0) :
    (-μ) • grad + q • (gradBDrift q μ B grad ⨯₃ B) = 0 := by
  have hGB : grad ⬝ᵥ B = 0 := by rwa [dotProduct_comm]
  unfold gradBDrift
  rw [LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul, hGB, zero_smul, sub_zero,
    smul_smul, smul_smul]
  have hcoef : q * (μ / (q * (B ⬝ᵥ B))) * (B ⬝ᵥ B) = μ := by field_simp
  rw [hcoef, ← add_smul, neg_add_cancel, zero_smul]

end Coelestis.Plasma
