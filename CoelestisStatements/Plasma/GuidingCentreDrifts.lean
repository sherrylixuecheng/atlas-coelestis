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
  sorry

/-- Subtracting the time-independent drift is an exact change of frame
for the uniform-field velocity equation. -/
theorem uniform_lorentz_equiv_gyromotion {E B : Fin 3 → ℝ}
    (hB : B ⬝ᵥ B ≠ 0) (hEB : E ⬝ᵥ B = 0)
    (c : ℝ) (v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt v (c • (E + v t ⨯₃ B)) t ↔
    HasDerivAt (fun s => v s - electricDrift E B)
      (c • ((v t - electricDrift E B) ⨯₃ B)) t := by
  sorry

/-- The transverse linear-gradient force in a slab has gyroaverage
−m v⊥² g/(2B). Here g is the signed transverse derivative of |B|,
and the first-order force along the reference orbit is proportional to cos². -/
theorem slab_gradB_gyroaverage {m B vperp g : ℝ} (hB : 0 < B) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(m * vperp ^ 2 * g / B) * Real.cos θ ^ 2) =
      -(m * vperp ^ 2 / (2 * B)) * g := by
  sorry

/-- On the reference orbit let r be a signed radius, with displacement
r cos θ and transverse velocity −v⊥ cos θ. The linearized change g r cos θ
in the axial field produces the magnetic-moment force after averaging. -/
theorem slab_gradB_gyroaverage_of_circular_orbit {q m B r vperp g : ℝ}
    (hB : 0 < B) (hRadius : q * B * r = m * vperp) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        q * (-vperp * Real.cos θ) * (g * r * Real.cos θ)) =
      -(m * vperp ^ 2 / (2 * B)) * g := by
  sorry

/-- A perpendicular field gradient gives force balance between −μ∇B
and the Lorentz force of the first-order drift. -/
theorem gradB_drift_force_balance {q μ : ℝ} {B grad : Fin 3 → ℝ}
    (hq : q ≠ 0) (hB : B ⬝ᵥ B ≠ 0) (hBG : B ⬝ᵥ grad = 0) :
    (-μ) • grad + q • (gradBDrift q μ B grad ⨯₃ B) = 0 := by
  sorry

end Coelestis.Plasma
