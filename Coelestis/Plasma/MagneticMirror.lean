import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Adiabatic magnetic mirror and loss cone (PL-17)

Conservation of kinetic energy fixes total speed. Invariance of the first
magnetic moment fixes perpendicular speed squared divided by the magnetic field
strength. Together they give the predicted parallel speed squared at any stated
field strength, including the maximal field. The derivation uses the invariants
as hypotheses and classifies the algebraic turning threshold.
-/

set_option autoImplicit false

namespace Coelestis.Plasma


/-- Squared parallel speed predicted by the adiabatic invariants for an
initial pitch angle θ at field B₀. -/
noncomputable def mirrorParallelSq (s B₀ B θ : ℝ) : ℝ :=
  s * (1 - Real.sin θ ^ 2 * (B / B₀))

/-- The conserved kinetic energy and first magnetic moment give the
parallel squared speed. Here s is the positive initial total squared speed. -/
theorem mirror_parallel_sq_of_invariants {s B₀ B θ vperpSq vparallelSq : ℝ}
    (hB₀ : 0 < B₀) (hB : 0 < B)
    (hEnergy : vperpSq + vparallelSq = s)
    (hMoment : vperpSq / B = (s * Real.sin θ ^ 2) / B₀) :
    vparallelSq = mirrorParallelSq s B₀ B θ := by
  have h := (div_eq_div_iff hB.ne' hB₀.ne').mp hMoment
  unfold mirrorParallelSq
  field_simp
  nlinarith [congrArg (fun x : ℝ => B₀ * x) hEnergy]

/-- Positive parallel speed at the maximal field agrees exactly with the
strict loss-cone inequality. At the boundary the squared speed is zero. -/
theorem mirror_loss_cone {s B₀ Bmax θ : ℝ}
    (hs : 0 < s) (hB₀ : 0 < B₀) (hmax : 0 < Bmax) :
    (0 < mirrorParallelSq s B₀ Bmax θ ↔ Real.sin θ ^ 2 < B₀ / Bmax) ∧
    (mirrorParallelSq s B₀ Bmax θ = 0 ↔ Real.sin θ ^ 2 = B₀ / Bmax) := by
  unfold mirrorParallelSq
  constructor
  · rw [mul_pos_iff_of_pos_left hs, sub_pos, ← mul_div_assoc, div_lt_one hB₀,
      ← lt_div_iff₀ hmax]
  · rw [mul_eq_zero, or_iff_right hs.ne', sub_eq_zero, eq_comm (a := (1 : ℝ)),
      ← mul_div_assoc, div_eq_iff hB₀.ne', one_mul, ← eq_div_iff hmax.ne']

end Coelestis.Plasma
