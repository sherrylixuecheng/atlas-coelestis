import Coelestis.Electrochemistry.ButlerVolmerMarcus

/-! Tests for EC-01: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- Both currents vanish at zero overpotential. -/
example : marcusNet 1 0 = 0 := by
  simp [marcusNet]

/-- The refutation applies to a concrete reorganisation energy and concrete coefficients. -/
example : ¬ ∀ u, marcusNet 40 u = 1 * Stoodfast.Chemistry.ButlerVolmer.bv (1 / 2) (1 / 2) u :=
  fun h => marcusNet_ne_butlerVolmer (lam := 40) (by norm_num)
    ⟨1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, h⟩

/-- The exponential rates satisfy the hypotheses of the uniqueness theorem. -/
example (u : ℝ) (hu : u ≠ 0) : Real.exp (1 / 2 * u) = 1 * Real.exp (1 / 2 * u) := by
  refine butlerVolmer_rate_unique (ka := fun v => Real.exp (1 / 2 * v))
    (kc := fun v => Real.exp (-v) * Real.exp (1 / 2 * v)) (fun _ => rfl) (fun v => ?_) hu
  have h : Real.exp (-v) * Real.exp (1 / 2 * v) = Real.exp (-((1 - 1 / 2) * v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show Real.exp (1 / 2 * v) - Real.exp (-v) * Real.exp (1 / 2 * v) = _
  rw [h, one_mul]

end Coelestis.Electrochemistry
