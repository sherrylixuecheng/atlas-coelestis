import Coelestis.Plasma.VlasovKineticWork

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- The zero solution with a nonzero field and a unit velocity interval
satisfies the transport, endpoint and integral hypotheses. -/
example : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := by
  have h := vlasov_periodic_kinetic_work
    (f := fun _ _ ↦ 0) (ft := fun _ _ ↦ 0) (fx := fun _ _ ↦ 0) (fv := fun _ _ ↦ 0)
    (E := fun _ ↦ 1) (K := fun _ ↦ 0) (a := 0) (b := 1) (t := 0)
    (fun x _ ↦ hasDerivAt_const x 0) (fun _ v ↦ hasDerivAt_const v 0)
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (by simp [IntegrableOn]) (by simp) (by simp)
    (by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa using h

end Coelestis.Plasma

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- Kinetic power of the snapshot `f = v (1 - v)` with `∂ₜ f = 2v - 1`. -/
private lemma kineticWork_power :
    (∫ v in (0 : ℝ)..1, v ^ 2 / 2 * (2 * v - 1)) = 1 / 12 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ 4 / 4 - v ^ 3 / 6) (x ^ 2 / 2 * (2 * x - 1)) x := by
    intro x _
    have h := ((hasDerivAt_pow 4 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert h using 1
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v : ℝ => v ^ 2 / 2 * (2 * v - 1)).intervalIntegrable _ _)]
  norm_num

/-- Electrostatic work of the same snapshot in the unit field. -/
private lemma kineticWork_work :
    (∫ v in (0 : ℝ)..1, v * (v * (1 - v))) = 1 / 12 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ 3 / 3 - v ^ 4 / 4) (x * (x * (1 - x))) x := by
    intro x _
    have h := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 4)
    convert h using 1
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v : ℝ => v * (v * (1 - v))).intervalIntegrable _ _)]
  norm_num

/-- A nonzero snapshot in a nonzero field: `f x v = v (1 - v)` on `[0, 1]`,
`E = 1`, and `∂ₜ f = -E ∂ᵥ f = 2v - 1`. The kinetic energy grows at rate `1/12`,
and the theorem returns the same rate as the electrostatic work. -/
example :
    HasDerivAt (fun s : ℝ => s / 12)
      (∫ x in (0 : ℝ)..1, (1 : ℝ) * ∫ v in (0 : ℝ)..1, v * (v * (1 - v))) 0 := by
  have htime : HasDerivAt (fun s : ℝ => s / 12)
      (∫ x in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, v ^ 2 / 2 * (2 * v - 1)) 0 := by
    rw [kineticWork_power]
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 12
  have hvel : ∀ v : ℝ, HasDerivAt (fun w : ℝ => w * (1 - w)) (1 - 2 * v) v := by
    intro v
    have h := (hasDerivAt_id' v).mul ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v))
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  exact vlasov_periodic_kinetic_work
    (f := fun _ v => v * (1 - v)) (ft := fun _ v => 2 * v - 1) (fx := fun _ _ => 0)
    (fv := fun _ v => 1 - 2 * v) (E := fun _ => 1) (K := fun s => s / 12)
    (a := 0) (b := 1) (t := 0)
    (fun x _ => hasDerivAt_const x _) (fun _ v => hvel v)
    (fun _ _ => by ring) (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
    (by simp) (by simp)
    (fun _ => (by fun_prop : Continuous fun v : ℝ => v ^ 2 / 2 * (1 - 2 * v)).intervalIntegrable _ _)
    (fun _ => (by fun_prop : Continuous fun v : ℝ => v * (v * (1 - v))).intervalIntegrable _ _)
    (by simp [IntegrableOn]) (by simp) (continuous_const.intervalIntegrable _ _) htime

/-- Known answer: the work rate of that snapshot is `1/12`. -/
example : (∫ x in (0 : ℝ)..1, (1 : ℝ) * ∫ v in (0 : ℝ)..1, v * (v * (1 - v))) = 1 / 12 := by
  rw [kineticWork_work]
  simp

end Coelestis.Plasma
