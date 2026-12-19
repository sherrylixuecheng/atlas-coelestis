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
