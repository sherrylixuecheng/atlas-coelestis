import Coelestis.QuantumFieldTheory.AnalyticScatteringCharge

open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

example : (fun _ : ℝ => (0 : ℝ)) 0 = 0 := by
  refine scattering_channel_charge (A := fun t => (t : ℂ)) (D := fun _ => 0)
    Complex.continuous_ofReal analyticOnNhd_const ⟨1, by simp⟩ (by simp) 0


/-! Non-degenerate use: the charge defect `D(t) = t - 1` is analytic and not identically
zero, so the theorem forces every continuous amplitude with `A · D ≡ 0` to vanish
identically (a single live point would make `D(0) = -1` vanish). -/
example (A : ℝ → ℂ) (hA : Continuous A) (hw : ∀ t, A t * (((t - 1 : ℝ)) : ℂ) = 0) :
    ∀ t, A t = 0 := by
  by_contra hLive
  have h := scattering_channel_charge (D := fun t => t - 1) hA
    (fun _ _ => analyticAt_id.sub analyticAt_const) (not_forall.mp hLive) hw 0
  norm_num at h

-- Live-point version on the channel `A(t) = t`, which has a node at `t = 0`: the defect
-- vanishes at the live point `t = 3` without analytic continuation.
example (D : ℝ → ℝ) (hw : ∀ t : ℝ, (t : ℂ) * (D t : ℂ) = 0) : D 3 = 0 :=
  scattering_channel_charge_at_live_point (A := fun t => (t : ℂ)) hw (by norm_num)

end Coelestis.QuantumFieldTheory
