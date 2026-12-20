import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import Coelestis.MaterialsResponse.ShockleyQueisserGlobalMaximum

/-! MR-15 fixed-gap diode optimization and gap differentiability. -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem sq_fixed_gap_optimizer (source cell gain emission g : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hgap : 0 ≤ g) :
    ∃ v : ℝ, 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v ∧
      ∀ u : ℝ, 0 ≤ u → sqPower source cell gain emission g u ≤
        sqPower source cell gain emission g v := by
  have hsTail := sq_tail_properties hs
  have hcTail := sq_tail_properties hc
  have hsp : 0 < gain * sqPhotonTail source g := mul_pos hg (hsTail.2.2 g hgap)
  have hcp : 0 < emission * sqPhotonTail cell g := mul_pos he (hcTail.2.2 g hgap)
  obtain ⟨v, hv, _, hstat, hpow, hmax⟩ :=
    radiative_diode_optimum (gain * sqPhotonTail source g)
      (emission * sqPhotonTail cell g) hsp hcp
  have hpos : 0 < sqPower source cell gain emission g v :=
    by
      change 0 < (fun x => x * (gain * sqPhotonTail source g -
        emission * sqPhotonTail cell g * (Real.exp x - 1))) v
      exact lt_of_lt_of_eq (mul_pos (mul_pos hcp (Real.exp_pos v)) (pow_pos hv 2)) hpow.symm
  refine ⟨v, hv, hstat, hpos, ?_⟩
  intro u hu
  by_cases huv : u = v
  · simpa [huv]
  · exact (hmax u hu huv).le

theorem sq_stationary_voltage_unique (C u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huEq : (1 + u) * Real.exp u = C)
    (hvEq : (1 + v) * Real.exp v = C) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h1 : (1 + u) * Real.exp u < (1 + v) * Real.exp u :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos u)
    have h2 : (1 + v) * Real.exp u < (1 + v) * Real.exp v :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr huv) (by linarith)
    linarith
  · have h1 : (1 + v) * Real.exp v < (1 + u) * Real.exp v :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos v)
    have h2 : (1 + u) * Real.exp v < (1 + u) * Real.exp u :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hvu) (by linarith)
    linarith


end Coelestis.MaterialsResponse
