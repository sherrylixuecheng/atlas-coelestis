import Coelestis.CriticalPhenomena.PlanarXYBondComparison

open MeasureTheory Coelestis.CriticalPhenomena.Ginibre

attribute [local instance] angleMeasurableSpace
local instance : BorelSpace Real.Angle := ⟨rfl⟩

-- Coincident spin probes have normalized expectation one at either coupling.
example (μ : Measure Real.Angle) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] :
    (∫ _ : Real.Angle, (1 : ℝ) * Real.exp 3 ∂μ) / (∫ _ : Real.Angle, Real.exp 3 ∂μ) = 1 := by
  simp [div_self, Real.exp_ne_zero]

-- A single relative angle as a bond is switched on.
example (μ : Measure Real.Angle) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.Angle.cos x ∂μ) ≤
      (∫ x, Real.Angle.cos x * Real.exp (t * Real.Angle.cos x) ∂μ) /
        (∫ x, Real.exp (t * Real.Angle.cos x) ∂μ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let _ : SecondCountableTopology Real.Angle :=
    inferInstanceAs (SecondCountableTopology (AddCircle (2 * Real.pi)))
  have half (x : Real.Angle) : ∃ y, y + y = x := by
    refine Real.Angle.induction_on x fun r => ?_
    refine ⟨↑(r/2 : ℝ), ?_⟩
    rw [← Real.Angle.coe_add, add_halves]
  have hsub (u v : Real.Angle) :
      Real.Angle.cos (u-v) = Real.Angle.cos u * Real.Angle.cos v +
        Real.Angle.sin u * Real.Angle.sin v := by
    rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg,
      mul_neg, sub_neg_eq_add]
  simpa using xy_bond_comparison μ half (fun _ : Unit => Real.Angle.cos)
    (fun _ => Real.Angle.sin) (fun _ => Real.Angle.continuous_cos)
    (fun _ => Real.Angle.continuous_sin) (fun _ => Real.Angle.cos_add) (fun _ => hsub)
    Real.Angle.cos Real.Angle.sin Real.Angle.continuous_cos Real.Angle.continuous_sin
    (fun u v => by rw [hsub, Real.Angle.cos_add]; ring)
    (fun _ => 0) (fun _ => t) (fun _ => le_rfl) (fun _ => ht)
