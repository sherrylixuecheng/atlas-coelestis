import CoelestisStatements.QuantumFieldTheory.ElitzurRadialEmbedding

/-! QF-29. Check recovery of the physical origin radius and normalization of the
actual pushed-forward Gibbs law, with a nonzero interacting hopping parameter. -/

set_option autoImplicit false

open MeasureTheory Set YangMills YangMills.Strong CoelestisShared.RadialHiggsField
open Coelestis.QuantumFieldTheory
open scoped ENNReal NNReal

variable {g : GaugeGroup} {l : ℕ+}

example (v : Site l) (U : Configuration g l) :
    (radialHiggsLift v (U, fun _ => mkValue (g := g) 1 2)).2
      (Encodable.encode (0 : Axis → ℤ)) = 2 := by
  simp [radialHiggsLift, radius, mkValue]

example (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ] :
    ((radialHiggsGibbs (l := l) ν τ 1 1 1 1).map (radialHiggsLift v)) univ = 1 := by
  haveI := (radial_higgs_gibbs_pushforward v ν τ 1 1 1 1 one_pos).1
  exact measure_univ

example (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν] (k : ℕ) :
    (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
      ∂((radialHiggsGibbs ν (Measure.dirac 2) 1 1 1 1).map (radialHiggsLift v))) ≤ 2 := by
  have hPrior : ∀ᵐ r ∂Measure.dirac (2 : ℝ), |r| ≤ ((2 : ℝ≥0) : ℝ) := by
    rw [ae_dirac_eq]
    simp
  exact radial_higgs_gibbs_lift_moment_of_prior_bound v ν (Measure.dirac 2) 1 1 1 1
    one_pos 2 hPrior k
