import CoelestisStatements.Nonequilibrium.CramerSecantTilt
import CoelestisStatements.Nonequilibrium.CramerTiltedMeasure

/-!
# NE-18 · Unnormalized product truncation of the i.i.d. sample

Keep only paths with every observation in the same bounded window.
The generating function of the restricted law factors exactly, including
the probability cost of discarding paths. The lower bound then transfers
in the favorable direction to the original probability.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)

include hx hi hy same

/-- Joint truncation, not clipping. -/
theorem cramer_restricted_product (N n : ℕ) (t : ℝ) :
    mgf (fun ω => ∑ i : Fin n, X i ω)
      (μ.restrict {ω | ∀ i : Fin n, |X i ω| ≤ N}) t =
      (mgf Y (μ.restrict {ω | |Y ω| ≤ N}) t) ^ n := by
  sorry

/-- The variance correction and the tilt cost are for one fixed
truncation, while the event probability is for the original sample. -/
theorem cramer_restricted_lower (N : ℕ) (hz : μ.restrict {ω | |Y ω| ≤ N} ≠ 0)
    (t δ : ℝ) (hd : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let L := cgf Y (μ.restrict {ω | |Y ω| ≤ N})
    1 - iteratedDeriv 2 L t / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * deriv L t - L t + |t| * δ)) *
        μ.real {ω | |(∑ i : Fin n, X i ω) / (n : ℝ) - deriv L t| < δ} := by
  sorry

end Coelestis.Nonequilibrium
