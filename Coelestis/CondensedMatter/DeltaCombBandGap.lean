import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CD-39 · Local gap edge in the repulsive delta-comb model

For the dimensionless wave number x = ka and positive delta-barrier strength P,
use the reduced Kronig–Penney discriminant cos x + P sin x / x. The band
condition is |discriminant| ≤ 1. At x = π the discriminant is −1 and has
strictly negative derivative, giving a band arbitrarily close on the left and
a forbidden interval on the right. The transfer law itself and the other
gap endpoints are outside this local analysis.
-/

namespace Coelestis.CondensedMatter

open Filter Topology

/-- Half the transfer trace for the reduced delta-comb band condition. -/
noncomputable def deltaCombDiscriminant (P x : ℝ) : ℝ :=
  Real.cos x + P * (Real.sin x / x)

/-- A repulsive comb has an allowed interval immediately below π and a gap above π. -/
theorem delta_comb_first_gap_edge {P : ℝ} (hP : 0 < P) :
    deltaCombDiscriminant P Real.pi = -1 ∧
    (∀ᶠ x in 𝓝[<] Real.pi, |deltaCombDiscriminant P x| < 1) ∧
    (∀ᶠ x in 𝓝[>] Real.pi, 1 < |deltaCombDiscriminant P x|) := by
  have hEdge : deltaCombDiscriminant P Real.pi = -1 := by simp [deltaCombDiscriminant]
  have hSlope : HasDerivAt (deltaCombDiscriminant P) (-P / Real.pi) Real.pi := by
    have hDiv := (Real.hasDerivAt_sin Real.pi).div (hasDerivAt_id Real.pi) Real.pi_ne_zero
    convert (Real.hasDerivAt_cos Real.pi).add (hDiv.const_mul P) using 1
    · rfl
    · simp [Real.sin_pi, Real.cos_pi]
      field_simp [Real.pi_ne_zero]
  have hNeg : -P / Real.pi < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hP) Real.pi_pos
  have hNear := hSlope.tendsto_slope.eventually (eventually_lt_nhds hNeg)
  have hTop : ∀ᶠ x in 𝓝 Real.pi, deltaCombDiscriminant P x < 1 :=
    hSlope.continuousAt.eventually (eventually_lt_nhds (by rw [hEdge]; norm_num))
  refine ⟨hEdge, ?_, ?_⟩
  · filter_upwards [hNear.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin,
      hTop.filter_mono nhdsWithin_le_nhds] with x hs (hx : x < Real.pi) hu
    rw [slope_def_field, hEdge] at hs
    rcases div_neg_iff.mp hs with hp | hn
    · exact abs_lt.mpr ⟨by linarith [hp.1], hu⟩
    · linarith [hn.2]
  · filter_upwards [hNear.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin]
      with x hs (hx : Real.pi < x)
    rw [slope_def_field, hEdge] at hs
    rcases div_neg_iff.mp hs with hp | hn
    · linarith [hp.2]
    · have hneg : deltaCombDiscriminant P x < 0 := by linarith [hn.1]
      rw [abs_of_neg hneg]
      linarith [hn.1]

end Coelestis.CondensedMatter
