import Coelestis.ParticlePhysics.AxialAnomalyHeatModeConvergence

/-!
In a countable sequence with frequencies (k), retain one polarized frequency-zero
mode and set the other modes to zero. The exhaustive testwise limit is the integral
of the test function, since the heat factor of the surviving mode is one.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Distributions Matrix Topology

namespace CoelestisTest.ParticlePhysics
open Coelestis.ParticlePhysics

noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

private def polarized (k : ℕ) (_ : Point₄) (_ : Fin 1) : ℂ := if k = 0 then 1 else 0

private theorem polarized_chirality (k : ℕ) (x : Point₄) :
    abjModeChirality (1 : Matrix (Fin 1) (Fin 1) ℂ) (polarized k) x =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0 <;>
    simp [abjModeChirality, polarized, dotProduct, Matrix.mulVec, hk]

example (φ : AxialTest) :
    Tendsto (fun modes : Finset ℕ =>
      abjWardChiralDensity modes 1 polarized (abjWardHeatWeight (fun k : ℕ => (k : ℝ)) 1) φ)
      atTop (𝓝 (∫ x, φ x • (1 : ℂ))) := by
  have hCount (k : ℕ) : (k : ℝ) + 1 ≤ 2 * (1 + (k : ℝ) ^ 2) ^ (1 : ℕ) := by
    rw [pow_one]
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hBound (K : Set Point₄) (_ : IsCompact K) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ K →
        ‖abjModeChirality (1 : Matrix (Fin 1) (Fin 1) ℂ) (polarized k) x‖ ≤
          C * (1 + (k : ℝ) ^ 2) ^ (0 : ℕ) := by
    refine ⟨1, zero_le_one, fun k x _ => ?_⟩
    rw [polarized_chirality]
    split <;> simp
  have hDensity :
      (fun x => ∑' k : ℕ,
        abjWardHeatWeight (fun k : ℕ => (k : ℝ)) 1 k * abjModeChirality 1 (polarized k) x) =
      fun _ => (1 : ℂ) := by
    funext x
    rw [tsum_eq_single 0]
    · simp [abjWardHeatWeight, polarized_chirality]
    · intro k hk
      simp [polarized_chirality, hk]
  have h := abj_chiral_heat_density_tendsto 1 polarized (fun k : ℕ => (k : ℝ))
    1 zero_lt_one 2 (by norm_num) 1 0 hCount (fun k j => continuous_const) hBound φ
  rw [hDensity, abjRegularDistribution,
    Distribution.ofFun_apply (continuous_const.locallyIntegrable.locallyIntegrableOn Set.univ)] at h
  exact h

end
end CoelestisTest.ParticlePhysics
