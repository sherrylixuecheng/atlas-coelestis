import Coelestis.ParticlePhysics.AxialAnomalyHermiteMoments

/-!
# Tests for the raising polynomials and the Hermite-moment completeness lemma (PP-10)

Known answers: `p₁(x) = 2(Kx − k)`, and for `K = 1`, `k = 0` the second raising polynomial is the
physicists' Hermite polynomial `H₂(x) = 4x² − 2`, of degree `2` with leading coefficient `4`.
Witness: the zero function satisfies every orthogonality hypothesis of the completeness lemma.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics MeasureTheory

/-- `p₁(x) = 2(Kx − k)`. -/
example (K k : ℝ) (x : ℂ) : (raisePoly K k 1).eval x = 2 * ((K : ℂ) * x - k) := by
  simp [raisePoly]

/-- For `K = 1`, `k = 0`, `p₂ = H₂`, i.e. `p₂(x) = 4x² − 2`. -/
example (x : ℂ) : (raisePoly 1 0 2).eval x = 4 * x ^ 2 - 2 := by
  simp [raisePoly]
  ring

/-- `p₂` has degree `2` and leading coefficient `(2K)² = 4` for `K = 1`. -/
example : (raisePoly 1 0 2).natDegree = 2 ∧ (raisePoly 1 0 2).leadingCoeff = 4 := by
  obtain ⟨h1, h2⟩ := raisePoly_natDegree (K := 1) one_ne_zero 0 2
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num

/-- Witness: the hypotheses of the completeness lemma hold together, for `X = 0`. -/
example : (0 : ℝ → ℂ) =ᵐ[volume] 0 :=
  ae_zero_of_orthogonal_raisePoly (K := 1) one_pos 0 (X := 0) MemLp.zero (fun n => by simp)

end CoelestisTest.ParticlePhysics
