import Coelestis.ManyBody.FermionicAntiunitaryPairs

set_option autoImplicit false
namespace Coelestis.ManyBody

open Matrix WithLp
open scoped Matrix InnerProductSpace

private def sampleSkewPair : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

private theorem sampleSkewPair_skew : sampleSkewPairᵀ = -sampleSkewPair := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sampleSkewPair]

private theorem sampleSkewPair_unitary : sampleSkewPairᴴ * sampleSkewPair = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sampleSkewPair, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

example :
    fermionicSkewConj sampleSkewPair (WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)) =
      WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ) := by
  change WithLp.toLp 2 (sampleSkewPair *ᵥ star (![1, 0] : Fin 2 → ℂ)) = _
  congr 1
  ext i
  fin_cases i <;> norm_num [sampleSkewPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The first standard unit vector of `ℂ²`. -/
private noncomputable def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

private theorem e0_norm : ‖e0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

/-- Non-vacuity: the skew-unitary block `[[0, -1], [1, 0]]` and the unit vector `e₀`
meet every hypothesis, so `(e₀, J e₀)` is an orthonormal canonical pair. -/
example :=
  fermionic_canonical_pair (fermionicSkewConj sampleSkewPair)
    (fermionic_skew_conj_inner sampleSkewPair sampleSkewPair_unitary)
    (fermionic_skew_conj_square sampleSkewPair sampleSkewPair_unitary sampleSkewPair_skew)
    e0 e0_norm

/-- Known answer from the block theorem: the `(0, 1)` Gram entry `⟪e₀, J (J e₀)⟫` is `-1`. -/
example :
    ⟪e0, fermionicSkewConj sampleSkewPair (fermionicSkewConj sampleSkewPair e0)⟫_ℂ = -1 := by
  obtain ⟨-, hGram⟩ := fermionic_skew_unitary_pair_block sampleSkewPair sampleSkewPair_unitary
    sampleSkewPair_skew e0 e0_norm
  simpa using congrFun (congrFun hGram 0) 1

end Coelestis.ManyBody
