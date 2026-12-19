import Coelestis.ManyBody.FermionicAntiunitaryPairs

set_option autoImplicit false
namespace Coelestis.ManyBody

open Matrix WithLp
open scoped Matrix

private def sampleSkewPair : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

example : sampleSkewPairᵀ = -sampleSkewPair := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sampleSkewPair]

example : sampleSkewPairᴴ * sampleSkewPair = 1 := by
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

end Coelestis.ManyBody
