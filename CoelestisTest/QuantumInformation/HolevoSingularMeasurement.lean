import Coelestis.QuantumInformation.HolevoSingularMeasurement

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

example (b : OrthonormalBasis (Fin 2 × Fin 1) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)))
    (k : Fin 2) : holevoBlock b 0 k = 0 := by simp [holevoBlock, holevoBorn]

example (b : OrthonormalBasis (Fin 2 × Fin 1) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)))
    (k : Fin 2) : holevoBlock b 1 k = 1 := by
  simp [holevoBlock, holevoBorn, b.inner_eq_one]

/-- Known answer on a `2 × 3` outcome grid: the block weight of `3 · 1` is `3 + 3 + 3 = 9`. -/
example (b : OrthonormalBasis (Fin 2 × Fin 3) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 3)))
    (k : Fin 2) : holevoBlock b ((3 : ℂ) • 1) k = 9 := by
  simp [holevoBlock, holevoBorn, inner_smul_right, b.inner_eq_one]
  norm_num

/-- The grouped-outcome bound on the `2 × 3` grid for `A = 1` and `B = 3 · 1`: the block
weights are `3` and `9`, so the left-hand side is `2 · 3 · (log 3 - log 9)`. -/
example (b : OrthonormalBasis (Fin 2 × Fin 3) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 3))) :
    6 * (Real.log 3 - Real.log 9) ≤
      quantumRelativeEntropy (1 : EuclideanSpace ℂ (Fin 2 × Fin 3) →L[ℂ] _)
        ((3 : ℂ) • 1) := by
  have h1 (k : Fin 2) : holevoBlock b 1 k = 3 := by
    simp [holevoBlock, holevoBorn]
  have h3 (k : Fin 2) : holevoBlock b ((3 : ℂ) • 1) k = 9 := by
    simp [holevoBlock, holevoBorn, inner_smul_right, b.inner_eq_one]
    norm_num
  have h := holevo_singular_blocks b 1 ((3 : ℂ) • 1) ContinuousLinearMap.isPositive_one
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg (by norm_num))
    (hasSupportLE_iff.mpr fun x hx => by simpa using hx)
  simp only [h1, h3, Fin.sum_univ_two] at h
  linarith

end Coelestis.QuantumInformation
