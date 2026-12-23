import Coelestis.CriticalPhenomena.PlanarXYCorrelationGram

/-! # CP-88 tests

The correlation Gram matrix is positive semidefinite for three concrete sites (two inside the
`n = 1` box, one outside) at `β = 1/2`; the one-site zero-coupling case is kept. Known answer:
every diagonal entry is `1`, since the spin has unit length. -/

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example :
    (Matrix.of fun _ _ : Unit => planarXYCorrelation 0 0 (0, 0) (0, 0)).PosSemidef :=
  planarXY_correlation_gram 0 0 (fun _ => (0, 0))

namespace CoelestisTest.CriticalPhenomena.PlanarXYCorrelationGram

private def sites : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (5, 5)]

/-- Headline theorem (CP-88) on three concrete sites. -/
example :
    (Matrix.of fun i j => planarXYCorrelation 1 (1 / 2) (sites i) (sites j)).PosSemidef :=
  planarXY_correlation_gram 1 (1 / 2) sites

/-- Known answer: the self-correlation is `1` at every size, coupling and site. -/
example (n : ℕ) (β : ℝ) (x : ℤ × ℤ) : planarXYCorrelation n β x x = 1 := by
  unfold planarXYCorrelation
  simp only [planarXYDot, sub_self, mul_zero, Real.cos_zero, one_mul]
  exact div_self (planarXYPartition_pos n β).ne'

end CoelestisTest.CriticalPhenomena.PlanarXYCorrelationGram
