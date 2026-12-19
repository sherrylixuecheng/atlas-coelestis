import Coelestis.StatMech.IsingCoefficientPoleDensity

open Coelestis.StatMech

open IsingDfinite

example (D : SectorSumIsingData ℂ) : HasPoleOfOrder (D.R (mMin 2)) (-1 : ℂ) 1 := by
  have hRoot : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  exact (theoremA_all_order_poles D (by decide) hRoot).2.2.2.1

example (D : SectorSumIsingData ℂ) :
    (1 : Circle) ∈ closure {z : Circle | ∃ m : ℕ, HasPoleOfOrder (D.R m) (z : ℂ) 1} :=
  ising_coefficient_simple_poles_dense D 1
