import Coelestis.StatMech.IsingCoefficientPoleDensity
import Mathlib.RingTheory.RootsOfUnity.Complex

open Coelestis.StatMech

open IsingDfinite

example (D : SectorSumIsingData ℂ) : HasPoleOfOrder (D.R (mMin 2)) (-1 : ℂ) 1 := by
  have hRoot : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  exact (theoremA_all_order_poles D (by decide) hRoot).2.2.2.1

example (D : SectorSumIsingData ℂ) :
    (1 : Circle) ∈ closure {z : Circle | ∃ m : ℕ, HasPoleOfOrder (D.R m) (z : ℂ) 1} :=
  ising_coefficient_simple_poles_dense D 1

namespace CoelestisTest.StatMech

open Polynomial

private noncomputable def syntheticIsingData : SectorSumIsingData ℂ :=
  Classical.choice sector_sum_ising_data_nonempty

example : (∀ m < 2, IsRegularAt (syntheticIsingData.R m) (-1 : ℂ)) ∧
    IsRegularAt (syntheticIsingData.R 2) 0 ∧
    HasPoleOfOrder (syntheticIsingData.R 2) (-1 : ℂ) 1 ∧
    EvalAt (ofPoly (X - C (-1 : ℂ)) * syntheticIsingData.R 2) (-1 : ℂ) (1 / 4) := by
  have hRoot : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  obtain ⟨_, hFirst, hZero, hPole, _, hResidue, _⟩ :=
    theoremA_all_order_poles syntheticIsingData (by decide) hRoot
  refine ⟨hFirst, hZero, hPole, ?_⟩
  norm_num [mMin, leadingConst, Nat.odd_iff] at hResidue
  convert hResidue using 1; norm_num

example : HasPoleOfOrder (syntheticIsingData.R (mMin 3))
    (Complex.exp (2 * Real.pi * Complex.I / 3)) 1 :=
  (theoremA_all_order_poles syntheticIsingData (by decide)
    (Complex.isPrimitiveRoot_exp 3 (by decide))).2.2.2.1

theorem synthetic_ising_coefficient_not_dfinite :
    ¬ FPS2.IsDxDFiniteFPS2 (syntheticIsingData.Φ 1) ∧
      ¬ FPS2.IsDxDFiniteFPS2 (FPS2.expandSqFPS2 (syntheticIsingData.Φ 1)) :=
  theoremB_B_not_DFinite syntheticIsingData
    (fun k hk => ⟨_, Complex.isPrimitiveRoot_exp k (by omega)⟩)

end CoelestisTest.StatMech
