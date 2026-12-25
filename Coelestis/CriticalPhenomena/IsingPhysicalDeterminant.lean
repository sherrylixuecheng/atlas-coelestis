import Coelestis.CriticalPhenomena.IsingPhysicalSection

/-!
# CP-06 · Positive determinants on all finite ordered-phase Fourier windows

Interpolate the coupling from zero, keeping the actual physical branch.
Unit modulus gives a constant integrable envelope. The real determinant
cannot change sign along the path because every compression is injective.
This does not infer the limiting constant by squaring a compression.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix Set Filter
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalDeterminant : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_coeff_continuous {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (p : T → ℝ) (hp : Continuous p) (h : ∀ t, |p t| < 1) (n : ℤ) :
    Continuous (fun t => unitPeriodFourierCoeff (isingPhysicalSymbol (p t)) n) := by
  let integrand (t : T) (x : AddCircle (1 : ℝ)) :=
    AddCircle.fourier (-n) x * isingPhysicalSymbol (p t) x
  have continuousAtMode (x : AddCircle (1 : ℝ)) :
      Continuous (fun t => integrand t x) := by
    let z := fun t => 1 - (p t : ℂ) * AddCircle.fourier 1 x
    have cz : Continuous z := by unfold z; fun_prop
    have nz (t : T) : z t ≠ 0 := by
      intro zero
      have eqOne : (p t : ℂ) * AddCircle.fourier 1 x = 1 := (sub_eq_zero.mp zero).symm
      have eqNorm := congrArg norm eqOne
      simp [AddCircle.fourier_apply, Complex.norm_real] at eqNorm
      linarith [h t]
    have expressed : (fun t => integrand t x) =
        fun t => AddCircle.fourier (-n) x * (‖z t‖ / z t) := by
      funext t
      exact congrArg (AddCircle.fourier (-n) x * ·) (ising_ordered_symbol_root (h t) x).1
    rw [expressed]
    exact continuous_const.mul ((Complex.continuous_ofReal.comp cz.norm).div cz nz)
  change Continuous (fun t => ∫ x, integrand t x ∂haarAddCircle)
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro t
    exact ((AddCircle.fourier (-n)).continuous.mul
      (ising_symbol_accretive (h t)).1).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun x => by
      have normSymbol : ‖isingPhysicalSymbol (p t) x‖ = 1 :=
        (ising_ordered_symbol_root (h t) x).2.1
      simp [integrand, normSymbol, AddCircle.fourier_apply]
  · exact integrable_const _
  · exact Eventually.of_forall continuousAtMode

theorem ising_physical_det_positive {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    0 < (isingPhysicalSection k S).det.re := by
  let f := fun t : ℝ => (isingPhysicalSection t S).det.re
  have continuousBand : ContinuousOn f (Ioo (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have entry (i j : ↥S) : Continuous (fun t : Ioo (-1 : ℝ) 1 =>
        isingPhysicalSection t.val S i j) :=
      ising_physical_coeff_continuous Subtype.val continuous_subtypeVal
        (fun t => abs_lt.mpr t.property) (i.val - j.val)
    exact Complex.continuous_re.comp (continuous_matrix entry).matrix_det
  by_contra! nonpos
  have fZero : f 0 = 1 := by simp [f, ising_physical_section_zero]
  have zeroBetween : (0 : ℝ) ∈ Icc (f k) (f 0) := ⟨nonpos, fZero ▸ zero_le_one⟩
  obtain ⟨t, ht, root⟩ := isPreconnected_Ioo.intermediate_value
    (abs_lt.mp hk : k ∈ Ioo (-1 : ℝ) 1) (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
    continuousBand zeroBetween
  exact ising_physical_det_ne_zero (abs_lt.mpr ht) S
    (Complex.ext root (ising_physical_det_real (abs_lt.mpr ht) S))

end Coelestis.CriticalPhenomena
