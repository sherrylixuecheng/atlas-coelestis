import CoelestisStatements.CriticalPhenomena.IsingPhysicalLeakage
import CoelestisStatements.CriticalPhenomena.IsingPhysicalDeterminant

/-!
CP-06. Uniform strict bound for finite sections of the ordered Ising symbol.
A nonzero coupling makes the symbol nonconstant. Some nonzero frequency
therefore leaks past an extreme index of every nonempty finite section.
This bound does not identify the infinite-distance limit.
-/

set_option autoImplicit false
open AddCircle Matrix
namespace CoelestisStatements.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_nonzero_mode {k : ℝ} (hk : |k| < 1) (hne : k ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ unitPeriodFourierCoeff (isingPhysicalSymbol k) n ≠ 0 := by
  by_contra! vanish
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨isingPhysicalSymbol k, (ising_symbol_accretive hk).1⟩
  have collapse (x : AddCircle (1 : ℝ)) : f x = AddCircle.fourierCoeff f 0 := by
    have coeffSum := hasSum_single (f := AddCircle.fourierCoeff f) 0 vanish
    have reconstruction := AddCircle.hasSum_fourier_series_apply_of_summable
      (f := f) coeffSum.summable x
    have onlyZero : HasSum (fun j => AddCircle.fourierCoeff f j • AddCircle.fourier j x)
        (AddCircle.fourierCoeff f 0 • AddCircle.fourier 0 x) :=
      hasSum_single 0 fun j hj => by
        have zeroCoefficient : AddCircle.fourierCoeff f j = 0 := vanish j hj
        rw [zeroCoefficient, zero_smul]
    simpa only [AddCircle.fourier_zero, smul_eq_mul, mul_one] using reconstruction.unique onlyZero
  have unitAtZero : f 0 = 1 := by
    change isingPhysicalSymbol k 0 = 1
    simp [isingPhysicalSymbol, isingDiagonalLogSymbol, AddCircle.fourier_apply]
  let quarter : AddCircle (1 : ℝ) := ↑((1 : ℝ) / 4)
  have quarterMode : AddCircle.fourier 1 quarter = Complex.I := by
    rw [← Complex.exp_pi_div_two_mul_I]
    unfold quarter
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  have symbolAtQuarter : isingPhysicalSymbol k quarter = 1 :=
    (collapse quarter).trans ((collapse 0).symm.trans unitAtZero)
  have nonsingular : (1 : ℂ) - (k : ℂ) * Complex.I ≠ 0 := by
    intro hz
    simpa using congrArg Complex.re hz
  have root : isingPhysicalSymbol k quarter =
      (‖1 - (k : ℂ) * AddCircle.fourier 1 quarter‖ : ℂ) /
        (1 - (k : ℂ) * AddCircle.fourier 1 quarter) :=
    (ising_ordered_symbol_root hk quarter).1
  rw [symbolAtQuarter, quarterMode, eq_div_iff nonsingular, one_mul] at root
  apply hne
  simpa using congrArg Complex.im root

theorem ising_physical_uniform_bound {k : ℝ} (hk : |k| < 1) (hne : k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ℤ, S.Nonempty →
      0 < (isingPhysicalSection k S).det.re ∧
      ‖(isingPhysicalSection k S).det‖ ^ 2 ≤ Real.exp (-δ) := by
  obtain ⟨n, hn, hc⟩ := ising_physical_nonzero_mode hk hne
  refine ⟨_, pow_pos (norm_pos_iff.mpr hc) 2, fun S hS => ?_⟩
  obtain ⟨j, hj, maximum⟩ := Finset.exists_max_image S (n * ·) hS
  have beyond : n + j ∉ S := by
    intro hInside
    have monotone := maximum (n + j) hInside
    have strictlyPositive : 0 < n * n := mul_self_pos.mpr hn
    nlinarith
  exact ⟨ising_physical_det_positive hk S, ising_physical_leakage hk S ⟨j, hj⟩ n beyond⟩

end CoelestisStatements.CriticalPhenomena
