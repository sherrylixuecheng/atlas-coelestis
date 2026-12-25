import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Log-symbol Fourier coefficients for diagonal Ising correlations (partial CP-06)

For the ordered-phase diagonal Toeplitz symbol of the zero-field isotropic square-lattice
Ising model, the parameter is `k = sinh(2 β J)^(-2) < 1`. We use the unit-period circle
and the logarithm obtained by taking half the difference of the principal logarithms of
the numerator and denominator of the squared symbol. Both arguments lie in the disk
of radius `|k|` about 1, so this choice is continuous. The complex logarithm series
and orthogonality of the Fourier monomials give its zero mean and its opposite
coefficients at positive and negative frequencies. The determinant representation,
its Szegő limit and thermodynamic clustering are separate steps.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneDiagonalSymbol : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The continuous log of the ordered-phase diagonal symbol, with the numerator carrying
the negative Fourier mode. -/
noncomputable def isingDiagonalLogSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier (-1) x) -
    Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier 1 x)) / 2


private theorem fourier_pow {T : ℝ} (m : ℤ) (x : AddCircle T) (n : ℕ) :
    AddCircle.fourier ((n : ℤ) * m) x = AddCircle.fourier m x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, AddCircle.fourier_add, ih, pow_succ]

private theorem hasSum_log_fourier {k : ℝ} (hk : |k| < 1) {m : ℤ} (hm : m ≠ 0)
    (x : AddCircle (1 : ℝ)) :
    HasSum (fun i : ℤ => AddCircle.fourier i x •
      Function.extend (fun n : ℕ => (n : ℤ) * m) (fun n => -((k : ℂ) ^ n / n)) 0 i)
      (Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier m x)) := by
  have hInjective : Function.Injective (fun n : ℕ => (n : ℤ) * m) := by
    intro a b hab
    exact_mod_cast (mul_right_cancel₀ hm hab : (a : ℤ) = b)
  have hNorm : ‖(k : ℂ) * AddCircle.fourier m x‖ < 1 := by
    simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
  have hSeries := (Complex.hasSum_taylorSeries_neg_log hNorm).neg
  rw [neg_neg] at hSeries
  refine (hInjective.hasSum_iff ?_).mp ?_
  · intro i hi
    rw [Function.extend_apply' _ _ i hi, Pi.zero_apply, smul_zero]
  · refine hSeries.congr fun n => ?_
    simp only [Function.comp_apply, Function.Injective.extend_apply hInjective, fourier_pow,
      smul_eq_mul, mul_pow]
    ring

private theorem log_fourier_coeff {k : ℝ} (hk : |k| < 1) {m : ℤ} (hm : m ≠ 0) :
    AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier m x)) =
      Function.extend (fun n : ℕ => (n : ℤ) * m) (fun n => -((k : ℂ) ^ n / n)) 0 :=
  AddCircle.fourierCoeff_eq_of_hasSum (hasSum_log_fourier hk hm)

private theorem log_fourier_integrable {k : ℝ} (hk : |k| < 1) (m : ℤ) :
    MeasureTheory.Integrable (fun x : AddCircle (1 : ℝ) =>
      Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier m x)) AddCircle.haarAddCircle := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
  refine Continuous.clog (continuous_const.sub (continuous_const.mul (AddCircle.fourier m).continuous)) ?_
  intro x
  left
  have hNorm : ‖(k : ℂ) * AddCircle.fourier m x‖ < 1 := by
    simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
  simp only [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hNorm)

private theorem log_symbol_coeff {k : ℝ} (hk : |k| < 1) (i : ℤ) :
    AddCircle.fourierCoeff (isingDiagonalLogSymbol k) i =
      (AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier (-1) x)) i -
       AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier 1 x)) i) / 2 := by
  let f := fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier (-1) x)
  let g := fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier 1 x)
  have hfg : isingDiagonalLogSymbol k = fun x => (2 : ℂ)⁻¹ * (f + -g) x := by
    ext x
    simp [isingDiagonalLogSymbol, div_eq_mul_inv, sub_eq_add_neg, mul_comm, f, g]
  rw [hfg, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_add (log_fourier_integrable hk (-1))
    (log_fourier_integrable hk 1).neg]
  change (2 : ℂ)⁻¹ * (AddCircle.fourierCoeff f i + AddCircle.fourierCoeff (fun x => -(g x)) i) = _
  have hg : (fun x => -(g x)) = fun x => (-1 : ℂ) * g x := by simp
  rw [hg, AddCircle.fourierCoeff_const_mul]
  ring

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

/-- The Fourier mean vanishes and the coefficients at each pair of nonzero opposite
frequencies are determined by the complex logarithm Taylor series. -/
theorem ising_diagonal_log_symbol_fourier {k : ℝ} (hk : |k| < 1) :
    unitPeriodFourierCoeff (isingDiagonalLogSymbol k) 0 = 0 ∧
    ∀ n : ℕ, 0 < n →
      unitPeriodFourierCoeff (isingDiagonalLogSymbol k) (n : ℤ) = (k : ℂ) ^ n / (2 * n) ∧
      unitPeriodFourierCoeff (isingDiagonalLogSymbol k) (-(n : ℤ)) = -((k : ℂ) ^ n / (2 * n)) := by
  have hpos : Function.Injective (fun n : ℕ => (n : ℤ) * 1) := by
    intro a b hab
    exact_mod_cast (by simpa using hab : (a : ℤ) = b)
  have hneg : Function.Injective (fun n : ℕ => (n : ℤ) * (-1)) := by
    intro a b hab
    exact_mod_cast (by simpa using hab : (a : ℤ) = b)
  have hAtPos (n : ℕ) :
      AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier 1 x)) (n : ℤ) =
        -((k : ℂ) ^ n / n) := by
    rw [log_fourier_coeff hk (by norm_num)]
    simpa only [mul_one] using
      (Function.Injective.extend_apply hpos (fun n => -((k : ℂ) ^ n / n)) (0 : ℤ → ℂ) n)
  have hAtNeg (n : ℕ) :
      AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) => Complex.log ((1 : ℂ) - (k : ℂ) * AddCircle.fourier (-1) x)) (-(n : ℤ)) =
        -((k : ℂ) ^ n / n) := by
    rw [log_fourier_coeff hk (by norm_num)]
    simpa only [mul_neg, mul_one] using
      (Function.Injective.extend_apply hneg (fun n => -((k : ℂ) ^ n / n)) (0 : ℤ → ℂ) n)
  constructor
  · rw [log_symbol_coeff hk]
    have h0n := hAtNeg 0
    have h0p := hAtPos 0
    simp at h0n h0p
    simp [h0n, h0p]
  intro n hn
  have hOutsidePos : (n : ℤ) ∉ Set.range (fun j : ℕ => (j : ℤ) * (-1)) := by
    rintro ⟨j, hj⟩
    simp at hj
    omega
  have hOutsideNeg : -(n : ℤ) ∉ Set.range (fun j : ℕ => (j : ℤ) * 1) := by
    rintro ⟨j, hj⟩
    simp at hj
    omega
  constructor
  · rw [log_symbol_coeff hk, hAtPos, log_fourier_coeff hk (by norm_num),
      Function.extend_apply' _ _ _ hOutsidePos, Pi.zero_apply, mul_comm (2 : ℂ), ← div_div]
    ring
  · rw [log_symbol_coeff hk, hAtNeg, log_fourier_coeff hk (by norm_num),
      Function.extend_apply' _ _ _ hOutsideNeg, Pi.zero_apply, mul_comm (2 : ℂ), ← div_div]
    ring

end Coelestis.CriticalPhenomena
