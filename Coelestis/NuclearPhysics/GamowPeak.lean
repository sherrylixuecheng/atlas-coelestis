import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# NP-29 · The Gamow peak of thermonuclear reaction rates

Theory: for charged-particle reactions in a plasma at temperature `T`, the integrand of the
thermally averaged rate is the product of the Maxwell–Boltzmann factor `exp(−E/kT)` and the
Coulomb-barrier penetration factor `exp(−√(E_G/E))`, with Gamow energy `E_G`. Their product
`f(E) = exp(−E/kT − √(E_G/E))` has a single sharp maximum, the Gamow peak, at
`E₀ = (√E_G kT/2)^{2/3}`; approximating the exponent by its second-order Taylor polynomial at
`E₀` gives a Gaussian of full `1/e` width `Δ = 4√(E₀kT/3)`.

Setting and assumptions: the integrand is taken as the model (definitions `gamowExponent`,
`gamowIntegrand`); the astrophysical `S` factor is treated as constant and omitted. Physical
assumptions are explicit hypotheses: `0 < kT` (`hTemp`) and `0 < E_G` (`hGamow`); energies are
`E > 0`.
Version: non-resonant rate, constant `S` factor, Gamow factor in the low-energy form
`exp(−√(E_G/E))`. Results: `E₀ > 0` is the unique strict global maximizer of `f` on `E > 0`;
the exponent has derivative `−1/kT + √E_G/(2E√E)` and second derivative
`−3√E_G/(4E²√E)`; at `E₀` the first vanishes and the second equals `−8/Δ²`, i.e. the Gaussian
`exp(−((E − E₀)/(Δ/2))²)` has the same curvature.
Proof sketch: with `x = √E`, `x₀ = √E₀` and `x₀³ = √E_G kT/2`,
`kT·x·(φ(E₀) − φ(E)) = x³ − 3x₀²x + 2x₀³ = (x − x₀)²(x + 2x₀) > 0` for `x ≠ x₀`.
Not covered: the rate integral itself or the accuracy of the Gaussian (saddle-point)
approximation, resonant reactions, electron screening, the energy dependence of `S`.
References: Gamow and Teller (1938), doi:10.1103/PhysRev.53.608; Bethe (1939),
doi:10.1103/PhysRev.55.434.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- Exponent of the Gamow integrand, `φ(E) = −E/kT − √(E_G/E)`. -/
noncomputable def gamowExponent (kT EG E : ℝ) : ℝ := -E / kT - Real.sqrt (EG / E)

/-- Gamow integrand `f(E) = exp(−E/kT − √(E_G/E))`. -/
noncomputable def gamowIntegrand (kT EG E : ℝ) : ℝ := Real.exp (gamowExponent kT EG E)

/-- Gamow peak energy `E₀ = (√E_G kT/2)^{2/3}`. -/
noncomputable def gamowPeakEnergy (kT EG : ℝ) : ℝ := (Real.sqrt EG * kT / 2) ^ ((2 : ℝ) / 3)

/-- Gaussian (full `1/e`) width of the Gamow peak, `Δ = 4√(E₀kT/3)`. -/
noncomputable def gamowPeakWidth (kT EG : ℝ) : ℝ :=
  4 * Real.sqrt (gamowPeakEnergy kT EG * kT / 3)

/-- `√E₀` cubed is `√E_G kT/2`, and `√E₀ > 0`. -/
private lemma sqrt_peak_cube {kT EG : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) :
    0 < Real.sqrt (gamowPeakEnergy kT EG) ∧
      Real.sqrt (gamowPeakEnergy kT EG) ^ 3 = Real.sqrt EG * kT / 2 := by
  have hc : 0 < Real.sqrt EG * kT / 2 := by positivity
  set c := Real.sqrt EG * kT / 2
  have hx : Real.sqrt (gamowPeakEnergy kT EG) = c ^ ((1 : ℝ) / 3) := by
    rw [gamowPeakEnergy, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]; norm_num
  refine ⟨by rw [hx]; positivity, ?_⟩
  rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num

/-- The Gamow peak energy is positive. -/
theorem gamowPeakEnergy_pos {kT EG : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) :
    0 < gamowPeakEnergy kT EG := by
  rw [gamowPeakEnergy]; positivity

/-- The Gamow peak: `E₀ = (√E_G kT/2)^{2/3}` is the unique strict maximizer of
`f(E) = exp(−E/kT − √(E_G/E))` on `E > 0`. -/
theorem gamow_peak_unique_max {kT EG E : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) (hE : 0 < E)
    (hNe : E ≠ gamowPeakEnergy kT EG) :
    gamowIntegrand kT EG E < gamowIntegrand kT EG (gamowPeakEnergy kT EG) := by
  obtain ⟨hx₀, hcube⟩ := sqrt_peak_cube hTemp hGamow
  have hE₀ := gamowPeakEnergy_pos hTemp hGamow
  set E₀ := gamowPeakEnergy kT EG
  set x₀ := Real.sqrt E₀
  set x := Real.sqrt E with hxdef
  have hx : 0 < x := Real.sqrt_pos.mpr hE
  have hEx : E = x ^ 2 := (Real.sq_sqrt hE.le).symm
  have hE₀x : E₀ = x₀ ^ 2 := (Real.sq_sqrt hE₀.le).symm
  have hb : Real.sqrt EG = 2 * x₀ ^ 3 / kT := by
    rw [hcube]; field_simp
  have hφ : ∀ y : ℝ, 0 < y →
      gamowExponent kT EG y = -y / kT - Real.sqrt EG / Real.sqrt y := by
    intro y _
    rw [gamowExponent, Real.sqrt_div hGamow.le]
  have hxne : x ≠ x₀ := by
    intro h
    apply hNe
    rw [hEx, hE₀x, h]
  have hφE : gamowExponent kT EG E = -x ^ 2 / kT - 2 * x₀ ^ 3 / kT / x := by
    rw [hφ E hE, hb, ← hEx]
  have hφE₀ : gamowExponent kT EG E₀ = -x₀ ^ 2 / kT - 2 * x₀ ^ 3 / kT / x₀ := by
    rw [hφ E₀ hE₀, hb, ← hE₀x]
  rw [gamowIntegrand, gamowIntegrand, Real.exp_lt_exp, hφE, hφE₀]
  have hsq : 0 < (x - x₀) ^ 2 := by
    have : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne
    positivity
  have hKey : 0 < (x - x₀) ^ 2 * (x + 2 * x₀) := by positivity
  rw [← sub_pos]
  have hEq : -x₀ ^ 2 / kT - 2 * x₀ ^ 3 / kT / x₀ - (-x ^ 2 / kT - 2 * x₀ ^ 3 / kT / x)
      = (x - x₀) ^ 2 * (x + 2 * x₀) / (kT * x) := by
    field_simp; ring
  rw [hEq]
  positivity

/-- Derivative of the Gamow exponent: `φ'(E) = −1/kT + √E_G/(2E√E)` for `E > 0`. -/
theorem gamowExponent_hasDerivAt {kT EG E : ℝ} (hGamow : 0 < EG) (hE : 0 < E) :
    HasDerivAt (gamowExponent kT EG)
      (-1 / kT + Real.sqrt EG / (2 * E * Real.sqrt E)) E := by
  have hs : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hfun : gamowExponent kT EG = fun y => (-1 / kT) * y - Real.sqrt EG * (Real.sqrt y)⁻¹ := by
    funext y
    rw [gamowExponent, Real.sqrt_div hGamow.le, div_eq_mul_inv (Real.sqrt EG)]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => (-1 / kT) * y) ((-1 / kT) * 1) E :=
    (hasDerivAt_id E).const_mul (-1 / kT)
  have h2 : HasDerivAt (fun y : ℝ => Real.sqrt EG * (Real.sqrt y)⁻¹)
      (Real.sqrt EG * (-(1 / (2 * Real.sqrt E)) / Real.sqrt E ^ 2)) E :=
    ((Real.hasDerivAt_sqrt hE.ne').inv hs.ne').const_mul (Real.sqrt EG)
  have hval : (-1 / kT) * 1 - Real.sqrt EG * (-(1 / (2 * Real.sqrt E)) / Real.sqrt E ^ 2)
      = -1 / kT + Real.sqrt EG / (2 * E * Real.sqrt E) := by
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ E = t ^ 2 :=
      ⟨Real.sqrt E, hs, (Real.sq_sqrt hE.le).symm⟩
    rw [Real.sqrt_sq ht.le]
    field_simp
    ring
  rw [← hval]
  exact h1.sub h2

/-- Second derivative of the Gamow exponent: `φ''(E) = −3√E_G/(4E²√E)` for `E > 0`. -/
theorem gamowExponent_deriv_hasDerivAt {kT EG E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun y : ℝ => -1 / kT + Real.sqrt EG / (2 * y * Real.sqrt y))
      (-(3 * Real.sqrt EG) / (4 * E ^ 2 * Real.sqrt E)) E := by
  have hs : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hden : HasDerivAt (fun y : ℝ => 2 * y * Real.sqrt y)
      (2 * 1 * Real.sqrt E + 2 * E * (1 / (2 * Real.sqrt E))) E :=
    ((hasDerivAt_id E).const_mul 2).mul (Real.hasDerivAt_sqrt hE.ne')
  have hne : 2 * E * Real.sqrt E ≠ 0 := by positivity
  have h := ((hasDerivAt_const E (Real.sqrt EG)).div hden hne).const_add (-1 / kT)
  have hval : (0 * (2 * E * Real.sqrt E)
        - Real.sqrt EG * (2 * 1 * Real.sqrt E + 2 * E * (1 / (2 * Real.sqrt E))))
        / (2 * E * Real.sqrt E) ^ 2
      = -(3 * Real.sqrt EG) / (4 * E ^ 2 * Real.sqrt E) := by
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ E = t ^ 2 :=
      ⟨Real.sqrt E, hs, (Real.sq_sqrt hE.le).symm⟩
    rw [Real.sqrt_sq ht.le]
    field_simp
    ring
  rw [← hval]
  exact h

/-- At the Gamow peak the exponent is stationary, `φ'(E₀) = 0`, and its curvature is that of
the Gaussian of width `Δ = 4√(E₀kT/3)`: `φ''(E₀) = −8/Δ²`. -/
theorem gamow_peak_stationary_width {kT EG : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG) :
    -1 / kT + Real.sqrt EG / (2 * gamowPeakEnergy kT EG * Real.sqrt (gamowPeakEnergy kT EG))
        = 0 ∧
      -(3 * Real.sqrt EG) /
          (4 * gamowPeakEnergy kT EG ^ 2 * Real.sqrt (gamowPeakEnergy kT EG))
        = -8 / gamowPeakWidth kT EG ^ 2 := by
  obtain ⟨hx₀, hcube⟩ := sqrt_peak_cube hTemp hGamow
  have hE₀ := gamowPeakEnergy_pos hTemp hGamow
  have hE₀x : gamowPeakEnergy kT EG = Real.sqrt (gamowPeakEnergy kT EG) ^ 2 :=
    (Real.sq_sqrt hE₀.le).symm
  have hW : gamowPeakWidth kT EG ^ 2 = 16 * (gamowPeakEnergy kT EG * kT / 3) := by
    rw [gamowPeakWidth, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  set x₀ := Real.sqrt (gamowPeakEnergy kT EG)
  have hb : Real.sqrt EG = 2 * x₀ ^ 3 / kT := by
    rw [hcube]; field_simp
  rw [hW, hb, hE₀x]
  constructor
  · field_simp; ring
  · field_simp; ring

end Coelestis.NuclearPhysics
