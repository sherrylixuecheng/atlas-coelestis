import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.Polynomial
import ForMathlib.Analysis.SpecialFunctions.Legendre

/-!
# QA-05 · Optical theorem from unitarity of the partial-wave S-matrix (statement)

**Theory.** For scattering by a central potential at wave number `k > 0`, the amplitude is a
sum over partial waves `l`,
`f(θ) = ∑_l (2l + 1) f_l P_l(cos θ)`, `f_l = (S_l − 1)/(2ik)`,
where `P_l` are the Legendre polynomials and `S_l` the partial-wave S-matrix elements.
For purely elastic scattering unitarity means `|S_l| = 1`, i.e. `S_l = e^{2iδ_l}` with real
phase shifts `δ_l`, and then `f_l = e^{iδ_l} sin δ_l / k`. Integrating `|f|²` over the sphere
and using Legendre orthogonality gives
`σ = 2π ∫₀^π |f(θ)|² sin θ dθ = (4π/k²) ∑_l (2l + 1) sin² δ_l = (4π/k) Im f(0)`,
the optical theorem (Feenberg 1932). With absorption, `S_l = η_l e^{2iδ_l}`, `0 ≤ η_l ≤ 1`
(`|S_l| ≤ 1`), the elastic cross section is `σ_el = (π/k²) ∑ (2l + 1)|1 − S_l|²`, the reaction
cross section is `σ_inel = (π/k²) ∑ (2l + 1)(1 − |S_l|²)`, and
`σ_tot = σ_el + σ_inel = (4π/k) Im f(0) ≥ σ_el`.

**Setting.** Finitely many partial waves `l ≤ L` (any `L`), so that every sum is finite.
`P_l(u)` is the order-zero associated Legendre function of the vendored `lean_dft` library
(`ForMathlib.assocLegendre l 0`, Rodrigues' formula). Angles are real numbers `θ`; the
cross section is `2π ∫₀^π |f(θ)|² sin θ dθ` (azimuthal symmetry), an interval integral in
Mathlib's sense. Complex numbers and `Complex.exp` come from Mathlib.

**Assumptions** (explicit hypotheses of the theorems).
* `0 < k` (`hk`) for the cross-section formulas.
* Elastic version: the phase shifts `δ : ℕ → ℝ` are real, which is the statement `|S_l| = 1`
  (`phaseShiftAmplitude_eq_sMatrixAmplitude` identifies the amplitude with
  `S_l = e^{2iδ_l}`).
* Absorptive version: arbitrary complex `S_l`; the inequalities assume `|S_l| ≤ 1` for
  `l ≤ L` (`hS`). Any `S_l` with `|S_l| ≤ 1` has the form `η_l e^{2iδ_l}` with `0 ≤ η_l ≤ 1`.

**Results.**
* Reusable Legendre section: `legendreP_one` (`P_l(1) = 1`) and
  `integral_legendreP_mul_legendreP` (`∫₋₁¹ P_l P_m = 2δ_{lm}/(2l + 1)`), proved, not assumed.
* `angularCrossSection_partialWaveAmplitude`: `σ = 4π ∑ (2l + 1)|a_l|²` for any coefficients.
* `angularCrossSection_phaseShiftAmplitude`, `optical_theorem_phaseShift`: the elastic
  formulas `σ = (4π/k²) ∑ (2l + 1) sin² δ_l = (4π/k) Im f(0)`.
* `angularCrossSection_sMatrixAmplitude`, `optical_theorem_sMatrix`,
  `inelasticCrossSection_nonneg`, `angularCrossSection_le_totalCrossSection`,
  `angularCrossSection_le_optical`: the absorptive version.

**Not covered here.** The derivation of the partial-wave expansion from the Schrödinger
equation (existence of phase shifts, asymptotics of the radial solutions, convergence of the
infinite partial-wave series, e.g. for Coulomb or long-range potentials); `σ_inel` is
defined from the partial-wave flux loss `1 − |S_l|²`, not derived from a model of the inelastic
channels; the general (non-central, operator) optical theorem from unitarity of the full
S-matrix; spin, identical particles and relativistic scattering.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/OpticalTheorem.lean` under the same names.
-/

open Polynomial intervalIntegral
open scoped Nat

namespace Coelestis.AdvancedQuantum

/-! ## Legendre polynomials `P_l` (reusable section) -/

section Legendre

/-- Legendre polynomial `P_l(u)`, defined as `lean_dft`'s associated Legendre function of order
`m = 0` (Rodrigues' formula `P_l(u) = (2^l l!)⁻¹ dˡ/duˡ (u² − 1)^l`). -/
noncomputable def legendreP (l : ℕ) (u : ℝ) : ℝ := ForMathlib.assocLegendre l 0 u

/-- `P_l` as a real polynomial, by Rodrigues' formula (used in the proofs; `legendreP l u` is its
value at `u`). -/
noncomputable def legendrePoly (l : ℕ) : ℝ[X] :=
  C (((2 : ℝ) ^ l * (l ! : ℝ))⁻¹) * derivative^[l] ((X ^ 2 - 1 : ℝ[X]) ^ l)

/-- Normalization `P_l(1) = 1`. -/
theorem legendreP_one (l : ℕ) : legendreP l 1 = 1 := sorry

/-- Formalization result · Orthogonality of Legendre polynomials of strictly ordered degree. -/
theorem integral_legendreP_mul_legendreP_of_lt {l m : ℕ} (hml : m < l) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP m u = 0 := by
  sorry

/-- **Legendre orthogonality** `∫₋₁¹ P_l P_m du = 2 δ_{lm} / (2l + 1)`. -/
theorem integral_legendreP_mul_legendreP (l m : ℕ) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP m u =
      if l = m then 2 / (2 * (l : ℝ) + 1) else 0 := sorry

theorem legendrePoly_eval (l : ℕ) (u : ℝ) : (legendrePoly l).eval u = legendreP l u := by
  sorry

theorem continuous_legendreP (l : ℕ) : Continuous (legendreP l) := by
  sorry

theorem integral_mul_iterate_derivative_rodrigues (l : ℕ) {n : ℕ} (hn : n ≤ l) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval x =
      (-1) ^ n * ∫ x in (-1 : ℝ)..1, (derivative^[n] q).eval x * ((X ^ 2 - 1 : ℝ[X]) ^ l).eval x := by
  sorry

theorem natDegree_legendrePoly_le (l : ℕ) : (legendrePoly l).natDegree ≤ l := by
  sorry

theorem integral_mul_legendrePoly (l : ℕ) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (legendrePoly l).eval x =
      ((2 : ℝ) ^ l * (l ! : ℝ))⁻¹ * (-1) ^ l *
        ∫ x in (-1 : ℝ)..1, (derivative^[l] q).eval x * ((X ^ 2 - 1 : ℝ[X]) ^ l).eval x := by
  sorry

theorem iterate_derivative_two_mul_rodrigues (l : ℕ) :
    derivative^[2 * l] ((X ^ 2 - 1 : ℝ[X]) ^ l) = C ((2 * l)! : ℝ) := by
  sorry

theorem integral_sq_sub_one_pow (l : ℕ) :
    ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1) ^ l =
      (-1) ^ l * 2 ^ (2 * l + 1) * (l ! : ℝ) ^ 2 / ((2 * l + 1)! : ℝ) := by
  sorry

theorem integral_legendreP_sq (l : ℕ) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP l u = 2 / (2 * l + 1) := by
  sorry

end Legendre

open Complex Finset

/-! ## Partial-wave scattering amplitudes and cross sections -/

section PartialWaves

/-- Scattering amplitude truncated at `l ≤ L` with partial-wave coefficients `a_l`:
`f(θ) = ∑_{l ≤ L} (2l + 1) a_l P_l(cos θ)`. -/
noncomputable def partialWaveAmplitude (L : ℕ) (a : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ l ∈ range (L + 1), (2 * (l : ℂ) + 1) * a l * (legendreP l (Real.cos θ) : ℂ)

/-- Integrated cross section of an amplitude `f(θ)` (azimuthally symmetric scattering):
`σ = ∫ |f|² dΩ = 2π ∫₀^π |f(θ)|² sin θ dθ`. -/
noncomputable def angularCrossSection (f : ℝ → ℂ) : ℝ :=
  2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, ‖f θ‖ ^ 2 * Real.sin θ

/-- Elastic amplitude with real phase shifts `δ_l` (`|S_l| = 1`):
`f(θ) = (1/k) ∑_{l ≤ L} (2l + 1) e^{iδ_l} sin δ_l P_l(cos θ)`. -/
noncomputable def phaseShiftAmplitude (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) (θ : ℝ) : ℂ :=
  partialWaveAmplitude L (fun l => Complex.exp (δ l * I) * Real.sin (δ l) / k) θ

/-- Amplitude from partial-wave S-matrix elements `S_l` (possibly absorptive,
`S_l = η_l e^{2iδ_l}`): `f(θ) = ∑_{l ≤ L} (2l + 1) (S_l − 1)/(2ik) P_l(cos θ)`. -/
noncomputable def sMatrixAmplitude (k : ℝ) (L : ℕ) (S : ℕ → ℂ) (θ : ℝ) : ℂ :=
  partialWaveAmplitude L (fun l => (S l - 1) / (2 * I * k)) θ

/-- Reaction (absorption) cross section from the flux lost in each partial wave:
`σ_inel = (π/k²) ∑_{l ≤ L} (2l + 1) (1 − |S_l|²)`. -/
noncomputable def inelasticCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ) : ℝ :=
  Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * (1 - ‖S l‖ ^ 2)

/-- Total cross section `σ_tot = σ_el + σ_inel`, with `σ_el` the integrated elastic cross
section of `sMatrixAmplitude`. -/
noncomputable def totalCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ) : ℝ :=
  angularCrossSection (sMatrixAmplitude k L S) + inelasticCrossSection k L S

/-- Proof auxiliary · Expansion of the finite phase-shift amplitude. -/
theorem phaseShiftAmplitude_eq (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) :
    phaseShiftAmplitude k L δ =
      partialWaveAmplitude L (fun l => Complex.exp (δ l * I) * Real.sin (δ l) / k) := by
  sorry

/-- Proof auxiliary · Expansion of the finite scattering-matrix amplitude. -/
theorem sMatrixAmplitude_eq (k : ℝ) (L : ℕ) (S : ℕ → ℂ) :
    sMatrixAmplitude k L S = partialWaveAmplitude L (fun l => (S l - 1) / (2 * I * k)) := by
  sorry

/-- Proof auxiliary · Complex coefficient formula for a phase shift. -/
theorem phaseShift_coeff_eq (k x : ℝ) :
    Complex.exp (x * I) * (Real.sin x : ℂ) / k = (Complex.exp (2 * x * I) - 1) / (2 * I * k) := by
  sorry

/-- Formalization result · Integral of the squared Legendre expansion. -/
theorem integral_sq_sum_legendreP (s : Finset ℕ) (x : ℕ → ℝ) :
    ∫ u in (-1 : ℝ)..1, (∑ l ∈ s, x l * legendreP l u) ^ 2 =
      ∑ l ∈ s, x l ^ 2 * (2 / (2 * (l : ℝ) + 1)) := by
  sorry

/-- Proof auxiliary · Norm of the weighted phase-shift coefficient. -/
theorem norm_two_mul_add_one_mul (l : ℕ) (z : ℂ) :
    ‖(2 * (l : ℂ) + 1) * z‖ = (2 * (l : ℝ) + 1) * ‖z‖ := by
  sorry

/-- Cross section of a general partial-wave series: `σ = 4π ∑_{l ≤ L} (2l + 1) |a_l|²`. -/
theorem angularCrossSection_partialWaveAmplitude (L : ℕ) (a : ℕ → ℂ) :
    angularCrossSection (partialWaveAmplitude L a) =
      4 * Real.pi * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2 := sorry

/-- Formalization result · Forward amplitude of a finite Legendre expansion. -/
theorem partialWaveAmplitude_zero (L : ℕ) (a : ℕ → ℂ) :
    partialWaveAmplitude L a 0 = ∑ l ∈ range (L + 1), (2 * (l : ℂ) + 1) * a l := by
  sorry

/-- Proof auxiliary · Imaginary part of the forward amplitude. -/
theorem partialWaveAmplitude_zero_im (L : ℕ) (a : ℕ → ℂ) :
    (partialWaveAmplitude L a 0).im = ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * (a l).im := by
  sorry

/-- Elastic cross section from phase shifts: `σ = (4π/k²) ∑_{l ≤ L} (2l + 1) sin² δ_l`. -/
theorem angularCrossSection_phaseShiftAmplitude {k : ℝ} (hk : 0 < k) (L : ℕ) (δ : ℕ → ℝ) :
    angularCrossSection (phaseShiftAmplitude k L δ) =
      4 * Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * Real.sin (δ l) ^ 2 := sorry

/-- **Optical theorem** (elastic, `|S_l| = 1`): `σ = (4π/k) Im f(0)`. -/
theorem optical_theorem_phaseShift {k : ℝ} (hk : 0 < k) (L : ℕ) (δ : ℕ → ℝ) :
    angularCrossSection (phaseShiftAmplitude k L δ) =
      4 * Real.pi / k * (phaseShiftAmplitude k L δ 0).im := sorry

/-- Unitarity link: the phase-shift amplitude is the S-matrix amplitude with
`S_l = e^{2iδ_l}`, since `(e^{2iδ} − 1)/(2ik) = e^{iδ} sin δ / k`. -/
theorem phaseShiftAmplitude_eq_sMatrixAmplitude (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) :
    phaseShiftAmplitude k L δ = sMatrixAmplitude k L (fun l => Complex.exp (2 * δ l * I)) :=
  sorry

/-- Proof auxiliary · Squared norm of the scattering-matrix coefficient. -/
theorem sMatrix_coeff_norm_sq {k : ℝ} (hk : 0 < k) (z : ℂ) :
    ‖(z - 1) / (2 * I * k)‖ ^ 2 = ‖1 - z‖ ^ 2 / (4 * k ^ 2) := by
  sorry

/-- Proof auxiliary · Imaginary part of the scattering-matrix coefficient. -/
theorem sMatrix_coeff_im {k : ℝ} (hk : 0 < k) (z : ℂ) :
    ((z - 1) / (2 * I * k)).im = (1 - z.re) / (2 * k) := by
  sorry

/-- Elastic cross section with absorption: `σ_el = (π/k²) ∑_{l ≤ L} (2l + 1) |1 − S_l|²`. -/
theorem angularCrossSection_sMatrixAmplitude {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ) :
    angularCrossSection (sMatrixAmplitude k L S) =
      Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * ‖1 - S l‖ ^ 2 := sorry

/-- **Optical theorem with absorption**: `σ_tot = σ_el + σ_inel = (4π/k) Im f(0)`. -/
theorem optical_theorem_sMatrix {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ) :
    totalCrossSection k L S = 4 * Real.pi / k * (sMatrixAmplitude k L S 0).im := sorry

/-- `σ_inel ≥ 0` when every `|S_l| ≤ 1`. -/
theorem inelasticCrossSection_nonneg (k : ℝ) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) : 0 ≤ inelasticCrossSection k L S := sorry

/-- `σ_el ≤ (4π/k) Im f(0)` when every `|S_l| ≤ 1`. -/
theorem angularCrossSection_le_optical {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) :
    angularCrossSection (sMatrixAmplitude k L S) ≤
      4 * Real.pi / k * (sMatrixAmplitude k L S 0).im := sorry

/-- `σ_el ≤ σ_tot` when every `|S_l| ≤ 1`. -/
theorem angularCrossSection_le_totalCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) :
    angularCrossSection (sMatrixAmplitude k L S) ≤ totalCrossSection k L S := sorry

theorem integral_cos_mul_sin (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ = ∫ u in (-1 : ℝ)..1, g u := by
  sorry

end PartialWaves

end Coelestis.AdvancedQuantum
