import Coelestis.PhaseTransformations.CahnHilliardEnergy
import Coelestis.PhaseTransformations.SpinodalInstability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for PT-12 · Cahn–Hilliard equation: mass conservation and free-energy decrease

1. **The hypotheses can hold together** (the statements are not vacuous). With the concave
   (spinodal) bulk energy `f(u) = −u²`, `κ = 1`, `M = 1`, the growing Fourier mode
   `c(t, x) = eᵗ cos x` is an exact, non-stationary solution of the nonlinear Cahn–Hilliard equation:
   `μ = −2c − ∂ₓ²c = −eᵗ cos x`, `∂ₓ²μ = eᵗ cos x = ∂ₜc`. It is `2π`-periodic and smooth, so
   * every hypothesis of the explicit versions holds (PT-12.1, 12.3);
   * the hypotheses `C⁴`, `C³` and the `deriv` form of the equation of the smooth version hold
     (PT-12.5, 12.7).
   The amplitude grows like `eᵗ`, yet the free energy decreases: this is spinodal decomposition.
2. **Known answers**: for that mode, the mass `∫₀^{2π} eᵗ cos x dx = 0`, and the theorem gives
   `dF/dt = −∫₀^{2π} e^{2t} sin² x dx = −π e^{2t}`, which matches the direct computation
   `F(t) = ∫₀^{2π} (−e^{2t} cos² x + e^{2t} sin² x / 2) dx = −π e^{2t}/2`. For a uniform field
   `c ≡ c₀` the mass is `c₀ L` and the free energy `f(c₀) L`.
3. **Convention check against PT-13**: PT-13's growth rate with `κ' = κ/2` is
   `−M k² (f″ + κ k²)`, the growth rate of this file's linearized equation.
-/

namespace Coelestis.PhaseTransformations.CahnHilliardEnergyTest

open Real Function Coelestis.PhaseTransformations

/-- Known answer: mass of a uniform field. -/
example (L c₀ t : ℝ) : cahnHilliardMass L (fun _ _ => c₀) t = c₀ * L := by
  simp [cahnHilliardMass, mul_comm]

/-- Known answer: free energy of a uniform field is `f(c₀) L`. -/
example (f : ℝ → ℝ) (κ L c₀ t : ℝ) :
    cahnHilliardEnergy f κ L (fun _ _ => c₀) t = f c₀ * L := by
  simp [cahnHilliardEnergy, mul_comm]

/-- Convention check: PT-13's growth rate with `κ' = κ/2` is `−M k² (f″ + κ k²)`. -/
example (M f2 κ k : ℝ) :
    spinodalGrowthRate M f2 (κ / 2) k = -M * k ^ 2 * (f2 + κ * k ^ 2) := by
  unfold spinodalGrowthRate; ring

/-- The growing mode `c(t, x) = eᵗ cos x`. -/
private noncomputable def mode (t x : ℝ) : ℝ := exp t * cos x

/-- Concave bulk energy `f(u) = −u²`. -/
private def fq (u : ℝ) : ℝ := -u ^ 2

private lemma hasDerivAt_fq (u : ℝ) : HasDerivAt fq (-2 * u) u := by
  have h : HasDerivAt (fun v : ℝ => -v ^ 2) (-((2 : ℕ) * u ^ (2 - 1))) u := (hasDerivAt_pow 2 u).neg
  exact h.congr_deriv (by push_cast; ring)

private lemma dCos (t x : ℝ) : HasDerivAt (fun y => exp t * cos y) (-(exp t * sin x)) x :=
  ((hasDerivAt_cos x).const_mul (exp t)).congr_deriv (by ring)

private lemma dMode (t x : ℝ) : HasDerivAt (mode t) (-(exp t * sin x)) x := dCos t x

private lemma dSin (t x : ℝ) : HasDerivAt (fun y => exp t * sin y) (exp t * cos x) x :=
  (hasDerivAt_sin x).const_mul (exp t)

private lemma dNegSin (t x : ℝ) : HasDerivAt (fun y => -(exp t * sin y)) (-(exp t * cos x)) x :=
  (dSin t x).neg

private lemma dNegCos (t x : ℝ) : HasDerivAt (fun y => -(exp t * cos y)) (exp t * sin x) x :=
  (dCos t x).neg.congr_deriv (by ring)

private lemma continuous_mode : Continuous (uncurry mode) := by
  show Continuous fun p : ℝ × ℝ => exp p.1 * cos p.2
  fun_prop

private lemma mode_per (t x : ℝ) : mode t (x + 2 * π) = mode t x := by
  simp only [mode, cos_add_two_pi]

private lemma mode_mu (t x : ℝ) :
    -(exp t * cos x) = (fun u : ℝ => -2 * u) (mode t x) - 1 * -(exp t * cos x) := by
  simp only [mode]; ring

/-- Known answer: the mode carries zero mass over a period. -/
example (t : ℝ) : cahnHilliardMass (2 * π) mode t = 0 := by
  simp [cahnHilliardMass, mode, intervalIntegral.integral_const_mul, integral_cos]

/-- Witness for PT-12.3: every hypothesis holds for the growing mode, and the identity gives
`dF/dt = −π e^{2t}`. -/
example (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy fq 1 (2 * π) mode) (-(π * exp (2 * t₀))) t₀ := by
  have h := hasDerivAt_cahnHilliardEnergy (M := 1) (κ := 1) (L := 2 * π) (f := fq)
    (df := fun u => -2 * u) (c := mode) (ct := fun t x => exp t * cos x)
    (cx := fun t x => -(exp t * sin x)) (cxx := fun t x => -(exp t * cos x))
    (cxt := fun t x => -(exp t * sin x)) (μ := fun t x => -(exp t * cos x))
    (μx := fun t x => exp t * sin x) (μxx := fun t x => exp t * cos x)
    mode_per dMode dNegSin
    (fun t x => (hasDerivAt_exp t).mul_const (cos x))
    (fun t x => ((hasDerivAt_exp t).mul_const (sin x)).neg)
    dCos dNegCos dSin
    hasDerivAt_fq (by fun_prop)
    continuous_mode (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
    mode_mu (fun t x => by ring) t₀
  have hint : ∫ x in (0 : ℝ)..2 * π, (exp t₀ * sin x) ^ 2 = π * exp (2 * t₀) := by
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    have he : exp t₀ ^ 2 = exp (2 * t₀) := by rw [sq, ← exp_add]; ring_nf
    simp [he]; ring
  rw [hint, one_mul] at h
  exact h

/-- Witness for PT-12.1: the mass of the growing mode is conserved. -/
example (t₀ : ℝ) : HasDerivAt (cahnHilliardMass (2 * π) mode) 0 t₀ :=
  hasDerivAt_cahnHilliardMass (M := 1) (κ := 1) (df := fun u => -2 * u)
    (cx := fun t x => -(exp t * sin x)) (cxx := fun t x => -(exp t * cos x))
    (ct := fun t x => exp t * cos x) (μ := fun t x => -(exp t * cos x))
    (μx := fun t x => exp t * sin x) (μxx := fun t x => exp t * cos x)
    mode_per dMode dNegSin
    (fun t x => (hasDerivAt_exp t).mul_const (cos x))
    dNegCos dSin
    continuous_mode (by fun_prop) (by fun_prop)
    mode_mu (fun t x => by ring) t₀

/-- The smooth-version hypotheses hold for the growing mode: `C⁴`, `C³` and the equation in
`deriv` form. -/
private lemma mode_smooth_hyps :
    ContDiff ℝ 4 (uncurry mode) ∧ ContDiff ℝ 3 fq ∧
      (∀ t x, mode t (x + 2 * π) = mode t x) ∧
      ∀ t x, deriv (fun s => mode s x) t =
        1 * deriv (deriv (cahnHilliardPotential fq 1 mode t)) x := by
  refine ⟨?_, ?_, mode_per, fun t x => ?_⟩
  · show ContDiff ℝ 4 fun p : ℝ × ℝ => exp p.1 * cos p.2
    fun_prop
  · unfold fq; fun_prop
  · have hdf : deriv fq = fun u => -2 * u := funext fun u => (hasDerivAt_fq u).deriv
    have h1 : deriv (mode t) = fun y => -(exp t * sin y) := funext fun y => (dMode t y).deriv
    have h2 : deriv (fun y => -(exp t * sin y)) = fun y => -(exp t * cos y) :=
      funext fun y => (dNegSin t y).deriv
    have hpot : cahnHilliardPotential fq 1 mode t = fun y => -(exp t * cos y) := by
      funext y; simp only [cahnHilliardPotential, hdf, h1, h2, mode]; ring
    have h3 : deriv (fun y => -(exp t * cos y)) = fun y => exp t * sin y :=
      funext fun y => (dNegCos t y).deriv
    have h4 : deriv (fun y => exp t * sin y) x = exp t * cos x := (dSin t x).deriv
    rw [hpot, h3, h4, one_mul]
    exact ((hasDerivAt_exp t).mul_const (cos x)).deriv

/-- Witness for PT-12.7 and PT-12.5: the smooth versions apply to the growing mode. -/
example (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy fq 1 (2 * π) mode)
      (-(1 * ∫ x in (0 : ℝ)..2 * π, deriv (cahnHilliardPotential fq 1 mode t₀) x ^ 2)) t₀ ∧
    HasDerivAt (cahnHilliardMass (2 * π) mode) 0 t₀ := by
  obtain ⟨h4, h3, hP, hE⟩ := mode_smooth_hyps
  exact ⟨hasDerivAt_cahnHilliardEnergy_of_contDiff h4 h3 hP hE t₀,
    hasDerivAt_cahnHilliardMass_of_contDiff h4 h3 hP hE t₀⟩

end Coelestis.PhaseTransformations.CahnHilliardEnergyTest
