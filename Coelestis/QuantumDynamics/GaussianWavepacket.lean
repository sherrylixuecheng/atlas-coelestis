import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian wavepacket dynamics for a quadratic potential (QD-15)

In one continuum spatial dimension, use units with mass and ℏ equal to one.
The wavepacket is exp(a(t)(x-q(t))² + i p(t)(x-q(t)) + g(t)), where
the centre q and momentum p are real, the width coefficient a has negative
real part and g combines the logarithmic amplitude and phase. At any fixed
time, κ, b and c are the real coefficients of V(x) = κ x²/2 + b x + c.

The pointwise Schrödinger equation at that time is equivalent to Hamilton's
equations for (q,p), a Riccati equation for a and the scalar equation for g.
The proof differentiates the ansatz, cancels its nonzero exponential and
compares the three powers of x-q. This scalar result does not assert
global existence of the parameter ODE or uniqueness in a Hilbert space.
-/

namespace Coelestis.QuantumDynamics

open Complex

/-- Gaussian with real position and momentum and complex width and log amplitude. -/
noncomputable def gaussianWavepacket (q p : ℝ) (a g : ℂ) (x : ℝ) : ℂ :=
  exp (a * ((x : ℂ) - q) ^ 2 + I * p * ((x : ℂ) - q) + g)

private theorem gaussianWavepacket_hasDerivAt_space (q p : ℝ) (a g : ℂ) (x : ℝ) :
    HasDerivAt (gaussianWavepacket q p a g)
      (gaussianWavepacket q p a g x * (2 * a * ((x : ℂ) - q) + I * p)) x := by
  have hShift := ((hasDerivAt_id x).ofReal_comp).sub_const (q : ℂ)
  have hExponent := (((hShift.pow 2).const_mul a).add
    (hShift.const_mul (I * p))).add_const g
  refine hExponent.cexp.congr_deriv ?_
  change gaussianWavepacket q p a g x * _ = _
  congr 1
  simp only [id_eq, Complex.ofReal_one]
  ring

private theorem gaussianWavepacket_deriv_space_twice (q p : ℝ) (a g : ℂ) (x : ℝ) :
    deriv (deriv (gaussianWavepacket q p a g)) x =
      gaussianWavepacket q p a g x * ((2 * a * ((x : ℂ) - q) + I * p) ^ 2 + 2 * a) := by
  have hFirst : deriv (gaussianWavepacket q p a g) =
      fun y => gaussianWavepacket q p a g y * (2 * a * ((y : ℂ) - q) + I * p) :=
    funext fun y => (gaussianWavepacket_hasDerivAt_space q p a g y).deriv
  rw [hFirst]
  have hShift := ((hasDerivAt_id x).ofReal_comp).sub_const (q : ℂ)
  have hLinear := (hShift.const_mul (2 * a)).add_const (I * p)
  calc
    _ = _ := ((gaussianWavepacket_hasDerivAt_space q p a g x).mul hLinear).deriv
    _ = _ := by simp only [id_eq, Complex.ofReal_one]; ring

/-- Exact scalar Schrödinger dynamics within the differentiable Gaussian ansatz. -/
theorem gaussianWavepacket_schrodinger_iff (q p : ℝ → ℝ) (a g : ℝ → ℂ)
    (t qdot pdot κ b c : ℝ) (adot gdot : ℂ)
    (hq : HasDerivAt q qdot t) (hp : HasDerivAt p pdot t)
    (ha : HasDerivAt a adot t) (hg : HasDerivAt g gdot t) (hDecay : (a t).re < 0) :
    (∀ x : ℝ, I * deriv (fun s => gaussianWavepacket (q s) (p s) (a s) (g s) x) t =
      -(1 / 2 : ℂ) * deriv (deriv (gaussianWavepacket (q t) (p t) (a t) (g t))) x +
        ((κ : ℂ) * (x : ℂ) ^ 2 / 2 + b * (x : ℂ) + c) *
          gaussianWavepacket (q t) (p t) (a t) (g t) x) ↔
    qdot = p t ∧ pdot = -(κ * q t + b) ∧
      I * adot = (κ : ℂ) / 2 - 2 * (a t) ^ 2 ∧
      I * gdot = -(a t) - (p t : ℂ) ^ 2 / 2 + (κ : ℂ) * (q t : ℂ) ^ 2 / 2 +
        b * (q t : ℂ) + c := by
  have hTime (x : ℝ) :
      deriv (fun s => gaussianWavepacket (q s) (p s) (a s) (g s) x) t =
        gaussianWavepacket (q t) (p t) (a t) (g t) x *
          (adot * ((x : ℂ) - q t) ^ 2 - 2 * a t * qdot * ((x : ℂ) - q t) +
            I * pdot * ((x : ℂ) - q t) - I * p t * qdot + gdot) := by
    have hShift := hq.ofReal_comp.const_sub (x : ℂ)
    have hExponent := ((ha.mul (hShift.pow 2)).add
      ((hp.ofReal_comp.const_mul I).mul hShift)).add hg
    calc
      _ = _ := hExponent.cexp.deriv
      _ = _ := by
        change gaussianWavepacket (q t) (p t) (a t) (g t) x * _ = _
        congr 1
        simp only [Pi.pow_apply]
        ring
  let quadratic : ℂ := I * adot + 2 * (a t) ^ 2 - (κ : ℂ) / 2
  let linear : ℂ := -(2 * I * a t * ((qdot : ℂ) - p t)) -
    ((pdot : ℂ) + κ * (q t : ℂ) + b)
  let constant : ℂ := I * gdot + (p t : ℂ) * qdot + a t - (p t : ℂ) ^ 2 / 2 -
    (κ : ℂ) * (q t : ℂ) ^ 2 / 2 - b * (q t : ℂ) - c
  have hResidual (x : ℝ) :
      I * deriv (fun s => gaussianWavepacket (q s) (p s) (a s) (g s) x) t -
        (-(1 / 2 : ℂ) * deriv (deriv (gaussianWavepacket (q t) (p t) (a t) (g t))) x +
          ((κ : ℂ) * (x : ℂ) ^ 2 / 2 + b * (x : ℂ) + c) *
            gaussianWavepacket (q t) (p t) (a t) (g t) x) =
        (quadratic * ((x : ℂ) - q t) ^ 2 + linear * ((x : ℂ) - q t) + constant) *
          gaussianWavepacket (q t) (p t) (a t) (g t) x := by
    rw [hTime, gaussianWavepacket_deriv_space_twice]
    dsimp only [quadratic, linear, constant]
    ring_nf
    rw [Complex.I_sq]
    ring
  constructor
  · intro hSchrodinger
    have hPolynomial (x : ℝ) :
        quadratic * ((x : ℂ) - q t) ^ 2 + linear * ((x : ℂ) - q t) + constant = 0 := by
      have hZero := (hResidual x).symm.trans (sub_eq_zero.mpr (hSchrodinger x))
      exact (mul_eq_zero.mp hZero).resolve_right (Complex.exp_ne_zero _)
    have hConstant : constant = 0 := by simpa using hPolynomial (q t)
    have hPlus : quadratic + linear + constant = 0 := by
      simpa using hPolynomial (q t + 1)
    have hMinus : quadratic - linear + constant = 0 := by
      simpa [sub_eq_add_neg] using hPolynomial (q t - 1)
    have hQuadratic : quadratic = 0 := by
      linear_combination (hPlus + hMinus) / 2 - hConstant
    have hLinear : linear = 0 := by linear_combination (hPlus - hMinus) / 2
    have hImag := congrArg Complex.im hLinear
    simp only [linear, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.sub_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at hImag
    have hCentre : qdot = p t := by
      have hProduct : (a t).re * (qdot - p t) = 0 := by linear_combination -hImag / 2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left (ne_of_lt hDecay))
    have hMomentum : pdot = -(κ * q t + b) := by
      have hReal := congrArg Complex.re hLinear
      simp [linear, hCentre] at hReal
      linarith
    exact ⟨hCentre, hMomentum, by linear_combination hQuadratic,
      by dsimp [constant] at hConstant; rw [hCentre] at hConstant; linear_combination hConstant⟩
  · rintro ⟨hCentre, hMomentum, hWidth, hAmplitude⟩ x
    have hQuadratic : quadratic = 0 := by dsimp [quadratic]; linear_combination hWidth
    have hLinear : linear = 0 := by simp [linear, hCentre, hMomentum, add_assoc]
    have hConstant : constant = 0 := by
      dsimp [constant]
      rw [hCentre]
      linear_combination hAmplitude
    apply sub_eq_zero.mp
    rw [hResidual x]
    simp [hQuadratic, hLinear, hConstant]

end Coelestis.QuantumDynamics
