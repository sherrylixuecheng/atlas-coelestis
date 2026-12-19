import Coelestis.Plasma.PenroseNormalizedModes

/-!
# PL-13 · Separated growing solutions of the linearized Vlasov–Poisson PDE

For a one-dimensional homogeneous equilibrium whose velocity derivative is
(v g(v)), take the complex potential (e^{ik(x-zt)}) and the perturbation
(e^{ik(x-zt)} f(v)). Direct differentiation and velocity integration show
that the two PDEs are equivalent to the normalized Fourier equations.
The growing-mode threshold follows for an even quotient with one sign
change. This result concerns single separated modes on the real line.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Plasma

/-- Unit-potential plane wave with wave number k and complex phase speed z. -/
noncomputable def penrosePlaneWave (k : ℝ) (z : ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - z * (t : ℂ)))

private theorem penrose_planeWave_space (k : ℝ) (z : ℂ) (t x : ℝ) :
    HasDerivAt (penrosePlaneWave k z t)
      ((Complex.I * (k : ℂ)) * penrosePlaneWave k z t x) x := by
  unfold penrosePlaneWave
  have h := (hasDerivAt_id x).ofReal_comp.sub_const (z * (t : ℂ))
  simpa [mul_comm] using (h.const_mul (Complex.I * (k : ℂ))).cexp

private theorem penrose_planeWave_time (k : ℝ) (z : ℂ) (t x : ℝ) :
    HasDerivAt (fun s => penrosePlaneWave k z s x)
      ((Complex.I * (k : ℂ) * (-z)) * penrosePlaneWave k z t x) t := by
  unfold penrosePlaneWave
  have h := ((hasDerivAt_id t).ofReal_comp.const_mul z).const_sub (x : ℂ)
  simpa [mul_comm] using (h.const_mul (Complex.I * (k : ℂ))).cexp

private theorem penrose_separated_equations (g : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (z : ℂ) (f : ℝ → ℂ) :
    ((∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave k z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
          deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave k z t)) x =
          ∫ v, penrosePlaneWave k z t x * f v)) ↔
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (g v : ℂ) * (v : ℂ)) ∧
      (∫ v, f v) = (k : ℂ) ^ 2 := by
  have hTransport (t x v : ℝ) :
      deriv (fun s => penrosePlaneWave k z s x * f v) t +
        (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
      (Complex.I * (k : ℂ) * penrosePlaneWave k z t x) *
        (((v : ℂ) - z) * f v) := by
    rw [((penrose_planeWave_time k z t x).mul_const _).deriv,
      ((penrose_planeWave_space k z t x).mul_const _).deriv]
    ring
  have hPoisson (t x : ℝ) :
      -deriv (deriv (penrosePlaneWave k z t)) x =
        penrosePlaneWave k z t x * (k : ℂ) ^ 2 := by
    have h : deriv (penrosePlaneWave k z t) =
        fun y => (Complex.I * (k : ℂ)) * penrosePlaneWave k z t y :=
      funext fun y => (penrose_planeWave_space k z t y).deriv
    rw [h, ((penrose_planeWave_space k z t x).const_mul _).deriv]
    calc
      _ = -(Complex.I ^ 2) * (k : ℂ) ^ 2 * penrosePlaneWave k z t x := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  constructor
  · rintro ⟨hV, hP⟩
    refine ⟨fun v => ?_, ?_⟩
    · have hv := hV 0 0 v
      rw [hTransport, (penrose_planeWave_space k z 0 0).deriv] at hv
      apply mul_left_cancel₀ _ hv
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk.ne'))
        (Complex.exp_ne_zero _)
    · have hp := hP 0 0
      rw [hPoisson, integral_const_mul] at hp
      exact (mul_left_cancel₀ (Complex.exp_ne_zero _) hp).symm
  · rintro ⟨hV, hP⟩
    refine ⟨fun t x v => ?_, fun t x => ?_⟩
    · rw [hTransport, (penrose_planeWave_space k z t x).deriv, hV]
    · rw [hPoisson, integral_const_mul, hP]

/-- The Penrose threshold for actual separated solutions of the linearized PDE. -/
theorem penrose_separated_pde_threshold (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave k z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
          deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave k z t)) x =
          ∫ v, penrosePlaneWave k z t x * f v)) ↔ k ^ 2 < ∫ v, g v := by
  rw [← penrose_normalized_mode_threshold g hg heven c hsign k hk]
  constructor
  · rintro ⟨z, f, hz, hf, hV, hP⟩
    obtain ⟨hTransport, hPoisson⟩ := (penrose_separated_equations g k hk z f).mp ⟨hV, hP⟩
    exact ⟨z, f, hz, hf, hTransport, hPoisson⟩
  · rintro ⟨z, f, hz, hf, hTransport, hPoisson⟩
    obtain ⟨hV, hP⟩ := (penrose_separated_equations g k hk z f).mpr ⟨hTransport, hPoisson⟩
    exact ⟨z, f, hz, hf, hV, hP⟩

end Coelestis.Plasma
