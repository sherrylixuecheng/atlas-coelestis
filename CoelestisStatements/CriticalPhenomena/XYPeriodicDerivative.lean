import Mathlib

/-!
# CP-22 · Periodic integration by parts for finite XY Fourier modes

Resample one site independently under the uniform product law. The integral
of a derivative along this coordinate then vanishes by periodicity. Applying
this to a sine character times the Gibbs weight gives the exact charge-shift
identity, without taking a thermodynamic limit.
-/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

noncomputable def turns (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Icc 0 1))

theorem turns_integrable {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (turns V) := by
  sorry

theorem turns_update (i : V) :
    MeasurePreserving (fun z : (V → ℝ) × ℝ => Function.update z.1 i z.2)
      ((turns V).prod (volume.restrict (Icc 0 1))) (turns V) := by
  sorry

theorem periodic_derivative_zero (i : V) (F G : (V → ℝ) → ℝ) (hg : Continuous G)
    (hd : ∀ x t, HasDerivAt (fun s => F (Function.update x i s)) (G (Function.update x i t)) t)
    (hp : ∀ x, F (Function.update x i 1) = F (Function.update x i 0)) :
    (∫ x, G x ∂turns V) = 0 := by
  sorry

noncomputable def phase (q : V → ℤ) (x : V → ℝ) : ℝ :=
  2 * Real.pi * ∑ j, (q j : ℝ) * x j

noncomputable def weight (s : Finset E) (D : E → V → ℤ) (β : ℝ) (x : V → ℝ) : ℝ :=
  Real.exp (β * ∑ e ∈ s, Real.cos (phase (D e) x))

noncomputable def moment (s : Finset E) (D : E → V → ℤ) (β : ℝ) (q : V → ℤ) : ℝ :=
  ∫ x, Real.cos (phase q x) * weight s D β x ∂turns V

theorem phase_update (q : V → ℤ) (x : V → ℝ) (i : V) (t : ℝ) :
    phase q (Function.update x i t) =
      phase q (Function.update x i 0) + (q i : ℝ) * (2 * Real.pi) * t := by
  sorry

theorem phase_deriv (q : V → ℤ) (x : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun u => phase q (Function.update x i u)) ((q i : ℝ) * (2 * Real.pi)) t := by
  sorry

end Coelestis.CriticalPhenomena.XYFourier
