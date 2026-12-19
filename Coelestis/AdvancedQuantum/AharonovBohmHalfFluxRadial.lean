import Coelestis.AdvancedQuantum.MagneticFluxRing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# QA-11 · Planar radial reduction and explicit half-flux modes

The polar magnetic differential expression separates into the radial
Laplacian and the known squared angular magnetic momentum. Conjugating
the radial equation by the inverse square root of the radius isolates
the effective inverse-square coefficient. At half flux it vanishes
in the zero and first angular channels, giving an explicit sine radial
wave which vanishes at the puncture. All differential equalities
are on the punctured plane. Domains and the general-order scattering
asymptotics are outside the construction.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Dimensionless polar magnetic kinetic expression multiplied by the radius squared. -/
noncomputable def abPolarKinetic (α : ℝ) (ψ : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  - (r : ℂ) ^ 2 * deriv (deriv (fun s => ψ s θ)) r -
    (r : ℂ) * deriv (fun s => ψ s θ) r +
    abRingMomentum α (abRingMomentum α (ψ r)) θ

/-- The differential expression is multiplied by (r^2) to display the mode equation. -/
theorem ab_polar_separation (α : ℝ) (m : ℤ) (f : ℝ → ℝ)
    (r θ : ℝ) (hf : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s)
    (hdf : DifferentiableAt ℝ (deriv f) r) :
    abPolarKinetic α (fun s t => (f s : ℂ) * abRingMode m t) r θ =
      ((-(r ^ 2) * deriv (deriv f) r - r * deriv f r + ((m : ℝ) - α) ^ 2 * f r : ℝ) : ℂ) *
        abRingMode m θ := by
  have hRadial : (fun s => deriv (fun t => (f t : ℂ) * abRingMode m θ) s) =ᶠ[𝓝 r]
      fun s => ((deriv f s : ℝ) : ℂ) * abRingMode m θ := by
    filter_upwards [hf] with s hs
    exact (hs.hasDerivAt.ofReal_comp.mul_const (abRingMode m θ)).deriv
  have hAngular (c : ℂ) (v : ℝ → ℂ) (hv : Differentiable ℝ v) :
      abRingMomentum α (fun t => c * v t) = fun t => c * abRingMomentum α v t := by
    funext t
    rw [abRingMomentum, abRingMomentum, ((hv t).hasDerivAt.const_mul c).deriv]
    ring
  have hMode : Differentiable ℝ (abRingMode m) := by
    unfold abRingMode
    fun_prop
  have hMomentum : abRingMomentum α (abRingMode m) =
      fun t => ((m : ℂ) - (α : ℂ)) * abRingMode m t := by
    funext t
    have hangle := (hasDerivAt_id t).ofReal_comp
    have h := ((hangle.const_mul (m : ℂ)).mul_const Complex.I).cexp
    have hd : deriv (abRingMode m) t = abRingMode m t * ((m : ℂ) * Complex.I) := by
      change deriv (fun x : ℝ => Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) t = _
      simpa [abRingMode] using h.deriv
    rw [abRingMomentum, hd]
    linear_combination -(m : ℂ) * abRingMode m t * Complex.I_sq
  have hD : Differentiable ℝ (abRingMomentum α (abRingMode m)) := by
    rw [hMomentum]
    exact hMode.const_mul _
  unfold abPolarKinetic
  rw [hRadial.deriv_eq, (hdf.hasDerivAt.ofReal_comp.mul_const (abRingMode m θ)).deriv,
    hRadial.eq_of_nhds]
  rw [hAngular _ _ hMode, hAngular _ _ hD]
  simp only [abRing_mode_energy]
  push_cast
  ring

/-- Radial expression multiplied by (r^2), at cylindrical order `ν`. -/
noncomputable def abRadialKinetic (ν : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(r ^ 2) * deriv (deriv f) r - r * deriv f r + ν ^ 2 * f r

/-- The Liouville transformation eliminates the first derivative in the radial equation. -/
theorem ab_radial_liouville (ν : ℝ) (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hdg : Differentiable ℝ (deriv g)) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic ν (fun x => x ^ (-(1 / 2) : ℝ) * g x) r =
      r ^ (-(1 / 2) : ℝ) * (-(r ^ 2) * deriv (deriv g) r + (ν ^ 2 - 1 / 4) * g r) := by
  let w (x : ℝ) := x ^ (-(1 / 2) : ℝ)
  let dw (x : ℝ) := -(1 / 2 : ℝ) * x ^ (-(3 / 2) : ℝ)
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt w (dw x) x := by
    have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx.ne')
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h
    exact h
  have hdd (x : ℝ) (hx : 0 < x) :
      HasDerivAt dw ((3 / 4 : ℝ) * x ^ (-(5 / 2) : ℝ)) x := by
    convert (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne')).const_mul
      (-(1 / 2 : ℝ)) using 1
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  let g₁ := deriv g
  have hfirst : (fun x => deriv (fun y => w y * g y) x) =ᶠ[𝓝 r]
      fun x => dw x * g x + w x * g₁ x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((hw x hx).mul (hg x).hasDerivAt).deriv
  have hsecond : deriv (fun x => dw x * g x + w x * g₁ x) r =
      (3 / 4 : ℝ) * r ^ (-(5 / 2) : ℝ) * g r + dw r * deriv g r +
        (dw r * g₁ r + w r * deriv g₁ r) :=
    (((hdd r hr).mul (hg r).hasDerivAt).add ((hw r hr).mul (hdg r).hasDerivAt)).deriv
  have hw₁ : r * r ^ (-(3 / 2) : ℝ) = w r := by
    rw [show r * r ^ (-(3 / 2) : ℝ) = r ^ (1 : ℝ) * r ^ (-(3 / 2) : ℝ) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_add hr]
    congr 1
    norm_num
  have hw₂ : r ^ 2 * r ^ (-(5 / 2) : ℝ) = w r := by
    rw [show r ^ 2 * r ^ (-(5 / 2) : ℝ) = r ^ (2 : ℝ) * r ^ (-(5 / 2) : ℝ) by
      rw [Real.rpow_two]]
    rw [← Real.rpow_add hr]
    congr 1
    norm_num
  change abRadialKinetic ν (fun x => w x * g x) r =
    w r * (-(r ^ 2) * deriv (deriv g) r + (ν ^ 2 - 1 / 4) * g r)
  unfold abRadialKinetic
  rw [hfirst.deriv_eq, hsecond, ((hw r hr).fun_mul (hg r).hasDerivAt).deriv]
  dsimp only [g₁, dw]
  linear_combination -(3 / 4 : ℝ) * g r * hw₂ +
    ((1 / 2 : ℝ) * g r + r * deriv g r) * hw₁

/-- An exact regular radial sine wave for order one half, at arbitrary real wavenumber. -/
theorem ab_radial_half_order (k : ℝ) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic (1 / 2) (fun x => x ^ (-(1 / 2) : ℝ) * Real.sin (k * x)) r =
      (k ^ 2 * r ^ 2) * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) := by
  have h₁ (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (k * y))
      (Real.cos (k * x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).sin
  have hDeriv : deriv (fun y : ℝ => Real.sin (k * y)) = fun x => Real.cos (k * x) * k :=
    funext fun x => (h₁ x).deriv
  have h₂ (x : ℝ) : HasDerivAt (fun y : ℝ => Real.cos (k * y) * k)
      (-Real.sin (k * x) * k * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).cos.mul_const k
  rw [ab_radial_liouville (1 / 2) _ (fun x => (h₁ x).differentiableAt)
    (by rw [hDeriv]; exact fun x => (h₂ x).differentiableAt) hr]
  rw [hDeriv, (h₂ r).deriv]
  ring

/-- At half a flux quantum both lowest angular channels have the regular sine radial wave. -/
theorem ab_half_flux_polar_mode (m : ℤ) (hm : m = 0 ∨ m = 1)
    (k : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    abPolarKinetic (1 / 2)
      (fun x t => ((x ^ (-(1 / 2) : ℝ) * Real.sin (k * x) : ℝ) : ℂ) * abRingMode m t) r θ =
      ((k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) : ℝ) : ℂ) *
        abRingMode m θ := by
  let f (x : ℝ) := x ^ (-(1 / 2) : ℝ) * Real.sin (k * x)
  have hFirst (x : ℝ) (hx : 0 < x) :
      HasDerivAt f
        ((-(1 / 2 : ℝ) * x ^ (-(3 / 2) : ℝ)) * Real.sin (k * x) +
          x ^ (-(1 / 2) : ℝ) * (Real.cos (k * x) * k)) x := by
    have hPower := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx.ne')
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at hPower
    have hSin : HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).sin
    exact hPower.mul hSin
  have hNear : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ f x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hFirst x hx).differentiableAt
  let f' (x : ℝ) :=
    (-(1 / 2 : ℝ) * x ^ (-(3 / 2) : ℝ)) * Real.sin (k * x) +
      x ^ (-(1 / 2) : ℝ) * (Real.cos (k * x) * k)
  have hEq : deriv f =ᶠ[𝓝 r] f' := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hFirst x hx).deriv
  have hPower (p : ℝ) : DifferentiableAt ℝ (fun x : ℝ => x ^ p) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt
  have hSin : DifferentiableAt ℝ (fun x : ℝ => Real.sin (k * x)) r := by fun_prop
  have hCos : DifferentiableAt ℝ (fun x : ℝ => Real.cos (k * x) * k) r := by fun_prop
  have hSmooth : DifferentiableAt ℝ f' r :=
    (((hPower _).const_mul _).mul hSin).add ((hPower _).mul hCos)
  have hOrder : ((m : ℝ) - 1 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rcases hm with rfl | rfl <;> norm_num
  change abPolarKinetic (1 / 2) (fun x t => (f x : ℂ) * abRingMode m t) r θ = _
  rw [ab_polar_separation _ _ _ _ _ hNear (hSmooth.congr_of_eventuallyEq hEq), hOrder]
  change ((abRadialKinetic (1 / 2) f r : ℝ) : ℂ) * abRingMode m θ = _
  rw [ab_radial_half_order k hr]

/-- A uniform square-root bound identifies the regular branch at the puncture. -/
theorem ab_radial_half_order_origin_bound (k : ℝ) {r : ℝ} (hr : 0 < r) :
    |r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)| ≤ |k| * r ^ (1 / 2 : ℝ) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r ^ (-(1 / 2) : ℝ) * |k * r| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.rpow_nonneg hr.le _)
    _ = |k| * (r ^ (-(1 / 2) : ℝ) * r) := by rw [abs_mul, abs_of_pos hr]; ring
    _ = _ := by
      congr 1
      calc
        r ^ (-(1 / 2) : ℝ) * r = r ^ (-(1 / 2) : ℝ) * r ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = r ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hr]
          congr 1
          norm_num

end Coelestis.AdvancedQuantum
