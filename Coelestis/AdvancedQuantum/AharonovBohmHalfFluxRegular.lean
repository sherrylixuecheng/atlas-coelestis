import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRadial
import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering

/-!
# QA-11 · Half-flux Aharonov–Bohm channels: the regular radial solution and its phase

At normalized flux `α = 1/2` the angular channels `m = 0` and `m = 1` both have cylindrical order
`|m − α| = 1/2` (QA-58), and their radial equation
`−r² f'' − r f' + (1/2)² f = k² r² f` on the punctured half-line `r > 0` is solved in closed form.

* **Regular solution, unique up to scale.** Every twice differentiable solution on `r > 0` that is
  bounded on `(0, 1]` is a real multiple of `r^{−1/2} sin(kr)` (for `k ≠ 0`). The proof conjugates
  by `√r`, which turns the equation into `g'' = −k² g`; a conserved energy `g'² + k² g²` gives
  `g = a sin(kr) + b cos(kr)`, and boundedness at the puncture forces `b = 0`. So the regularity
  condition at the flux line selects the profile used in QA-58 and nothing else.
* **Outgoing/incoming ratio.** Writing `√r f(r) = c (e^{−ikr} + R e^{ikr})`, the ratio is exactly
  `R = −1 = e^{−iπ(ν + 1/2)}` at `ν = 1/2`, the Hankel phase of the standing wave
  `cos(kr − νπ/2 − π/4)` (`abHankelRatio`).
* **Partial-wave character.** The character `exp(iπ(|m| − |m − α|))` used in
  `AharonovBohmAbelScattering` is, for every flux and channel, the quotient of the Hankel ratios
  of orders `|m − α|` and `|m|`. At half flux and `m ∈ {0, 1}` the numerator is the ratio
  computed above from the regular solution itself.

Not covered: the free reference channels (Bessel functions `J_{|m|}` and their large-`r`
asymptotics, absent from Mathlib), so the denominator `abHankelRatio |m|` stays the standard
Hankel phase; the other half-flux channels (`ν = 3/2, 5/2, …`); general flux, where the AB
channel needs Bessel asymptotics of non-half-integer order; the operator domain and the
assembled planar scattering amplitude.

Catalogue: QA-11 (planar partial-wave results); builds on QA-58 and the QA-11 Abel module.
-/

set_option autoImplicit false

open Filter Set Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Outgoing-to-incoming amplitude ratio of the standing wave `cos(kr − νπ/2 − π/4)`:
`cos(x − φ) = (e^{−iφ} e^{ix} + e^{iφ} e^{−ix}) / 2`, so the ratio is `e^{−2iφ}` with
`φ = νπ/2 + π/4`. This is the Hankel phase of a cylindrical wave of order `ν`. -/
noncomputable def abHankelRatio (ν : ℝ) : ℂ :=
  Complex.exp (-(((Real.pi * (ν + 1 / 2)) : ℝ) : ℂ) * I)

/-- The Aharonov–Bohm partial-wave character is the quotient of the Hankel ratios of the
flux-shifted order `|m − α|` and the free order `|m|`. -/
theorem abPlanarCharacter_eq_hankelRatio (α : ℝ) (m : ℤ) :
    abPlanarCharacter α m = abHankelRatio |(m : ℝ) - α| / abHankelRatio |(m : ℝ)| := by
  unfold abPlanarCharacter abHankelRatio
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- **Regular half-order radial solutions.** For `k ≠ 0`, every solution of the half-order radial
equation on `r > 0` that is twice differentiable there and bounded on `(0, 1]` is a real multiple
of `r^{−1/2} sin(kr)`. -/
theorem ab_half_flux_regular_unique (k : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic (1 / 2) f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) := by
  -- Liouville conjugation `g = √r f` and its derivative `g1`.
  set g : ℝ → ℝ := fun r => Real.sqrt r * f r with hg
  set g1 : ℝ → ℝ := fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r with hg1
  have hgD : ∀ r, 0 < r → HasDerivAt g (g1 r) r := by
    intro r hr
    exact (Real.hasDerivAt_sqrt hr.ne').mul (hDiff r hr).hasDerivAt
  have hg1D : ∀ r, 0 < r → HasDerivAt g1 (-k ^ 2 * g r) r := by
    intro r hr
    have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hs := Real.hasDerivAt_sqrt hr.ne'
    have h2 : HasDerivAt (fun x => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt r))) r :=
      hs.const_mul 2
    have hinv := h2.inv (by positivity)
    have hd := (hinv.mul (hDiff r hr).hasDerivAt).add (hs.mul (hDiff2 r hr).hasDerivAt)
    have hfun : ((fun x => 2 * Real.sqrt x)⁻¹ * f + (fun x => Real.sqrt x) * deriv f) = g1 := by
      funext x; simp [hg1, one_div]
    rw [hfun] at hd
    convert hd using 1
    -- Substitute the radial equation, written in `q = √r`.
    set q := Real.sqrt r with hqdef
    have hr2 : r = q ^ 2 := (Real.sq_sqrt hr.le).symm
    have hE := hRadial r hr
    unfold abRadialKinetic at hE
    have h4 : q ^ 4 = r ^ 2 := by rw [hr2]; ring
    have h2' : q ^ 2 = r := hr2.symm
    have key : deriv (deriv f) r =
        (f r / 4 - q ^ 2 * deriv f r - k ^ 2 * q ^ 4 * f r) / q ^ 4 := by
      rw [eq_div_iff (by positivity)]
      linear_combination -hE + (deriv (deriv f) r + k ^ 2 * f r) * h4 + deriv f r * h2'
    simp only [hg, Pi.inv_apply]
    rw [key]
    field_simp
    ring
  -- A conserved energy for `h = g − (a sin + b cos)`.
  set G := g1 1 / k with hGdef
  set a := g 1 * Real.sin k + G * Real.cos k with ha
  set b := g 1 * Real.cos k - G * Real.sin k with hb
  set h : ℝ → ℝ := fun r => g r - (a * Real.sin (k * r) + b * Real.cos (k * r)) with hh
  set h1 : ℝ → ℝ := fun r => g1 r - (a * (Real.cos (k * r) * k) - b * (Real.sin (k * r) * k))
    with hh1
  have hhD : ∀ r, 0 < r → HasDerivAt h (h1 r) r := by
    intro r hr
    have hlin : HasDerivAt (fun y : ℝ => k * y) (k * 1) r := (hasDerivAt_id' r).const_mul k
    exact ((hgD r hr).sub ((hlin.sin.const_mul a).add (hlin.cos.const_mul b))).congr_deriv
      (by simp only [hh1]; ring)
  have hh1D : ∀ r, 0 < r → HasDerivAt h1 (-k ^ 2 * h r) r := by
    intro r hr
    have hlin : HasDerivAt (fun y : ℝ => k * y) (k * 1) r := (hasDerivAt_id' r).const_mul k
    exact ((hg1D r hr).sub (((hlin.cos.mul_const k).const_mul a).sub
      ((hlin.sin.mul_const k).const_mul b))).congr_deriv (by simp only [hh]; ring)
  set E : ℝ → ℝ := fun r => h1 r ^ 2 + k ^ 2 * h r ^ 2 with hE
  have hED : ∀ r, 0 < r → HasDerivAt E 0 r := by
    intro r hr
    exact (((hh1D r hr).pow 2).add (((hhD r hr).pow 2).const_mul (k ^ 2))).congr_deriv
      (by push_cast; ring)
  have hE1 : E 1 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq k
    have hGk : g1 1 = k * G := by rw [hGdef]; field_simp
    have hh1' : h 1 = 0 := by
      simp only [hh, ha, hb, mul_one]
      linear_combination (-g 1) * hsc
    have hh11 : h1 1 = 0 := by
      simp only [hh1, ha, hb, mul_one]
      rw [hGk]
      linear_combination (-(k * G)) * hsc
    simp only [hE, hh1', hh11]
    ring
  have hEconst : ∀ r, 0 < r → E r = 0 := by
    intro r hr
    have hdiff : DifferentiableOn ℝ E (Ioi 0) := fun x hx =>
      (hED x (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    have hder : (Ioi (0 : ℝ)).EqOn (deriv E) 0 := fun x hx => by
      simpa using (hED x (mem_Ioi.mp hx)).deriv
    have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hder
      (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos)
    rw [this, hE1]
  have hgEq : ∀ r, 0 < r → g r = a * Real.sin (k * r) + b * Real.cos (k * r) := by
    intro r hr
    have h0 := hEconst r hr
    simp only [hE] at h0
    have hk2 : 0 < k ^ 2 := by positivity
    have : h r ^ 2 = 0 := by nlinarith [sq_nonneg (h1 r), sq_nonneg (h r)]
    have : h r = 0 := sq_eq_zero_iff.mp this
    simp only [hh] at this
    linarith
  -- Boundedness at the puncture forces `b = 0`.
  obtain ⟨C, hC⟩ := hBdd
  set φ : ℝ → ℝ := fun r => a * Real.sin (k * r) + b * Real.cos (k * r) with hφ
  have hφcont : Continuous φ := by
    simp only [hφ]; fun_prop
  have hlimb : Tendsto φ (𝓝[>] 0) (𝓝 b) := by
    have := (hφcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hφ] using this
  have hlim0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => C * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun r : ℝ => C * Real.sqrt r) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine squeeze_zero_norm' ?_ hsq
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [hev, self_mem_nhdsWithin] with r hr1 hr0
    have hr0' : 0 < r := hr0
    rw [Real.norm_eq_abs, show φ r = g r from (hgEq r hr0').symm]
    simp only [hg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC r hr0' hr1.le) (Real.sqrt_nonneg r)
  have hb0 : b = 0 := tendsto_nhds_unique hlimb hlim0
  refine ⟨a, fun r hr => ?_⟩
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hgr := hgEq r hr
  rw [hb0, zero_mul, add_zero] at hgr
  simp only [hg] at hgr
  have hpow : r ^ (-(1 / 2) : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp
  linarith

/-- **Half-flux channel phase.** In the channels `m = 0, 1` at flux `1/2`, every regular radial
solution has the form `√r f(r) = c (e^{−ikr} + R e^{ikr})` with outgoing/incoming ratio `R` equal
to the Hankel ratio of the flux-shifted order `|m − 1/2| = 1/2`, and the partial-wave character
of `AharonovBohmAbelScattering` is that ratio divided by the free Hankel ratio of order `|m|`. -/
theorem ab_half_flux_channel_out_in (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℝ) (hk : k ≠ 0)
    (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - 1 / 2| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    (∃ c : ℂ, ∀ r, 0 < r →
      ((Real.sqrt r * f r : ℝ) : ℂ) =
        c * (Complex.exp (-((k * r : ℝ) : ℂ) * I) +
          abHankelRatio |(m : ℝ) - 1 / 2| * Complex.exp (((k * r : ℝ) : ℂ) * I))) ∧
    abPlanarCharacter (1 / 2) m = abHankelRatio |(m : ℝ) - 1 / 2| / abHankelRatio |(m : ℝ)| := by
  have hν : |(m : ℝ) - 1 / 2| = 1 / 2 := by
    rcases hm with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  refine ⟨?_, abPlanarCharacter_eq_hankelRatio _ _⟩
  rw [hν] at hRadial ⊢
  obtain ⟨a, ha⟩ := ab_half_flux_regular_unique k hk f hDiff hDiff2 hRadial hBdd
  have hR : abHankelRatio (1 / 2) = -1 := by
    unfold abHankelRatio
    rw [show (((Real.pi * (1 / 2 + 1 / 2)) : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨(a : ℂ) * I / 2, fun r hr => ?_⟩
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpow : r ^ (-(1 / 2) : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
  have hsf : Real.sqrt r * f r = a * Real.sin (k * r) := by
    rw [ha r hr, hpow]
    field_simp
  rw [hsf, hR]
  push_cast
  rw [Complex.sin]
  ring_nf

end Coelestis.AdvancedQuantum
