import Coelestis.DefectsDiffusion.Darken
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boltzmann similarity and the Boltzmann–Matano analysis (DD-02)

A diffusion couple: two pieces of an alloy with different compositions are joined at `x = 0` at
time `t = 0` and annealed. Along the diffusion direction the concentration `c(t, x)` obeys Fick's
second law with a concentration-dependent diffusion coefficient,
`∂c/∂t = ∂/∂x (D(c) ∂c/∂x)`, written here as `∂c/∂t = −∂J/∂x` with the Fick flux
`J = −D(c) ∂c/∂x` (DD-07 `intrinsicFlux`, evaluated with the position-dependent coefficient
`x ↦ D(c(t, x))`).

**Boltzmann similarity.** Look for solutions that depend on `x` and `t` only through
`η = x/√t`: `c(t, x) = f(x/√t)` (`similarityProfile f t x`). By the chain rule
`∂c/∂t = −(η/2) f′(η)/t` and `∂/∂x (D(c) ∂c/∂x) = (D(f) f′)′(η)/t`, so the partial differential
equation for `t > 0` is equivalent to the ordinary differential equation
`−(η/2) f′(η) = (D(f) f′)′(η)` (DD-02.1 `boltzmann_similarity_iff`).

**Boltzmann–Matano.** Integrate the ordinary differential equation from `−∞` to `η*`. If the flux
`D(f) f′` vanishes far into the left-hand end member (`η → −∞`) and `η f′` is integrable there,
then `D(f(η*)) f′(η*) = −½ ∫_{−∞}^{η*} η f′(η) dη` (DD-02.2 `matano_flux_eq`). In laboratory
variables at one annealing time `t > 0` this is the formula used to read `D(c)` off a measured
profile, `J(t, x*) = −D(c) ∂c/∂x |_{x*} = (1/(2t)) ∫_{−∞}^{x*} x ∂c/∂x dx`
(DD-02.3 `boltzmann_matano`); dividing by `−∂c/∂x` gives
`D(c*) = −(1/(2t)) (dx/dc)|_{c*} ∫_{c_L}^{c*} x dc` for a monotone profile.
If the flux also vanishes for `η → +∞` and `η f′` is integrable on the whole line, then
`∫_{−∞}^{∞} η f′(η) dη = 0` (DD-02.4 `matano_plane`): the origin `x = 0` of the similarity
variable is the Matano plane, defined by `∫_{c_L}^{c_R} x dc = 0`.

Assumptions (all explicit hypotheses): `f` differentiable; the similarity flux
`η ↦ D(f(η)) f′(η)` differentiable; for the Matano results, the flux tends to `0` at the
relevant end(s) and `η f′` (or `x ∂c/∂x`) is integrable on the half-line or line. `D` is any real
function of the concentration; no sign or continuity condition on `D` is needed. The end
concentrations `c_L`, `c_R` (limits of `f` at `∓∞`) enter only through the vanishing of the flux.

Not covered: existence or uniqueness of similarity solutions for a given `D(c)` and given end
concentrations; that the initial step profile forces the similarity form; the change of variables
from `∫ η f′(η) dη` to `∫ x dc` (which needs `f` monotone and is stated only in words); the
equal-area form of the Matano plane `∫_{−∞}^{x_M} (c − c_L) dx = ∫_{x_M}^{∞} (c_R − c) dx`;
volume changes and the Sauer–Freise / den Broeder variants; Kirkendall marker motion (DD-07);
more than one dimension and more than two components.

Proof sketch: chain rule for `f(x/√t)` in `x` and in `t`; the flux of the profile at time `t`
is `F(x/√t)/√t` with `F = D(f) f′`, so its `x`-derivative is `F′(x/√t)/t`. For the converse take
`t = 1`, `x = η`. The Matano formulas are the improper fundamental theorem of calculus
(Mathlib `integral_Iic_of_hasDerivAt_of_tendsto'`, `integral_of_hasDerivAt_of_tendsto`) applied
to `F` with `F′ = −(η/2) f′`, and in laboratory variables to the profile flux.

Catalogue id: DD-02 (depends on CE-06, Fick's laws; reuses DD-07 `intrinsicFlux`).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Filter Topology MeasureTheory Set

/-- Boltzmann similarity profile `c(t, x) = f(x/√t)` built from a profile `f` of the similarity
variable `η = x/√t` (meaningful for `t > 0`). -/
noncomputable def similarityProfile (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (x / Real.sqrt t)

private lemma hasDerivAt_similarityProfile_x {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    HasDerivAt (similarityProfile f t) (deriv f (x / Real.sqrt t) / Real.sqrt t) x := by
  have h := (hf (x / Real.sqrt t)).hasDerivAt.comp x ((hasDerivAt_id x).div_const (Real.sqrt t))
  convert h using 1
  · funext y; rfl
  · ring

private lemma deriv_similarityProfile_x {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (similarityProfile f t) = fun x => deriv f (x / Real.sqrt t) / Real.sqrt t :=
  funext fun x => (hasDerivAt_similarityProfile_x hf t x).deriv

private lemma hasDerivAt_similarityProfile_t {f : ℝ → ℝ} (hf : Differentiable ℝ f) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s => similarityProfile f s x)
      (-(x / Real.sqrt t / 2) * deriv f (x / Real.sqrt t) / t) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hq : HasDerivAt (fun s => x / Real.sqrt s)
      ((0 * Real.sqrt t - x * (1 / (2 * Real.sqrt t))) / Real.sqrt t ^ 2) t :=
    (hasDerivAt_const t x).div (Real.hasDerivAt_sqrt ht.ne') hs.ne'
  have h := (hf (x / Real.sqrt t)).hasDerivAt.comp t hq
  convert h using 1
  · funext s; rfl
  · rw [Real.sq_sqrt ht.le]
    field_simp
    ring

/-- the flux `D(c) ∂ₓc` of the profile at time t, as a rescaled flux of f -/
private lemma flux_similarityProfile {D f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    (fun y => D (similarityProfile f t y) * deriv (similarityProfile f t) y) =
      fun y => D (f (y / Real.sqrt t)) * deriv f (y / Real.sqrt t) / Real.sqrt t := by
  funext y
  rw [deriv_similarityProfile_x hf, similarityProfile]
  ring

private lemma hasDerivAt_flux_similarityProfile {D f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η)) (t x : ℝ) :
    HasDerivAt (fun y => D (similarityProfile f t y) * deriv (similarityProfile f t) y)
      (deriv (fun η => D (f η) * deriv f η) (x / Real.sqrt t) / Real.sqrt t / Real.sqrt t) x := by
  rw [flux_similarityProfile hf]
  have h := ((hF (x / Real.sqrt t)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const (Real.sqrt t))).div_const (Real.sqrt t)
  convert h using 1
  · funext y; simp only [Function.comp_def, id]
  · ring

/-- DD-02.1 (Boltzmann similarity). For differentiable `f` with differentiable similarity flux
`η ↦ D(f(η)) f′(η)`, the profile `c(t, x) = f(x/√t)` satisfies the nonlinear diffusion equation
`∂c/∂t = −∂J/∂x`, `J = −D(c) ∂c/∂x`, at every `t > 0` and every `x` if and only if `f` satisfies
the Boltzmann ordinary differential equation `−(η/2) f′(η) = (D(f) f′)′(η)` for every `η`. -/
theorem boltzmann_similarity_iff {D f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η)) :
    (∀ t > 0, ∀ x, deriv (fun s => similarityProfile f s x) t =
        -deriv (intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t)) x) ↔
      ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η := by
  have key : ∀ t > 0, ∀ x, (deriv (fun s => similarityProfile f s x) t =
        -deriv (intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t)) x ↔
      -(x / Real.sqrt t / 2) * deriv f (x / Real.sqrt t) =
        deriv (fun ζ => D (f ζ) * deriv f ζ) (x / Real.sqrt t)) := by
    intro t ht x
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hJ : intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t) =
        -fun y => D (similarityProfile f t y) * deriv (similarityProfile f t) y := by
      funext y; simp [intrinsicFlux]
    rw [(hasDerivAt_similarityProfile_t hf ht x).deriv, hJ, deriv.neg, neg_neg,
      (hasDerivAt_flux_similarityProfile hf hF t x).deriv]
    have e : ∀ a : ℝ, a / Real.sqrt t / Real.sqrt t = a / t := fun a => by
      rw [div_div, Real.mul_self_sqrt ht.le]
    rw [e, div_left_inj₀ ht.ne']
  constructor
  · intro h η
    have := (key 1 one_pos η).mp (h 1 one_pos η)
    simpa using this
  · intro h t ht x
    exact (key t ht x).mpr (h _)

/-- DD-02.2 (Boltzmann–Matano, similarity variable). If `f` solves the Boltzmann equation, its
flux `D(f) f′` tends to `0` as `η → −∞` and `η f′(η)` is integrable on `(−∞, η*]`, then
`D(f(η*)) f′(η*) = −½ ∫_{−∞}^{η*} η f′(η) dη`. -/
theorem matano_flux_eq {D f : ℝ → ℝ}
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hlim : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0)) (ηs : ℝ)
    (hint : IntegrableOn (fun η => η * deriv f η) (Iic ηs)) :
    D (f ηs) * deriv f ηs = -(1 / 2) * ∫ η in Iic ηs, η * deriv f η := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (f := fun η => D (f η) * deriv f η)
    (f' := fun η => -(1 / 2) * (η * deriv f η)) (a := ηs)
    (fun x _ => by
      convert (hF x).hasDerivAt using 1
      rw [← hode x]; ring)
    (hint.const_mul _) hlim
  rw [integral_const_mul] at h
  simp only [sub_zero] at h
  exact h.symm

/-- DD-02.3 (Boltzmann–Matano, laboratory variables). Under the hypotheses of DD-02.2, at an
annealing time `t > 0` the Fick flux of the profile `c(t, x) = f(x/√t)` at `x*` is
`J(t, x*) = −D(c) ∂c/∂x = (1/(2t)) ∫_{−∞}^{x*} x ∂c/∂x dx`, provided `x ∂c/∂x` is integrable on
`(−∞, x*]`. -/
theorem boltzmann_matano {D f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hlim : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0)) {t : ℝ} (ht : 0 < t) (xs : ℝ)
    (hint : IntegrableOn (fun x => x * deriv (similarityProfile f t) x) (Iic xs)) :
    intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t) xs =
      1 / (2 * t) * ∫ x in Iic xs, x * deriv (similarityProfile f t) x := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set G := fun y => D (similarityProfile f t y) * deriv (similarityProfile f t) y with hG
  have hGlim : Tendsto G atBot (𝓝 0) := by
    rw [hG, flux_similarityProfile hf]
    have := (hlim.comp (tendsto_id.atBot_div_const hs)).div_const (Real.sqrt t)
    simpa [Function.comp_def] using this
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (f := G)
    (f' := fun x => -(1 / (2 * t)) * (x * deriv (similarityProfile f t) x)) (a := xs)
    (fun x _ => by
      convert hasDerivAt_flux_similarityProfile hf hF t x using 1
      rw [← hode, deriv_similarityProfile_x hf]
      field_simp
      rw [Real.sq_sqrt ht.le]
      ring)
    (hint.const_mul _) hGlim
  rw [integral_const_mul] at h
  simp only [sub_zero] at h
  have hJ : intrinsicFlux (fun y => D (similarityProfile f t y)) (similarityProfile f t) xs =
      -G xs := by simp [intrinsicFlux, hG]
  rw [hJ, ← h]
  ring

/-- DD-02.4 (Matano plane). If `f` solves the Boltzmann equation, its flux `D(f) f′` tends to `0`
at both ends and `η f′(η)` is integrable on the whole line, then `∫ η f′(η) dη = 0`: the origin of
the similarity variable is the Matano plane. -/
theorem matano_plane {D f : ℝ → ℝ}
    (hF : Differentiable ℝ (fun η => D (f η) * deriv f η))
    (hode : ∀ η, -(η / 2) * deriv f η = deriv (fun ζ => D (f ζ) * deriv f ζ) η)
    (hbot : Tendsto (fun η => D (f η) * deriv f η) atBot (𝓝 0))
    (htop : Tendsto (fun η => D (f η) * deriv f η) atTop (𝓝 0))
    (hint : Integrable (fun η => η * deriv f η)) :
    ∫ η, η * deriv f η = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto (f := fun η => D (f η) * deriv f η)
    (f' := fun η => -(1 / 2) * (η * deriv f η))
    (fun x => by
      convert (hF x).hasDerivAt using 1
      rw [← hode x]; ring)
    (hint.const_mul _) hbot htop
  rw [integral_const_mul, sub_zero] at h
  linarith

end Coelestis.DefectsDiffusion
