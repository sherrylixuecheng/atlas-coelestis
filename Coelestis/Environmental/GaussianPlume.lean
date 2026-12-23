import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Gaussian plume from a continuous elevated point source over reflecting ground

A continuous point source of strength `Q` (mass per time) sits at height `H` above flat ground,
in a steady wind of constant speed `u` along `x`. Turbulent mixing across the wind is modelled by
constant eddy diffusivities `K_y` (crosswind) and `K_z` (vertical); along-wind diffusion is
neglected against advection (slender-plume approximation). The steady concentration then obeys
`u ∂c/∂x = K_y ∂²c/∂y² + K_z ∂²c/∂z²` for `x > 0`, the ground `z = 0` is perfectly reflecting
(`∂c/∂z = 0` there), and the mass flux through every cross-wind half-plane above ground equals `Q`.

The Gaussian plume with an image source at `z = −H` is
`c(x, y, z) = Q / (4π x √(K_y K_z)) · exp(−u y² / (4 K_y x))
    · [exp(−u (z − H)² / (4 K_z x)) + exp(−u (z + H)² / (4 K_z x))]`,
i.e. the textbook form `Q / (2π u σ_y σ_z) · e^{−y²/2σ_y²} (e^{−(z−H)²/2σ_z²} + e^{−(z+H)²/2σ_z²})`
with `σ_y² = 2 K_y x / u`, `σ_z² = 2 K_z x / u`. In this file it is assembled from
`plumePrefactor` (`Q / (4π x √(K_y K_z))`), `gaussFactor u K b x w = exp(−u (w − b)² / (4 K x))`
and `verticalFactor` (the source and image factors).

Setting and assumptions, as explicit hypotheses: `x > 0` (downwind), `K_y, K_z > 0`; for the mass
flux also `u > 0`. The PDE and the reflection condition hold for every `u` and `H`.

Results:
* `plume_advectionDiffusion`: `u ∂ₓc = K_y ∂²_y c + K_z ∂²_z c` at every point with `x > 0`.
* `plume_groundReflection`: `∂_z c(x, y, 0) = 0` (zero flux through the ground).
* `plume_massFlux`: `∫_ℝ ∫_{z > 0} u c(x, y, z) dz dy = Q` for every `x > 0`.

Version: constant wind and constant eddy diffusivities (so `σ² ∝ x`), perfectly reflecting
ground via one image source, along-wind diffusion neglected.

Proof sketch. Each one-dimensional factor `x^{-1/2} exp(−u w²/(4Kx))` solves
`u ∂ₓ = K ∂²_w`; the product of the two factors and the prefactor `1/x` combine by the product
rule, which reduces the PDE to a rational identity in the exponential factors. The reflection
condition follows from the symmetry of the source and image factors at `z = 0`. For the mass flux,
the image half-line integral is reflected (`z ↦ −z`) onto `(−∞, 0]`, so the vertical integral is a
full Gaussian integral, and the two Gaussian integrals `√(4πKx/u)` cancel the prefactor.

Not covered: empirical (Pasquill–Gifford) dispersion curves `σ(x)`, plume rise, along-wind
diffusion, ground deposition or absorption, inversion lids (multiple images), time-dependent
releases, uniqueness of the solution and the behaviour as `x → 0⁺`.

Sources (pending verification): Sutton, *Micrometeorology* (1953); Pasquill, *Meteorol. Mag.* 90,
33 (1961); Seinfeld & Pandis, *Atmospheric Chemistry and Physics*, ch. 18 (Gaussian plume
equation and its derivation from the advection–diffusion equation).

Catalogue id: EG-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open Real Set MeasureTheory

/-- One Gaussian factor of the plume, `exp(−u (w − b)² / (4 K x))`. -/
noncomputable def gaussFactor (u K b x w : ℝ) : ℝ :=
  Real.exp (-(u * (w - b) ^ 2 / (4 * K * x)))

/-- The plume prefactor `Q / (4π x √(K_y K_z))`. -/
noncomputable def plumePrefactor (Q Ky Kz x : ℝ) : ℝ :=
  Q / (4 * π * x * √(Ky * Kz))

/-- Vertical factor: source at height `H` plus its image at `−H`. -/
noncomputable def verticalFactor (u Kz H x z : ℝ) : ℝ :=
  gaussFactor u Kz H x z + gaussFactor u Kz (-H) x z

/-- The Gaussian plume concentration `c(x, y, z)` with ground reflection. -/
noncomputable def plumeConcentration (Q u Ky Kz H x y z : ℝ) : ℝ :=
  plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y * verticalFactor u Kz H x z

private lemma hasDerivAt_gaussFactor_w (u K b x w : ℝ) :
    HasDerivAt (fun w => gaussFactor u K b x w)
      (gaussFactor u K b x w * (-(u * (w - b) / (2 * K * x)))) w := by
  have h1 : HasDerivAt (fun v : ℝ => (v - b) ^ 2) (2 * (w - b)) w := by
    refine (((hasDerivAt_id' (x := w)).sub_const b).fun_pow 2).congr_deriv ?_
    norm_num
  refine (((h1.const_mul u).div_const (4 * K * x)).fun_neg.exp).congr_deriv ?_
  unfold gaussFactor
  ring

private lemma hasDerivAt_gaussFactor_x (u K b w : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => gaussFactor u K b x w)
      (gaussFactor u K b x w * (u * (w - b) ^ 2 / (4 * K * x ^ 2))) x := by
  have hfun : (fun x' => gaussFactor u K b x' w) =
      fun x' => Real.exp (-(u * (w - b) ^ 2 / (4 * K) * x'⁻¹)) := by
    funext x'
    unfold gaussFactor
    congr 1
    ring
  rw [hfun]
  refine (((hasDerivAt_inv hx).const_mul (u * (w - b) ^ 2 / (4 * K))).fun_neg.exp).congr_deriv ?_
  have e : u * (w - b) ^ 2 / (4 * K * x) = u * (w - b) ^ 2 / (4 * K) * x⁻¹ := by ring
  unfold gaussFactor
  rw [e]
  ring

private lemma hasDerivAt_gaussFactor_ww (u K b x w : ℝ) :
    HasDerivAt (fun w => gaussFactor u K b x w * (-(u * (w - b) / (2 * K * x))))
      (gaussFactor u K b x w * ((u * (w - b) / (2 * K * x)) ^ 2 - u / (2 * K * x))) w := by
  have hlin : HasDerivAt (fun v : ℝ => -(u * (v - b) / (2 * K * x))) (-(u * 1 / (2 * K * x))) w :=
    ((((hasDerivAt_id' (x := w)).sub_const b).const_mul u).div_const (2 * K * x)).fun_neg
  refine ((hasDerivAt_gaussFactor_w u K b x w).fun_mul hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_plumePrefactor (Q Ky Kz : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => plumePrefactor Q Ky Kz x) (-(plumePrefactor Q Ky Kz x / x)) x := by
  have hfun : (fun x' => plumePrefactor Q Ky Kz x') =
      fun x' => Q / (4 * π * √(Ky * Kz)) * x'⁻¹ := by
    funext x'
    unfold plumePrefactor
    ring
  rw [hfun]
  refine ((hasDerivAt_inv hx).const_mul (Q / (4 * π * √(Ky * Kz)))).congr_deriv ?_
  unfold plumePrefactor
  ring

/-- **Advection–diffusion equation.** For `x > 0` and positive eddy diffusivities the Gaussian
plume satisfies `u ∂c/∂x = K_y ∂²c/∂y² + K_z ∂²c/∂z²`. -/
theorem plume_advectionDiffusion (Q u Ky Kz H : ℝ) (hKy : 0 < Ky) (hKz : 0 < Kz) {x : ℝ}
    (hx : 0 < x) (y z : ℝ) :
    u * deriv (fun x' => plumeConcentration Q u Ky Kz H x' y z) x =
      Ky * deriv (fun y' => deriv (fun y'' => plumeConcentration Q u Ky Kz H x y'' z) y') y +
        Kz * deriv (fun z' => deriv (fun z'' => plumeConcentration Q u Ky Kz H x y z'') z') z := by
  have hx0 : x ≠ 0 := hx.ne'
  have hKy0 : Ky ≠ 0 := hKy.ne'
  have hKz0 : Kz ≠ 0 := hKz.ne'
  -- crosswind derivatives
  have hy1 : ∀ y', HasDerivAt (fun y'' => plumeConcentration Q u Ky Kz H x y'' z)
      (plumePrefactor Q Ky Kz x * (gaussFactor u Ky 0 x y' * (-(u * (y' - 0) / (2 * Ky * x)))) *
        verticalFactor u Kz H x z) y' := fun y' =>
    ((hasDerivAt_gaussFactor_w u Ky 0 x y').const_mul (plumePrefactor Q Ky Kz x)).mul_const
      (verticalFactor u Kz H x z)
  have hdy : deriv (fun y'' => plumeConcentration Q u Ky Kz H x y'' z) =
      fun y' => plumePrefactor Q Ky Kz x *
        (gaussFactor u Ky 0 x y' * (-(u * (y' - 0) / (2 * Ky * x)))) *
          verticalFactor u Kz H x z :=
    funext fun y' => (hy1 y').deriv
  have hyy : HasDerivAt (fun y' => plumePrefactor Q Ky Kz x *
        (gaussFactor u Ky 0 x y' * (-(u * (y' - 0) / (2 * Ky * x)))) *
          verticalFactor u Kz H x z)
      (plumePrefactor Q Ky Kz x *
        (gaussFactor u Ky 0 x y * ((u * (y - 0) / (2 * Ky * x)) ^ 2 - u / (2 * Ky * x))) *
          verticalFactor u Kz H x z) y :=
    ((hasDerivAt_gaussFactor_ww u Ky 0 x y).const_mul (plumePrefactor Q Ky Kz x)).mul_const
      (verticalFactor u Kz H x z)
  -- vertical derivatives
  have hz1 : ∀ z', HasDerivAt (fun z'' => plumeConcentration Q u Ky Kz H x y z'')
      (plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
        (gaussFactor u Kz H x z' * (-(u * (z' - H) / (2 * Kz * x))) +
          gaussFactor u Kz (-H) x z' * (-(u * (z' - -H) / (2 * Kz * x))))) z' := fun z' =>
    ((hasDerivAt_gaussFactor_w u Kz H x z').fun_add
      (hasDerivAt_gaussFactor_w u Kz (-H) x z')).const_mul
        (plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y)
  have hdz : deriv (fun z'' => plumeConcentration Q u Ky Kz H x y z'') =
      fun z' => plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
        (gaussFactor u Kz H x z' * (-(u * (z' - H) / (2 * Kz * x))) +
          gaussFactor u Kz (-H) x z' * (-(u * (z' - -H) / (2 * Kz * x)))) :=
    funext fun z' => (hz1 z').deriv
  have hzz : HasDerivAt (fun z' => plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
        (gaussFactor u Kz H x z' * (-(u * (z' - H) / (2 * Kz * x))) +
          gaussFactor u Kz (-H) x z' * (-(u * (z' - -H) / (2 * Kz * x)))))
      (plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
        (gaussFactor u Kz H x z * ((u * (z - H) / (2 * Kz * x)) ^ 2 - u / (2 * Kz * x)) +
          gaussFactor u Kz (-H) x z *
            ((u * (z - -H) / (2 * Kz * x)) ^ 2 - u / (2 * Kz * x)))) z :=
    ((hasDerivAt_gaussFactor_ww u Kz H x z).fun_add
      (hasDerivAt_gaussFactor_ww u Kz (-H) x z)).const_mul
        (plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y)
  -- downwind derivative
  have hxd : HasDerivAt (fun x' => plumeConcentration Q u Ky Kz H x' y z)
      ((-(plumePrefactor Q Ky Kz x / x) * gaussFactor u Ky 0 x y +
          plumePrefactor Q Ky Kz x * (gaussFactor u Ky 0 x y * (u * (y - 0) ^ 2 / (4 * Ky * x ^ 2)))) *
            verticalFactor u Kz H x z +
        plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
          (gaussFactor u Kz H x z * (u * (z - H) ^ 2 / (4 * Kz * x ^ 2)) +
            gaussFactor u Kz (-H) x z * (u * (z - -H) ^ 2 / (4 * Kz * x ^ 2)))) x :=
    ((hasDerivAt_plumePrefactor Q Ky Kz hx0).fun_mul (hasDerivAt_gaussFactor_x u Ky 0 y hx0)).fun_mul
      ((hasDerivAt_gaussFactor_x u Kz H z hx0).fun_add (hasDerivAt_gaussFactor_x u Kz (-H) z hx0))
  rw [hxd.deriv, hdy, hyy.deriv, hdz, hzz.deriv]
  unfold verticalFactor
  field_simp <;> ring

/-- **Reflecting ground.** The vertical derivative of the plume vanishes at ground level,
`∂c/∂z (x, y, 0) = 0`: no mass crosses the ground. -/
theorem plume_groundReflection (Q u Ky Kz H x y : ℝ) :
    deriv (fun z => plumeConcentration Q u Ky Kz H x y z) 0 = 0 := by
  have h := ((hasDerivAt_gaussFactor_w u Kz H x 0).fun_add
    (hasDerivAt_gaussFactor_w u Kz (-H) x 0)).const_mul
      (plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y)
  have hsym : gaussFactor u Kz (-H) x 0 = gaussFactor u Kz H x 0 := by
    unfold gaussFactor
    congr 1
    ring
  calc deriv (fun z => plumeConcentration Q u Ky Kz H x y z) 0
      = plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y *
          (gaussFactor u Kz H x 0 * (-(u * (0 - H) / (2 * Kz * x))) +
            gaussFactor u Kz (-H) x 0 * (-(u * (0 - -H) / (2 * Kz * x)))) := h.deriv
    _ = 0 := by
        rw [hsym]
        ring

private lemma gaussFactor_eq (u K b x w : ℝ) :
    gaussFactor u K b x w = Real.exp (-(u / (4 * K * x)) * (w - b) ^ 2) := by
  unfold gaussFactor
  congr 1
  ring

private lemma integrable_gaussFactor (u K b x : ℝ) (ha : 0 < u / (4 * K * x)) :
    Integrable (fun w => gaussFactor u K b x w) := by
  have h := (integrable_exp_neg_mul_sq ha).comp_sub_right b
  convert h using 1
  funext w
  exact gaussFactor_eq u K b x w

private lemma integral_gaussFactor (u K b x : ℝ) :
    ∫ w, gaussFactor u K b x w = √(π / (u / (4 * K * x))) := by
  calc ∫ w, gaussFactor u K b x w
      = ∫ w, (fun v => Real.exp (-(u / (4 * K * x)) * v ^ 2)) (w - b) := by
        simp_rw [gaussFactor_eq]
    _ = ∫ w, (fun v => Real.exp (-(u / (4 * K * x)) * v ^ 2)) w :=
        integral_sub_right_eq_self (fun v => Real.exp (-(u / (4 * K * x)) * v ^ 2)) b
    _ = √(π / (u / (4 * K * x))) := integral_gaussian _

private lemma integral_verticalFactor_Ioi (u Kz H x : ℝ) (ha : 0 < u / (4 * Kz * x)) :
    ∫ z in Ioi 0, verticalFactor u Kz H x z = ∫ z, gaussFactor u Kz H x z := by
  have hI := integrable_gaussFactor u Kz H x ha
  have hI' := integrable_gaussFactor u Kz (-H) x ha
  have hrefl : ∫ z in Ioi (0 : ℝ), gaussFactor u Kz (-H) x z =
      ∫ z in Iic (0 : ℝ), gaussFactor u Kz H x z := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun z => gaussFactor u Kz H x z)
    rw [neg_zero] at h
    rw [← h]
    congr 1
    funext z
    show gaussFactor u Kz (-H) x z = gaussFactor u Kz H x (-z)
    unfold gaussFactor
    congr 1
    ring
  unfold verticalFactor
  rw [integral_add hI.integrableOn hI'.integrableOn, hrefl, add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn

/-- **Mass conservation.** For `u, K_y, K_z > 0` the downwind mass flux through every
cross-wind half-plane above the ground equals the source strength:
`∫_ℝ ∫_{z > 0} u c(x, y, z) dz dy = Q` for every `x > 0`. -/
theorem plume_massFlux (Q u Ky Kz H : ℝ) (hu : 0 < u) (hKy : 0 < Ky) (hKz : 0 < Kz) {x : ℝ}
    (hx : 0 < x) :
    ∫ y, ∫ z in Ioi 0, u * plumeConcentration Q u Ky Kz H x y z = Q := by
  have hπ : 0 < π := Real.pi_pos
  have hay : 0 < u / (4 * Ky * x) := div_pos hu (mul_pos (mul_pos (by norm_num) hKy) hx)
  have haz : 0 < u / (4 * Kz * x) := div_pos hu (mul_pos (mul_pos (by norm_num) hKz) hx)
  have inner : ∀ y, ∫ z in Ioi 0, u * plumeConcentration Q u Ky Kz H x y z =
      u * plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y * √(π / (u / (4 * Kz * x))) := by
    intro y
    calc ∫ z in Ioi 0, u * plumeConcentration Q u Ky Kz H x y z
        = ∫ z in Ioi 0, (u * plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y) *
            verticalFactor u Kz H x z := by
          congr 1
          funext z
          unfold plumeConcentration
          ring
      _ = (u * plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y) *
            ∫ z in Ioi 0, verticalFactor u Kz H x z :=
          MeasureTheory.integral_const_mul _ _
      _ = u * plumePrefactor Q Ky Kz x * gaussFactor u Ky 0 x y * √(π / (u / (4 * Kz * x))) := by
          rw [integral_verticalFactor_Ioi u Kz H x haz, integral_gaussFactor]
  have hs : 0 < √(Ky * Kz) := Real.sqrt_pos.mpr (mul_pos hKy hKz)
  have hp2 : √(π / (u / (4 * Kz * x))) ^ 2 = 4 * π * Kz * x / u := by
    rw [Real.sq_sqrt (div_pos hπ haz).le, div_div_eq_mul_div]
    ring
  have hq2 : √(π / (u / (4 * Ky * x))) ^ 2 = 4 * π * Ky * x / u := by
    rw [Real.sq_sqrt (div_pos hπ hay).le, div_div_eq_mul_div]
    ring
  have hs2 : √(Ky * Kz) ^ 2 = Ky * Kz := Real.sq_sqrt (mul_pos hKy hKz).le
  have hpq : √(π / (u / (4 * Kz * x))) * √(π / (u / (4 * Ky * x))) =
      4 * π * x / u * √(Ky * Kz) := by
    have h1 : 0 ≤ √(π / (u / (4 * Kz * x))) * √(π / (u / (4 * Ky * x))) := by positivity
    have h2 : 0 ≤ 4 * π * x / u * √(Ky * Kz) :=
      mul_nonneg (div_nonneg (mul_pos (mul_pos (by norm_num) hπ) hx).le hu.le) (Real.sqrt_nonneg _)
    have h3 : (√(π / (u / (4 * Kz * x))) * √(π / (u / (4 * Ky * x)))) ^ 2 =
        (4 * π * x / u * √(Ky * Kz)) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, hq2, hs2]
      ring
    exact (pow_left_inj₀ h1 h2 (by norm_num)).mp h3
  calc ∫ y, ∫ z in Ioi 0, u * plumeConcentration Q u Ky Kz H x y z
      = ∫ y, (u * plumePrefactor Q Ky Kz x * √(π / (u / (4 * Kz * x)))) *
          gaussFactor u Ky 0 x y := by
        congr 1
        funext y
        rw [inner y]
        ring
    _ = (u * plumePrefactor Q Ky Kz x * √(π / (u / (4 * Kz * x)))) *
          ∫ y, gaussFactor u Ky 0 x y :=
        MeasureTheory.integral_const_mul _ _
    _ = u * plumePrefactor Q Ky Kz x *
          (√(π / (u / (4 * Kz * x))) * √(π / (u / (4 * Ky * x)))) := by
        rw [integral_gaussFactor]
        ring
    _ = Q := by
        have hu0 : u ≠ 0 := hu.ne'
        have hden : 4 * π * x * √(Ky * Kz) ≠ 0 := (mul_pos (mul_pos (mul_pos (by norm_num) hπ) hx) hs).ne'
        rw [hpq]
        unfold plumePrefactor
        field_simp <;> ring

end Coelestis.Environmental
