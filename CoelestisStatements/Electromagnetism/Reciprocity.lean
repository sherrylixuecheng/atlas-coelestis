import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct

/-!
# EL-22 · Lorentz reciprocity and Babinet's principle (statement)

**Theory.** (Lorentz reciprocity) For two monochromatic field/source configurations at the same
frequency in the same linear medium with symmetric permittivity and permeability tensors, the local
identity is `∇ · (E₁ × H₂ − E₂ × H₁) = E₂ · J₁ − E₁ · J₂`. The global result formalized here is
that the integral of the reaction difference `E₁ · J₂ − E₂ · J₁` is zero when the reciprocity flux
and its diagonal derivatives are integrable over `ℝ³`. This does not assert that the two overlap
integrals are separately finite. (Babinet) In scalar Kirchhoff diffraction, the fields diffracted
by an aperture `A` and by the complementary screen (open where the first is opaque) add up to the
unobstructed field.

**Setting.** Reciprocity: complex phasor fields `E, H, J : ℝ³ → ℂ³` with time factor `e^{−iωt}`
satisfying `∇ × E = iω μ(x) H` and `∇ × H = −iω ε(x) E + J`, real frequency `ω`, complex
(possibly lossy and inhomogeneous) tensors `ε(x)`, `μ(x)` with `εᵀ = ε`, `μᵀ = μ` (not Hermitian:
reciprocity needs symmetry), both fields in the same medium. Curl and divergence are taken in
Cartesian coordinates from Mathlib's Fréchet derivative (`phasorPartial`), the dot product is the
bilinear `⬝ᵥ` (no complex conjugation) and `×` is Mathlib's `crossProduct`.
Babinet: observation point `(x, z)` with `z > 0` in front of the screen plane `z' = 0`; scalar
wavenumber `k`; Kirchhoff boundary data `U` and `dU = ∂U/∂z'` of the incident field on the open part
of the screen and zero on the opaque part; the diffracted field is the Helmholtz–Kirchhoff integral
`(1/4π) ∫_A (U ∂G/∂n − G ∂U/∂n)`, `G = e^{iks}/s`, `n = +e_z`. The unobstructed field is the same
integral over the whole plane (`A = univ`), as in the Kirchhoff approximation.

**Statements.** EL-22.1 `∇ · (A × B) = B · (∇ × A) − A · (∇ × B)`; EL-22.2 local reciprocity at a
point; EL-22.3 `∫_{ℝ³} ∂ᵥ g = 0` for integrable differentiable `g` with integrable derivative;
EL-22.4 global reciprocity `∫ (E₁ · J₂ − E₂ · J₁) = 0` when the fields are differentiable,
Maxwell holds everywhere and `S = E₁ × H₂ − E₂ × H₁` and its derivatives `∂ⱼSⱼ` are integrable
over `ℝ³`; EL-22.5 Babinet `U_A + U_{Aᶜ} = U_unobstructed` for measurable `A` and integrable
integrand; EL-22.6 the integrand is integrable when `z > 0` and `U`, `dU` are integrable; EL-22.7
Babinet under that hypothesis; EL-22.8 where the unobstructed field vanishes, `U_{Aᶜ} = −U_A` and the
intensities agree.

**Assumptions as hypotheses.** Symmetry of `ε`, `μ`; differentiability of the fields; the Maxwell
equations; integrability of the reciprocity flux and of its diagonal derivatives (EL-22.4);
measurability of the aperture; integrability of the Kirchhoff integrand or of the boundary data.

**Not covered.** The radiation (Silver–Müller) condition: for radiating fields in a lossless medium
`S` decays only like `1/r²` and is not integrable over `ℝ³`; the classical theorem uses the
divergence theorem on large balls and the cancellation of the surface flux implied by the radiation
condition, neither available here. EL-22.4 therefore covers fields whose reciprocity flux and
diagonal derivatives satisfy the stated whole-space integrability hypotheses (for example fields
with compact support, or fields decaying fast enough in a lossy medium), not general radiating
fields. It proves integrability and vanishing of the reaction difference, not separate convergence
of `∫ E₁ · J₂` and `∫ E₂ · J₁`. Also not covered: the reaction form with magnetic currents;
anisotropic non-symmetric (gyrotropic, magneto-optic) media, where reciprocity fails; the derivation
of Kirchhoff's boundary integral from Green's theorem, its inconsistency, and the
Rayleigh–Sommerfeld variants; Babinet's principle for the electromagnetic (vector) field with
complementary perfectly conducting screens; infinite incident plane waves, whose boundary data are
not integrable over the plane.

Catalogue id EL-22 (propositions EL-22.1 – EL-22.8).
-/

set_option autoImplicit false

open MeasureTheory Matrix

namespace Coelestis.Electromagnetism

/-! ## Lorentz reciprocity -/

/-- Physical space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Partial derivative `∂ᵢ F_j` at `x` of a complex (phasor) vector field `F : ℝ³ → ℂ³`. -/
noncomputable def phasorPartial (F : R3 → Fin 3 → ℂ) (i j : Fin 3) (x : R3) : ℂ :=
  fderiv ℝ (fun y => F y j) x (EuclideanSpace.single i 1)

/-- Curl of a complex vector field, `(∇ × F)ᵢ = ∂ᵢ₊₁ Fᵢ₊₂ − ∂ᵢ₊₂ Fᵢ₊₁`. -/
noncomputable def phasorCurl (F : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  ![phasorPartial F 1 2 x - phasorPartial F 2 1 x,
    phasorPartial F 2 0 x - phasorPartial F 0 2 x,
    phasorPartial F 0 1 x - phasorPartial F 1 0 x]

/-- Divergence of a complex vector field, `∇ · F = ∂₀F₀ + ∂₁F₁ + ∂₂F₂`. -/
noncomputable def phasorDiv (F : R3 → Fin 3 → ℂ) (x : R3) : ℂ :=
  phasorPartial F 0 0 x + phasorPartial F 1 1 x + phasorPartial F 2 2 x

/-- The reciprocity flux `E₁ × H₂ − E₂ × H₁`. -/
def reciprocityFlux (E₁ H₁ E₂ H₂ : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E₁ x ⨯₃ H₂ x - E₂ x ⨯₃ H₁ x

/-- EL-22.1 · `∇ · (A × B) = B · (∇ × A) − A · (∇ × B)` for complex vector fields differentiable at
`x` (bilinear dot product). -/
theorem phasorDiv_cross (A B : R3 → Fin 3 → ℂ) {x : R3}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    phasorDiv (fun y => A y ⨯₃ B y) x = B x ⬝ᵥ phasorCurl A x - A x ⬝ᵥ phasorCurl B x := by
  sorry

/-- EL-22.2 · Local Lorentz reciprocity. If `(E₁, H₁)` and `(E₂, H₂)` satisfy the time-harmonic
Maxwell equations `∇ × E = iω μ H`, `∇ × H = −iω ε E + J` (time factor `e^{−iωt}`) at `x` with
sources `J₁`, `J₂` and the same symmetric permittivity and permeability tensors `ε(x)`, `μ(x)`, then
`∇ · (E₁ × H₂ − E₂ × H₁) = E₂ · J₁ − E₁ · J₂` at `x`. -/
theorem lorentz_reciprocity_local (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ) (x : R3)
    (hεSymm : (ε x)ᵀ = ε x) (hμSymm : (μ x)ᵀ = μ x)
    (hE₁ : DifferentiableAt ℝ E₁ x) (hH₁ : DifferentiableAt ℝ H₁ x)
    (hE₂ : DifferentiableAt ℝ E₂ x) (hH₂ : DifferentiableAt ℝ H₂ x)
    (hFaraday₁ : phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x) :
    phasorDiv (reciprocityFlux E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x := by
  sorry

/-- EL-22.3 · On `ℝ³`, the integral of a directional derivative of a differentiable integrable
complex function with integrable derivative vanishes. -/
theorem integral_fderiv_eq_zero_of_integrable {g : R3 → ℂ} (v : R3)
    (hg : Differentiable ℝ g) (hgInt : Integrable g)
    (hg'Int : Integrable (fun x => fderiv ℝ g x v)) :
    ∫ x, fderiv ℝ g x v = 0 := by
  sorry

/-- EL-22.4 · Lorentz reciprocity theorem on `ℝ³` for decaying fields. If `(E₁, H₁, J₁)` and
`(E₂, H₂, J₂)` satisfy the time-harmonic Maxwell equations everywhere in a medium with symmetric
`ε(x)`, `μ(x)`, the fields are differentiable, and the reciprocity flux `S = E₁ × H₂ − E₂ × H₁` and
its derivatives `∂ⱼSⱼ` are integrable over `ℝ³`, then `∫ (E₁ · J₂ − E₂ · J₁) = 0`. The
integrability of `S` is assumed in place of the radiation condition and excludes radiating fields. -/
theorem lorentz_reciprocity_integral (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hεSymm : ∀ x, (ε x)ᵀ = ε x) (hμSymm : ∀ x, (μ x)ᵀ = μ x)
    (hE₁ : Differentiable ℝ E₁) (hH₁ : Differentiable ℝ H₁)
    (hE₂ : Differentiable ℝ E₂) (hH₂ : Differentiable ℝ H₂)
    (hFaraday₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (hFluxInt : ∀ j, Integrable (fun x => reciprocityFlux E₁ H₁ E₂ H₂ x j))
    (hFluxDerivInt : ∀ j, Integrable (phasorPartial (reciprocityFlux E₁ H₁ E₂ H₂) j j)) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  sorry

/-! ## Babinet's principle in scalar Kirchhoff diffraction -/

/-- The screen plane `z' = 0`, with points `r ∈ ℝ²`. -/
abbrev ScreenPlane := EuclideanSpace ℝ (Fin 2)

/-- Distance `s = √(‖x − r‖² + z²)` from the observation point `(x, z)` to the screen point
`(r, 0)`. -/
noncomputable def screenDist (z : ℝ) (x r : ScreenPlane) : ℝ :=
  Real.sqrt (‖x - r‖ ^ 2 + z ^ 2)

/-- The free-space Helmholtz Green function `G = e^{iks}/s` between `(x, z)` and `(r, 0)`. -/
noncomputable def kirchhoffGreen (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  Complex.exp (((k * screenDist z x r : ℝ) : ℂ) * Complex.I) / (screenDist z x r : ℂ)

/-- Its normal derivative `∂G/∂z'` at the screen point `(r, 0)`, normal `+e_z` pointing into the
observation half-space: `(ik − 1/s) (e^{iks}/s) (−z/s)`. -/
noncomputable def kirchhoffGreenNormalDeriv (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  ((k : ℂ) * Complex.I - 1 / (screenDist z x r : ℂ)) * kirchhoffGreen k z x r *
    (-(z : ℂ) / (screenDist z x r : ℂ))

/-- The Helmholtz–Kirchhoff integrand `U ∂G/∂n − G ∂U/∂n` for boundary values `U`, `∂U/∂n = dU`
on the screen plane. -/
noncomputable def kirchhoffIntegrand (k z : ℝ) (U dU : ScreenPlane → ℂ) (x r : ScreenPlane) : ℂ :=
  U r * kirchhoffGreenNormalDeriv k z x r - kirchhoffGreen k z x r * dU r

/-- Kirchhoff's diffracted field at `(x, z)` behind a screen whose open part is `A`: Kirchhoff's
boundary conditions put the incident values `U`, `dU` on `A` and zero on the opaque part, so
`U(x, z) = (1/4π) ∫_A (U ∂G/∂n − G ∂U/∂n)`. With `A = univ` this is the unobstructed field. -/
noncomputable def kirchhoffField (k z : ℝ) (A : Set ScreenPlane) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) : ℂ :=
  (1 / (4 * Real.pi) : ℂ) * ∫ r in A, kirchhoffIntegrand k z U dU x r

/-- EL-22.5 · Babinet's principle (Kirchhoff approximation): the fields diffracted by an aperture
`A` and by the complementary screen (open part `Aᶜ`) add up to the unobstructed field. -/
theorem babinet_principle (k z : ℝ) (A : Set ScreenPlane) (hA : MeasurableSet A)
    (U dU : ScreenPlane → ℂ) (x : ScreenPlane)
    (hIntegrable : Integrable (kirchhoffIntegrand k z U dU x)) :
    kirchhoffField k z A U dU x + kirchhoffField k z Aᶜ U dU x =
      kirchhoffField k z Set.univ U dU x := by
  sorry

/-- EL-22.6 · For an observation point in front of the screen (`z > 0`) and integrable boundary
data `U`, `dU`, the Kirchhoff integrand is integrable over the whole plane. -/
theorem integrable_kirchhoffIntegrand (k : ℝ) {z : ℝ} (hz : 0 < z) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) (hU : Integrable U) (hdU : Integrable dU) :
    Integrable (kirchhoffIntegrand k z U dU x) := by
  sorry

/-- EL-22.7 · Babinet's principle for integrable incident data: for `z > 0`, any measurable
aperture `A` and integrable `U`, `dU`, the Kirchhoff fields of `A` and of its complement sum to the
unobstructed field. -/
theorem babinet_principle_of_integrable (k : ℝ) {z : ℝ} (hz : 0 < z) (A : Set ScreenPlane)
    (hA : MeasurableSet A) (U dU : ScreenPlane → ℂ) (hU : Integrable U) (hdU : Integrable dU)
    (x : ScreenPlane) :
    kirchhoffField k z A U dU x + kirchhoffField k z Aᶜ U dU x =
      kirchhoffField k z Set.univ U dU x := by
  sorry

/-- EL-22.8 · Wherever the unobstructed field vanishes, complementary screens give fields of
opposite sign and hence equal intensity. -/
theorem babinet_norm_eq (k z : ℝ) (A : Set ScreenPlane) (hA : MeasurableSet A)
    (U dU : ScreenPlane → ℂ) (x : ScreenPlane)
    (hIntegrable : Integrable (kirchhoffIntegrand k z U dU x))
    (hDark : kirchhoffField k z Set.univ U dU x = 0) :
    kirchhoffField k z Aᶜ U dU x = -kirchhoffField k z A U dU x ∧
      ‖kirchhoffField k z Aᶜ U dU x‖ = ‖kirchhoffField k z A U dU x‖ := by
  sorry

end Coelestis.Electromagnetism
