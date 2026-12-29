import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct

/-!
# EL-22 · Lorentz reciprocity and Babinet's principle (proof)

Statements, setting and what is not covered: `CoelestisStatements/Electromagnetism/Reciprocity.lean`.

**Proof sketch.** (Reciprocity) Write the divergence of a cross product of two differentiable complex
vector fields in coordinates; the product rule gives `∇ · (A × B) = B · (∇ × A) − A · (∇ × B)`
(bilinear dot product, no conjugation). Substituting the time-harmonic Faraday and Ampère–Maxwell
laws, the `iω` terms are `iω (H₂ · μH₁ − H₁ · μH₂)` and `iω (E₁ · εE₂ − E₂ · εE₁)`, which vanish for
symmetric `ε`, `μ`; what remains is `E₂ · J₁ − E₁ · J₂`. Integrating over `ℝ³`, each
`∫ ∂ᵢ Sᵢ` vanishes by Mathlib's whole-space integration by parts against the constant `1`.
(Babinet) The Kirchhoff integral over `A` plus that over `Aᶜ` is the integral over the plane
(`integral_add_compl`). For `z > 0` the kernels are continuous in the aperture point and bounded by
`1/z` and `(|k| + 1/z)/z`, so integrable boundary data give an integrable integrand.

Catalogue id EL-22.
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

lemma differentiableAt_component {F : R3 → Fin 3 → ℂ} {x : R3}
    (hF : DifferentiableAt ℝ F x) (j : Fin 3) : DifferentiableAt ℝ (fun y => F y j) x :=
  differentiableAt_pi.1 hF j

/-- EL-22.1 · `∇ · (A × B) = B · (∇ × A) − A · (∇ × B)` for complex vector fields differentiable at
`x` (bilinear dot product). -/
theorem phasorDiv_cross (A B : R3 → Fin 3 → ℂ) {x : R3}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    phasorDiv (fun y => A y ⨯₃ B y) x = B x ⬝ᵥ phasorCurl A x - A x ⬝ᵥ phasorCurl B x := by
  have hA0 := differentiableAt_component hA 0
  have hA1 := differentiableAt_component hA 1
  have hA2 := differentiableAt_component hA 2
  have hB0 := differentiableAt_component hB 0
  have hB1 := differentiableAt_component hB 1
  have hB2 := differentiableAt_component hB 2
  simp only [phasorDiv, phasorCurl, phasorPartial, cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, head_cons, tail_cons]
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_mul, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma differentiableAt_cross {A B : R3 → Fin 3 → ℂ} {x : R3}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => A y ⨯₃ B y) x := by
  have hA0 := differentiableAt_component hA 0
  have hA1 := differentiableAt_component hA 1
  have hA2 := differentiableAt_component hA 2
  have hB0 := differentiableAt_component hB 0
  have hB1 := differentiableAt_component hB 1
  have hB2 := differentiableAt_component hB 2
  rw [differentiableAt_pi]
  intro j
  fin_cases j <;> simp only [cross_apply] <;> simp <;> fun_prop

private lemma phasorDiv_sub {F G : R3 → Fin 3 → ℂ} {x : R3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    phasorDiv (fun y => F y - G y) x = phasorDiv F x - phasorDiv G x := by
  simp only [phasorDiv, phasorPartial, Pi.sub_apply]
  rw [fderiv_fun_sub (differentiableAt_component hF 0) (differentiableAt_component hG 0),
    fderiv_fun_sub (differentiableAt_component hF 1) (differentiableAt_component hG 1),
    fderiv_fun_sub (differentiableAt_component hF 2) (differentiableAt_component hG 2)]
  simp only [_root_.sub_apply]
  ring

/-- For a symmetric matrix `M`, `u · M v = v · M u`. -/
private lemma dotProduct_mulVec_symm {M : Matrix (Fin 3) (Fin 3) ℂ} (hSymm : Mᵀ = M)
    (u v : Fin 3 → ℂ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_comm]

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
  have hE₂H₁ := differentiableAt_cross hE₂ hH₁
  have hE₁H₂ := differentiableAt_cross hE₁ hH₂
  rw [show reciprocityFlux E₁ H₁ E₂ H₂ = fun y => E₁ y ⨯₃ H₂ y - E₂ y ⨯₃ H₁ y from rfl,
    phasorDiv_sub hE₁H₂ hE₂H₁, phasorDiv_cross E₁ H₂ hE₁ hH₂, phasorDiv_cross E₂ H₁ hE₂ hH₁,
    hFaraday₁, hAmpere₁, hFaraday₂, hAmpere₂]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hμSymm (H₂ x) (H₁ x), dotProduct_mulVec_symm hεSymm (E₁ x) (E₂ x)]
  ring

/-- EL-22.3 · On `ℝ³`, the integral of a directional derivative of a differentiable integrable
complex function with integrable derivative vanishes. -/
theorem integral_fderiv_eq_zero_of_integrable {g : R3 → ℂ} (v : R3)
    (hg : Differentiable ℝ g) (hgInt : Integrable g)
    (hg'Int : Integrable (fun x => fderiv ℝ g x v)) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : R3 => (1 : ℂ)) (g := g) (v := v) (by simp) (by simpa using hg'Int)
    (by simpa using hgInt) (fun x _ => differentiableAt_const _) (fun x _ => hg x)
  simpa using h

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
  have hS : Differentiable ℝ (reciprocityFlux E₁ H₁ E₂ H₂) := fun x =>
    (differentiableAt_cross (hE₁ x) (hH₂ x)).sub (differentiableAt_cross (hE₂ x) (hH₁ x))
  have hzero : ∀ j, ∫ x, phasorPartial (reciprocityFlux E₁ H₁ E₂ H₂) j j x = 0 := fun j =>
    integral_fderiv_eq_zero_of_integrable _ (fun x => differentiableAt_component (hS x) j)
      (hFluxInt j) (hFluxDerivInt j)
  have hpt : (fun x => E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) =
      fun x => -phasorDiv (reciprocityFlux E₁ H₁ E₂ H₂) x := by
    funext x
    rw [lorentz_reciprocity_local ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ x (hεSymm x) (hμSymm x) (hE₁ x) (hH₁ x)
      (hE₂ x) (hH₂ x) (hFaraday₁ x) (hAmpere₁ x) (hFaraday₂ x) (hAmpere₂ x)]
    ring
  rw [hpt, integral_neg]
  unfold phasorDiv
  rw [integral_add (f := fun a => phasorPartial (reciprocityFlux E₁ H₁ E₂ H₂) 0 0 a +
      phasorPartial (reciprocityFlux E₁ H₁ E₂ H₂) 1 1 a)
      ((hFluxDerivInt 0).add (hFluxDerivInt 1)) (hFluxDerivInt 2),
    integral_add (hFluxDerivInt 0) (hFluxDerivInt 1), hzero 0, hzero 1, hzero 2]
  simp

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
  simp only [kirchhoffField, Measure.restrict_univ]
  rw [← mul_add, integral_add_compl hA hIntegrable]

lemma le_screenDist {z : ℝ} (hz : 0 < z) (x r : ScreenPlane) : z ≤ screenDist z x r := by
  unfold screenDist
  calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz.le).symm
    _ ≤ Real.sqrt (‖x - r‖ ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma continuous_screenDist (z : ℝ) (x : ScreenPlane) : Continuous (screenDist z x) := by
  unfold screenDist; fun_prop

lemma norm_kirchhoffGreen {k z : ℝ} (hz : 0 < z) (x r : ScreenPlane) :
    ‖kirchhoffGreen k z x r‖ = 1 / screenDist z x r := by
  have hs := hz.trans_le (le_screenDist hz x r)
  rw [kirchhoffGreen, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hs.le]

lemma norm_kirchhoffGreen_le {k z : ℝ} (hz : 0 < z) (x r : ScreenPlane) :
    ‖kirchhoffGreen k z x r‖ ≤ 1 / z := by
  rw [norm_kirchhoffGreen hz]
  exact one_div_le_one_div_of_le hz (le_screenDist hz x r)

lemma norm_kirchhoffGreenNormalDeriv_le {k z : ℝ} (hz : 0 < z) (x r : ScreenPlane) :
    ‖kirchhoffGreenNormalDeriv k z x r‖ ≤ (|k| + 1 / z) * (1 / z) := by
  have hzs := le_screenDist hz x r
  have hs := hz.trans_le hzs
  have h1 : ‖(k : ℂ) * Complex.I - 1 / (screenDist z x r : ℂ)‖ ≤ |k| + 1 / z := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp
    · rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact one_div_le_one_div_of_le hz hzs
  have h2 : ‖-(z : ℂ) / (screenDist z x r : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz.le,
      Real.norm_of_nonneg hs.le, div_le_one hs]
    exact hzs
  rw [kirchhoffGreenNormalDeriv, norm_mul, norm_mul]
  calc _ ≤ (|k| + 1 / z) * (1 / z) * 1 := by
        gcongr
        exact norm_kirchhoffGreen_le hz x r
    _ = _ := mul_one _

lemma continuous_kirchhoffGreen (k : ℝ) {z : ℝ} (hz : 0 < z) (x : ScreenPlane) :
    Continuous (kirchhoffGreen k z x) := by
  have hc := continuous_screenDist z x
  have hne : ∀ r, (screenDist z x r : ℂ) ≠ 0 := fun r =>
    Complex.ofReal_ne_zero.2 (hz.trans_le (le_screenDist hz x r)).ne'
  unfold kirchhoffGreen
  exact Continuous.div (by fun_prop) (by fun_prop) hne

lemma continuous_kirchhoffGreenNormalDeriv (k : ℝ) {z : ℝ} (hz : 0 < z) (x : ScreenPlane) :
    Continuous (kirchhoffGreenNormalDeriv k z x) := by
  have hc := continuous_screenDist z x
  have hG := continuous_kirchhoffGreen k hz x
  have hne : ∀ r, (screenDist z x r : ℂ) ≠ 0 := fun r =>
    Complex.ofReal_ne_zero.2 (hz.trans_le (le_screenDist hz x r)).ne'
  unfold kirchhoffGreenNormalDeriv
  refine Continuous.mul (Continuous.mul ?_ hG) (Continuous.div (by fun_prop) (by fun_prop) hne)
  exact Continuous.sub (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) hne)

/-- The uniform kernel bounds give integrability against any measure on the screen plane. -/
lemma integrable_kirchhoffIntegrand_of_measure {μ : Measure ScreenPlane}
    (k : ℝ) {z : ℝ} (hz : 0 < z) (U dU : ScreenPlane → ℂ) (x : ScreenPlane)
    (hU : Integrable U μ) (hdU : Integrable dU μ) :
    Integrable (kirchhoffIntegrand k z U dU x) μ := by
  unfold kirchhoffIntegrand
  refine Integrable.sub ?_ ?_
  · exact hU.mul_bdd (continuous_kirchhoffGreenNormalDeriv k hz x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_kirchhoffGreenNormalDeriv_le hz x))
  · exact hdU.bdd_mul (continuous_kirchhoffGreen k hz x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_kirchhoffGreen_le hz x))

/-- EL-22.6 · For an observation point in front of the screen (`z > 0`) and integrable boundary
data `U`, `dU`, the Kirchhoff integrand is integrable over the whole plane. -/
theorem integrable_kirchhoffIntegrand (k : ℝ) {z : ℝ} (hz : 0 < z) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) (hU : Integrable U) (hdU : Integrable dU) :
    Integrable (kirchhoffIntegrand k z U dU x) := by
  exact integrable_kirchhoffIntegrand_of_measure k hz U dU x hU hdU

/-- EL-22.7 · Babinet's principle for integrable incident data: for `z > 0`, any measurable
aperture `A` and integrable `U`, `dU`, the Kirchhoff fields of `A` and of its complement sum to the
unobstructed field. -/
theorem babinet_principle_of_integrable (k : ℝ) {z : ℝ} (hz : 0 < z) (A : Set ScreenPlane)
    (hA : MeasurableSet A) (U dU : ScreenPlane → ℂ) (hU : Integrable U) (hdU : Integrable dU)
    (x : ScreenPlane) :
    kirchhoffField k z A U dU x + kirchhoffField k z Aᶜ U dU x =
      kirchhoffField k z Set.univ U dU x :=
  babinet_principle k z A hA U dU x (integrable_kirchhoffIntegrand k hz U dU x hU hdU)

/-- EL-22.8 · Wherever the unobstructed field vanishes, complementary screens give fields of
opposite sign and hence equal intensity. -/
theorem babinet_norm_eq (k z : ℝ) (A : Set ScreenPlane) (hA : MeasurableSet A)
    (U dU : ScreenPlane → ℂ) (x : ScreenPlane)
    (hIntegrable : Integrable (kirchhoffIntegrand k z U dU x))
    (hDark : kirchhoffField k z Set.univ U dU x = 0) :
    kirchhoffField k z Aᶜ U dU x = -kirchhoffField k z A U dU x ∧
      ‖kirchhoffField k z Aᶜ U dU x‖ = ‖kirchhoffField k z A U dU x‖ := by
  have h := babinet_principle k z A hA U dU x hIntegrable
  rw [hDark] at h
  have h' : kirchhoffField k z Aᶜ U dU x = -kirchhoffField k z A U dU x :=
    eq_neg_of_add_eq_zero_right h
  exact ⟨h', by rw [h', norm_neg]⟩

end Coelestis.Electromagnetism
