import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# EL-28 · Gaussian beams and ABCD ray-transfer matrices

**Theory.** In the paraxial (slowly varying envelope) approximation of the scalar Helmholtz equation
in a homogeneous medium of wavenumber `k`, a field `Re(u(x, y, z) e^{i(ωt − kz)})` with envelope `u`
obeys `∂²u/∂x² + ∂²u/∂y² − 2 i k ∂u/∂z = 0`. Its fundamental Gaussian solution is `u = (1/q(z))
exp(−i k (x² + y²)/(2 q(z)))` with complex beam parameter `q(z) = z + i z_R`, `z_R = k w₀²/2 = π
w₀²/λ`. Writing `1/q = 1/R − iλ/(π w²)` gives the beam radius `w(z)² = w₀² (1 + z²/z_R²)`, the
wavefront radius `R(z) = z (1 + z_R²/z²)` and the Gouy phase `ψ(z) = arctan (z/z_R)`. A paraxial
system with real ray matrix `[[A, B], [C, D]]` of determinant 1 maps `q` to `(A q + B)/(C q + D)`
(Kogelnik's ABCD law), and ray matrices compose by multiplication.

**Setting and conventions.** Carrier `e^{i(ωt − kz)}` as in Kogelnik and Li, so the paraxial
equation carries `−2ik ∂_z` and the beam with `q = z + i z_R`, `z_R > 0` decays transversally. (With
the carrier `e^{i(kz − ωt)}` the equation is `Δ_⊥u + 2ik ∂_z u = 0` and the decaying solution has `q
= z − i z_R`; the combination `+2ik ∂_z`, `q = z + i z_R`, `exp(−ik r²/(2q))` does not solve it.)
Variables are real, the envelope is complex, partial derivatives are Mathlib's `deriv` along
coordinate lines (`paraxialOp`). Ray matrices are `Matrix (Fin 2) (Fin 2) ℝ`; `abcd M q = (A q +
B)/(C q + D)` with Lean's `x/0 = 0`. Free propagation is `[[1, d], [0, 1]]`, a thin lens `[[1, 0],
[−1/f, 1]]`, whose field-level action is modelled by the phase screen `exp(i k r²/(2f))`
(`lensTransmission`, an input, not derived).

Lean erases physical units. For a dimensional reading, `k` has units L⁻¹; `q`, `z`, `z_R`, `w₀`,
`λ`, `d`, `f`, and `R` have units L; in the ray vector `(r, θ)`, `A` and `D` are dimensionless,
`B` has units L, and `C` has units L⁻¹. Here `λ` is the wavelength in the homogeneous medium
whose wavenumber is `k`. The statements are real-number identities; physical instances must assign
quantities in a dimensionally consistent unit system.

**Results.** (1) `gaussianBeam k q₀` with `q(z) = z + q₀` solves the paraxial equation wherever
`q(z) ≠ 0`, hence everywhere when `Im q₀ > 0`. (2) `1/q = 1/R − 2i/(k w²) = 1/R − iλ/(πw²)` with the
Kogelnik `w`, `R`; conversely any `w > 0`, `R ≠ 0` satisfying this equation are those; `i z_R/q =
(w₀/w) e^{iψ}`, `arg (1/q) = ψ − π/2`; the closed form `i z_R u = (w₀/w) e^{−r²/w²} e^{i(ψ − k r² z/
(2(z² + z_R²)))}` and `|u| = (w₀/w)/z_R · e^{−r²/w²}`. (3) The Möbius map of `M₁ M₂` is the
composition of the maps (when `C₂ q + D₂ ≠ 0`, automatic for `det M₂ = 1`, `Im q > 0`); determinant
one is closed under products; `Im((Aq + B)/(Cq + D)) = det M · Im q/|Cq + D|²`, so real
determinant-one matrices preserve `Im q > 0` and a Gaussian beam parameter stays one; free
propagation sends `q(z)` to `q(z + d)` and the beam of parameter `q₀ + d` is the beam shifted by
`d`; a thin lens acts as `1/q ↦ 1/q − 1/f`, and its phase screen maps the Gaussian factor of `q` to
that of the lens image of `q`.

**Proof sketch.** (1) Explicit derivatives: in `x` and `y` the envelope is `P exp(c (b² + s))`,
whose second derivative is `P exp(…)(2c + 4c²b²)`; in `z` a complex derivative of `w ↦ (w + q₀)⁻¹
exp(−(ik r²/2)(w + q₀)⁻¹)` restricted to the real line; the sum cancels by `ring` (`i² = −1`). (2)
Real and imaginary parts of `1/(z + i z_R) = (z − i z_R)/(z² + z_R²)`, and `cos arctan t =
1/√(1+t²)`, `sin arctan t = t/√(1+t²)`; arguments by `arg (r e^{iθ}) = θ` for `r > 0`, `θ ∈ (−π,
π]`. (3) Clearing the denominator `C₂ q + D₂`; the imaginary part by expanding `(Aq + B)(C q̄ + D)`.

**Not covered.** The derivation of the ABCD law for the beam through an arbitrary paraxial system,
which requires the Huygens–Fresnel/Collins diffraction integral: the law is proved here as the
algebraic Möbius action together with its field-level instances for free propagation and for the
thin-lens phase screen (and not for products of them at field level, where amplitude prefactors also
change); the derivation of the paraxial equation from Helmholtz (the slowly varying envelope
approximation itself) and its error; higher-order Hermite–/Laguerre–Gaussian modes; ray matrices of
determinant `n₁/n₂ ≠ 1` (interfaces between media), apertures, astigmatic and complex
(Gaussian-aperture) matrices; resonator stability; vector (polarized) beams and non-paraxial
corrections.

This file proves the statements of `CoelestisStatements/Electromagnetism/GaussianBeam.lean` under
the same names. Catalogue id EL-28 (propositions EL-28.1 – EL-28.20).
-/

namespace Coelestis.Electromagnetism

open Complex

/-- The fundamental Gaussian beam envelope with beam parameter `q(z) = z + q₀`: `u(x, y, z) =
(1/q(z)) · exp(−i k (x² + y²) / (2 q(z)))`, written with `q(z)⁻¹`. The physical field is `Re(u(x, y,
z) e^{i(ωt − kz)})` (Kogelnik–Li carrier convention). The beam with waist `w₀` at `z = 0` is `q₀ = i
z_R`, `z_R = k w₀²/2`. -/
noncomputable def gaussianBeam (k : ℝ) (q₀ : ℂ) (x y z : ℝ) : ℂ :=
  ((z : ℂ) + q₀)⁻¹ * Complex.exp (-(I * k / 2) * ((z : ℂ) + q₀)⁻¹ * ((x ^ 2 + y ^ 2 : ℝ) : ℂ))

/-- The paraxial (slowly varying envelope) operator for the carrier `e^{i(ωt − kz)}`: `∂²u/∂x² +
∂²u/∂y² − 2 i k ∂u/∂z`, each partial derivative taken as Mathlib's `deriv` of the restriction to a
coordinate line (real variables, complex values). -/
noncomputable def paraxialOp (k : ℝ) (u : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (fun a => deriv (fun b => u b y z) a) x + deriv (fun a => deriv (fun b => u x b z) a) y
    - 2 * I * k * deriv (fun c => u x y c) z

private lemma hasDerivAt_gauss (P c : ℂ) (s b : ℝ) :
    HasDerivAt (fun b : ℝ => P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ)))
      (P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ)) * (c * (2 * b))) b := by
  have h1 : HasDerivAt (fun b : ℝ => ((b ^ 2 + s : ℝ) : ℂ)) ((2 * b : ℝ) : ℂ) b := by
    have := ((hasDerivAt_pow 2 b).add_const s).ofReal_comp
    simpa using this
  have := ((h1.const_mul c).cexp).const_mul P
  convert this using 1
  push_cast; ring

private lemma deriv2_gauss (P c : ℂ) (s b : ℝ) :
    deriv (fun a => deriv (fun b : ℝ => P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ))) a) b
      = P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ)) * (c * 2 + (c * (2 * b)) ^ 2) := by
  have hfun : (fun a => deriv (fun b : ℝ => P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ))) a)
      = fun a : ℝ => P * Complex.exp (c * ((a ^ 2 + s : ℝ) : ℂ)) * (c * (2 * (a : ℂ))) := by
    funext a; exact (hasDerivAt_gauss P c s a).deriv
  rw [hfun]
  have hlin : HasDerivAt (fun a : ℝ => c * (2 * (a : ℂ))) (c * 2) b := by
    have := ((hasDerivAt_id (b : ℂ)).const_mul (2 : ℂ)).const_mul c |>.comp_ofReal
    simpa using this
  have := (hasDerivAt_gauss P c s b).mul hlin
  rw [show (fun a : ℝ => P * Complex.exp (c * ((a ^ 2 + s : ℝ) : ℂ)) * (c * (2 * (a : ℂ))))
      = ((fun b : ℝ => P * Complex.exp (c * ((b ^ 2 + s : ℝ) : ℂ)))
          * fun a : ℝ => c * (2 * (a : ℂ)))
      from rfl, this.deriv]; ring

/-- **The Gaussian beam solves the paraxial equation** `∂²u/∂x² + ∂²u/∂y² − 2 i k ∂u/∂z = 0` at
every point where `q(z) = z + q₀ ≠ 0`. -/
theorem gaussianBeam_paraxial (k : ℝ) (q₀ : ℂ) (x y z : ℝ) (hq : (z : ℂ) + q₀ ≠ 0) :
    paraxialOp k (gaussianBeam k q₀) x y z = 0 := by
  set P : ℂ := ((z : ℂ) + q₀)⁻¹ with hP
  set c : ℂ := -(I * k / 2) * P with hc
  have hx : deriv (fun a => deriv (fun b => gaussianBeam k q₀ b y z) a) x
      = P * Complex.exp (c * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) * (c * 2 + (c * (2 * x)) ^ 2) :=
    deriv2_gauss P c (y ^ 2) x
  have hy : deriv (fun a => deriv (fun b => gaussianBeam k q₀ x b z) a) y
      = P * Complex.exp (c * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) * (c * 2 + (c * (2 * y)) ^ 2) := by
    have hfun : (fun b => gaussianBeam k q₀ x b z)
        = fun b : ℝ => P * Complex.exp (c * ((b ^ 2 + x ^ 2 : ℝ) : ℂ)) := by
      funext b; simp only [gaussianBeam, hP, hc]; rw [add_comm (x ^ 2)]
    rw [hfun, deriv2_gauss, add_comm (y ^ 2)]
  -- z-derivative via a complex derivative
  set r2 : ℂ := ((x ^ 2 + y ^ 2 : ℝ) : ℂ) with hr2
  have hpz : HasDerivAt (fun w : ℂ => (w + q₀)⁻¹) (-1 / ((z : ℂ) + q₀) ^ 2) (z : ℂ) := by
    have := (hasDerivAt_inv hq).comp (z : ℂ) ((hasDerivAt_id (z : ℂ)).add_const q₀)
    convert this using 1
    · rfl
    · ring
  have hez : HasDerivAt (fun w : ℂ => (w + q₀)⁻¹ * Complex.exp (-(I * k / 2) * (w + q₀)⁻¹ * r2))
      ((-1 / ((z : ℂ) + q₀) ^ 2) * Complex.exp (-(I * k / 2) * P * r2)
        + P * (Complex.exp (-(I * k / 2) * P * r2)
          * (-(I * k / 2) * (-1 / ((z : ℂ) + q₀) ^ 2) * r2)))
      (z : ℂ) := by
    have h2 := (((hpz.const_mul (-(I * k / 2))).mul_const r2).cexp)
    exact hpz.mul h2
  have hz : deriv (fun c => gaussianBeam k q₀ x y c) z
      = (-1 / ((z : ℂ) + q₀) ^ 2) * Complex.exp (-(I * k / 2) * P * r2)
        + P * (Complex.exp (-(I * k / 2) * P * r2)
          * (-(I * k / 2) * (-1 / ((z : ℂ) + q₀) ^ 2) * r2)) :=
    hez.comp_ofReal.deriv
  unfold paraxialOp
  rw [hx, hy, hz]
  have hP2 : (-1 / ((z : ℂ) + q₀) ^ 2) = -P ^ 2 := by rw [hP]; field_simp
  rw [hP2, hc]
  have hr : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by push_cast; ring
  generalize Complex.exp (-(I * k / 2) * P * r2) = E
  rw [hr2, hr]
  ring_nf


/-- For `Im q₀ > 0` (in particular the waist form `q₀ = i z_R`, `z_R > 0`) the Gaussian beam solves
the paraxial equation everywhere. -/
theorem gaussianBeam_paraxial_of_im_pos (k : ℝ) {q₀ : ℂ} (hq : 0 < q₀.im) (x y z : ℝ) :
    paraxialOp k (gaussianBeam k q₀) x y z = 0 := by
  refine gaussianBeam_paraxial k q₀ x y z fun h => ?_
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The complex beam parameter `q(z) = z + i z_R` of a beam whose waist is at `z = 0`. -/
noncomputable def beamParam (zR z : ℝ) : ℂ := (z : ℂ) + (zR : ℂ) * I

/-- The Rayleigh range `z_R = k w₀²/2` of a beam of waist `w₀` and wavenumber `k`. -/
noncomputable def rayleighRange (k w₀ : ℝ) : ℝ := k * w₀ ^ 2 / 2

/-- The beam radius `w(z) = w₀ √(1 + (z/z_R)²)`. -/
noncomputable def beamWidth (k w₀ z : ℝ) : ℝ := w₀ * Real.sqrt (1 + (z / rayleighRange k w₀) ^ 2)

/-- The wavefront radius of curvature `R(z) = z (1 + (z_R/z)²)` (meaningful for `z ≠ 0`). -/
noncomputable def curvatureRadius (k w₀ z : ℝ) : ℝ := z * (1 + (rayleighRange k w₀ / z) ^ 2)

/-- The Gouy phase `ψ(z) = arctan (z/z_R)`. -/
noncomputable def gouyPhase (k w₀ z : ℝ) : ℝ := Real.arctan (z / rayleighRange k w₀)

/-- With `k = 2π/λ`, the Rayleigh range is `z_R = π w₀²/λ`. -/
theorem rayleighRange_wavelength {k w₀ lam : ℝ} (hlam : lam ≠ 0) (hk : k = 2 * Real.pi / lam) :
    rayleighRange k w₀ = Real.pi * w₀ ^ 2 / lam := by
  subst hk; unfold rayleighRange; field_simp

/-- `z_R > 0` for `k, w₀ > 0`. -/
lemma rayleighRange_pos {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) : 0 < rayleighRange k w₀ := by
  unfold rayleighRange; positivity

/-- `w(z)² = w₀² (1 + z²/z_R²)`. -/
theorem beamWidth_sq {k w₀ : ℝ} (z : ℝ) :
    beamWidth k w₀ z ^ 2 = w₀ ^ 2 * (1 + z ^ 2 / rayleighRange k w₀ ^ 2) := by
  unfold beamWidth
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]

/-- `w(z) > 0` for `w₀ > 0`. -/
lemma beamWidth_pos {k w₀ : ℝ} (hw₀ : 0 < w₀) (z : ℝ) : 0 < beamWidth k w₀ z := by
  unfold beamWidth; positivity

/-- `|q(z)|² = z² + z_R²`. -/
lemma normSq_beamParam (zR z : ℝ) : normSq (beamParam zR z) = z ^ 2 + zR ^ 2 := by
  simp [beamParam, normSq_apply]; ring

/-- `Re (1/q(z)) = z/(z² + z_R²)`. -/
lemma re_inv_beamParam (zR z : ℝ) : ((beamParam zR z)⁻¹).re = z / (z ^ 2 + zR ^ 2) := by
  rw [inv_re, normSq_beamParam]; simp [beamParam]

/-- `Im (1/q(z)) = −z_R/(z² + z_R²)`. -/
lemma im_inv_beamParam (zR z : ℝ) : ((beamParam zR z)⁻¹).im = -zR / (z ^ 2 + zR ^ 2) := by
  rw [inv_im, normSq_beamParam]; simp [beamParam, neg_div]

/-- **Kogelnik's decomposition** `1/q(z) = 1/R(z) − 2i/(k w(z)²)` for `z ≠ 0`. -/
theorem inv_beamParam {k w₀ z : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (hz : z ≠ 0) :
    (beamParam (rayleighRange k w₀) z)⁻¹
      = ((curvatureRadius k w₀ z)⁻¹ : ℝ) - I * ((2 / (k * beamWidth k w₀ z ^ 2) : ℝ) : ℂ) := by
  have hzR := rayleighRange_pos hk hw₀
  have hkw : k * w₀ ^ 2 = 2 * rayleighRange k w₀ := by unfold rayleighRange; ring
  have hw2 := beamWidth_sq (k := k) (w₀ := w₀) z
  have hR : curvatureRadius k w₀ z = z * (1 + (rayleighRange k w₀ / z) ^ 2) := rfl
  generalize rayleighRange k w₀ = zR at *
  generalize beamWidth k w₀ z = w at *
  generalize curvatureRadius k w₀ z = R at *
  subst hR
  apply Complex.ext
  · rw [re_inv_beamParam]
    simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero]
    field_simp
  · rw [im_inv_beamParam]
    simp only [sub_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, zero_mul, one_mul, zero_add,
      zero_sub]
    rw [hw2]
    have hk' : k = 2 * zR / w₀ ^ 2 := by field_simp; linarith
    subst hk'
    field_simp; ring

/-- **Kogelnik's decomposition, wavelength form** `1/q(z) = 1/R(z) − iλ/(π w(z)²)` with `k = 2π/λ`,
`z ≠ 0`. -/
theorem inv_beamParam_wavelength {k w₀ lam z : ℝ} (hlam : 0 < lam) (hk : k = 2 * Real.pi / lam)
    (hw₀ : 0 < w₀) (hz : z ≠ 0) :
    (beamParam (rayleighRange k w₀) z)⁻¹ = ((curvatureRadius k w₀ z)⁻¹ : ℝ)
      - I * ((lam / (Real.pi * beamWidth k w₀ z ^ 2) : ℝ) : ℂ) := by
  have hkpos : 0 < k := by rw [hk]; positivity
  rw [inv_beamParam hkpos hw₀ hz]
  congr 3
  have := beamWidth_pos (k := k) hw₀ z
  rw [hk]; field_simp

/-- **Width and curvature from the beam parameter.** If real `w > 0` and `R ≠ 0` satisfy `1/q(z) =
1/R − iλ/(π w²)` (with `z_R = k w₀²/2`, `k = 2π/λ`), then `w² = w₀² (1 + z²/z_R²)` and `R = z (1 +
z_R²/z²)`. -/
theorem beamWidth_curvature_of_inv {k w₀ lam z w R : ℝ} (hlam : 0 < lam)
    (hk : k = 2 * Real.pi / lam) (hw₀ : 0 < w₀) (hw : 0 < w) (hR : R ≠ 0)
    (hinv : (beamParam (rayleighRange k w₀) z)⁻¹
      = ((R⁻¹ : ℝ) : ℂ) - I * ((lam / (Real.pi * w ^ 2) : ℝ) : ℂ)) :
    w ^ 2 = w₀ ^ 2 * (1 + z ^ 2 / rayleighRange k w₀ ^ 2)
      ∧ R = z * (1 + (rayleighRange k w₀ / z) ^ 2) := by
  have hkpos : 0 < k := by rw [hk]; positivity
  have hzR := rayleighRange_pos hkpos hw₀
  have hzRl : rayleighRange k w₀ = Real.pi * w₀ ^ 2 / lam := rayleighRange_wavelength hlam.ne' hk
  have hre := congrArg Complex.re hinv
  have him := congrArg Complex.im hinv
  rw [re_inv_beamParam] at hre
  rw [im_inv_beamParam] at him
  simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero] at hre
  simp only [sub_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, zero_mul, one_mul, zero_add,
    zero_sub] at him
  generalize rayleighRange k w₀ = zR at *
  have hz : z ≠ 0 := by
    rintro rfl; simp at hre; exact hR hre.symm
  have hD : 0 < z ^ 2 + zR ^ 2 := by positivity
  subst hzRl
  constructor
  · field_simp at him ⊢
    nlinarith [him]
  · field_simp at hre ⊢
    linarith [hre]

/-- **Amplitude and Gouy phase of `1/q`:** `i z_R / q(z) = (w₀/w(z)) e^{iψ(z)}`, `ψ = arctan
(z/z_R)`. -/
theorem rayleigh_mul_inv_beamParam {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (z : ℝ) :
    (rayleighRange k w₀ : ℂ) * I * (beamParam (rayleighRange k w₀) z)⁻¹
      = ((w₀ / beamWidth k w₀ z : ℝ) : ℂ) * Complex.exp ((gouyPhase k w₀ z : ℂ) * I) := by
  have hzR := rayleighRange_pos hk hw₀
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + (z / rayleighRange k w₀) ^ 2 by positivity)
  have hspos : 0 < Real.sqrt (1 + (z / rayleighRange k w₀) ^ 2) := by positivity
  apply Complex.ext
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re, gouyPhase, Real.cos_arctan, beamWidth]
    have : ((rayleighRange k w₀ : ℂ) * I * (beamParam (rayleighRange k w₀) z)⁻¹).re
        = -rayleighRange k w₀ * ((beamParam (rayleighRange k w₀) z)⁻¹).im := by
      simp [mul_re, mul_im]
    rw [this, im_inv_beamParam]
    generalize Real.sqrt (1 + (z / rayleighRange k w₀) ^ 2) = s at *
    generalize rayleighRange k w₀ = zR at *
    field_simp
    field_simp at hs
    nlinarith [hs]
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im, gouyPhase, Real.sin_arctan, beamWidth]
    have : ((rayleighRange k w₀ : ℂ) * I * (beamParam (rayleighRange k w₀) z)⁻¹).im
        = rayleighRange k w₀ * ((beamParam (rayleighRange k w₀) z)⁻¹).re := by
      simp [mul_re, mul_im]
    rw [this, re_inv_beamParam]
    generalize Real.sqrt (1 + (z / rayleighRange k w₀) ^ 2) = s at *
    generalize rayleighRange k w₀ = zR at *
    field_simp
    field_simp at hs
    linear_combination z * hs

/-- The Gouy phase lies in `(−π/2, π/2)`. -/
lemma gouyPhase_mem {k w₀ : ℝ} (z : ℝ) :
    gouyPhase k w₀ z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

private lemma arg_real_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [arg_ofReal_mul hr, exp_mul_I, arg_cos_add_sin_mul_I hθ]

/-- **Gouy phase:** `arg (i z_R / q(z)) = arctan (z/z_R)`. -/
theorem arg_rayleigh_mul_inv_beamParam {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (z : ℝ) :
    Complex.arg ((rayleighRange k w₀ : ℂ) * I * (beamParam (rayleighRange k w₀) z)⁻¹)
      = gouyPhase k w₀ z := by
  rw [rayleigh_mul_inv_beamParam hk hw₀]
  have := gouyPhase_mem (k := k) (w₀ := w₀) z
  exact arg_real_mul_exp (div_pos hw₀ (beamWidth_pos hw₀ z))
    ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2, Real.pi_pos]⟩

/-- **Gouy phase of `1/q`:** `arg (1/q(z)) = arctan (z/z_R) − π/2`. -/
theorem arg_inv_beamParam {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (z : ℝ) :
    Complex.arg (beamParam (rayleighRange k w₀) z)⁻¹ = gouyPhase k w₀ z - Real.pi / 2 := by
  have hzR := rayleighRange_pos hk hw₀
  have h := rayleigh_mul_inv_beamParam hk hw₀ z
  have heq : (beamParam (rayleighRange k w₀) z)⁻¹
      = ((w₀ / beamWidth k w₀ z / rayleighRange k w₀ : ℝ) : ℂ)
        * Complex.exp (((gouyPhase k w₀ z - Real.pi / 2 : ℝ) : ℂ) * I) := by
    have hI : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    rw [sub_eq_add_neg, ofReal_add, add_mul, Complex.exp_add, hI, ← mul_assoc, ofReal_div,
      ← mul_div_right_comm, ← h]
    have : (rayleighRange k w₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hzR.ne'
    field_simp
    ring_nf; rw [I_sq]; ring
  rw [heq]
  have := gouyPhase_mem (k := k) (w₀ := w₀) z
  exact arg_real_mul_exp (div_pos (div_pos hw₀ (beamWidth_pos hw₀ z)) hzR)
    ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2, Real.pi_pos]⟩

/-- **Closed form of the fundamental Gaussian beam** (waist `w₀` at `z = 0`): `i z_R · u(x, y, z) =
(w₀/w(z)) exp(−(x²+y²)/w(z)²) · exp(i (ψ(z) − k (x²+y²) z / (2 (z² + z_R²))))`; for `z ≠ 0` the last
term is `k (x²+y²)/(2R(z))`. -/
theorem gaussianBeam_eq {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (x y z : ℝ) :
    (rayleighRange k w₀ : ℂ) * I * gaussianBeam k ((rayleighRange k w₀ : ℂ) * I) x y z
      = ((w₀ / beamWidth k w₀ z * Real.exp (-(x ^ 2 + y ^ 2) / beamWidth k w₀ z ^ 2) : ℝ) : ℂ)
        * Complex.exp (((gouyPhase k w₀ z
            - k * (x ^ 2 + y ^ 2) * z / (2 * (z ^ 2 + rayleighRange k w₀ ^ 2)) : ℝ) : ℂ) * I) := by
  have hzR := rayleighRange_pos hk hw₀
  have hq : (z : ℂ) + (rayleighRange k w₀ : ℂ) * I = beamParam (rayleighRange k w₀) z := rfl
  have hexp : -(I * k / 2) * (beamParam (rayleighRange k w₀) z)⁻¹ * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)
      = ((-(x ^ 2 + y ^ 2) / beamWidth k w₀ z ^ 2 : ℝ) : ℂ)
        + (((-(k * (x ^ 2 + y ^ 2) * z / (2 * (z ^ 2 + rayleighRange k w₀ ^ 2)))) : ℝ) : ℂ)
          * I := by
    have hre := re_inv_beamParam (rayleighRange k w₀) z
    have him := im_inv_beamParam (rayleighRange k w₀) z
    have hw2 := beamWidth_sq (k := k) (w₀ := w₀) z
    have hkw : k * w₀ ^ 2 = 2 * rayleighRange k w₀ := by unfold rayleighRange; ring
    have hwpos := beamWidth_pos (k := k) hw₀ z
    generalize (beamParam (rayleighRange k w₀) z)⁻¹ = p at *
    generalize beamWidth k w₀ z = w at *
    generalize rayleighRange k w₀ = zR at *
    have hD : 0 < z ^ 2 + zR ^ 2 := by positivity
    apply Complex.ext
    · simp only [mul_re, mul_im, neg_re, neg_im, div_re, div_im, I_re, I_im, ofReal_re, ofReal_im,
        add_re, hre, him]
      norm_num
      rw [hw2]
      have hk' : k = 2 * zR / w₀ ^ 2 := by field_simp; linarith
      subst hk'
      field_simp; ring
    · simp only [mul_re, mul_im, neg_re, neg_im, div_re, div_im, I_re, I_im, ofReal_re, ofReal_im,
        add_im, hre, him]
      norm_num
      field_simp; ring
  unfold gaussianBeam
  rw [hq, hexp, Complex.exp_add, ← ofReal_exp, ← mul_assoc, rayleigh_mul_inv_beamParam hk hw₀]
  rw [ofReal_mul, sub_eq_add_neg, ofReal_add, add_mul, Complex.exp_add]
  ring

/-- **Transverse profile:** `|u(x, y, z)| = (w₀/w(z)) / z_R · exp(−(x²+y²)/w(z)²)`. -/
theorem norm_gaussianBeam {k w₀ : ℝ} (hk : 0 < k) (hw₀ : 0 < w₀) (x y z : ℝ) :
    ‖gaussianBeam k ((rayleighRange k w₀ : ℂ) * I) x y z‖
      = w₀ / beamWidth k w₀ z / rayleighRange k w₀
        * Real.exp (-(x ^ 2 + y ^ 2) / beamWidth k w₀ z ^ 2) := by
  have hzR := rayleighRange_pos hk hw₀
  have h := congrArg norm (gaussianBeam_eq hk hw₀ x y z)
  rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hzR.le, mul_one, mul_one,
    Real.norm_of_nonneg (by have := beamWidth_pos (k := k) hw₀ z; positivity)] at h
  have h' : ‖gaussianBeam k ((rayleighRange k w₀ : ℂ) * I) x y z‖
      = (w₀ / beamWidth k w₀ z * Real.exp (-(x ^ 2 + y ^ 2) / beamWidth k w₀ z ^ 2))
        / rayleighRange k w₀ := by
    rw [← h]; field_simp
  rw [h']; ring

/-! ### ABCD law -/

/-- The ABCD (Möbius) map of a ray matrix `M = [[A, B], [C, D]]` on the beam parameter: `q ↦ (A q +
B)/(C q + D)` (Lean's `x/0 = 0` when the denominator vanishes). -/
noncomputable def abcd (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * q + M 0 1) / ((M 1 0 : ℂ) * q + M 1 1)

/-- The ray matrix `[[1, d], [0, 1]]` of free propagation over a distance `d`. -/
noncomputable def freeSpace (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, d; 0, 1]

/-- The ray matrix `[[1, 0], [−1/f, 1]]` of a thin lens of focal length `f`. -/
noncomputable def thinLens (f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -f⁻¹, 1]

/-- The identity matrix acts trivially. -/
theorem abcd_one (q : ℂ) : abcd 1 q = q := by simp [abcd]

/-- **Composition law:** the map of `M₁ M₂` is the map of `M₁` after the map of `M₂`, whenever the
denominator `C₂ q + D₂` of the first step does not vanish. -/
theorem abcd_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) {q : ℂ}
    (hden : (M₂ 1 0 : ℂ) * q + M₂ 1 1 ≠ 0) :
    abcd (M₁ * M₂) q = abcd M₁ (abcd M₂ q) := by
  unfold abcd
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ofReal_add, ofReal_mul]
  generalize (M₁ 0 0 : ℂ) = a₁ at *
  generalize (M₁ 0 1 : ℂ) = b₁ at *
  generalize (M₁ 1 0 : ℂ) = c₁ at *
  generalize (M₁ 1 1 : ℂ) = d₁ at *
  generalize (M₂ 0 0 : ℂ) = a₂ at *
  generalize (M₂ 0 1 : ℂ) = b₂ at *
  generalize (M₂ 1 0 : ℂ) = c₂ at *
  generalize (M₂ 1 1 : ℂ) = d₂ at *
  rw [eq_comm, ← mul_div_mul_right _ _ hden]
  congr 1
  · rw [add_mul, mul_assoc a₁, div_mul_cancel₀ _ hden]; ring
  · rw [add_mul, mul_assoc c₁, div_mul_cancel₀ _ hden]; ring

/-- Products of unit-determinant ray matrices have unit determinant. -/
theorem det_mul_eq_one {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : M₁.det = 1) (h₂ : M₂.det = 1) :
    (M₁ * M₂).det = 1 := by rw [Matrix.det_mul, h₁, h₂, one_mul]

/-- Free propagation has unit determinant. -/
theorem det_freeSpace (d : ℝ) : (freeSpace d).det = 1 := by simp [freeSpace, Matrix.det_fin_two_of]

/-- A thin lens has unit determinant. -/
theorem det_thinLens (f : ℝ) : (thinLens f).det = 1 := by simp [thinLens, Matrix.det_fin_two_of]

/-- `Im ((A q + B)/(C q + D)) = det M · Im q / |C q + D|²` for every real matrix. -/
theorem im_abcd (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℂ) :
    (abcd M q).im = M.det * q.im / normSq ((M 1 0 : ℂ) * q + M 1 1) := by
  rw [abcd, div_im, Matrix.det_fin_two]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
]
  rw [div_sub_div_same]
  congr 1; ring

/-- For a real matrix of determinant 1 and `Im q > 0`, the denominator `C q + D` is nonzero. -/
theorem abcd_denom_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {q : ℂ}
    (hq : 0 < q.im) : (M 1 0 : ℂ) * q + M 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  rcases him with hC | hq0
  · rw [hC] at hre; simp at hre
    rw [Matrix.det_fin_two, hC, hre] at hdet; simp at hdet
  · linarith

/-- **Real determinant-one ray matrices preserve `Im q > 0`.** -/
theorem im_abcd_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {q : ℂ} (hq : 0 < q.im) :
    0 < (abcd M q).im := by
  rw [im_abcd, hdet, one_mul]
  exact div_pos hq (normSq_pos.mpr (abcd_denom_ne_zero hdet hq))

/-- **Group action on the upper half plane:** for `det M₂ = 1` and `Im q > 0` the composition law
holds with no further condition. -/
theorem abcd_mul_of_det (M₁ : Matrix (Fin 2) (Fin 2) ℝ) {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M₂.det = 1) {q : ℂ} (hq : 0 < q.im) :
    abcd (M₁ * M₂) q = abcd M₁ (abcd M₂ q) :=
  abcd_mul M₁ M₂ (abcd_denom_ne_zero hdet hq)

/-- **A Gaussian beam stays Gaussian:** a real determinant-one system maps a beam parameter `z + i
z_R` (`z_R > 0`) to a beam parameter `z' + i z_R'` with `z_R' > 0`. -/
theorem abcd_beamParam {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {zR : ℝ} (hzR : 0 < zR)
    (z : ℝ) : ∃ zR' z' : ℝ, 0 < zR' ∧ abcd M (beamParam zR z) = beamParam zR' z' := by
  refine ⟨(abcd M (beamParam zR z)).im, (abcd M (beamParam zR z)).re,
    im_abcd_pos hdet (by simpa [beamParam] using hzR), ?_⟩
  apply Complex.ext <;> simp [beamParam]

/-- Free propagation adds the distance: `q ↦ q + d`. -/
theorem abcd_freeSpace (d : ℝ) (q : ℂ) : abcd (freeSpace d) q = q + d := by
  simp [abcd, freeSpace]

/-- Free propagation over `d` sends `q(z)` to `q(z + d)`. -/
theorem abcd_freeSpace_beamParam (d zR z : ℝ) :
    abcd (freeSpace d) (beamParam zR z) = beamParam zR (z + d) := by
  rw [abcd_freeSpace, beamParam, beamParam]; push_cast; ring

/-- **ABCD law for free propagation, at field level:** the beam with parameter `[[1, d], [0, 1]] ·
q₀` is the beam with parameter `q₀` shifted by `d` along the axis. -/
theorem gaussianBeam_freeSpace (k d : ℝ) (q₀ : ℂ) (x y z : ℝ) :
    gaussianBeam k (abcd (freeSpace d) q₀) x y z = gaussianBeam k q₀ x y (z + d) := by
  rw [abcd_freeSpace]; unfold gaussianBeam; push_cast; ring_nf

/-- **Thin-lens law:** `1/q' = 1/q − 1/f` for `q ≠ 0`. -/
theorem inv_abcd_thinLens (f : ℝ) {q : ℂ} (hq : q ≠ 0) :
    (abcd (thinLens f) q)⁻¹ = q⁻¹ - (f : ℂ)⁻¹ := by
  simp only [abcd, thinLens, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [inv_div]
  by_cases hf : (f : ℂ) = 0
  · simp [hf]
  · field_simp
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    linear_combination ((f : ℂ) - q) * hqq

/-- The Gaussian transverse factor `exp(−i k (x² + y²)/(2q))`. -/
noncomputable def gaussProfile (k : ℝ) (q : ℂ) (x y : ℝ) : ℂ :=
  Complex.exp (-(I * k / 2) * q⁻¹ * ((x ^ 2 + y ^ 2 : ℝ) : ℂ))

/-- The thin-lens phase screen `exp(i k (x² + y²)/(2f))` (paraxial transmission of a thin lens of
focal length `f`, carrier `e^{i(ωt − kz)}`); an input of the model, not derived here. -/
noncomputable def lensTransmission (k f x y : ℝ) : ℂ :=
  Complex.exp ((I * k / 2) * (f : ℂ)⁻¹ * ((x ^ 2 + y ^ 2 : ℝ) : ℂ))

/-- **ABCD law for a thin lens, at field level:** the lens phase screen turns the Gaussian factor
with parameter `q` into the Gaussian factor with parameter `[[1, 0], [−1/f, 1]] · q`. -/
theorem lensTransmission_mul_gaussProfile (k f : ℝ) {q : ℂ} (hq : q ≠ 0) (x y : ℝ) :
    lensTransmission k f x y * gaussProfile k q x y = gaussProfile k (abcd (thinLens f) q) x y := by
  unfold lensTransmission gaussProfile
  rw [inv_abcd_thinLens f hq, ← Complex.exp_add]
  congr 1; ring

/-- The beam is `1/q(z)` times the Gaussian factor of `q(z)`. -/
theorem gaussianBeam_eq_gaussProfile (k : ℝ) (q₀ : ℂ) (x y z : ℝ) :
    gaussianBeam k q₀ x y z = ((z : ℂ) + q₀)⁻¹ * gaussProfile k ((z : ℂ) + q₀) x y := rfl

end Coelestis.Electromagnetism
