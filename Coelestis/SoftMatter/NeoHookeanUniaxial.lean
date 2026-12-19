import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PS-12 · Neo-Hookean rubber in incompressible uniaxial extension

**Theory.** The affine/phantom network models (PS-12) give the neo-Hookean strain-energy density
`W = (G/2)(λ₁² + λ₂² + λ₃² − 3)` of an incompressible rubber with shear modulus `G`, where `λᵢ`
are the principal stretches. In uniaxial extension with stretch `λ` along the axis and traction-free
lateral faces, incompressibility `λ₁λ₂λ₃ = 1` and symmetry give `λ₂ = λ₃ = λ^{−1/2}`, so
`W(λ) = (G/2)(λ² + 2/λ − 3)`.
* Nominal (engineering) stress `P = dW/dλ = G(λ − λ⁻²)`.
* True (Cauchy) stress `σ = λP = G(λ² − λ⁻¹)`; equivalently, with the Cauchy stresses
  `σᵢ = Gλᵢ² − p` of an incompressible neo-Hookean solid and a free lateral face `σ₂ = 0`, the
  pressure is `p = G/λ` and `σ₁ = G(λ² − λ⁻¹)`.
* Small strain: `P(1) = 0` and `dP/dλ (1) = 3G`, the Young modulus of an incompressible solid
  with shear modulus `G`.

**Setting.** Real stretch `λ > 0` (hypothesis `hPos`); the transverse stretch is written
`1/√λ`. `G` is any real (no sign is needed for these identities). The nominal stress is the
derivative of the energy along the incompressible uniaxial path, i.e. the work-conjugate of `λ`
per unit reference volume; the Cauchy relation `σᵢ = Gλᵢ² − p` is taken as a hypothesis.

**Version.** Isotropic incompressible neo-Hookean material, homogeneous uniaxial deformation.

**Proof sketch.** `(1/√λ)² = 1/λ` for `λ > 0`; the energy agrees with `(G/2)(λ² + 2/λ − 3)` on the
open half-line, so derivatives are computed from that form; the rest is field algebra.

**Not covered.** Mooney–Rivlin and other strain-energy functions, compressibility, finite-extensibility
(Langevin/Gent) corrections, equibiaxial and pure-shear tests, the derivation of `σᵢ = Gλᵢ² − p`
from the constitutive law, and the microscopic value of `G` (PS-12, PS-25).

Catalogue id: PS-12 (extension). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Neo-Hookean strain-energy density `(G/2)(λ₁² + λ₂² + λ₃² − 3)`. -/
noncomputable def neoHookeanEnergy (G l₁ l₂ l₃ : ℝ) : ℝ :=
  G / 2 * (l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2 - 3)

/-- Transverse stretch `λ^{−1/2}` of incompressible uniaxial extension. -/
noncomputable def uniaxialTransverseStretch (l : ℝ) : ℝ := 1 / Real.sqrt l

/-- Neo-Hookean energy along the incompressible uniaxial path `(λ, λ^{−1/2}, λ^{−1/2})`. -/
noncomputable def neoHookeanUniaxialEnergy (G l : ℝ) : ℝ :=
  neoHookeanEnergy G l (uniaxialTransverseStretch l) (uniaxialTransverseStretch l)

/-- Nominal stress `G(λ − λ⁻²)` of neo-Hookean uniaxial extension. -/
noncomputable def neoHookeanNominalStress (G l : ℝ) : ℝ := G * (l - 1 / l ^ 2)

private theorem transverse_sq {l : ℝ} (hPos : 0 < l) :
    uniaxialTransverseStretch l ^ 2 = 1 / l := by
  unfold uniaxialTransverseStretch
  rw [div_pow, one_pow, Real.sq_sqrt hPos.le]

/-- The uniaxial path is volume preserving: `λ · λ^{−1/2} · λ^{−1/2} = 1`. -/
theorem uniaxial_incompressible {l : ℝ} (hPos : 0 < l) :
    l * uniaxialTransverseStretch l * uniaxialTransverseStretch l = 1 := by
  rw [mul_assoc, ← sq, transverse_sq hPos]
  field_simp

/-- Energy along the uniaxial path: `W(λ) = (G/2)(λ² + 2/λ − 3)`. -/
theorem neoHookeanUniaxialEnergy_eq (G : ℝ) {l : ℝ} (hPos : 0 < l) :
    neoHookeanUniaxialEnergy G l = G / 2 * (l ^ 2 + 2 / l - 3) := by
  unfold neoHookeanUniaxialEnergy neoHookeanEnergy
  rw [transverse_sq hPos]
  ring

/-- **Nominal stress.** `dW/dλ = G(λ − λ⁻²)` along the incompressible uniaxial path. -/
theorem hasDerivAt_neoHookeanUniaxialEnergy (G : ℝ) {l : ℝ} (hPos : 0 < l) :
    HasDerivAt (neoHookeanUniaxialEnergy G) (neoHookeanNominalStress G l) l := by
  have hne : l ≠ 0 := hPos.ne'
  have hclosed : HasDerivAt (fun x : ℝ => G / 2 * (x ^ 2 + 2 / x - 3))
      (G / 2 * (2 * l + 2 * (-(1 / l ^ 2)))) l := by
    have hinv : HasDerivAt (fun x : ℝ => 2 / x) (2 * (-(l ^ 2)⁻¹)) l := by
      have := (hasDerivAt_inv hne).const_mul 2
      simpa [div_eq_mul_inv] using this
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * l) l := by
      simpa using hasDerivAt_pow 2 l
    have := HasDerivAt.const_mul (G / 2) ((h2.add hinv).sub_const 3)
    simpa [one_div] using this
  have heq : (fun x : ℝ => G / 2 * (x ^ 2 + 2 / x - 3)) =ᶠ[nhds l]
      neoHookeanUniaxialEnergy G := by
    filter_upwards [lt_mem_nhds hPos] with x hx
    rw [neoHookeanUniaxialEnergy_eq G hx]
  have hval : G / 2 * (2 * l + 2 * (-(1 / l ^ 2))) = neoHookeanNominalStress G l := by
    unfold neoHookeanNominalStress; ring
  rw [← hval]
  exact hclosed.congr_of_eventuallyEq heq.symm

/-- **True stress.** `σ = λ P = G(λ² − λ⁻¹)`. -/
theorem neoHookean_true_stress (G : ℝ) {l : ℝ} (hPos : 0 < l) :
    l * neoHookeanNominalStress G l = G * (l ^ 2 - 1 / l) := by
  unfold neoHookeanNominalStress
  field_simp

/-- **True stress from the traction-free lateral face.** If the Cauchy stresses are
`σ₁ = Gλ² − p` and `σ₂ = G(λ^{−1/2})² − p` with `σ₂ = 0`, then `σ₁ = G(λ² − λ⁻¹)`. -/
theorem neoHookean_true_stress_of_traction_free {G l p σ₁ : ℝ} (hPos : 0 < l)
    (hAxial : σ₁ = G * l ^ 2 - p)
    (hLateralFree : G * uniaxialTransverseStretch l ^ 2 - p = 0) :
    σ₁ = G * (l ^ 2 - 1 / l) := by
  rw [transverse_sq hPos] at hLateralFree
  rw [hAxial]
  linarith

/-- **Small-strain limit.** The reference state is stress free, and the initial slope of the
nominal stress is `3G` (Young modulus of an incompressible solid). -/
theorem neoHookean_young_modulus (G : ℝ) :
    neoHookeanNominalStress G 1 = 0 ∧
      HasDerivAt (neoHookeanNominalStress G) (3 * G) 1 := by
  refine ⟨by simp [neoHookeanNominalStress], ?_⟩
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * (1 : ℝ)) / ((1 : ℝ) ^ 2) ^ 2) 1 := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    exact h2.inv (by norm_num)
  have := HasDerivAt.const_mul G (HasDerivAt.sub (hasDerivAt_id (1 : ℝ)) hinv)
  unfold neoHookeanNominalStress
  convert this using 1
  · ext x; simp [one_div]
  · norm_num; ring

end Coelestis.SoftMatter
