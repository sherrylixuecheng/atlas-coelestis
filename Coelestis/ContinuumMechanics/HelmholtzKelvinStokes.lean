import Coelestis.ContinuumMechanics.HelmholtzEulerVorticity
import ContinuumMechanics.Fluids.Ideal

/-!
# FL-07 · Helmholtz's second theorem by the Kelvin + Stokes route

**Theory.** The classical proof of Helmholtz's second vortex theorem: by Stokes' theorem the
vorticity flux through a surface equals the circulation around its boundary, and by Kelvin's
circulation theorem (FL-08, imported from lean-mechanics) the circulation around a material loop
is constant. `HelmholtzEulerVorticity` proves flux constancy by the Cauchy/Alfvén route instead;
this module supplies the Stokes step and the Kelvin route.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹, flow map `X` of class C²
with `∂ₜX = U(t, X)`. Vorticity is the curl of the spatial Jacobian (`eulerVorticity`). Surfaces
are C² label maps; flux is the iterated parameter integral of `det[∇×u, ∂ᵤS, ∂ᵥS]`. For the
Kelvin step the acceleration is a gradient, `Dv/Dt = −∇h` with each `h(t, ·)` differentiable,
in the vendored form `accel v = −grad h` of FL-08.

**Derived here.**
* `stokes_rectangle`: Stokes' theorem on a rectangle of labels, from Mathlib's divergence
  theorem on a box (`integral2_divergence_prod_of_hasFDerivAt`), the pointwise identity
  `∂ₓ(u·∂ᵧS) − ∂ᵧ(u·∂ₓS) = det[∇×u, ∂ₓS, ∂ᵧS]` and symmetry of second derivatives of `S`.
* `stokes_disk`: the disk case for a polar chart (`2π`-periodic edges cancel, the centre edge
  has zero length).
* `material_disk_flux_eq_circulation`: the vorticity flux through the transported disk patch
  equals FL-08's circulation around its material boundary loop.
* `helmholtz_disk_flux_via_kelvin`: flux constancy through transported disk patches, from Stokes
  plus FL-08's `circulation_const`.
* `euler_accel_eq_neg_grad`: the Euler hypothesis `hEuler` of `HelmholtzEulerVorticity` gives
  FL-08's `accel v = −grad h` with `h = Q(t, ·)`.
* `helmholtz_disk_flux_of_euler` (headline): the Kelvin + Stokes route in the Euler form used
  throughout FL-07; only C¹ velocity and differentiable `Q` are needed.

**Not covered.** Existence or regularity of Euler solutions and of the flow map (here
hypotheses; see `HelmholtzLagrangianFlow` for the derived flow, which is not jointly C²);
general embedded surfaces with several boundary components; surfaces other than disk patches
(the square patches of `HelmholtzEulerVorticity` are not closed by a single loop).

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Set Real
open scoped Matrix

local notation "R3" => (Fin 3 → ℝ)

private lemma curl_frame_identity (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : R3) :
    (A *ᵥ a) ⬝ᵥ b - (A *ᵥ b) ⬝ᵥ a = (materialFluxFrame (cartesianCurl A) a b).det := by
  simp [Matrix.det_fin_three, materialFluxFrame, cartesianCurl, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

private lemma line_fst (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (q : ℝ × ℝ) :
    HasDerivAt (fun x => S (x, q.2)) (fderiv ℝ S q (1, 0)) q.1 :=
  (hS q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))

private lemma line_snd (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (q : ℝ × ℝ) :
    HasDerivAt (fun y => S (q.1, y)) (fderiv ℝ S q (0, 1)) q.2 :=
  (hS q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))

private lemma stokes_density (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
    (hS : ContDiff ℝ 2 S) (q : ℝ × ℝ) :
    HasDerivAt (fun x => u (S (x, q.2)) ⬝ᵥ fderiv ℝ S (x, q.2) (0, 1))
        (fderiv ℝ u (S q) (fderiv ℝ S q (1, 0)) ⬝ᵥ fderiv ℝ S q (0, 1) +
          u (S q) ⬝ᵥ fderiv ℝ (fderiv ℝ S) q (1, 0) (0, 1)) q.1 ∧
    HasDerivAt (fun y => u (S (q.1, y)) ⬝ᵥ fderiv ℝ S (q.1, y) (1, 0))
        (fderiv ℝ u (S q) (fderiv ℝ S q (0, 1)) ⬝ᵥ fderiv ℝ S q (1, 0) +
          u (S q) ⬝ᵥ fderiv ℝ (fderiv ℝ S) q (0, 1) (1, 0)) q.2 := by
  have hSd : Differentiable ℝ S := hS.differentiable (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) q) q :=
    ((hS.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q).hasFDerivAt
  have c1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
  have c2 : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
  constructor
  · have hus : HasDerivAt (fun x => u (S (x, q.2)))
        (fderiv ℝ u (S q) (fderiv ℝ S q (1, 0))) q.1 :=
      (hud (S q)).hasFDerivAt.comp_hasDerivAt q.1 (line_fst S hSd q)
    have hd0 : HasDerivAt (fun x => fderiv ℝ S (x, q.2))
        (fderiv ℝ (fderiv ℝ S) q (1, 0)) q.1 := hD2.comp_hasDerivAt q.1 c1
    have hd : HasDerivAt (fun x => fderiv ℝ S (x, q.2) (0, 1))
        (fderiv ℝ (fderiv ℝ S) q (1, 0) (0, 1)) q.1 := by
      have h := hd0.clm_apply (hasDerivAt_const q.1 ((0 : ℝ), (1 : ℝ)))
      rw [ContinuousLinearMap.map_zero, add_zero] at h
      exact h
    exact ContinuumMechanics.Fluids.hasDerivAt_dotProduct hus hd
  · have hus : HasDerivAt (fun y => u (S (q.1, y)))
        (fderiv ℝ u (S q) (fderiv ℝ S q (0, 1))) q.2 :=
      (hud (S q)).hasFDerivAt.comp_hasDerivAt q.2 (line_snd S hSd q)
    have hd0 : HasDerivAt (fun y => fderiv ℝ S (q.1, y))
        (fderiv ℝ (fderiv ℝ S) q (0, 1)) q.2 := hD2.comp_hasDerivAt q.2 c2
    have hd : HasDerivAt (fun y => fderiv ℝ S (q.1, y) (1, 0))
        (fderiv ℝ (fderiv ℝ S) q (0, 1) (1, 0)) q.2 := by
      have h := hd0.clm_apply (hasDerivAt_const q.2 ((1 : ℝ), (0 : ℝ)))
      rw [ContinuousLinearMap.map_zero, add_zero] at h
      exact h
    exact ContinuumMechanics.Fluids.hasDerivAt_dotProduct hus hd

/-- **Stokes' theorem on a rectangle of labels.** For a C¹ field `u` on ℝ³ and a C² map
`S : ℝ² → ℝ³`, the signed flux of `∇ × u` through `S([a₁, b₁] × [a₂, b₂])` equals the line
integral of `u` around the image of the boundary (four sides, counter-clockwise). -/
theorem stokes_rectangle (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
    (hS : ContDiff ℝ 2 S) (a₁ b₁ a₂ b₂ : ℝ) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂,
      (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (x, y)))))
        (fderiv ℝ S (x, y) (1, 0)) (fderiv ℝ S (x, y) (0, 1))).det) =
      (∫ x in a₁..b₁, u (S (x, a₂)) ⬝ᵥ fderiv ℝ S (x, a₂) (1, 0)) -
        (∫ x in a₁..b₁, u (S (x, b₂)) ⬝ᵥ fderiv ℝ S (x, b₂) (1, 0)) +
        (∫ y in a₂..b₂, u (S (b₁, y)) ⬝ᵥ fderiv ℝ S (b₁, y) (0, 1)) -
        ∫ y in a₂..b₂, u (S (a₁, y)) ⬝ᵥ fderiv ℝ S (a₁, y) (0, 1) := by
  have hS1 : ContDiff ℝ 1 (fderiv ℝ S) := hS.fderiv_right (m := 1) (by norm_num)
  have huS : ContDiff ℝ 1 (fun q => u (S q)) := hu.comp (hS.of_le (by norm_num))
  have hdot : ∀ w : ℝ × ℝ, ContDiff ℝ 1 (fun q => u (S q) ⬝ᵥ fderiv ℝ S q w) := by
    intro w
    simp only [dotProduct]
    exact ContDiff.sum fun i _ =>
      (contDiff_pi.1 huS i).mul (contDiff_pi.1 (hS1.clm_apply contDiff_const) i)
  have hFc := hdot (1, 0)
  have hGc := hdot (0, 1)
  have hpt : ∀ q : ℝ × ℝ,
      fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (0, 1)) q (1, 0) +
        (-fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (1, 0)) q) (0, 1) =
      (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S q))))
        (fderiv ℝ S q (1, 0)) (fderiv ℝ S q (0, 1))).det := by
    intro q
    obtain ⟨h1, h2⟩ := stokes_density u hu S hS q
    have c1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have c2 : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    have d1 : HasDerivAt (fun x => u (S (x, q.2)) ⬝ᵥ fderiv ℝ S (x, q.2) (0, 1))
        (fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (0, 1)) q (1, 0)) q.1 :=
      by have h := (hGc.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.1 c1
         exact h
    have d2 : HasDerivAt (fun y => u (S (q.1, y)) ⬝ᵥ fderiv ℝ S (q.1, y) (1, 0))
        (fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (1, 0)) q (0, 1)) q.2 :=
      by have h := (hFc.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2 c2
         exact h
    have e1 := d1.unique h1
    have e2 := d2.unique h2
    rw [neg_apply, e1, e2, ← curl_frame_identity, patch_deformation_mulVec,
      patch_deformation_mulVec]
    have hsym := (hS.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    rw [hsym]
    ring
  have hcont : Continuous fun q : ℝ × ℝ =>
      fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (0, 1)) q (1, 0) +
        (-fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (1, 0)) q) (0, 1) :=
    ((hGc.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      ((hFc.continuous_fderiv (by norm_num)).neg.clm_apply continuous_const)
  have hGreen := integral2_divergence_prod_of_hasFDerivAt
    (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (0, 1)) (fun q => -(u (S q) ⬝ᵥ fderiv ℝ S q (1, 0)))
    (fun q => fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (0, 1)) q)
    (fun q => -fderiv ℝ (fun q => u (S q) ⬝ᵥ fderiv ℝ S q (1, 0)) q) a₁ a₂ b₁ b₂
    hGc.continuous.continuousOn hFc.continuous.neg.continuousOn
    (fun q _ => (hGc.differentiable (by norm_num) q).hasFDerivAt)
    (fun q _ => (hFc.differentiable (by norm_num) q).hasFDerivAt.neg)
    (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  beta_reduce at hGreen
  simp only [hpt, intervalIntegral.integral_neg] at hGreen
  rw [hGreen]
  ring

/-- Polar chart of the unit disk of labels, `(r, θ) ↦ P(r cos θ, r sin θ)`. -/
noncomputable def polarPatch (P : ℝ × ℝ → R3) (w : ℝ × ℝ) : R3 :=
  P (w.1 * Real.cos w.2, w.1 * Real.sin w.2)

private lemma polarPatch_contDiff (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) :
    ContDiff ℝ 2 (polarPatch P) :=
  hP.comp ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))

/-- **Stokes' theorem for a disk patch.** For a C¹ field `u` and a C² map `S` of the
`(r, θ)` plane that is `2π`-periodic in `θ` on the edge pair and constant on `r = 0`, the signed
flux of `∇ × u` over `[0, 1] × [0, 2π]` equals the circulation of `u` around `θ ↦ S(1, θ)`. -/
theorem stokes_disk (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
    (hS : ContDiff ℝ 2 S) (hper : ∀ r, S (r, 2 * π) = S (r, 0))
    (hcenter : ∀ θ, S (0, θ) = S (0, 0)) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (r, θ)))))
        (fderiv ℝ S (r, θ) (1, 0)) (fderiv ℝ S (r, θ) (0, 1))).det) =
      ∫ θ in (0 : ℝ)..(2 * π), u (S (1, θ)) ⬝ᵥ fderiv ℝ S (1, θ) (0, 1) := by
  have hSd : Differentiable ℝ S := hS.differentiable (by norm_num)
  rw [stokes_rectangle u hu S hS 0 1 0 (2 * π)]
  have hedge : ∀ x, u (S (x, 2 * π)) ⬝ᵥ fderiv ℝ S (x, 2 * π) (1, 0) =
      u (S (x, 0)) ⬝ᵥ fderiv ℝ S (x, 0) (1, 0) := by
    intro x
    have hfun : (fun r => S (r, 2 * π)) = fun r => S (r, 0) := funext hper
    have h1 := line_fst S hSd (x, 2 * π)
    have h2 := line_fst S hSd (x, 0)
    simp only at h1 h2
    rw [hfun] at h1
    rw [hper x, h1.unique h2]
  have hc : ∀ θ, u (S (0, θ)) ⬝ᵥ fderiv ℝ S (0, θ) (0, 1) = 0 := by
    intro θ
    have hfun : (fun y => S (0, y)) = fun _ => S (0, 0) := funext hcenter
    have h1 := line_snd S hSd (0, θ)
    simp only at h1
    rw [hfun] at h1
    rw [h1.unique (hasDerivAt_const θ _), dotProduct_zero]
  simp only [hedge, hc, intervalIntegral.integral_zero]
  ring

/-- **Stokes step of the Kelvin route.** The vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, equals the circulation (in the sense of FL-08) of the
velocity around its material boundary loop `σ ↦ X(t, P(cos 2πσ, sin 2πσ))`. -/
theorem material_disk_flux_eq_circulation (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
      ContinuumMechanics.Fluids.circulation (fun τ x => U (τ, x))
        (fun τ σ => X (τ, polarPatch P (1, 2 * π * σ))) t := by
  set S : ℝ × ℝ → R3 := fun w => X (t, polarPatch P w) with hSdef
  have hS : ContDiff ℝ 2 S :=
    hX.comp (contDiff_const.prodMk (polarPatch_contDiff P hP))
  have hSd : Differentiable ℝ S := hS.differentiable (by norm_num)
  have hu : ContDiff ℝ 1 (fun y => U (t, y)) := hU.comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ r, S (r, 2 * π) = S (r, 0) := by
    intro r
    simp [hSdef, polarPatch, Real.cos_two_pi, Real.sin_two_pi]
  have hcenter : ∀ θ, S (0, θ) = S (0, 0) := by
    intro θ
    simp [hSdef, polarPatch]
  have h := stokes_disk (fun y => U (t, y)) hu S hS hper hcenter
  refine h.trans ?_
  unfold ContinuumMechanics.Fluids.circulation
  have hderiv : ∀ σ : ℝ, deriv (fun σ => X (t, polarPatch P (1, 2 * π * σ))) σ =
      (2 * π) • fderiv ℝ S (1, 2 * π * σ) (0, 1) := by
    intro σ
    have hc : HasDerivAt (fun σ : ℝ => ((1 : ℝ), 2 * π * σ)) ((0 : ℝ), 2 * π) σ := by
      have := (hasDerivAt_const σ (1 : ℝ)).prodMk ((hasDerivAt_id' σ).const_mul (2 * π))
      simpa using this
    have h2 : HasDerivAt (fun σ => X (t, polarPatch P (1, 2 * π * σ)))
        (fderiv ℝ S (1, 2 * π * σ) ((0 : ℝ), 2 * π)) σ :=
      by have h := (hSd (1, 2 * π * σ)).hasFDerivAt.comp_hasDerivAt σ hc
         exact h
    rw [h2.deriv]
    rw [show ((0 : ℝ), 2 * π) = (2 * π) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
  simp_rw [hderiv, dotProduct_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left
    (fun θ => U (t, S (1, θ)) ⬝ᵥ fderiv ℝ S (1, θ) (0, 1)) hpi]
  simp only [mul_zero, mul_one, smul_eq_mul]
  field_simp

/-- **Helmholtz's second theorem by the Kelvin + Stokes route, for disk patches.** For a C¹
velocity whose acceleration is a gradient (`Dv/Dt = −∇h`, the hypothesis of Kelvin's theorem
FL-08) and a C² flow map, the vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, is the same at all times: by Stokes it equals the
circulation around the material boundary loop, which is constant by Kelvin's theorem. -/
theorem helmholtz_disk_flux_via_kelvin (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (h : ℝ → R3 → ℝ) (hh : ∀ t, Differentiable ℝ (h t))
    (hacc : ∀ t x, ContinuumMechanics.Fluids.accel (fun τ y => U (τ, y)) t x =
      -ContinuumMechanics.Fluids.grad (h t) x)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det := by
  rw [material_disk_flux_eq_circulation U hU X hX P hP t,
    material_disk_flux_eq_circulation U hU X hX P hP s]
  have hloop : ContDiff ℝ 2 (fun q : ℝ × ℝ => X (q.1, polarPatch P (1, 2 * π * q.2))) :=
    hX.comp (contDiff_fst.prodMk ((polarPatch_contDiff P hP).comp
      (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))))
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hmat : ∀ τ σ, HasDerivAt (fun τ' => X (τ', polarPatch P (1, 2 * π * σ)))
      (U (τ, X (τ, polarPatch P (1, 2 * π * σ)))) τ := by
    intro τ σ
    have hc : HasDerivAt (fun τ' : ℝ => (τ', polarPatch P (1, 2 * π * σ)))
        ((1 : ℝ), (0 : R3)) τ :=
      (hasDerivAt_id' τ).prodMk (hasDerivAt_const τ _)
    have h1 := (hXd (τ, polarPatch P (1, 2 * π * σ))).hasFDerivAt.comp_hasDerivAt τ hc
    rw [hflow] at h1
    exact h1
  have hclosed : ∀ τ, X (τ, polarPatch P (1, 2 * π * 0)) =
      X (τ, polarPatch P (1, 2 * π * 1)) := by
    intro τ
    simp [polarPatch, Real.cos_two_pi, Real.sin_two_pi]
  exact (ContinuumMechanics.Fluids.circulation_const (v := fun τ y => U (τ, y))
    (C := fun τ σ => X (τ, polarPatch P (1, 2 * π * σ))) hU hloop hh hmat hacc hclosed t s)

/-- The Euler equations with a gradient acceleration, in the form `hEuler` of
`HelmholtzEulerVorticity`, give FL-08's hypothesis `accel v = −grad h` with `h(t, ·) = Q(t, ·)`. -/
theorem euler_accel_eq_neg_grad (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : Differentiable ℝ U) (hQ : Differentiable ℝ Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    ContinuumMechanics.Fluids.accel (fun τ y => U (τ, y)) t x =
      -ContinuumMechanics.Fluids.grad (fun y => Q (t, y)) x := by
  funext i
  have hUd := (hU (t, x)).hasFDerivAt
  have hQd := (hQ (t, x)).hasFDerivAt
  have hdt : ContinuumMechanics.Fluids.dt (fun s y => U (s, y) i) t x =
      fderiv ℝ U (t, x) (1, 0) i := by
    have hc : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have h1 := hUd.comp_hasDerivAt t hc
    exact (hasDerivAt_pi.1 h1 i).deriv
  let LU : R3 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3))
  have hpdU : ∀ j, ContinuumMechanics.Korn.pd (fun y => U (t, y) i) j x =
      LU (Pi.single j 1) := by
    intro j
    have h2 : HasFDerivAt (fun y => U (t, y) i) LU x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x
        (hUd.comp x (hasFDerivAt_prodMk_right t x))
    exact ContinuumMechanics.Fluids.pd_eq h2 j
  have hpdQ : ContinuumMechanics.Korn.pd (fun y => Q (t, y)) i x =
      fderiv ℝ Q (t, x) (0, Pi.single i 1) := by
    have h2 : HasFDerivAt (fun y => Q (t, y))
        ((fderiv ℝ Q (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
      hQd.comp x (hasFDerivAt_prodMk_right t x)
    exact ContinuumMechanics.Fluids.pd_eq h2 i
  have hsum : ∑ j, U (t, x) j * LU (Pi.single j 1) = fderiv ℝ U (t, x) (0, U (t, x)) i :=
    (ContinuumMechanics.Fluids.clm_apply_eq_sum LU (U (t, x))).symm
  simp only [ContinuumMechanics.Fluids.accel, ContinuumMechanics.Fluids.matDeriv,
    ContinuumMechanics.Fluids.grad, Pi.neg_apply, hdt, hpdU, hpdQ, hsum]
  exact hEuler (t, x) i

/-- **Helmholtz's second theorem by the Kelvin + Stokes route, Euler form.** For a C¹ velocity
satisfying the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q` (`Q`
differentiable) and a C² flow map, the vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, is the same at all times. -/
theorem helmholtz_disk_flux_of_euler (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 1 U) (hQ : Differentiable ℝ Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det := by
  exact helmholtz_disk_flux_via_kelvin U hU (fun t y => Q (t, y))
    (fun t => hQ.comp ((differentiable_const t).prodMk differentiable_id))
    (euler_accel_eq_neg_grad U Q (hU.differentiable (by norm_num)) hQ hEuler) X hX hflow P hP s t

end Coelestis.ContinuumMechanics
