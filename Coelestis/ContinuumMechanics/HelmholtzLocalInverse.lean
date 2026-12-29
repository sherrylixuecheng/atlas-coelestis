import Coelestis.ContinuumMechanics.HelmholtzMaterialVorticityEuler

/-!
# Local inverse of the material map and Euler vorticity pullback (FL-37, FL-64)

For a given C² flow on three-dimensional space with identity initial data, the spatial
derivative satisfies the variational equation. Jacobian positivity gives a linear
equivalence, so the inverse function theorem yields a C² local inverse whose derivative
inverts the deformation. For a prescribed C² incompressible Euler velocity with a uniform
spatial gradient bound, the existing flow construction supplies the flow and Cauchy's
formula gives the vorticity pullback by this local inverse. No existence claim for Euler
solutions or for an unbounded-gradient velocity is made.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Filter Coelestis.Plasma
open scoped Topology NNReal

local notation "R3" => (Fin 3 → ℝ)

/-- A given regular flow admits a spatial local inverse at each particle. Its derivative
is a left inverse of the material deformation, without a velocity-gradient bound. -/
theorem material_flow_local_inverse (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) :
    ∃ Y : R3 → R3, ContDiffAt ℝ 2 Y (X (t, a)) ∧
      (∀ᶠ b in 𝓝 a, Y (X (t, b)) = b) ∧
      (∀ᶠ x in 𝓝 (X (t, a)), X (t, Y x) = x) ∧
      (fderiv ℝ Y (X (t, a))).comp (materialDeformation X t a) =
        ContinuousLinearMap.id ℝ R3 := by
  have hpath (s : ℝ) (b : R3) : HasDerivAt (fun r => X (r, b)) (U (s, X (s, b))) s := by
    have h := (((hX.differentiable (by norm_num)) (s, b)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left s b)).hasDerivAt
    exact h.congr_deriv (hflow s b)
  have hv (s : ℝ) : Differentiable ℝ (fun x => U (s, x)) :=
    fun x => (((hU.differentiable (by norm_num)) (s, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)).differentiableAt
  have hpos := lagrangian_flow_jacobian_pos U hU X (materialDeformation X) hpath
    (material_deformation_initial X hX hzero)
    (material_deformation_hasDerivAt X (fun s x => U (s, x)) hX hv hflow) t a
  let e := (materialDeformation X t a).toContinuousLinearEquivOfDetNeZero hpos.ne'
  have he : (e : R3 →L[ℝ] R3) = materialDeformation X t a := rfl
  have hd : HasFDerivAt (fun b => X (t, b)) (e : R3 →L[ℝ] R3) a := by
    rw [he]
    exact material_deformation_hasFDerivAt X hX t a
  have hc : ContDiffAt ℝ 2 (fun b => X (t, b)) a :=
    (hX.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hs := hc.hasStrictFDerivAt hd (by norm_num)
  refine ⟨hc.localInverse hd (by norm_num), hc.to_localInverse hd (by norm_num),
    hs.eventually_left_inverse, hs.eventually_right_inverse, ?_⟩
  change (fderiv ℝ (hs.localInverse _ _ _) _).comp _ = _
  rw [hs.to_localInverse.hasFDerivAt.fderiv, ← he]
  ext x i
  exact congrFun (e.symm_apply_apply x) i

/-- For a prescribed Euler velocity with bounded spatial gradient, construct a regular
flow and recover the initial vorticity by differentiating its spatial local inverse. -/
theorem helmholtz_pullback_by_local_inverse (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ContDiff ℝ 2 X ∧ (∀ a, X (0, a) = a) ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      ∀ t a, ∃ Y : R3 → R3, ContDiffAt ℝ 2 Y (X (t, a)) ∧
        (∀ᶠ b in 𝓝 a, Y (X (t, b)) = b) ∧
        (∀ᶠ x in 𝓝 (X (t, a)), X (t, Y x) = x) ∧
        fderiv ℝ Y (X (t, a)) (eulerVorticity U (t, X (t, a))) = eulerVorticity U (0, a) := by
  obtain ⟨X, hzero, _, hX, hflow, _, _⟩ := lagrangian_flow_joint_C2.2 U hU K hK
  refine ⟨X, hX, hzero, hflow, fun t a => ?_⟩
  obtain ⟨Y, hY, hleft, hright, hgrad⟩ :=
    material_flow_local_inverse U (hU.of_le (by norm_num)) X hX hzero hflow t a
  exact ⟨Y, hY, hleft, hright, helmholtz_material_vorticity_of_euler U Q hU hQ hEuler
    hIncompressible X hX hzero hflow t a _ hgrad⟩

end Coelestis.ContinuumMechanics
