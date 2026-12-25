import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlow

/-!
# FL-07 · Helmholtz's second theorem with the Lagrangian flow derived

**Theory.** Helmholtz's second vortex theorem: the vorticity flux through a surface moving with
the fluid is constant in time. `HelmholtzEulerVorticity` proves it for a given jointly C² flow
map. This module removes that hypothesis. The flow map and its spatial derivative are the ones
derived in `HelmholtzLagrangianFlow` from the velocity field, which only gives differentiability
of each `X(t, ·)` and the Jacobian (variational) equation, not joint C² regularity.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C² on all of space-time,
satisfying the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q`, `Q` of class
C² (`hEuler`), with spatial velocity gradient bounded by `K` (`hK`, so that particle paths
exist for all times). Surfaces are differentiable label parametrizations `S : ℝ² → ℝ³`; the flux
is the signed parameter integral of `det[ω, ∂ᵤ(X ∘ S), ∂ᵥ(X ∘ S)]` against an arbitrary measure,
as in PL-06 and `HelmholtzEulerVorticity`.

**Derived here.**
* `flow_jacobian_pos` (Liouville): for any flow map whose spatial derivative solves the
  Jacobian equation with `F(0) = id`, `det F(t, a) > 0` for all times. Jacobi's formula
  `J' = (∇·u) J` and linear-ODE uniqueness show `J` never vanishes; `J(0) = 1` and the
  intermediate value theorem give positivity.
* `lagrangian_flux_density_eq_initial`: pointwise, the flux density at time `t` through the
  transported patch equals the flux density of the initial vorticity through `S`. Inputs:
  Cauchy's formula `det F · ω(t, X) = F ω₀` (`HelmholtzLagrangianFlow`), `det F ≠ 0`, and the
  PL-06 pullback identity `material_patch_flux_pullback`.
* `helmholtz_vorticity_flux_of_lipschitz_velocity` (headline): the flow map exists, is
  orientation preserving, and the vorticity flux through every transported differentiable patch
  is the same at all times. No flow-map hypothesis is assumed.
* `material_flux_chart_change`, `helmholtz_vorticity_flux_chart_independent`: the signed flux is
  unchanged under an injective orientation-preserving C¹ change of labels on a measurable set
  (Lebesgue measure), by the change-of-variables formula; so the flux depends on the patch and
  its orientation, not on the parametrization.

**Not covered.** Existence or regularity of Euler solutions; velocity fields without a global
gradient bound; fluxes through embedded surfaces with surface measure (only parametrized
patches, now chart-independent under orientation-preserving reparametrization); the Kelvin +
Stokes route.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory Coelestis.Plasma
open scoped NNReal Topology Matrix

local notation "R3" => (Fin 3 → ℝ)

private lemma det_eq_patchMatrix (L : R3 →L[ℝ] R3) :
    L.det = (patchDeformationMatrix L).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
  congr 1

/-- **Liouville: the derived flow is orientation preserving.** For a C¹ velocity field and any
flow map whose spatial derivative `F` solves the Jacobian equation `∂ₜF = (∇u)(t, X) F` with
`F(0) = id`, the Jacobian `det F(t, a)` is positive at every time. -/
theorem flow_jacobian_pos (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (t : ℝ) (a : R3) :
    0 < (F t a).det := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  let A := fun r => (fderiv ℝ U (r, X (r, a))).comp (ContinuousLinearMap.inr ℝ ℝ R3)
  have hAeq : ∀ r, fderiv ℝ (fun y => U (r, y)) (X (r, a)) = A r := fun r =>
    ((hUd _).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right r (X (r, a)))).fderiv
  let J := fun r => (F r a).det
  let c := fun r => (patchDeformationMatrix (A r)).trace
  have hJ : ∀ r, HasDerivAt J (c r * J r) r := by
    intro r
    have hent : ∀ i j, HasDerivAt (fun s => patchDeformationMatrix (F s a) i j)
        ((patchDeformationMatrix (A r) * patchDeformationMatrix (F r a)) i j) r := by
      intro i j
      have h := hasDerivAt_pi.1 (hFode r a (Pi.single j 1)) i
      have hval : (patchDeformationMatrix (A r) * patchDeformationMatrix (F r a)) i j =
          A r (F r a (Pi.single j 1)) i := by
        rw [← patch_deformation_mulVec (A r)]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, patchDeformationMatrix]
      rw [hval, ← hAeq]
      simpa [patchDeformationMatrix] using h
    have h := material_jacobian_hasDerivAt (fun s => patchDeformationMatrix (F s a))
      (patchDeformationMatrix (A r)) r hent
    simpa only [J, c, ← det_eq_patchMatrix] using h
  have hXc : Continuous fun r => X (r, a) :=
    continuous_iff_continuousAt.2 fun r => (hpath r a).continuousAt
  have hA : Continuous A :=
    ((hU.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk hXc)).clm_comp
      continuous_const
  have hc : Continuous c := by
    have hceq : c = fun r => ∑ i : Fin 3, A r (Pi.single i 1) i := by
      funext r
      simp [c, Matrix.trace, patchDeformationMatrix]
    rw [hceq]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (hA.clm_apply continuous_const)
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun r => (hJ r).continuousAt
  have hJ0 : J 0 = 1 := by simp [J, hF0, ContinuousLinearMap.det]
  -- `J` never vanishes: otherwise it agrees with the zero solution of `y' = c y`.
  have hne : ∀ τ, J τ ≠ 0 := by
    intro τ hτ
    let B := fun r => c r • ContinuousLinearMap.id ℝ ℝ
    have hB : Continuous B := hc.smul continuous_const
    let l := min 0 τ - 1
    let r := max 0 τ + 1
    have hl0 : l < 0 := by dsimp [l]; linarith [min_le_left (0 : ℝ) τ]
    have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) τ]
    have hlt : l < τ := by dsimp [l]; linarith [min_le_right (0 : ℝ) τ]
    have hrt : τ < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) τ]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image
      (f := fun σ => ‖B σ‖₊) hB.nnNorm.continuousOn
    have hLip (σ : ℝ) (hσ : σ ∈ Ioo l r) : LipschitzOnWith M (B σ) univ := by
      apply ((B σ).lipschitzWith.lipschitzOnWith).weaken
      exact hM (mem_image_of_mem _ ⟨hσ.1.le, hσ.2.le⟩)
    have hsolJ : ∀ σ ∈ Ioo l r, HasDerivAt J (B σ (J σ)) σ ∧ J σ ∈ (univ : Set ℝ) :=
      fun σ _ => ⟨(hJ σ).congr_deriv (by simp [B]), trivial⟩
    have hsol0 : ∀ σ ∈ Ioo l r, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (B σ 0) σ ∧
        (0 : ℝ) ∈ (univ : Set ℝ) :=
      fun σ _ => ⟨(hasDerivAt_const σ (0 : ℝ)).congr_deriv (by simp), trivial⟩
    have h := ODE_solution_unique_of_mem_Ioo hLip ⟨hlt, hrt⟩ hsolJ hsol0 hτ ⟨hl0, hr0⟩
    rw [hJ0] at h
    exact one_ne_zero h
  by_contra hneg
  rw [not_lt] at hneg
  have hmem : (0 : ℝ) ∈ uIcc (J 0) (J t) := by
    rw [hJ0, mem_uIcc]
    exact Or.inr ⟨hneg, zero_le_one⟩
  obtain ⟨τ, -, hτ⟩ := intermediate_value_uIcc hJc.continuousOn hmem
  exact hne τ hτ

/-- **Pointwise flux identity for the derived flow.** For Euler flow with a gradient acceleration
and any flow map whose spatial derivative `F` solves the Jacobian equation, the flux density of
the vorticity through the transported patch `X(t, S(·))` at time `t` equals the flux density of
the initial vorticity through `S`. -/
theorem lagrangian_flux_density_eq_initial (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hzero : ∀ a, X (0, a) = a)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFX : ∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (t : ℝ) (z : ℝ × ℝ) :
    (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det =
    (materialFluxFrame (eulerVorticity U (0, S z))
      (fderiv ℝ S z (1, 0)) (fderiv ℝ S z (0, 1))).det := by
  have hpos := flow_jacobian_pos U (hU.of_le (by norm_num)) X F hpath hF0 hFode t (S z)
  have hdet : (patchDeformationMatrix (F t (S z))).det ≠ 0 := by
    rw [← det_eq_patchMatrix]; exact hpos.ne'
  have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => S z)
      ((fun _ : ℝ => (0 : ℝ)) s • eulerVorticity U (0, (fun _ : ℝ => S z) s)) s :=
    fun s => (hasDerivAt_const s (S z)).congr_deriv (by simp)
  have hcauchy := (helmholtz_cauchy_vorticity_of_C1_flow U Q hU hQ hEuler X F hzero hpath hF0
    hFX hFode t (S z) (fun _ => S z) (fun _ => 0) hconst 0).1
  have hB : eulerVorticity U (t, X (t, S z)) =
      (patchDeformationMatrix (F t (S z))).det⁻¹ • F t (S z) (eulerVorticity U (0, S z)) := by
    rw [← hcauchy, smul_smul, ← det_eq_patchMatrix, inv_mul_cancel₀ hpos.ne', one_smul]
  obtain ⟨hcomp, hflux⟩ := material_patch_flux_pullback (fun b => X (t, b)) S z (F t (S z))
    (fderiv ℝ S z) (hFX t (S z)) (hS z).hasFDerivAt _ _ hdet hB
  have hfd : fderiv ℝ (fun w => X (t, S w)) z = (F t (S z)).comp (fderiv ℝ S z) :=
    hcomp.fderiv
  rw [hfd]
  exact hflux

/-- **Helmholtz's second theorem with the Lagrangian flow derived.** For a C² Euler flow with a
gradient acceleration whose spatial velocity gradient is bounded, the flow map `X` and its
spatial derivative `F` exist, `det F > 0`, and the vorticity flux through every transported
differentiable patch `X(t, S(·))` is the same at all times. No flow-map hypothesis is assumed. -/
theorem helmholtz_vorticity_flux_of_lipschitz_velocity (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a, 0 < (F t a).det) ∧
      ∀ (S : ℝ × ℝ → R3), Differentiable ℝ S → ∀ (m : Measure (ℝ × ℝ)) (s t : ℝ),
        (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
          (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
        ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
          (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  obtain ⟨X, F, hzero, hpath, hF0, hFX, hFode, -⟩ :=
    lagrangian_flow_of_lipschitz_velocity U (hU.of_le (by norm_num)) K hK
  refine ⟨X, F, hzero, hpath, hFX,
    fun t a => flow_jacobian_pos U (hU.of_le (by norm_num)) X F hpath hF0 hFode t a,
    fun S hS m s t => ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [lagrangian_flux_density_eq_initial U Q hU hQ hEuler X F hzero hpath hF0 hFX hFode S hS t z,
    lagrangian_flux_density_eq_initial U Q hU hQ hEuler X F hzero hpath hF0 hFX hFode S hS s z]

/-- Changing the tangent pair to `(p u + q v, r u + s v)` multiplies the signed flux density
`det[b, u, v]` by the Jacobian `p s − q r`. -/
theorem materialFluxFrame_det_lincomb (b u v : R3) (p q r s : ℝ) :
    (materialFluxFrame b (p • u + q • v) (r • u + s • v)).det =
      (p * s - q * r) * (materialFluxFrame b u v).det := by
  simp [Matrix.det_fin_three, materialFluxFrame]
  ring

private lemma chart_tangents (P : ℝ × ℝ → R3) (φ : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (y : ℝ × ℝ) (hP : DifferentiableAt ℝ P (φ y)) (hφ : HasFDerivAt φ L y) :
    fderiv ℝ (fun w => P (φ w)) y (1, 0) =
        (L (1, 0)).1 • fderiv ℝ P (φ y) (1, 0) + (L (1, 0)).2 • fderiv ℝ P (φ y) (0, 1) ∧
      fderiv ℝ (fun w => P (φ w)) y (0, 1) =
        (L (0, 1)).1 • fderiv ℝ P (φ y) (1, 0) + (L (0, 1)).2 • fderiv ℝ P (φ y) (0, 1) := by
  have h := (hP.hasFDerivAt.comp y hφ).fderiv
  have hsplit : ∀ z : ℝ × ℝ, z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) :=
    fun z => by ext <;> simp
  change fderiv ℝ (P ∘ φ) y _ = _ ∧ fderiv ℝ (P ∘ φ) y _ = _
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  constructor
  · conv_lhs => rw [hsplit (L (1, 0))]
    rw [map_add, map_smul, map_smul]
  · conv_lhs => rw [hsplit (L (0, 1))]
    rw [map_add, map_smul, map_smul]

private lemma det_prod (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- **Chart independence of the signed flux.** For an injective orientation-preserving C¹ change
of labels `φ` on a measurable set `A` of the label plane (Lebesgue measure), the signed flux of
`B` through the patch `P(φ(A))` is the same whether it is computed in the chart `P` over `φ(A)`
or in the chart `P ∘ φ` over `A`. -/
theorem material_flux_chart_change (B : R3 → R3) (P : ℝ × ℝ → R3) (hP : Differentiable ℝ P)
    (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
    (hpos : ∀ y ∈ A, 0 < (φ' y).det) :
    (∫ z in φ '' A, (materialFluxFrame (B (P z)) (fderiv ℝ P z (1, 0))
      (fderiv ℝ P z (0, 1))).det) =
    ∫ y in A, (materialFluxFrame (B (P (φ y))) (fderiv ℝ (fun w => P (φ w)) y (1, 0))
      (fderiv ℝ (fun w => P (φ w)) y (0, 1))).det := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA
    (fun y hy => (hφ y hy).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hA fun y hy => ?_
  obtain ⟨h1, h2⟩ := chart_tangents P φ (φ' y) y (hP _) (hφ y hy)
  rw [h1, h2, materialFluxFrame_det_lincomb, abs_of_pos (hpos y hy), smul_eq_mul, det_prod]

/-- **Helmholtz's second theorem, chart-independent form.** For Euler flow with a gradient
acceleration and a C² flow map, the vorticity flux through the transported patch
`X(t, S(φ(A)))`, computed in the chart `S ∘ φ` over `A` at time `t`, equals the flux computed in
the chart `S` over `φ(A)` at any other time `s`; `φ` is an injective orientation-preserving C¹
change of labels on a measurable set `A` (Lebesgue measure). -/
theorem helmholtz_vorticity_flux_chart_independent (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
    (hpos : ∀ y ∈ A, 0 < (φ' y).det) (s t : ℝ) :
    (∫ y in A, (materialFluxFrame (eulerVorticity U (t, X (t, S (φ y))))
      (fderiv ℝ (fun w => X (t, S (φ w))) y (1, 0))
      (fderiv ℝ (fun w => X (t, S (φ w))) y (0, 1))).det) =
    ∫ z in φ '' A, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det := by
  rw [← helmholtz_vorticity_flux_conserved U Q hU hQ hEuler X hX hflow S hS
    (volume.restrict (φ '' A)) s t]
  have hXS : Differentiable ℝ (fun z => X (t, S z)) :=
    (hX.differentiable (by norm_num)).comp ((differentiable_const t).prodMk hS)
  exact (material_flux_chart_change (fun x => eulerVorticity U (t, x)) (fun z => X (t, S z))
    hXS φ φ' A hA hφ hinj hpos).symm

end Coelestis.ContinuumMechanics
