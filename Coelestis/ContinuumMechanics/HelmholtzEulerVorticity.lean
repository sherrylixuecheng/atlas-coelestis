import Coelestis.ContinuumMechanics.HelmholtzTubeStrength
import Coelestis.ContinuumMechanics.HelmholtzVortexFlow
import Coelestis.Plasma.IdealMHDMaterialFlux

/-!
# FL-07 · Helmholtz's vortex theorems from the barotropic Euler equations

**Theory.** For a smooth inviscid flow whose acceleration is a gradient (barotropic Euler with a
conservative body force), vorticity ω = ∇ × u satisfies ∇·ω = 0 and ωₜ = ∇ × (u × ω). Hence
(Helmholtz 1858) vortex lines move with the fluid, the vorticity flux through every material
surface is constant in time, and the strength of a vortex tube is the same at every cross-section.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³`, `(t, x) ↦ u(t, x)`, of class C² on all
of space-time. The momentum equation is supplied in one of two forms, both as explicit hypotheses:
* gradient form `uₜ + (u·∇)u = −∇Q` with a C² acceleration potential `Q` (`hEuler`);
* barotropic form `ρ (uₜ + (u·∇)u) = −∇p − ρ∇Φ` with density `ρ > 0`, a C² body potential `Φ`, and a
  C² specific enthalpy `h` with `∇p = ρ∇h` (`hMomentum`, `hBarotropic`); then `Q = h + Φ`.
Vorticity is defined as the curl of the spatial Jacobian (`eulerVorticity`). For the material
statements a C² flow map `X(t, a)` with `∂ₜX = u(t, X)` (and `X(0, a) = a` where needed) is given;
the material surface is a differentiable parametrization `S` of labels integrated against an
arbitrary measure on the label plane. Incompressibility is not assumed except in
`helmholtz_incompressible_vortex_lines`.

**Derived here (no step assumed).**
* `euler_jet_vorticity_induction`: at the level of jets, the curl of the space-differentiated
  Euler equation is the curl of the cross-product jet (u × ω), and the vorticity jet is
  trace-free, using only symmetry of second derivatives.
* `euler_vorticity_equation`: ∇·ω = 0 and ωₜ = ∇ × (u × ω) at every point, from the C² Euler
  fields (symmetry of second derivatives via Mathlib's `ContDiffAt.isSymmSndFDerivAt`).
* `euler_vorticity_stretching`: the vortex-stretching law ωₜ + (u·∇)ω = (ω·∇)u − (∇·u)ω, i.e.
  Dω/Dt = (ω·∇)u for incompressible flow; `euler_vorticity_stretching_along_flow`: the same law
  along trajectories of the flow map.
* `helmholtz_vorticity_flux_conserved` and the headline `helmholtz_barotropic_vorticity_flux`:
  the vorticity flux through a transported surface is the same at any two times (second theorem).
* `helmholtz_vortex_lines_move_with_fluid`: J ω(t, X(t, a)) = F ω(0, a) with F = ∂ₐX and
  J = det F (Cauchy's vorticity formula for compressible barotropic flow), and an integral curve
  of the initial vorticity is carried to a curve tangent to the current vorticity (first theorem);
  `helmholtz_incompressible_vortex_lines`: the incompressible case with J omitted.
* `euler_vorticity_divergence_free` and `helmholtz_euler_tube_strength`: ∇·(∇ × u) = 0 for C² u,
  and the tube strength of ∇ × u is equal at both ends of a C²-parametrized vortex tube whose
  lateral faces are vortex surfaces (third theorem, by FL-62).

**Proof sketch.** Differentiate the Euler identity in space (uniqueness of Fréchet derivatives),
take the antisymmetric part, and cancel second derivatives by symmetry; the resulting induction
equation feeds Alfvén's frozen-flux argument (`ideal_mhd_flux_of_smooth_flow`, PL-06 draft), the
material-stretching identity and the linear-ODE uniqueness used for the Cauchy formula.

**Not covered.** Existence, uniqueness or global regularity of Euler solutions and of the flow map;
viscous, baroclinic or non-conservatively forced flows; weak solutions; Kelvin's circulation
theorem itself (FL-08) and the Stokes-theorem route to flux constancy; embedded-surface change of
variables for the flux integral; tubes not parametrized by a square (see FL-62).

Catalogue id: FL-07 (with FL-47 and FL-62). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Matrix Set
open scoped BigOperators Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- Vorticity ω = ∇ × u of a time-dependent velocity field `U (t, x)`: the curl of its spatial
Jacobian. -/
noncomputable def eulerVorticity (U : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => U (q.1, y)) q.2))

/-- Spatial gradient of the vorticity computed from second spatial derivatives of velocity,
`H i j k = ∂ₖ∂ⱼ uᵢ`: entry `(m, k)` is `∂ₖ ωₘ`. -/
noncomputable def jetVorticityGradient (H : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m k => cartesianCurl (Matrix.of fun i j => H i j k) m

/-- Jet form of the vorticity equation: if the space-differentiated Euler equation holds for
symmetric second derivatives `H` of velocity and `P` of the acceleration potential, then the
vorticity jet is trace-free and the curl of `∂ₜ∇u` equals the curl of the jet of `u × ω`. -/
theorem euler_jet_vorticity_induction
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j)) :
    (jetVorticityGradient H).trace = 0 ∧
      cartesianCurl At =
        cartesianCurl (inductionCrossGradient u (cartesianCurl A) A (jetVorticityGradient H)) := by
  have hDiv : (jetVorticityGradient H).trace = 0 := by
    simp only [jetVorticityGradient, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      Matrix.of_apply, cartesianCurl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hH 2 1 0, hH 1 2 0, hH 0 2 1]
    ring
  refine ⟨hDiv, ?_⟩
  have hE (i j : Fin 3) := hEuler i j
  simp only [Fin.sum_univ_three] at hE
  have hIndices : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  funext m
  rcases hIndices m with rfl | rfl | rfl <;>
    simp only [cartesianCurl, inductionCrossGradient, jetVorticityGradient, Matrix.of_apply,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]
  · linear_combination hE 2 1 - hE 1 2 - hP 2 1 + u 2 * hH 2 1 2 - u 1 * hH 1 2 1 + u 0 * hH 0 1 2
  · linear_combination hE 0 2 - hE 2 0 - hP 0 2 - u 0 * hH 0 0 2 - u 1 * hH 1 0 2 + u 2 * hH 2 2 0
  · linear_combination hE 1 0 - hE 0 1 - hP 1 0 + u 0 * hH 0 0 1 + u 1 * hH 1 0 1 - u 2 * hH 2 1 0

private noncomputable def entryCLM (i j : Fin 3) : ((ℝ × R3) →L[ℝ] R3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ R3 ((0 : ℝ), (Pi.single j (1 : ℝ) : R3)))

private noncomputable def curlCLM : ((ℝ × R3) →L[ℝ] R3) →L[ℝ] R3 :=
  ContinuousLinearMap.pi fun m =>
    (![entryCLM 2 1 - entryCLM 1 2, entryCLM 0 2 - entryCLM 2 0, entryCLM 1 0 - entryCLM 0 1] :
      Fin 3 → (((ℝ × R3) →L[ℝ] R3) →L[ℝ] ℝ)) m

private lemma curlCLM_apply (L : (ℝ × R3) →L[ℝ] R3) :
    curlCLM L = cartesianCurl (Matrix.of fun i j => L (0, Pi.single j 1) i) := by
  funext m
  fin_cases m <;> simp [curlCLM, entryCLM, cartesianCurl]

private lemma partial_matrix (F : ℝ × R3 → R3) (t : ℝ) (x : R3)
    (hF : DifferentiableAt ℝ F (t, x)) :
    patchDeformationMatrix (fderiv ℝ (fun y => F (t, y)) x) =
      Matrix.of fun i j => fderiv ℝ F (t, x) (0, Pi.single j 1) i := by
  have h := (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  change patchDeformationMatrix (fderiv ℝ (F ∘ fun y => (t, y)) x) = _
  rw [h]
  rfl

private lemma vorticity_eq (U : ℝ × R3 → R3) (hU : Differentiable ℝ U) :
    eulerVorticity U = fun q => curlCLM (fderiv ℝ U q) := by
  funext q
  rw [eulerVorticity, partial_matrix U q.1 q.2 (hU _), curlCLM_apply]

private lemma vorticity_hasFDerivAt (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (q : ℝ × R3) :
    HasFDerivAt (eulerVorticity U) (curlCLM.comp (fderiv ℝ (fderiv ℝ U) q)) q := by
  have hD : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [vorticity_eq U (hU.differentiable (by norm_num))]
  exact curlCLM.hasFDerivAt.comp q (hD q).hasFDerivAt

private lemma inr_expand (L : (ℝ × R3) →L[ℝ] R3) (v : R3) (i : Fin 3) :
    L (0, v) i = ∑ k, L (0, Pi.single k 1) i * v k := by
  have h := patch_deformation_mulVec (L.comp (ContinuousLinearMap.inr ℝ ℝ R3)) v
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, patchDeformationMatrix, Matrix.of_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hi
  exact hi.symm

/-- Vorticity equation derived from the Euler equations with a gradient acceleration:
`∇·ω = 0` and `ωₜ = ∇ × (u × ω)` at every point. -/
theorem euler_vorticity_equation (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    (patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x)).trace = 0 ∧
      fderiv ℝ (eulerVorticity U) (t, x) (1, 0) =
        cartesianCurl (patchDeformationMatrix
          (fderiv ℝ (fun y => U (t, y) ⨯₃ eulerVorticity U (t, y)) x)) := by
  set q : ℝ × R3 := (t, x) with hq
  let e : Fin 3 → ℝ × R3 := fun j => (0, Pi.single j 1)
  set D2 := fderiv ℝ (fderiv ℝ U) q with hD2
  set DQ2 := fderiv ℝ (fderiv ℝ Q) q with hDQ2
  have hSymU : ∀ v w, D2 v w = D2 w v :=
    (hU.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hSymQ : ∀ v w, DQ2 v w = DQ2 w v :=
    (hQ.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hDU : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDQ : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- Jets
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => fderiv ℝ U q (e j) i
  let At : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => D2 (e j) (1, 0) i
  let H : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => D2 (e k) (e j) i
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => DQ2 (e j) (e i)
  have hH : ∀ i j k, H i j k = H i k j := fun i j k => by
    simp only [H]; rw [hSymU]
  have hP : ∀ i j, P i j = P j i := fun i j => by
    simp only [P, Matrix.of_apply]; rw [hSymQ]
  -- Differentiate the Euler equation in space
  let E : ℝ × R3 → R3 := fun q' => fderiv ℝ U q' (1, 0) + fderiv ℝ U q' (0, U q')
  let gradCLM : ((ℝ × R3) →L[ℝ] ℝ) →L[ℝ] R3 :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (e i)
  have hEfun : E = fun q' => -(gradCLM (fderiv ℝ Q q')) := by
    funext q' i
    simp only [E, gradCLM, Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.apply_apply]
    exact hEuler q' i
  have hEder : HasFDerivAt E
      (((fderiv ℝ U q).comp (0 : (ℝ × R3) →L[ℝ] (ℝ × R3)) + D2.flip (1, 0)) +
        ((fderiv ℝ U q).comp ((0 : (ℝ × R3) →L[ℝ] ℝ).prod (fderiv ℝ U q)) +
          D2.flip (0, U q))) q := by
    have h1 := (hDU q).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : R3)) q)
    have h2 := (hDU q).hasFDerivAt.clm_apply
      ((hasFDerivAt_const (0 : ℝ) q).prodMk (hUd q).hasFDerivAt)
    exact h1.add h2
  have hGder : HasFDerivAt (fun q' => -(gradCLM (fderiv ℝ Q q'))) (-(gradCLM.comp DQ2)) q :=
    (gradCLM.hasFDerivAt.comp q (hDQ q).hasFDerivAt).neg
  rw [hEfun] at hEder
  have hEq := hEder.unique hGder
  have hEulerJet : ∀ i j, At i j + ∑ k, (A k j * A i k + U q k * H i k j) = -(P i j) := by
    intro i j
    have h := congrArg (fun L : (ℝ × R3) →L[ℝ] R3 => L (e j) i) hEq
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      _root_.zero_apply, map_zero, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, _root_.neg_apply, gradCLM,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply, Pi.add_apply,
      Pi.neg_apply, zero_add] at h
    rw [inr_expand (fderiv ℝ U q), inr_expand (D2 (e j))] at h
    simp only [At, A, H, P, Matrix.of_apply, Finset.sum_add_distrib]
    simp only [e] at h ⊢
    rw [← h]
    simp only [Fin.sum_univ_three]
    ring
  obtain ⟨hDivJ, hCurlJ⟩ := euler_jet_vorticity_induction (U q) A At P H hH hP hEulerJet
  -- Identify the jets of the vorticity field
  have hω := vorticity_hasFDerivAt U hU q
  have hωSpace : patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x) =
      jetVorticityGradient H := by
    rw [partial_matrix _ t x hω.differentiableAt, hω.fderiv]
    ext m k
    simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, curlCLM_apply,
      jetVorticityGradient, H]
    rfl
  have hUSpace : patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x) = A :=
    partial_matrix U t x (hUd _)
  have hωval : eulerVorticity U (t, x) = cartesianCurl A := by
    rw [eulerVorticity]
    exact congrArg cartesianCurl hUSpace
  have hωTime : fderiv ℝ (eulerVorticity U) (t, x) (1, 0) = cartesianCurl At := by
    rw [hω.fderiv, ContinuousLinearMap.comp_apply, curlCLM_apply]
    congr 1
    ext i j
    simp only [Matrix.of_apply, At]
    rw [hSymU]
  have hωy : DifferentiableAt ℝ (fun y => eulerVorticity U (t, y)) x :=
    (hω.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt
  have hCross := induction_cross_fderiv_matrix (fun y => U (t, y))
    (fun y => eulerVorticity U (t, y)) x
    ((hUd _).comp x (hasFDerivAt_prodMk_right t x).differentiableAt) hωy
  refine ⟨by rw [hωSpace]; exact hDivJ, ?_⟩
  rw [hCross, hωTime, hωSpace, hUSpace, hωval]
  exact hCurlJ

/-- Vortex-stretching law in Eulerian form: `ωₜ + (u·∇)ω = (ω·∇)u − (∇·u)ω`. -/
theorem euler_vorticity_stretching (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    fderiv ℝ (eulerVorticity U) (t, x) (1, 0) +
        patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x) *ᵥ U (t, x) =
      patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x) *ᵥ eulerVorticity U (t, x) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace •
          eulerVorticity U (t, x) := by
  obtain ⟨hDiv, hInd⟩ := euler_vorticity_equation U Q hU hQ hEuler t x
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hωy : DifferentiableAt ℝ (fun y => eulerVorticity U (t, y)) x :=
    ((vorticity_hasFDerivAt U hU (t, x)).comp x (hasFDerivAt_prodMk_right t x)).differentiableAt
  rw [induction_cross_fderiv_matrix (fun y => U (t, y)) (fun y => eulerVorticity U (t, y)) x
    ((hUd _).comp x (hasFDerivAt_prodMk_right t x).differentiableAt) hωy] at hInd
  exact induction_material_stretching _ _ _ _ _ hDiv hInd

/-- Vortex-stretching law along trajectories of the flow map:
`d/dt ω(t, X(t, a)) = (∇u) ω − (∇·u) ω`. -/
theorem euler_vorticity_stretching_along_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) (τ : ℝ) (a : R3) :
    HasDerivAt (fun σ => eulerVorticity U (σ, X (σ, a)))
      (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)) (eulerVorticity U (τ, X (τ, a))) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)))).trace •
          eulerVorticity U (τ, X (τ, a))) τ := by
  set x := X (τ, a) with hx
  have hω := vorticity_hasFDerivAt U hU (τ, x)
  set G := fderiv ℝ (eulerVorticity U) (τ, x) with hG
  have hpath : HasDerivAt (fun σ => X (σ, a)) (U (τ, x)) τ := by
    have hh := (((hX.differentiable (by norm_num)) (τ, a)).hasFDerivAt.comp τ
      (hasFDerivAt_prodMk_left τ a)).hasDerivAt
    exact hh.congr_deriv (hflow τ a)
  have hωG : HasFDerivAt (eulerVorticity U) G (τ, x) := hω.differentiableAt.hasFDerivAt
  have hmat : HasDerivAt (fun σ => eulerVorticity U (σ, X (σ, a))) (G (1, U (τ, x))) τ := by
    have hcurve : HasDerivAt (fun σ => (σ, X (σ, a))) ((1 : ℝ), U (τ, x)) τ :=
      (hasDerivAt_id' τ).prodMk hpath
    exact hωG.comp_hasDerivAt τ hcurve
  have hωy : HasFDerivAt (fun y => eulerVorticity U (τ, y))
      (G.comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
    hωG.comp x (hasFDerivAt_prodMk_right τ x)
  have hspace : patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (τ, y)) x) *ᵥ
      U (τ, x) = G (0, U (τ, x)) := by
    rw [patch_deformation_mulVec, hωy.fderiv]
    rfl
  have hsplit : G (1, U (τ, x)) = G (1, 0) + G (0, U (τ, x)) := by
    rw [← map_add]
    simp
  have hstretch := euler_vorticity_stretching U Q hU hQ hEuler τ x
  rw [hspace, patch_deformation_mulVec] at hstretch
  exact hmat.congr_deriv (hsplit.trans hstretch)

/-- Helmholtz's second theorem for Euler flow with a gradient acceleration: the vorticity flux
through a material surface is the same at any two times. -/
theorem helmholtz_vorticity_flux_conserved (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  refine ideal_mhd_flux_of_smooth_flow X (fun τ y => U (τ, y)) (eulerVorticity U) hX
    (fun τ y => (hUd _).comp y (hasFDerivAt_prodMk_right τ y).differentiableAt)
    (fun q => (vorticity_hasFDerivAt U hU q).differentiableAt) hflow
    (fun τ y => (euler_vorticity_equation U Q hU hQ hEuler τ y).1)
    (fun τ y => (euler_vorticity_equation U Q hU hQ hEuler τ y).2) S hS m s t

/-- Helmholtz's second theorem for barotropic Euler flow with a conservative body force: the
vorticity flux through a material surface is the same at any two times. -/
theorem helmholtz_barotropic_vorticity_flux (U : ℝ × R3 → R3) (ρ p h Φ : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hh : ContDiff ℝ 2 h) (hΦ : ContDiff ℝ 2 Φ)
    (hρ : ∀ q, 0 < ρ q)
    (hMomentum : ∀ q i, ρ q * (fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i) =
      -fderiv ℝ p q (0, Pi.single i 1) - ρ q * fderiv ℝ Φ q (0, Pi.single i 1))
    (hBarotropic : ∀ q i,
      fderiv ℝ p q (0, Pi.single i 1) = ρ q * fderiv ℝ h q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  refine helmholtz_vorticity_flux_conserved U (fun q => h q + Φ q) hU (hh.add hΦ) ?_
    X hX hflow S hS m s t
  intro q i
  have hadd : fderiv ℝ (fun q => h q + Φ q) q = fderiv ℝ h q + fderiv ℝ Φ q :=
    ((hhd q).hasFDerivAt.add (hΦd q).hasFDerivAt).fderiv
  rw [hadd, _root_.add_apply]
  have hM := hMomentum q i
  rw [hBarotropic q i] at hM
  have hρq := (hρ q).ne'
  apply mul_left_cancel₀ hρq
  linear_combination hM

/-- Helmholtz's first theorem for incompressible Euler flow: Cauchy's vorticity formula
`F ω₀ = ω(t, X)` and transport of initial vortex lines to curves tangent to `ω(t, ·)`. -/
theorem helmholtz_incompressible_vortex_lines (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    materialDeformation X t a (eulerVorticity U (0, a)) = eulerVorticity U (t, X (t, a)) ∧
      HasDerivAt (fun y => X (t, γ y)) (σ s • eulerVorticity U (t, X (t, γ s))) s := by
  have hω : ∀ τ b, HasDerivAt (fun r => eulerVorticity U (r, X (r, b)))
      (materialDeformation U τ (X (τ, b)) (eulerVorticity U (τ, X (τ, b)))) τ := by
    intro τ b
    have h := euler_vorticity_stretching_along_flow U Q hU hQ hEuler X hX hflow τ b
    rw [hIncompressible, zero_smul, sub_zero,
      (material_deformation_hasFDerivAt U hU τ (X (τ, b))).fderiv] at h
    exact h
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  exact ⟨helmholtz_vorticity_cauchy_of_flow X U (eulerVorticity U) hX hU1 hzero hflow hω t a,
    helmholtz_vortex_line_of_flow X U (eulerVorticity U) hX hU1 hzero hflow hω γ σ hγ t s⟩

lemma euler_vorticity_contDiff (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (eulerVorticity U) := by
  rw [vorticity_eq U (hU.differentiable (by norm_num))]
  exact curlCLM.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))

/-- The curl of a C² velocity field is divergence-free. -/
theorem euler_vorticity_divergence_free (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (t : ℝ) (x : R3) :
    vectorFieldDivergence (fun y => eulerVorticity U (t, y)) x = 0 := by
  set D2 := fderiv ℝ (fderiv ℝ U) (t, x)
  have hSymU : ∀ v w, D2 v w = D2 w v :=
    (hU.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hω := vorticity_hasFDerivAt U hU (t, x)
  have hωy : HasFDerivAt (fun y => eulerVorticity U (t, y))
      ((curlCLM.comp D2).comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
    hω.comp x (hasFDerivAt_prodMk_right t x)
  rw [vectorFieldDivergence, hωy.fderiv]
  simp only [Fin.sum_univ_three, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    curlCLM_apply, cartesianCurl, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hSymU (0, Pi.single 1 1) (0, Pi.single 2 1), hSymU (0, Pi.single 0 1) (0, Pi.single 2 1),
    hSymU (0, Pi.single 0 1) (0, Pi.single 1 1)]
  ring

/-- Helmholtz's third theorem for the vorticity of a C² velocity field: equal strength at both
ends of a C²-parametrized vortex tube whose lateral faces are vortex surfaces. -/
theorem helmholtz_euler_tube_strength (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) (t : ℝ)
    (Φ : R3 → R3) (s₀ s₁ : ℝ) (W : Set R3)
    (hle : s₀ ≤ s₁) (hWopen : IsOpen W) (hBox : vortexTubeBox s₀ s₁ ⊆ W)
    (hΦ : ContDiffOn ℝ 2 Φ W)
    (hSideU : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 2 p) = 0)
    (hSideV : ∀ p ∈ vortexTubeBox s₀ s₁, (p 2 = 0 ∨ p 2 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 1 p) = 0) :
    vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₀ =
      vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₁ := by
  have hω : ContDiff ℝ 1 (fun y => eulerVorticity U (t, y)) :=
    (euler_vorticity_contDiff U hU).comp (contDiff_const.prodMk contDiff_id)
  exact helmholtz_vortex_tube_strength_eq (fun y => eulerVorticity U (t, y)) Φ s₀ s₁ W univ
    hle hWopen hBox hΦ isOpen_univ (mapsTo_univ _ _) hω.contDiffOn
    (fun p _ => euler_vorticity_divergence_free U hU t (Φ p)) hSideU hSideV

private lemma toMatrix_basisFun (L : R3 →L[ℝ] R3) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) L.toLinearMap =
      patchDeformationMatrix L := by
  ext i j
  simp [patchDeformationMatrix]

/-- Helmholtz's first theorem for Euler flow with a gradient acceleration (compressible allowed):
`J ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial vorticity are carried to
curves tangent to the current vorticity. -/
theorem helmholtz_vortex_lines_move_with_fluid (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    (materialDeformation X t a).det • eulerVorticity U (t, X (t, a)) =
        materialDeformation X t a (eulerVorticity U (0, a)) ∧
      HasDerivAt (fun y => X (t, γ y))
        ((σ s * (materialDeformation X t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hv : ∀ τ, Differentiable ℝ (fun y => U (τ, y)) :=
    fun τ y => (hUd _).comp y (hasFDerivAt_prodMk_right τ y).differentiableAt
  have hcauchy : ∀ b, (materialDeformation X t b).det • eulerVorticity U (t, X (t, b)) =
      materialDeformation X t b (eulerVorticity U (0, b)) := by
    intro b
    let A := fun r => materialDeformation U r (X (r, b))
    have hAeq : ∀ r, fderiv ℝ (fun y => U (r, y)) (X (r, b)) = A r :=
      fun r => (material_deformation_hasFDerivAt U hU r (X (r, b))).fderiv
    let g := fun r => (materialDeformation X r b).det • eulerVorticity U (r, X (r, b))
    let f := fun r => materialDeformation X r b (eulerVorticity U (0, b))
    have hag : ∀ r, HasDerivAt g (A r (g r)) r := by
      intro r
      have hJ := material_flow_jacobian_hasDerivAt (Pi.basisFun ℝ (Fin 3)) X
        (fun τ y => U (τ, y)) hX hv hflow r b
      have hω := euler_vorticity_stretching_along_flow U Q hU hQ hEuler X hX hflow r b
      rw [materialFlowDivergence, toMatrix_basisFun] at hJ
      have hprod := hJ.smul hω
      rw [hAeq] at hprod
      refine hprod.congr_deriv ?_
      simp only [g, map_smul, smul_sub, smul_smul]
      abel
    have haf : ∀ r, HasDerivAt f (A r (f r)) r := by
      intro r
      have h := material_deformation_hasDerivAt X (fun τ y => U (τ, y)) hX hv hflow r b
        (eulerVorticity U (0, b))
      rw [hAeq] at h
      exact h
    have hA : Continuous A := by
      have hXcurve : Continuous (fun r => (r, X (r, b))) :=
        continuous_id.prodMk (hX.continuous.comp (continuous_id.prodMk continuous_const))
      have hD : Continuous (fun r => fderiv ℝ U (r, X (r, b))) :=
        (hU.continuous_fderiv (by norm_num)).comp hXcurve
      unfold A materialDeformation
      exact hD.clm_comp continuous_const
    let l := min 0 t - 1
    let r := max 0 t + 1
    have hl0 : l < 0 := by dsimp [l]; linarith [min_le_left (0 : ℝ) t]
    have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) t]
    have hlt : l < t := by dsimp [l]; linarith [min_le_right (0 : ℝ) t]
    have hrt : t < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) t]
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image
      (f := fun τ => ‖A τ‖₊) hA.nnNorm.continuousOn
    have hLip (τ : ℝ) (hτ : τ ∈ Ioo l r) : LipschitzOnWith K (A τ) univ := by
      apply ((A τ).lipschitzWith.lipschitzOnWith).weaken
      exact hK (mem_image_of_mem _ ⟨hτ.1.le, hτ.2.le⟩)
    have hz : g 0 = f 0 := by
      simp only [g, f, hzero, material_deformation_initial X hX hzero]
      simp [ContinuousLinearMap.det]
    exact ODE_solution_unique_of_mem_Ioo hLip ⟨hl0, hr0⟩
      (fun τ _ => ⟨hag τ, trivial⟩) (fun τ _ => ⟨haf τ, trivial⟩) hz ⟨hlt, hrt⟩
  refine ⟨hcauchy a, ?_⟩
  have hline := (material_deformation_hasFDerivAt X hX t (γ s)).comp_hasDerivAt s (hγ s)
  refine hline.congr_deriv ?_
  rw [map_smul, ← hcauchy (γ s), smul_smul]

end Coelestis.ContinuumMechanics
