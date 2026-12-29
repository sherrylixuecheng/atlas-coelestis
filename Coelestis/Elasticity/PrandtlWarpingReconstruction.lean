import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import LeanSolid.Math.Calculus.Theorems
import PDE.Analysis.Calculus.LocalExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EA-19 · Saint–Venant warping reconstructed from the Prandtl stress function

On an open convex Cartesian domain, a supplied C³ Prandtl stress function
with no axial derivative and planar Laplacian `−2μα` gives a C³ warping
function with no axial derivative and zero planar Laplacian. The native
Saint–Venant displacement realizes the supplied Prandtl shear stresses and
has zero body-force-free Navier–Lamé residual. Convexity allows integrating
the compatible strain-to-warping 1-form. The setting includes open convex
cylinders; no boundary conditions or existence of the Prandtl input are assumed.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion ContinuumMechanics.NavierLame
open LeanSolid.Math Filter Set
open scoped Topology

local notation "V₃" => Fin 3 → ℝ

-- The coordinate use of Mathlib's Poincaré lemma follows SaintVenantDisplacement3D.
private noncomputable def coordForm3 (g : Fin 3 → V₃ → ℝ) (x : V₃) : V₃ →L[ℝ] ℝ :=
  ∑ i, g i x • ContinuousLinearMap.proj i

private lemma derivative_coord_sum {f : V₃ → ℝ} (x v : V₃) :
    fderiv ℝ f x v = ∑ j : Fin 3, v j * pd f j x := by
  have hv : (∑ j : Fin 3, v j • (Pi.single j 1 : V₃)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, pd]

private lemma diffAt_of_open_contDiff {Ω : Set V₃} (hOpen : IsOpen Ω)
    {g : V₃ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : ContDiffOn ℝ k g Ω)
    {a : V₃} (ha : a ∈ Ω) : DifferentiableAt ℝ g a := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := mod_cast hk
  exact ((hg.of_le h1).differentiableOn one_ne_zero a ha).differentiableAt (hOpen.mem_nhds ha)

private lemma torsion_pd_eqOn {Ω : Set V₃} (hOpen : IsOpen Ω) {f g : V₃ → ℝ}
    (hfg : EqOn f g Ω) (i : Fin 3) : EqOn (pd f i) (pd g i) Ω := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hfg hy
  unfold pd
  rw [h.fderiv_eq]

private lemma exists_torsion_potential {Ω : Set V₃} (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (k : ℕ) (hk : 1 ≤ k) (g : Fin 3 → V₃ → ℝ)
    (hg : ∀ i, ContDiffOn ℝ k (g i) Ω)
    (hClosed : ∀ a ∈ Ω, ∀ i j, pd (g i) j a = pd (g j) i a) :
    ∃ f : V₃ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f Ω ∧
      ∀ a ∈ Ω, ∀ i, pd f i a = g i a := by
  have hω (a : V₃) (ha : a ∈ Ω) :
      HasFDerivAt (coordForm3 g)
        (∑ i : Fin 3, (fderiv ℝ (g i) a).smulRight (ContinuousLinearMap.proj i)) a :=
    HasFDerivAt.fun_sum fun i _ =>
      (diffAt_of_open_contDiff hOpen hk (hg i) ha).hasFDerivAt.smul_const
        (ContinuousLinearMap.proj i : V₃ →L[ℝ] ℝ)
  obtain ⟨f, hf⟩ := hConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := coordForm3 g) hOpen
    (fun a ha => (hω a ha).differentiableAt.differentiableWithinAt)
    (fun a ha v w => by
      rw [(hω a ha).fderiv]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, derivative_coord_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hClosed a ha j i]
      ring)
  refine ⟨f, ?_, fun a ha i => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
    refine ⟨fun a ha => (hf a ha).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hωC : ContDiffOn ℝ k (coordForm3 g) Ω :=
      ContDiffOn.sum (s := Finset.univ) fun i _ =>
        (hg i).smul_const (ContinuousLinearMap.proj i : V₃ →L[ℝ] ℝ)
    exact hωC.congr fun a ha => (hf a ha).fderiv
  · unfold pd
    rw [(hf a ha).fderiv]
    simp [coordForm3, Pi.single_apply, mul_ite]

private lemma torsion_pd_near {f g : V₃ → ℝ} {x : V₃}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 3) : pd f i =ᶠ[𝓝 x] pd g i := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold pd
  rw [hy]

private lemma torsion_warping_stress_and_equilibrium_on_open {Ω : Set V₃}
    (hOpen : IsOpen Ω) (μ α : ℝ) {ψ : V₃ → ℝ} (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hAxial : ∀ x ∈ Ω, pd ψ 2 x = 0) (hHarmonic : ∀ x ∈ Ω, planeLap ψ x = 0)
    {x : V₃} (hx : x ∈ Ω) :
    2 * μ * strain (disp α ψ) 0 2 x = μ * α * (pd ψ 0 x - x 1) ∧
    2 * μ * strain (disp α ψ) 1 2 x = μ * α * (pd ψ 1 x + x 0) ∧
    ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0 := by
  obtain ⟨g, hg, _, hψg⟩ := (hψ.contDiffAt (hOpen.mem_nhds hx)).exists_contDiff_compactSupport_eventuallyEq
    (m := 3)
  have hgDiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDisp (i : Fin 3) : disp α ψ i =ᶠ[𝓝 x] disp α g i := by
    filter_upwards [hψg] with y hy
    fin_cases i <;> simp [disp, hy]
  have hStrain (i j : Fin 3) : strain (disp α ψ) i j =ᶠ[𝓝 x] strain (disp α g) i j := by
    filter_upwards [torsion_pd_near (hDisp i) j, torsion_pd_near (hDisp j) i] with y hi hj
    simp only [strain, hi, hj]
  have hDiv : div (disp α ψ) =ᶠ[𝓝 x] div (disp α g) := by
    filter_upwards [torsion_pd_near (hDisp 0) 0, torsion_pd_near (hDisp 1) 1,
      torsion_pd_near (hDisp 2) 2] with y h0 h1 h2
    simp only [div, Fin.sum_univ_three, h0, h1, h2]
  have hDivZero : EqOn (div (disp α ψ)) 0 Ω := by
    intro y hy
    have hψDiff := diffAt_of_open_contDiff hOpen (by decide : 1 ≤ 3) hψ hy
    have hPD0 : pd (disp α ψ 0) 0 y = 0 := by
      have hs := strain_disp_00 (α := α) (ψ := ψ) y
      unfold strain at hs
      linarith
    have hPD1 : pd (disp α ψ 1) 1 y = 0 := by
      have hs := strain_disp_11 (α := α) (ψ := ψ) y
      unfold strain at hs
      linarith
    have hPD2 : pd (disp α ψ 2) 2 y = 0 := by
      change partialDeriv (fun z => α * ψ z) 2 y = 0
      rw [partial_const_mul_at α hψDiff]
      change α * pd ψ 2 y = 0
      rw [hAxial y hy, mul_zero]
    simp only [div, Fin.sum_univ_three, hPD0, hPD1, hPD2, add_zero, Pi.zero_apply]
  have hDivDerivZero (i : Fin 3) : pd (div (disp α g)) i x = 0 := by
    rw [← (torsion_pd_near hDiv i).eq_of_nhds,
      torsion_pd_eqOn hOpen hDivZero i hx]
    simp [pd]
  have hLap : lap g x = 0 := by
    have hAt (j : Fin 3) : pd (pd g j) j x = pd (pd ψ j) j x :=
      (torsion_pd_near (torsion_pd_near hψg j) j).eq_of_nhds.symm
    have hZero : pd (pd ψ 2) 2 x = 0 := by
      have hAx : EqOn (pd ψ 2) (fun _ => 0) Ω := hAxial
      rw [torsion_pd_eqOn hOpen hAx 2 hx, pd_const]
    have hPlane := hHarmonic x hx
    unfold planeLap at hPlane
    rw [lap, Fin.sum_univ_three, hAt 0, hAt 1, hAt 2, hZero, add_zero, hPlane]
  refine ⟨?_, ?_, fun lam i => ?_⟩
  · rw [(hStrain 0 2).eq_of_nhds, strain_disp_02 hgDiff,
      ← (torsion_pd_near hψg 0).eq_of_nhds]
    ring
  · rw [(hStrain 1 2).eq_of_nhds, strain_disp_12 hgDiff,
      ← (torsion_pd_near hψg 1).eq_of_nhds]
    ring
  · have hRes : res lam μ (disp α ψ) i x = res lam μ (disp α g) i x := by
      unfold res
      rw [(torsion_pd_near hDiv i).eq_of_nhds]
      have hEach (j : Fin 3) : pd (strain (disp α ψ) i j) j x = pd (strain (disp α g) i j) j x :=
        (torsion_pd_near (hStrain i j) j).eq_of_nhds
      simp only [hEach]
    rw [hRes, res_eq (contDiff_disp hg)]
    change -(μ * lap (disp α g i) x + (lam + μ) * pd (div (disp α g)) i x) = 0
    rw [hDivDerivZero, mul_zero, add_zero]
    fin_cases i
    · simp [lap_disp_0 (α := α) (ψ := g)]
    · simp [lap_disp_1 (α := α) (ψ := g)]
    · simp [lap_disp_2 hg, hLap]

/-- The Poisson equation for a supplied axially independent Prandtl function
is sufficient for a harmonic warping, exact torsion shear and strong equilibrium. -/
theorem prandtl_reconstructs_torsion_warping {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (μ α : ℝ) (hμ : μ ≠ 0) (hα : α ≠ 0)
    (Φ : V₃ → ℝ) (hΦ : ContDiffOn ℝ 3 Φ Ω)
    (hAxial : ∀ x ∈ Ω, pd Φ 2 x = 0)
    (hPoisson : ∀ x ∈ Ω, planeLap Φ x = -2 * μ * α) :
    ∃ ψ : V₃ → ℝ, ContDiffOn ℝ 3 ψ Ω ∧
      ∀ x ∈ Ω, pd ψ 2 x = 0 ∧ planeLap ψ x = 0 ∧
        2 * μ * strain (disp α ψ) 0 2 x = pd Φ 1 x ∧
        2 * μ * strain (disp α ψ) 1 2 x = -pd Φ 0 x ∧
        ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0 := by
  let c := (μ * α)⁻¹
  let g₀ (x : V₃) := x 1 + c * pd Φ 1 x
  let g₁ (x : V₃) := -x 0 + (-c) * pd Φ 0 x
  let g : Fin 3 → V₃ → ℝ := ![g₀, g₁, fun _ => 0]
  have hCϕ (i : Fin 3) : ContDiffOn ℝ 2 (pd Φ i) Ω :=
    (hΦ.fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const
  have hSmoothCoord (i : Fin 3) : ContDiffOn ℝ 2 (fun x : V₃ => x i) Ω :=
    (ContinuousLinearMap.proj i : V₃ →L[ℝ] ℝ).contDiff.contDiffOn
  have hc : ContDiffOn ℝ 2 (fun _ : V₃ => c) Ω := contDiffOn_const
  have hSmooth : ∀ i, ContDiffOn ℝ 2 (g i) Ω := by
    intro i
    fin_cases i
    · exact (hSmoothCoord 1).add (hc.mul (hCϕ 1))
    · exact (hSmoothCoord 0).neg.add (hc.neg.mul (hCϕ 0))
    · exact contDiffOn_const
  have hd₀ (j : Fin 3) (x : V₃) (hx : x ∈ Ω) :
      pd g₀ j x = (if j = 1 then 1 else 0) + c * pd (pd Φ 1) j x := by
    change partialDeriv (fun y => y 1 + c * pd Φ 1 y) j x = _
    have h₁ := diffAt_of_open_contDiff hOpen (by decide : 1 ≤ 2) (hSmoothCoord 1) hx
    have h₂ := diffAt_of_open_contDiff hOpen (by decide : 1 ≤ 2) (hCϕ 1) hx
    rw [partial_add_at h₁ (h₂.const_mul c), partial_const_mul_at c h₂]
    change pd (fun y => y 1) j x + _ = _
    rw [ContinuumMechanics.Torsion.pd_coord]
    rfl
  have hd₁ (j : Fin 3) (x : V₃) (hx : x ∈ Ω) :
      pd g₁ j x = -(if j = 0 then 1 else 0) + (-c) * pd (pd Φ 0) j x := by
    change partialDeriv (fun y => -y 0 + (-c) * pd Φ 0 y) j x = _
    have h₁ := diffAt_of_open_contDiff hOpen (by decide : 1 ≤ 2) (hSmoothCoord 0) hx
    have hNeg : DifferentiableAt ℝ (fun y : V₃ => -y 0) x := h₁.neg
    have h₂ := diffAt_of_open_contDiff hOpen (by decide : 1 ≤ 2) (hCϕ 0) hx
    rw [partial_add_at hNeg (h₂.const_mul (-c)), partial_neg, partial_const_mul_at (-c) h₂]
    change -pd (fun y => y 0) j x + _ = _
    rw [ContinuumMechanics.Torsion.pd_coord]
    rfl
  have hMixed (x : V₃) (hx : x ∈ Ω) (i j : Fin 3) : pd (pd Φ i) j x = pd (pd Φ j) i x :=
    partial_partial_comm_at ((hΦ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hOpen.mem_nhds hx)) i j
  have hAxial₂ (i : Fin 3) (x : V₃) (hx : x ∈ Ω) : pd (pd Φ i) 2 x = 0 := by
    have hZero : EqOn (pd Φ 2) (fun _ => 0) Ω := hAxial
    rw [hMixed x hx i 2, torsion_pd_eqOn hOpen hZero i hx, pd_const]
  have h01 (x : V₃) (hx : x ∈ Ω) : pd g₀ 1 x = pd g₁ 0 x := by
    rw [hd₀ 1 x hx, hd₁ 0 x hx]
    change 1 + c * pd (pd Φ 1) 1 x = -1 + (-c) * pd (pd Φ 0) 0 x
    have hLap := hPoisson x hx
    unfold planeLap at hLap
    have hScaled := congrArg (fun z => c * z) hLap
    have hcMul : c * (μ * α) = 1 := inv_mul_cancel₀ (mul_ne_zero hμ hα)
    nlinarith only [hScaled, hcMul]
  have h02 (x : V₃) (hx : x ∈ Ω) : pd g₀ 2 x = 0 := by
    rw [hd₀ 2 x hx, hAxial₂ 1 x hx]
    norm_num
  have h12 (x : V₃) (hx : x ∈ Ω) : pd g₁ 2 x = 0 := by
    rw [hd₁ 2 x hx, hAxial₂ 0 x hx]
    norm_num
  have hClosed (x : V₃) (hx : x ∈ Ω) (i j : Fin 3) : pd (g i) j x = pd (g j) i x := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01 x hx
    · change pd g₀ 2 x = pd (fun _ => 0) 0 x
      rw [h02 x hx, pd_const]
    · exact (h01 x hx).symm
    · rfl
    · change pd g₁ 2 x = pd (fun _ => 0) 1 x
      rw [h12 x hx, pd_const]
    · change pd (fun _ => 0) 0 x = pd g₀ 2 x
      rw [h02 x hx, pd_const]
    · change pd (fun _ => 0) 1 x = pd g₁ 2 x
      rw [h12 x hx, pd_const]
    · rfl
  obtain ⟨ψ, hψ, hGrad⟩ := exists_torsion_potential hConvex hOpen 2 (by decide) g
    (by simpa using hSmooth) hClosed
  have hψC : ContDiffOn ℝ 3 ψ Ω := by simpa using hψ
  have hψAxial (x : V₃) (hx : x ∈ Ω) : pd ψ 2 x = 0 := hGrad x hx 2
  have hψHarmonic (x : V₃) (hx : x ∈ Ω) : planeLap ψ x = 0 := by
    have h₀ : EqOn (pd ψ 0) g₀ Ω := fun y hy => hGrad y hy 0
    have h₁ : EqOn (pd ψ 1) g₁ Ω := fun y hy => hGrad y hy 1
    rw [planeLap, torsion_pd_eqOn hOpen h₀ 0 hx, torsion_pd_eqOn hOpen h₁ 1 hx,
      hd₀ 0 x hx, hd₁ 1 x hx, hMixed x hx 1 0]
    norm_num
  refine ⟨ψ, hψC, fun x hx => ⟨hψAxial x hx, hψHarmonic x hx, ?_⟩⟩
  obtain ⟨hτ₁, hτ₂, hRes⟩ := torsion_warping_stress_and_equilibrium_on_open
    hOpen μ α hψC hψAxial hψHarmonic hx
  have hGrad₀ : pd ψ 0 x = g₀ x := hGrad x hx 0
  have hGrad₁ : pd ψ 1 x = g₁ x := hGrad x hx 1
  refine ⟨?_, ?_, hRes⟩
  · rw [hτ₁, hGrad₀]
    dsimp [g₀, c]
    field_simp [hμ, hα]
    ring
  · rw [hτ₂, hGrad₁]
    dsimp [g₁, c]
    field_simp [hμ, hα]
    ring

end Coelestis.Elasticity
