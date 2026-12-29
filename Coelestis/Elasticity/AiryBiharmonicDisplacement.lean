import Coelestis.Elasticity.AiryStressFunction
import Coelestis.Elasticity.PlaneDisplacementFromCompatibility
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# EA-57 · Biharmonic Airy potential and compatible displacement

For a supplied C⁴ Airy potential on an open convex planar domain, constant
compliances `a ≠ 0` and `b` give a compatible small strain exactly when the
potential is biharmonic. A smooth cutoff localizes the global compatibility
identities, and the convex-domain Saint–Venant theorem reconstructs the
displacement with C³ components. The setting is classical pointwise plane
elasticity with a supplied potential and no prescribed boundary data.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity
open Filter Set
open scoped Topology

local notation "V₂" => LeanSolid.Math.Vector 2

/-- Cut off a local field inside the open set, preserving its germ at the base point. -/
private lemma airy_global_smooth_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set V₂} (hOpen : IsOpen Ω) {m : ℕ∞} {f : V₂ → F}
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f Ω) {x : V₂} (hx : x ∈ Ω) :
    ∃ g : V₂ → F, ContDiff ℝ (m : WithTop ℕ∞) g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hrΩ⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp (hOpen.mem_nhds hx)
  let B : ContDiffBump (toEuclidean x) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let χ : V₂ → ℝ := B ∘ toEuclidean
  have hχ : ContDiff ℝ (m : WithTop ℕ∞) χ := B.contDiff.comp toEuclidean.contDiff
  have hOne : χ =ᶠ[𝓝 x] (1 : V₂ → ℝ) :=
    B.eventuallyEq_one.comp_tendsto toEuclidean.continuous.continuousAt
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_⟩
  · by_cases hy : y ∈ Ω
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hOpen.mem_nhds hy))
    · have hOutside : y ∈ (Euclidean.closedBall x r)ᶜ := fun hyR => hy (hrΩ hyR)
      have hZero : (fun z => χ z • f z) =ᶠ[𝓝 y] fun _ => (0 : F) := by
        filter_upwards [Euclidean.isClosed_closedBall.isOpen_compl.mem_nhds hOutside] with z hz
        have hNot : toEuclidean z ∉ Function.support B := by
          rw [B.support_eq]
          exact fun hb => hz (Euclidean.ball_subset_closedBall hb)
        have hzχ : χ z = 0 := Function.notMem_support.mp hNot
        simp [hzχ]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  · filter_upwards [hOne] with z hz
    change χ z = 1 at hz
    simp [hz]

private lemma airy_partial_eventually_eq {f g : V₂ → ℝ} {x : V₂}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 2) : partialDeriv f i =ᶠ[𝓝 x] partialDeriv g i := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold partialDeriv
  rw [hy]

private lemma airy_compatibility_congr {f₁ f₂ f₃ g₁ g₂ g₃ : V₂ → ℝ} {x : V₂}
    (h₁ : f₁ =ᶠ[𝓝 x] g₁) (h₂ : f₂ =ᶠ[𝓝 x] g₂) (h₃ : f₃ =ᶠ[𝓝 x] g₃) :
    compatibility f₁ f₂ f₃ x = compatibility g₁ g₂ g₃ x := by
  unfold compatibility
  rw [(airy_partial_eventually_eq (airy_partial_eventually_eq h₁ 1) 1).eq_of_nhds,
    (airy_partial_eventually_eq (airy_partial_eventually_eq h₂ 0) 0).eq_of_nhds,
    (airy_partial_eventually_eq (airy_partial_eventually_eq h₃ 0) 1).eq_of_nhds]

private lemma airy_compatibility_eq_on_open {Ω : Set V₂} (hOpen : IsOpen Ω) (a b : ℝ)
    (φ : V₂ → ℝ) (hφ : ContDiffOn ℝ 4 φ Ω) {x : V₂} (hx : x ∈ Ω) :
    compatibility (strainXX a b φ) (strainYY a b φ) (strainXY a b φ) x = a * airyBilaplacian φ x := by
  obtain ⟨g, hg, hNear⟩ := airy_global_smooth_germ hOpen (m := 4) hφ hx
  have hXX : normalStressX g =ᶠ[𝓝 x] normalStressX φ :=
    airy_partial_eventually_eq (airy_partial_eventually_eq hNear 1) 1
  have hYY : normalStressY g =ᶠ[𝓝 x] normalStressY φ :=
    airy_partial_eventually_eq (airy_partial_eventually_eq hNear 0) 0
  have hH : partialDeriv (partialDeriv g 0) 1 =ᶠ[𝓝 x] partialDeriv (partialDeriv φ 0) 1 :=
    airy_partial_eventually_eq (airy_partial_eventually_eq hNear 0) 1
  have hStrXX : strainXX a b g =ᶠ[𝓝 x] strainXX a b φ := by
    filter_upwards [hXX, hYY] with y hy₁ hy₂
    simp only [strainXX, hy₁, hy₂]
  have hStrYY : strainYY a b g =ᶠ[𝓝 x] strainYY a b φ := by
    filter_upwards [hXX, hYY] with y hy₁ hy₂
    simp only [strainYY, hy₁, hy₂]
  have hStrXY : strainXY a b g =ᶠ[𝓝 x] strainXY a b φ := by
    filter_upwards [hH] with y hy
    simp only [strainXY, shearStress, hy]
  have hLap : airyBilaplacian g x = airyBilaplacian φ x := by
    unfold normalStressX at hXX
    unfold normalStressY at hYY
    unfold airyBilaplacian
    rw [(airy_partial_eventually_eq (airy_partial_eventually_eq hYY 0) 0).eq_of_nhds,
      (airy_partial_eventually_eq (airy_partial_eventually_eq hYY 1) 1).eq_of_nhds,
      (airy_partial_eventually_eq (airy_partial_eventually_eq hXX 1) 1).eq_of_nhds]
  rw [← airy_compatibility_congr hStrXX hStrYY hStrXY, airy_compatibility_eq a b g hg, hLap]

private lemma airy_compatible_strain_of_displacement_on_open {Ω : Set V₂} (hOpen : IsOpen Ω)
    (u : V₂ → V₂) (hu : ∀ i, ContDiffOn ℝ 3 (fun y => u y i) Ω)
    {f₁ f₂ f₃ : V₂ → ℝ}
    (hStrain : ∀ y ∈ Ω, strainField u y 0 0 = f₁ y ∧ strainField u y 1 1 = f₂ y ∧
      strainField u y 0 1 = f₃ y) {x : V₂} (hx : x ∈ Ω) : compatibility f₁ f₂ f₃ x = 0 := by
  obtain ⟨U, hU, hNear⟩ := airy_global_smooth_germ hOpen (m := 3) (contDiffOn_pi.mpr hu) hx
  have hComp (i : Fin 2) : (fun y => U y i) =ᶠ[𝓝 x] fun y => u y i := by
    filter_upwards [hNear] with y hy
    exact congrFun hy i
  have hStr (i j : Fin 2) : (fun y => strainField U y i j) =ᶠ[𝓝 x]
      fun y => strainField u y i j := by
    filter_upwards [airy_partial_eventually_eq (hComp i) j,
      airy_partial_eventually_eq (hComp j) i] with y hy₁ hy₂
    simp only [strainField_apply, hy₁, hy₂]
  have hStrXX : (fun y => strainField U y 0 0) =ᶠ[𝓝 x] f₁ := (hStr 0 0).trans (by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact (hStrain y hy).1)
  have hStrYY : (fun y => strainField U y 1 1) =ᶠ[𝓝 x] f₂ := (hStr 1 1).trans (by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact (hStrain y hy).2.1)
  have hStrXY : (fun y => strainField U y 0 1) =ᶠ[𝓝 x] f₃ := (hStr 0 1).trans (by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact (hStrain y hy).2.2)
  rw [← airy_compatibility_congr hStrXX hStrYY hStrXY]
  exact planeCompatibility_of_displacement U (contDiff_pi.mp hU) x

/-- Biharmonicity of an Airy potential is equivalent to its compliance strain
being realized by a classical displacement on the open convex domain. -/
theorem airy_biharmonic_iff_compatible_displacement {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (a b : ℝ) (ha : a ≠ 0) (φ : V₂ → ℝ)
    (hφ : ContDiffOn ℝ 4 φ Ω) :
    (∀ x ∈ Ω, airyBilaplacian φ x = 0) ↔
      ∃ u : V₂ → V₂, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
        ∀ x ∈ Ω, strainField u x 0 0 = strainXX a b φ x ∧
          strainField u x 1 1 = strainYY a b φ x ∧ strainField u x 0 1 = strainXY a b φ x := by
  have hPart (i : Fin 2) : ContDiffOn ℝ 3 (partialDeriv φ i) Ω :=
    (hφ.fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const
  have hPart₂ (i j : Fin 2) : ContDiffOn ℝ 2 (partialDeriv (partialDeriv φ i) j) Ω :=
    ((hPart i).fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const
  constructor
  · intro hLap
    have hXX : ContDiffOn ℝ 2 (strainXX a b φ) Ω :=
      (contDiffOn_const.mul (hPart₂ 1 1)).sub (contDiffOn_const.mul (hPart₂ 0 0))
    have hYY : ContDiffOn ℝ 2 (strainYY a b φ) Ω :=
      (contDiffOn_const.mul (hPart₂ 0 0)).sub (contDiffOn_const.mul (hPart₂ 1 1))
    have hXY : ContDiffOn ℝ 2 (strainXY a b φ) Ω := contDiffOn_const.mul (hPart₂ 0 1).neg
    exact plane_displacement_of_compatibility hConvex hOpen _ _ _ hXX hYY hXY fun x hx => by
      rw [airy_compatibility_eq_on_open hOpen a b φ hφ hx, hLap x hx, mul_zero]
  · rintro ⟨u, hu, hStrain⟩ x hx
    have hCompat := airy_compatible_strain_of_displacement_on_open hOpen u hu hStrain hx
    rw [airy_compatibility_eq_on_open hOpen a b φ hφ hx] at hCompat
    exact (mul_eq_zero.mp hCompat).resolve_left ha

end Coelestis.Elasticity
