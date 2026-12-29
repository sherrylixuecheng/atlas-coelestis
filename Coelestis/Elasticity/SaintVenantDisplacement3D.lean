import Coelestis.Elasticity.SaintVenantCompatibility3D
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# EA-61 · Saint–Venant sufficiency in three dimensions

On an open convex subset of LeanSolid's three-dimensional Cartesian
space, let ε be a componentwise C² strain field symmetric on the domain.
Assume the Saint–Venant component identities used in EA-61 hold for all
four index choices. Then some displacement with C³ components on the
domain has small strain equal to ε.

The strain derivatives define closed rotation forms. Integrate these
forms, antisymmetrize their potentials, and integrate the closed rows
obtained by adding the skew rotation to the strain. The domain may be
empty. The theorem concerns the component identities on open convex
sets.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

open Filter Set
open scoped Topology

local notation "V₃" => LeanSolid.Math.Vector 3

private noncomputable def coordForm3 (g : Fin 3 → V₃ → ℝ) (x : V₃) : V₃ →L[ℝ] ℝ :=
  ∑ i, g i x • ContinuousLinearMap.proj i

private lemma derivative_coord_sum {f : V₃ → ℝ} (x v : V₃) :
    fderiv ℝ f x v = ∑ j : Fin 3, v j * partialDeriv f j x := by
  have hv : (∑ j : Fin 3, v j • (Pi.single j 1 : V₃)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, partialDeriv]

private lemma diffAt_of_open_contDiff {Ω : Set V₃} (hOpen : IsOpen Ω)
    {g : V₃ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : ContDiffOn ℝ k g Ω)
    {a : V₃} (ha : a ∈ Ω) : DifferentiableAt ℝ g a := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := mod_cast hk
  exact ((hg.of_le h1).differentiableOn one_ne_zero a ha).differentiableAt (hOpen.mem_nhds ha)

private lemma partial3_sub {f g : V₃ → ℝ} {x : V₃}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialDeriv (fun y => f y - g y) j x = partialDeriv f j x - partialDeriv g j x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma partial3_eqOn {Ω : Set V₃} (hOpen : IsOpen Ω) {f g : V₃ → ℝ}
    (hfg : EqOn f g Ω) (i : Fin 3) : EqOn (partialDeriv f i) (partialDeriv g i) Ω := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hfg hy
  unfold partialDeriv
  rw [h.fderiv_eq]

private lemma partial3_contDiff {Ω : Set V₃} (hOpen : IsOpen Ω) {g : V₃ → ℝ}
    (hg : ContDiffOn ℝ 2 g Ω) (j : Fin 3) :
    ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (partialDeriv g j) Ω :=
  (hg.fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const

private lemma exists_potential3 {Ω : Set V₃} (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (k : ℕ) (hk : 1 ≤ k) (g : Fin 3 → V₃ → ℝ)
    (hg : ∀ i, ContDiffOn ℝ k (g i) Ω)
    (hClosed : ∀ a ∈ Ω, ∀ i j, partialDeriv (g i) j a = partialDeriv (g j) i a) :
    ∃ f : V₃ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f Ω ∧
      ∀ a ∈ Ω, ∀ i, partialDeriv f i a = g i a := by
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
  · unfold partialDeriv
    rw [(hf a ha).fderiv]
    simp [coordForm3, Pi.single_apply, mul_ite]

/-- A symmetric C² strain satisfying the component compatibility identities
on an open convex domain is the small strain of a C³ displacement. -/
theorem saintVenant_displacement_of_compatibility_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x)
    (hCompat : ∀ x ∈ Ω, ∀ i j k l,
      partialDeriv (partialDeriv (ε i j) k) l x +
        partialDeriv (partialDeriv (ε k l) i) j x -
        partialDeriv (partialDeriv (ε i k) j) l x -
        partialDeriv (partialDeriv (ε j l) i) k x = 0) :
    ∃ u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x := by
  have hSymm₁ (i j k : Fin 3) :
      EqOn (partialDeriv (ε i j) k) (partialDeriv (ε j i) k) Ω :=
    partial3_eqOn hOpen (fun _ hx => hSymm _ hx i j) k
  have hSymm₂ (i j k l : Fin 3) :
      EqOn (partialDeriv (partialDeriv (ε i j) k) l)
        (partialDeriv (partialDeriv (ε j i) k) l) Ω :=
    partial3_eqOn hOpen (hSymm₁ i j k) l
  have hPartial (i j k : Fin 3) : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞)
      (partialDeriv (ε i j) k) Ω := partial3_contDiff hOpen (hSmooth i j) k
  have hDPart (i j k : Fin 3) (x : V₃) (hx : x ∈ Ω) :
      DifferentiableAt ℝ (partialDeriv (ε i j) k) x :=
    diffAt_of_open_contDiff hOpen le_rfl (hPartial i j k) hx
  let G (i j k : Fin 3) (x : V₃) := partialDeriv (ε i k) j x - partialDeriv (ε j k) i x
  have hG (i j k : Fin 3) : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (G i j k) Ω :=
    (hPartial i k j).sub (hPartial j k i)
  have hClosed (i j : Fin 3) (x : V₃) (hx : x ∈ Ω) (k l : Fin 3) :
      partialDeriv (G i j k) l x = partialDeriv (G i j l) k x := by
    change partialDeriv (fun y => partialDeriv (ε i k) j y - partialDeriv (ε j k) i y) l x =
      partialDeriv (fun y => partialDeriv (ε i l) j y - partialDeriv (ε j l) i y) k x
    rw [partial3_sub (hDPart i k j x hx) (hDPart j k i x hx),
      partial3_sub (hDPart i l j x hx) (hDPart j l i x hx)]
    linarith only [hCompat x hx i k j l, hCompat x hx j k i l, hSymm₂ i j k l hx,
      partial_partial_comm_at ((hSmooth k l).contDiffAt (hOpen.mem_nhds hx)) i j]
  have hPotentials (i j : Fin 3) :
      ∃ v : V₃ → ℝ, ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) v Ω ∧
        ∀ x ∈ Ω, ∀ k, partialDeriv v k x = G i j k x :=
    exists_potential3 hConvex hOpen 1 le_rfl (G i j) (hG i j) (hClosed i j)
  choose v hvC hv using hPotentials
  let w (i j : Fin 3) (x : V₃) : ℝ := (1 / 2 : ℝ) * (v i j x - v j i x)
  have hWC (i j : Fin 3) : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (w i j) Ω := by
    have hc : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (fun _ : V₃ => (1 / 2 : ℝ)) Ω :=
      contDiffOn_const
    exact hc.mul ((hvC i j).sub (hvC j i))
  have hDε (i j : Fin 3) (x : V₃) (hx : x ∈ Ω) : DifferentiableAt ℝ (ε i j) x :=
    diffAt_of_open_contDiff hOpen (by norm_num : 1 ≤ 2) (hSmooth i j) hx
  have hDW (i j : Fin 3) (x : V₃) (hx : x ∈ Ω) : DifferentiableAt ℝ (w i j) x :=
    diffAt_of_open_contDiff hOpen (by norm_num : 1 ≤ 2) (hWC i j) hx
  have hW (i j k : Fin 3) (x : V₃) (hx : x ∈ Ω) : partialDeriv (w i j) k x = G i j k x := by
    have hVi := diffAt_of_open_contDiff hOpen (by norm_num : 1 ≤ 2) (hvC i j) hx
    have hVj := diffAt_of_open_contDiff hOpen (by norm_num : 1 ≤ 2) (hvC j i) hx
    change partialDeriv (fun y => (1 / 2 : ℝ) * (v i j y - v j i y)) k x = _
    have hsub : DifferentiableAt ℝ (fun y => v i j y - v j i y) x := hVi.sub hVj
    rw [partial_const_mul_at (1 / 2) hsub k, partial3_sub hVi hVj, hv i j x hx k, hv j i x hx k]
    dsimp only [G]
    ring
  let F (i j : Fin 3) (x : V₃) := ε i j x + w i j x
  have hFC (i j : Fin 3) : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (F i j) Ω :=
    (hSmooth i j).add (hWC i j)
  have hF (i : Fin 3) (x : V₃) (hx : x ∈ Ω) (j k : Fin 3) :
      partialDeriv (F i j) k x = partialDeriv (F i k) j x := by
    unfold F
    rw [partial_add_at (hDε i j x hx) (hDW i j x hx),
      partial_add_at (hDε i k x hx) (hDW i k x hx), hW i j k x hx, hW i k j x hx]
    dsimp only [G]
    rw [hSymm₁ j k i hx]
    ring
  have hDisplacement (i : Fin 3) :
      ∃ u : V₃ → ℝ, ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) u Ω ∧
        ∀ x ∈ Ω, ∀ j, partialDeriv u j x = F i j x :=
    exists_potential3 hConvex hOpen 2 (by norm_num) (F i) (hFC i) (hF i)
  choose u huC hu using hDisplacement
  refine ⟨fun x i => u i x, huC, fun x hx i j => ?_⟩
  rw [strainField_apply]
  change (1 / 2 : ℝ) * (partialDeriv (u i) j x + partialDeriv (u j) i x) = ε i j x
  rw [hu i x hx j, hu j x hx i]
  dsimp only [F, w]
  rw [hSymm x hx j i]
  ring

end Coelestis.Elasticity
