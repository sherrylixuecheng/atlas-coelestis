import Coelestis.Plasma.GradShafranovConnectedFlux

/-!
# PL-11 · Flux functions on connected regular levels, including closed flux surfaces

**Theory.** In a static axisymmetric MHD equilibrium the toroidal field function F = R B_φ and
the pressure p are constant on every connected flux surface of the poloidal flux ψ, so they are
functions of ψ alone (the step before the Grad–Shafranov equation Δ*ψ + F F′ + μ R² p′ = 0).

**Setting and assumptions.** Meridional half-plane coordinates (R, Z) as `ℝ × ℝ`; an open
domain D with R > 0 on D (the symmetry axis is excluded); permeability μ > 0; ψ is C¹ on D; F and
p are differentiable on D; the field is B = (−ψ_Z/R, F/R, ψ_R/R) and the poloidal current is
J = (−F_Z/(μR), J_φ, F_R/(μR)), and the three components of the static force balance J × B = ∇p
hold on D. Regularity (explicit): ∇ψ ≠ 0 at every point of D. Every level set of ψ in D is
preconnected.

**Version.** This removes the transverse hypothesis ψ_Z ≠ 0 of PL-39, which excludes closed
nested flux surfaces. With only ∇ψ ≠ 0 the result covers the tokamak case on any annular region
of nested closed flux surfaces around (but not containing) the magnetic axis; the test file
checks it for circular surfaces (R − 2)² + Z² = c, 0 < c < 1.

**Proof sketch.** At a point with ψ_R ≠ 0 apply the PL-39 local lemma after exchanging the
two coordinates; the toroidal balance and the poloidal balance make dF and dp parallel to dψ
wherever dψ ≠ 0; local constancy on a preconnected level is global.

**Not covered.** The magnetic axis and other critical points of ψ, disconnected levels,
existence of nested flux surfaces, and the Grad–Shafranov equation itself (PL-29).

Catalogue id: PL-11. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- A continuous linear form on `ℝ × ℝ` vanishing on both unit vectors is zero. -/
private theorem gs_clm_eq_zero_of_basis (L : (ℝ × ℝ) →L[ℝ] ℝ)
    (h₁ : L (1, 0) = 0) (h₂ : L (0, 1) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
    rcases y with ⟨x, y⟩
    simp
  rw [hy, map_add, map_smul, map_smul, h₁, h₂]
  simp

/-- A parallel differential implies local constancy on a level of ψ through any point
where dψ ≠ 0. -/
theorem gradShafranov_locally_constant_on_regular_level
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (x : ℝ × ℝ) (hx : x ∈ D) (hRegular : fderiv ℝ ψ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ψ y = ψ x → F y = F x := by
  by_cases hZ : fderiv ℝ ψ x (0, 1) = 0
  swap
  · exact gradShafranov_locally_constant_on_level D hD ψ F hψ hF hparallel x hx hZ
  have hRad : fderiv ℝ ψ x (1, 0) ≠ 0 := fun h =>
    hRegular (gs_clm_eq_zero_of_basis _ h hZ)
  let σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hσ (y : ℝ × ℝ) : σ y = y.swap := rfl
  have hσσ (y : ℝ × ℝ) : σ (σ y) = y := by simp [hσ]
  have hD' : IsOpen (σ ⁻¹' D) := hD.preimage σ.continuous
  have hψ' : ∀ y ∈ σ ⁻¹' D, ContDiffAt ℝ 1 (ψ ∘ σ) y := fun y hy =>
    (hψ _ hy).comp y σ.contDiff.contDiffAt
  have hF' : ∀ y ∈ σ ⁻¹' D, DifferentiableAt ℝ (F ∘ σ) y := fun y hy =>
    (hF _ hy).comp y σ.differentiableAt
  have hpar' : ∀ y ∈ σ ⁻¹' D, ∃ a : ℝ, fderiv ℝ (F ∘ σ) y = a • fderiv ℝ (ψ ∘ σ) y := by
    intro y hy
    obtain ⟨a, ha⟩ := hparallel _ hy
    refine ⟨a, ?_⟩
    rw [σ.comp_right_fderiv, σ.comp_right_fderiv, ha]
    rfl
  have hx' : σ x ∈ σ ⁻¹' D := by simpa [mem_preimage, hσσ] using hx
  have hT' : fderiv ℝ (ψ ∘ σ) (σ x) (0, 1) ≠ 0 := by
    rw [σ.comp_right_fderiv, hσσ]
    simpa [hσ] using hRad
  have hloc := gradShafranov_locally_constant_on_level (σ ⁻¹' D) hD' (ψ ∘ σ) (F ∘ σ)
    hψ' hF' hpar' (σ x) hx' hT'
  have hmap := (σ.continuous.tendsto x).eventually hloc
  filter_upwards [hmap] with y hy
  simpa [Function.comp_def, hσσ] using hy

/-- A pressure or toroidal-field scalar with differential parallel to dψ factors through ψ on a
domain where dψ never vanishes and every level is preconnected. -/
theorem gradShafranov_factor_through_regular_levels
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (hRegular : ∀ x ∈ D, fderiv ℝ ψ x ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c}) :
    ∃ G : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) := by
  have hconst (c : ℝ) (x y : ℝ × ℝ) (hx : x ∈ D) (hy : y ∈ D)
      (hxc : ψ x = c) (hyc : ψ y = c) : F x = F y := by
    let S := {x ∈ D | ψ x = c}
    let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (hConnected c)
    let f : S → ℝ := fun z => F z
    have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 (fun z => by
      have hh := gradShafranov_locally_constant_on_regular_level D hD ψ F hψ hF hparallel
        z z.property.1 (hRegular z z.property.1)
      have hSub : Tendsto (Subtype.val : S → ℝ × ℝ) (𝓝 z) (𝓝 z.val) :=
        continuousAt_subtypeVal
      filter_upwards [hSub.eventually hh] with t ht
      exact ht (t.property.2.trans z.property.2.symm))
    exact hf.apply_eq_of_preconnectedSpace ⟨x, hx, hxc⟩ ⟨y, hy, hyc⟩
  classical
  let G : ℝ → ℝ := fun c =>
    if hc : ∃ x ∈ D, ψ x = c then F (Classical.choose hc) else 0
  refine ⟨G, fun x hx => ?_⟩
  let he : ∃ y ∈ D, ψ y = ψ x := ⟨x, hx, rfl⟩
  dsimp [G]
  rw [dif_pos he]
  exact hconst _ x (Classical.choose he) hx (Classical.choose_spec he).1 rfl
    (Classical.choose_spec he).2

/-- **PL-11 (flux functions on regular connected levels).** The cylindrical static force
balances imply that the toroidal field function F and the pressure p are functions of ψ on an
open domain away from the axis where ∇ψ never vanishes and every level of ψ is preconnected;
closed nested flux surfaces are allowed. -/
theorem gradShafranov_flux_functions_of_regular_static_balance
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p Jφ : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ x ∈ D, 0 < x.1)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hRegular : ∀ x ∈ D, fderiv ℝ ψ x ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c})
    (hBalance : ∀ x ∈ D,
      let BR := -fderiv ℝ ψ x (0, 1) / x.1
      let BZ := fderiv ℝ ψ x (1, 0) / x.1
      let Bφ := F x / x.1
      let JR := -fderiv ℝ F x (0, 1) / (μ * x.1)
      let JZ := fderiv ℝ F x (1, 0) / (μ * x.1)
      Jφ x * BZ - JZ * Bφ = fderiv ℝ p x (1, 0) ∧
        JR * Bφ - Jφ x * BR = fderiv ℝ p x (0, 1) ∧ JZ * BR - JR * BZ = 0) :
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) := by
  -- Two forms with vanishing 2×2 determinant, the second nonzero, are parallel.
  have hpRel (L M : (ℝ × ℝ) →L[ℝ] ℝ) (hn : M ≠ 0)
      (h : M (1, 0) * L (0, 1) = M (0, 1) * L (1, 0)) :
      ∃ a : ℝ, L = a • M := by
    have hdecomp (N : (ℝ × ℝ) →L[ℝ] ℝ) (y : ℝ × ℝ) : N y = y.1 * N (1, 0) + y.2 * N (0, 1) := by
      have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
        rcases y with ⟨x, y⟩
        simp
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg N hy
    by_cases hZ : M (0, 1) = 0
    · have hRad : M (1, 0) ≠ 0 := fun h0 => hn (gs_clm_eq_zero_of_basis M h0 hZ)
      let a := L (1, 0) / M (1, 0)
      have h₀ : L (1, 0) = a * M (1, 0) := (div_mul_cancel₀ _ hRad).symm
      have h₁ : L (0, 1) = a * M (0, 1) := by
        rw [hZ, mul_zero]
        rw [hZ, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hRad
      refine ⟨a, ContinuousLinearMap.ext fun y => ?_⟩
      rw [hdecomp L y, ContinuousLinearMap.smul_apply, hdecomp M y, h₀, h₁, smul_eq_mul]
      ring
    · let a := L (0, 1) / M (0, 1)
      have h₀ : L (1, 0) = a * M (1, 0) := by
        dsimp [a]
        field_simp [hZ]
        linear_combination -h
      have h₁ : L (0, 1) = a * M (0, 1) := (div_mul_cancel₀ _ hZ).symm
      refine ⟨a, ContinuousLinearMap.ext fun y => ?_⟩
      rw [hdecomp L y, ContinuousLinearMap.smul_apply, hdecomp M y, h₀, h₁, smul_eq_mul]
      ring
  -- The balances force the two determinant conditions.
  have hDet : ∀ x ∈ D,
      fderiv ℝ ψ x (1, 0) * fderiv ℝ F x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ F x (1, 0) ∧
      fderiv ℝ ψ x (1, 0) * fderiv ℝ p x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ p x (1, 0) := by
    intro x hx
    let r := x.1
    let a := fderiv ℝ ψ x (1, 0)
    let b := fderiv ℝ ψ x (0, 1)
    let c := fderiv ℝ F x (1, 0)
    let d := fderiv ℝ F x (0, 1)
    let e := fderiv ℝ p x (1, 0)
    let f := fderiv ℝ p x (0, 1)
    have hr : r ≠ 0 := (hR x hx).ne'
    obtain ⟨hRad, hAxial, hTor⟩ := hBalance x hx
    change Jφ x * (a / r) - c / (μ * r) * (F x / r) = e at hRad
    change (-d / (μ * r)) * (F x / r) - Jφ x * (-b / r) = f at hAxial
    change c / (μ * r) * (-b / r) - (-d / (μ * r)) * (a / r) = 0 at hTor
    field_simp [hμ.ne', hr] at hRad hAxial hTor
    have h1 : a * d = b * c := by linear_combination hTor
    have h2 : μ * r ^ 2 * (a * f - b * e) = 0 := by
      linear_combination -a * hAxial + b * hRad - F x * (sub_eq_zero.mpr h1)
    have h3 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hμ.ne' (pow_ne_zero _ hr))
    exact ⟨h1, sub_eq_zero.mp h3⟩
  obtain ⟨G, hG⟩ := gradShafranov_factor_through_regular_levels D hD ψ F hψ hF
    (fun x hx => hpRel _ _ (hRegular x hx) (hDet x hx).1) hRegular hConnected
  obtain ⟨P, hP⟩ := gradShafranov_factor_through_regular_levels D hD ψ p hψ hp
    (fun x hx => hpRel _ _ (hRegular x hx) (hDet x hx).2) hRegular hConnected
  exact ⟨G, P, fun x hx => ⟨hG x hx, hP x hx⟩⟩

end Coelestis.Plasma
