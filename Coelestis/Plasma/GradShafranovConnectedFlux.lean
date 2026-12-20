import Coelestis.Plasma.GradShafranovFluxChart

/-!
# PL-11 · Flux functions on connected regular levels

On an open meridional domain with a transverse flux coordinate, a scalar
whose differential is parallel to dψ is locally constant on each level.
The graph chart supplies a neighborhood in the level and differentiating
along the graph gives zero derivative. On a preconnected level, local
constancy is global, so the scalar factors through ψ. Applying this to
both pressure and toroidal flux gives their global representation on
such a domain. Critical and disconnected levels require more data.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set Metric
open scoped Topology

/-- A parallel differential implies local constancy on a regular flux level. -/
theorem gradShafranov_locally_constant_on_level
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (x : ℝ × ℝ) (hx : x ∈ D) (hTransverse : fderiv ℝ ψ x (0, 1) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ψ y = ψ x → F y = F x := by
  obtain ⟨g, hg₀, hg, hgraph, hchart⟩ :=
    gradShafranov_local_flux_chart ψ (fun _ => 1) x (hψ x hx) zero_lt_one
      continuousAt_const hTransverse
  let Γ := fun s => (s, g s)
  have hΓ₀ : Γ x.1 = x := by simp [Γ, hg₀]
  have hΓ : ContinuousAt Γ x.1 := continuousAt_id.prodMk hg.continuousAt
  have hΓD : ∀ᶠ s in 𝓝 x.1, Γ s ∈ D := hΓ.eventually_mem (hD.mem_nhds (by simpa [hΓ₀] using hx))
  have hGood : ∀ᶠ s in 𝓝 x.1, Γ s ∈ D ∧ ψ (Γ s) = ψ x ∧ DifferentiableAt ℝ g s := by
    filter_upwards [hΓD, hgraph, hg.eventually (by norm_num)] with s hs hψs hgs
    exact ⟨hs, hψs.2, hgs.differentiableAt (by norm_num)⟩
  obtain ⟨r, hr, hR⟩ := eventually_nhds_iff_ball.mp hGood
  have hdiff (s : ℝ) (hs : s ∈ ball x.1 r) :
      HasDerivAt (F ∘ Γ) 0 s := by
    obtain ⟨hDom, _, hgs⟩ := hR s hs
    have hΓ' := (hasDerivAt_id s).prodMk hgs.hasDerivAt
    have hψ' := ((hψ _ hDom).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hΓ'
    have hconst : (ψ ∘ Γ) =ᶠ[𝓝 s] fun _ => ψ x := by
      filter_upwards [isOpen_ball.mem_nhds hs] with y hy
      exact (hR y hy).2.1
    have hψzero : fderiv ℝ ψ (Γ s) (1, deriv g s) = 0 := by
      exact hψ'.deriv.symm.trans (hconst.deriv_eq.trans (deriv_const s (ψ x)))
    obtain ⟨a, ha⟩ := hparallel _ hDom
    have h := (hF _ hDom).hasFDerivAt.comp_hasDerivAt s hΓ'
    exact h.congr_deriv (by rw [ha, ContinuousLinearMap.smul_apply, hψzero, smul_zero])
  have hc : EqOn (F ∘ Γ) (fun _ => F x) (ball x.1 r) :=
    isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
      (fun s hs => (hdiff s hs).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
      (fun s hs => by rw [(hdiff s hs).deriv, deriv_const])
      (mem_ball_self hr) (by simp [Function.comp_def, hΓ₀])
  have hproj : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.1 ∈ ball x.1 r :=
    continuousAt_fst.eventually_mem (ball_mem_nhds _ hr)
  filter_upwards [hchart, hproj] with y hy hy'
  intro hψy
  have he : Γ y.1 = y := Prod.ext rfl (hy.mp hψy)
  simpa [Function.comp_def, he] using hc hy'

/-- A pressure or toroidal-flux scalar factors through poloidal flux
on a domain whose regular level sets are preconnected. -/
theorem gradShafranov_factor_through_connected_levels
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c}) :
    ∃ G : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) := by
  have hconst (c : ℝ) (x y : ℝ × ℝ) (hx : x ∈ D) (hy : y ∈ D)
      (hxc : ψ x = c) (hyc : ψ y = c) : F x = F y := by
    let S := {x ∈ D | ψ x = c}
    letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (hConnected c)
    let f : S → ℝ := fun z => F z
    have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 (fun z => by
      have hh := gradShafranov_locally_constant_on_level D hD ψ F hψ hF hparallel
        z z.property.1 (hTransverse z z.property.1)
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

/-- Differential factorization for both pressure and toroidal flux
on a regular domain with connected levels. -/
theorem gradShafranov_connected_flux_functions
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c})
    (hDet : ∀ x ∈ D,
      fderiv ℝ ψ x (1, 0) * fderiv ℝ F x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ F x (1, 0) ∧
      fderiv ℝ ψ x (1, 0) * fderiv ℝ p x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ p x (1, 0)) :
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) := by
  have hpRel (L M : (ℝ × ℝ) →L[ℝ] ℝ) (hn : M (0, 1) ≠ 0)
      (h : M (1, 0) * L (0, 1) = M (0, 1) * L (1, 0)) :
      ∃ a : ℝ, L = a • M := by
    let a := L (0, 1) / M (0, 1)
    have h₀ : L (1, 0) = a * M (1, 0) := by
      dsimp [a]
      field_simp [hn]
      linear_combination -h
    have h₁ : L (0, 1) = a * M (0, 1) := by
      exact (div_mul_cancel₀ _ hn).symm
    refine ⟨a, ?_⟩
    apply ContinuousLinearMap.ext
    intro y
    have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
      rcases y with ⟨x, y⟩
      simp
    calc
      L y = y.1 * L (1, 0) + y.2 * L (0, 1) := by
        simpa only [map_add, map_smul, smul_eq_mul] using congrArg L hy
      _ = (a • M) y := by
        have hMy : M y = y.1 * M (1, 0) + y.2 * M (0, 1) := by
          simpa only [map_add, map_smul, smul_eq_mul] using congrArg M hy
        simp only [h₀, h₁, ContinuousLinearMap.smul_apply, hMy, smul_eq_mul]
        ring
  obtain ⟨G, hG⟩ := gradShafranov_factor_through_connected_levels D hD ψ F hψ hF
    (fun x hx => hpRel _ _ (hTransverse x hx) (hDet x hx).1) hTransverse hConnected
  obtain ⟨P, hP⟩ := gradShafranov_factor_through_connected_levels D hD ψ p hψ hp
    (fun x hx => hpRel _ _ (hTransverse x hx) (hDet x hx).2) hTransverse hConnected
  exact ⟨G, P, fun x hx => ⟨hG x hx, hP x hx⟩⟩

/-- The cylindrical static balances themselves imply the two flux functions
under the regular connected-level hypotheses. -/
theorem gradShafranov_flux_functions_of_static_balance
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p Jφ : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ x ∈ D, 0 < x.1)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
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
  apply gradShafranov_connected_flux_functions D hD ψ F p hψ hF hp hTransverse hConnected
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


end Coelestis.Plasma
