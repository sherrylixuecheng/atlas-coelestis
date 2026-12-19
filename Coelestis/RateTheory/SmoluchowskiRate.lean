import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smoluchowski diffusion-limited rate constant `k = 4πDR`

Theory: a reactant diffuses with diffusion coefficient `D` around a perfectly absorbing sphere of
radius `R` in three dimensions. In the steady state with spherical symmetry the concentration
`c(r)` obeys the radial Laplace equation `(r² c′(r))′ = 0` for `r > R`, with the absorbing
condition `c(R) = 0` and bulk value `c(r) → c∞` as `r → ∞`. The unique solution is
`c(r) = c∞ (1 − R/r)`, and the total inward flux `4π r² D c′(r)` through every sphere `r > R` equals
`4π D R c∞`. Dividing by the bulk concentration gives the Smoluchowski rate constant `k = 4πDR`.

Setting and assumptions (explicit hypotheses below):
* `R > 0` is the encounter (absorption) radius; `D > 0` is the diffusion coefficient. For two
  diffusing spheres the usual reading is relative diffusion, `D = D_A + D_B`, `R = R_A + R_B`;
  this identification is interpretation and is not proved here.
* `c` is differentiable on `(R, ∞)` and `r ↦ r² c′(r)` has derivative `0` there (the radial form of
  `∇²c = 0` for a spherically symmetric field).
* `c` is right-continuous at `R` with `c(R) = 0` (perfect absorption) and `c(r) → c∞` at infinity.

Version: steady state, single absorbing sphere, radial ordinary differential equation. The
reduction of the three-dimensional Laplace equation to its radial form is not part of the claim.

Proof sketch: by the mean value theorem `r² c′(r)` is a constant `K` on `(R, ∞)`; then
`c(r) + K/r` has zero derivative there and is a constant `A`. The limit at infinity gives
`A = c∞` and right-continuity at `R` with `c(R) = 0` gives `K = c∞ R`.

Not covered: the transient Smoluchowski rate `4πDR (1 + R/√(πDt))`; partially absorbing
(Collins–Kimball) boundaries; the Debye factor for a radial interaction potential (a natural
follow-up proposition); conversion to molar units by Avogadro's constant; the derivation of the
radial equation from `∇²c = 0` in `ℝ³`.

Catalogue id: not yet assigned (canon batch B, direction 17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology

/-- Smoluchowski steady profile `c(r) = c∞ (1 − R/r)` around an absorbing sphere of radius `R`. -/
noncomputable def smoluchowskiProfile (cInf R r : ℝ) : ℝ :=
  cInf * (1 - R / r)

/-- Smoluchowski diffusion-limited rate constant `k = 4π D R`. -/
noncomputable def smoluchowskiRate (D R : ℝ) : ℝ :=
  4 * Real.pi * D * R

/-- Total inward diffusive flux `4π r² D c′(r)` of a radial profile `c` through the sphere of
radius `r`. -/
noncomputable def radialInwardFlux (D : ℝ) (c : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * D * deriv c r

private theorem profile_hasDerivAt (cInf R s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (smoluchowskiProfile cInf R) (cInf * R / s ^ 2) s := by
  have h := (((hasDerivAt_inv hs).const_mul R).const_sub 1).const_mul cInf
  convert h using 1
  · funext y
    simp [smoluchowskiProfile, div_eq_mul_inv]
  · field_simp

/-- A function with zero derivative on `(R, ∞)` is constant there. -/
private theorem const_on_Ioi (f : ℝ → ℝ) (R : ℝ)
    (hf : ∀ r ∈ Set.Ioi R, HasDerivAt f 0 r) :
    ∀ x ∈ Set.Ioi R, ∀ y ∈ Set.Ioi R, f x = f y := by
  have key : ∀ x ∈ Set.Ioi R, ∀ y, x < y → f x = f y := by
    intro x hx y hxy
    have hsub : Set.Icc x y ⊆ Set.Ioi R := fun z hz =>
      lt_of_lt_of_le (Set.mem_Ioi.mp hx) hz.1
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hxy
      (fun z hz => (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hf z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have : f y - f x = 0 := by
      have := hslope.symm
      rw [div_eq_zero_iff] at this
      exact this.resolve_right hne
    linarith
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact key x hx y hxy
  · rfl
  · exact (key y hy x hxy).symm

/-- The profile solves the radial Laplace equation `(r² c′)′ = 0` at every `r > 0`. -/
theorem smoluchowskiProfile_radialLaplace (cInf R r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * deriv (smoluchowskiProfile cInf R) s) 0 r := by
  apply (hasDerivAt_const r (cInf * R)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [(profile_hasDerivAt cInf R s hs.ne').deriv]
  field_simp

/-- The profile vanishes on the absorbing sphere and tends to the bulk value at infinity. -/
theorem smoluchowskiProfile_boundary (cInf R : ℝ) (hR : 0 < R) :
    smoluchowskiProfile cInf R R = 0 ∧
      Tendsto (smoluchowskiProfile cInf R) atTop (𝓝 cInf) := by
  refine ⟨by simp [smoluchowskiProfile, hR.ne'], ?_⟩
  have h : Tendsto (fun r : ℝ => R / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (tendsto_const_nhds (x := (1 : ℝ)).sub h).const_mul cInf
  have hc : cInf * (1 - 0) = cInf := by ring
  rw [hc] at h2
  exact h2

/-- **Uniqueness.** Every solution of the absorbing-sphere boundary-value problem on `[R, ∞)` is
the Smoluchowski profile. -/
theorem smoluchowski_unique (cInf R : ℝ) (c : ℝ → ℝ) (hR : 0 < R)
    (hDiff : DifferentiableOn ℝ c (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * deriv c s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R)
    (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ici R, c r = smoluchowskiProfile cInf R r := by
  have hp : R + 1 ∈ Set.Ioi R := by simp
  -- Step 1: `r² c′(r) = K` on `(R, ∞)`.
  set K := (R + 1) ^ 2 * deriv c (R + 1) with hK
  have hKr : ∀ r ∈ Set.Ioi R, r ^ 2 * deriv c r = K :=
    fun r hr => const_on_Ioi _ R hRadial r hr (R + 1) hp
  have hcd : ∀ r ∈ Set.Ioi R, HasDerivAt c (deriv c r) r := fun r hr =>
    ((hDiff r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  -- Step 2: `c(r) + K/r = A` on `(R, ∞)`.
  have hh : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => c s + K * s⁻¹) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    have h := (hcd r hr).add ((hasDerivAt_inv hr0).const_mul K)
    convert h using 1
    rw [← hKr r hr]
    field_simp
    ring
  set A := c (R + 1) + K * (R + 1)⁻¹ with hA
  have hcA : ∀ r ∈ Set.Ioi R, c r = A - K * r⁻¹ := by
    intro r hr
    have := const_on_Ioi _ R hh r hr (R + 1) hp
    rw [hA, ← this]
    ring
  -- Step 3: the limit at infinity gives `A = c∞`.
  have hAinf : A = cInf := by
    have hlim : Tendsto (fun r : ℝ => A - K * r⁻¹) atTop (𝓝 (A - K * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul K)
    have hev : (fun r : ℝ => A - K * r⁻¹) =ᶠ[atTop] c := by
      filter_upwards [eventually_gt_atTop R] with r hr
      exact (hcA r hr).symm
    rw [mul_zero, sub_zero] at hlim
    exact tendsto_nhds_unique (hlim.congr' hev) hBulk
  -- Step 4: right-continuity at `R` gives `K = c∞ R`.
  have hKval : K = cInf * R := by
    have hc : Tendsto c (𝓝[>] R) (𝓝 0) := by
      have := (hCont.mono Set.Ioi_subset_Ici_self).tendsto
      rwa [hAbsorb] at this
    have hlim : Tendsto (fun r : ℝ => A - K * r⁻¹) (𝓝[>] R) (𝓝 (A - K * R⁻¹)) :=
      ((continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_inv₀ hR.ne'))).tendsto).mono_left
        nhdsWithin_le_nhds
    have hev : (fun r : ℝ => A - K * r⁻¹) =ᶠ[𝓝[>] R] c := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hcA r hr).symm
    have h0 : A - K * R⁻¹ = 0 := tendsto_nhds_unique (hlim.congr' hev) hc
    rw [hAinf] at h0
    field_simp at h0
    linarith
  intro r hr
  rcases (Set.mem_Ici.mp hr).eq_or_lt with heq | hlt
  · subst heq
    rw [hAbsorb]
    exact (smoluchowskiProfile_boundary cInf R hR).1.symm
  · rw [hcA r hlt, hAinf, hKval, smoluchowskiProfile]
    field_simp

/-- **Smoluchowski rate.** For every solution of the absorbing-sphere problem the inward flux
through each sphere `r > R` equals `k c∞` with `k = 4πDR`. The hypothesis `hD` is the physical
sign of the diffusion coefficient; the identity itself does not use it. -/
theorem smoluchowski_flux (D cInf R : ℝ) (c : ℝ → ℝ) (hD : 0 < D) (hR : 0 < R)
    (hDiff : DifferentiableOn ℝ c (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * deriv c s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R)
    (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ioi R, radialInwardFlux D c r = smoluchowskiRate D R * cInf := by
  intro r hr
  have hEq := smoluchowski_unique cInf R c hR hDiff hRadial hCont hAbsorb hBulk
  have hev : c =ᶠ[𝓝 r] smoluchowskiProfile cInf R := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hEq s (Set.mem_Ici.mpr (le_of_lt hs))
  have hr0 : r ≠ 0 := (hR.trans hr).ne'
  rw [radialInwardFlux, smoluchowskiRate, hev.deriv_eq,
    (profile_hasDerivAt cInf R r hr0).deriv]
  field_simp

end Coelestis.RateTheory
