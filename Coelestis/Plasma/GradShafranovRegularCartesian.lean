import Coelestis.Plasma.GradShafranovRegularFlux
import Coelestis.Plasma.GradShafranovCartesian

/-!
# PL-29 · Cartesian equilibrium from regular meridional flux levels

On an open positive-radius meridional domain, assume a globally C² flux ψ with nonzero
differential on the domain, preconnected levels, differentiable toroidal function F and
pressure p, and positive permeability μ. The cylindrical balance uses the current from
the flux operator. A transverse line and its local inverse give differentiable profiles
on the attained flux values. The chain rule yields the scalar equation, and a smooth
cutoff extends each profile germ to a differentiable function for the Cartesian theorem.
No assumption of a single transverse coordinate is needed. Critical levels, the axis,
disconnected levels and boundary conditions are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- A differentiable quantity factoring through a regular flux has a differentiable
profile at every attained value, even if the profile is arbitrary outside the image. -/
theorem gradShafranov_profile_differentiable
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (hFactor : ∀ q ∈ D, F q = G (ψ q))
    (q : ℝ × ℝ) (hq : q ∈ D) (hψ : ContDiffAt ℝ 1 ψ q)
    (hRegular : fderiv ℝ ψ q ≠ 0) (hF : DifferentiableAt ℝ F q) :
    DifferentiableAt ℝ G (ψ q) := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ψ q v ≠ 0 := by
    by_contra! hall
    exact hRegular (ContinuousLinearMap.ext hall)
  let line : ℝ → ℝ × ℝ := fun t => q + t • v
  have hline : ContDiff ℝ 1 line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hzero : line 0 = q := by simp [line]
  have hder : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  let f := ψ ∘ line
  have hf : ContDiffAt ℝ 1 f 0 := by
    apply ContDiffAt.comp 0 _ hline.contDiffAt
    rwa [hzero]
  have hd : HasDerivAt f (fderiv ℝ ψ q v) 0 := by
    have h := (hψ.differentiableAt (by decide)).hasFDerivAt
    rw [← hzero] at h
    simpa only [hzero] using h.comp_hasDerivAt 0 hder
  have hs := hf.hasStrictDerivAt hd (by decide)
  let inv := hs.localInverse f _ 0 hv
  have hinv : inv (ψ q) = 0 := by
    have h : inv (f 0) = 0 := (hs.eventually_left_inverse hv).self_of_nhds
    simpa [f, hzero] using h
  have hi : DifferentiableAt ℝ inv (ψ q) := by
    have h := (hs.to_localInverse hv).hasDerivAt.differentiableAt
    simpa [f, hzero] using h
  have hsection : DifferentiableAt ℝ (line ∘ inv) (ψ q) :=
    (hline.differentiable (by decide) _).comp _ hi
  have hbase : (line ∘ inv) (ψ q) = q := by simp [hinv, hzero]
  have hnear : ∀ᶠ s in 𝓝 (ψ q), (line ∘ inv) s ∈ D :=
    hsection.continuousAt (hD.mem_nhds (hbase.symm ▸ hq))
  have hright : ∀ᶠ s in 𝓝 (ψ q), ψ ((line ∘ inv) s) = s := by
    simpa [f, hzero, inv] using hs.eventually_right_inverse hv
  have hcomp : DifferentiableAt ℝ (F ∘ line ∘ inv) (ψ q) :=
    DifferentiableAt.comp _ (hbase.symm ▸ hF) hsection
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hnear, hright] with s hsD hsψ
  exact ((hFactor _ hsD).trans (congrArg G hsψ)).symm

private theorem gs_extend_profile (G : ℝ → ℝ) (s : ℝ)
    (h : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ G t) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ g =ᶠ[𝓝 s] G := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump s := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun t => b t * G t, fun t => ?_, ?_⟩
  · by_cases ht : t ∈ Metric.ball s r
    · exact ((b.contDiff (n := 1)).differentiable (by decide) t).mul (hball ht)
    have hdist : r ≤ dist t s := le_of_not_gt ht
    apply (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt (continuousAt_id.dist continuousAt_const)
      (show r / 2 < dist t s by linarith)] with u hu
    change r / 2 < dist u s at hu
    rw [b.zero_of_le_dist (le_of_lt hu), zero_mul]
  · filter_upwards [b.eventuallyEq_one] with t ht
    rw [ht, Pi.one_apply, one_mul]


/-- The cylindrical equilibrium determines differentiable flux profiles and the
Grad–Shafranov equation. At each Cartesian point above the domain the profile germs
admit differentiable representatives satisfying Cartesian force balance. -/
theorem gradShafranov_regular_cartesian_equilibrium
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ q ∈ D, 0 < q.1) (hψ : ContDiff ℝ 2 ψ)
    (hF : ∀ q ∈ D, DifferentiableAt ℝ F q) (hp : ∀ q ∈ D, DifferentiableAt ℝ p q)
    (hRegular : ∀ q ∈ D, fderiv ℝ ψ q ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {q ∈ D | ψ q = c})
    (hBalance : ∀ q ∈ D,
      let BR := -fluxDerivZ ψ q / q.1
      let BZ := fluxDerivR ψ q / q.1
      let Bφ := F q / q.1
      let JR := -fluxDerivZ F q / (μ * q.1)
      let JZ := fluxDerivR F q / (μ * q.1)
      let Jφ := -gradShafranovOperator q.1 (fluxDerivR ψ q)
        (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) / (μ * q.1)
      Jφ * BZ - JZ * Bφ = fluxDerivR p q ∧
        JR * Bφ - Jφ * BR = fluxDerivZ p q ∧ JZ * BR - JR * BZ = 0) :
    ∃ G P : ℝ → ℝ, (∀ q ∈ D, F q = G (ψ q) ∧ p q = P (ψ q)) ∧
      (∀ q ∈ D, DifferentiableAt ℝ G (ψ q) ∧ DifferentiableAt ℝ P (ψ q) ∧
        gradShafranovOperator q.1 (fluxDerivR ψ q)
          (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
          G (ψ q) * deriv G (ψ q) + μ * q.1 ^ 2 * deriv P (ψ q) = 0) ∧
      (∀ x : Fin 3 → ℝ, (cylRadius x, x 2) ∈ D →
        ∃ g w : ℝ → ℝ, Differentiable ℝ g ∧ Differentiable ℝ w ∧
          g =ᶠ[𝓝 (ψ (cylRadius x, x 2))] G ∧ w =ᶠ[𝓝 (ψ (cylRadius x, x 2))] P ∧
          ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ g) x) (axisymField ψ g x) i =
            partialDeriv3 (fun y => w (ψ (cylRadius y, y 2))) x i) := by
  have hSmooth : ∀ q ∈ D, ContDiffAt ℝ 1 ψ q :=
    fun q _ => hψ.contDiffAt.of_le (by decide)
  obtain ⟨G, P, hGP⟩ := gradShafranov_flux_functions_of_regular_static_balance
    D hD ψ F p (fun q => -gradShafranovOperator q.1 (fluxDerivR ψ q)
      (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) / (μ * q.1))
    μ hμ hR hSmooth hF hp hRegular hConnected hBalance
  have hG := fun q hq => gradShafranov_profile_differentiable D hD ψ F G
    (fun u hu => (hGP u hu).1) q hq (hSmooth q hq) (hRegular q hq) (hF q hq)
  have hP := fun q hq => gradShafranov_profile_differentiable D hD ψ p P
    (fun u hu => (hGP u hu).2) q hq (hSmooth q hq) (hRegular q hq) (hp q hq)
  have hreg (q : ℝ × ℝ) (hq : q ∈ D) : fluxDerivR ψ q ≠ 0 ∨ fluxDerivZ ψ q ≠ 0 := by
    by_contra! h
    apply hRegular q hq
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, map_add, map_smul, map_smul]
    change v.1 • fluxDerivR ψ q + v.2 • fluxDerivZ ψ q = 0
    simp [h]
  have hchain (H : ℝ × ℝ → ℝ) (U : ℝ → ℝ) (q : ℝ × ℝ) (hq : q ∈ D)
      (hEq : ∀ u ∈ D, H u = U (ψ u)) (hU : DifferentiableAt ℝ U (ψ q)) :
      fderiv ℝ H q = deriv U (ψ q) • fderiv ℝ ψ q := by
    have h := hU.hasDerivAt.comp_hasFDerivAt q
      (hψ.differentiable (by decide) q).hasFDerivAt
    have he : H =ᶠ[𝓝 q] U ∘ ψ := (eventually_mem_set.mpr (hD.mem_nhds hq)).mono (fun u hu => hEq u hu)
    exact (h.congr_of_eventuallyEq he).fderiv
  have hscalar (q : ℝ × ℝ) (hq : q ∈ D) :
      gradShafranovOperator q.1 (fluxDerivR ψ q)
        (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
        G (ψ q) * deriv G (ψ q) + μ * q.1 ^ 2 * deriv P (ψ q) = 0 := by
    have hcf := hchain F G q hq (fun u hu => (hGP u hu).1) (hG q hq)
    have hcp := hchain p P q hq (fun u hu => (hGP u hu).2) (hP q hq)
    apply (gradShafranov_iff_poloidal_balance _ _ _ _ _ _ _ _ _
      (hR q hq) hμ (hreg q hq)).mp
    obtain ⟨hr, hz, _⟩ := hBalance q hq
    simp only [fluxDerivR, fluxDerivZ, hcf, hcp, smul_apply, smul_eq_mul,
      (hGP q hq).1] at hr hz ⊢
    constructor
    · convert hr using 1
      ring
    · convert hz using 1
      ring
  refine ⟨G, P, hGP, fun q hq => ⟨hG q hq, hP q hq, hscalar q hq⟩, ?_⟩
  intro x hx
  let q := (cylRadius x, x 2)
  have hnear : ∀ᶠ s in 𝓝 (ψ q), s ∈ ψ '' D := by
    have h := (hSmooth q hx).hasStrictFDerivAt_fderiv (by decide)
    have hs : Function.Surjective (fderiv ℝ ψ q) := by
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ψ q v ≠ 0 := by
        by_contra! hall
        exact hRegular q hx (ContinuousLinearMap.ext hall)
      intro s
      exact ⟨(s / fderiv ℝ ψ q v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    rw [← h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
    exact image_mem_map (hD.mem_nhds hx)
  obtain ⟨g, hg, eg⟩ := gs_extend_profile G (ψ q) (hnear.mono fun _ ⟨u, hu, he⟩ =>
    he ▸ hG u hu)
  obtain ⟨w, hw, ew⟩ := gs_extend_profile P (ψ q) (hnear.mono fun _ ⟨u, hu, he⟩ =>
    he ▸ hP u hu)
  refine ⟨g, w, hg, hw, eg, ew, ?_⟩
  apply (gradShafranov_cartesian_iff ψ g (deriv g) w (deriv w) μ x hψ
    (fun s => (hg s).hasDerivAt) (fun s => (hw s).hasDerivAt) hμ (hR q hx) (hreg q hx)).mpr
  have eqg := eg.eq_of_nhds
  have edg := eg.deriv_eq
  have edw := ew.deriv_eq
  change gradShafranovOperator q.1 (fluxDerivR ψ q)
    (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
    g (ψ q) * deriv g (ψ q) + μ * q.1 ^ 2 * deriv w (ψ q) = 0
  rw [eqg, edg, edw]
  exact hscalar q hx

end Coelestis.Plasma
