import Coelestis.Elasticity.EshelbyWeightedConfocalExteriorExtension
import Coelestis.Elasticity.EshelbyEllipsoidConfocalBiPotential
import Coelestis.Elasticity.EshelbyCenteredBallDerivativeExchange

/-!
# EA-14 · Smooth exterior continuation of the radius volume potential

The global radius-potential identity writes the actual ellipsoid's
bi-potential in terms of three density powers and derivatives of their
weighted confocal potentials. The smooth signed cutoff supplies a local
continuation of each exterior branch. Differentiating those continuations
gives a smooth continuation of the exterior radius volume potential itself.
This is an exterior-trace step for Eshelby's ellipsoid (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private noncomputable abbrev D := kelvinPartial

private theorem line_derivative (x : X) (i : Fin 3) :
    HasDerivAt (kelvinTranslate x i) (Pi.single i (1 : ℝ)) 0 := by
  have hEq : kelvinTranslate x i = fun t : ℝ => x + t • Pi.single i (1 : ℝ) := by
    funext t l
    simp [kelvinTranslate, Pi.single_apply, smul_eq_mul]
  rw [hEq]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : X)).const_add x

private theorem axis_eq_fderiv {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    D f i x = fderiv ℝ f x (Pi.single i 1) := by
  have h0 : kelvinTranslate x i 0 = x := by funext l; simp [kelvinTranslate]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line_derivative x i) h0.symm).deriv

/-- A coordinate derivative of a smooth germ is smooth at its base point. -/
theorem eshelby_kelvin_partial_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin 3) : ContDiffAt ℝ ∞ (kelvinPartial f i) x := by
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hEv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    obtain ⟨U, hU, hC⟩ := hf.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨S, hSU, hO, hxS⟩ := mem_nhds_iff.mp hU
    filter_upwards [hO.mem_nhds hxS] with y hy
    exact (hC.contDiffAt (Filter.mem_of_superset (hO.mem_nhds hy) hSU)).differentiableAt one_ne_zero
  apply (hF.clm_apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : X => Pi.single i (1 : ℝ)) x)).congr_of_eventuallyEq
  exact hEv.mono fun y hy => axis_eq_fderiv hy i

/-- Coordinate derivatives preserve local agreement restricted to an open phase. -/
theorem eshelby_kelvin_partial_eventually_eq_phase {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, y ∈ U → f y = g y) (i : Fin 3) :
    ∀ᶠ y in 𝓝 x, y ∈ U → kelvinPartial f i y = kelvinPartial g i y := by
  obtain ⟨T, hT, hO, hxT⟩ := mem_nhds_iff.mp h
  have hEq : EqOn f g (T ∩ U) := fun y hy => (hT hy.1) hy.2
  filter_upwards [hO.mem_nhds hxT] with y hy hyU
  exact eshelby_partial_eqOn (hO.inter hU) hEq i ⟨hy, hyU⟩

private theorem axis_second (f : X → ℝ) (x : X) (i : Fin 3) :
    deriv (deriv (fun t => f (kelvinTranslate x i t))) 0 = D (D f i) i x := by
  let g (t : ℝ) := f (kelvinTranslate x i t)
  have hG (t : ℝ) : deriv g t = D f i (kelvinTranslate x i t) := by
    have hEq : (fun s => f (kelvinTranslate (kelvinTranslate x i t) i s)) =
        (fun s => g (t + s)) := by
      funext s
      congr 1
      funext l
      simp only [kelvinTranslate]
      ring
    change deriv g t = deriv (fun s => f (kelvinTranslate (kelvinTranslate x i t) i s)) 0
    rw [hEq, deriv_comp_const_add, add_zero]
  change deriv (deriv g) 0 = deriv (fun t => D f i (kelvinTranslate x i t)) 0
  rw [funext hG]

set_option maxHeartbeats 650000 in
private theorem radius_cartesian (a : X) (ha : ∀ i, 0 < a i) (x : X) :
    eshelbyEllipsoidBiPotential a (toLp 2 x) =
      -(1 / 2 : ℝ) * ((∑ j, x j ^ 2) * eshelbyWeightedConfocalPotential a x 0 +
        ∑ i : Fin 3, (a i ^ 2 * x i * D (fun y => eshelbyWeightedConfocalPotential a y 1) i x +
          (a i ^ 4 / 8) * D (D (fun y => eshelbyWeightedConfocalPotential a y 2) i) i x +
          (a i ^ 2 / 2) * eshelbyWeightedConfocalPotential a x 1)) := by
  rw [eshelby_ellipsoid_bipotential_eq_confocal a ha]
  have hN : ‖(toLp 2 x : Position)‖ ^ 2 = ∑ j, x j ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖x j‖)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hT (i : Fin 3) (t : ℝ) : ofLp ((toLp 2 x : Position) + t • toLp 2 (Pi.single i 1)) =
      kelvinTranslate x i t := by
    funext j
    simp [kelvinTranslate, smul_eq_mul]
  have hD (i : Fin 3) :
      deriv (fun t => eshelbyWeightedConfocalPotential a (kelvinTranslate x i t) 1) 0 =
        D (fun y => eshelbyWeightedConfocalPotential a y 1) i x := rfl
  have hD₂ (i : Fin 3) :
      deriv (deriv (fun t => eshelbyWeightedConfocalPotential a (kelvinTranslate x i t) 2)) 0 =
        D (D (fun y => eshelbyWeightedConfocalPotential a y 2) i) i x :=
    axis_second (fun y => eshelbyWeightedConfocalPotential a y 2) x i
  simp only [eshelbyEllipsoidConfocalBiPotential, hN, hT, hD, hD₂]

/-- The actual exterior radius potential has a smooth local continuation at every ellipsoid interface point. -/
theorem eshelby_ellipsoid_bipotential_exterior_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 →
        g y = eshelbyEllipsoidBiPotential a (toLp 2 y)) := by
  let U : Set X := {y | 1 < eshelbyConfocalLevel a y 0}
  have hU : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  obtain ⟨g₀, hg₀, h₀⟩ := eshelby_weighted_confocal_exterior_extension a x ha 0 hx
  obtain ⟨g₁, hg₁, h₁⟩ := eshelby_weighted_confocal_exterior_extension a x ha 1 hx
  obtain ⟨g₂, hg₂, h₂⟩ := eshelby_weighted_confocal_exterior_extension a x ha 2 hx
  let Q (m : ℕ) (y : X) := eshelbyWeightedConfocalPotential a y m
  let g (y : X) := -(1 / 2 : ℝ) * ((∑ j, y j ^ 2) * g₀ y +
    ∑ i : Fin 3, (a i ^ 2 * y i * D g₁ i y + (a i ^ 4 / 8) * D (D g₂ i) i y + (a i ^ 2 / 2) * g₁ y))
  have hD₁ (i : Fin 3) : ∀ᶠ y in 𝓝 x, y ∈ U → D g₁ i y = D (Q 1) i y :=
    eshelby_kelvin_partial_eventually_eq_phase hU h₁ i
  have hD₂ (i : Fin 3) : ∀ᶠ y in 𝓝 x, y ∈ U → D (D g₂ i) i y = D (D (Q 2) i) i y :=
    eshelby_kelvin_partial_eventually_eq_phase hU (eshelby_kelvin_partial_eventually_eq_phase hU h₂ i) i
  have hD₁' : ∀ᶠ y in 𝓝 x, ∀ i : Fin 3, y ∈ U → D g₁ i y = D (Q 1) i y :=
    eventually_all.mpr hD₁
  have hD₂' : ∀ᶠ y in 𝓝 x, ∀ i : Fin 3, y ∈ U → D (D g₂ i) i y = D (D (Q 2) i) i y :=
    eventually_all.mpr hD₂
  have hC (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : X => y i) x :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt
  have hSq : ContDiffAt ℝ ∞ (fun y : X => ∑ j, y j ^ 2) x :=
    ContDiffAt.sum fun j _ => (hC j).pow 2
  have hJ (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : X =>
      a i ^ 2 * y i * D g₁ i y + (a i ^ 4 / 8) * D (D g₂ i) i y + (a i ^ 2 / 2) * g₁ y) x :=
    (((contDiffAt_const.mul (hC i)).mul (eshelby_kelvin_partial_contDiffAt hg₁ i)).add
      (contDiffAt_const.mul (eshelby_kelvin_partial_contDiffAt (eshelby_kelvin_partial_contDiffAt hg₂ i) i))).add
      (contDiffAt_const.mul hg₁)
  refine ⟨g, contDiffAt_const.mul ((hSq.mul hg₀).add (ContDiffAt.sum fun j _ => hJ j)), ?_⟩
  filter_upwards [h₀, h₁, hD₁', hD₂'] with y hy₀ hy₁ hyD₁ hyD₂ hy
  have hyU : y ∈ U := hy
  rw [radius_cartesian a ha]
  unfold g
  rw [hy₀ hy]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [hyD₁ i hyU, hyD₂ i hyU, hy₁ hy]

end Coelestis.Elasticity
