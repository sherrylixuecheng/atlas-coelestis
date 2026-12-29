import Coelestis.Elasticity.EshelbyEllipsoidBiPotentialExteriorExtension
import Coelestis.Elasticity.EshelbyEllipsoidKelvinExteriorPotentials

/-!
# EA-14 · A smooth local exterior continuation of the Kelvin displacement

The scalar-potential representation of the exact exterior Kelvin field,
with the smoothly continued Newtonian and radius potentials, supplies a
smooth local displacement branch at each ellipsoid interface point. Its
coordinate derivatives give classical exterior gradient traces.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private noncomputable abbrev D := kelvinPartial

/-- The actual exterior displacement has a smooth continuation at an interface point. -/
theorem eshelby_ellipsoid_kelvin_exterior_continuation (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 →
        g y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) := by
  let U : Set X := {y | 1 < eshelbyConfocalLevel a y 0}
  have hU : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  let Φ (y : X) := eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ (y : X) := eshelbyEllipsoidBiPotential a (toLp 2 y)
  obtain ⟨F, hF, hFnear⟩ := eshelby_weighted_confocal_exterior_extension a x ha 0 hx
  obtain ⟨P, hP, hPnear⟩ := eshelby_ellipsoid_bipotential_exterior_extension a x ha hx
  have hΦ (y : X) : Φ y = eshelbyWeightedConfocalPotential a y 0 := by
    unfold Φ eshelbyEllipsoidDensityPotential
    simp only [one_mul]
    rw [← eshelby_ellipsoid_confocal_eq_newtonian_volume a ha]
    unfold eshelbyEllipsoidConfocalPotential eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential
    norm_num [eshelbyConfocalDeficit]
  have hFnear' : ∀ᶠ y in 𝓝 x, y ∈ U → F y = Φ y :=
    hFnear.mono fun y hy hyU => (hy hyU).trans (hΦ y).symm
  let C := (lam + μ) / (μ * (lam + 2 * μ))
  let b (i j : Fin 3) := μ⁻¹ * ((Pi.single j (1 : ℝ) : X) i)
  let W (i j : Fin 3) (y : X) := b i j * F y + C * D (D P i) j y
  let Q (i j : Fin 3) (y : X) := b i j * Φ y + C * D (D Ψ i) j y
  let g (y : X) (i : Fin 3) := -(∑ j, ∑ k, eshelbyIsotropicEigenstress lam μ E j k * D (W i j) k y)
  have hW (i j : Fin 3) : ContDiffAt ℝ ∞ (W i j) x :=
    (contDiffAt_const.mul hF).add (contDiffAt_const.mul
      (eshelby_kelvin_partial_contDiffAt (eshelby_kelvin_partial_contDiffAt hP i) j))
  have hWD (i j k : Fin 3) : ContDiffAt ℝ ∞ (D (W i j) k) x :=
    eshelby_kelvin_partial_contDiffAt (hW i j) k
  have hNear (i j : Fin 3) : ∀ᶠ y in 𝓝 x, y ∈ U → W i j y = Q i j y := by
    have hPij := eshelby_kelvin_partial_eventually_eq_phase hU
      (eshelby_kelvin_partial_eventually_eq_phase hU hPnear i) j
    filter_upwards [hFnear', hPij] with y hy hyP hyU
    simp only [W, Q, hy hyU, hyP hyU, D, Ψ]
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i j k : Fin 3, y ∈ U → D (W i j) k y = D (Q i j) k y := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      eshelby_kelvin_partial_eventually_eq_phase hU (hNear i j) k
  have hG : ContDiffAt ℝ ∞ g x := by
    apply contDiffAt_pi.mpr
    intro i
    exact (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => contDiffAt_const.mul (hWD i j k)).neg
  refine ⟨g, hG, ?_⟩
  filter_upwards [hAll] with y hy hyEx
  funext i
  rw [eshelby_ellipsoid_kelvin_volume_eq_potentials_exterior a ha lam μ ν hμ hν hLam hLong E y hyEx i]
  unfold g eshelbyEllipsoidKelvinPotentialDisplacement
  rw [zero_sub]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun d => eshelbyIsotropicEigenstress lam μ E j k * d) (hy i j k hyEx)

/-- The exterior Cartesian displacement gradient has a finite one-sided trace at each interface point. -/
theorem eshelby_ellipsoid_kelvin_exterior_gradient_trace (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ A : Fin 3 → Fin 3 → ℝ, ∀ i j,
      Tendsto (kelvinPartial (fun y =>
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j)
        (𝓝[{y | 1 < eshelbyConfocalLevel a y 0}] x) (𝓝 (A i j)) := by
  obtain ⟨g, hg, hNear⟩ :=
    eshelby_ellipsoid_kelvin_exterior_continuation a x ha hx lam μ ν hμ hν hLam hLong E
  let U : Set X := {y | 1 < eshelbyConfocalLevel a y 0}
  have hU : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  refine ⟨fun i j => D (fun y => g y i) j x, fun i j => ?_⟩
  have hgᵢ : ContDiffAt ℝ ∞ (fun y => g y i) x := contDiffAt_pi.mp hg i
  have hD := (eshelby_kelvin_partial_contDiffAt hgᵢ j).continuousAt
  have hEq := eshelby_kelvin_partial_eventually_eq_phase hU
    (hNear.mono fun y hy hyU => congrFun (hy hyU) i) j
  have hLimit : Tendsto (D (fun y => g y i) j) (𝓝[U] x) (𝓝 (D (fun y => g y i) j x)) :=
    hD.continuousWithinAt
  exact hLimit.congr' (eventually_nhdsWithin_iff.mpr hEq)

end Coelestis.Elasticity
