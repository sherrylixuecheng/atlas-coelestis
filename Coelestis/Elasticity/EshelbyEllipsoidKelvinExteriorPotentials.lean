import Coelestis.Elasticity.EshelbyKelvinExteriorVolume
import Coelestis.Elasticity.EshelbyEllipsoidKelvinInteriorStrain

/-!
# EA-14 · Scalar-potential representation of the actual exterior Kelvin displacement

The normalized Newtonian and radius volume potentials give the
eigenstress-contracted Kelvin displacement outside the ellipsoid.
The source is compact and separated from any exterior evaluation point,
so every required derivative can be exchanged with the volume integral.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private abbrev S : Set X := {0}ᶜ
private noncomputable abbrev V := eshelbyScalarVolumeIntegral
private noncomputable abbrev D := kelvinPartial

private theorem open_punctured : IsOpen S := isClosed_singleton.isOpen_compl

private theorem smooth_radial_kernels :
    ContDiffOn ℝ ∞ eshelbyKelvinNewtonKernel S ∧ ContDiffOn ℝ ∞ eshelbyKelvinRadiusKernel S := by
  have hR : ContDiff ℝ ∞ (fun z : X => ∑ j, z j ^ 2) :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).pow 2
  have hP (z : X) (hz : z ∈ S) : 0 < ∑ j, z j ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (fun l _ => sq_nonneg (z l)) (Finset.mem_univ j))
  have hS := hR.contDiffOn.sqrt fun z hz => (hP z hz).ne'
  exact ⟨contDiffOn_const.mul (hS.inv fun z hz => (Real.sqrt_pos.mpr (hP z hz)).ne'),
    contDiffOn_const.mul hS⟩

private theorem radial_values (z : Position) :
    eshelbyKelvinNewtonKernel (ofLp z) = (4 * Real.pi)⁻¹ * ‖z‖⁻¹ ∧
      eshelbyKelvinRadiusKernel (ofLp z) = -(8 * Real.pi)⁻¹ * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [eshelbyKelvinNewtonKernel, kelvinInvRadius, eshelbyKelvinRadiusKernel, Real.norm_eq_abs, sq_abs,
    and_self]

private theorem scalar_volume_eq (a : X) :
    V (eshelbyEllipsoidRegion a) eshelbyKelvinNewtonKernel =
        (fun x => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 x)) ∧
      V (eshelbyEllipsoidRegion a) eshelbyKelvinRadiusKernel =
        (fun x => eshelbyEllipsoidBiPotential a (toLp 2 x)) := by
  constructor
  · funext x
    unfold V eshelbyScalarVolumeIntegral eshelbyEllipsoidDensityPotential
    simp only [one_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simpa only [ofLp_sub, ofLp_toLp] using (radial_values ((toLp 2 x : Position) - y)).1
  · funext x
    unfold V eshelbyScalarVolumeIntegral eshelbyEllipsoidBiPotential
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simpa only [ofLp_sub, ofLp_toLp] using (radial_values ((toLp 2 x : Position) - y)).2

private theorem exterior_kernel_integrable (K : Set Position) (hK : IsCompact K)
    {x : X} (hx : (toLp 2 x : Position) ∉ K) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
    IntegrableOn (fun y : Position => f (x - ofLp y)) K := by
  let e : Position ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hMap : MapsTo (fun y : Position => x - e y) K S := by
    intro y hy hz
    exact hx (by rwa [sub_eq_zero.mp hz, toLp_ofLp])
  exact (hf.continuousOn.comp (continuous_const.sub e.continuous).continuousOn hMap).integrableOn_compact hK

/-- At exterior field points the actual Kelvin volume displacement equals the scalar-potential representation. -/
theorem eshelby_ellipsoid_kelvin_volume_eq_potentials_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hx : 1 < eshelbyConfocalLevel a x 0) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i =
      eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i := by
  let K := eshelbyEllipsoidRegion a
  let U : Set X := {z | (toLp 2 z : Position) ∉ K}
  let N := eshelbyKelvinNewtonKernel
  let R := eshelbyKelvinRadiusKernel
  let C := (lam + μ) / (μ * (lam + 2 * μ))
  let b (j : Fin 3) := μ⁻¹ * ((Pi.single j (1 : ℝ) : X) i)
  let G (j : Fin 3) := eshelbyKelvinScalarKernels lam μ i j
  let Φ (y : X) := eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ (y : X) := eshelbyEllipsoidBiPotential a (toLp 2 y)
  let W (j : Fin 3) (y : X) := b j * Φ y + C * D (D Ψ i) j y
  have hK : IsCompact K := isCompact_eshelby_ellipsoid_region a ha
  have hU : IsOpen U := hK.isClosed.isOpen_compl.preimage (PiLp.continuous_toLp 2 _)
  have hxU : x ∈ U := by
    intro h
    change eshelbyConfocalLevel a x 0 ≤ 1 at h
    exact hx.not_ge h
  obtain ⟨hN, hR⟩ := smooth_radial_kernels
  have hR₁ := eshelby_kelvin_partial_contDiffOn open_punctured hR i
  have hR₂ (j : Fin 3) := eshelby_kelvin_partial_contDiffOn open_punctured hR₁ j
  have hG (j : Fin 3) : ContDiffOn ℝ ∞ (G j) S :=
    (contDiffOn_const.mul hN).add (contDiffOn_const.mul (hR₂ j))
  obtain ⟨hΦ, hΨ⟩ := scalar_volume_eq a
  have hE : EqOn (D Ψ i) (V K (D R i)) U := by
    intro y hy
    rw [← show V K R = Ψ from hΨ]
    exact eshelby_compact_volume_partial_off_source K hK R hR y hy i
  have hDD (j : Fin 3) : EqOn (D (D Ψ i) j) (V K (D (D R i) j)) U := by
    intro y hy
    exact (eshelby_partial_eqOn hU hE j hy).trans
      (eshelby_compact_volume_partial_off_source K hK _ hR₁ y hy j)
  have hW (j : Fin 3) : EqOn (V K (G j)) (W j) U := by
    intro y hy
    have hVN : IntegrableOn (fun z : Position => N (y - ofLp z)) K :=
      exterior_kernel_integrable K hK hy hN
    have hVR : IntegrableOn (fun z : Position => D (D R i) j (y - ofLp z)) K :=
      exterior_kernel_integrable K hK hy (hR₂ j)
    change (∫ z in K, b j * N (y - ofLp z) + C * D (D R i) j (y - ofLp z)) = W j y
    rw [integral_add (hVN.const_mul _) (hVR.const_mul _), integral_const_mul, integral_const_mul]
    change b j * V K N y + C * V K (D (D R i) j) y = W j y
    rw [show V K N = Φ from hΦ, ← hDD j hy]
  have hD (j k : Fin 3) : V K (D (G j) k) x = D (W j) k x :=
    (eshelby_compact_volume_partial_off_source K hK _ (hG j) x hxU k).symm.trans
      (eshelby_partial_eqOn hU (hW j) k hxU)
  have hI (j k : Fin 3) : IntegrableOn (fun y : Position => D (G j) k (x - ofLp y)) K :=
    exterior_kernel_integrable K hK hxU (eshelby_kelvin_partial_contDiffOn open_punctured (hG j) k)
  rw [eshelby_ellipsoid_kelvin_volume_kernel_eq a lam μ ν hμ hν hLam hLong E (toLp 2 x) i]
  change -(∫ y in K, ∑ j, ∑ k, eshelbyIsotropicEigenstress lam μ E j k * D (G j) k (x - ofLp y)) =
    eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ fun k _ => (hI j k).const_mul _)]
  simp_rw [integral_finsetSum Finset.univ (fun k _ => (hI _ k).const_mul _), integral_const_mul]
  unfold eshelbyEllipsoidKelvinPotentialDisplacement
  rw [zero_sub]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun v => eshelbyIsotropicEigenstress lam μ E j k * v) (hD j k)

end Coelestis.Elasticity
