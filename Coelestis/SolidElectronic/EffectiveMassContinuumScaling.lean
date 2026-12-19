import Coelestis.SolidElectronic.EffectiveMassContinuumWindow
import Coelestis.SolidElectronic.EffectiveMassBandLeakage

/-!
# BS-09 · Small-window convergence on the effective-mass energy scale

Consider the continuum scalar-potential fibre equation on the momentum
window [-δ, δ]. Assume a bounded continuous fibre state, a fixed normalized
Lipschitz band, a uniform complement gap, a smooth stationary dispersion,
and an O(δ) Fourier kernel on the transfer window. The latter scaling
keeps the convolution term at the O(δ²) kinetic energy scale. Orthogonal
projection controls the complement by the integral potential strength
divided by the gap. Together with the continuum residual formula this gives
a uniform O(δ) bound after division by δ². The fibre equation, spectral gap
and Bloch frame are inputs.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A gap on the band complement bounds the unprojected part of a continuous
fibre solution by the convolution strength. -/
theorem effective_mass_continuum_gap_leakage
    (a b : ℝ) (u : H) (hu : ‖u‖ = 1) (ψ : ℝ → H) (K : ℝ → ℂ)
    (A : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (ε energy g p : ℝ)
    (hg : 0 < g) (hband : A u = (ε : ℂ) • u)
    (hgap : ∀ v : H, ⟪u, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A v - (energy : ℂ) • v‖)
    (hEq : A (ψ p) + (∫ q in Icc a b, K q • ψ q) = (energy : ℂ) • ψ p) :
    ‖effectiveMassLeakage u (ψ p)‖ ≤ (∫ q in Icc a b, ‖K q‖ * ‖ψ q‖) / g := by
  let f := ⟪u, ψ p⟫_ℂ
  let χ := effectiveMassLeakage u (ψ p)
  let w := ∫ q in Icc a b, K q • ψ q
  let S : Submodule ℂ H := ℂ ∙ u
  let Q := Sᗮ
  let z := A χ - (energy : ℂ) • χ
  have hχ : ⟪u, χ⟫_ℂ = 0 := by
    simp [χ, effectiveMassLeakage, inner_sub_right, inner_smul_right, hu]
  have hz : z ∈ Q := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    change ⟪u, A χ - (energy : ℂ) • χ⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, ← hA u χ, hband, inner_smul_left, hχ]
    simp)
  have huQ : Q.starProjection u = 0 :=
    S.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self _)
  have hsplit : ψ p = f • u + χ := by
    dsimp [f, χ, effectiveMassLeakage]
    abel
  have hdecomp : A (ψ p) - (energy : ℂ) • ψ p =
      (f * ((ε : ℂ) - energy)) • u + z := by
    rw [hsplit]
    simp only [map_add, map_smul, hband, smul_add, smul_smul, mul_sub, sub_smul, z]
    rw [mul_comm (energy : ℂ) f]
    abel
  have heq : A (ψ p) - (energy : ℂ) • ψ p = -w := by
    change A (ψ p) - (energy : ℂ) • ψ p = -(∫ q in Icc a b, K q • ψ q)
    rw [← hEq]
    abel
  have hproj := congrArg Q.starProjection (hdecomp.symm.trans heq)
  rw [map_add, map_smul, huQ, smul_zero, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hz, map_neg] at hproj
  apply (le_div_iff₀ hg).mpr
  rw [mul_comm]
  calc
    g * ‖χ‖ ≤ ‖z‖ := hgap χ hχ
    _ = ‖Q.starProjection w‖ := by rw [hproj, norm_neg]
    _ ≤ ‖w‖ := Q.norm_starProjection_apply_le _
    _ ≤ ∫ q in Icc a b, ‖K q‖ * ‖ψ q‖ := by
      simpa only [w, norm_smul] using
        (norm_integral_le_integral_norm
          (μ := volume.restrict (Icc a b)) (fun q => K q • ψ q))

/-- Under weak, slow convolution scaling and a uniform isolation gap, the
quadratic-envelope residual divided by δ² vanishes uniformly in the
shrinking momentum window. -/
theorem effective_mass_continuum_scaled_residual
    (ε : ℝ → ℝ) (V : ℝ → ℝ → ℂ) (u : ℝ → H) (ψ : ℝ → ℝ → H)
    (energy : ℝ → ℝ) (A : ℝ → H →ₗ[ℂ] H)
    (g M K C : ℝ) (hg : 0 < g) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hV : ∀ δ, Continuous (V δ)) (hψ : ∀ δ, Continuous (ψ δ))
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 ε t| ≤ M)
    (hAsymmetric : ∀ p, (A p).IsSymmetric)
    (hband : ∀ p, A p (u p) = (ε p : ℂ) • u p)
    (hgap : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ, ∀ v : H,
      ⟪u p, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A p v - (energy δ : ℂ) • v‖)
    (hkernel : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ k ∈ Icc (-(2 * δ)) (2 * δ), ‖V δ k‖ ≤ K * δ)
    (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Icc (-δ) δ, ‖ψ δ q‖ ≤ C)
    (hEq : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      A p (ψ δ p) + (∫ q in Icc (-δ) δ, V δ (p - q) • ψ δ q) = (energy δ : ℂ) • ψ δ p) :
    let f := fun δ q => ⟪u q, ψ δ q⟫_ℂ
    let residual := fun δ p =>
      ‖continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
        (V δ) (f δ) p - (energy δ : ℂ) * f δ p‖ / δ ^ 2
    (∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      residual δ p ≤ (M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g) * δ) ∧
    (∀ p : ℝ → ℝ, (∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ ∈ Icc (-δ) δ) →
      Tendsto (fun δ => residual δ (p δ)) (𝓝[>] 0) (𝓝 0)) := by
  let f := fun δ q => ⟪u q, ψ δ q⟫_ℂ
  let χ := fun δ q => effectiveMassLeakage (u q) (ψ δ q)
  let residual := fun δ p =>
    ‖continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
      (V δ) (f δ) p - (energy δ : ℂ) * f δ p‖ / δ ^ 2
  let B := M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g
  have rate (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
      (p : ℝ) (hp : p ∈ Icc (-δ) δ) : residual δ p ≤ B * δ := by
    have hd := hδ.1
    have hd1 := hδ.2
    have hadd : -δ ≤ δ := by linarith
    have hKδ : 0 ≤ K * δ := mul_nonneg hK hd.le
    have hgδ : 0 ≤ 2 * K * C * δ ^ 2 / g := by positivity
    have hLipδ : 0 ≤ (L : ℝ) * (2 * δ) := by positivity
    have htransfer (q s : ℝ) (hq : q ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) :
        |q - s| ≤ 2 * δ := abs_le.mpr ⟨by linarith [hq.1, hs.2], by linarith [hq.2, hs.1]⟩
    have hKbound (q s : ℝ) (hq : q ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) :
        ‖V δ (q - s)‖ ≤ K * δ := hkernel δ hδ _ (abs_le.mp (htransfer q s hq hs))
    have hf (q : ℝ) (hq : q ∈ Icc (-δ) δ) : ‖f δ q‖ ≤ C := by
      exact (by simpa only [f, hu q, one_mul] using norm_inner_le_norm (u q) (ψ δ q) :
        ‖f δ q‖ ≤ ‖ψ δ q‖).trans (hbound δ hδ q hq)
    have hχ (q : ℝ) (hq : q ∈ Icc (-δ) δ) : ‖χ δ q‖ ≤ 2 * K * C * δ ^ 2 / g := by
      have hcont : Continuous (fun s => V δ (q - s)) :=
        (hV δ).comp (continuous_const.sub continuous_id)
      have hraw := effective_mass_continuum_gap_leakage (-δ) δ (u q) (hu q) (ψ δ)
        (fun s => V δ (q - s)) (A q) (hAsymmetric q) (ε q) (energy δ) g q
        hg (hband q) (hgap δ hδ q hq) (hEq δ hδ q hq)
      apply hraw.trans
      apply div_le_div_of_nonneg_right _ hg.le
      calc
        (∫ s in Icc (-δ) δ, ‖V δ (q - s)‖ * ‖ψ δ s‖)
            ≤ ∫ _ in Icc (-δ) δ, K * δ * C := by
          apply setIntegral_mono_on
          · exact (hcont.norm.mul (hψ δ).norm).continuousOn.integrableOn_Icc
          · exact continuous_const.continuousOn.integrableOn_Icc
          · exact measurableSet_Icc
          · intro s hs
            exact mul_le_mul (hKbound q s hq hs) (hbound δ hδ s hs) (norm_nonneg _) hKδ
        _ = 2 * K * C * δ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hadd, smul_eq_mul]
          ring
    have ht (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) p) : |iteratedDeriv 3 ε t| ≤ M := by
      change min 0 p ≤ t ∧ t ≤ max 0 p at ht
      exact hthird t ⟨(le_min (by norm_num) (by linarith [hp.1])).trans ht.1,
        ht.2.trans (max_le (by norm_num) (by linarith [hp.2]))⟩
    have hraw := effective_mass_continuum_window_residual (-δ) δ ε (V δ) u (ψ δ)
      (hV δ) (hψ δ) hu hLip (energy δ) M p hsmooth hstationary ht (A p)
      (hAsymmetric p) (hband p) (hEq δ hδ p hp)
    have hdisp : (M * |p| ^ 3 / 6) * ‖f δ p‖ ≤ M * C / 6 * δ ^ 3 := by
      have hpabs : |p| ≤ δ := abs_le.mpr hp
      calc
        (M * |p| ^ 3 / 6) * ‖f δ p‖ ≤ (M * δ ^ 3 / 6) * C := by
          apply mul_le_mul _ (hf p hp) (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hpabs 3) hM) (by norm_num)
        _ = M * C / 6 * δ ^ 3 := by ring
    let integrand := fun q => ‖V δ (p - q)‖ *
      ((L : ℝ) * |p - q| * ‖f δ q‖ + ‖χ δ q‖)
    let major := K * δ * ((L : ℝ) * (2 * δ) * C + 2 * K * C * δ ^ 2 / g)
    have hie : (∫ q in Icc (-δ) δ, integrand q) ≤ 2 * δ * major := by
      have hfc : Continuous (f δ) := hLip.continuous.inner (hψ δ)
      have hχc : Continuous (χ δ) := (hψ δ).sub (hfc.smul hLip.continuous)
      have hsub : Continuous (fun q : ℝ => p - q) := continuous_const.sub continuous_id
      calc
        (∫ q in Icc (-δ) δ, integrand q) ≤ ∫ _ in Icc (-δ) δ, major := by
          apply setIntegral_mono_on
          · exact (((hV δ).comp hsub).norm.mul
              (((continuous_const.mul hsub.abs).mul hfc.norm).add hχc.norm)).continuousOn.integrableOn_Icc
          · exact continuous_const.continuousOn.integrableOn_Icc
          · exact measurableSet_Icc
          · intro q hq
            refine mul_le_mul (hKbound p q hp hq) (add_le_add ?_ (hχ q hq))
              (by positivity) hKδ
            exact mul_le_mul (mul_le_mul_of_nonneg_left (htransfer p q hp hq) (by positivity))
              (hf q hq) (norm_nonneg _) hLipδ
        _ = 2 * δ * major := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hadd, smul_eq_mul]
          ring
    have hUnscaled := hraw.trans (add_le_add hdisp hie)
    have hpower : δ ^ 4 ≤ δ ^ 3 := by
      calc
        δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ 1 * δ ^ 3 := mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = δ ^ 3 := one_mul _
    have hcoeff : 0 ≤ 4 * K ^ 2 * C / g := by positivity
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    refine hUnscaled.trans ?_
    calc
      M * C / 6 * δ ^ 3 + 2 * δ * major =
          (M * C / 6 + 4 * K * (L : ℝ) * C) * δ ^ 3 + (4 * K ^ 2 * C / g) * δ ^ 4 := by
        dsimp [major]
        ring
      _ ≤ (M * C / 6 + 4 * K * (L : ℝ) * C) * δ ^ 3 + (4 * K ^ 2 * C / g) * δ ^ 3 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hpower hcoeff) _
      _ = B * δ * δ ^ 2 := by dsimp [B]; ring
  refine ⟨rate, fun p hp => ?_⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 := by
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi 0 := self_mem_nhdsWithin
    have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Iio 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hpos, hlt] with δ hd hupper
    exact ⟨hd, hupper.le⟩
  refine squeeze_zero' (g := fun δ => B * δ)
    (Eventually.of_forall (fun δ => div_nonneg (norm_nonneg _) (sq_nonneg δ))) ?_ ?_
  · filter_upwards [hsmall, hp] with δ hδ hpδ
    exact rate δ hδ (p δ) hpδ
  · have hlinear : Tendsto (fun δ : ℝ => B * δ) (𝓝 0) (𝓝 0) := by
      simpa using (((continuous_id' : Continuous (fun δ : ℝ => δ)).const_mul B).tendsto 0)
    exact hlinear.mono_left nhdsWithin_le_nhds

end Coelestis.SolidElectronic
