import Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# FL-20 · Horizontal Plancherel trajectories for continuous frequencies

Horizontal Hilbert-valued Fourier transform followed by the vertical
circle's Fourier basis gives a mixed Plancherel isometry. In the
vertical-constant transverse sector the horizontal derivative
multiplier uses the angular wavenumber `2πξ` for Mathlib's Fourier
convention. The scalar spectral heat evolution therefore gives an
actual strongly continuous physical horizontal `L²` trajectory with
the specified initial data. The Fourier-space evolution identity is
asserted at every nonnegative time. Tonelli and the sequence norm identity
also identify positive-mode product data with horizontal Hilbert-valued data,
so the coupled multiplier gives actual trajectories on that coefficient space.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped ENNReal Matrix NNReal Topology lp

namespace Coelestis.ContinuumMechanics

/-- Put three scalar spectral coordinates in longitudinal, thermal and
transverse order. -/
def rayleighPositivePack (x : Fin 3 → ℂ) : RayleighContinuousFibre :=
  (![x 0, x 1], x 2)

/-- Read the longitudinal, thermal and transverse coordinates. -/
def rayleighPositiveUnpack (x : RayleighContinuousFibre) : Fin 3 → ℂ :=
  ![x.1 0, x.1 1, x.2]


/-- Horizontal (L²) heat evolution of arbitrary physical data for the
vertical-constant transverse amplitude, reconstructed by Plancherel. -/
theorem rayleigh_continuous_transverse_zero_physical (Pr : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) :
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    ∃ u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
      Continuous u ∧ u 0 = u₀ ∧ ∀ t : ℝ≥0,
        Fourier (u t) =ᵐ[volume] fun ξ =>
          rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) ξ (Fourier u₀ ξ) := by
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  let d := Pr * (2 * Real.pi) ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨V, hContinuity, hSpectral⟩ :=
    rayleigh_continuous_transverse_zero_evolution d hd (Fourier u₀) (Lp.memLp (Fourier u₀))
  let u (t : ℝ≥0) := Fourier.symm (V t)
  have hInitial : V 0 = Fourier u₀ := by
    apply Lp.ext
    simpa [rayleighContinuousTransverseZero] using hSpectral 0
  change ∃ u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
    Continuous u ∧ u 0 = u₀ ∧ ∀ t : ℝ≥0,
      Fourier (u t) =ᵐ[volume] fun ξ =>
        rayleighContinuousTransverseZero d (t : ℝ) ξ (Fourier u₀ ξ)
  refine ⟨u, Fourier.symm.continuous.comp hContinuity, ?_, ?_⟩
  · change Fourier.symm (V 0) = u₀
    rw [hInitial, Fourier.symm_apply_apply]
  · intro t
    change Fourier (Fourier.symm (V t)) =ᵐ[volume] _
    rw [Fourier.apply_symm_apply]
    exact hSpectral t

/-- Mixed Plancherel isometry on the horizontal plane and vertical circle. -/
theorem rayleigh_continuous_mixed_plancherel (period : ℝ) [Fact (0 < period)] :
    let Vertical := Lp ℂ 2 (haarAddCircle (T := period))
    let Physical := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Spectral := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℤ, ℂ)) 2
    ∃ U : Physical ≃ₗᵢ[ℂ] Spectral, ∀ f : Physical, U f =ᵐ[volume] fun ξ =>
      (AddCircle.fourierBasis (T := period)).repr
        ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical f) ξ) := by
  let Vertical := Lp ℂ 2 (haarAddCircle (T := period))
  let HorizontalState := Lp (α := RayleighHorizontalFrequency) Vertical 2
  let SpectralState := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℤ, ℂ)) 2
  let b := AddCircle.fourierBasis (T := period)
  let V := b.repr.toLinearIsometry.toContinuousLinearMap
  let VInv := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  let L : HorizontalState →L[ℂ] SpectralState := V.compLpL 2 volume
  let LInv : SpectralState →L[ℂ] HorizontalState := VInv.compLpL 2 volume
  have hL (f : HorizontalState) : LInv (L f) = f := by
    apply Lp.ext
    filter_upwards [VInv.coeFn_compLpL (L f), V.coeFn_compLpL f] with ξ h₁ h₂
    change LInv (L f) ξ = b.repr.symm (L f ξ) at h₁
    change L f ξ = b.repr (f ξ) at h₂
    rw [h₁, h₂, LinearIsometryEquiv.symm_apply_apply]
  have hR (f : SpectralState) : L (LInv f) = f := by
    apply Lp.ext
    filter_upwards [V.coeFn_compLpL (LInv f), VInv.coeFn_compLpL f] with ξ h₁ h₂
    change L (LInv f) ξ = b.repr (LInv f ξ) at h₁
    change LInv f ξ = b.repr.symm (f ξ) at h₂
    rw [h₁, h₂, LinearIsometryEquiv.apply_symm_apply]
  let L_equiv : HorizontalState ≃ₗᵢ[ℂ] SpectralState :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap
          invFun := LInv
          left_inv := hL
          right_inv := hR }
      norm_map' := fun f => ContinuousLinearMap.norm_compLp_of_isometry b.repr.isometry f }
  let F := MeasureTheory.Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
  refine ⟨F.trans L_equiv, ?_⟩
  intro f
  exact V.coeFn_compLpL (F f)

private theorem rayleigh_sequence_enorm_sq (f : ℓ²(ℕ, ℂ)) :
    (∑' n, ‖f n‖ₑ ^ (2 : ℝ)) = ‖f‖ₑ ^ (2 : ℝ) := by
  have h : HasSum (fun n => ‖f n‖ ^ (2 : ℝ)) (‖f‖ ^ (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) f)
  have hPow (z : ℂ) : ENNReal.ofReal (‖z‖ ^ (2 : ℝ)) = ‖z‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (p := (2 : ℝ)) (norm_nonneg _) (by norm_num), ofReal_norm]
  calc
    _ = ∑' n, ENNReal.ofReal (‖f n‖ ^ (2 : ℝ)) := by simp_rw [hPow]
    _ = ENNReal.ofReal (∑' n, ‖f n‖ ^ (2 : ℝ)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable).symm
    _ = _ := by
      rw [h.tsum_eq, ← ENNReal.ofReal_rpow_of_nonneg (p := (2 : ℝ)) (norm_nonneg _) (by norm_num), ofReal_norm]

private theorem rayleigh_sequence_unpack_norm
    (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) :
    let g (q : RayleighContinuousFrequency) := f q.1 q.2
    AEStronglyMeasurable g rayleighContinuousSpectralMeasure ∧
      eLpNorm g 2 rayleighContinuousSpectralMeasure = eLpNorm f 2 volume := by
  let μ : Measure RayleighHorizontalFrequency := volume
  let ν : Measure ℕ := Measure.count
  let g (q : RayleighContinuousFrequency) := f q.1 q.2
  let fm := (Lp.aestronglyMeasurable f).mk f
  let gm (q : RayleighContinuousFrequency) := fm q.1 q.2
  have hRep : f =ᵐ[μ] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hRepProd : g =ᵐ[μ.prod ν] gm := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hRep] with q hq
    exact congrArg (fun z : ℓ²(ℕ, ℂ) => z q.2) hq
  have hgm : Measurable gm := by
    apply measurable_from_prod_countable_left
    intro n
    have h := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous.comp_stronglyMeasurable
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    exact h.measurable
  have hG : AEStronglyMeasurable g (μ.prod ν) := hgm.aestronglyMeasurable.congr hRepProd.symm
  refine ⟨hG, ?_⟩
  change eLpNorm g 2 (μ.prod ν) = eLpNorm (⇑f) 2 μ
  rw [eLpNorm_congr_ae hRepProd, eLpNorm_congr_ae hRep,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hgm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_prod (μ := μ) (ν := ν) _ (hgm.eNorm.pow_const _).aemeasurable]
  congr with x
  rw [lintegral_count]
  exact rayleigh_sequence_enorm_sq (fm x)

set_option maxHeartbeats 450000 in
/-- Fubini and Parseval unpack horizontal (L²) sequences into product
(L²) at the same norm. -/
private theorem rayleigh_continuous_sequence_to_product :
    ∃ L : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency) →ₗᵢ[ℂ]
      Lp ℂ 2 rayleighContinuousSpectralMeasure,
      ∀ f, L f =ᵐ[rayleighContinuousSpectralMeasure] fun q => f q.1 q.2 := by
  let μ : Measure RayleighHorizontalFrequency := volume
  let ν : Measure ℕ := Measure.count
  let g (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency))
      (q : RayleighContinuousFrequency) := f q.1 q.2
  have hMem (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) :
      MemLp (g f) 2 rayleighContinuousSpectralMeasure := by
    obtain ⟨_, hNorm⟩ := rayleigh_sequence_unpack_norm f
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    rw [hNorm]
    exact (Lp.memLp f).eLpNorm_lt_top
  let P (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) := (hMem f).toLp (g f)
  have hP (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) :
      P f =ᵐ[rayleighContinuousSpectralMeasure] g f := (hMem f).coeFn_toLp
  have hAdd (f f' : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) :
      P (f + f') = P f + P f' := by
    apply Lp.ext
    filter_upwards [hP (f + f'), hP f, hP f', Lp.coeFn_add (P f) (P f'),
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add f f')] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄]
    change (f + f') q.1 q.2 = P f q + P f' q
    rw [h₂, h₃]
    change ((f + f') q.1) q.2 = f q.1 q.2 + f' q.1 q.2
    rw [h₅]
    rfl
  have hSmul (c : ℂ) (f : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency)) :
      P (c • f) = c • P f := by
    apply Lp.ext
    filter_upwards [hP (c • f), hP f, Lp.coeFn_smul c (P f),
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c f)] with q h₁ h₂ h₃ h₄
    rw [h₁, h₃]
    change (c • f) q.1 q.2 = c • P f q
    rw [h₂]
    change ((c • f) q.1) q.2 = c • f q.1 q.2
    rw [h₄]
    rfl
  exact ⟨{ toLinearMap :=
             { toFun := P
               map_add' := hAdd
               map_smul' := hSmul }
           norm_map' := fun f => by
             change ‖(hMem f).toLp (g f)‖ = ‖f‖
             rw [Lp.norm_toLp, (rayleigh_sequence_unpack_norm f).2, Lp.norm_def] }, hP⟩
set_option maxHeartbeats 450000 in
/-- The isometric unpacking is onto. The coefficient sequence is recovered
almost everywhere as the norm limit of its finite coordinate truncations. -/
theorem rayleigh_continuous_sequence_product_plancherel :
    ∃ L : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 (volume : Measure RayleighHorizontalFrequency) ≃ₗᵢ[ℂ]
      Lp ℂ 2 rayleighContinuousSpectralMeasure,
      ∀ f, L f =ᵐ[rayleighContinuousSpectralMeasure] fun q => f q.1 q.2 := by
  classical
  let μ : Measure RayleighHorizontalFrequency := volume
  let ν : Measure ℕ := Measure.count
  obtain ⟨L, hL⟩ := rayleigh_continuous_sequence_to_product
  have hSurj : Function.Surjective L := by
    intro g
    let gb := (Lp.aestronglyMeasurable g).mk g
    have hgMeas := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    have hgAE : g =ᵐ[μ.prod ν] gb := (Lp.aestronglyMeasurable g).ae_eq_mk
    let c (ξ : RayleighHorizontalFrequency) := ∫⁻ n, ‖gb (ξ, n)‖ₑ ^ (2 : ℝ) ∂ν
    have hcMeas : Measurable c := (hgMeas.measurable.eNorm.pow_const _).lintegral_prod_right'
    have hcFin : (∫⁻ ξ, c ξ ∂μ) < ∞ := by
      change (∫⁻ ξ, ∫⁻ n, ‖gb (ξ, n)‖ₑ ^ (2 : ℝ) ∂ν ∂μ) < ∞
      rw [← lintegral_prod _ (hgMeas.measurable.eNorm.pow_const _).aemeasurable]
      have hG := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (Lp.memLp g).eLpNorm_lt_top
      have hEq : (fun z => ‖gb z‖ₑ ^ (2 : ℝ)) =ᵐ[μ.prod ν] fun z => ‖g z‖ₑ ^ (2 : ℝ) :=
        hgAE.symm.mono fun q hz => by
          change ‖gb q‖ₑ ^ (2 : ℝ) = ‖g q‖ₑ ^ (2 : ℝ)
          rw [hz]
      rw [lintegral_congr_ae hEq]
      change (∫⁻ q, ‖g q‖ₑ ^ (2 : ℝ) ∂rayleighContinuousSpectralMeasure) < ∞
      simpa using hG
    have hCMem : ∀ᵐ ξ ∂μ, Memℓp (fun n => gb (ξ, n)) 2 := by
      filter_upwards [ae_lt_top' hcMeas.aemeasurable hcFin.ne] with ξ hξ
      have hFin : (∑' n, ‖gb (ξ, n)‖ₑ ^ (2 : ℝ)) ≠ ∞ := by
        rw [← lintegral_count]
        exact hξ.ne
      have hSum := ENNReal.summable_toReal hFin
      apply Memℓp.of_summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simpa [ENNReal.toReal_rpow] using hSum
    let Z (ξ : RayleighHorizontalFrequency) : ℓ²(ℕ, ℂ) :=
      if h : Memℓp (fun n => gb (ξ, n)) 2 then ⟨_, h⟩ else 0
    have hCoord : ∀ᵐ ξ ∂μ, ∀ n : ℕ, Z ξ n = gb (ξ, n) := by
      filter_upwards [hCMem] with ξ hξ
      intro n
      simp [Z, dite_eq_left hξ]
    let W (k : ℕ) (ξ : RayleighHorizontalFrequency) : ℓ²(ℕ, ℂ) :=
      ∑ n ∈ Finset.range k, lp.single 2 n (gb (ξ, n))
    have hW (k : ℕ) : AEStronglyMeasurable (W k) μ := by
      apply Finset.aestronglyMeasurable_fun_sum
      intro n hn
      let A := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n
      exact (A.continuous.comp_stronglyMeasurable
        (hgMeas.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    have hZ : AEStronglyMeasurable Z μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop hW ?_
      filter_upwards [hCoord] with ξ hξ
      simpa only [W, ← hξ] using
        (lp.hasSum_single (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top (Z ξ)).tendsto_sum_nat
    have hCZ : (fun ξ => ‖Z ξ‖ₑ ^ (2 : ℝ)) =ᵐ[μ] c := by
      filter_upwards [hCoord] with ξ hξ
      rw [← rayleigh_sequence_enorm_sq, show c ξ = _ from lintegral_count _]
      simp_rw [hξ]
    have hLpZ : MemLp Z 2 μ := by
      refine (memLp_iff_lintegral_rpow_eNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hZ).2 ?_
      simpa only [ENNReal.toReal_ofNat, lintegral_congr_ae hCZ] using hcFin
    let z := hLpZ.toLp Z
    refine ⟨z, ?_⟩
    apply Lp.ext
    filter_upwards [hL z, hgAE, (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hCoord,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hLpZ.coeFn_toLp] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂]
    exact ((congrArg (fun w : ℓ²(ℕ, ℂ) => w q.2) h₄).trans (h₃ q.2))
  exact ⟨LinearIsometryEquiv.ofSurjective L hSurj, hL⟩

private noncomputable def rayleighPositiveProjection (i : Fin 3) : RayleighContinuousFibre →L[ℂ] ℂ :=
  ![(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
      (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ),
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp
      (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ),
    ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) ℂ] i

private theorem rayleighPositiveProjection_apply (i : Fin 3) (x : RayleighContinuousFibre) :
    rayleighPositiveProjection i x = rayleighPositiveUnpack x i := by
  fin_cases i <;> rfl

private theorem rayleighPositiveUnpack_pack (f : Fin 3 → ℂ) (i : Fin 3) :
    rayleighPositiveUnpack (rayleighPositivePack f) i = f i := by
  fin_cases i <;> rfl

private theorem rayleighPositivePack_memLp (S : Fin 3 → Lp ℂ 2 rayleighContinuousSpectralMeasure) :
    MemLp (fun q => rayleighPositivePack (fun j => S j q)) 2 rayleighContinuousSpectralMeasure := by
  have hVec : Continuous (fun z : ℂ × ℂ => ![z.1, z.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hMeas : AEStronglyMeasurable (fun q => rayleighPositivePack (fun j => S j q))
      rayleighContinuousSpectralMeasure :=
    (hVec.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (S 0)).prodMk
      (Lp.aestronglyMeasurable (S 1)))).prodMk (Lp.aestronglyMeasurable (S 2))
  have hSum : MemLp (fun q => ‖S 0 q‖ + ‖S 1 q‖ + ‖S 2 q‖)
      2 rayleighContinuousSpectralMeasure :=
    (((Lp.memLp (S 0)).norm.add (Lp.memLp (S 1)).norm).add (Lp.memLp (S 2)).norm)
  refine hSum.mono' hMeas (.of_forall fun q => ?_)
  change max ‖![S 0 q, S 1 q]‖ ‖S 2 q‖ ≤ ‖S 0 q‖ + ‖S 1 q‖ + ‖S 2 q‖
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    fin_cases i
    · change ‖S 0 q‖ ≤ _
      linarith [norm_nonneg (S 1 q), norm_nonneg (S 2 q)]
    · change ‖S 1 q‖ ≤ _
      linarith [norm_nonneg (S 0 q), norm_nonneg (S 2 q)]
  · linarith [norm_nonneg (S 0 q), norm_nonneg (S 1 q)]

/-- Actual coupled trajectories for arbitrary physical-horizontal data
in the three positive-vertical coefficient Hilbert spaces. The vertical
index remains in coefficient form. -/
theorem rayleigh_continuous_positive_coefficients_physical (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (B : H ≃ₗᵢ[ℂ] Lp ℂ 2 rayleighContinuousSpectralMeasure) (u : ℝ≥0 → Fin 3 → H),
      (∀ f : H, B f =ᵐ[rayleighContinuousSpectralMeasure] fun q => f q.1 q.2) ∧
      Continuous u ∧ u 0 = u₀ ∧ ∀ (t : ℝ≥0) (i : Fin 3),
        B (Fourier (u t i)) =ᵐ[rayleighContinuousSpectralMeasure] fun q =>
          rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2)
              (rayleighPositivePack (fun j => B (Fourier (u₀ j)) q))) i := by
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let μ := rayleighContinuousSpectralMeasure
  obtain ⟨B, hB⟩ := rayleigh_continuous_sequence_product_plancherel
  let S (i : Fin 3) := B (Fourier (u₀ i))
  let f (q : RayleighContinuousFrequency) := rayleighPositivePack (fun i => S i q)
  obtain ⟨V, hV, hEvolution⟩ :=
    rayleigh_continuous_dual_spectral_evolution Pr Ra hPr f (rayleighPositivePack_memLp S)
  let P (i : Fin 3) := (rayleighPositiveProjection i).compLpL 2 μ
  let u (t : ℝ≥0) (i : Fin 3) : H := Fourier.symm (B.symm (P i (V t)))
  have hU (t : ℝ≥0) (i : Fin 3) :
      B (Fourier (u t i)) =ᵐ[μ] fun q =>
        rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2) (f q)) i := by
    have hEq : B (Fourier (u t i)) = P i (V t) := by simp [u]
    rw [hEq]
    filter_upwards [(rayleighPositiveProjection i).coeFn_compLpL (V t), hEvolution t] with q hP hq
    change P i (V t) q = rayleighPositiveUnpack
      (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2) (f q)) i
    exact hP.trans (by rw [hq, rayleighPositiveProjection_apply])
  refine ⟨B, u, hB, ?_, ?_, hU⟩
  · exact continuous_pi fun i =>
      Fourier.symm.continuous.comp (B.symm.continuous.comp ((P i).continuous.comp hV))
  · funext i
    apply Fourier.injective
    apply B.injective
    apply Lp.ext
    filter_upwards [hU 0 i] with q hq
    simpa [rayleigh_continuous_multiplier_zero, rayleighPositiveUnpack_pack, f, S] using hq

/-- Recover the evolved vertical coefficient sequence directly at almost
all horizontal frequencies, with its coordinates valid simultaneously. -/
theorem rayleigh_continuous_positive_coefficients_unpacked (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ u : ℝ≥0 → Fin 3 → H, Continuous u ∧ u 0 = u₀ ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
        Fourier (u t i) ξ n = rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • ξ, n)
            (rayleighPositivePack (fun j => Fourier (u₀ j) ξ n))) i := by
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let μ : Measure RayleighHorizontalFrequency := volume
  let ν : Measure ℕ := Measure.count
  obtain ⟨B, u, hB, hu, hu₀, hEvolve⟩ := rayleigh_continuous_positive_coefficients_physical Pr Ra hPr u₀
  refine ⟨u, hu, hu₀, fun t => ?_⟩
  have hEvolution : ∀ᵐ q ∂μ.prod ν, ∀ i : Fin 3,
      B (Fourier (u t i)) q = rayleighPositiveUnpack
        (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2)
          (rayleighPositivePack (fun j => B (Fourier (u₀ j)) q))) i :=
    ae_all_iff.2 (hEvolve t)
  have hEvaluation (U : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
      ∀ᵐ q ∂μ.prod ν, ∀ i : Fin 3, B (Fourier (U i)) q = Fourier (U i) q.1 q.2 := by
    apply ae_all_iff.2
    intro i
    exact hB (Fourier (U i))
  have hUnpack : ∀ᵐ q ∂μ.prod ν, ∀ i : Fin 3,
      Fourier (u t i) q.1 q.2 = rayleighPositiveUnpack
        (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2)
          (rayleighPositivePack (fun j => Fourier (u₀ j) q.1 q.2))) i := by
    filter_upwards [hEvolution, hEvaluation (u t), hEvaluation u₀] with q hq hqt hq₀
    intro i
    simpa only [hqt, hq₀] using hq i
  exact (Measure.ae_ae_of_ae_prod hUnpack).mono fun ξ hξ => Measure.ae_count_iff.1 hξ

end Coelestis.ContinuumMechanics
