import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
import LandauDamping.Limit.SourceApproximation.CutoffConvergence

/-! # Initial identification from norm convergence
The source coefficient representative need only be almost-everywhere measurable. A common
pointwise limit and an L2 limit agree almost everywhere, which suffices for physical synthesis.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped Topology ENNReal
noncomputable section
variable {d : ℕ}

/-- A pointwise limit agrees almost everywhere with the L2 limit, without continuity of the
chosen source representative. -/
theorem ae_eq_of_pointwise_and_eLpNorm_tendsto
    {I A : Type*} [MeasurableSpace A] {mu : Measure A}
    {l : Filter I} [NeBot l] [IsCountablyGenerated l]
    {f : I → A → ℂ} {g h : A → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) mu) (hg : AEStronglyMeasurable g mu)
    (hL2 : Tendsto (fun i => eLpNorm (f i - g) 2 mu) l (𝓝 0))
    (hpt : ∀ᵐ x ∂mu, Tendsto (fun i => f i x) l (𝓝 (h x))) : h =ᵐ[mu] g := by
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hL2
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae'
  filter_upwards [hpt, hae] with x hx hxe
  exact tendsto_nhds_unique (hx.comp hns) hxe

/-- Reconstruction depends only on the coefficient equivalence class, even if source fibres
are not continuous. Countability supplies one common velocity-null set for all lattice modes. -/
theorem profileReconstruction_congr_ae_coeff {b b' : MixedCoeffField d d}
    (hae : mixedCoeffUncurry b =ᵐ[coeffMeasure d d] mixedCoeffUncurry b')
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction b z v = profileReconstruction b' z v := by
  have hall : ∀ᵐ eta ∂volume, ∀ k, b k eta = b' k eta :=
    ae_all_iff.mpr (fun k => ae_slice_of_ae_coeffMeasure hae k)
  rw [profileReconstruction_def, profileReconstruction_def,
    velocitySynthesis_def, velocitySynthesis_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hall] with eta heta
  simp only [latticeProfile_def, heta]

/-- Identification of the constructed base coefficient at the initial time from an L2
approximation. No pointwise convergence of the arbitrary source representative is assumed. -/
theorem EpsilonLimitSetup.limitCoeffRep_zero_ae_of_eLpNorm_tendsto
    {P : LDParameters d} (D : EpsilonLimitSetup P) (hT : 0 ≤ D.T)
    (b : MixedCoeffField d d)
    (hmeas : ∀ eps : ℝ, AEStronglyMeasurable
      (mixedCoeffUncurry ((D.S eps).a 0 0)) (coeffMeasure d d))
    (hb : AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d))
    (hL2 : Tendsto (fun eps => eLpNorm
      (mixedCoeffUncurry ((D.S eps).a 0 0) - mixedCoeffUncurry b) 2 (coeffMeasure d d))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    mixedCoeffUncurry (D.limitCoeffRep 0) =ᵐ[coeffMeasure d d] mixedCoeffUncurry b := by
  apply ae_eq_of_pointwise_and_eLpNorm_tendsto hmeas hb hL2
  exact Eventually.of_forall fun p =>
    D.regZeroMoment_tendsto_limitCoeffRep ⟨le_rfl, hT⟩ p.1 p.2

end
end LandauDamping.Limit

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped Topology ENNReal
variable {d : ℕ}

/-- Convergence of the retained norm implies L2 convergence of its zeroth coefficient. Finiteness
is retained explicitly so that the real-valued norm cannot conceal an infinite energy. -/
theorem tendsto_eLpNorm_zero_of_xlowNorm
    {I : Type*} {l : Filter I} (P : LDParameters d) {q : ℝ} (hq : 0 ≤ q)
    (a : I → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (a i 0) (coeffMeasure d d))
    (hf : ∀ᶠ i in l, weightedCoeffSq (sobolevWeight q) (a i 0) ≠ ⊤)
    (ht : Tendsto (fun i => xlowNorm P q (a i)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (a i 0) 2 (coeffMeasure d d)) l (𝓝 0) := by
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    simp [mem_multiIndexLeDeg]
  have hdata : ∀ᶠ i in l, (eLpNorm (a i 0) 2 (coeffMeasure d d)).toReal ≤
      xlowNorm P q (a i) ∧ eLpNorm (a i 0) 2 (coeffMeasure d d) ≠ ⊤ := by
    filter_upwards [hm, hf] with i hmi hfi
    have heq : weightedCoeffSq (sobolevWeight 0) (a i 0) =
        eLpNorm (a i 0) 2 (coeffMeasure d d) ^ 2 := by
      simpa [sobolevWeight] using weightedCoeffSq_eq_eLpNorm_sq
        (measurable_sobolevWeight 0) (fun k eta => (sobolevWeight_pos 0 k eta).le) hmi
    have hnorm : sobolevNormQ 0 (a i 0) =
        (eLpNorm (a i 0) 2 (coeffMeasure d d)).toReal := by
      rw [sobolevNormQ, heq, ENNReal.toReal_pow, Real.sqrt_sq (ENNReal.toReal_nonneg)]
    have hmono := sobolevNormQ_mono_exponent hq (a i 0) hfi
    have hsum : sobolevNormQ q (a i 0) ≤ xlowNorm P q (a i) :=
      Finset.single_le_sum (fun alpha _ => sobolevNormQ_nonneg q (a i alpha)) hz
    refine ⟨hnorm ▸ hmono.trans hsum, ?_⟩
    have hzero : weightedCoeffSq (sobolevWeight 0) (a i 0) ≠ ⊤ :=
      weightedCoeffSq_ne_top_of_exponent_le hq (a i 0) hfi
    rw [heq, ENNReal.pow_ne_top_iff] at hzero
    exact hzero.resolve_right (by norm_num)
  have hreal : Tendsto (fun i => (eLpNorm (a i 0) 2 (coeffMeasure d d)).toReal) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hdata.mono fun _ h => h.1) ht
  have he := (ENNReal.tendsto_ofReal hreal).congr' (hdata.mono
    (fun i hi => ENNReal.ofReal_toReal hi.2))
  simpa only [ENNReal.ofReal_zero] using he

end LandauDamping.Limit
