import LandauDamping.Book.Independent.SourceRegularity
import LandauDamping.Book.Independent.SourceInverseSlice
import LandauDamping.Book.Independent.SourceFibreSummability
import LandauDamping.Physical.MomentIntegrability

/-!
# Physical `L²` synthesis from finite Gevrey coefficients

This is the normalization-sensitive Plancherel seam for an arbitrary independently pinned mixed
synthesis.  It depends only on coefficient finiteness and the literal synthesis identity.
-/

namespace LandauDamping.IndepMV

open CylinderFourier MeasureTheory Filter

noncomputable section

variable {d : ℕ} {lam s : ℝ}

/-- The dimension-dependent constant in the scalar mixed-synthesis `L²` estimate. -/
def finiteSynthesisL2Const (d : ℕ) : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi) ^ d) ^ (1 / 2 : ℝ) * inverseVelSliceL2Const d

theorem finiteSynthesisL2Const_pos (d : ℕ) : 0 < finiteSynthesisL2Const d := by
  unfold finiteSynthesisL2Const
  exact ENNReal.mul_pos
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) d))
      ENNReal.ofReal_ne_top).ne'
    (inverseVelSliceL2Const_pos d).ne'

theorem finiteSynthesisL2Const_ne_top (d : ℕ) : finiteSynthesisL2Const d ≠ ⊤ := by
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (inverseVelSliceL2Const_ne_top d)

private theorem bracket_eq_mixedBracket_lp (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : bracket k eta = mixedBracket k eta := by
  simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

/-- A positive Gevrey weight dominates the unweighted coefficient norm. -/
theorem FiniteGevreyCoeff.memLp
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteGevreyCoeff lam s b)
    (hlam : 0 < lam) (_hs : 0 < s) :
    MemLp (Function.uncurry b) 2 (Measure.count.prod volume) := by
  have hw : ∀ p : CoeffIndex d d, 1 ≤ gevWeight lam s p.1 p.2 := by
    intro p
    rw [gevWeight]
    exact Real.one_le_exp (mul_nonneg hlam.le
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hm : AEStronglyMeasurable (Function.uncurry b) (Measure.count.prod volume) := h.1
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun p => sq_nonneg ‖Function.uncurry b p‖)]
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (lt_top_iff_ne_top.mpr h.2)
  rw [Function.uncurry_apply_pair]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ ‖b p.1 p.2‖ := norm_nonneg _
  have hmul : ‖b p.1 p.2‖ ≤ gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖ := by
    nlinarith [hw p]
  exact pow_le_pow_left₀ hn hmul 2

/-- Positive-radius Gevrey `L²` control also gives global coefficient `L¹`. -/
theorem FiniteGevreyCoeff.integrable
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s) :
    Integrable (Function.uncurry b) (Measure.count.prod volume) := by
  let A : CoeffIndex d d → ℝ := fun p =>
    mixedBracket p.1 p.2 ^ (0 : ℝ) * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))
  let B : CoeffIndex d d → ℝ := fun p =>
    gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖
  have hwm : Measurable (fun p : CoeffIndex d d => gevWeight lam s p.1 p.2) := by
    refine measurable_weight_uncurry (W := fun k eta => gevWeight lam s k eta) ?_
    intro k
    simp only [gevWeight, bracket_eq_mixedBracket_lp]
    exact Real.measurable_exp.comp ((measurable_sobolevWeight s k).const_mul lam)
  have hBm : AEStronglyMeasurable B (Measure.count.prod volume) :=
    hwm.aestronglyMeasurable.mul h.1.norm
  have hB2 : MemLp B 2 (Measure.count.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm hBm]
    refine ⟨hBm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun p => sq_nonneg ‖B p‖)]
    have heq : (fun p : CoeffIndex d d => ENNReal.ofReal (‖B p‖ ^ 2)) =
        fun p => ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2) := by
      funext p
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (gevWeight_pos _ _ _ _).le (norm_nonneg _)
    rw [heq]
    exact lt_top_iff_ne_top.mpr h.2
  have hAm : AEStronglyMeasurable A (Measure.count.prod volume) :=
    (Limit.measurable_gevreyMajorant d lam s 0).aestronglyMeasurable
  have hA2 : MemLp A 2 (Measure.count.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm hAm]
    have hi := Limit.integrable_gevreyMajorant_coeffMeasure d (lam := 2 * lam)
      (s := s) (rho := (0 : ℕ)) (by positivity) hs (by positivity)
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [A, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (Real.exp_pos _).le),
      Limit.gevreyMajorant]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (mixedBracket_nonneg _ _)]
    rw [← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1
      push_cast
      ring_nf
  haveI : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hAB : Integrable (A * B) (Measure.count.prod volume) :=
    memLp_one_iff_integrable.mp (hA2.mul hB2)
  have hnorm : Integrable (fun p : CoeffIndex d d => ‖Function.uncurry b p‖)
      (Measure.count.prod volume) := by
    refine hAB.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply, A, B, gevWeight, bracket_eq_mixedBracket_lp]
    have he : Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
        Real.exp (lam * mixedBracket p.1 p.2 ^ s) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc
      mixedBracket p.1 p.2 ^ (0 : ℝ) * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
            (Real.exp (lam * mixedBracket p.1 p.2 ^ s) * ‖b p.1 p.2‖)
          = mixedBracket p.1 p.2 ^ (0 : ℝ) *
            ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
              Real.exp (lam * mixedBracket p.1 p.2 ^ s)) * ‖b p.1 p.2‖) := by ring
      _ = ‖Function.uncurry b p‖ := by
        rw [he, one_mul, Real.rpow_zero, one_mul]
        rfl
  have hfin : HasFiniteIntegral (Function.uncurry b) (Measure.count.prod volume) :=
    hnorm.hasFiniteIntegral.congr' (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
  exact ⟨h.1, hfin⟩

/-- Quantitative Minkowski bound for a positive-radius finite Gevrey synthesis.  The right side
is the lattice `L¹` norm of the velocity-fibre `L²` norms, which is the coefficient quantity used
by dominated-convergence arguments. -/
theorem FiniteGevreyCoeff.memLp_and_eLpNorm_le_of_isMixedSynthesis
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {q : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfin : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (hsynth : IsMixedSynthesis b q) :
    MemLp (Function.uncurry q) 2 (Limit.physProdMeasure d) ∧
      eLpNorm (Function.uncurry q) 2 (Limit.physProdMeasure d) ≤
        finiteSynthesisL2Const d *
          ∫⁻ k : Fin d → ℤ, eLpNorm (b k) 2 volume ∂Measure.count := by
  have hintJoint : Integrable (Function.uncurry b) (Measure.count.prod volume) :=
    hfin.integrable hlam hs
  have hint : ∀ k, Integrable (b k) := by
    exact Measure.ae_count_iff.mp hintJoint.prod_right_ae
  have hbaseInt : Integrable
      (fun k : Fin d → ℤ => ∫ eta, ‖b k eta‖) Measure.count := by
    simpa [Function.comp_def] using hintJoint.norm.swap.integral_prod_right
  have hbaseSum : Summable (fun k : Fin d → ℤ => ∫ eta, ‖b k eta‖) := by
    have hs := integrable_count_iff.mp hbaseInt
    refine hs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hmajorSum : Summable (fun k : Fin d → ℤ =>
      |((2 * Real.pi) ^ d : ℝ)⁻¹| * ∫ eta, ‖b k eta‖) :=
    Summable.mul_left _ hbaseSum
  have hfibSum :
      (∫⁻ k : Fin d → ℤ, eLpNorm (b k) 2 volume ∂Measure.count) ≠ ⊤ :=
    hfin.lintegral_eLpNorm_fibre_ne_top hlam hs
  have hfibL2 : ∀ k, MemLp (b k) 2 volume := by
    intro k
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ENNReal) ≠ 0)).mpr
      (lt_top_iff_ne_top.mpr ?_)
    rw [lintegral_count] at hfibSum
    exact ne_top_of_le_ne_top hfibSum
      (le_tsum (fun j : Fin d → ℤ => eLpNorm (b j) 2 volume) k)
  let C : ENNReal := finiteSynthesisL2Const d
  have hC : C ≠ ⊤ := finiteSynthesisL2Const_ne_top d
  have hmode : ∀ k, eLpNorm (inversePhysicalMode (b k) k) 2
      (Limit.physProdMeasure d) ≤ C * eLpNorm (b k) 2 volume := by
    intro k
    rw [eLpNorm_inversePhysicalMode_eq (b k) k
      (memLp_inverseVelSlice (hint k) (hfibL2 k)).aestronglyMeasurable]
    dsimp [C]
    rw [finiteSynthesisL2Const]
    calc
      _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ d) ^ (1 / 2 : ℝ) *
          (inverseVelSliceL2Const d * eLpNorm (b k) 2 volume) :=
        by gcongr; exact eLpNorm_inverseVelSlice_le (hint k) (hfibL2 k)
      _ = _ := by ring
  have hle : (∫⁻ k : Fin d → ℤ,
      eLpNorm (inversePhysicalMode (b k) k) 2 (Limit.physProdMeasure d)
      ∂Measure.count) ≤ C *
        ∫⁻ k : Fin d → ℤ, eLpNorm (b k) 2 volume ∂Measure.count := by
    calc
      _ ≤ ∫⁻ k : Fin d → ℤ, C * eLpNorm (b k) 2 volume ∂Measure.count :=
        lintegral_mono hmode
      _ = _ := lintegral_const_mul' _ _ hC
  have hrhs : (∫⁻ k : Fin d → ℤ,
      eLpNorm (inversePhysicalMode (b k) k) 2 (Limit.physProdMeasure d)
      ∂Measure.count) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfibSum) hle
  have hmink := FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general
    (mu := Limit.physProdMeasure d) (nu := Measure.count) (p := (2 : ENNReal))
    (by norm_num) (by norm_num)
    (aestronglyMeasurable_inversePhysicalMode hint) hrhs
  have hcount : ∀ p, Integrable
      (fun k : Fin d → ℤ => inversePhysicalMode (b k) k p) Measure.count := by
    intro p
    rw [integrable_count_iff]
    refine hmajorSum.of_norm_bounded fun k => ?_
    rw [inversePhysicalMode, norm_mul, norm_posChar, one_mul, inverseVelSlice, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      ‖∫ eta, b k eta * velChar eta p.2‖ ≤
          ∫ eta, ‖b k eta * velChar eta p.2‖ := norm_integral_le_integral_norm _
      _ = ∫ eta, ‖b k eta‖ := by
        apply integral_congr_ae
        filter_upwards with eta
        rw [norm_mul, norm_velChar, mul_one]
  rw [show Function.uncurry q =
      fun p => ∫ k : Fin d → ℤ, inversePhysicalMode (b k) k p ∂Measure.count by
    funext p
    change q p.1 p.2 = _
    rw [hsynth p.1 p.2]
    rw [integral_countable (hcount p)]
    simp only [MeasureTheory.Measure.real]
    simp
    apply tsum_congr
    intro k
    rw [inversePhysicalMode, inverseVelSlice]
    have hc : (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)) =
        ((2 * (Real.pi : ℂ)) ^ d)⁻¹ := by
      push_cast
      rfl
    rw [hc]
    exact mul_comm
      (((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
        ∫ eta, b k eta * velChar eta p.2)
      (posChar k p.1)]
  refine ⟨hmink.1, ?_⟩
  exact hmink.2.trans hle

/-- A positive-radius finite Gevrey coefficient synthesizes an `L²` physical function on the
source cylinder. -/
theorem FiniteGevreyCoeff.memLp_of_isMixedSynthesis
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {q : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfin : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (hsynth : IsMixedSynthesis b q) :
    MemLp (Function.uncurry q) 2 (Limit.physProdMeasure d) :=
  (hfin.memLp_and_eLpNorm_le_of_isMixedSynthesis hlam hs hsynth).1

/-- Convergence to zero in the mixed Gevrey coefficient `L²` norm forces convergence to zero of
the physical `L²` norm of the corresponding literal syntheses.  This form is designed for
coefficient differences: the synthesis and finiteness hypotheses are imposed separately at every
index, while both comparison constants are independent of that index. -/
theorem tendsto_toReal_eLpNorm_synthesis_of_tendsto_gevrey
    {I : Type*} {l : Filter I} [Filter.NeBot l]
    {b : I → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {q : I → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hlam : 0 < lam) (hs : 0 < s)
    (hfin : ∀ i, FiniteGevreyCoeff lam s (b i))
    (hsynth : ∀ i, IsMixedSynthesis (b i) (q i))
    (ht : Tendsto (fun i =>
      (ennMixedL2 (fun k eta =>
        ENNReal.ofReal (gevWeight lam s k eta) * ‖b i k eta‖ₑ)).toReal) l (nhds 0)) :
    Tendsto (fun i =>
      (eLpNorm (Function.uncurry (q i)) 2 (Limit.physProdMeasure d)).toReal) l (nhds 0) := by
  let D : ENNReal := ennL2 (fun k : Fin d → ℤ =>
    ENNReal.ofReal (Real.exp (-(lam * latticeBracket k ^ s))))
  let C : ℝ := (finiteSynthesisL2Const d).toReal * D.toReal
  refine squeeze_zero' (g := fun i => C *
      (ennMixedL2 (fun k eta =>
        ENNReal.ofReal (gevWeight lam s k eta) * ‖b i k eta‖ₑ)).toReal)
    (Filter.Eventually.of_forall fun i => ENNReal.toReal_nonneg) ?_ ?_
  · exact Filter.Eventually.of_forall fun i => by
      obtain ⟨hfibre, hmajor, _hmixed⟩ :=
        (hfin i).lintegral_eLpNorm_fibre_le_weighted_and_ne_top hlam hs
      have hphysical :=
        ((hfin i).memLp_and_eLpNorm_le_of_isMixedSynthesis hlam hs (hsynth i)).2
      have hle : eLpNorm (Function.uncurry (q i)) 2 (Limit.physProdMeasure d) ≤
          finiteSynthesisL2Const d *
            (D * ennMixedL2 (fun k eta =>
              ENNReal.ofReal (gevWeight lam s k eta) * ‖b i k eta‖ₑ)) :=
        hphysical.trans (by gcongr)
      have htop : finiteSynthesisL2Const d *
          (D * ennMixedL2 (fun k eta =>
            ENNReal.ofReal (gevWeight lam s k eta) * ‖b i k eta‖ₑ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (finiteSynthesisL2Const_ne_top d) (by simpa [D] using hmajor)
      have hr := ENNReal.toReal_mono htop hle
      simpa [C, D, ENNReal.toReal_mul, mul_assoc] using hr
  · simpa [C] using tendsto_const_nhds.mul ht



end

end LandauDamping.IndepMV
