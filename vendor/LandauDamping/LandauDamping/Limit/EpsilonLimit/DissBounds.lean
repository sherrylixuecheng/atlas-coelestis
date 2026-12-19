import LandauDamping.Limit.EpsilonLimit.Bounds
import Mathlib.Topology.Semicontinuity.Basic

/-!
# P15 Layer E — dissipation inherited by the epsilon limit

The dissipation weight is stronger than the `X_low` weight and is unbounded. Its norm is
nevertheless lower semicontinuous on the complete carrier: closed weighted-norm sublevel sets
follow from convergence in measure and Fatou. This file applies that fact first to each retained
moment, then to the finite moment sum, and finally in time.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Multiplication by an arbitrary measurable weight followed by the extended `L²` norm is lower
semicontinuous on `Lp`. No boundedness of the multiplier is required. -/
theorem eLpNorm_mul_lowerSemicontinuous {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (w : X → ℂ) (hw : AEStronglyMeasurable w μ) :
    LowerSemicontinuous (fun z : Lp ℂ 2 μ =>
      eLpNorm (fun x => w x * (z : X → ℂ) x) 2 μ) := by
  intro z y hy
  by_contra hnot
  have hfreq : ∃ᶠ z' : Lp ℂ 2 μ in 𝓝 z,
      eLpNorm (fun x => w x * (z' : X → ℂ) x) 2 μ ≤ y := by
    simpa only [not_eventually, not_lt] using hnot
  let l : Filter (Lp ℂ 2 μ) := 𝓝 z ⊓ 𝓟 {z' |
    eLpNorm (fun x => w x * (z' : X → ℂ) x) 2 μ ≤ y}
  letI : NeBot l := frequently_iff_neBot.mp hfreq
  have htend : Tendsto (fun z' : Lp ℂ 2 μ => z') l (𝓝 z) :=
    tendsto_id.mono_left inf_le_left
  have hbound : ∀ᶠ z' : Lp ℂ 2 μ in l,
      eLpNorm (fun x => w x * (z' : X → ℂ) x) 2 μ ≤ y := by
    apply (Filter.le_def.mp (show l ≤ 𝓟 {z' : Lp ℂ 2 μ |
      eLpNorm (fun x => w x * (z' : X → ℂ) x) 2 μ ≤ y} from inf_le_right))
    simp
  have hclosed := eLpNorm_mul_le_of_tendsto_Lp w hw
    (fun z' : Lp ℂ 2 μ => z') z y htend hbound
  exact (not_lt_of_ge hclosed) hy

/-- Sequential lower semicontinuity of an unbounded weighted `L²` norm. -/
theorem eLpNorm_mul_le_liminf_of_tendsto_Lp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (w : X → ℂ) (hw : AEStronglyMeasurable w μ)
    (f : ℕ → Lp ℂ 2 μ) (z : Lp ℂ 2 μ) (htend : Tendsto f atTop (𝓝 z)) :
    eLpNorm (fun x => w x * (z : X → ℂ) x) 2 μ ≤
      liminf (fun n => eLpNorm (fun x => w x * (f n : X → ℂ) x) 2 μ) atTop := by
  let φ : Lp ℂ 2 μ → ℝ≥0∞ := fun u => eLpNorm (fun x => w x * (u : X → ℂ) x) 2 μ
  calc
    φ z ≤ liminf φ (𝓝 z) := lowerSemicontinuousAt_iff_le_liminf.1
      (eLpNorm_mul_lowerSemicontinuous w hw z)
    _ ≤ liminf φ (Filter.map f atTop) := liminf_le_liminf_of_le htend
    _ = liminf (fun n => φ (f n)) atTop := rfl

/-- Squared form of the preceding lower-semicontinuity statement. -/
theorem eLpNorm_mul_sq_le_liminf_of_tendsto_Lp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (w : X → ℂ) (hw : AEStronglyMeasurable w μ)
    (f : ℕ → Lp ℂ 2 μ) (z : Lp ℂ 2 μ) (htend : Tendsto f atTop (𝓝 z)) :
    eLpNorm (fun x => w x * (z : X → ℂ) x) 2 μ ^ 2 ≤
      liminf (fun n => eLpNorm (fun x => w x * (f n : X → ℂ) x) 2 μ ^ 2) atTop := by
  let u : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => w x * (f n : X → ℂ) x) 2 μ
  have hnorm := eLpNorm_mul_le_liminf_of_tendsto_Lp w hw f z htend
  have hpow : Monotone (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) := fun _ _ h => pow_le_pow_left' h 2
  calc
    eLpNorm (fun x => w x * (z : X → ℂ) x) 2 μ ^ 2 ≤ (liminf u atTop) ^ 2 :=
      pow_le_pow_left' hnorm 2
    _ = liminf (fun n => u n ^ 2) atTop :=
      hpow.map_liminf_of_continuousAt u (ENNReal.continuous_pow 2).continuousAt

/-- The extended weighted square of one coordinate of the complete `X_low` carrier. -/
noncomputable def xlowCoordWeightedSq {P : LDParameters d} (q : ℝ) (W : MixedWeight d d)
    (u : XlowLp P) (alpha : RetainedIndex P) : ℝ≥0∞ :=
  eLpNorm (fun p : CoeffIndex d d =>
    coeffReweight q W p * (u alpha : CoeffIndex d d → ℂ) p)
    2 (coeffMeasure d d) ^ 2

/-- The carrier weighted square is lower semicontinuous under coordinate convergence. -/
theorem xlowCoordWeightedSq_le_liminf {P : LDParameters d} (q : ℝ)
    (W : MixedWeight d d) (hW : ∀ k, Measurable (W k))
    (u : ℕ → XlowLp P) (z : XlowLp P) (alpha : RetainedIndex P)
    (htend : Tendsto u atTop (𝓝 z)) :
    xlowCoordWeightedSq q W z alpha ≤
      liminf (fun n => xlowCoordWeightedSq q W (u n) alpha) atTop := by
  apply eLpNorm_mul_sq_le_liminf_of_tendsto_Lp
  · exact (Complex.measurable_ofReal.comp
      ((measurable_weight_uncurry hW).div
        (measurable_weight_uncurry (measurable_sobolevWeight q)))).aestronglyMeasurable
  · exact tendsto_xlowLp_apply htend alpha

/-- On the chosen raw representative, the carrier weighted square is the coefficient-side
`weightedCoeffSq`. -/
theorem xlowCoordWeightedSq_xlowCoeffRep (P : LDParameters d) (q : ℝ)
    (W : MixedWeight d d) (hW : ∀ k, Measurable (W k))
    (hW0 : ∀ k eta, 0 ≤ W k eta) (u : XlowLp P) (alpha : RetainedIndex P) :
    xlowCoordWeightedSq q W u alpha =
      weightedCoeffSq W (mixedCoeffUncurry (xlowCoeffRep P q u alpha)) := by
  rw [weightedCoeffSq_eq_eLpNorm_sq hW hW0
    (xlowCoeffRep_aestronglyMeasurable P q u alpha)]
  unfold xlowCoordWeightedSq
  congr 1
  apply eLpNorm_congr_ae
  exact Filter.Eventually.of_forall fun p =>
    coeffReweight_mul_limitCoord P q W u alpha p

/-- At a positive regularization scale, the carrier weighted square is the weighted square of
the corresponding regularized coefficient. -/
theorem xlowCoordWeightedSq_regXlowPoint (P : LDParameters d)
    {q0 T M C_W gamma : ℝ} {N : ℕ} {Wpot : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps Wpot)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps Wpot q0 T M C_W gamma N (S eps))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (W : MixedWeight d d)
    (hW : ∀ k, Measurable (W k)) (hW0 : ∀ k eta, 0 ≤ W k eta)
    {eps : ℝ} (heps : 0 < eps) (alpha : RetainedIndex P) :
    xlowCoordWeightedSq q0 W (regXlowPoint P S C t ht eps) alpha =
      weightedCoeffSq W (mixedCoeffUncurry ((S eps).a t alpha.1)) := by
  rw [regXlowPoint_of_pos P S C t ht heps]
  rw [weightedCoeffSq_eq_eLpNorm_sq hW hW0 ((S eps).hmeas t alpha.1)]
  unfold xlowCoordWeightedSq
  congr 1
  apply eLpNorm_congr_ae
  have hcoe := (memLp_two_sobolevMulCoeff q0 ((S eps).hmeas t alpha.1)
    ((C eps heps).hfinXlow ht alpha.2)).coeFn_toLp
  filter_upwards [hcoe] with p hp
  have hp' :
      (((xlowLpOf P q0 ((S eps).a t) ((S eps).hmeas t)
        (fun beta hbeta => (C eps heps).hfinXlow ht hbeta)) alpha :
          CoeffIndex d d → ℂ) p) =
        mixedCoeffUncurry (sobolevMulCoeff q0 ((S eps).a t alpha.1)) p := by
    change ((memLp_two_sobolevMulCoeff q0 ((S eps).hmeas t alpha.1)
      ((C eps heps).hfinXlow ht alpha.2)).toLp
        (mixedCoeffUncurry (sobolevMulCoeff q0 ((S eps).a t alpha.1))) :
          CoeffIndex d d → ℂ) p = _
    exact hp
  change coeffReweight q0 W p *
      ((xlowLpOf P q0 ((S eps).a t) ((S eps).hmeas t)
        (fun beta hbeta => (C eps heps).hfinXlow ht hbeta)) alpha :
          CoeffIndex d d → ℂ) p =
    ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((S eps).a t alpha.1) p
  rw [hp']
  change (((W p.1 p.2 / sobolevWeight q0 p.1 p.2 : ℝ) : ℂ) *
      (((sobolevWeight q0 p.1 p.2 : ℝ) : ℂ) *
        mixedCoeffUncurry ((S eps).a t alpha.1) p)) = _
  rw [← mul_assoc]
  congr 1
  exact_mod_cast div_mul_cancel₀ (W p.1 p.2)
    (ne_of_gt (sobolevWeight_pos q0 p.1 p.2))

/-- Fatou for a finite sum when each summand is only lower semicontinuous. -/
theorem tsum_le_liminf_of_le_liminf {ι : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    (f : ℕ → ι → ℝ≥0∞) (g : ι → ℝ≥0∞)
    (h : ∀ i, g i ≤ liminf (fun n => f n i) atTop) :
    ∑' i, g i ≤ liminf (fun n => ∑' i, f n i) atTop := by
  rw [← lintegral_count]
  calc
    ∫⁻ i, g i ∂Measure.count ≤ ∫⁻ i, liminf (fun n => f n i) atTop ∂Measure.count :=
      lintegral_mono fun i => h i
    _ ≤ liminf (fun n => ∫⁻ i, f n i ∂Measure.count) atTop :=
      lintegral_liminf_le' (fun n => (measurable_of_countable (f n)).aemeasurable)
    _ = liminf (fun n => ∑' i, f n i) atTop := by
      congr 2
      funext n
      exact lintegral_count (f n)

/-- Finite-support specialization of countable Fatou. -/
theorem finset_sum_le_liminf_of_le_liminf {ι : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] (s : Finset ι)
    (f : ℕ → ι → ℝ≥0∞) (g : ι → ℝ≥0∞)
    (h : ∀ i ∈ s, g i ≤ liminf (fun n => f n i) atTop) :
    ∑ i ∈ s, g i ≤ liminf (fun n => ∑ i ∈ s, f n i) atTop := by
  classical
  let F : ℕ → ι → ℝ≥0∞ := fun n i => if i ∈ s then f n i else 0
  let G : ι → ℝ≥0∞ := fun i => if i ∈ s then g i else 0
  have hpoint : ∀ i, G i ≤ liminf (fun n => F n i) atTop := by
    intro i
    by_cases hi : i ∈ s
    · simpa [F, G, hi] using h i hi
    · simp [F, G, hi]
  have hfatou := tsum_le_liminf_of_le_liminf F G hpoint
  have hG : ∑' i, G i = ∑ i ∈ s, g i := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [G, hi])]
    simp [G]
  have hF : (fun n => ∑' i, F n i) = (fun n => ∑ i ∈ s, f n i) := by
    funext n
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [F, hi])]
    simp [F]
  rwa [hG, hF] at hfatou

/-- The extended-real dissipation square before the deliberately totalized `toReal` conversion. -/
noncomputable def dissSqMass (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
      (fcoeff t alpha)

/-- The extended-real time mass associated to `dissSqMass`. -/
noncomputable def rawDissMass (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T,
    ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P fcoeff t ∂volume

/-- The canonical retained family has no larger pointwise extended dissipation square than the
liminf of the positive-scale regularized family. -/
theorem EpsilonLimitSetup.limit_dissSqMass_le_liminf {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) :
    dissSqMass P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) t ≤
      liminf (fun n => dissSqMass P
        (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t) atTop := by
  classical
  apply finset_sum_le_liminf_of_le_liminf
  intro alpha halpha
  change weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
      (mixedCoeffUncurry (D.limitMomentReal t alpha)) ≤ _
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  let WG : MixedWeight d d :=
    sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s
  have htend : Tendsto
      (fun n => regXlowPoint P D.S D.C t t.property (positiveScaleSeq n)) atTop
      (𝓝 (D.limitCurve t)) :=
    (D.tendstoUniformly_limitCurve.tendsto_at t).comp positiveScaleSeq_tendsto
  have hls := xlowCoordWeightedSq_le_liminf D.q0 WG
    (measurable_sobolevGevreyWeight
      (P.sigma + P.s / 2 + 1) (lam P t) P.s)
    (fun n => regXlowPoint P D.S D.C t t.property (positiveScaleSeq n))
    (D.limitCurve t) idx htend
  have hz := xlowCoordWeightedSq_xlowCoeffRep P D.q0 WG
    (measurable_sobolevGevreyWeight
      (P.sigma + P.s / 2 + 1) (lam P t) P.s)
    (fun k eta => (sobolevGevreyWeight_pos
      (P.sigma + P.s / 2 + 1) (lam P t) P.s k eta).le)
    (D.limitCurve t) idx
  have hn : ∀ n, xlowCoordWeightedSq D.q0 WG
      (regXlowPoint P D.S D.C t t.property (positiveScaleSeq n)) idx =
      weightedCoeffSq WG
        (mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a t alpha)) := by
    intro n
    exact xlowCoordWeightedSq_regXlowPoint P D.S D.C t t.property WG
      (measurable_sobolevGevreyWeight
        (P.sigma + P.s / 2 + 1) (lam P t) P.s)
      (fun k eta => (sobolevGevreyWeight_pos
        (P.sigma + P.s / 2 + 1) (lam P t) P.s k eta).le)
      (positiveScaleSeq_pos n) idx
  rw [D.limitMomentReal_of_mem t.property alpha, D.limitMoment_of_mem t halpha]
  rw [← hz]
  exact hls.trans_eq (congrArg (fun u : ℕ → ℝ≥0∞ => liminf u atTop) (funext hn))

/-- The totalized real dissipation mass is bounded by the honest extended-real mass. -/
theorem dissMass_le_rawDissMass (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) :
    dissMass P fcoeff T ≤ rawDissMass P fcoeff T := by
  unfold dissMass rawDissMass dissIntegrand dissSqMass
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hc : 0 ≤ -deriv (lam P) t := neg_nonneg.mpr (deriv_lam_nonpos P ht.1.le)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg]
  · gcongr
    exact ENNReal.ofReal_toReal_le
  · exact fun _ _ => ENNReal.toReal_nonneg

/-- With the construction's pointwise finiteness licence, the raw and totalized dissipation
masses agree. -/
theorem rawDissMass_eq_dissMass_of_ae_finite (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ)
    (hfin : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (fcoeff t alpha) ≠ ⊤) :
    rawDissMass P fcoeff T = dissMass P fcoeff T := by
  unfold rawDissMass dissMass dissIntegrand dissSqMass
  apply lintegral_congr_ae
  filter_upwards [hfin, ae_restrict_mem measurableSet_Ioc] with t htfin ht
  have hc : 0 ≤ -deriv (lam P) t := neg_nonneg.mpr (deriv_lam_nonpos P ht.1.le)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    apply Finset.sum_congr rfl
    intro alpha halpha
    exact (ENNReal.ofReal_toReal (htfin alpha halpha)).symm
  · exact fun _ _ => ENNReal.toReal_nonneg

/-- Multiplication by the nonnegative radius-decay factor preserves the pointwise liminf lower
bound for the dissipation square. -/
theorem EpsilonLimitSetup.limit_rawDissIntegrand_le_liminf {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) :
    ENNReal.ofReal (-deriv (lam P) t) *
        dissSqMass P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) t ≤
      liminf (fun n => ENNReal.ofReal (-deriv (lam P) t) *
        dissSqMass P
          (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t) atTop := by
  let c : ℝ≥0∞ := ENNReal.ofReal (-deriv (lam P) t)
  let u : ℕ → ℝ≥0∞ := fun n => dissSqMass P
    (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t
  have hs := D.limit_dissSqMass_le_liminf t
  calc
    c * dissSqMass P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) t
        ≤ c * liminf u atTop := mul_le_mul' le_rfl hs
    _ = liminf (fun _n : ℕ => c) atTop * liminf u atTop := by simp
    _ ≤ liminf ((fun _n : ℕ => c) * u) atTop := ENNReal.le_liminf_mul

/-- Time Fatou for the honest extended-real dissipation mass of the canonical limit. -/
theorem EpsilonLimitSetup.limit_rawDissMass_le_liminf {P : LDParameters d}
    (D : EpsilonLimitSetup P)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P
        (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t)
      (volume.restrict (Set.Ioc 0 D.T))) :
    rawDissMass P
        (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) D.T ≤
      liminf (fun n => rawDissMass P
        (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) D.T) atTop := by
  unfold rawDissMass
  calc
    (∫⁻ t in Set.Ioc 0 D.T, ENNReal.ofReal (-deriv (lam P) t) *
        dissSqMass P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) t ∂volume)
      ≤ ∫⁻ t in Set.Ioc 0 D.T, liminf (fun n =>
          ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P
            (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t)
          atTop ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact D.limit_rawDissIntegrand_le_liminf ⟨t, ht.1.le, ht.2⟩
    _ ≤ liminf (fun n => ∫⁻ t in Set.Ioc 0 D.T,
          ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P
            (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t
          ∂volume) atTop := lintegral_liminf_le' hmeas

/-- **`eq:P15-limit-bounds`, dissipation clause.** The scale-uniform regularized dissipation
bound passes to the canonical finite-moment epsilon limit. -/
theorem EpsilonLimitSetup.limit_Diss_eps_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (B : ℝ) (hB : 0 ≤ B)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (-deriv (lam P) t) * dissSqMass P
        (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) t)
      (volume.restrict (Set.Ioc 0 D.T)))
    (hfinPoint : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 D.T),
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a t alpha)) ≠ ⊤)
    (hfinMass : ∀ n, dissMass P
      (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) D.T ≠ ⊤)
    (hbound : ∀ n, Diss_eps P
      (fun s alpha => mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)) D.T ≤ B) :
    Diss_eps P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) D.T ≤ B := by
  let fseq : ℕ → ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ := fun n s alpha =>
    mixedCoeffUncurry ((D.S (positiveScaleSeq n)).a s alpha)
  let flim : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ := fun s alpha =>
    mixedCoeffUncurry (D.limitMomentReal s alpha)
  have hmassSeq : ∀ n, dissMass P (fseq n) D.T ≤ ENNReal.ofReal (B ^ 2) := fun n =>
    dissMass_le_of_Diss_eps_le P (fseq n) D.T B hB (hfinMass n) (hbound n)
  have hrawEq : ∀ n, rawDissMass P (fseq n) D.T = dissMass P (fseq n) D.T := fun n =>
    rawDissMass_eq_dissMass_of_ae_finite P (fseq n) D.T (hfinPoint n)
  have hraw : rawDissMass P flim D.T ≤ ENNReal.ofReal (B ^ 2) :=
    D.limit_rawDissMass_le_liminf hmeas |>.trans <|
      liminf_le_of_frequently_le' <| Frequently.of_forall fun n => by
        rw [hrawEq n]
        exact hmassSeq n
  have hmass : dissMass P flim D.T ≤ ENNReal.ofReal (B ^ 2) :=
    (dissMass_le_rawDissMass P flim D.T).trans hraw
  rw [Diss_eps_eq_sqrt_dissMass_toReal]
  have hreal : (dissMass P flim D.T).toReal ≤ B ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) hmass
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (dissMass P flim D.T).toReal)
  nlinarith [Real.sqrt_nonneg (dissMass P flim D.T).toReal]

end

end Limit

end LandauDamping
