import LandauDamping.Limit.EpsilonLimit.Field
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation

/-!
# P15 Layer E — bounds inherited by the complete-carrier limit

Closed norm balls pass directly to the full-net limit.  This file records that automatic part of
item 30 separately from the later Fatou argument for the stronger Gevrey energy and dissipation.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open EnergyBootstrap
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A fixed positive sequence tending to the full-filter endpoint. -/
noncomputable def positiveScaleSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem positiveScaleSeq_pos (n : ℕ) : 0 < positiveScaleSeq n := by
  unfold positiveScaleSeq
  positivity

theorem positiveScaleSeq_tendsto :
    Tendsto positiveScaleSeq atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall positiveScaleSeq_pos⟩
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Lower semicontinuity for an additional fixed measurable multiplier along `L²` convergence.

The multiplier may be unbounded.  The proof extracts an almost-everywhere convergent subsequence
from convergence in measure and applies Fatou through Mathlib's `eLpNorm_le_of_ae_tendsto`. -/
theorem eLpNorm_mul_le_of_tendsto_Lp {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    (w : X → ℂ) (hw : AEStronglyMeasurable w μ)
    (f : ι → Lp ℂ 2 μ) (z : Lp ℂ 2 μ) (C : ℝ≥0∞)
    (htend : Tendsto f l (𝓝 z))
    (hbound : ∀ᶠ i in l, eLpNorm (fun x => w x * (f i : X → ℂ) x) 2 μ ≤ C) :
    eLpNorm (fun x => w x * (z : X → ℂ) x) 2 μ ≤ C := by
  have hmeasure : TendstoInMeasure μ (fun i => (f i : X → ℂ)) l (z : X → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp htend
  obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae'
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
      (f := fun n x => w x * (f (ns n) : X → ℂ) x)
      (g := fun x => w x * (z : X → ℂ) x) (C := C)
  · exact hns.eventually hbound
  · intro n
    exact hw.mul (Lp.aestronglyMeasurable (f (ns n)))
  · exact hw.mul (Lp.aestronglyMeasurable z)
  · filter_upwards [hae] with x hx
    exact tendsto_const_nhds.mul hx

/-- Fatou in the form used by the epsilon-limit layer: pointwise convergence of nonnegative
densities and one scale-independent bound on their masses. -/
theorem lintegral_le_of_tendsto_of_uniform_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞) (C : ℝ≥0∞)
    (hmeas : ∀ n, AEMeasurable (f n) μ)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hbound : ∀ n, ∫⁻ x, f n x ∂μ ≤ C) :
    ∫⁻ x, g x ∂μ ≤ C := by
  have hfatou := lintegral_liminf_le' (u := (atTop : Filter ℕ)) hmeas
  have hleft : (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) = ∫⁻ x, g x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [htend] with x hx
    exact hx.liminf_eq
  rw [hleft] at hfatou
  exact hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbound))

/-- Lower-semicontinuous variant of `lintegral_le_of_tendsto_of_uniform_bound`.  This is the
appropriate form when the integrand itself contains a countable mode sum, to which Fatou is
applied first. -/
theorem lintegral_le_of_le_liminf_of_uniform_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞) (C : ℝ≥0∞)
    (hmeas : ∀ n, AEMeasurable (f n) μ)
    (hlower : ∀ᵐ x ∂μ, g x ≤ liminf (fun n => f n x) atTop)
    (hbound : ∀ n, ∫⁻ x, f n x ∂μ ≤ C) :
    ∫⁻ x, g x ∂μ ≤ C := by
  calc
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, liminf (fun n => f n x) atTop ∂μ :=
      lintegral_mono_ae hlower
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hmeas
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- Fatou for a countable mode sum, stated directly in `tsum` form. -/
theorem tsum_le_liminf_of_tendsto {K : Type*} [MeasurableSpace K] [Countable K]
    [MeasurableSingletonClass K] (f : ℕ → K → ℝ≥0∞) (g : K → ℝ≥0∞)
    (htend : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k))) :
    ∑' k, g k ≤ liminf (fun n => ∑' k, f n k) atTop := by
  rw [← lintegral_count]
  calc
    ∫⁻ k, g k ∂Measure.count = ∫⁻ k, liminf (fun n => f n k) atTop ∂Measure.count := by
      apply lintegral_congr
      intro k
      exact (htend k).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ k, f n k ∂Measure.count) atTop :=
      lintegral_liminf_le' (fun n => (measurable_of_countable (f n)).aemeasurable)
    _ = liminf (fun n => ∑' k, f n k) atTop := by
      congr 2
      funext n
      exact lintegral_count (f n)

/-- The `ℝ≥0∞` mass underneath `Rho_eps`, named so that finiteness and Fatou can be stated without
passing through the deliberately totalized `toReal` wrapper. -/
noncomputable def rhoMass (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ)
    (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T,
    ENNReal.ofReal (jbr t ^ (2 * P.b)) *
      ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhohat t k.1‖ ^ 2) ∂volume

theorem Rho_eps_eq_sqrt_rhoMass_toReal (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    Rho_eps P rhohat T = Real.sqrt (rhoMass P rhohat T).toReal := rfl

/-- A finite real `Rho_eps` bound is equivalently an upper bound on its underlying `ℝ≥0∞`
mass.  The finiteness licence excludes the totalized `top.toReal = 0` branch. -/
theorem rhoMass_le_of_Rho_eps_le (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (T B : ℝ) (hB : 0 ≤ B)
    (hfin : rhoMass P rhohat T ≠ ⊤) (hRho : Rho_eps P rhohat T ≤ B) :
    rhoMass P rhohat T ≤ ENNReal.ofReal (B ^ 2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le hfin (sq_nonneg B)).2
  rw [Rho_eps_eq_sqrt_rhoMass_toReal] at hRho
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (rhoMass P rhohat T).toReal)
  nlinarith [Real.sqrt_nonneg (rhoMass P rhohat T).toReal]

/-- At a fixed time, pointwise convergence of all punctured density modes gives the Fatou lower
bound for the mode sum occurring in `Rho_eps`. -/
theorem rhoModeSum_le_liminf_of_tendsto (P : LDParameters d) (t : ℝ)
    (rho : ℕ → LatticeVec d → ℂ) (rhoLim : LatticeVec d → ℂ)
    (htend : ∀ k, Tendsto (fun n => rho n k) atTop (𝓝 (rhoLim k))) :
    (∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhoLim k.1‖ ^ 2))
      ≤ liminf (fun n => ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n k.1‖ ^ 2)) atTop := by
  apply tsum_le_liminf_of_tendsto
  intro k
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  exact tendsto_const_nhds.mul ((htend k.1).norm.pow 2)

/-- Sequential lower semicontinuity of the complete density mass.  Measurability is kept explicit
because the regularized construction already exports exactly this licence. -/
theorem rhoMass_le_liminf_of_tendsto (P : LDParameters d) (T : ℝ)
    (rho : ℕ → ℝ → LatticeVec d → ℂ) (rhoLim : ℝ → LatticeVec d → ℂ)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n t k.1‖ ^ 2))
      (volume.restrict (Set.Ioc 0 T)))
    (htend : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ k,
      Tendsto (fun n => rho n t k) atTop (𝓝 (rhoLim t k))) :
    rhoMass P rhoLim T ≤ liminf (fun n => rhoMass P (rho n) T) atTop := by
  have hlower : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ENNReal.ofReal (jbr t ^ (2 * P.b)) *
          (∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhoLim t k.1‖ ^ 2))
        ≤ liminf (fun n => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
          ∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n t k.1‖ ^ 2)) atTop := by
    intro t ht
    have hmode := tsum_le_liminf_of_tendsto
      (f := fun n (k : {k : LatticeVec d // k ≠ 0}) =>
        ENNReal.ofReal (jbr t ^ (2 * P.b)) *
          ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n t k.1‖ ^ 2))
      (g := fun k => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhoLim t k.1‖ ^ 2))
      (fun k => (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((htend t ht k.1).norm.pow 2))))
    simpa only [ENNReal.tsum_mul_left] using hmode
  unfold rhoMass
  calc
    (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhoLim t k.1‖ ^ 2) ∂volume)
      ≤ ∫⁻ t in Set.Ioc 0 T, liminf (fun n =>
          ENNReal.ofReal (jbr t ^ (2 * P.b)) *
            ∑' k : {k : LatticeVec d // k ≠ 0},
              ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n t k.1‖ ^ 2)) atTop
          ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hlower t ht
    _ ≤ liminf (fun n => ∫⁻ t in Set.Ioc 0 T,
          ENNReal.ofReal (jbr t ^ (2 * P.b)) *
            ∑' k : {k : LatticeVec d // k ≠ 0},
              ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rho n t k.1‖ ^ 2) ∂volume)
          atTop := lintegral_liminf_le' hmeas

/-- The streaming density trace of the pointwise zeroth-moment representative, totalized outside
the compact horizon. -/
noncomputable def EpsilonLimitSetup.limitDensityCoeff {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : ℝ) (k : LatticeVec d) : ℂ :=
  if ht : t ∈ Set.Icc (0 : ℝ) D.T then
    D.limitZeroMoment ⟨t, ht⟩ k (t • latticeToEuclidean k)
  else 0

theorem EpsilonLimitSetup.regDensityCoeff_scaleSeq_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) :
    Tendsto (fun n => (D.S (positiveScaleSeq n)).a t 0 k
      (t • latticeToEuclidean k)) atTop (𝓝 (D.limitDensityCoeff t k)) := by
  rw [EpsilonLimitSetup.limitDensityCoeff, dif_pos ht]
  exact (D.regZeroMoment_tendsto ⟨t, ht⟩ k (t • latticeToEuclidean k)).comp
    positiveScaleSeq_tendsto

set_option maxHeartbeats 1600000 in
-- Elaborating the nested dependent punctured-lattice `tsum` instantiation exceeds the default.
/-- Fatou passage for the density mass of the canonical epsilon limit. -/
theorem EpsilonLimitSetup.limit_rhoMass_le_liminf {P : LDParameters d}
    (D : EpsilonLimitSetup P)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
          (streamSymbolA P t k.1 ^ 2 *
            ‖(D.S (positiveScaleSeq n)).a t 0 k.1 (t • latticeToEuclidean k.1)‖ ^ 2))
      (volume.restrict (Set.Ioc 0 D.T))) :
    rhoMass P D.limitDensityCoeff D.T ≤
      liminf (fun n => rhoMass P
        (fun t k => (D.S (positiveScaleSeq n)).a t 0 k (t • latticeToEuclidean k)) D.T)
        atTop := by
  refine rhoMass_le_liminf_of_tendsto P D.T
    (rho := fun n t k => (D.S (positiveScaleSeq n)).a t 0 k (t • latticeToEuclidean k))
    (rhoLim := D.limitDensityCoeff) hmeas ?_
  intro t ht k
  exact D.regDensityCoeff_scaleSeq_tendsto ⟨ht.1.le, ht.2⟩ k

set_option maxHeartbeats 1600000 in
-- The same nested punctured-lattice instantiation as `limit_rhoMass_le_liminf` is elaborated here.
/-- The density bootstrap bound passes to the canonical pointwise trace. -/
theorem EpsilonLimitSetup.limit_Rho_eps_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (B : ℝ) (hB : 0 ≤ B)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (jbr t ^ (2 * P.b)) *
        ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
          (streamSymbolA P t k.1 ^ 2 *
            ‖(D.S (positiveScaleSeq n)).a t 0 k.1 (t • latticeToEuclidean k.1)‖ ^ 2))
      (volume.restrict (Set.Ioc 0 D.T)))
    (hfin : ∀ n, rhoMass P
      (fun t k => (D.S (positiveScaleSeq n)).a t 0 k (t • latticeToEuclidean k)) D.T ≠ ⊤)
    (hbound : ∀ n, Rho_eps P
      (fun t k => (D.S (positiveScaleSeq n)).a t 0 k (t • latticeToEuclidean k)) D.T ≤ B) :
    Rho_eps P D.limitDensityCoeff D.T ≤ B := by
  have hmassSeq : ∀ n, rhoMass P
      (fun t k => (D.S (positiveScaleSeq n)).a t 0 k (t • latticeToEuclidean k)) D.T
        ≤ ENNReal.ofReal (B ^ 2) := fun n =>
    rhoMass_le_of_Rho_eps_le P _ D.T B hB (hfin n) (hbound n)
  have hmass : rhoMass P D.limitDensityCoeff D.T ≤ ENNReal.ofReal (B ^ 2) :=
    D.limit_rhoMass_le_liminf hmeas |>.trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hmassSeq))
  rw [Rho_eps_eq_sqrt_rhoMass_toReal]
  have hreal : (rhoMass P D.limitDensityCoeff D.T).toReal ≤ B ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg B) hmass
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg :
    0 ≤ (rhoMass P D.limitDensityCoeff D.T).toReal)
  nlinarith [Real.sqrt_nonneg (rhoMass P D.limitDensityCoeff D.T).toReal]

/-- The `ℝ≥0∞` mass underneath `Diss_eps`. -/
noncomputable def dissMass (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (dissIntegrand P fcoeff t) ∂volume

theorem Diss_eps_eq_sqrt_dissMass_toReal (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) :
    Diss_eps P fcoeff T = Real.sqrt (dissMass P fcoeff T).toReal := rfl

theorem dissMass_le_of_Diss_eps_le (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T B : ℝ) (hB : 0 ≤ B)
    (hfin : dissMass P fcoeff T ≠ ⊤) (hDiss : Diss_eps P fcoeff T ≤ B) :
    dissMass P fcoeff T ≤ ENNReal.ofReal (B ^ 2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le hfin (sq_nonneg B)).2
  rw [Diss_eps_eq_sqrt_dissMass_toReal] at hDiss
  have hsqrt := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (dissMass P fcoeff T).toReal)
  nlinarith [Real.sqrt_nonneg (dissMass P fcoeff T).toReal]

/-- The outer time-Fatou step for dissipation.  The remaining analytic input is exactly the
per-time lower-semicontinuity of the stronger weighted moment sum. -/
theorem dissMass_le_liminf_of_ae_le_liminf (P : LDParameters d) (T : ℝ)
    (fcoeff : ℕ → ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fLim : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmeas : ∀ n, AEMeasurable
      (fun t => ENNReal.ofReal (dissIntegrand P (fcoeff n) t))
      (volume.restrict (Set.Ioc 0 T)))
    (hlower : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      ENNReal.ofReal (dissIntegrand P fLim t) ≤
        liminf (fun n => ENNReal.ofReal (dissIntegrand P (fcoeff n) t)) atTop) :
    dissMass P fLim T ≤ liminf (fun n => dissMass P (fcoeff n) T) atTop := by
  unfold dissMass
  calc
    (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (dissIntegrand P fLim t) ∂volume)
      ≤ ∫⁻ t in Set.Ioc 0 T,
          liminf (fun n => ENNReal.ofReal (dissIntegrand P (fcoeff n) t)) atTop ∂volume :=
        lintegral_mono_ae hlower
    _ ≤ liminf (fun n => ∫⁻ t in Set.Ioc 0 T,
          ENNReal.ofReal (dissIntegrand P (fcoeff n) t) ∂volume) atTop :=
        lintegral_liminf_le' hmeas

/-- The quotient which changes the stored Sobolev weight into a target positive weight. -/
noncomputable def coeffReweight (q : ℝ) (W : MixedWeight d d) : CoeffIndex d d → ℂ :=
  fun p => ((W p.1 p.2 / sobolevWeight q p.1 p.2 : ℝ) : ℂ)

/-- Reweighting a canonical coordinate is pointwise the target weight times its raw
representative. -/
theorem coeffReweight_mul_limitCoord (P : LDParameters d) (q : ℝ) (W : MixedWeight d d)
    (u : XlowLp P) (alpha : RetainedIndex P) (p : CoeffIndex d d) :
    coeffReweight q W p * (u alpha : CoeffIndex d d → ℂ) p =
      ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry (xlowCoeffRep P q u alpha) p := by
  have hrec := congrFun (sobolevMulCoeff_xlowCoeffRep P q u alpha) p
  change ((W p.1 p.2 / sobolevWeight q p.1 p.2 : ℝ) : ℂ) *
      (u alpha : CoeffIndex d d → ℂ) p = _
  rw [← hrec]
  change ((W p.1 p.2 / sobolevWeight q p.1 p.2 : ℝ) : ℂ) *
      (((sobolevWeight q p.1 p.2 : ℝ) : ℂ) *
        mixedCoeffUncurry (xlowCoeffRep P q u alpha) p) = _
  rw [← mul_assoc]
  congr 1
  exact_mod_cast div_mul_cancel₀ (W p.1 p.2)
    (ne_of_gt (sobolevWeight_pos q p.1 p.2))

/-- A scale-uniform weighted `L²` bound for a retained regularized moment passes to the canonical
limit representative.  This is the reusable Fatou step behind the energy and dissipation parts of
item 30. -/
theorem EpsilonLimitSetup.limitMoment_eLpNorm_weighted_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (W : MixedWeight d d) (hW : ∀ k, Measurable (W k)) (C0 : ℝ≥0∞)
    (hbound : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      eLpNorm (fun p : CoeffIndex d d =>
        ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p)
        2 (coeffMeasure d d) ≤ C0) :
    eLpNorm (fun p : CoeffIndex d d =>
      ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry (D.limitMoment t alpha) p)
      2 (coeffMeasure d d) ≤ C0 := by
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  have hw : AEStronglyMeasurable (coeffReweight D.q0 W) (coeffMeasure d d) := by
    exact (Complex.measurable_ofReal.comp
      ((measurable_weight_uncurry hW).div
        (measurable_weight_uncurry (measurable_sobolevWeight D.q0)))).aestronglyMeasurable
  have htend : Tendsto
      (fun eps => (regXlowPoint P D.S D.C t t.property eps) idx)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((D.limitCurve t) idx)) :=
    D.regMomentLp_tendsto t halpha
  have hb : ∀ᶠ eps in 𝓝[Set.Ioi 0] (0 : ℝ),
      eLpNorm (fun p => coeffReweight D.q0 W p *
        ((regXlowPoint P D.S D.C t t.property eps) idx : CoeffIndex d d → ℂ) p)
        2 (coeffMeasure d d) ≤ C0 := by
    filter_upwards [self_mem_nhdsWithin, hbound] with eps heps hbeps
    rw [regXlowPoint_of_pos P D.S D.C t t.property heps]
    refine hbeps.trans_eq' (eLpNorm_congr_ae ?_)
    have hcoe := (memLp_two_sobolevMulCoeff D.q0 ((D.S eps).hmeas t alpha)
      ((D.C eps heps).hfinXlow t.property halpha)).coeFn_toLp
    filter_upwards [hcoe] with p hp
    have hp' :
        (((xlowLpOf P D.q0 ((D.S eps).a t) ((D.S eps).hmeas t)
          (fun beta hbeta => (D.C eps heps).hfinXlow t.property hbeta)) idx :
            CoeffIndex d d → ℂ) p) =
          mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha)) p := by
      change ((memLp_two_sobolevMulCoeff D.q0 ((D.S eps).hmeas t alpha)
        ((D.C eps heps).hfinXlow t.property halpha)).toLp
          (mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha))) :
            CoeffIndex d d → ℂ) p = _
      exact hp
    change ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p =
      coeffReweight D.q0 W p *
        (((xlowLpOf P D.q0 ((D.S eps).a t) ((D.S eps).hmeas t)
          (fun beta hbeta => (D.C eps heps).hfinXlow t.property hbeta)) idx :
            CoeffIndex d d → ℂ) p)
    rw [hp']
    change ((W p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p =
      ((W p.1 p.2 / sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) *
        (((sobolevWeight D.q0 p.1 p.2 : ℝ) : ℂ) *
          mixedCoeffUncurry ((D.S eps).a t alpha) p)
    rw [← mul_assoc]
    congr 1
    exact_mod_cast (div_mul_cancel₀ (W p.1 p.2)
      (ne_of_gt (sobolevWeight_pos D.q0 p.1 p.2))).symm
  have hlim := eLpNorm_mul_le_of_tendsto_Lp (coeffReweight D.q0 W) hw
    (fun eps => (regXlowPoint P D.S D.C t t.property eps) idx)
    ((D.limitCurve t) idx) C0 htend hb
  rw [D.limitMoment_of_mem t halpha]
  refine (eLpNorm_congr_ae (Filter.Eventually.of_forall fun p => ?_)).trans_le hlim
  exact (coeffReweight_mul_limitCoord P D.q0 W (D.limitCurve t) idx p).symm

/-- The `B`-side Gevrey surrogate is the real `L²` norm of the explicitly weighted field. -/
theorem gevreyNormB_eq_eLpNorm_toReal (P : LDParameters d) (t : ℝ)
    (a : CoeffIndex d d → ℂ) (hmeas : AEStronglyMeasurable a (coeffMeasure d d)) :
    gevreyNormB P t a =
      (eLpNorm (fun p : CoeffIndex d d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2 : ℝ) : ℂ) * a p)
        2 (coeffMeasure d d)).toReal := by
  rw [gevreyNormB, weightedCoeffSq_eq_eLpNorm_sq
    (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
    (fun k eta => (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
    hmeas]
  rw [ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- A scale-uniform bound on one regularized `B`-weighted retained moment passes to its canonical
limit representative. -/
theorem EpsilonLimitSetup.limitMoment_gevreyNormB_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      gevreyNormB P t (mixedCoeffUncurry ((D.S eps).a t alpha)) ≤ B) :
    gevreyNormB P t (mixedCoeffUncurry (D.limitMoment t alpha)) ≤ B := by
  let WG : MixedWeight d d :=
    sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s
  have hraw : eLpNorm (fun p : CoeffIndex d d =>
      ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry (D.limitMoment t alpha) p)
      2 (coeffMeasure d d) ≤ ENNReal.ofReal B := by
    apply D.limitMoment_eLpNorm_weighted_le t halpha WG
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
    filter_upwards [self_mem_nhdsWithin, hbound] with eps heps hbeps
    have hsq := weightedCoeffSq_eq_eLpNorm_sq
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (fun k eta =>
        (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
      ((D.S eps).hmeas t alpha)
    have hpow : eLpNorm (fun p : CoeffIndex d d =>
        ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p)
        2 (coeffMeasure d d) ^ 2 ≠ ⊤ := by
      rw [← hsq]
      exact (D.C eps heps).hfin t (Set.mem_Ici.mpr t.2.1) alpha halpha |>.2
    have hne : eLpNorm (fun p : CoeffIndex d d =>
        ((WG p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry ((D.S eps).a t alpha) p)
        2 (coeffMeasure d d) ≠ ⊤ := by
      intro htop
      apply hpow
      rw [htop]
      norm_num
    apply (ENNReal.le_ofReal_iff_toReal_le hne hB).2
    rw [← gevreyNormB_eq_eLpNorm_toReal P t _ ((D.S eps).hmeas t alpha)]
    exact hbeps
  rw [gevreyNormB_eq_eLpNorm_toReal P t _
    (D.limitMoment_aestronglyMeasurable t alpha)]
  exact ENNReal.toReal_le_of_le_ofReal hB hraw

/-- A pointwise-in-time regularized energy bound passes to the retained limit energy, with the
harmless cardinality loss allowed by the non-sharp constant convention. -/
theorem EpsilonLimitSetup.limit_enerFun_le_card_mul {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((D.S eps).a s alpha)) t ≤ B) :
    enerFun P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) t
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * B := by
  rw [enerFun]
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (D.limitMomentReal t alpha)) ≤ B := by
    intro alpha halpha
    rw [D.limitMomentReal_of_mem t.property alpha]
    apply D.limitMoment_gevreyNormB_le t halpha B hB
    filter_upwards [hbound] with eps hbeps
    refine (Finset.single_le_sum
      (fun beta _ => gevreyNormB_nonneg P t
        (mixedCoeffUncurry ((D.S eps).a t beta))) halpha).trans ?_
    exact hbeps
  calc
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P t (mixedCoeffUncurry (D.limitMomentReal t alpha))
      ≤ ∑ _alpha ∈ multiIndexLeDeg d (Nat.floor P.m), B :=
        Finset.sum_le_sum fun alpha halpha => hterm alpha halpha
    _ = ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- The horizon energy of the canonical limit inherits a uniform pointwise energy bound. -/
theorem EpsilonLimitSetup.limit_Ener_le_card_mul {P : LDParameters d}
    (D : EpsilonLimitSetup P) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) D.T, ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      enerFun P (fun s alpha => mixedCoeffUncurry ((D.S eps).a s alpha)) t ≤ B) :
    Ener_eps P (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) D.T
      ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * B := by
  rw [Ener_eps_eq_sSup_enerFun]
  refine csSup_le ⟨enerFun P
    (fun s alpha => mixedCoeffUncurry (D.limitMomentReal s alpha)) 0,
    ⟨0, ⟨le_refl 0, D.hT0⟩, rfl⟩⟩ ?_
  rintro y ⟨t, ht, rfl⟩
  exact D.limit_enerFun_le_card_mul ⟨t, ht⟩ B hB (hbound t ht)

/-- Any scale-uniform `XlowLp` bound passes to the canonical epsilon limit at a fixed time. -/
theorem limitXlowPoint_norm_le (P : LDParameters d)
    {q0 T M C_W gamma CRem B : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegDiffLicense P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0)
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (hdata : Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0))
    (t : Set.Icc (0 : ℝ) T)
    (hbound : ∀ eps : ℝ, 0 < eps → ‖regXlowPoint P S C t t.property eps‖ ≤ B) :
    ‖limitXlowPoint P S C L hf0 henergy hT0 hconst hdata t‖ ≤ B := by
  have htend := regXlowPoint_tendsto_limit P S C L hf0 henergy hT0 hconst hdata t
  apply le_of_tendsto htend.norm
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact hbound eps heps

end

end Limit

end LandauDamping
