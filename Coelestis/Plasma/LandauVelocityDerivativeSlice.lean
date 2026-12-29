import LandauDamping.Book.Independent.PhysicalClass
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words
import Coelestis.Plasma.LandauPositionSobolev
import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Physical.ClassVelocityBounds
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv

/-!
# Weighted velocity derivative slices in the physical class (PL-16)

When `N > d/2` and `N + 1 ≤ K`, the physical `H^K_L` norm controls the velocity
`L²` norm of a weighted velocity derivative uniformly in position. The proof converts
the polynomial moments to the Japanese-bracket weight, pays one derivative in velocity,
and applies the sharp position slice bound at order `N`.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open CylinderFourier LandauDamping.IndepMV LandauDamping.Limit MeasureTheory PeriodicBox
open scoped ContDiff ENNReal

/-- One velocity derivative weighted by the full available velocity moment order. -/
noncomputable def landauWeightedVelocityDeriv {d : ℕ} (L : ℕ) (i : Fin d)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => ((velocityBracket v ^ L : ℝ) : ℂ) *
    fderiv ℝ (Function.uncurry u) (x, v) (0, EuclideanSpace.single i 1)

set_option maxHeartbeats 650000 in
/-- A single velocity derivative has a uniform weighted velocity-square slice bound
at the printed spatial threshold. The comparison constant is independent of the state. -/
theorem landauWeightedVelocityDeriv_slice_le {d K L N : ℕ} (hN : d < 2 * N) (hK : N + 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ},
        MemPhysicalHkEll K L u →
        (∀ v, PeriodicX2pi (fun x => u x v)) →
        ∀ (i : Fin d) (x : Fin d → ℝ),
          Integrable (fun v => ‖landauWeightedVelocityDeriv L i u x v‖ ^ 2) volume ∧
          (∫ v, ‖landauWeightedVelocityDeriv L i u x v‖ ^ 2) ≤
            C * (physicalHkEllNorm K L u) ^ 2 := by
  classical
  obtain ⟨Cs, hCs, hSlice⟩ := landauPosition_velocitySlice_le hN
  obtain ⟨C1, hC1, hBound1⟩ :=
    exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv
      (d := d) K L L 1 0 (by omega) (by simp)
  obtain ⟨CN, hCN, hBoundN⟩ :=
    exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv
      (d := d) K L L (N + 1) 0 hK (by simp)
  refine ⟨Cs * (C1 ^ 2 + d * CN ^ 2), mul_nonneg hCs (by positivity), ?_⟩
  intro u hu hPer i x
  have hMem := (memPhysicalHkEll_iff K L u).1 hu
  obtain ⟨hM1, hM1bound⟩ := hBound1 u hMem
  obtain ⟨hMN, hMNbound⟩ := hBoundN u hMem
  rw [physMoment_zero] at hM1 hM1bound hMN hMNbound
  let dir : ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) := (0, EuclideanSpace.single i 1)
  let g (y : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
    fderiv ℝ (Function.uncurry u) (y, v) dir
  let a (v : EuclideanSpace ℝ (Fin d)) : ℂ := ((velocityBracket v ^ L : ℝ) : ℂ)
  let U := landauWeightedVelocityDeriv L i u
  have hDir : ‖dir‖ = 1 := by simp [dir, Prod.norm_def, PiLp.norm_single]
  have hUDiff : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) :=
    hu.1.of_le (by exact_mod_cast hK)
  have hFDiff : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (fderiv ℝ (Function.uncurry u)) := by
    apply hUDiff.fderiv_right
    push_cast
    exact le_rfl
  have hGDiff : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (Function.uncurry g) := by
    have hEval : Function.uncurry g =
        fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (Function.uncurry u) p dir := by
      funext p
      cases p
      rfl
    rw [hEval]
    exact hFDiff.clm_apply (g := fun _ => dir) contDiff_const
  have hGFibre (v : EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (fun y => g y v) := by
    change ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (Function.uncurry g ∘ fun y => (y, v))
    exact hGDiff.comp (contDiff_id.prodMk contDiff_const)
  have haSmooth : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) a := by
    have harg : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
        (fun v : EuclideanSpace ℝ (Fin d) => 1 + ‖v‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have hsqrt := harg.sqrt (fun v => by positivity : ∀ v : EuclideanSpace ℝ (Fin d),
      1 + ‖v‖ ^ 2 ≠ (0 : ℝ))
    simp only [a, velocityBracket_eq_sqrt]
    change ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
      (Complex.ofRealCLM ∘ fun v : EuclideanSpace ℝ (Fin d) => Real.sqrt (1 + ‖v‖ ^ 2) ^ L)
    exact Complex.ofRealCLM.contDiff.comp (hsqrt.pow L)
  have haCont : Continuous a := haSmooth.continuous
  have hUCont : Continuous (Function.uncurry U) :=
    (haCont.comp continuous_snd).mul hGDiff.continuous
  have hUFibre (v : EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (fun y => U y v) :=
    contDiff_const.mul (hGFibre v)
  have hVelocity (y : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (u y) v (EuclideanSpace.single i 1) = g y v := by
    have hup := ((hUDiff.differentiable (by exact_mod_cast (Nat.succ_ne_zero N))) (y, v)).hasFDerivAt
    have hPair := hasFDerivAt_prodMk_right (𝕜 := ℝ) y v
    have hfd := (hup.comp v hPair).fderiv
    change (fderiv ℝ (Function.uncurry u ∘ fun z => (y, z)) v) _ = _
    exact congrArg (fun D => D (EuclideanSpace.single i 1)) hfd
  have hUPer (v : EuclideanSpace ℝ (Fin d)) : PeriodicX2pi (fun y => U y v) := by
    intro n y
    change a v * g (y + twoPiShift n) v = a v * g y v
    rw [← hVelocity, ← hVelocity]
    have heq : u (y + twoPiShift n) = u y :=
      funext fun z => hPer z n y
    rw [heq]
  have hOrd0 (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :
      ‖U p.1 p.2‖ ≤ velocityBracket p.2 ^ L * ‖iteratedFDeriv ℝ 1 (Function.uncurry u) p‖ := by
    rw [norm_iteratedFDeriv_one]
    change ‖a p.2 * g p.1 p.2‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (pow_nonneg (velocityBracket_pos p.2).le L)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (velocityBracket_pos p.2).le L)
    exact ((fderiv ℝ (Function.uncurry u) p).le_opNorm dir).trans_eq (by rw [hDir, mul_one])
  have hOrdN (j : Fin d) (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :
      ‖iteratedPositionDeriv j N U p.1 p.2‖ ≤
        velocityBracket p.2 ^ L * ‖iteratedFDeriv ℝ (N + 1) (Function.uncurry u) p‖ := by
    change ‖iteratedPositionDeriv j N (fun y v => a v * g y v) p.1 p.2‖ ≤ _
    rw [iteratedPositionDeriv_const_mul j N hGFibre, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (velocityBracket_pos p.2).le L)]
    refine mul_le_mul_of_nonneg_left ((norm_iteratedPositionDeriv_le j N hGDiff p.1 p.2).trans ?_)
      (pow_nonneg (velocityBracket_pos p.2).le L)
    have h := norm_iteratedFDeriv_clm_apply_const (c := dir) (x := p) (n := N)
      hFDiff.contDiffAt le_rfl
    rw [hDir, one_mul, norm_iteratedFDeriv_fderiv] at h
    exact h
  have hU0 : MemLp (Function.uncurry U) 2 (physProdMeasure d) :=
    hM1.of_le hUCont.aestronglyMeasurable
      (ae_of_all _ fun p => (hOrd0 p).trans (le_abs_self _))
  have hUN (j : Fin d) :
      MemLp (fun p => iteratedPositionDeriv j N U p.1 p.2) 2 (physProdMeasure d) := by
    have hUD : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (Function.uncurry U) :=
      (haSmooth.comp contDiff_snd).mul hGDiff
    exact hMN.of_le (continuous_iteratedPositionDeriv j N hUD).aestronglyMeasurable
      (ae_of_all _ fun p => (hOrdN j p).trans (le_abs_self _))
  have hB0 : (∫ p, ‖U p.1 p.2‖ ^ 2 ∂(physProdMeasure d)) ≤
      (C1 * physHkEllNorm K L u) ^ 2 := by
    change (∫ p, ‖Function.uncurry U p‖ ^ 2 ∂(physProdMeasure d)) ≤ _
    rw [FieldTrace.integral_norm_sq_eq_eLpNorm_sq hU0]
    have hle :=
      eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) hU0.aestronglyMeasurable (ae_of_all _ hOrd0)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono hM1.eLpNorm_ne_top hle).trans hM1bound) 2
  have hBN (j : Fin d) :
      (∫ p, ‖iteratedPositionDeriv j N U p.1 p.2‖ ^ 2 ∂(physProdMeasure d)) ≤
        (CN * physHkEllNorm K L u) ^ 2 := by
    rw [FieldTrace.integral_norm_sq_eq_eLpNorm_sq (hUN j)]
    have hle :=
      eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) (hUN j).aestronglyMeasurable
        (ae_of_all _ (hOrdN j))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono hMN.eLpNorm_ne_top hle).trans hMNbound) 2
  obtain ⟨hV, hLe⟩ := hSlice hUCont hUFibre hUPer
    ((memLp_two_iff_integrable_sq_norm hU0.aestronglyMeasurable).1 hU0)
    (fun j => (memLp_two_iff_integrable_sq_norm (hUN j).aestronglyMeasurable).1 (hUN j)) x
  refine ⟨hV, hLe.trans ?_⟩
  rw [physicalHkEllNorm_eq_physHkEllNorm]
  calc
    _ ≤ Cs * ((C1 * physHkEllNorm K L u) ^ 2 + ∑ j : Fin d, (CN * physHkEllNorm K L u) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hB0 (Finset.sum_le_sum fun j _ => hBN j)) hCs
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Coelestis.Plasma
