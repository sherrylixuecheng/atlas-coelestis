import Coelestis.ContinuumMechanics.RayleighBenardContinuousStabilityAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousRealityAssembly
import Coelestis.ContinuumMechanics.RayleighBenardCriticalWindow

/-!
# FL-20 · Real supercritical wavepacket in the Cartesian layer

A symmetric band of growing fundamental modes gives compatible real
velocity and temperature data on the infinite-horizontal doubled layer.
The actual Fourier Boussinesq flow attains these data, includes pressure,
and preserves a strict exponential lower bound on the physical
temperature norm. The proof uses the positive vertical sector.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator lp Topology ComplexConjugate

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "μ" => (volume : Measure X)
local notation "Ω" => RayleighContinuousFrequency
local notation "ν" => rayleighContinuousSpectralMeasure
local notation "Layer" => RayleighContinuousLayer

open private layerSignedMode layer_signed_equation from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
open private rayleighContinuousA_pos rayleighContinuousA_continuous rayleighContinuousS_continuous from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier
open private rayleigh_continuous_growth_rate_continuous rayleigh_continuous_growing_vector_continuous
  rayleigh_continuous_critical_growth_positive rayleigh_continuous_multiplier_on_growing_vector from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousStabilityAssembly
open private rayleighPositiveProjection rayleighPositiveProjection_apply from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly

private noncomputable def onsetAngular (q : Ω) : Ω := ((2 * Real.pi) • q.1, q.2)

private theorem onsetAngular_continuous : Continuous onsetAngular :=
  (((continuous_const : Continuous (fun _ : Ω => (2 * Real.pi : ℝ))).smul continuous_fst).prodMk
    continuous_snd)

private theorem onsetAngular_neg (η : X) (n : ℕ) :
    onsetAngular (-η, n) = (-(onsetAngular (η, n)).1, n) := by
  simp [onsetAngular, smul_neg]

private theorem onset_growth_even (Pr Ra : ℝ) (η : X) (n : ℕ) :
    rayleighContinuousGrowthRate Pr Ra (onsetAngular (-η, n)) =
      rayleighContinuousGrowthRate Pr Ra (onsetAngular (η, n)) := by
  rw [onsetAngular_neg]
  simp only [rayleighContinuousGrowthRate, rayleighContinuousA, rayleighContinuousS, norm_neg, onsetAngular]

private theorem onset_vector_even (Pr Ra : ℝ) (η : X) (n : ℕ) :
    rayleighContinuousGrowingVector Pr Ra (onsetAngular (-η, n)) =
      rayleighContinuousGrowingVector Pr Ra (onsetAngular (η, n)) := by
  unfold rayleighContinuousGrowingVector
  rw [onset_growth_even Pr Ra η n, onsetAngular_neg]
  simp only [rayleighContinuousA, rayleighContinuousS, norm_neg, onsetAngular]

private theorem onset_spectral_packet (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧ μ B ≠ ∞ ∧
      (∀ η, η ∈ B ↔ -η ∈ B) ∧
      (∀ η ∈ B, η ≠ 0 ∧ δ < rayleighContinuousGrowthRate Pr Ra (onsetAngular (η, 0))) ∧
      MemLp ((B ×ˢ ({0} : Set ℕ)).indicator (fun q =>
        rayleighContinuousGrowingVector Pr Ra (onsetAngular q))) 2 ν := by
  let ξ₀ : X := PiLp.single 2 0 (Real.pi / Real.sqrt 2)
  let η₀ : X := (2 * Real.pi)⁻¹ • ξ₀
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity [Real.pi_pos])
  have hηξ : onsetAngular (η₀, 0) = (ξ₀, 0) := by
    change ((2 * Real.pi : ℝ) • ((2 * Real.pi)⁻¹ • ξ₀), (0 : ℕ)) = _
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hξ₀ : ξ₀ ≠ 0 := by
    have hn : ‖ξ₀‖ = |Real.pi / Real.sqrt 2| := by rw [show ξ₀ = PiLp.single 2 0 _ from rfl,
      PiLp.norm_single, Real.norm_eq_abs]
    have hpos : 0 < Real.pi / Real.sqrt 2 := by positivity [Real.pi_pos]
    exact norm_pos_iff.mp (by rw [hn, abs_of_pos hpos]; exact hpos)
  have hη₀ : η₀ ≠ 0 := smul_ne_zero (inv_ne_zero hp) hξ₀
  let rate := fun η : X => rayleighContinuousGrowthRate Pr Ra (onsetAngular (η, 0))
  let Z := fun η : X => rayleighContinuousGrowingVector Pr Ra (onsetAngular (η, 0))
  let δ := rate η₀ / 2
  let C := ‖Z η₀‖ + 1
  have hRate : 0 < rate η₀ := by
    dsimp only [rate]
    rw [hηξ]
    exact rayleigh_continuous_critical_growth_positive Pr Ra hPr hRa
  have hδ : 0 < δ := half_pos hRate
  have hEmbed : Continuous (fun η : X => onsetAngular (η, 0)) :=
    onsetAngular_continuous.comp (continuous_id.prodMk continuous_const)
  have hRateCont : Continuous rate := (rayleigh_continuous_growth_rate_continuous Pr Ra).comp hEmbed
  have hZCont : Continuous Z := (rayleigh_continuous_growing_vector_continuous Pr Ra).comp hEmbed
  have hN : ∀ᶠ η in 𝓝 η₀, δ < rate η ∧ ‖Z η‖ < C ∧ η ≠ 0 := by
    have h₁ : ∀ᶠ η in 𝓝 η₀, δ < rate η :=
      hRateCont.continuousAt.eventually (lt_mem_nhds (half_lt_self hRate))
    have h₂ : ∀ᶠ η in 𝓝 η₀, ‖Z η‖ < C :=
      hZCont.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖Z η₀‖))
    have h₃ : ∀ᶠ η in 𝓝 η₀, η ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds hη₀
    exact h₁.and (h₂.and h₃)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.1 hN
  let D := Metric.ball η₀ r
  let D' := Neg.neg ⁻¹' D
  let B := D ∪ D'
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD' : MeasurableSet D' := hD.preimage measurable_neg
  have hB : MeasurableSet B := hD.union hD'
  have hEven (η : X) : η ∈ B ↔ -η ∈ B := by
    change η ∈ D ∨ -η ∈ D ↔ -η ∈ D ∨ -(-η) ∈ D
    rw [neg_neg, or_comm]
  have hVol : 0 < μ B := (Metric.measure_ball_pos μ η₀ hr).trans_le (measure_mono Set.subset_union_left)
  have hFin : μ B ≠ ∞ := by
    have hDfin : μ D < ∞ := measure_ball_lt_top
    have hD'fin : μ D' = μ D := (Measure.measurePreserving_neg μ).measure_preimage hD.nullMeasurableSet
    exact (measure_union_le D D').trans_lt (by rw [hD'fin]; exact ENNReal.add_lt_top.2 ⟨hDfin,hDfin⟩) |>.ne
  have hBounds (η : X) (hη : η ∈ B) : δ < rate η ∧ ‖Z η‖ < C ∧ η ≠ 0 := by
    rcases hη with h | h
    · exact hBall h
    · obtain ⟨hg,hz,hn⟩ := hBall h
      change δ < rate (-η) at hg
      change ‖Z (-η)‖ < C at hz
      rw [show rate (-η) = rate η from onset_growth_even Pr Ra η 0] at hg
      rw [show Z (-η) = Z η from onset_vector_even Pr Ra η 0] at hz
      exact ⟨hg,hz,neg_ne_zero.mp hn⟩
  refine ⟨δ, hδ, B, hB, hVol, hFin, hEven, fun η hη => ⟨(hBounds η hη).2.2,(hBounds η hη).1⟩, ?_⟩
  let S := B ×ˢ ({0} : Set ℕ)
  have hS : MeasurableSet S := hB.prod (measurableSet_singleton 0)
  have hSfin : ν S ≠ ∞ := by
    change (μ).prod Measure.count (B ×ˢ ({0} : Set ℕ)) ≠ ∞
    rw [Measure.prod_prod, Measure.count_singleton, mul_one]
    exact hFin
  refine (memLp_indicator_const 2 hS.nullMeasurableSet C (Or.inr hSfin)).mono
    (((rayleigh_continuous_growing_vector_continuous Pr Ra).comp onsetAngular_continuous).measurable.indicator hS).aestronglyMeasurable
      (.of_forall fun q => ?_)
  by_cases hq : q ∈ S
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (by dsimp [C]; positivity)]
    have h0 : q.2 = 0 := hq.2
    have h := (hBounds q.1 hq.1).2.1.le
    change ‖rayleighContinuousGrowingVector Pr Ra (onsetAngular (q.1,0))‖ ≤ C at h
    rwa [show (q.1, (0 : ℕ)) = q from Prod.ext rfl h0.symm] at h
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, norm_zero, norm_zero]

private theorem onset_pack_lift (f : Ω → RayleighContinuousFibre) (hf : MemLp f 2 ν) :
    let H := Lp (α := X) (ℓ²(ℕ, ℂ)) 2
    let F := Lp.fourierTransformₗᵢ X (ℓ²(ℕ, ℂ))
    ∃ u₀ : Fin 3 → H, ∀ᵐ η ∂μ, ∀ n : ℕ,
      rayleighPositivePack (fun k => F (u₀ k) η n) = f (η, n) := by
  let F := Lp.fourierTransformₗᵢ X (ℓ²(ℕ, ℂ))
  obtain ⟨B,hB⟩ := rayleigh_continuous_sequence_product_plancherel
  let P (i : Fin 3) := rayleighPositiveProjection i
  let g (i : Fin 3) := (P i).compLpL 2 ν (hf.toLp f)
  let u₀ (i : Fin 3) := F.symm (B.symm (g i))
  have hPoint (i : Fin 3) : ∀ᵐ q ∂ν, F (u₀ i) q.1 q.2 = rayleighPositiveUnpack (f q) i := by
    have hEq : B (F (u₀ i)) = g i := by simp [u₀]
    filter_upwards [hB (F (u₀ i)), (P i).coeFn_compLpL (hf.toLp f), hf.coeFn_toLp] with q h₀ h₁ h₂
    rw [← h₀, hEq]
    exact h₁.trans (by rw [h₂]; exact rayleighPositiveProjection_apply i (f q))
  refine ⟨u₀, ?_⟩
  have hAll : ∀ᵐ q ∂ν, rayleighPositivePack (fun i => F (u₀ i) q.1 q.2) = f q := by
    filter_upwards [ae_all_iff.2 hPoint] with q hq
    rw [show (fun i => F (u₀ i) q.1 q.2) = rayleighPositiveUnpack (f q) from funext hq]
    rcases f q with ⟨u,w⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  exact (Measure.ae_ae_of_ae_prod hAll).mono fun η hη => Measure.ae_count_iff.1 hη

private noncomputable def onsetLayerModes (Pr Ra : ℝ) (f : Ω → RayleighContinuousFibre)
    (η : X) : ℤ → ℝ → Fin 5 → ℂ
  | .ofNat 0 => fun _ _ => 0
  | .ofNat (n+1) => layerSignedMode Pr Ra η n false (f (η,n))
  | .negSucc n => layerSignedMode Pr Ra η n true (f (η,n))

private theorem onset_modes_equation (Pr Ra : ℝ) (f : Ω → RayleighContinuousFibre)
    (η : X) (hη : η ≠ 0) (j : ℤ) (t : ℝ) :
    let ξ : X := (2 * Real.pi) • η
    RayleighLayerModeAt (ξ 0) (ξ 1) ((j : ℝ) * Real.pi) Pr Ra t (onsetLayerModes Pr Ra f η j) := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => simp [onsetLayerModes, RayleighLayerModeAt, hasDerivAt_const]
    | succ n =>
      have hj : (((Int.ofNat (n + 1) : ℤ) : ℝ) * Real.pi) = ((n : ℝ) + 1) * Real.pi := by
        change ((((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi) = _
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      rw [hj]
      exact layer_signed_equation Pr Ra t η hη n false (f (η,n))
  | negSucc n =>
    have hj : (((Int.negSucc n : ℤ) : ℝ) * Real.pi) = -(((n : ℝ) + 1) * Real.pi) := by
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul]
    rw [hj]
    exact layer_signed_equation Pr Ra t η hη n true (f (η,n))

private theorem onset_layer_of_packet (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (f : Ω → RayleighContinuousFibre) (hf : MemLp f 2 ν) :
    ∃ v : ℝ≥0 → Fin 5 → Layer, RayleighContinuousFourierEvolution Pr Ra v (onsetLayerModes Pr Ra f) := by
  obtain ⟨u₀, hu₀⟩ := onset_pack_lift f hf
  obtain ⟨v, hv, hSpec⟩ := rayleigh_continuous_positive_layer Pr Ra hPr u₀
  let F := onsetLayerModes Pr Ra f
  refine ⟨v, hv, fun t => ?_, ?_⟩
  · filter_upwards [hSpec t, hu₀] with η hη hInit
    intro j i
    have h := hη i
    change rayleighLayerCoefficient (v t i) η j = F η j t i
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact h.1
      | succ n =>
        have hs := (h.2 n).1
        dsimp only at hs
        rw [hInit n] at hs
        exact hs
    | negSucc n =>
      have hs := (h.2 n).2
      dsimp only at hs
      rw [hInit n] at hs
      exact hs
  · have hAxis : ∀ᵐ η ∂μ, η ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hAxis] with η hη
    dsimp only
    intro j
    have hMode := onset_modes_equation Pr Ra f η hη j
    refine ⟨?_, fun t _ => hMode t⟩
    intro i
    apply Continuous.continuousOn
    apply continuous_iff_continuousAt.2
    intro t
    have hm := (hMode t).2
    fin_cases i
    · exact hm.1.continuousAt
    · exact hm.2.1.continuousAt
    · exact hm.2.2.1.continuousAt
    · exact hm.2.2.2.1.continuousAt


private noncomputable def onsetPacket (Pr Ra : ℝ) (B : Set X) (q : Ω) : RayleighContinuousFibre :=
  (B ×ˢ ({0} : Set ℕ)).indicator (fun q =>
    rayleighContinuousGrowingVector Pr Ra (onsetAngular q)) q

private theorem onset_signed_zero (Pr Ra : ℝ) (η : X) (n : ℕ) (neg : Bool) (t : ℝ) (i : Fin 5) :
    layerSignedMode Pr Ra η n neg 0 t i = 0 := by
  have h : rayleighContinuousMultiplier Pr Ra t (onsetAngular (η,n)) 0 = 0 := by
    simp [rayleighContinuousMultiplier]
  unfold layerSignedMode
  change _ * (∑ j : Fin 3, _ * rayleighPositiveUnpack
    (rayleighContinuousMultiplier Pr Ra t (onsetAngular (η,n)) 0) j) = _
  rw [h]
  fin_cases i <;> simp [rayleighPositiveUnpack, Fin.sum_univ_three]

private theorem onset_signed_growing_mode (Pr Ra : ℝ) (hPr : 0 < Pr) (hRa : 0 ≤ Ra)
    (η : X) (n : ℕ) (neg : Bool) (t : ℝ) (i : Fin 5) :
    let q := onsetAngular (η,n)
    let f := rayleighContinuousGrowingVector Pr Ra q
    layerSignedMode Pr Ra η n neg f t i =
      Real.exp (rayleighContinuousGrowthRate Pr Ra q * t) • layerSignedMode Pr Ra η n neg f 0 i := by
  let q := onsetAngular (η,n)
  let f := rayleighContinuousGrowingVector Pr Ra q
  let e := Real.exp (rayleighContinuousGrowthRate Pr Ra q * t)
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let phase : ℂ := if i = 2 ∨ i = 3 then (if neg then Complex.I else -Complex.I) * ρ else ρ
  change phase * (∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η,n) i j *
    rayleighPositiveUnpack (rayleighContinuousMultiplier Pr Ra t q f) j) =
      e • (phase * (∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η,n) i j *
        rayleighPositiveUnpack (rayleighContinuousMultiplier Pr Ra 0 q f) j))
  rw [rayleigh_continuous_multiplier_on_growing_vector Pr Ra t hPr hRa, rayleigh_continuous_multiplier_zero]
  simp [rayleighPositiveUnpack, Fin.sum_univ_three, Complex.real_smul, e]
  ring

private noncomputable def onsetGrowthFactor (Pr Ra : ℝ) (B : Set X) (η : X) (t : ℝ) : ℝ := by
  classical
  exact if η ∈ B then Real.exp (rayleighContinuousGrowthRate Pr Ra (onsetAngular (η,0)) * t) else 1

private theorem onset_packet_factor (Pr Ra : ℝ) (hPr : 0 < Pr) (hRa : 0 ≤ Ra) (B : Set X)
    (η : X) (j : ℤ) (t : ℝ) (i : Fin 5) :
    let e := onsetGrowthFactor Pr Ra B η t
    onsetLayerModes Pr Ra (onsetPacket Pr Ra B) η j t i =
      e • onsetLayerModes Pr Ra (onsetPacket Pr Ra B) η j 0 i := by
  let e := onsetGrowthFactor Pr Ra B η t
  have h (n : ℕ) (neg : Bool) :
      layerSignedMode Pr Ra η n neg (onsetPacket Pr Ra B (η,n)) t i =
        e • layerSignedMode Pr Ra η n neg (onsetPacket Pr Ra B (η,n)) 0 i := by
    by_cases hq : (η,n) ∈ B ×ˢ ({0} : Set ℕ)
    · have hn : n = 0 := hq.2
      subst n
      have hη : η ∈ B := hq.1
      simp only [onsetPacket, Set.indicator_of_mem hq, e, onsetGrowthFactor, ite_eq_left hη]
      exact onset_signed_growing_mode Pr Ra hPr hRa η 0 neg t i
    · simp only [onsetPacket, Set.indicator_of_notMem hq, onset_signed_zero, smul_zero]
  cases j with
  | ofNat n =>
    cases n with
    | zero => exact (smul_zero e).symm
    | succ n => exact h n false
  | negSucc n => exact h n true

private theorem onset_packet_init_conj (Pr Ra : ℝ) (B : Set X) (hB : ∀ η, η ∈ B ↔ -η ∈ B)
    (η : X) (n : ℕ) (neg : Bool) (i : Fin 5) :
    layerSignedMode Pr Ra η n neg (onsetPacket Pr Ra B (η,n)) 0 i =
      conj (layerSignedMode Pr Ra (-η) n (!neg) (onsetPacket Pr Ra B (-η,n)) 0 i) := by
  have hMem : (η,n) ∈ B ×ˢ ({0} : Set ℕ) ↔ (-η,n) ∈ B ×ˢ ({0} : Set ℕ) :=
    and_congr (hB η) Iff.rfl
  by_cases hq : (η,n) ∈ B ×ˢ ({0} : Set ℕ)
  · simp only [onsetPacket, Set.indicator_of_mem hq, Set.indicator_of_mem (hMem.mp hq)]
    rw [onset_vector_even Pr Ra η n]
    cases neg <;> fin_cases i <;>
      simp [layerSignedMode, rayleigh_continuous_multiplier_zero, rayleighContinuousPlateSymbols,
        rayleighPositiveUnpack, rayleighContinuousGrowingVector, rayleighLongitudinalPolarization,
        rayleighContinuousA, onsetAngular, PiLp.smul_apply, PiLp.neg_apply, Fin.sum_univ_three,
        smul_neg, neg_div, mul_neg, neg_mul, map_mul, map_ofNat]
  · simp [onsetPacket, Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hMem.mpr hq), onset_signed_zero]

private theorem onset_packet_init_parity (Pr Ra : ℝ) (f : Ω → RayleighContinuousFibre)
    (η : X) (j : ℤ) (i : Fin 5) :
    onsetLayerModes Pr Ra f η (-j) 0 i =
      if i = 2 ∨ i = 3 then -onsetLayerModes Pr Ra f η j 0 i else onsetLayerModes Pr Ra f η j 0 i := by
  have h (n : ℕ) :
      layerSignedMode Pr Ra η n true (f (η,n)) 0 i =
        if i = 2 ∨ i = 3 then -layerSignedMode Pr Ra η n false (f (η,n)) 0 i
        else layerSignedMode Pr Ra η n false (f (η,n)) 0 i := by
    by_cases hi : i = 2 ∨ i = 3 <;> simp [layerSignedMode, hi, neg_mul]
  cases j with
  | ofNat n =>
    cases n with
    | zero => simp [onsetLayerModes]
    | succ n =>
      change layerSignedMode Pr Ra η n true (f (η,n)) 0 i = _
      exact h n
  | negSucc n =>
    let a := layerSignedMode Pr Ra η n true (f (η,n)) 0 i
    let b := layerSignedMode Pr Ra η n false (f (η,n)) 0 i
    change b = if i = 2 ∨ i = 3 then -a else a
    by_cases hi : i = 2 ∨ i = 3
    · rw [ite_eq_left hi]
      have hh : a = -b := by simpa only [ite_eq_left hi] using h n
      rw [hh, neg_neg]
    · rw [ite_eq_right hi]
      exact (show a = b from by simpa only [ite_eq_right hi] using h n).symm

private theorem onset_packet_thermal_ne_zero (Pr Ra : ℝ) (B : Set X)
    (v : ℝ≥0 → Fin 5 → Layer)
    (hv : RayleighContinuousFourierEvolution Pr Ra v (onsetLayerModes Pr Ra (onsetPacket Pr Ra B)))
    (hB : 0 < μ B) (h₀ : ∀ η ∈ B, η ≠ 0) : v 0 3 ≠ 0 := by
  intro hz
  let V := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let H := Lp.fourierTransformₗᵢ X V
  have hZero : ∀ᵐ η ∂μ, rayleighLayerCoefficient (v 0 3) η 1 = 0 := by
    rw [hz]
    change ∀ᵐ η ∂μ, (AddCircle.fourierBasis (T := (2 : ℝ))).repr (H (0 : Layer) η) 1 = 0
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero V 2 μ] with η hη
    change (0 : Layer) η = 0 at hη
    simp
  have hAe : ∀ᵐ η ∂μ, η ∉ B := by
    filter_upwards [hv.2.1 0, hZero] with η hη hZ hMem
    have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity [Real.pi_pos])
    have hξ : (onsetAngular (η,0)).1 ≠ 0 := smul_ne_zero hp (h₀ η hMem)
    have hs : 0 < rayleighContinuousS (onsetAngular (η,0)) :=
      div_pos (norm_pos_iff.mpr hξ) (Real.sqrt_pos.mpr (rayleighContinuousA_pos _))
    have h := (hη 1 3).symm.trans hZ
    change layerSignedMode Pr Ra η 0 false (onsetPacket Pr Ra B (η,0)) 0 3 = 0 at h
    have hm : (η, (0 : ℕ)) ∈ B ×ˢ ({0} : Set ℕ) := ⟨hMem, rfl⟩
    have hProd : (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (rayleighContinuousS (onsetAngular (η,0)) : ℂ) = 0 := by
      simpa [layerSignedMode, rayleighContinuousPlateSymbols, Fin.sum_univ_three, rayleighPositiveUnpack,
        rayleigh_continuous_multiplier_zero, onsetPacket, Set.indicator_of_mem hm, rayleighContinuousGrowingVector]
        using h
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))))
      (Complex.ofReal_ne_zero.mpr hs.ne')) hProd
  exact hB.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAe)

private theorem onset_packet_temperature_growth (Pr Ra δ : ℝ) (hPr : 0 < Pr) (hRa : 0 ≤ Ra) (B : Set X)
    (hBound : ∀ η ∈ B, δ ≤ rayleighContinuousGrowthRate Pr Ra (onsetAngular (η,0)))
    (v : ℝ≥0 → Fin 5 → Layer)
    (hv : RayleighContinuousFourierEvolution Pr Ra v (onsetLayerModes Pr Ra (onsetPacket Pr Ra B)))
    (t : ℝ≥0) : Real.exp (δ * (t : ℝ)) * ‖v 0 3‖ ≤ ‖v t 3‖ := by
  let V := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let H := Lp.fourierTransformₗᵢ X V
  let b := AddCircle.fourierBasis (T := (2 : ℝ))
  let e₀ := Real.exp (δ * (t : ℝ))
  have hIneq : ∀ᵐ η ∂μ, ‖(e₀ • H (v 0 3)) η‖ ≤ ‖H (v t 3) η‖ := by
    filter_upwards [hv.2.1 t, hv.2.1 0, Lp.coeFn_smul e₀ (H (v 0 3))] with η ht h₀ hS
    let e := onsetGrowthFactor Pr Ra B η (t : ℝ)
    have hEq : H (v t 3) η = e • H (v 0 3) η := by
      apply b.repr.injective
      have hScale : b.repr (e • H (v 0 3) η) = e • b.repr (H (v 0 3) η) := by
        exact b.repr.toLinearEquiv.toLinearMap.map_smul_of_tower e _
      rw [hScale]
      ext j
      have hFactor := onset_packet_factor Pr Ra hPr hRa B η j (t : ℝ) 3
      change rayleighLayerCoefficient (v t 3) η j = e • rayleighLayerCoefficient (v 0 3) η j
      rw [ht j 3, h₀ j 3]
      exact hFactor
    rw [hS, Pi.smul_apply, hEq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hMem : η ∈ B
    · simp only [e, onsetGrowthFactor, ite_eq_left hMem, e₀, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hBound η hMem) t.coe_nonneg)) (norm_nonneg _)
    · have hzero : H (v 0 3) η = 0 := by
        apply b.repr.injective
        ext j
        change rayleighLayerCoefficient (v 0 3) η j = _
        rw [h₀ j 3, map_zero]
        have h (n : ℕ) : (η,n) ∉ B ×ˢ ({0} : Set ℕ) := fun hh => hMem hh.1
        cases j with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ n => simp [onsetLayerModes, onsetPacket, Set.indicator_of_notMem (h n), onset_signed_zero]
        | negSucc n => simp [onsetLayerModes, onsetPacket, Set.indicator_of_notMem (h n), onset_signed_zero]
      simp [hzero]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), e₀, LinearIsometryEquiv.norm_map]
    using (Lp.norm_le_norm_of_ae_le hIneq)

/-- Above onset, the actual Cartesian Fourier Boussinesq evolution on the
continuous-horizontal doubled layer attains real compatible initial data
and has a nonzero temperature component with a uniform exponential lower
bound. All five reconstructed physical components are real almost everywhere. -/
theorem rayleigh_continuous_real_supercritical_onset (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ δ > 0, ∃ (v₀ : Fin 4 → Layer) (v : ℝ≥0 → Fin 5 → Layer)
      (F : X → ℤ → ℝ → Fin 5 → ℂ),
      RayleighCompatibleLayerData v₀ ∧ RayleighContinuousFourierEvolution Pr Ra v F ∧
      (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧
      (∀ t : ℝ≥0, ∀ i : Fin 5, ∀ᵐ x ∂μ, ∀ᵐ z ∂(haarAddCircle (T := (2 : ℝ))), (v t i x z).im = 0) ∧
      v₀ 3 ≠ 0 ∧ ∀ t : ℝ≥0, Real.exp (δ * (t : ℝ)) * ‖v₀ 3‖ ≤ ‖v t 3‖ := by
  obtain ⟨δ,hδ,B,hB,hPos,hFin,hEven,hBand,hMem⟩ := onset_spectral_packet Pr Ra hPr hRa
  let f := onsetPacket Pr Ra B
  let F := onsetLayerModes Pr Ra f
  obtain ⟨v,hv⟩ := onset_layer_of_packet Pr Ra hPr.le f hMem
  let v₀ (i : Fin 4) := v 0 i.castSucc
  have hRa₀ : 0 ≤ Ra := le_of_lt ((by positivity [Real.pi_pos] : 0 < 27 * Real.pi ^ 4 / 4).trans hRa)
  have hReality (i : Fin 5) : ∀ᵐ x ∂μ, ∀ᵐ z ∂(haarAddCircle (T := (2 : ℝ))), (v 0 i x z).im = 0 := by
    apply (rayleigh_continuous_layer_real_iff (v 0 i)).2
    have hNeg := (Measure.measurePreserving_neg μ).quasiMeasurePreserving
    filter_upwards [hv.2.1 0, hNeg.ae (hv.2.1 0)] with η hη hη'
    intro j
    change rayleighLayerCoefficient (v 0 i) η j = conj (rayleighLayerCoefficient (v 0 i) (-η) (-j))
    rw [hη j i, hη' (-j) i]
    cases j with
    | ofNat n =>
      cases n with
      | zero => simp [onsetLayerModes]
      | succ n => exact onset_packet_init_conj Pr Ra B hEven η n false i
    | negSucc n => exact onset_packet_init_conj Pr Ra B hEven η n true i
  refine ⟨δ,hδ,v₀,v,F,?_,hv,fun _ => rfl,?_,?_,?_⟩
  · have hAxis : ∀ᵐ η ∂μ, η ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hv.2.1 0, hAxis] with η hη hNe
    dsimp only
    intro j
    refine ⟨fun i => ?_,?_⟩
    · have hi : i.castSucc = 2 ∨ i.castSucc = 3 ↔ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      change rayleighLayerCoefficient (v 0 i.castSucc) η (-j) = _
      rw [hη (-j) i.castSucc]
      have hEq : rayleighLayerCoefficient (v₀ i) η j = F η j 0 i.castSucc := hη j i.castSucc
      rw [hEq]
      simpa only [hi, NNReal.coe_zero, F] using onset_packet_init_parity Pr Ra f η j i.castSucc
    · let ξ : X := (2 * Real.pi) • η
      have hInitialDiv := onset_modes_equation Pr Ra f η hNe j 0
      have h₀ : rayleighLayerCoefficient (v₀ 0) η j = F η j 0 0 := hη j 0
      have h₁ : rayleighLayerCoefficient (v₀ 1) η j = F η j 0 1 := hη j 1
      have h₂ : rayleighLayerCoefficient (v₀ 2) η j = F η j 0 2 := hη j 2
      change ((ξ 0 : ℝ) : ℂ) * rayleighLayerCoefficient (v₀ 0) η j +
        ((ξ 1 : ℝ) : ℂ) * rayleighLayerCoefficient (v₀ 1) η j +
        (((j : ℝ) * Real.pi : ℝ) : ℂ) * rayleighLayerCoefficient (v₀ 2) η j = 0
      rw [h₀,h₁,h₂]
      exact hInitialDiv.1
  · intro t i
    by_cases ht : t = 0
    · simpa only [ht] using hReality i
    · exact rayleigh_continuous_fourier_evolution_real Pr Ra v F hv (fun i => hReality i.castSucc)
        t (pos_iff_ne_zero.mpr ht) i
  · exact onset_packet_thermal_ne_zero Pr Ra B v hv hPos (fun η h => (hBand η h).1)
  · exact fun t => onset_packet_temperature_growth Pr Ra δ hPr hRa₀ B
      (fun η h => (hBand η h).2.le) v hv t

private theorem onset_critical_mode_kernel (Pr : ℝ) (hPr : 0 < Pr)
    (q : RayleighContinuousFrequency) (hq : q.1 ≠ 0)
    (hBand : ‖q.1‖ ≠ Real.pi / Real.sqrt 2)
    (u : Fin 2 → ℂ)
    (hKernel : (rayleighContinuousGenerator Pr (27 * Real.pi ^ 4 / 4) q).mulVec u = 0) :
    u = 0 := by
  let k := ‖q.1‖
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  let R := 27 * Real.pi ^ 4 / 4
  have ha : 0 < a := rayleighContinuousA_pos q
  have hk : 0 < k := norm_pos_iff.mpr hq
  have h₀ : (↑(-(Pr * a)) : ℂ) * u 0 + (↑(Pr * R * s) : ℂ) * u 1 = 0 := by
    have h := congrFun hKernel 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have h₁ : (↑s : ℂ) * u 0 + (↑(-a) : ℂ) * u 1 = 0 := by
    have h := congrFun hKernel 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have hT : u 1 = 0 := by
    by_contra hNe
    have hDet : ((Pr * (R * s ^ 2 - a ^ 2) : ℝ) : ℂ) * u 1 = 0 := by
      push_cast at h₀ h₁ ⊢
      linear_combination (s : ℂ) * h₀ + ((Pr : ℂ) * (a : ℂ)) * h₁
    have hReal : Pr * (R * s ^ 2 - a ^ 2) = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hDet).resolve_right hNe)
    have he : R * s ^ 2 = a ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hReal).resolve_left hPr.ne')
    have hs : s ^ 2 = k ^ 2 / a := by
      change (k / Real.sqrt a) ^ 2 = _
      rw [div_pow, Real.sq_sqrt ha.le]
    rw [hs, ← mul_div_assoc, div_eq_iff ha.ne'] at he
    have hExact : a ^ 3 / k ^ 2 = R := by
      apply (div_eq_iff (sq_pos_of_pos hk).ne').mpr
      nlinarith only [he]
    let n := q.2 + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hA : k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 = a :=
      by simp [n, a, k, rayleighContinuousA]
    have hcrit := (rayleigh_benard_neutral_critical_iff k n hk hn).mp (by rwa [hA])
    exact hBand hcrit.2
  have hA : u 0 = 0 := by
    rw [hT, mul_zero, add_zero] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left
      (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hPr.ne' ha.ne')))
  funext i
  fin_cases i
  · exact hA
  · exact hT

/-- At the continuous free–free threshold there is no nonzero square-integrable
neutral eigenvector of the longitudinal-temperature generator. In the angular
spectral convention, the only possible support lies on a horizontal circle
of Lebesgue measure zero. -/
theorem rayleigh_continuous_critical_active_kernel_trivial (Pr : ℝ) (hPr : 0 < Pr)
    (u : Lp (Fin 2 → ℂ) 2 rayleighContinuousSpectralMeasure)
    (hKernel : ∀ᵐ q ∂rayleighContinuousSpectralMeasure,
      (rayleighContinuousGenerator Pr (27 * Real.pi ^ 4 / 4) q).mulVec (u q) = 0) :
    u = 0 := by
  have hAxis : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
  have hOff : ∀ᵐ ξ ∂μ, ‖ξ‖ ≠ Real.pi / Real.sqrt 2 := by
    apply ae_iff.mpr
    simpa only [not_not, Metric.sphere, dist_zero_right] using
      (Measure.addHaar_sphere μ (0 : RayleighHorizontalFrequency) (Real.pi / Real.sqrt 2))
  have hFreq : ∀ᵐ q ∂rayleighContinuousSpectralMeasure, q.1 ≠ 0 ∧ ‖q.1‖ ≠ Real.pi / Real.sqrt 2 :=
    Measure.quasiMeasurePreserving_fst.ae (hAxis.and hOff)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hFreq, hKernel] with q hq hK
  exact onset_critical_mode_kernel Pr hPr q hq.1 hq.2 (u q) hK

end Coelestis.ContinuumMechanics
