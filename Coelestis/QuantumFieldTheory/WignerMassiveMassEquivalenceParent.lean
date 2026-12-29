import Coelestis.QuantumFieldTheory.WignerMassiveSpinParent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# QF-02 · The positive mass is an invariant of unitary equivalence

The distribution of four-momentum of an L² state is the pushforward of its
squared-norm density on the physical shell. The translation coefficients
are its characteristic function. Distinct positive masses support the
distributions on disjoint mass shells, so a unitary translation intertwiner
between nonzero massive Wigner representations forces equal masses.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory MatrixGroups Lorentz Lorentz.Vector Set
open scoped ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "V4" => EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)

/-- The Euclidean Fourier coordinate of a physical four-momentum. -/
noncomputable def wignerMassiveFourChart (m : ℝ) (p : V3) : V4 :=
  Vector.equivEuclid 3 (wignerMassiveMomentum m p)

/-- A translation parameter whose Minkowski pairing is the specified
Euclidean Fourier frequency. -/
def wignerFourierTranslation (t : V4) : A :=
  ⟨Sum.elim (fun i => t (Sum.inl i)) (fun i => -t (Sum.inr i))⟩

/-- The four-momentum law of a state, normalized when the state has unit norm. -/
noncomputable def wignerMassiveMomentumLaw {V : Type*} [NormedAddCommGroup V]
    (m : ℝ) (f : Lp V 2 (wignerMassiveMeasure m)) : Measure V4 :=
  ((wignerMassiveMeasure m).withDensity (fun p => ENNReal.ofReal (‖f p‖ ^ 2))).map
    (wignerMassiveFourChart m)

/-- The mass-squared level set in the ambient real four-momentum space. -/
def wignerMassLevel (m : ℝ) : Set V4 :=
  {q | q (Sum.inl 0) ^ 2 - ∑ i : Fin 3, q (Sum.inr i) ^ 2 = m ^ 2}

private theorem massiveFourChart_continuous (m : ℝ) :
    Continuous (wignerMassiveFourChart m) := by
  have hEnergy : Continuous (wignerMassiveEnergy m) := by
    unfold wignerMassiveEnergy
    fun_prop
  have hMomentum : Continuous (wignerMassiveMomentum m) := by
    apply Vector.continuous_of_apply
    rintro (i | i)
    · exact hEnergy
    · fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _
  exact (Vector.euclidCLE 3).continuous.comp hMomentum

private theorem massiveFourierPairing (m : ℝ) (p : V3) (t : V4) :
    wignerMassivePhasePairing m (wignerFourierTranslation t) p =
      ⟪wignerMassiveFourChart m p, t⟫_ℝ := by
  rw [wignerMassivePhasePairing, minkowskiProduct_toCoord, PiLp.inner_apply, Fintype.sum_sum_type]
  simp [wignerFourierTranslation, wignerMassiveFourChart, RCLike.inner_apply,
    Fin.sum_univ_three]
  ring

private theorem massiveDensity_integrable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℝ) (f : Lp V 2 (wignerMassiveMeasure m)) :
    Integrable (fun p => ‖f p‖ ^ 2) (wignerMassiveMeasure m) := by
  have hF := (L2.integrable_inner (𝕜 := ℂ) f f).re
  exact hF.congr (ae_of_all _ fun p => inner_self_eq_norm_sq (𝕜 := ℂ) (f p))

private theorem massiveMassLevel_measurable (m : ℝ) : MeasurableSet (wignerMassLevel m) := by
  unfold wignerMassLevel
  exact isClosed_eq (by fun_prop) continuous_const |>.measurableSet

private theorem massiveFourChart_level {m : ℝ} (hm : 0 < m) (p : V3) :
    wignerMassiveFourChart m p ∈ wignerMassLevel m := by
  have h := ((wigner_massive_shell_equivariance hm).1 p).2
  rw [minkowskiProduct_toCoord] at h
  simpa [wignerMassiveFourChart, wignerMassLevel, pow_two] using h

/-- The four-momentum law has total mass equal to the squared L² norm. -/
theorem wigner_massive_momentum_law_total {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℝ) (f : Lp V 2 (wignerMassiveMeasure m)) :
    wignerMassiveMomentumLaw m f univ = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hInt := massiveDensity_integrable m f
  have hIP := L2.integrable_inner (𝕜 := ℂ) f f
  have hReal : (∫ p, ‖f p‖ ^ 2 ∂wignerMassiveMeasure m) = ‖f‖ ^ 2 := by
    calc
      _ = ∫ p, (⟪f p, f p⟫_ℂ).re ∂wignerMassiveMeasure m := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => (inner_self_eq_norm_sq (𝕜 := ℂ) (f p)).symm
      _ = (⟪f, f⟫_ℂ).re := integral_re hIP
      _ = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  unfold wignerMassiveMomentumLaw
  rw [Measure.map_apply (massiveFourChart_continuous m).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ENNReal.ofReal_toReal hInt.lintegral_lt_top.ne,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hInt.aestronglyMeasurable,
    hReal]

/-- A unit vector has a probability law entirely supported on its own
positive mass level, with zero mass on every other positive mass level. -/
theorem wigner_massive_momentum_law_level {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (f : Lp V 2 (wignerMassiveMeasure m)) (hf : ‖f‖ = 1) :
    IsProbabilityMeasure (wignerMassiveMomentumLaw m f) ∧
      wignerMassiveMomentumLaw m f (wignerMassLevel n) = if m = n then 1 else 0 := by
  have hTotal : wignerMassiveMomentumLaw m f univ = 1 := by
    rw [wigner_massive_momentum_law_total, hf, one_pow, ENNReal.ofReal_one]
  refine ⟨⟨hTotal⟩, ?_⟩
  by_cases h : m = n
  · subst n
    have hPre : wignerMassiveFourChart m ⁻¹' wignerMassLevel m = univ :=
      eq_univ_of_forall fun p => massiveFourChart_level hm p
    rw [ite_eq_left rfl, wignerMassiveMomentumLaw,
      Measure.map_apply (massiveFourChart_continuous m).measurable (massiveMassLevel_measurable m), hPre]
    simpa only [wignerMassiveMomentumLaw, Measure.map_apply
      (massiveFourChart_continuous m).measurable MeasurableSet.univ, preimage_univ] using hTotal
  · have hPre : wignerMassiveFourChart m ⁻¹' wignerMassLevel n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hmp := massiveFourChart_level hm p
      exact h ((sq_eq_sq₀ hm.le hn.le).mp (hmp.symm.trans hp))
    rw [ite_eq_right h, wignerMassiveMomentumLaw,
      Measure.map_apply (massiveFourChart_continuous m).measurable (massiveMassLevel_measurable n),
      hPre, measure_empty]

/-- The characteristic function of the actual four-momentum law is the
diagonal matrix coefficient of pure translations. -/
theorem wigner_massive_momentum_law_character {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℝ)
    (T : A → (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hPhase : ∀ a f, ⇑(T a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (f : Lp V 2 (wignerMassiveMeasure m)) (t : V4) :
    charFun (wignerMassiveMomentumLaw m f) t = ⟪f, T (wignerFourierTranslation t) f⟫_ℂ := by
  have hChart := (massiveFourChart_continuous m).measurable
  have hChar : Measurable (fun q : V4 => Complex.exp ((⟪q, t⟫_ℝ : ℝ) * Complex.I)) := by
    fun_prop
  have hWeight : Measurable (fun p => ENNReal.ofReal (‖f p‖ ^ 2)) :=
    ((Lp.stronglyMeasurable f).norm.measurable.pow_const _).ennreal_ofReal
  rw [charFun_apply, wignerMassiveMomentumLaw, integral_map hChart.aemeasurable
    hChar.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hWeight
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hPhase (wignerFourierTranslation t) f] with p hp
  rw [hp, inner_smul_right, inner_self_eq_norm_sq_to_K, wignerTranslationPhase,
    massiveFourierPairing, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
  congr 1
  exact Complex.ofReal_pow _ _

/-- Pure translations in the inhomogeneous Wigner formula realize the
massive Fourier phases, for any little-group representation and section. -/
theorem wigner_massive_pure_translation_phase {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction Spin A] [MulAction Spin V3] (m : ℝ)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V))
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ k.left.toAdd k.right (⇑f)) :
    ∀ (a : A) (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W (SemidirectProduct.inl (Multiplicative.ofAdd a)) f) =ᵐ[wignerMassiveMeasure m]
        fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p := by
  intro a f
  let k : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
    SemidirectProduct.inl (Multiplicative.ofAdd a)
  refine (hFormula k f).trans (ae_of_all _ fun p => ?_)
  change wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ a 1 (⇑f) p = _
  rw [wignerPoincareMap, wigner_induced_map_one]
  rfl

/-- A unitary equivalence already at the level of the physical translation
actions forces equality of the two positive masses. -/
theorem wigner_massive_mass_eq_of_translation_intertwiner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (T : A → (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : A → (Lp W 2 (wignerMassiveMeasure n) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n)))
    (hT : ∀ a f, ⇑(T a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (hS : ∀ a f, ⇑(S a f) =ᵐ[wignerMassiveMeasure n]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing n) a p • f p)
    (U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n))
    (hU : ∀ a f, U (T a f) = S a (U f)) :
    m = n := by
  obtain ⟨f, hf⟩ := exists_norm_eq (Lp V 2 (wignerMassiveMeasure m)) (by norm_num : (0 : ℝ) ≤ 1)
  have hUf : ‖U f‖ = 1 := (U.norm_map f).trans hf
  obtain ⟨hProbF, hLevelF⟩ := wigner_massive_momentum_law_level hm hm f hf
  obtain ⟨hProbU, hLevelU⟩ := wigner_massive_momentum_law_level hn hm (U f) hUf
  let _ : IsProbabilityMeasure (wignerMassiveMomentumLaw m f) := hProbF
  let _ : IsProbabilityMeasure (wignerMassiveMomentumLaw n (U f)) := hProbU
  have hEq : wignerMassiveMomentumLaw m f = wignerMassiveMomentumLaw n (U f) := by
    apply Measure.ext_of_charFun
    funext t
    rw [wigner_massive_momentum_law_character m T hT f t,
      wigner_massive_momentum_law_character n S hS (U f) t,
      ← hU, U.inner_map_map]
  by_contra h
  rw [ite_eq_right (Ne.symm h)] at hLevelU
  rw [ite_eq_left rfl, hEq, hLevelU] at hLevelF
  exact zero_ne_one hLevelF

end Coelestis.QuantumFieldTheory
