import Coelestis.QuantumFieldTheory.WignerOrbitLpInduction

/-!
# QF-02 · Translation phases in the induced momentum-orbit action

For an additive translation space A with a group action, supply a real
pairing B(a,x) between translations and orbit points. Additivity in a
and covariance B(g•a,x) = B(a,g⁻¹•x) make exp(i B(a,x)) the translation
factor for the Wigner wavefunction action. Applied after the homogeneous
action, it gives the semidirect-product multiplication law. Since the
factor has unit modulus, it preserves both the integrated norm and
square integrability under the existing measurability hypotheses.

No specific physical orbit measure, strong continuity or irreducibility
is asserted. Source: Wigner (1939), DOI 10.2307/1968551.
Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory

variable {A G X V : Type*} [AddCommGroup A] [Group G] [DistribMulAction G A] [MulAction G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The translation character at a fixed orbit point, in units with ħ = 1. -/
noncomputable def wignerTranslationPhase (B : A → X → ℝ) (a : A) (x : X) : ℂ :=
  Complex.exp ((B a x : ℂ) * Complex.I)

/-- The induced action with the translation factor multiplying the homogeneous action. -/
noncomputable def wignerPoincareMap (B : A → X → ℝ) (o : X) (boost : X → G)
    (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (a : A) (g : G) (f : X → V) (x : X) : V :=
  wignerTranslationPhase B a x • wignerInducedMap o boost hBoost ρ g f x

/-- Additive covariance gives the multiplication law of the inhomogeneous action. -/
theorem wigner_poincare_map_comp (B : A → X → ℝ) (o : X) (boost : X → G)
    (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x)
    (hCov : ∀ (g : G) a x, B (g • a) x = B a (g⁻¹ • x))
    (a b : A) (g h : G) (f : X → V) :
    wignerPoincareMap B o boost hBoost ρ (a + g • b) (g * h) f =
      wignerPoincareMap B o boost hBoost ρ a g (wignerPoincareMap B o boost hBoost ρ b h f) := by
  funext x
  have hPhase : wignerTranslationPhase B (a + g • b) x =
      wignerTranslationPhase B a x * wignerTranslationPhase B b (g⁻¹ • x) := by
    unfold wignerTranslationPhase
    rw [hAdd, hCov, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold wignerPoincareMap
  rw [hPhase, wigner_induced_map_mul, mul_smul]
  change wignerTranslationPhase B a x •
    (wignerTranslationPhase B b (g⁻¹ • x) •
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • x))
        (wignerInducedMap o boost hBoost ρ h f (g⁻¹ • x))) =
    wignerTranslationPhase B a x •
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • x))
        (wignerTranslationPhase B b (g⁻¹ • x) •
          wignerInducedMap o boost hBoost ρ h f (g⁻¹ • x))
  rw [map_smul]

/-- The zero translation and identity orbit action act trivially. -/
theorem wigner_poincare_map_one (B : A → X → ℝ) (o : X) (boost : X → G)
    (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x) (f : X → V) :
    wignerPoincareMap B o boost hBoost ρ 0 1 f = f := by
  funext x
  have h := hAdd 0 0 x
  have hZero : B 0 x = 0 := by
    simp only [zero_add] at h
    linarith
  simp [wignerPoincareMap, wignerTranslationPhase, hZero, wigner_induced_map_one]

/-- The translation phase does not change the integrated squared norm. -/
theorem wigner_poincare_map_norm [MeasurableSpace X] (μ : Measure X)
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (a : A) (g : G) (f : X → V) :
    (∫ x, ‖wignerPoincareMap B o boost hBoost ρ a g f x‖ ^ 2 ∂μ) =
      ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hEq (x : X) : ‖wignerPoincareMap B o boost hBoost ρ a g f x‖ =
      ‖wignerInducedMap o boost hBoost ρ g f x‖ := by
    simp [wignerPoincareMap, wignerTranslationPhase, norm_smul, Complex.norm_exp_ofReal_mul_I]
  simp_rw [hEq]
  exact wigner_induced_integrated_norm μ o boost hBoost ρ hPreserve g f

/-- The translated wavefunction is square integrable for a measurable translation phase. -/
theorem wigner_poincare_map_memLp [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure X)
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hFiber : ∀ g : G, Measurable (fun z : X × V =>
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • z.1)) z.2))
    (a : A) (g : G) (hPhase : Measurable (B a)) (f : Lp V 2 μ) :
    MemLp (wignerPoincareMap B o boost hBoost ρ a g f) 2 μ := by
  obtain ⟨W, hW⟩ := wigner_induced_lp_representation μ o boost hBoost ρ hPreserve hFiber
  have hM : MemLp (wignerInducedMap o boost hBoost ρ g (⇑f)) 2 μ :=
    (memLp_congr_ae (hW g f)).1 (Lp.memLp (W g f))
  have hMeas : Measurable (wignerTranslationPhase B a) := by
    unfold wignerTranslationPhase
    fun_prop
  have hAEM : AEMeasurable (wignerPoincareMap B o boost hBoost ρ a g (⇑f)) μ :=
    hMeas.aemeasurable.smul hM.aestronglyMeasurable.aemeasurable
  exact hM.congr_norm hAEM.aestronglyMeasurable (ae_of_all _ fun x => by
    simp [wignerPoincareMap, wignerTranslationPhase, norm_smul, Complex.norm_exp_ofReal_mul_I])

end Coelestis.QuantumFieldTheory
