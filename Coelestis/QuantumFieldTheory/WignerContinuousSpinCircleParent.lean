import Coelestis.QuantumFieldTheory.WignerNullFiniteHelicityParent
import Mathlib.Analysis.Complex.Circle

/-!
# QF-02 · A positive-radius circle model for null little-group translations

The semidirect product of planar translations and rotations acts on the
Haar (L²) space of a momentum circle by a phase and inverse rotation.
Positive radius yields a nontrivial action of the translation subgroup.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Coelestis.QuantumFieldTheory

abbrev WignerCircleMotion := Multiplicative ℂ ⋊[wignerTranslationAut ℂ Circle] Circle

noncomputable def wignerCircleMeasure : Measure Circle := Measure.haar

noncomputable def wignerCirclePairing (r : ℝ) (a : ℂ) (x : Circle) : ℝ :=
  r * (a * star (x : ℂ)).re

set_option maxHeartbeats 1500000 in
/-- The positive-radius circle model is a strongly continuous unitary
representation with nontrivial planar translations. -/
theorem wigner_circle_motion_positive_radius (r : ℝ) (hr : 0 < r) :
    letI : TopologicalSpace WignerCircleMotion :=
      TopologicalSpace.induced (fun k : WignerCircleMotion => (k.left.toAdd, k.right)) inferInstance
    ∃ W : WignerCircleMotion →* (Lp ℂ 2 wignerCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 wignerCircleMeasure),
      (∀ k (f : Lp ℂ 2 wignerCircleMeasure), ⇑(W k f) =ᵐ[wignerCircleMeasure] fun x =>
        wignerTranslationPhase (wignerCirclePairing r) k.left.toAdd x • f (k.right⁻¹ * x)) ∧
      (∀ f : Lp ℂ 2 wignerCircleMeasure, Continuous fun k : WignerCircleMotion => W k f) ∧
      ∃ a : ℂ, W (SemidirectProduct.inl (Multiplicative.ofAdd a)) ≠ 1 := by
  let K := WignerCircleMotion
  let μ := wignerCircleMeasure
  let e : K ≃ ℂ × Circle :=
    SemidirectProduct.equivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
  letI : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  change ∃ W : K →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ), _
  let homeo : K ≃ₜ ℂ × Circle :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 (by
        change Continuous (e ∘ e.symm)
        rw [e.self_comp_symm]
        exact continuous_id) }
  letI : LocallyCompactSpace K := homeo.isClosedEmbedding.locallyCompactSpace
  letI : T2Space K := homeo.isEmbedding.t2Space
  letI : MeasurableSpace K := borel _
  letI : BorelSpace K := ⟨rfl⟩
  have hLeft : Continuous (fun g : K => g.left.toAdd) := homeo.continuous.fst
  have hRight : Continuous (fun g : K => g.right) := homeo.continuous.snd
  have hCo (g : Circle) (z : ℂ) : g • z = (g : ℂ) * z := rfl
  have hScalar : Continuous (fun z : Circle × ℂ => z.1 • z.2) := by
    simp only [hCo]
    exact (continuous_subtypeVal.comp continuous_fst).mul continuous_snd
  letI : IsTopologicalGroup K :=
    { continuous_mul := by
        apply continuous_induced_rng.2
        change Continuous (fun z : K × K =>
          (z.1.left.toAdd + z.1.right • z.2.left.toAdd, z.1.right * z.2.right))
        exact ((hLeft.comp continuous_fst).add (hScalar.comp
          ((hRight.comp continuous_fst).prodMk (hLeft.comp continuous_snd)))).prodMk
          ((hRight.comp continuous_fst).mul (hRight.comp continuous_snd))
      continuous_inv := by
        apply continuous_induced_rng.2
        change Continuous (fun z : K => (z.right⁻¹ • (-z.left.toAdd), z.right⁻¹))
        exact (hScalar.comp (hRight.inv.prodMk hLeft.neg)).prodMk hRight.inv }
  letI : IsFiniteMeasure μ := by unfold μ wignerCircleMeasure; infer_instance
  letI : μ.IsMulLeftInvariant := by unfold μ wignerCircleMeasure; infer_instance
  letI : μ.IsOpenPosMeasure := by unfold μ wignerCircleMeasure; infer_instance
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let ρ : MulAction.stabilizer Circle (1 : Circle) →* (ℂ ≃ₗᵢ[ℂ] ℂ) := 1
  have hPres (g : Circle) : MeasurePreserving (fun x : Circle => g • x) μ μ :=
    measurePreserving_mul_left μ g
  have hAct : Measurable (fun z : Circle × Circle => z.1 • z.2) := measurable_mul
  have hEval : Measurable (fun z : MulAction.stabilizer Circle (1 : Circle) × ℂ => ρ z.1 z.2) := by
    simpa [ρ] using (measurable_snd : Measurable (Prod.snd : MulAction.stabilizer Circle (1 : Circle) × ℂ → ℂ))
  have hPair : Continuous (fun z : ℂ × Circle => wignerCirclePairing r z.1 z.2) := by
    change Continuous (fun z : ℂ × Circle => r * (z.1 * conj (z.2 : ℂ)).re)
    exact continuous_const.mul (Complex.continuous_re.comp
      (continuous_fst.mul (Complex.continuous_conj.comp (continuous_subtypeVal.comp continuous_snd))))
  have hAdd (a b : ℂ) (x : Circle) : wignerCirclePairing r (a + b) x =
      wignerCirclePairing r a x + wignerCirclePairing r b x := by
    simp [wignerCirclePairing, add_mul, mul_add]
  have hCov (g : Circle) (a : ℂ) (x : Circle) : wignerCirclePairing r (g • a) x =
      wignerCirclePairing r a (g⁻¹ • x) := by
    change r * (((g : ℂ) * a) * conj (x : ℂ)).re =
      r * (a * conj (↑(g⁻¹ * x) : ℂ)).re
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj]
    congr 2
    ring
  obtain ⟨W, ⟨hFormula, hCont⟩, _⟩ :=
    wigner_poincare_lp_representation_strongly_continuous μ (wignerCirclePairing r) 1 id
      (fun x : Circle => mul_one x) ρ hPres measurable_id hAct hEval hPair.measurable
      hLeft.measurable hRight.measurable hAdd hCov
  have hAction (k : K) (f : Lp ℂ 2 μ) : ⇑(W k f) =ᵐ[μ] fun x =>
      wignerTranslationPhase (wignerCirclePairing r) k.left.toAdd x • f (k.right⁻¹ * x) := by
    exact (hFormula k f).trans (ae_of_all μ fun x => by
      simp [wignerPoincareMap, wignerInducedMap, ρ])
  refine ⟨W, hAction, hCont, (Real.pi / r : ℝ), ?_⟩
  intro hTriv
  let f : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp (fun _ => 1)
  have hf : ⇑f =ᵐ[μ] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  let a : ℂ := ((Real.pi / r : ℝ) : ℂ)
  let k : K := SemidirectProduct.inl (Multiplicative.ofAdd a)
  have hA : (fun x => wignerTranslationPhase (wignerCirclePairing r) a x) =ᵐ[μ] fun _ => 1 := by
    have h := hAction k f
    change W k = 1 at hTriv
    rw [hTriv] at h
    filter_upwards [hf, h] with x hx hActx
    change f x = wignerTranslationPhase (wignerCirclePairing r) a x • f (1⁻¹ * x) at hActx
    simpa [hx, smul_eq_mul] using hActx.symm
  have hPhase : Continuous (fun x : Circle => wignerTranslationPhase (wignerCirclePairing r) a x) := by
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hPair.comp (continuous_const.prodMk continuous_id))).mul continuous_const)
  have hValue := congrFun (Measure.eq_of_ae_eq hA hPhase continuous_const) 1
  have hAtOne : wignerCirclePairing r a 1 = Real.pi := by
    simp [wignerCirclePairing, a, mul_div_cancel₀ _ hr.ne']
  rw [wignerTranslationPhase, hAtOne, Complex.exp_pi_mul_I] at hValue
  norm_num at hValue

end Coelestis.QuantumFieldTheory
