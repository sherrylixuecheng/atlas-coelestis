import Coelestis.QuantumFieldTheory.WignerContinuousSpinLittleGroupParent

/-!
# QF-02 · Future null induction from a nontrivial translation circle

The circle realization of the physical null little group induces a
strongly continuous spin Poincaré representation on the invariant
nonzero future light cone. The theorem records the concrete Wigner
formula and nontrivial little-group translations.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MatrixGroups Lorentz Lorentz.Vector MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)
local notation "A" => Lorentz.Vector 3
local notation "ν₀" => weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)
local notation "F" => Lp ℂ 2 wignerCircleMeasure

open private shell_chart_leftInverse from
  Coelestis.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent
open private massiveTranslationAction massive_spin_vector_continuous massivePhase_continuous from
  Coelestis.QuantumFieldTheory.WignerMassivePoincareParent
open private null_action_measurable from
  Coelestis.QuantumFieldTheory.WignerNullFiniteHelicityParent

set_option maxHeartbeats 1700000 in
/-- The positive-radius circle fiber with nontrivial little-group translations
induces a nonzero strongly continuous representation on the actual null cone. -/
theorem wigner_null_circle_poincare_strongly_continuous
    [MeasurableSpace Spin] [BorelSpace Spin] (r : ℝ) (hr : 0 < r) :
    Nontrivial (Lp F 2 ν₀) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin X,
        letI := orbit
        (∀ (g : Spin) (p : X), (g • p).val = weinbergWittenMasslessSpatialAction g p.val) ∧
        ∃ (o : X) (b : X → Spin) (hBoost : ∀ p, b p • o = p)
          (ρ : MulAction.stabilizer Spin o →* (F ≃ₗᵢ[ℂ] F)),
          weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
          Measurable b ∧
          (∀ v : F, Continuous fun g : MulAction.stabilizer Spin o => ρ g v) ∧
          (∃ g : MulAction.stabilizer Spin o, g.val.val 1 1 = 1 ∧ ρ g ≠ 1) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun k : K => (k.left.toAdd, k.right)) inferInstance
          ∃ W : K →* (Lp F 2 ν₀ ≃ₗᵢ[ℂ] Lp F 2 ν₀),
            (∀ k (f : Lp F 2 ν₀), ⇑(W k f) =ᵐ[ν₀]
              wignerPoincareMap (fun a x => wignerMassivePhasePairing 0 a x.val)
                o b hBoost ρ k.left.toAdd k.right (⇑f)) ∧
            ∀ f : Lp F 2 ν₀, Continuous fun k : K => W k f := by
  letI : DistribMulAction Spin A := massiveTranslationAction
  obtain ⟨orbit, o, b, hBoost, hBase, hBorel, hShell, hAmbient, _⟩ :=
    weinberg_witten_massless_wigner_data
  letI : MulAction Spin X := orbit
  obtain ⟨hEqFour, hEqChart⟩ := wigner_null_chart_equivariance hShell
  have hAmbientChart (g : Spin) (p : X) :
      (g • p).val = weinbergWittenMasslessSpatialAction g p.val := by
    refine (shell_chart_leftInverse (g • p).val).symm.trans ?_
    rw [hShell]
    rfl
  obtain ⟨hInclusion, hPres⟩ := wigner_null_cone_measure hAmbient
  obtain ⟨ρ, hρ, hTranslation⟩ :=
    wigner_null_little_group_nontrivial_translation_representation o hBase hShell r hr
  letI : Nontrivial F := by
    by_contra hNo
    letI := not_nontrivial_iff_subsingleton.mp hNo
    obtain ⟨g, _, hg⟩ := hTranslation
    apply hg
    exact LinearIsometryEquiv.ext (fun v => Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  letI : IsFiniteMeasure wignerCircleMeasure := by unfold wignerCircleMeasure; infer_instance
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  have hB : Measurable b := by
    rw [BorelSpace.measurable_eq (α := Spin)]
    exact hBorel
  let μ := ν₀
  letI : SigmaFinite weinbergWittenMasslessMeasure := by unfold weinbergWittenMasslessMeasure; infer_instance
  letI : SigmaFinite μ := by unfold μ; infer_instance
  have hν : μ ≠ 0 := by
    intro hZero
    have hμZero := hInclusion.map_eq
    rw [show ν₀ = 0 from hZero, Measure.map_zero] at hμZero
    letI := weinberg_witten_massless_measure_regular.2.2.1
    exact (isOpen_univ.measure_pos weinbergWittenMasslessMeasure Set.univ_nonempty).ne'
      (by simp [← hμZero])
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_spanningSets μ) hν
  let f := indicatorConstLp 2 (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne v
  have hfNorm : 0 < ‖f‖ := by
    dsimp only [f]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    exact mul_pos (norm_pos_iff.mpr hv) (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hn.ne' (measure_spanningSets_lt_top μ n).ne) _)
  letI : Nontrivial (Lp F 2 μ) := ⟨⟨f, 0, norm_pos_iff.mp hfNorm⟩⟩
  refine ⟨inferInstance, massiveTranslationAction, fun _ _ => rfl, orbit, hAmbientChart,
    o, b, hBoost, ρ, hBase, hB, hρ, hTranslation, ?_⟩
  let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
  let e : K ≃ A × Spin :=
    SemidirectProduct.equivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
  letI : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  change ∃ W : K →* (Lp F 2 μ ≃ₗᵢ[ℂ] Lp F 2 μ), _
  let homeo : K ≃ₜ A × Spin :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 (by
        change Continuous (e ∘ e.symm)
        rw [e.self_comp_symm]
        exact continuous_id) }
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  letI : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  letI : LocallyCompactSpace A := (Vector.euclidCLE 3).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace K := homeo.isClosedEmbedding.locallyCompactSpace
  letI : T2Space K := homeo.isEmbedding.t2Space
  have hLeft : Continuous (fun g : K => g.left.toAdd) := homeo.continuous.fst
  have hRight : Continuous (fun g : K => g.right) := homeo.continuous.snd
  letI : IsTopologicalGroup K :=
    { continuous_mul := by
        apply continuous_induced_rng.2
        change Continuous (fun z : K × K =>
          (z.1.left.toAdd + Lorentz.SL2C.toLorentzGroup z.1.right • z.2.left.toAdd,
            z.1.right * z.2.right))
        exact ((hLeft.comp continuous_fst).add (massive_spin_vector_continuous.comp
          ((hRight.comp continuous_fst).prodMk (hLeft.comp continuous_snd)))).prodMk
          ((hRight.comp continuous_fst).mul (hRight.comp continuous_snd))
      continuous_inv := by
        apply continuous_induced_rng.2
        change Continuous (fun g : K =>
          (Lorentz.SL2C.toLorentzGroup g.right⁻¹ • (-g.left.toAdd), g.right⁻¹))
        exact (massive_spin_vector_continuous.comp (hRight.inv.prodMk hLeft.neg)).prodMk hRight.inv }
  letI : MeasurableSpace K := borel _
  letI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace A := borel _
  letI : BorelSpace A := ⟨rfl⟩
  have hAction := null_action_measurable hEqChart
  let P (a : A) (p : X) := wignerMassivePhasePairing 0 a p.val
  letI : BorelSpace (MulAction.stabilizer Spin o) :=
    inferInstanceAs (BorelSpace {g : Spin // g ∈ MulAction.stabilizer Spin o})
  have hEval := (wigner_fiber_evaluation_continuous (⇑ρ) hρ).measurable
  let B : A × V3 → ℝ := fun z => wignerMassivePhasePairing 0 z.1 z.2
  have hBM : Measurable B := (massivePhase_continuous 0).measurable
  let j : A × X → A × V3 := fun z => (z.1, z.2.val)
  have hSub : Measurable (Subtype.val : X → V3) := measurable_subtypeVal
  have hJ : Measurable j := measurable_fst.prodMk (hSub.comp measurable_snd)
  have hPair := hBM.comp hJ
  have hAdd (a c : A) (p : X) : P (a + c) p = P a p + P c p := by
    simp only [P, wignerMassivePhasePairing, map_add, add_apply]
  have hCov (g : Spin) (a : A) (p : X) : P (g • a) p = P a (g⁻¹ • p) := by
    unfold P wignerMassivePhasePairing
    rw [hEqFour, map_inv]
    change ⟪Lorentz.SL2C.toLorentzGroup g • a, wignerMassiveMomentum 0 p.val⟫ₘ =
      ⟪a, (Lorentz.SL2C.toLorentzGroup g)⁻¹ • wignerMassiveMomentum 0 p.val⟫ₘ
    rw [← minkowskiProduct_invariant a ((Lorentz.SL2C.toLorentzGroup g)⁻¹ •
      wignerMassiveMomentum 0 p.val) (Lorentz.SL2C.toLorentzGroup g), smul_inv_smul]
  obtain ⟨W, ⟨hFormula, hContinuous⟩, _⟩ :=
    wigner_poincare_lp_representation_strongly_continuous μ P o b hBoost ρ hPres hB hAction
      hEval hPair hLeft.measurable hRight.measurable hAdd hCov
  exact ⟨W, hFormula, hContinuous⟩

end Coelestis.QuantumFieldTheory
