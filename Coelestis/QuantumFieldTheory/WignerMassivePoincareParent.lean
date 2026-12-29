import Coelestis.QuantumFieldTheory.WignerMassiveShellMeasureParent

/-!
# QF-02 · Strongly continuous induction on the actual future massive shell

Use four-vector translations, the Physlib action of SL(2,ℂ), and the topology
of their product as spaces. Any jointly Borel unitary evaluation of SU(2)
supplies the little-group action via the rest stabilizer. The explicit
boost and invariant massive shell measure enter the inhomogeneous Wigner
formula. The result gives a strongly continuous representation.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MatrixGroups Lorentz Lorentz.Vector Lorentz.SL2C MeasureTheory
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)
local notation "A" => Lorentz.Vector 3

/-- The covariant phase pairing between a translation and a future massive momentum. -/
noncomputable def wignerMassivePhasePairing (m : ℝ) (a : A) (p : V3) : ℝ :=
  ⟪a, wignerMassiveMomentum m p⟫ₘ

open private massiveMomentum_zero from Coelestis.QuantumFieldTheory.WignerMassiveShellParent
open private massive_spin_coefficient_continuous
  from Coelestis.QuantumFieldTheory.WignerMassiveShellMeasureParent
open private realSpinMatrix_apply
  from Coelestis.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent

@[instance_reducible] private noncomputable def massiveTranslationAction : DistribMulAction Spin A where
  smul g a := toLorentzGroup g • a
  one_smul a := by
    change toLorentzGroup 1 • a = a
    rw [map_one, one_smul]
  mul_smul g h a := by
    change toLorentzGroup (g * h) • a = toLorentzGroup g • toLorentzGroup h • a
    rw [map_mul, mul_smul]
  smul_zero g := by
    change toLorentzGroup g • (0 : A) = 0
    simp
  smul_add g a b := by
    change toLorentzGroup g • (a + b) = toLorentzGroup g • a + toLorentzGroup g • b
    simp

private theorem massive_spin_vector_continuous :
    Continuous (fun z : Spin × A => toLorentzGroup z.1 • z.2) := by
  apply Vector.continuous_of_apply
  intro i
  simp_rw [Vector.smul_eq_sum]
  have hCoeff (j : Fin 1 ⊕ Fin 3) :
      Continuous (fun z : Spin × A => (toLorentzGroup z.1).1 i j) := by
    have h := (massive_spin_coefficient_continuous (weinbergWittenSpinIndices.symm i)
      (weinbergWittenSpinIndices.symm j)).comp (continuous_fst : Continuous (Prod.fst : Spin × A → Spin))
    simpa only [Function.comp_def, realSpinMatrix_apply, Equiv.apply_symm_apply] using h
  fun_prop

private theorem massivePhase_continuous (m : ℝ) :
    Continuous (fun z : A × V3 => wignerMassivePhasePairing m z.1 z.2) := by
  have hEnergy : Continuous (wignerMassiveEnergy m) := by
    unfold wignerMassiveEnergy
    fun_prop
  have hMomentum : Continuous (wignerMassiveMomentum m) := by
    apply Vector.continuous_of_apply
    rintro (i | i)
    · exact hEnergy
    · fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _
  simp only [wignerMassivePhasePairing, minkowskiProduct_toCoord]
  fun_prop

/-- Every supplied jointly measurable SU(2) fiber representation gives the
strongly continuous spin Poincaré representation on the actual future massive
shell, using its standard boost and invariant measure. -/
theorem wigner_massive_poincare_representation_strongly_continuous {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    {m : ℝ} (hm : 0 < m) (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V))
    (hEval : Measurable (fun z : SU2 × V => ρ z.1 z.2)) :
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin V3,
        letI := orbit
        (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
        ∃ (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
          (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p),
          (∀ g : MulAction.stabilizer Spin (0 : V3), (includeSpin g).val = g.val.val) ∧
          Continuous b ∧ (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun g : K => (g.left.toAdd, g.right)) inferInstance
          ∃! W : K →* (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)),
            (∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
              ⇑(W k f) =ᵐ[wignerMassiveMeasure m]
                wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
                  (ρ.comp includeSpin) k.left.toAdd k.right (⇑f)) ∧
              ∀ f : Lp V 2 (wignerMassiveMeasure m), Continuous (fun k : K => W k f) := by
  let _ : DistribMulAction Spin A := massiveTranslationAction
  obtain ⟨orbit, hOrbit, _⟩ := wigner_massive_spin_orbit hm
  let _ : MulAction Spin V3 := orbit
  obtain ⟨b, hb, hbMat, _, hbAct⟩ := wigner_massive_standard_boost_section hm
  have hBoost (p : V3) : b p • (0 : V3) = p := (hOrbit _ _).trans (hbAct p)
  have hMem (g : MulAction.stabilizer Spin (0 : V3)) : g.val.val ∈ specialUnitaryGroup (Fin 2) ℂ := by
    have hFix : wignerMassiveSpatialAction m g.val 0 = 0 := (hOrbit _ _).symm.trans g.property
    have h := (wigner_massive_shell_equivariance hm).2.2 g.val 0
    rw [hFix, massiveMomentum_zero hm] at h
    exact (massive_rest_spin_stabilizer_iff m hm g.val).mp h.symm
  let includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2 :=
    { toFun := fun g => ⟨g.val.val, hMem g⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  refine ⟨massiveTranslationAction, fun _ _ => rfl, orbit, hOrbit,
    includeSpin, b, hBoost, fun _ => rfl, hb, hbMat, ?_⟩
  let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
  let e : K ≃ A × Spin :=
    SemidirectProduct.equivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
  let _ : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  change ∃! W : K →* (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)), _
  let homeo : K ≃ₜ A × Spin :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 (by
        change Continuous (e ∘ e.symm)
        rw [e.self_comp_symm]
        exact continuous_id) }
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  let _ : LocallyCompactSpace A := (Vector.euclidCLE 3).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let _ : LocallyCompactSpace K := homeo.isClosedEmbedding.locallyCompactSpace
  let _ : T2Space K := homeo.isEmbedding.t2Space
  have hLeft : Continuous (fun g : K => g.left.toAdd) := homeo.continuous.fst
  have hRight : Continuous (fun g : K => g.right) := homeo.continuous.snd
  let _ : IsTopologicalGroup K :=
    { continuous_mul := by
        apply continuous_induced_rng.2
        change Continuous (fun z : K × K =>
          (z.1.left.toAdd + toLorentzGroup z.1.right • z.2.left.toAdd, z.1.right * z.2.right))
        exact ((hLeft.comp continuous_fst).add (massive_spin_vector_continuous.comp
          ((hRight.comp continuous_fst).prodMk (hLeft.comp continuous_snd)))).prodMk
          ((hRight.comp continuous_fst).mul (hRight.comp continuous_snd))
      continuous_inv := by
        apply continuous_induced_rng.2
        change Continuous (fun g : K => (toLorentzGroup g.right⁻¹ • (-g.left.toAdd), g.right⁻¹))
        exact (massive_spin_vector_continuous.comp (hRight.inv.prodMk hLeft.neg)).prodMk hRight.inv }
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : MeasurableSpace A := borel _
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : SFinite (wignerMassiveMeasure m) := by
    unfold wignerMassiveMeasure
    infer_instance
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hPreserve (g : Spin) :
      MeasurePreserving (fun p : V3 => g • p) (wignerMassiveMeasure m) (wignerMassiveMeasure m) := by
    simpa only [hOrbit] using wigner_massive_measure_preserved hm g
  have hAction : Measurable (fun z : Spin × V3 => z.1 • z.2) := by
    simpa only [hOrbit] using (wigner_massive_spin_action_continuous m).measurable
  let Stab := {g : Spin // g ∈ MulAction.stabilizer Spin (0 : V3)}
  let _ : TopologicalSpace (MulAction.stabilizer Spin (0 : V3)) :=
    inferInstanceAs (TopologicalSpace Stab)
  let _ : BorelSpace (MulAction.stabilizer Spin (0 : V3)) :=
    inferInstanceAs (BorelSpace Stab)
  have hIncl : Measurable includeSpin := by
    have hMap : Continuous (fun g : Stab => (g.val.val : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (hMap.subtype_mk _).measurable
  have hFiber : Measurable (fun z : MulAction.stabilizer Spin (0 : V3) × V =>
      (ρ.comp includeSpin) z.1 z.2) :=
    hEval.comp ((hIncl.comp measurable_fst).prodMk measurable_snd)
  have hAdd (a c : A) (p : V3) :
      wignerMassivePhasePairing m (a + c) p =
        wignerMassivePhasePairing m a p + wignerMassivePhasePairing m c p := by
    simp only [wignerMassivePhasePairing, map_add, add_apply]
  have hCov (g : Spin) (a : A) (p : V3) :
      wignerMassivePhasePairing m (g • a) p = wignerMassivePhasePairing m a (g⁻¹ • p) := by
    unfold wignerMassivePhasePairing
    rw [hOrbit, (wigner_massive_shell_equivariance hm).2.2, map_inv]
    change ⟪toLorentzGroup g • a, wignerMassiveMomentum m p⟫ₘ =
      ⟪a, (toLorentzGroup g)⁻¹ • wignerMassiveMomentum m p⟫ₘ
    rw [← minkowskiProduct_invariant a ((toLorentzGroup g)⁻¹ • wignerMassiveMomentum m p)
      (toLorentzGroup g), smul_inv_smul]
  exact wigner_poincare_lp_representation_strongly_continuous
    (wignerMassiveMeasure m) (wignerMassivePhasePairing m) 0 b hBoost (ρ.comp includeSpin)
    hPreserve hb.measurable hAction hFiber (massivePhase_continuous m).measurable
    hLeft.measurable hRight.measurable hAdd hCov

end Coelestis.QuantumFieldTheory
