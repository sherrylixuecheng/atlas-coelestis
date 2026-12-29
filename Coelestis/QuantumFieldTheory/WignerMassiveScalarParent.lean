import Coelestis.QuantumFieldTheory.WignerMassiveScalarIrreducibilityParent

/-!
# QF-02 · The irreducible scalar representation on the future massive shell

For strictly positive mass, the Hilbert space for the invariant shell
measure is nonzero. The physical scalar induced representation on this
space is strongly continuous and irreducible. The construction uses
the actual spin action and the trivial SU(2) fiber representation.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

open private massiveEnergy_pos from Coelestis.QuantumFieldTheory.WignerMassiveShellParent

private theorem massive_scalar_space_nontrivial {m : ℝ} (hm : 0 < m) :
    Nontrivial (Lp ℂ 2 (wignerMassiveMeasure m)) := by
  let μ := wignerMassiveMeasure m
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  have hE : Continuous (wignerMassiveEnergy m) := by
    unfold wignerMassiveEnergy
    fun_prop
  have hDenom (p : V3) : 0 < 2 * wignerMassiveEnergy m p :=
    mul_pos (by norm_num) (massiveEnergy_pos hm p)
  have hD : Measurable (fun p => 1 / (2 * wignerMassiveEnergy m p)) := by fun_prop
  have hμ : μ ≠ 0 := by
    intro h
    have hZero := (withDensity_eq_zero_iff (μ := (volume : Measure V3))
      hD.aemeasurable.ennreal_ofReal).mp h
    obtain ⟨p, hp⟩ := hZero.exists
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (hDenom p))).ne' hp
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_spanningSets μ) hμ
  let F := indicatorConstLp 2 (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne (1 : ℂ)
  have hFnorm : 0 < ‖F‖ := by
    dsimp only [F]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hn.ne' (measure_spanningSets_lt_top μ n).ne) _)
  exact ⟨⟨F, 0, norm_pos_iff.mp hFnorm⟩⟩

set_option maxHeartbeats 900000 in
/-- The scalar future massive Wigner formula realizes a strongly continuous
irreducible representation on the nonzero Hilbert space of shell states. -/
theorem wigner_massive_scalar_poincare_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    {m : ℝ} (hm : 0 < m) :
    Nontrivial (Lp ℂ 2 (wignerMassiveMeasure m)) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin V3,
        letI := orbit
        (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
        ∃ (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p),
          Continuous b ∧ (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun g : K => (g.left.toAdd, g.right)) inferInstance
          ∃ W : K →* (Lp ℂ 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (wignerMassiveMeasure m)),
            (∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)),
              ⇑(W k f) =ᵐ[wignerMassiveMeasure m]
                wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
                  1 k.left.toAdd k.right (⇑f)) ∧
            (∀ f : Lp ℂ 2 (wignerMassiveMeasure m), Continuous (fun k : K => W k f)) ∧
            ∀ P : Submodule ℂ (Lp ℂ 2 (wignerMassiveMeasure m)),
              IsClosed (P : Set (Lp ℂ 2 (wignerMassiveMeasure m))) →
              (∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) →
              P = ⊥ ∨ P = ⊤ := by
  have hEval : Measurable (fun z : SU2 × ℂ => (1 : SU2 →* (ℂ ≃ₗᵢ[ℂ] ℂ)) z.1 z.2) := by
    simpa using (measurable_snd : Measurable (Prod.snd : SU2 × ℂ → ℂ))
  obtain ⟨translations, hTrans, orbit, hOrbit, incl, b, hBoost, _, hb, hbMat, W,
    ⟨hFormula, hCont⟩, _⟩ :=
    wigner_massive_poincare_representation_strongly_continuous hm 1 hEval
  let _ : DistribMulAction Spin A := translations
  let _ : MulAction Spin V3 := orbit
  refine ⟨massive_scalar_space_nontrivial hm, translations, hTrans, orbit, hOrbit,
    b, hBoost, hb, hbMat, W, ?_, hCont, ?_⟩
  · simpa only [MonoidHom.one_comp] using hFormula
  · exact fun P hClosed hInvariant => wigner_massive_scalar_closed_submodule_irreducible
      hm hOrbit b hBoost W (by simpa only [MonoidHom.one_comp] using hFormula)
      P hClosed hInvariant

end Coelestis.QuantumFieldTheory
