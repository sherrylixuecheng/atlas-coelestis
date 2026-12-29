import Coelestis.QuantumFieldTheory.WignerMassiveFiberIrreducibilityParent

/-!
# QF-02 · Irreducible massive spin Poincaré induction

A nonzero complex Hilbert fiber with a strongly continuous irreducible
SU(2) action gives a nonzero, strongly continuous irreducible induced
representation on the actual future massive shell, with the standard
boost and invariant measure of the preceding construction.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix MatrixGroups Lorentz
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

open private littleSpin_secondCountable
  from Coelestis.QuantumFieldTheory.WignerMassiveFiberIrreducibilityParent
open private massive_scalar_space_nontrivial from Coelestis.QuantumFieldTheory.WignerMassiveScalarParent

private theorem massive_fiber_space_nontrivial {V : Type*} [NormedAddCommGroup V] [Nontrivial V]
    {m : ℝ} (hm : 0 < m) : Nontrivial (Lp V 2 (wignerMassiveMeasure m)) := by
  let μ := wignerMassiveMeasure m
  let _ : Nontrivial (Lp ℂ 2 μ) := massive_scalar_space_nontrivial hm
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  have hμ : μ ≠ 0 := by
    intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : Lp ℂ 2 μ)
    apply hf
    apply Lp.ext
    have hz : ae μ = ⊥ := by rw [h, ae_zero]
    rw [EventuallyEq, hz]
    exact eventually_bot
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_spanningSets μ) hμ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let F := indicatorConstLp 2 (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne v
  have hFnorm : 0 < ‖F‖ := by
    dsimp only [F]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    exact mul_pos (norm_pos_iff.mpr hv) (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hn.ne' (measure_spanningSets_lt_top μ n).ne) _)
  exact ⟨⟨F, 0, norm_pos_iff.mp hFnorm⟩⟩

set_option maxHeartbeats 1200000 in
/-- A nonzero strongly continuous irreducible SU(2) fiber induces the actual
strongly continuous irreducible spin Poincaré representation on the future
shell of every positive mass. -/
theorem wigner_massive_spin_poincare_irreducible {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    {m : ℝ} (hm : 0 < m) (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V))
    (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ) :
    Nontrivial (Lp V 2 (wignerMassiveMeasure m)) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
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
            (∀ f : Lp V 2 (wignerMassiveMeasure m), Continuous (fun k : K => W k f)) ∧
            wignerFiberIrreducible W := by
  let _ : SecondCountableTopology SU2 := littleSpin_secondCountable
  have hEval := (wigner_fiber_evaluation_continuous (⇑ρ) hFiberContinuous).measurable
  obtain ⟨translations, hTrans, orbit, hOrbit, incl, b, hBoost, hInclude, hb, hbMat, W,
    ⟨hFormula, hCont⟩, hUnique⟩ :=
    wigner_massive_poincare_representation_strongly_continuous hm ρ hEval
  let _ : DistribMulAction Spin A := translations
  let _ : MulAction Spin V3 := orbit
  refine ⟨massive_fiber_space_nontrivial hm, translations, hTrans, orbit, hOrbit,
    incl, b, hBoost, hInclude, hb, hbMat, W, ⟨hFormula, hCont, ?_⟩, ?_⟩
  · exact fun P hClosed hInvariant => wigner_massive_fiber_closed_submodule_irreducible
      hm hOrbit b hb hBoost incl hInclude ρ hFiberContinuous hIrred W hFormula P hClosed hInvariant
  · exact fun W' hW' => hUnique W' ⟨hW'.1, hW'.2.1⟩

end Coelestis.QuantumFieldTheory
