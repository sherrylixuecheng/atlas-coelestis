import CoelestisStatements.QuantumFieldTheory.WignerMassiveShellMeasureParent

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
  sorry

end Coelestis.QuantumFieldTheory
