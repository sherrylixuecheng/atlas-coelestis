import CoelestisStatements.QuantumFieldTheory.WignerMassiveSpinParent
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






/-- The four-momentum law has total mass equal to the squared L² norm. -/
theorem wigner_massive_momentum_law_total {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℝ) (f : Lp V 2 (wignerMassiveMeasure m)) :
    wignerMassiveMomentumLaw m f univ = ENNReal.ofReal (‖f‖ ^ 2) := by
  sorry

/-- A unit vector has a probability law entirely supported on its own
positive mass level, with zero mass on every other positive mass level. -/
theorem wigner_massive_momentum_law_level {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (f : Lp V 2 (wignerMassiveMeasure m)) (hf : ‖f‖ = 1) :
    IsProbabilityMeasure (wignerMassiveMomentumLaw m f) ∧
      wignerMassiveMomentumLaw m f (wignerMassLevel n) = if m = n then 1 else 0 := by
  sorry

/-- The characteristic function of the actual four-momentum law is the
diagonal matrix coefficient of pure translations. -/
theorem wigner_massive_momentum_law_character {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (m : ℝ)
    (T : A → (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hPhase : ∀ a f, ⇑(T a f) =ᵐ[wignerMassiveMeasure m]
      fun p => wignerTranslationPhase (wignerMassivePhasePairing m) a p • f p)
    (f : Lp V 2 (wignerMassiveMeasure m)) (t : V4) :
    charFun (wignerMassiveMomentumLaw m f) t = ⟪f, T (wignerFourierTranslation t) f⟫_ℂ := by
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
