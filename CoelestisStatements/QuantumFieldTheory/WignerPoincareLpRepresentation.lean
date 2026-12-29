import CoelestisStatements.QuantumFieldTheory.WignerTranslationPhase
import Mathlib.GroupTheory.SemidirectProduct

/-!
# QF-02 · The inhomogeneous Wigner representation on L²

Use the semidirect product of the additive translation group and the group
acting on a momentum orbit. Supply a measure-preserving action, a measurable
fiber action, and a measurable real translation pairing that is additive in
translations and covariant under the orbit action. The pointwise formula
descends uniquely to a representation by complex linear isometric
equivalences on square-integrable sections.

The orbit measure and measurability hypotheses are inputs. Strong continuity
and the classification of irreducible representations remain separate.
Historical source: Wigner (1939), DOI 10.2307/1968551.
Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- A distributive action viewed as automorphisms of the translation group
with its additive law written multiplicatively. -/
def wignerTranslationAut (A G : Type*) [AddCommGroup A] [Group G]
    [DistribMulAction G A] : G →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp (DistribMulAction.toAddAut G A)

/-- The inhomogeneous pointwise Wigner formula determines a unique
representation on L², with its translation part included. -/
theorem wigner_poincare_lp_representation {A G X V : Type*}
    [AddCommGroup A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ : Measure X) (B : A → X → ℝ) (o : X) (boost : X → G)
    (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hFiber : ∀ g : G, Measurable (fun z : X × V =>
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • z.1)) z.2))
    (hPhase : ∀ a, Measurable (B a))
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x)
    (hCov : ∀ (g : G) a x, B (g • a) x = B a (g⁻¹ • x)) :
    ∃! W : (Multiplicative A ⋊[wignerTranslationAut A G] G) →*
        (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ),
      ∀ k (f : Lp V 2 μ),
        ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f) := by
  sorry

end Coelestis.QuantumFieldTheory
