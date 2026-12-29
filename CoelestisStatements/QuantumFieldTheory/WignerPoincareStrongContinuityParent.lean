import CoelestisStatements.QuantumFieldTheory.WignerPoincareLpRepresentation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# QF-02 · Strong continuity of the inhomogeneous Wigner orbit action

A measurable section and jointly measurable orbit action, stabilizer action and
translation pairing give Borel orbit maps in the separable L² norm. Haar
Steinhaus then gives strong continuity for the full semidirect product. The
statement supplies the invariant orbit measure and locally compact group
topology. It does not construct physical Poincaré orbits or their little groups,
or prove irreducibility or exhaustion.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Pointwise

namespace Coelestis.QuantumFieldTheory

local notation "WignerGroup(" A "," G ")" => (Multiplicative A ⋊[wignerTranslationAut A G] G)

/-- The Wigner cocycle associated with a measurable section is jointly measurable. -/
theorem wigner_orbit_cocycle_measurable {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (hSection : Measurable boost)
    (hAction : Measurable fun z : G × X => z.1 • z.2) :
    Measurable (fun z : G × X => wignerOrbitCocycle o boost hBoost z.1 z.2) := by
  sorry

/-- In a separable normed space, a fixed Borel orbit of an isometric representation
is continuous on a locally compact Hausdorff group. -/
theorem wigner_continuous_of_measurable_isometric_orbit {K E : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (W : K →* (E ≃ₗᵢ[ℂ] E)) (f : E) (hOrbit : Measurable fun k : K => W k f) :
    Continuous (fun k : K => W k f) := by
  sorry

/-- A jointly measurable inhomogeneous Wigner formula makes each L² orbit Borel
measurable in the norm topology. -/
theorem wigner_poincare_lp_orbit_measurable {A G X V : Type*}
    [AddCommGroup A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace WignerGroup(A, G)] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (μ : Measure X) [SFinite μ] [SeparableSpace (Lp V 2 μ)]
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (W : WignerGroup(A, G) →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ))
    (hFormula : ∀ k (f : Lp V 2 μ),
      ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f))
    (hShift : Measurable fun z : WignerGroup(A, G) × X => z.1.right⁻¹ • z.2)
    (hPhase : Measurable fun z : WignerGroup(A, G) × X => B z.1.left.toAdd z.2)
    (hFiber : Measurable fun z : (WignerGroup(A, G) × X) × V =>
      ρ (wignerOrbitCocycle o boost hBoost z.1.1.right (z.1.1.right⁻¹ • z.1.2)) z.2)
    (f : Lp V 2 μ) :
    @Measurable WignerGroup(A, G) (Lp V 2 μ) _ (borel _) (fun k => W k f) := by
  sorry

/-- The unique L² representation given by the measurable Wigner formula is strongly
continuous on the entire semidirect product. The section need only be measurable. -/
theorem wigner_poincare_lp_representation_strongly_continuous {A G X V : Type*}
    [AddCommGroup A] [MeasurableSpace A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    [TopologicalSpace WignerGroup(A, G)] [IsTopologicalGroup WignerGroup(A, G)]
    [T2Space WignerGroup(A, G)] [LocallyCompactSpace WignerGroup(A, G)]
    [MeasurableSpace WignerGroup(A, G)] [BorelSpace WignerGroup(A, G)]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure X) [SFinite μ] [SeparableSpace (Lp V 2 μ)]
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hSection : Measurable boost)
    (hAction : Measurable fun z : G × X => z.1 • z.2)
    (hEval : Measurable fun z : MulAction.stabilizer G o × V => ρ z.1 z.2)
    (hPair : Measurable fun z : A × X => B z.1 z.2)
    (hLeft : Measurable fun k : WignerGroup(A, G) => k.left.toAdd)
    (hRight : Measurable fun k : WignerGroup(A, G) => k.right)
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x)
    (hCov : ∀ (g : G) a x, B (g • a) x = B a (g⁻¹ • x)) :
    ∃! W : WignerGroup(A, G) →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ),
      (∀ k (f : Lp V 2 μ),
        ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f)) ∧
      ∀ f : Lp V 2 μ, Continuous (fun k : WignerGroup(A, G) => W k f) := by
  sorry

end Coelestis.QuantumFieldTheory
