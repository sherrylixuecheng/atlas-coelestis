import CoelestisStatements.QuantumFieldTheory.WignerSectionEquivalence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# QF-02 · Independence of the Wigner section on L²

A pointwise complex linear isometric equivalence with jointly
measurable action and inverse defines a complex linear isometric
equivalence on square-integrable sections. Apply this construction
to a change of Wigner section. For a measure-preserving orbit action,
the pointwise intertwining identity then gives unitary equivalence
of the two homogeneous induced representations on the same L² space.

The invariant measure, measurable fiber actions, and realizations of
the induced maps are hypotheses. The result does not classify little
groups or prove continuity of a specific induced representation.
For the setting see Wigner, Annals of Mathematics 40 (1939), 149–204.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- A jointly measurable fiber isometry with a jointly measurable
inverse acts on the corresponding L² space. -/
theorem wigner_lp_fiber_equivalence (μ : Measure X) (F : X → V ≃ₗᵢ[ℂ] V)
    (hF : Measurable (fun z : X × V => F z.1 z.2))
    (hInv : Measurable (fun z : X × V => (F z.1).symm z.2)) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ, ∀ f : Lp V 2 μ,
      ⇑(U f) =ᵐ[μ] fun x => F x (f x) := by
  sorry

/-- A measurable change of orbit section intertwines the induced
homogeneous actions on L². -/
theorem wigner_section_lp_equivalence {G : Type*} [Group G] [MulAction G X]
    (μ : Measure X) (o : X) (s t : X → G)
    (hs : ∀ x, s x • o = x) (ht : ∀ x, t x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (Ws Wt : G →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hS : ∀ g (f : Lp V 2 μ), ⇑(Ws g f) =ᵐ[μ] wignerInducedMap o s hs ρ g (⇑f))
    (hT : ∀ g (f : Lp V 2 μ), ⇑(Wt g f) =ᵐ[μ] wignerInducedMap o t ht ρ g (⇑f))
    (hChange : Measurable (fun z : X × V => ρ (wignerSectionChange o s t hs ht z.1) z.2))
    (hChangeInv : Measurable (fun z : X × V => (ρ (wignerSectionChange o s t hs ht z.1)).symm z.2)) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ,
      (∀ f : Lp V 2 μ, ⇑(U f) =ᵐ[μ] fun x => ρ (wignerSectionChange o s t hs ht x) (f x)) ∧
      ∀ g (f : Lp V 2 μ), U (Ws g f) = Wt g (U f) := by
  sorry

end Coelestis.QuantumFieldTheory
