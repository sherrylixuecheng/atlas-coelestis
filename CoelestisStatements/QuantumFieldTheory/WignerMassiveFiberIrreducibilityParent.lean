import CoelestisStatements.QuantumFieldTheory.WignerLittleGroupHaarParent
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# QF-02 · Irreducibility on the future massive shell with an SU(2) fiber

The stabilizer of a fixed chart point is the conjugate by its standard
boost of the rest copy of SU(2). Its left action changes the output fiber
without moving the inverse-displaced momentum argument. The spectral
projection result, two Haar–Fubini arguments and irreducibility of the
rest fiber then exclude nontrivial closed invariant subspaces.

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


/-- The actual massive Wigner formula induced from a strongly continuous
irreducible SU(2) action has only trivial closed invariant subspaces. -/
theorem wigner_massive_fiber_closed_submodule_irreducible {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    [DistribMulAction Spin A] [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : Continuous b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
    (hInclude : ∀ h : MulAction.stabilizer Spin (0 : V3), (includeSpin h).val = h.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ)
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost
          (ρ.comp includeSpin) k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp V 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp V 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  sorry

end Coelestis.QuantumFieldTheory
