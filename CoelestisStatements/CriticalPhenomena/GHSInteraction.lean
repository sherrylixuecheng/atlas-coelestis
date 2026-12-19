import CoelestisStatements.CriticalPhenomena.GHSMomentCone

/-!
# CP-20 · Four-replica transform for a finite ferromagnet

J is an ordered array of nonnegative bond weights, counting each edge
once or splitting its coupling between orientations. Diagonal terms
only shift the energy. The four signed coordinates are mutually
orthogonal with squared length four. Single-spin fields only couple to T.
The four-replica orthogonal transform writes the ferromagnetic interaction as
a multiplier that preserves nonnegativity of mixed moments.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev GHSQuad (I : Type*) := (I → Bool) × (I → Bool) × (I → Bool) × (I → Bool)

def ghsPack : GHSQuad V ≃ (V → GHSCell) where
  toFun s i := (s.1 i, s.2.1 i, s.2.2.1 i, s.2.2.2 i)
  invFun q := ((fun i => (q i).1), (fun i => (q i).2.1),
    (fun i => (q i).2.2.1), (fun i => (q i).2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def ghsField (h : V → ℝ) (s : V → Bool) : ℝ :=
  ∑ i, h i * ghsSpin (s i)

noncomputable def ghsLogWeight (J : V → V → ℝ) (h : V → ℝ) (s : V → Bool) : ℝ :=
  (∑ i, ∑ j, J i j * (ghsSpin (s i) * ghsSpin (s j))) + ghsField h s

noncomputable def ghsFour (f : (V → Bool) → ℝ) (q : V → GHSCell) : ℝ :=
  f (fun i => (q i).1) + f (fun i => (q i).2.1) +
    f (fun i => (q i).2.2.1) + f (fun i => (q i).2.2.2)

/-- Nonnegative fields become nonnegative T coefficients. -/
theorem ghs_field_multiplier (h : V → ℝ) (hh : ∀ i, 0 ≤ h i) :
    ghsPreserves (ghsFour (ghsField h)) := by
  sorry

/-- Orthogonality removes mixed-coordinate bonds, even for nonuniform graphs. -/
theorem ghs_bond_multiplier (i j : V) :
    ghsPreserves (ghsFour (fun s => ghsSpin (s i) * ghsSpin (s j))) := by
  sorry

/-- The complete four-replica Gibbs weight preserves all mixed moments. -/
theorem ghs_weight_multiplier (J : V → V → ℝ) (h d : V → ℝ) (t : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t) :
    ghsPreserves (fun q => Real.exp (ghsFour
      (fun s => ghsLogWeight J h s + t * ghsField d s) q)) := by
  sorry

end Coelestis.CriticalPhenomena
