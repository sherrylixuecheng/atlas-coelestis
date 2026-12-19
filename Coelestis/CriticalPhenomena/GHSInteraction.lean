import Coelestis.CriticalPhenomena.GHSMomentCone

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
  have eq : ghsFour (ghsField h) = fun q => ∑ i, h i * ghsT (q i) := by
    funext q
    simp only [ghsFour, ghsField, ghsT, mul_add, Finset.sum_add_distrib]
  rw [eq]
  exact ghs_sum (fun i q => h i * ghsT (q i)) fun i =>
    ghs_mul (ghs_const _ (hh i)) (ghs_site i ghsT ⟨1,0,0,0,fun _ => by simp⟩)

/-- Orthogonality removes mixed-coordinate bonds, even for nonuniform graphs. -/
theorem ghs_bond_multiplier (i j : V) :
    ghsPreserves (ghsFour (fun s => ghsSpin (s i) * ghsSpin (s j))) := by
  have atom (p : GHSCell → ℝ) (hp : ghsLocalPower p) :
      ghsPreserves (fun q : V → GHSCell => p (q i) * p (q j)) :=
    ghs_mul (ghs_site i p hp) (ghs_site j p hp)
  have he : ghsFour (fun s : V → Bool => ghsSpin (s i) * ghsSpin (s j)) =
      fun q => (1/4 : ℝ) * ((ghsT (q i) * ghsT (q j) + ghsU (q i) * ghsU (q j)) +
        (ghsV (q i) * ghsV (q j) + ghsW (q i) * ghsW (q j))) := by
    funext q
    unfold ghsFour ghsT ghsU ghsV ghsW
    ring
  rw [he]
  exact ghs_mul (ghs_const _ (by norm_num : (0:ℝ) ≤ 1/4))
    (ghs_add (ghs_add (atom ghsT ⟨1,0,0,0,fun _ => by simp⟩)
      (atom ghsU ⟨0,1,0,0,fun _ => by simp⟩))
      (ghs_add (atom ghsV ⟨0,0,1,0,fun _ => by simp⟩)
        (atom ghsW ⟨0,0,0,1,fun _ => by simp⟩)))

/-- The complete four-replica Gibbs weight preserves all mixed moments. -/
theorem ghs_weight_multiplier (J : V → V → ℝ) (h d : V → ℝ) (t : ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t) :
    ghsPreserves (fun q => Real.exp (ghsFour
      (fun s => ghsLogWeight J h s + t * ghsField d s) q)) := by
  apply ghs_exp
  let p := fun (i j : V) (q : V → GHSCell) =>
    J i j * ghsFour (fun s => ghsSpin (s i) * ghsSpin (s j)) q
  have hp : ghsPreserves (fun q => ∑ i, ∑ j, p i j q) :=
    ghs_sum (fun i q => ∑ j, p i j q) fun i =>
      ghs_sum (p i) fun j => ghs_mul (ghs_const _ (hJ i j)) (ghs_bond_multiplier i j)
  have he : ghsFour (fun s => ghsLogWeight J h s + t * ghsField d s) =
      fun q => ((∑ i, ∑ j, p i j q) + ghsFour (ghsField h) q) + t * ghsFour (ghsField d) q := by
    funext q
    simp only [ghsFour, ghsLogWeight, p, mul_add, Finset.sum_add_distrib]
    ring
  change ghsPreserves (ghsFour _)
  rw [he]
  exact ghs_add (ghs_add hp (ghs_field_multiplier h hh))
    (ghs_mul (ghs_const _ ht) (ghs_field_multiplier d hd))

end Coelestis.CriticalPhenomena
