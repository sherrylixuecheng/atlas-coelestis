import CoelestisStatements.CriticalPhenomena.MerminWagnerAnchoredPressureParent

/-!
# CP-11 · Open checkerboard boxes without a parity restriction

Deleting every wrap bond realizes the open integer chain or rectangle.
The cut correction has subextensive Euclidean operator norm when the sides
diverge. The common anchored pressure limit therefore controls the actual
open-boundary vector Gibbs magnetization at either side parity.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- Delete bonds whose integer endpoints leave either coordinate interval
of an open rectangle with independently chosen lengths. -/
def mwOpenRectangleCut (m n : ℕ) [NeZero m] [NeZero n] (r : ℤ × ℤ) : Finset (ZMod m × ZMod n) :=
  ((mwOpenRingCut m r.1).product Finset.univ) ∪ (Finset.univ.product (mwOpenRingCut n r.2))

/-- Actual open-chain vector magnetization in the anchored alternating source. -/
noncomputable def mwAnchoredOpenRingMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    {B : Matrix (ZMod L → Fin (q + 1)) (ZMod L → Fin (q + 1)) ℂ} (hB : B.IsHermitian)
    (β : ℝ) (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s (x : ZMod L) (a : D) := x + (r a : ZMod L)
  let hCut := mw_cut_bond_boundary_hermitian q s J (fun a => mwOpenRingCut L (r a))
  mwVectorGibbsMagnetization q s J mwAnchoredRingSign (hB.add hCut) β f

/-- Actual open-rectangle vector magnetization in the anchored checkerboard source. -/
noncomputable def mwAnchoredOpenRectangleMagnetization {D : Type*} [Fintype D]
    (m n : ℕ) [NeZero m] [NeZero n] (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    {B : Matrix ((ZMod m × ZMod n) → Fin (q + 1)) ((ZMod m × ZMod n) → Fin (q + 1)) ℂ}
    (hB : B.IsHermitian) (β : ℝ) (f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s (x : ZMod m × ZMod n) (a : D) := mwFiniteRangeRectangleShift (r a) x
  let hCut := mw_cut_bond_boundary_hermitian q s J (fun a => mwOpenRectangleCut m n (r a))
  mwVectorGibbsMagnetization q s J mwAnchoredRectangleSign (hB.add hCut) β f

/-- Deleting rectangle wraps has an operator norm bound with a separate
transverse length for each seam. -/
theorem mw_open_rectangle_boundary_opNorm_bound {D : Type*} [Fintype D] (m n : ℕ)
    [NeZero m] [NeZero n] (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) :
    ‖mwCutBondBoundary q
      (fun (x : ZMod m × ZMod n) a => mwFiniteRangeRectangleShift (r a) x) J
      (fun a => mwOpenRectangleCut m n (r a))‖ ≤
        (3 * mwHigherSpinCasimir q) * ∑ a, |J a| *
          ((r a).1.natAbs * n + (r a).2.natAbs * m : ℕ) := by
  sorry

/-- Open chains of arbitrary parity have vanishing alternating vector
magnetization in the joint weak-field and thermodynamic limit. -/
theorem mw_anchored_open_ring_vector_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop)
    (B : ∀ n, Matrix (ZMod (L n + 1) → Fin (q + 1)) (ZMod (L n + 1) → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian)
    (hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n + 1)) : ℝ)) atTop (𝓝 0))
    (f : ℕ → Fin 3 → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => mwAnchoredOpenRingMagnetization (L n + 1) q J r (hB n) β (f n))
      atTop (𝓝 0) := by
  sorry

/-- Open rectangles of arbitrary side parities have vanishing checkerboard
vector magnetization when both side lengths independently diverge. -/
theorem mw_anchored_open_rectangle_vector_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) (L W : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) (hW : Tendsto W atTop atTop)
    (B : ∀ n, Matrix ((ZMod (L n + 1) × ZMod (W n + 1)) → Fin (q + 1))
      ((ZMod (L n + 1) × ZMod (W n + 1)) → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian)
    (hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n + 1) × ZMod (W n + 1)) : ℝ))
      atTop (𝓝 0))
    (f : ℕ → Fin 3 → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => mwAnchoredOpenRectangleMagnetization (L n + 1) (W n + 1) q J r (hB n) β (f n))
      atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
