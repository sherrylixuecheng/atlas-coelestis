import CoelestisStatements.CriticalPhenomena.MerminWagnerBoundaryResponseParent
import Mathlib.Analysis.Matrix.Order

/-!
# CP-11 · Deleting the periodic seams gives open boundaries

The operator norm of an isotropic spin bond is bounded independently of
the volume. On a ring only a bounded number of bonds per displacement wrap;
on a square the wrapped bonds are bounded by the two seam lengths.
The explicit Hermitian cut correction cancels exactly these exchange terms.
-/

set_option autoImplicit false
open Filter Set Matrix CertifiedGaps
open scoped BigOperators Topology Matrix.Norms.L2Operator MatrixOrder

namespace Coelestis.CriticalPhenomena

/-- The isotropic spin bond without its exchange coefficient. -/
noncomputable def mwOpenBoundaryBond {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (x y : V) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  mwHigherSpinSite x (mwHigherSpinX q) * mwHigherSpinSite y (mwHigherSpinX q) +
  mwHigherSpinSite x (mwHigherSpinY q) * mwHigherSpinSite y (mwHigherSpinY q) +
  mwHigherSpinSite x (mwHigherSpinZ q) * mwHigherSpinSite y (mwHigherSpinZ q)

/-- Cancel the periodic exchange terms listed by their source and displacement. -/
noncomputable def mwCutBondBoundary {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ∑ a, ∑ x ∈ cut a, (J a : ℂ) • mwOpenBoundaryBond q x (shift x a)

/-- Sources whose displaced integer representative exits the open interval. -/
def mwOpenRingCut (L : ℕ) [NeZero L] (r : ℤ) : Finset (ZMod L) :=
  Finset.univ.filter (fun x => ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (L : ℤ)))

/-- Sources whose displacement exits the open square in either coordinate. -/
def mwOpenSquareCut (L : ℕ) [NeZero L] (r : ℤ × ℤ) : Finset (ZMod L × ZMod L) :=
  ((mwOpenRingCut L r.1).product Finset.univ) ∪ (Finset.univ.product (mwOpenRingCut L r.2))


/-- Deleting any prescribed finite set of real exchange bonds is a Hermitian perturbation. -/
theorem mw_cut_bond_boundary_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    (mwCutBondBoundary q shift J cut).IsHermitian := by
  sorry

/-- The actual open ring Gibbs magnetization after cancelling all wraps. -/
noncomputable def mwOpenRingMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ZMod L → ℝ) (β b : ℝ) : ℝ :=
  let shift (x : ZMod L) (a : D) := x + (r a : ZMod L)
  mwBoundaryMagnetization q shift J σ
    (mw_cut_bond_boundary_hermitian q shift J (fun a => mwOpenRingCut L (r a))) β b

/-- The actual open square Gibbs magnetization after cancelling all wraps. -/
noncomputable def mwOpenSquareMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (σ : ZMod L × ZMod L → ℝ) (β b : ℝ) : ℝ :=
  let shift (x : ZMod L × ZMod L) (a : D) := mwFiniteRangeSquareShift (r a) x
  mwBoundaryMagnetization q shift J σ
    (mw_cut_bond_boundary_hermitian q shift J (fun a => mwOpenSquareCut L (r a))) β b


/-- Adding the cut correction gives exactly the Hamiltonian with deleted
exchange coefficients, leaving the original longitudinal field. -/
theorem mw_cut_bond_hamiltonian_eq {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V)
    (σ : V → ℝ) (b : ℝ) :
    mwFiniteRangeHamiltonian q shift J σ b + mwCutBondBoundary q shift J cut =
      mwWeightedSignedHamiltonian Prod.fst (fun e : V × D => shift e.1 e.2)
        (fun e => if e.1 ∈ cut e.2 then 0 else J e.2) σ b
        (fun i => mwHigherSpinSite i (mwHigherSpinX q))
        (fun i => mwHigherSpinSite i (mwHigherSpinY q))
        (fun i => mwHigherSpinSite i (mwHigherSpinZ q)) := by
  sorry

/-- For arbitrary-spin finite-range rings the Euclidean operator norm of
the open-boundary correction is uniformly bounded by the exchange seam cost. -/
theorem mw_open_ring_boundary_opNorm_bound {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) :
    ‖mwCutBondBoundary q (fun (x : ZMod L) a => x + (r a : ZMod L)) J
      (fun a => mwOpenRingCut L (r a))‖ ≤
        (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).natAbs := by
  sorry

/-- On a square of side length `L`, deleting all periodic wraps has
Euclidean operator norm controlled by the two directional seam lengths. -/
theorem mw_open_square_boundary_opNorm_bound {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) :
    ‖mwCutBondBoundary q (fun (x : ZMod L × ZMod L) a => mwFiniteRangeSquareShift (r a) x) J
      (fun a => mwOpenSquareCut L (r a))‖ ≤
        ((3 * mwHigherSpinCasimir q) * ∑ a, |J a| * ((r a).1.natAbs + (r a).2.natAbs : ℕ)) * L := by
  sorry

/-- The actual open chain has the zero-field joint limit whenever the
reference periodic family has boundary-stable response. -/
theorem mw_open_ring_joint_zero_field {D : Type*} [Fintype D] (L : ℕ → ℕ)
    [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ∀ n, ZMod (L n) → ℝ) (β : ℝ)
    (hStable : mwBoundaryStableResponse (V := fun n => ZMod (L n)) q
      (fun n x a => x + (r a : ZMod (L n))) J σ β)
    (k : ℕ → ℕ) (b : ℕ → ℝ) (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => mwOpenRingMagnetization (L (k n)) q J r (σ (k n)) β (b n)) atTop (𝓝 0) := by
  sorry

/-- The actual open square has the zero-field joint limit whenever the
reference periodic family has boundary-stable response. -/
theorem mw_open_square_joint_zero_field {D : Type*} [Fintype D] (L : ℕ → ℕ)
    [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (σ : ∀ n, ZMod (L n) × ZMod (L n) → ℝ) (β : ℝ)
    (hStable : mwBoundaryStableResponse (V := fun n => ZMod (L n) × ZMod (L n)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J σ β)
    (k : ℕ → ℕ) (b : ℕ → ℝ) (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => mwOpenSquareMagnetization (L (k n)) q J r (σ (k n)) β (b n)) atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
