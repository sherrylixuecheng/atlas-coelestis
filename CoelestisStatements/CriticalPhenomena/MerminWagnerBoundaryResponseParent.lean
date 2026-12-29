import CoelestisStatements.CriticalPhenomena.MerminWagnerFixedFieldLimitParent
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# CP-11 · Boundary-stable zero-field Gibbs response

Field-independent Hermitian changes of subextensive Euclidean operator norm
preserve the pointwise pressure limit. The field couples to the same
observable after perturbation. Finite Gibbs secants at fixed auxiliary
fields then control the actual magnetization along joint zero-field and
thermodynamic limits.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- The perturbed Hamiltonian remains Hermitian at every field. -/
theorem mw_boundary_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (b : ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) :
    (mwFiniteRangeHamiltonian q shift J σ b + B).IsHermitian := by
  sorry

/-- Real Gibbs expectation in the spectral basis of a finite Hamiltonian. -/
noncomputable def mwBoundaryGibbsMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) : ℝ :=
  (mwAverage (mwQuantumWeights hH β)
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm X)).re

/-- Normalized log partition after a field-independent Hermitian boundary term. -/
noncomputable def mwBoundaryPressure {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β b : ℝ) : ℝ :=
  Real.log (mwQuantumPartition (mw_boundary_hermitian q shift J σ b hB) β) / (Fintype.card V : ℝ)

/-- Actual longitudinal Gibbs magnetization in the perturbed Hamiltonian. -/
noncomputable def mwBoundaryMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β b : ℝ) : ℝ :=
  mwBoundaryGibbsMean (mw_boundary_hermitian q shift J σ b hB) β
    (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)) / (Fintype.card V : ℝ)

/-- Joint zero-field and volume response under every subextensive,
field-independent Hermitian boundary perturbation. -/
def mwBoundaryStableResponse {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) : Prop :=
  ∀ (B : ∀ n, Matrix (V n → Fin (q + 1)) (V n → Fin (q + 1)) ℂ)
    (hB : ∀ n, (B n).IsHermitian),
    Tendsto (fun n => ‖B n‖ / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) →
    ∀ (k : ℕ → ℕ) (b : ℕ → ℝ), Tendsto k atTop atTop → Tendsto b atTop (𝓝 0) →
      Tendsto (fun n => mwBoundaryMagnetization q (shift (k n)) J (σ (k n)) (hB (k n)) β (b n))
        atTop (𝓝 0)

/-- Exact finite Gibbs log partitions are Lipschitz in the Euclidean
operator norm even for noncommuting Hermitian Hamiltonians. -/
theorem mw_log_partition_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (β : ℝ) :
    |Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β)| ≤
      |β| * ‖A - B‖ := by
  sorry

/-- The Gibbs magnetization after a field-independent Hermitian perturbation
still bounds both pressure secants. -/
theorem mw_boundary_pressure_secants {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (β x y : ℝ) :
    let f := mwBoundaryPressure q shift J σ hB β
    let m := mwBoundaryMagnetization q shift J σ hB β
    β * (y - x) * m x ≤ f y - f x ∧ f y - f x ≤ β * (y - x) * m y := by
  sorry

/-- Fixed secants also squeeze finite responses at moving fields tending to a
differentiability point of the limiting pressure. -/
theorem mw_moving_fields_secants_limit {p m : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {d : ℝ}
    (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (F x)))
    (hSec : ∀ n x y, x < y → m n x ≤ slope (p n) x y ∧ slope (p n) x y ≤ m n y)
    (hd : HasDerivAt F d 0) (k : ℕ → ℕ) (b : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => m (k n) (b n)) atTop (𝓝 d) := by
  sorry

/-- Differentiability at zero of the actual reference pressure gives joint
zero-field magnetization vanishing for every subextensive boundary term. -/
theorem mw_finite_range_boundary_stable_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (shift n) J (σ n) β b)
      atTop (𝓝 (F b))) (hZero : HasDerivAt F 0 0) :
    mwBoundaryStableResponse q shift J σ β := by
  sorry

/-- Boundary-independent zero-field response of the uniformly sourced ring. -/
theorem mw_uniform_ring_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (n + 1)) q
      (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β := by
  sorry

/-- Boundary-independent zero-field response of the uniformly sourced square torus. -/
theorem mw_uniform_square_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β := by
  sorry

/-- Boundary-independent zero-field response of the checkerboard even ring. -/
theorem mw_staggered_ring_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (2 * (n + 1))) q
      (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
      (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β := by
  sorry

/-- Boundary-independent zero-field response of the checkerboard even square torus. -/
theorem mw_staggered_square_boundary_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwBoundaryStableResponse (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
      (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β := by
  sorry

end Coelestis.CriticalPhenomena
