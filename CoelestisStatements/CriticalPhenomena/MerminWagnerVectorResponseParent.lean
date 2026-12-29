import CoelestisStatements.CriticalPhenomena.MerminWagnerCartesianRotationParent
import Mathlib.Analysis.Matrix.Order

/-!
# CP-11 · Boundary-stable full vector magnetization

The three Cartesian pressure probes have the same unperturbed pressure.
The original boundary term and the small vector field are a common
subextensive perturbation for all three probes. The Gibbs secants then
identify every component of the actual vector magnetization.
-/

set_option autoImplicit false
open Filter Set Matrix
open scoped Matrix BigOperators Topology Matrix.Norms.L2Operator MatrixOrder

namespace Coelestis.CriticalPhenomena

/-- The vector field contributes a real linear combination of the three
signed total-spin observables. -/
noncomputable def mwVectorFieldCorrection {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    (f : Fin 3 → ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  B - ∑ a, (f a : ℂ) • mwCartesianObservable q σ a

/-- A real Cartesian field and Hermitian boundary term give a Hermitian Hamiltonian. -/
theorem mw_vector_field_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian) (f : Fin 3 → ℝ) :
    (mwFiniteRangeHamiltonian q s J σ 0 + mwVectorFieldCorrection q σ B f).IsHermitian := by
  sorry

/-- The three actual Gibbs magnetizations in the vector-field Hamiltonian. -/
noncomputable def mwVectorGibbsMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ)
    {B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hB : B.IsHermitian)
    (β : ℝ) (f : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  mwBoundaryGibbsMean (mw_vector_field_hermitian q s J σ hB f) β (mwCartesianObservable q σ a) /
    (Fintype.card V : ℝ)

/-- Joint thermodynamic and vector zero-field response under arbitrary
Hermitian boundary terms of subextensive Euclidean operator norm. -/
def mwVectorStableResponse {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (s : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
    ∀ (B : ∀ n, Matrix (V (k n) → Fin (q + 1)) (V (k n) → Fin (q + 1)) ℂ)
      (hB : ∀ n, (B n).IsHermitian),
      Tendsto (fun n => ‖B n‖ / (Fintype.card (V (k n)) : ℝ)) atTop (𝓝 0) →
      ∀ f : ℕ → Fin 3 → ℝ, Tendsto f atTop (𝓝 0) →
        Tendsto (fun n => mwVectorGibbsMagnetization q (s (k n)) J (σ (k n)) (hB n) β (f n))
          atTop (𝓝 0)

/-- The operator norm of the signed total-spin observable is at most
the sum of the absolute profile weights times the square root of the spin Casimir. -/
theorem mw_cartesian_observable_norm_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) :
    ‖mwCartesianObservable q σ a‖ ≤ Real.sqrt (mwHigherSpinCasimir q) * ∑ x, |σ x| := by
  sorry

/-- The actual three-component response vanishes jointly with a weak vector
field if the longitudinal reference pressure is differentiable at zero with zero derivative. -/
theorem mw_finite_range_vector_stable_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (s : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (hσ : ∀ n x, |σ n x| ≤ 1) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (s n) J (σ n) β b) atTop (𝓝 (F b)))
    (hZero : HasDerivAt F 0 0) : mwVectorStableResponse q s J σ β := by
  sorry

/-- Full uniform-source vector response on finite-range periodic rings. -/
theorem mw_uniform_ring_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (n + 1)) q
      (fun n x a => x + (r a : ZMod (n + 1))) J (fun _ _ => 1) β := by
  sorry

/-- Full uniform-source vector response on finite-range periodic square tori. -/
theorem mw_uniform_square_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (n + 1) × ZMod (n + 1)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J (fun _ _ => 1) β := by
  sorry

/-- Full checkerboard vector response on even finite-range periodic rings. -/
theorem mw_staggered_ring_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (n + 1))) q
      (fun n x a => x + (r a : ZMod (2 * (n + 1)))) J
      (fun n => mwEvenRingSign ⟨n + 1, rfl⟩) β := by
  sorry

/-- Full checkerboard vector response on even finite-range periodic square tori. -/
theorem mw_staggered_square_vector_stable_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    mwVectorStableResponse (V := fun n => ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J
      (fun n => mwEvenSquareSign ⟨n + 1, rfl⟩) β := by
  sorry

end Coelestis.CriticalPhenomena
