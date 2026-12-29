import CoelestisStatements.CriticalPhenomena.MerminWagnerStaggeredPressureLimitParent
import Mathlib.Analysis.Convex.Deriv

/-!
# CP-11 · Fixed-field magnetization at differentiable thermodynamic pressures

The lower and upper finite-volume Gibbs secants squeeze the signed response
at a differentiability point of the limiting pressure. The limiting pressure
is convex, so its exceptional fields form a countable set. Apply this to the
actual uniform and checkerboard Gibbs Hamiltonians on rings and square tori.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- Gibbs magnetization of the actual finite-range Hamiltonian, using its
canonical Hermiticity witness. -/
noncomputable def mwGibbsFieldMagnetization {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) : ℝ :=
  mwFiniteRangeMagnetization q shift J σ β b (mw_finite_range_hermitian q shift J σ b)

/-- The joint pressure and magnetization conclusions for a periodic family. -/
def mwThermodynamicFieldResponse (p m : ℕ → ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ b, Tendsto (fun n => p n b) atTop (𝓝 (F b))) ∧
    ConvexOn ℝ univ F ∧ {b | ¬ DifferentiableAt ℝ F b}.Countable ∧
    (∀ b, DifferentiableAt ℝ F b →
      Tendsto (fun n => m n b) atTop (𝓝 (deriv F b / β))) ∧
    HasDerivAt F 0 0 ∧ Tendsto (fun n => m n 0) atTop (𝓝 0) ∧
    Tendsto (fun b => deriv F b / β) (𝓝[{b | DifferentiableAt ℝ F b}] 0) (𝓝 0)

/-- Two-sided secant bounds identify the limit of an approximating slope
at each differentiability point of the pointwise pressure limit. -/
theorem mw_secants_force_response_limit {p : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {m : ℕ → ℝ}
    {b d : ℝ} (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (F x)))
    (hLeft : ∀ n x, x < b → slope (p n) x b ≤ m n)
    (hRight : ∀ n y, b < y → m n ≤ slope (p n) b y)
    (hd : HasDerivAt F d b) : Tendsto m atTop (𝓝 d) := by
  sorry

/-- A finite real convex pressure has at most countably many fields
where its two one-sided derivatives do not agree. -/
theorem mw_convex_pressure_countable_exceptions {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) :
    {b | ¬ DifferentiableAt ℝ F b}.Countable := by
  sorry

/-- Pointwise pressure convergence to a pressure differentiable at zero
implies the fixed-field Gibbs response wherever the pressure is differentiable. -/
theorem mw_finite_range_thermodynamic_field_response
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {D : Type*} [Fintype D] (q : ℕ) (shift : ∀ n, V n → D → V n) (J : D → ℝ)
    (σ : ∀ n, V n → ℝ) (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ)
    (hP : ∀ b, Tendsto (fun n => mwFiniteRangePressure q (shift n) J (σ n) β b)
      atTop (𝓝 (F b))) (hZero : HasDerivAt F 0 0) :
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  sorry

/-- The fixed uniform field response of finite-range periodic quantum rings. -/
theorem mw_uniform_ring_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (n + 1)) (a : D) := x + (r a : ZMod (n + 1))
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (fun _ => 1) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (fun _ => 1) β) β := by
  sorry

/-- The fixed uniform field response of finite-range periodic quantum square tori. -/
theorem mw_uniform_square_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (n + 1) × ZMod (n + 1)) (a : D) := mwFiniteRangeSquareShift (r a) x
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (fun _ => 1) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (fun _ => 1) β) β := by
  sorry

/-- The fixed checkerboard field response of finite-range even periodic quantum rings. -/
theorem mw_staggered_ring_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (2 * (n + 1))) (a : D) := x + (r a : ZMod (2 * (n + 1)))
    let σ (n : ℕ) := @mwEvenRingSign (2 * (n + 1)) ⟨n + 1, rfl⟩
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  sorry

/-- The fixed checkerboard field response of finite-range even periodic quantum square tori. -/
theorem mw_staggered_square_thermodynamic_field_response {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (β : ℝ) (hβ : 0 < β) :
    let shift (n : ℕ) (x : ZMod (2 * (n + 1)) × ZMod (2 * (n + 1))) (a : D) :=
      mwFiniteRangeSquareShift (r a) x
    let σ (n : ℕ) := @mwEvenSquareSign (2 * (n + 1)) ⟨n + 1, rfl⟩
    mwThermodynamicFieldResponse
      (fun n => mwFiniteRangePressure q (shift n) J (σ n) β)
      (fun n => mwGibbsFieldMagnetization q (shift n) J (σ n) β) β := by
  sorry

end Coelestis.CriticalPhenomena
