import CoelestisStatements.CriticalPhenomena.MerminWagnerFiniteRangeParent
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# CP-11 · Zero-field thermodynamic pressure response

The Gibbs partition uses the actual finite-volume Hamiltonian spectrum.
A finite Gibbs tangent inequality follows by Jensen's inequality in two
eigenbases. Secants at zero are squeezed by the joint finite-volume
magnetization limit when the normalized pressures converge pointwise.
-/

set_option autoImplicit false
open Matrix Filter Set
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- Exact finite Gibbs partition function in the energy eigenbasis. -/
noncomputable def mwQuantumPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-β * hH.eigenvalues i)

/-- Gibbs weights associated with the exact finite partition function. -/
noncomputable def mwQuantumWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-β * hH.eigenvalues i) / mwQuantumPartition hH β

/-- The Gibbs tangent inequality for two finite Hermitian Hamiltonians.
The second matrix can fail to commute with the first. -/
theorem mw_quantum_log_partition_tangent {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (β : ℝ) :
    let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary).symm
    (-β) * (mwAverage (mwQuantumWeights hA β) (C (B - A))).re ≤
      Real.log (mwQuantumPartition hB β) - Real.log (mwQuantumPartition hA β) := by
  sorry

/-- Log Gibbs partition function per site of the concrete signed-source
finite-range Heisenberg system. -/
noncomputable def mwFiniteRangePressure {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) : ℝ :=
  Real.log (mwQuantumPartition (mw_finite_range_hermitian q shift J σ b) β) /
    (Fintype.card V : ℝ)

/-- The two finite Gibbs expectations bound the pressure difference even
when the signed longitudinal source does not commute with the exchange. -/
theorem mw_finite_range_pressure_secants {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β x y : ℝ) :
    let f := mwFiniteRangePressure q shift J σ β
    let m := fun b => mwFiniteRangeMagnetization q shift J σ β b (mw_finite_range_hermitian q shift J σ b)
    β * (y - x) * m x ≤ f y - f x ∧ f y - f x ≤ β * (y - x) * m y := by
  sorry

/-- The pressure limit in a neighborhood of zero for the weighted ring is differentiable
at zero source with derivative zero. -/
theorem mw_finite_range_ring_pressure_zero_derivative {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, (ZMod (N n + 1)) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hPressure : ∀ b, |b| < ρ → Tendsto (fun n => mwFiniteRangePressure q
      (fun (x : ZMod (N n + 1)) j => x + (r j : ZMod (N n + 1))) J (σ n) β b) atTop (𝓝 (F b))) :
    HasDerivAt F 0 0 := by
  sorry

/-- The pressure limit in a neighborhood of zero for the weighted square is differentiable
at zero source with derivative zero. -/
theorem mw_finite_range_square_pressure_zero_derivative {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, (ZMod (N n + 1) × ZMod (N n + 1)) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (F : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hPressure : ∀ b, |b| < ρ → Tendsto (fun n => mwFiniteRangePressure q
      (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j => mwFiniteRangeSquareShift (r j) x) J (σ n) β b) atTop (𝓝 (F b))) :
    HasDerivAt F 0 0 := by
  sorry


/-- The spectral partition sum is the trace of the full matrix
exponential of the Gibbs Hamiltonian. -/
theorem mw_quantum_partition_eq_trace_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (mwQuantumPartition hH β : ℂ) =
      Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)) := by
  sorry

/-- The finite pressure is convex in the signed source strength. -/
theorem mw_finite_range_pressure_convex {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β : ℝ) : ConvexOn ℝ univ (mwFiniteRangePressure q shift J σ β) := by
  sorry

end Coelestis.CriticalPhenomena
