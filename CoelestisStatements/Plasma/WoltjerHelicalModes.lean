import CoelestisStatements.Plasma.WoltjerTorusPolynomial

/-!
# Helical curl components and helicity on the unit-torus lattice (PL-12)

The transverse real cosine–sine coefficient pair splits into orthogonal
curl eigenspaces with eigenvalues ±√(k⋅k). Using the inverse curl already
defined for these coefficients gives the modal magnetic-helicity bound.
On the unit torus each nonzero integer lattice frequency has wavevector
length at least 2π, giving the corresponding bound for finite coefficient
sums. These are Fourier-coefficient quantities, prior to physical-space
integration. A physical Parseval identification requires a nonredundant
frequency convention and complementary integration results. Infinite
series completeness and general-domain boundary conditions are separate.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.Plasma

/-- Dot product of real Fourier coefficient pairs, with cosine and sine
amplitudes using equal weight. -/
def woltjerModeInner
    (B D : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  B.1 ⬝ᵥ D.1 + B.2 ⬝ᵥ D.2

/-- Every transverse coefficient pair is the sum of two orthogonal
curl eigencomponents with eigenvalues ±√(k⋅k). -/
theorem woltjer_mode_helical_split
    (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ B.1 = 0) (hb : k ⬝ᵥ B.2 = 0) :
    ∃ Bplus Bminus : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      B = Bplus + Bminus ∧
      woltjerModeCurl k Bplus = Real.sqrt (k ⬝ᵥ k) • Bplus ∧
      woltjerModeCurl k Bminus = -Real.sqrt (k ⬝ᵥ k) • Bminus ∧
      woltjerModeInner Bplus Bminus = 0 := by
  sorry

/-- The magnetic helicity of a transverse mode has absolute value at most
its squared coefficient amplitude divided by the wavevector length. -/
theorem woltjer_mode_magnetic_helicity_bound
    (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ B.1 = 0) (hb : k ⬝ᵥ B.2 = 0) :
    |woltjerModeInner (woltjerModePotential k B) B| ≤
      woltjerModeInner B B / Real.sqrt (k ⬝ᵥ k) := by
  sorry

/-- On the unit torus, the absolute signed sum of modal magnetic helicities
is bounded by the total squared modal amplitude divided by 2π. -/
theorem woltjer_unitTorus_modal_helicity_bound {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hm : ∀ j, m j ≠ 0)
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0) :
    |∑ j, woltjerModeInner (woltjerModePotential (woltjerWaveVector (m j)) (B j)) (B j)| ≤
      (∑ j, woltjerModeInner (B j) (B j)) / (2 * Real.pi) := by
  sorry

end Coelestis.Plasma
