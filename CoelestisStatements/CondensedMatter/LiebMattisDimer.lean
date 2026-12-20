import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# CD-22 · Antiferromagnetic spin-half dimer

For one spin-half site on each sublattice, use real amplitudes in the ordered
up-up, up-down, down-up, down-down basis and units with ℏ = 1. The exchange
energy is the quadratic form of the Heisenberg dimer, and total-spin squared has
eigenvalues zero and two. A sum of squares bounds the exchange energy below and
characterizes equality as the one-dimensional singlet subspace. This proves the
ground-spin conclusion for the dimer; general bipartite lattices and spin-sector
energy ordering are outside its scope.
-/

namespace Coelestis.CondensedMatter

/-- The squared Euclidean norm of the dimer state in the spin basis. -/
def dimerNormSq (v : Fin 4 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

/-- The quadratic form of the exchange Hamiltonian J S₁ · S₂. -/
noncomputable def dimerExchangeEnergy (J : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  J / 4 * (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 + v 3 ^ 2) + J * v 1 * v 2

/-- The coordinate action of total-spin squared in units with ℏ = 1. -/
def dimerTotalSpinSq (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * v 0, v 1 + v 2, v 1 + v 2, 2 * v 3]

/-- The spin-half antiferromagnetic dimer has singlet ground states. Its lowest
Rayleigh energy is −3J/4 and equality holds exactly in the kernel of total-spin
squared, including the zero vector in the homogeneous formulation. -/
theorem dimer_exchange_ground_singlet {J : ℝ} (hJ : 0 < J) (v : Fin 4 → ℝ) :
    -(3 * J / 4) * dimerNormSq v ≤ dimerExchangeEnergy J v ∧
      (dimerExchangeEnergy J v = -(3 * J / 4) * dimerNormSq v ↔
        dimerTotalSpinSq v = 0) := by
  have hdecomp : dimerExchangeEnergy J v - (-(3 * J / 4) * dimerNormSq v) =
      J * (v 0 ^ 2 + v 3 ^ 2 + (v 1 + v 2) ^ 2 / 2) := by
    unfold dimerExchangeEnergy dimerNormSq
    ring
  have hnonneg : 0 ≤ J * (v 0 ^ 2 + v 3 ^ 2 + (v 1 + v 2) ^ 2 / 2) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsum : v 0 ^ 2 + v 3 ^ 2 + (v 1 + v 2) ^ 2 / 2 = 0 := by
      rw [heq, sub_self, eq_comm, mul_eq_zero] at hdecomp
      exact hdecomp.resolve_left hJ.ne'
    have h00 : v 0 ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (v 3), sq_nonneg (v 1 + v 2)]) (sq_nonneg _)
    have h33 : v 3 ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 + v 2)]) (sq_nonneg _)
    have h12 : (v 1 + v 2) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 3)]) (sq_nonneg _)
    have h0 : v 0 = 0 := by simpa using h00
    have h3 : v 3 = 0 := by simpa using h33
    have hsum12 : v 1 + v 2 = 0 := by simpa using h12
    ext i
    fin_cases i <;> simp [dimerTotalSpinSq, h0, h3, hsum12]
  · intro hspin
    have h0 := congrFun hspin 0
    have h1 := congrFun hspin 1
    have h3 := congrFun hspin 3
    simp [dimerTotalSpinSq] at h0 h1 h3
    rw [h0, h3, h1] at hdecomp
    linarith

end Coelestis.CondensedMatter
