import QM.ManyBody.SCF.OptimalDamping
import Mathlib.Data.Fin.VecNotation

/-!
# MF-12 · A two-mode Roothaan cycle

Take two orthonormal modes, one fermion, a zero one-body matrix and
an attractive diagonal interaction of strength one on pairs of distinct modes.
A Roothaan step occupies a rank-one projector minimizing the linear Fock
energy at the current density. The orthogonal coordinate projectors form
a two-cycle: each one's Fock matrix has the other as its lowest
orbital, with gap one. This finite model makes the nonconvergence explicit.
-/

namespace Coelestis.MeanField

open Matrix Set Filter QM.ManyBody
open scoped Topology ComplexOrder

set_option autoImplicit false

local notation "Orb" => Fin 2
local notation "Density" => Matrix Orb Orb ℂ

/-- Coordinate projectors in the two-mode model. -/
def roothaanCoordinate (i : Orb) : Density :=
  Matrix.diagonal (fun j => if i = j then 1 else 0)

/-- A Hermitian, exchange-symmetric interaction in the product basis. -/
def roothaanAttraction : Matrix (Orb × Orb) (Orb × Orb) ℂ :=
  Matrix.diagonal (fun i => if i.1 ≠ i.2 then -1 else 0)

/-- Each Fock pairing is minus the population in the other orbital. -/
theorem roothaan_two_mode_pairings (Q : Density) :
    fockPairing 0 roothaanAttraction (roothaanCoordinate 0) Q = -(Q 1 1).re ∧
    fockPairing 0 roothaanAttraction (roothaanCoordinate 1) Q = -(Q 0 0).re := by
  constructor <;>
    norm_num [fockPairing, fockMat, roothaanAttraction, roothaanCoordinate, Fin.sum_univ_two]

private theorem coordinate_admissible (i : Orb) : roothaanCoordinate i ∈ hfDensitySet 2 1 := by
  have hc : 1 - roothaanCoordinate i = roothaanCoordinate (1 - i) := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [roothaanCoordinate, Matrix.sub_apply, Matrix.one_apply]
  change (roothaanCoordinate i).PosSemidef ∧ (1 - roothaanCoordinate i).PosSemidef ∧
    (roothaanCoordinate i).trace = 1
  have hsem (j : Orb) : (roothaanCoordinate j).PosSemidef := by
    rw [roothaanCoordinate, posSemidef_diagonal_iff]
    intro k
    split <;> simp
  refine ⟨hsem i, hc ▸ hsem (1 - i), ?_⟩
  fin_cases i <;> norm_num [roothaanCoordinate, Matrix.trace, Fin.sum_univ_two]

private theorem coordinate_projector (i : Orb) :
    roothaanCoordinate i * roothaanCoordinate i = roothaanCoordinate i := by
  rw [roothaanCoordinate, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split <;> simp_all

private theorem coordinate_minimizer (i : Orb) :
    IsMinOn (fockPairing 0 roothaanAttraction (roothaanCoordinate i)) (hfDensitySet 2 1)
      (roothaanCoordinate (1 - i)) := by
  apply isMinOn_iff.mpr
  intro Q hQ
  have hd (j : Orb) : 0 ≤ (Q j j).re := (Complex.nonneg_iff.mp (hQ.1.diag_nonneg)).1
  have htr := congrArg Complex.re hQ.2.2
  simp [Matrix.trace, Fin.sum_univ_two, Complex.add_re] at htr
  fin_cases i
  · change fockPairing 0 roothaanAttraction (roothaanCoordinate 0) (roothaanCoordinate 1) ≤
      fockPairing 0 roothaanAttraction (roothaanCoordinate 0) Q
    rw [(roothaan_two_mode_pairings _).1, (roothaan_two_mode_pairings Q).1]
    simp [roothaanCoordinate]
    linarith [hd 0]
  · change fockPairing 0 roothaanAttraction (roothaanCoordinate 1) (roothaanCoordinate 0) ≤
      fockPairing 0 roothaanAttraction (roothaanCoordinate 1) Q
    rw [(roothaan_two_mode_pairings _).2, (roothaan_two_mode_pairings Q).2]
    simp [roothaanCoordinate]
    linarith [hd 1]

/-- Pure Roothaan iteration can alternate between distinct admissible projectors. -/
theorem roothaan_two_cycle :
    ∃ D : ℕ → Density, D 0 ≠ D 1 ∧ (∀ k, D (k + 2) = D k) ∧
      (¬ ∃ A, Tendsto D atTop (𝓝 A)) ∧
      ∀ k, D k ∈ hfDensitySet 2 1 ∧ D k * D k = D k ∧
        IsMinOn (fockPairing 0 roothaanAttraction (D k)) (hfDensitySet 2 1) (D (k + 1)) := by
  let D : ℕ → Density := fun k => roothaanCoordinate (if k % 2 = 0 then 0 else 1)
  have hne : roothaanCoordinate 0 ≠ roothaanCoordinate 1 := by
    intro h
    have h' := congrArg (fun A : Density => A 0 0) h
    norm_num [roothaanCoordinate] at h'
  have he (k : ℕ) : D (2 * k) = roothaanCoordinate 0 := by
    dsimp [D]
    simp [show (2 * k) % 2 = 0 by omega]
  have ho (k : ℕ) : D (2 * k + 1) = roothaanCoordinate 1 := by
    dsimp [D]
    simp
  refine ⟨D, by simpa [D] using hne, ?_, ?_, ?_⟩
  · intro k
    dsimp [D]
    have h : (k + 2) % 2 = k % 2 := by omega
    rw [h]
  · rintro ⟨A, hA⟩
    have hEven : StrictMono (fun k : ℕ => 2 * k) := by
      intro a b hab
      change 2 * a < 2 * b
      omega
    have hOdd : StrictMono (fun k : ℕ => 2 * k + 1) := by
      intro a b hab
      change 2 * a + 1 < 2 * b + 1
      omega
    have h0 : Tendsto (fun _ : ℕ => roothaanCoordinate 0) atTop (𝓝 A) := by
      have h := hA.comp hEven.tendsto_atTop
      change Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 A) at h
      simpa only [he] using h
    have h1 : Tendsto (fun _ : ℕ => roothaanCoordinate 1) atTop (𝓝 A) := by
      have h := hA.comp hOdd.tendsto_atTop
      change Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 A) at h
      simpa only [ho] using h
    exact hne ((tendsto_nhds_unique tendsto_const_nhds h0).trans
      (tendsto_nhds_unique tendsto_const_nhds h1).symm)
  · intro k
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simpa [D, h, h'] using
        And.intro (coordinate_admissible 0)
          (And.intro (coordinate_projector 0) (coordinate_minimizer 0))
    · have h' : (k + 1) % 2 = 0 := by omega
      simpa [D, h, h'] using
        And.intro (coordinate_admissible 1)
          (And.intro (coordinate_projector 1) (coordinate_minimizer 1))

end Coelestis.MeanField
