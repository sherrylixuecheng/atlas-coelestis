import Coelestis.QuantumFieldTheory.SchwingerDiracFourScattering

/-!
# QF-235 · Incoming solutions of the four-component Schwinger Dirac equation

For real mass and momenta and a positive constant longitudinal sweep, the
chiral Fourier Dirac equation has a global solution with unit norm at time
zero, vanishing incoming positive-energy weight, and outgoing Schwinger
occupation. A fixed unitary lifts an incoming two-component mode padded with
an empty second spin channel. The four-spinor occupation theorem then gives
the outgoing limit. The result concerns trajectories and their energy weights.
-/

set_option autoImplicit false

open Matrix Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A normalized incoming negative-energy four-spinor exists for every
positive sweep rate and real mass and momenta, with the Schwinger outgoing
positive-energy weight. -/
theorem schwinger_dirac_four_exists_incoming (b k m px py : ℝ) (hb : 0 < b) :
    ∃ ψ : ℝ → Fin 4 → ℂ, IsSchwingerDiracFourMode b k m px py ψ ∧
      schwingerDiracFourNormSq (ψ 0) = 1 ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
        atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
        atTop (𝓝 (Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b))) := by
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  obtain ⟨u, v, hMode, hNorm, hIncoming⟩ := schwinger_dirac_exists_incoming b k M hb
  obtain ⟨U, hLeft, hRight, hConj⟩ := schwinger_dirac_two_equivalent_spin_blocks m px py
  let x (t : ℝ) : Fin 4 → ℂ := ![u t, v t, 0, 0]
  let ψ (t : ℝ) := U *ᵥ x t
  have hCoordinates (t : ℝ) : Uᴴ *ᵥ ψ t = x t := by
    change Uᴴ *ᵥ (U *ᵥ x t) = x t
    rw [mulVec_mulVec, hLeft, one_mulVec]
  have hIntertwine (p : ℝ) :
      U * schwingerDiracSpinDirectSum p M = schwingerDiracFourHamiltonian m px py p * U := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => U * A) (hConj p)
    simpa only [← Matrix.mul_assoc, hRight, Matrix.one_mul] using h.symm
  have hFourMode : IsSchwingerDiracFourMode b k m px py ψ := by
    intro t i
    let p := k + b * t
    let y := schwingerDiracSpinDirectSum p M *ᵥ x t
    have hBlock (j : Fin 4) : HasDerivAt (fun s => x s j) (-I * y j) t := by
      fin_cases j
      · refine (hMode t).1.congr_deriv ?_
        simp [y, p, x, schwingerDiracSpinDirectSum]
        ring
      · refine (hMode t).2.congr_deriv ?_
        simp [y, p, x, schwingerDiracSpinDirectSum]
        ring
      all_goals
        simpa [y, x, schwingerDiracSpinDirectSum, mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.cons_val_two, Matrix.cons_val_three] using hasDerivAt_const t (0 : ℂ)
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hBlock j).const_mul (U i j))
    refine h.congr_deriv ?_
    calc
      (∑ j : Fin 4, U i j * (-I * y j)) = -I * ∑ j : Fin 4, U i j * y j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm (U i j) (-I) (y j)
      _ = -I * (schwingerDiracFourHamiltonian m px py p *ᵥ ψ t) i := by
        change -I * (U *ᵥ (schwingerDiracSpinDirectSum p M *ᵥ x t)) i =
          -I * (schwingerDiracFourHamiltonian m px py p *ᵥ (U *ᵥ x t)) i
        rw [mulVec_mulVec, hIntertwine, ← mulVec_mulVec]
  have hWeights (t : ℝ) :=
    schwinger_dirac_four_norm_weight_split m px py (k + b * t) (ψ t) U hLeft hRight (hConj _)
  have hFourNorm : schwingerDiracFourNormSq (ψ 0) = 1 := by
    have h := (hWeights 0).1
    rw [hCoordinates] at h
    simpa [x, Matrix.cons_val_two, Matrix.cons_val_three, hNorm] using h
  have hWeight (t : ℝ) : schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t) =
      schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) := by
    have h := (hWeights t).2
    rw [hCoordinates] at h
    simpa [M, x, Matrix.cons_val_two, Matrix.cons_val_three, schwingerPositiveEnergyWeight]
      using h
  have hFourIncoming : Tendsto
      (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t)) atBot (𝓝 0) := by
    simpa only [hWeight] using hIncoming
  exact ⟨ψ, hFourMode, hFourNorm, hFourIncoming,
    schwinger_dirac_four_scattering_occupation b k m px py hb ψ hFourMode hFourNorm hFourIncoming⟩

end Coelestis.QuantumFieldTheory
