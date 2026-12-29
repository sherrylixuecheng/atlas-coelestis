import Coelestis.Thermodynamics.CoolingRealLineWeight
import CoelestisTest.Thermodynamics.CoolingLadderInfiniteWeight

set_option autoImplicit false
open Finset MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Round-14 tests. Part 1: round 13's geometric weight state satisfies the floor without
`hDiag`. Part 2: the real-line weight in the normalised indicator state of `[0, 1]`. -/

/-- `hDiag` of the round-13 geometric state, now derived from positivity and trace one. -/
theorem r14_diag_derived (e : ℤ) : Summable fun k => r13Rho k (k + e) :=
  mo_ladder_diag_summable r13Rho r13_psd r13_trace e

/-- Joint witness for `mo_ladder_floor_infinite_psd` (no `hDiag`): round 12's swap protocol with
the infinitely supported geometric weight state. -/
theorem r14_geometric_weight_floor_psd :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moLadderOutputInf moLadderCoolD
        (moPermLadder moLadderCoolSwap moLadderCoolShift) r13Rho
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  rw [← mo_ladder_cool_floor_value]
  exact mo_ladder_floor_infinite_psd moLadderCoolEps moLadderCoolBath
    ({0} : Finset (Fin 2)) (moBathGibbs 1 moLadderCoolEps) moLadderCoolD
    (moPermLadder moLadderCoolSwap moLadderCoolShift) 1 r13Rho (β := 1) (J := 1) (w := 1)
    (X := 2) (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner
    (mo_perm_ladder_unit _ _ _ mo_ladder_cool_shift_mem)
    (mo_perm_ladder_cons _ _ _ _ 1 mo_ladder_cool_energy)
    (fun d hd => by rcases hmem d hd with rfl | rfl | rfl <;> norm_num)
    r13_psd r13_trace
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)

/-- Weight state: the indicator of `[0, 1]` in `L²(ℝ)`. -/
noncomputable def r14Psi : MoWeightL2 :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (by simp) (1 : ℂ)

/-- Known answer: `‖1_{[0,1]}‖_{L²} = 1`. -/
theorem r14_psi_norm : ‖r14Psi‖ = 1 := by
  rw [r14Psi, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- Known answer: `c_{dd} = ‖T_d ψ‖² = 1`. -/
theorem r14_coeff_diag (d : ℝ) : moRealCoeff r14Psi d d = 1 := by
  rw [moRealCoeff, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map, r14_psi_norm]
  simp

/-- Known answer: `e^{2πi/2} = −1`. -/
theorem r14_chi_half : moChi (1 / 2) = -1 := by
  rw [moChi, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Known answer: with `D = {0}`, `V_0 = 1` the reduced map is the identity. -/
theorem r14_identity_output (M : Matrix (Fin 2) (Fin 2) ℂ) :
    moRealOutput ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) r14Psi M = M := by
  rw [mo_real_output_kernel, Finset.sum_singleton, Finset.sum_singleton, r14_coeff_diag]
  simp

/-- Joint witness for `mo_real_floor`: round 12's swap protocol with integer displacements
`{−1, 0, 1} ⊂ ℝ` acting on the real-line weight in the indicator state; every hypothesis is
discharged and the positive floor `2λ_min e^{-2}/(1+e^{-2})` bounds the final excited
population. -/
theorem r14_real_weight_floor :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moRealOutput
        (moLadderCoolD.image (Int.cast : ℤ → ℝ))
        (fun d => moPermLadder moLadderCoolSwap moLadderCoolShift ⌊d⌋) r14Psi
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  have hcons := mo_perm_ladder_cons moLadderCoolSwap moLadderCoolShift moLadderCoolD _ 1
    mo_ladder_cool_energy
  rw [← mo_ladder_cool_floor_value]
  exact mo_real_floor moLadderCoolEps moLadderCoolBath ({0} : Finset (Fin 2))
    (moBathGibbs 1 moLadderCoolEps) _ _ r14Psi (β := 1) (J := 1) (w := 1) (X := 2)
    (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner
    (mo_real_unit_of_ladder _ _ (mo_perm_ladder_unit _ _ _ mo_ladder_cool_shift_mem))
    (fun d hd y x h => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hd
      rw [Int.floor_intCast] at h
      simpa using hcons n hn y x h)
    (fun d hd => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hd
      rcases hmem n hn with rfl | rfl | rfl <;> norm_num)
    r14_psi_norm
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)

end Coelestis.Thermodynamics
