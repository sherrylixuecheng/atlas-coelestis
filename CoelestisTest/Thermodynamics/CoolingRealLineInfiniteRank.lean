import Coelestis.Thermodynamics.CoolingRealLineInfiniteRank
import CoelestisTest.Thermodynamics.CoolingRealLineMeasureWeight

set_option autoImplicit false
open Finset Filter MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform
namespace Coelestis.Thermodynamics

/-! Round-17 tests. An infinite-rank weight state: `p_j = 2^{−(j+1)}` (`Σ_j p_j = 1`) on the
translates `ψ_j = T_{2j} 1_{[0,1]}` (unit, pairwise orthogonal, none of them Schwartz). -/

/-- Weights `p_j = 1/2/2^j`. -/
noncomputable def r17P (j : ℕ) : ℝ := 1 / 2 / 2 ^ j

/-- Weight vectors `ψ_j = T_{2j} 1_{[0,1]}`. -/
noncomputable def r17Psi (j : ℕ) : MoWeightL2 := moShiftL2 (2 * j) r14Psi

theorem r17_p_nonneg (j : ℕ) : 0 ≤ r17P j := by
  unfold r17P
  positivity

theorem r17_p_hasSum : HasSum r17P 1 := hasSum_geometric_two' 1

theorem r17_psi_norm (j : ℕ) : ‖r17Psi j‖ = 1 := by
  rw [r17Psi, LinearIsometry.norm_map, r14_psi_norm]

/-- Known answer: the density `Σ_j 2^{−(j+1)} |𝓕 T_{2j} 1_{[0,1]}|²` has total mass one. -/
theorem r17_mix_density_mass : ∫ ξ, moL2MixDensity r17P r17Psi ξ = 1 := by
  rw [mo_l2_mix_density_integral r17P r17Psi r17_p_nonneg r17_p_hasSum.summable
    fun j => (r17_psi_norm j).le]
  simp only [r17_psi_norm, one_pow, mul_one]
  exact r17_p_hasSum.tsum_eq

/-- Known answer: with `D = {0}`, `V_0 = 1` each component output is `M`, so the infinite-rank
output is `Σ_j p_j M = M`, and the mixture identity gives `∫ ρ(ξ) M dξ = M`. -/
theorem r17_identity_mixture (M : Matrix (Fin 2) (Fin 2) ℂ) (y y' : Fin 2) :
    ∫ ξ, (moL2MixDensity r17P r17Psi ξ : ℂ) *
      (moRealBlock ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ * M *
        (moRealBlock ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ)ᴴ) y y' =
      M y y' := by
  have hout : ∀ j, moRealOutput ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (r17Psi j) M = M := fun j => by
    have hc : moRealCoeff (r17Psi j) 0 0 = 1 := by
      rw [moRealCoeff, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map, r17_psi_norm]
      simp
    rw [mo_real_output_kernel, Finset.sum_singleton, Finset.sum_singleton, hc]
    simp
  have hsum : HasSum (fun j => (r17P j : ℂ) • M) M := by
    simpa using (Complex.hasSum_ofReal.2 r17_p_hasSum).smul_const M
  rw [← mo_real_mixture_l2_tsum _ _ r17P r17Psi r17_p_nonneg r17_p_hasSum.summable
    fun j => (r17_psi_norm j).le]
  simp only [hout, hsum.tsum_eq]

/-- Joint witness for `mo_real_floor_tsum`: round 12's swap protocol (integer displacements in
`ℝ`) with the weight in the infinite-rank state; the floor `2λ_min e^{−2}/(1+e^{−2})` holds. -/
theorem r17_real_weight_floor_tsum :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (∑' j, (r17P j : ℂ) • moRealOutput
        (moLadderCoolD.image (Int.cast : ℤ → ℝ))
        (fun d => moPermLadder moLadderCoolSwap moLadderCoolShift ⌊d⌋) (r17Psi j)
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  have hcons := mo_perm_ladder_cons moLadderCoolSwap moLadderCoolShift moLadderCoolD _ 1
    mo_ladder_cool_energy
  rw [← mo_ladder_cool_floor_value]
  exact mo_real_floor_tsum moLadderCoolEps moLadderCoolBath ({0} : Finset (Fin 2))
    (moBathGibbs 1 moLadderCoolEps) _ _ r17P r17Psi (β := 1) (J := 1) (w := 1) (X := 2)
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
    r17_p_nonneg r17_p_hasSum r17_psi_norm
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)

/-- Joint witness for `mo_meas_floor_tsum`: round 15's displacement measure with a density part
(`ν = δ_0 + volume|_{(0,∞)}`) and the infinite-rank weight state. -/
theorem r17_measure_weight_floor_tsum :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (∑' j, (r17P j : ℂ) • moMeasOutput r15Nu r15A
        (r17Psi j) (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  rw [← mo_ladder_cool_floor_value]
  refine mo_meas_floor_tsum r15Nu moLadderCoolEps moLadderCoolBath ({0} : Finset (Fin 2))
    (moBathGibbs 1 moLadderCoolEps) r15A r17P r17Psi (β := 1) (J := 1) (w := 1) (X := 2)
    (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner r15_entry_integrable r15_unitary ?_ r17_p_nonneg r17_p_hasSum
    r17_psi_norm (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)
  intro y x hyx
  have hne : y ≠ x := fun h => by
    subst h
    norm_num at hyx
  exact Eventually.of_forall fun t => by simp [r15A, Matrix.one_apply_ne hne]

/-- Known answer for the isometry (target 2): round 15's protocol (`u_ξ` a phase times the
identity, unitary for every `ξ`) preserves `Σ_y ‖Φ_y‖²`; with `Φ_y = 1_{[0,1]}` on the four
system–bath levels the value is `4`. -/
theorem r17_meas_isometry :
    ∑ y, ‖moMeasOp r15Nu (r15A (Y := Fin 2 × Fin 2)) (fun _ => r14Psi) y‖ ^ 2 = 4 := by
  rw [mo_meas_op_isometry r15Nu _ r15_entry_integrable r15_unitary]
  simp [r14_psi_norm]

end Coelestis.Thermodynamics
