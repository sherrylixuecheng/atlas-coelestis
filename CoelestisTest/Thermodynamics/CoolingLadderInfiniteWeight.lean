import Coelestis.Thermodynamics.CoolingLadderInfiniteWeight

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Round-13 tests: a weight state with infinite support on `ℤ` and geometric amplitudes,
`ψ_n = 2^{-n}` for `n ≥ 0`, `ρ = (3/4) ψ ψ†` (a pure state). -/

/-- Geometric amplitude `ψ_n = 2^{-n}` on rungs `n ≥ 0`, zero below. -/
noncomputable def r13Amp (n : ℤ) : ℝ := if 0 ≤ n then (1 / 2 : ℝ) ^ n.toNat else 0

/-- The pure weight state `ρ_{nn'} = (3/4) ψ_n ψ_{n'}`. -/
noncomputable def r13Rho (n n' : ℤ) : ℂ := ((3 / 4 * r13Amp n * r13Amp n' : ℝ) : ℂ)

theorem r13_amp_nat (m : ℕ) : r13Amp (m : ℤ) = (1 / 2 : ℝ) ^ m := by
  simp [r13Amp]

theorem r13_amp_neg {n : ℤ} (hn : n ∉ Set.range (Nat.cast : ℕ → ℤ)) : r13Amp n = 0 := by
  have hlt : n < 0 := by
    by_contra h
    exact hn ⟨n.toNat, Int.toNat_of_nonneg (not_lt.1 h)⟩
  simp [r13Amp, not_le.2 hlt]

theorem r13_amp_nonneg (n : ℤ) : 0 ≤ r13Amp n := by
  unfold r13Amp
  split_ifs <;> positivity

theorem r13_amp_le_one (n : ℤ) : r13Amp n ≤ 1 := by
  unfold r13Amp
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num

/-- Known answer: the support is infinite (every rung `n ≥ 0` is populated). -/
theorem r13_support (m : ℕ) : r13Rho m m ≠ 0 := by
  simp only [r13Rho, r13_amp_nat, ne_eq, Complex.ofReal_eq_zero]
  positivity

/-- Known answer: `Σ_n ρ_nn = (3/4) Σ_m 4^{-m} = 1`. -/
theorem r13_trace : HasSum (fun k => r13Rho k k) 1 := by
  have hnat : HasSum (fun m : ℕ => 3 / 4 * r13Amp m * r13Amp m) 1 := by
    have h := (hasSum_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_left
      (3 / 4)
    norm_num at h
    convert h using 2 with m
    rw [r13_amp_nat, mul_assoc, ← mul_pow]
    norm_num
  have hint : HasSum (fun k : ℤ => 3 / 4 * r13Amp k * r13Amp k) 1 :=
    (Nat.cast_injective.hasSum_iff fun x hx => by simp [r13_amp_neg hx]).1 hnat
  rw [← Complex.ofReal_one]
  exact (Complex.hasSum_ofReal (f := fun k : ℤ => 3 / 4 * r13Amp k * r13Amp k)).2 hint

/-- Known answer: the kernel coefficient `c_{1,0} = Σ_k ρ_{k,k+1} = (3/8) Σ_m 4^{-m} = 1/2`. -/
theorem r13_coeff : moLadderCoeffInf r13Rho 1 0 = 1 / 2 := by
  have hnat : HasSum (fun m : ℕ => 3 / 4 * r13Amp m * r13Amp (m + (1 - 0))) (1 / 2) := by
    have h := (hasSum_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_left
      (3 / 8)
    norm_num at h
    convert h using 2 with m
    rw [show (m : ℤ) + (1 - 0) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, r13_amp_nat,
      r13_amp_nat, pow_succ]
    rw [show (3 / 4 : ℝ) * (1 / 2) ^ m * ((1 / 2) ^ m * (1 / 2)) = 3 / 8 * ((1 / 2) ^ m) ^ 2 by
      ring, ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have hint : HasSum (fun k : ℤ => 3 / 4 * r13Amp k * r13Amp (k + (1 - 0))) (1 / 2) :=
    (Nat.cast_injective.hasSum_iff fun x hx => by simp [r13_amp_neg hx]).1 hnat
  have hc := (Complex.hasSum_ofReal
    (f := fun k : ℤ => 3 / 4 * r13Amp k * r13Amp (k + (1 - 0)))).2 hint
  unfold moLadderCoeffInf
  refine hc.tsum_eq.trans ?_
  push_cast
  ring

/-- Every finite principal submatrix is positive semidefinite (`ρ = (3/4) ψ ψ†`). -/
theorem r13_psd (s : Finset ℤ) : (moLadderTrunc r13Rho s).PosSemidef := by
  set B : Matrix Unit s ℂ := Matrix.of fun _ j => ((r13Amp j : ℝ) : ℂ)
  have hB : moLadderTrunc r13Rho s = ((3 / 4 : ℝ) : ℂ) • (Bᴴ * B) := by
    ext i j
    simp only [moLadderTrunc, r13Rho, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, B, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
      Finset.univ_unique, Finset.sum_singleton]
    push_cast
    ring
  rw [hB]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul
    (Complex.zero_le_real.2 (by norm_num))

/-- Every diagonal `k ↦ ρ_{k,k+e}` is (absolutely) summable. -/
theorem r13_diag (e : ℤ) : Summable fun k => r13Rho k (k + e) := by
  have hamp : Summable r13Amp := by
    refine (Nat.cast_injective.summable_iff fun x hx => r13_amp_neg hx).1 ?_
    have h := summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1
    funext m
    exact r13_amp_nat m
  refine Complex.summable_ofReal.2 (Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (hamp.mul_left (3 / 4)))
  · have := r13_amp_nonneg k
    have := r13_amp_nonneg (k + e)
    positivity
  · have h1 := r13_amp_nonneg k
    have h2 := r13_amp_nonneg (k + e)
    have h3 := r13_amp_le_one (k + e)
    nlinarith

/-- Joint witness with an infinitely supported weight: the swap ladder protocol of
`mo_ladder_cooling_witness` with the geometric pure weight state satisfies every hypothesis of
`mo_ladder_floor_infinite`, so the positive floor `2 λ_min e^{-2}/(1 + e^{-2})` bounds the final
excited population of the infinite-support output. -/
theorem r13_geometric_weight_floor :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moLadderOutputInf moLadderCoolD
        (moPermLadder moLadderCoolSwap moLadderCoolShift) r13Rho
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  rw [← mo_ladder_cool_floor_value]
  exact mo_ladder_floor_infinite moLadderCoolEps moLadderCoolBath
    ({0} : Finset (Fin 2)) (moBathGibbs 1 moLadderCoolEps) moLadderCoolD
    (moPermLadder moLadderCoolSwap moLadderCoolShift) 1 r13Rho (β := 1) (J := 1) (w := 1)
    (X := 2) (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner
    (mo_perm_ladder_unit _ _ _ mo_ladder_cool_shift_mem)
    (mo_perm_ladder_cons _ _ _ _ 1 mo_ladder_cool_energy)
    (fun d hd => by rcases hmem d hd with rfl | rfl | rfl <;> norm_num)
    r13_psd r13_trace (fun d _ d' _ => r13_diag (d - d'))
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)

end Coelestis.Thermodynamics
