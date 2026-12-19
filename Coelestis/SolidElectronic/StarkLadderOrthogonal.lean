import Coelestis.SolidElectronic.StarkStateSummability

/-!
# BS-18 · Orthogonality of the square-summable Wannier–Stark ladder

The product of two Bessel eigenstates is absolutely summable. Subtract the
site equations after multiplying by the opposite eigenstate, conjugating the
first equation. The hopping terms give a discrete Wronskian difference,
whose bilateral sum vanishes by translating the index. Distinct ladder
energies therefore give orthogonal states in `ℓ²(ℤ)`.
-/

set_option autoImplicit false
open Complex
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Coelestis.SolidElectronic

/-- The Bessel eigenfunction as a vector in the lattice Hilbert space. -/
noncomputable def starkL2State (t Δ : ℝ) (n : ℤ) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨starkState t Δ n, memℓp_gen (by
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num]
    simpa only [Real.rpow_natCast] using stark_state_summable_sq t Δ n)⟩

/-- Distinct Bessel rungs have zero overlap, by summing the discrete
Wronskian identity over the entire lattice. -/
theorem stark_overlap_eq_zero (t Δ : ℝ) (hΔ : Δ ≠ 0) (n k : ℤ) (hnk : n ≠ k) :
    (∑' m : ℤ, conj (starkState t Δ n m) * starkState t Δ k m) = 0 := by
  let u : ℤ → ℂ := fun m => conj (starkState t Δ n m)
  let v : ℤ → ℂ := starkState t Δ k
  let W : ℤ → ℂ := fun m => u m * v (m + 1) - u (m + 1) * v m
  have hs (j a : ℤ) : Summable (fun m : ℤ => ‖starkState t Δ j (m + a)‖) :=
    (stark_bessel_summable (2 * (t : ℂ) / (Δ : ℂ))).comp_injective
      (show Function.Injective (fun m : ℤ => m + a - j) from by
        intro x y h
        dsimp at h
        omega)
  have hprod (a b : ℤ) : Summable (fun m : ℤ => u (m + a) * v (m + b)) := by
    apply Summable.of_norm
    have h := ((hs n a).mul_norm (hs k b)).comp_injective
      (show Function.Injective (fun m : ℤ => (m, m)) from
        fun _ _ h => congrArg Prod.fst h)
    simpa only [u, v, Function.comp_def, norm_mul, Complex.norm_conj, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using! h
  have hW : Summable W := by
    simpa only [W, add_zero] using (hprod 0 1).sub (hprod 1 0)
  let shift : ℤ ≃ ℤ :=
    { toFun := fun m => m - 1
      invFun := fun m => m + 1
      left_inv := by intro m; dsimp; omega
      right_inv := by intro m; dsimp; omega }
  have hWshift : Summable (fun m : ℤ => W (m - 1)) := hW.comp_injective shift.injective
  have hshift : (∑' m : ℤ, W (m - 1)) = ∑' m : ℤ, W m := Equiv.tsum_eq shift W
  have hStep (j m : ℤ) :
      (t : ℂ) * (starkState t Δ j (m + 1) + starkState t Δ j (m - 1)) =
        ((m : ℂ) - (j : ℂ)) * (Δ : ℂ) * starkState t Δ j m := by
    simpa only [starkState, show m + 1 - j = m - j + 1 by omega,
      show m - 1 - j = m - j - 1 by omega, Int.cast_sub] using
      besselJ_starkStep t Δ hΔ (m - j)
  have hWronskian (m : ℤ) :
      (t : ℂ) * (W m - W (m - 1)) =
        (((n : ℂ) - (k : ℂ)) * (Δ : ℂ)) * (u m * v m) := by
    have hu := congrArg (starRingEnd ℂ) (hStep n m)
    change conj ((t : ℂ) * (starkState t Δ n (m + 1) + starkState t Δ n (m - 1))) =
      conj (((m : ℂ) - (n : ℂ)) * (Δ : ℂ) * starkState t Δ n m) at hu
    simp only [map_mul, map_add, map_sub, map_intCast, Complex.conj_ofReal] at hu
    change (t : ℂ) * (u (m + 1) + u (m - 1)) =
      ((m : ℂ) - (n : ℂ)) * (Δ : ℂ) * u m at hu
    have hv := hStep k m
    change (t : ℂ) * (v (m + 1) + v (m - 1)) =
      ((m : ℂ) - (k : ℂ)) * (Δ : ℂ) * v m at hv
    change (t : ℂ) * ((u m * v (m + 1) - u (m + 1) * v m) -
      (u (m - 1) * v (m - 1 + 1) - u (m - 1 + 1) * v (m - 1))) = _
    rw [show m - 1 + 1 = m by omega]
    linear_combination u m * hv - v m * hu
  have hsum : (((n : ℂ) - (k : ℂ)) * (Δ : ℂ)) *
      (∑' m : ℤ, u m * v m) = 0 := by
    rw [← tsum_mul_left, ← tsum_congr hWronskian, tsum_mul_left,
      hW.tsum_sub hWshift, hshift, sub_self, mul_zero]
  have hne : ((n : ℂ) - (k : ℂ)) * (Δ : ℂ) ≠ 0 := by
    have hInt : (n : ℂ) ≠ (k : ℂ) := by exact_mod_cast hnk
    exact mul_ne_zero (sub_ne_zero.mpr hInt) (Complex.ofReal_ne_zero.mpr hΔ)
  exact (mul_eq_zero.mp hsum).resolve_left hne

/-- The Wannier–Stark ladder forms a pairwise orthogonal family in the
site Hilbert space. -/
theorem stark_l2_orthogonal (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    Pairwise (fun n k : ℤ => ⟪starkL2State t Δ n, starkL2State t Δ k⟫_ℂ = 0) := by
  intro n k hnk
  rw [lp.inner_eq_tsum]
  simpa only [RCLike.inner_apply', starkL2State] using stark_overlap_eq_zero t Δ hΔ n k hnk

end Coelestis.SolidElectronic
