import Coelestis.SolidElectronic.EffectiveMassBandLeakage

/-!
# BS-09 · Tests for the finite-fibre band leakage

Non-vacuity: on the one-dimensional fibre `H = ℂ` with a single momentum, a flat zero band,
zero potential, the zero fibre operator and the band state `u = ψ = 1` satisfy every
hypothesis of `effective_mass_finite_leakage` with gap `g = 1` (the orthogonal complement of
`1` in `ℂ` is zero). The theorem then bounds the leakage by `0`. Known answer: a state along
the band has zero leakage.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

/-- Known answer: a band-aligned state has zero leakage. -/
example (a : ℂ) : effectiveMassLeakage (1 : ℂ) a = 0 := by
  simp [effectiveMassLeakage, RCLike.inner_apply, smul_eq_mul]

/-- Non-vacuity: all hypotheses hold on the scalar fibre; the theorem bounds the leakage. -/
example : ‖effectiveMassLeakage (1 : ℂ) 1‖ ≤ 0 := by
  have h := (effective_mass_finite_leakage (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0)
    (fun _ => 0) (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 1) (fun _ => by simp) 0 1 one_pos
    (fun _ => 0) (fun _ x y => by simp) (fun _ => by simp)
    (fun _ v hv => by
      have hv0 : v = 0 := by simpa [RCLike.inner_apply] using hv
      simp [hv0])
    (fun _ => by simp) 0).1
  simpa using h

/-! ### A two-band fibre with a gap and a non-zero potential -/

/-- The two-band fibre `ℂ²`. -/
private abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- Basis vectors `e₀`, `e₁`. -/
private noncomputable abbrev e (i : Fin 2) : C2 := EuclideanSpace.single i 1

/-- Two flat bands at energies `0` (band `e₀`) and `2` (band `e₁`). -/
private noncomputable def A2 : C2 →ₗ[ℂ] C2 := Matrix.toEuclideanLin (Matrix.diagonal ![0, 2])

private theorem A2_apply (v : C2) (i : Fin 2) : A2 v i = ![(0 : ℂ), 2] i * v i := by
  simp [A2, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private theorem A2_symm : A2.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, A2_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, map_ofNat]
  try ring

private theorem A2_e0 : A2 (e 0) = ((0 : ℝ) : ℂ) • e 0 := by
  ext i; fin_cases i <;> simp [A2_apply]

/-- Non-degenerate witness. On `ℂ²` with bands `0` and `2`, band state `u = e₀`, one momentum,
potential `V ≡ 1` and the exact solution `ψ = e₁` at energy `3` (`A e₁ + e₁ = 3 e₁`), the gap
condition holds with `g = 1` on the complement `ℂ e₁` (there `A v − 3 v = −v`). The theorem bounds the
leakage by `‖V‖ ‖ψ‖ / g = 1`, and the leakage of `e₁` off `e₀` is `e₁` itself, so the bound is
attained. -/
example : ‖effectiveMassLeakage (e 0) (e 1)‖ ≤ 1 ∧ effectiveMassLeakage (e 0) (e 1) = e 1 := by
  refine ⟨?_, by simp [effectiveMassLeakage, EuclideanSpace.inner_single_left]⟩
  have h := (effective_mass_finite_leakage (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0)
    (fun _ => 1) (fun _ => e 0) (fun _ => e 1) (fun _ => by simp) 3 1 one_pos
    (fun _ => A2) (fun _ => A2_symm) (fun _ => A2_e0)
    (fun _ v hv => by
      have hv0 : v 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hv
      have hres : A2 v - ((3 : ℝ) : ℂ) • v = -v := by
        ext i; fin_cases i
        · simp [A2_apply, hv0]
        · simp [A2_apply]; ring
      rw [hres, norm_neg, one_mul])
    (fun _ => by
      ext i; fin_cases i <;> simp [A2_apply]; norm_num) 0).1
  simpa using h

end Coelestis.SolidElectronic
