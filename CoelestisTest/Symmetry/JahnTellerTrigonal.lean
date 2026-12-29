import Coelestis.Symmetry.JahnTellerTrigonal

/-! SY-10.5–SY-10.7 witnesses and known answers for the trigonal `E ⊗ e` problem.

The rotation by `2π/3` sends `(1, 0)` to `(-1/2, √3/2)`; the identity element acts trivially; the
coupling `σ_z` along `Q = (1, 0)` with `F = 1`, `E₀ = 0`, `k = 1` gives the branch energies
`-1/4` and `3/4` at `t = 1/2`. The hypotheses of SY-10.6 and SY-10.7 hold together. -/

namespace CoelestisTest.Symmetry

open Matrix Coelestis.Symmetry

set_option autoImplicit false

-- Known answer: the threefold rotation acting on the `e` coordinates.
example : trigonalE (.r 1) *ᵥ ![1, 0] = ![-1 / 2, Real.sqrt 3 / 2] := by
  obtain ⟨-, c1, -, -, s1, -⟩ := trigonal_values
  funext a
  fin_cases a <;> simp [trigonalE, c1, s1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Known answer: the representation is the identity at the group identity.
example : trigonalE 1 = 1 := trigonalE_one

/-- The `E` representation bundled as a homomorphism, for the generic SY-10.3. -/
private noncomputable def eHom : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := trigonalE
  map_one' := trigonalE_one
  map_mul' := trigonalE_mul

/-- The electronic `E` representation as unitary matrices. -/
private noncomputable def eUnitary (g : DihedralGroup 3) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(trigonalE g).map ((↑) : ℝ → ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      trigonal_conjTranspose_map_ofReal, trigonal_map_ofReal_mul, trigonalE_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

-- SY-10.5 with SY-10.3 gives the zero symmetry average of `σ_z` over the six group elements.
example : ∑ g : DihedralGroup 3, (trigonalE g).map ((↑) : ℝ → ℂ) *
    (∑ α, (((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) • trigonalECoupling α) *
      ((trigonalE g).map ((↑) : ℝ → ℂ))ᴴ = 0 :=
  jahn_teller_symmetry_average_eq_zero eUnitary eHom trigonalECoupling
    trigonalECoupling_invariant (fun x hx => trigonalE_no_fixed x hx) ![1, 0]

-- SY-10.6: the hypotheses hold together for the coupling `(σ_z, -σ_x)` itself.
example : ∃ F : ℝ, ∀ α, trigonalECoupling α = (F : ℂ) • trigonalECoupling α :=
  trigonalECoupling_unique trigonalECoupling
    (fun α => by
      fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [trigonalECoupling, Matrix.conjTranspose_apply])
    trigonalECoupling_invariant

-- SY-10.7: all hypotheses hold for `F = 1`, `Q = (1, 0)`, `E₀ = 0`, `k = 1`.
example := jahn_teller_trigonal_e_e 1 one_ne_zero ![1, 0]
  (fun h => by simpa using congrFun h 0) 0 1 (by norm_num)

-- Known answer at `t = 1/2`: the branches `-1/4` and `3/4`.
example :
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          (((1 : ℝ) : ℂ) • trigonalECoupling α)) *ᵥ ![0, 1] = (-1 / 4 : ℂ) • ![0, 1]) ∧
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          (((1 : ℝ) : ℂ) • trigonalECoupling α)) *ᵥ ![1, 0] = (3 / 4 : ℂ) • ![1, 0]) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [trigonalECoupling, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct]

end CoelestisTest.Symmetry
