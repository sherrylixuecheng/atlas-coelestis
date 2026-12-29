import Coelestis.Symmetry.JahnTellerTetragonal

/-! SY-10.8–SY-10.11 witnesses and known answers for the tetragonal `E ⊗ (b₁ + b₂)` problem.

The quarter turn sends `(1, 0)` to `(0, 1)`; the mirror `sr 0` keeps `b₁` and reverses `b₂`;
the trigonal-style coupling of `E` to an `e` mode is not symmetric under `D₄`; the coupling
`σ_z` along `Q = (1, 0)` with `F = (1, 0)`, `E₀ = 0`, `k = 1` gives the branch energies `-1/4`
and `3/4` at `t = 1/2`, and the `b₂` coupling `σ_x` the same energies on `(1, -1)` and `(1, 1)`.
The hypotheses of SY-10.9 and SY-10.11 hold together. -/

namespace CoelestisTest.Symmetry

open Matrix Coelestis.Symmetry

set_option autoImplicit false

-- Known answer: the fourfold rotation acting on the `E` components.
example : tetragonalE (.r 1) *ᵥ ![1, 0] = ![0, 1] := by
  obtain ⟨-, c1, -, -, -, s1, -, -⟩ := tetragonal_values
  funext a
  fin_cases a <;> simp [tetragonalE, c1, s1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Known answer: the representation is the identity at the group identity.
example : tetragonalE 1 = 1 := tetragonalE_one

-- Known answer: the axial mirror `sr 0` keeps `b₁` (`x² - y²`) and reverses `b₂` (`xy`).
example : tetragonalModes (.sr 0) = Matrix.diagonal ![1, -1] := by
  obtain ⟨g0, -, -, -⟩ := tetragonal_sign_values
  simp [tetragonalModes, tetragonalB1, tetragonalB2, g0]

/-- The `b₁ ⊕ b₂` representation bundled as a homomorphism, for the generic SY-10.3. -/
private noncomputable def modesHom : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := tetragonalModes
  map_one' := tetragonalModes_one
  map_mul' := tetragonalModes_mul

/-- The electronic `E` representation as unitary matrices. -/
private noncomputable def eUnitary (g : DihedralGroup 4) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(tetragonalE g).map ((↑) : ℝ → ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      trigonal_conjTranspose_map_ofReal, trigonal_map_ofReal_mul, tetragonalE_mul_transpose]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

-- SY-10.8 with SY-10.3 gives the zero symmetry average of `σ_x` over the eight group elements.
example : ∑ g : DihedralGroup 4, (tetragonalE g).map ((↑) : ℝ → ℂ) *
    (∑ α, (((![0, 1] : Fin 2 → ℝ) α : ℝ) : ℂ) • tetragonalECoupling α) *
      ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ = 0 :=
  jahn_teller_symmetry_average_eq_zero eUnitary modesHom tetragonalECoupling
    tetragonalECoupling_invariant (fun x hx => tetragonalModes_no_fixed x hx) ![0, 1]

-- SY-10.9: the hypotheses hold together for the coupling `(σ_z, σ_x)` itself.
example : ∃ F : Fin 2 → ℝ, ∀ α, tetragonalECoupling α = (F α : ℂ) • tetragonalECoupling α :=
  tetragonalECoupling_unique tetragonalECoupling
    (fun α => by
      fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [tetragonalECoupling, Matrix.conjTranspose_apply])
    tetragonalECoupling_invariant

-- SY-10.10, known answer: the coupling `(σ_z, σ_x)`, with the mode transforming by `E`
-- instead of `b₁ ⊕ b₂`, is not symmetric (it would have to vanish).
example : ¬ ∀ (g : DihedralGroup 4) (q : Fin 2 → ℝ),
    (tetragonalE g).map ((↑) : ℝ → ℂ) * (∑ α, ((q α : ℝ) : ℂ) • tetragonalECoupling α) *
        ((tetragonalE g).map ((↑) : ℝ → ℂ))ᴴ =
      ∑ α, (((tetragonalE g *ᵥ q) α : ℝ) : ℂ) • tetragonalECoupling α := by
  intro h
  have h00 := congrFun (congrFun (tetragonal_no_e_coupling tetragonalECoupling h 0) 0) 0
  simp [tetragonalECoupling] at h00

-- SY-10.11: all hypotheses hold for `F = (1, 0)`, `Q = (1, 0)`, `E₀ = 0`, `k = 1`.
example := jahn_teller_tetragonal_e_b ![1, 0] ![1, 0] ⟨0, by simp, by simp⟩ 0 1 (by norm_num)

-- Known answer at `t = 1/2` for a pure `b₁` distortion: the branches `-1/4` and `3/4`.
example :
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          ((((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) • tetragonalECoupling α)) *ᵥ ![0, 1] =
        (-1 / 4 : ℂ) • ![0, 1]) ∧
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          ((((![1, 0] : Fin 2 → ℝ) α : ℝ) : ℂ) • tetragonalECoupling α)) *ᵥ ![1, 0] =
        (3 / 4 : ℂ) • ![1, 0]) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [tetragonalECoupling, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct]

-- Known answer at `t = 1/2` for a pure `b₂` distortion: the same branches on `(1, -1)`, `(1, 1)`.
example :
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![0, 1] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          ((((![0, 1] : Fin 2 → ℝ) α : ℝ) : ℂ) • tetragonalECoupling α)) *ᵥ ![1, -1] =
        (-1 / 4 : ℂ) • ![1, -1]) ∧
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℂ) • ∑ α, (((![0, 1] : Fin 2 → ℝ) α : ℝ) : ℂ) •
          ((((![0, 1] : Fin 2 → ℝ) α : ℝ) : ℂ) • tetragonalECoupling α)) *ᵥ ![1, 1] =
        (3 / 4 : ℂ) • ![1, 1]) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [tetragonalECoupling, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct]

end CoelestisTest.Symmetry
