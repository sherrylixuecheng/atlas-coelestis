import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Physlib.Relativity.LorentzGroup.Basic

/-!
# SR-15 · Lorentz transformation of `E` and `B` and the field invariants (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/FieldTransformation.lean`,
under the same names.

**Theory.** The electric and magnetic fields at a spacetime point form one antisymmetric rank-2
tensor `F^{μν}`. Under a Lorentz transformation `x'^μ = Λ^μ_ν x^ν` it transforms as
`F'^{μν} = Λ^μ_α Λ^ν_β F^{αβ}`, i.e. `F' = Λ F Λᵀ`. For a pure boost with velocity `v⃗` this gives
`E'_∥ = E_∥`, `E'_⊥ = γ (E⃗ + v⃗ × B⃗)_⊥`, `B'_∥ = B_∥`, `B'_⊥ = γ (B⃗ - v⃗ × E⃗/c²)_⊥`.
The scalar `F_{μν}F^{μν} = 2 (B² - E²/c²)` and pseudoscalar
`(1/8) ε_{μνρσ} F^{μν} F^{ρσ} = E⃗·B⃗/c` give invariance of `E² - c² B²` under the full
Lorentz group and of `E⃗·B⃗` under transformations of determinant `1`. Hence a purely electric
field (`B⃗ = 0`, `E⃗ ≠ 0`) is not purely magnetic in any other frame, and vice versa.

**Setting and conventions.** SI units with `c` explicit (`c ≠ 0`; physically `c > 0`), coordinates
`x = (ct, x⃗)`, index type `Fin 1 ⊕ Fin 3` with time first, Physlib's Minkowski matrix
`η = diag(1, -1, -1, -1)` and Physlib's `LorentzGroup 3 = {Λ | Λᵀ η Λ = η}` (as matrices).
Three-vectors are `Fin 3 → ℝ` with Mathlib's dot product `⬝ᵥ` and cross product `⨯₃`.
The field tensor is contravariant, `F^{0i} = -E_i/c`, `F^{ij} = -ε_{ijk} B_k` (Jackson's sign
convention); `faradayMatrix c E B` builds it and `electricPart`, `magneticPart` read the fields
back off any matrix. The boost `vectorBoostMatrix c v` is the rotation-free boost to the frame
moving with velocity `v⃗`, for arbitrary direction of `v⃗`.

**Assumptions** (explicit hypotheses): `hc : c ≠ 0`; `hv : v⃗·v⃗ < c²` for the boost results that
use `γ² (1 - v²/c²) = 1` (the `E⃗'` formula holds without it); `hΛ : Λ ∈ LorentzGroup 3` for the
invariants; `hProper : det Λ = 1` for the invariance of `E⃗·B⃗` (a parity-reversing `Λ` flips its
sign, `emField_invariants`). Orthochronicity is not needed for the invariants.

**Not covered here.** Fields as functions on spacetime and Maxwell's equations (their Lorentz
covariance is SR-05, imported from Physlib); the converse classification of fields by their
invariants (e.g. that a frame with `E⃗ ∥ B⃗` or with one field zero exists); Lorentz
transformations of potentials, charges and currents; media (`D⃗`, `H⃗`); Gaussian or other unit
systems.

**Proof sketch.**
1. `F_{μν}F^{μν} = tr(η F η Fᵀ)`; with `Λᵀ η Λ = η` and cyclicity of the trace,
   `tr(η ΛFΛᵀ η ΛFᵀΛᵀ) = tr(η F η Fᵀ)`.
2. `Pf(Λ F Λᵀ) = det Λ · Pf F` is a polynomial identity in the 16 entries of `Λ` and the 6
   independent entries of `F`: expand the `4 × 4` determinant (Laplace along the first row) and
   close with `ring`.
3. Evaluating both invariants on `faradayMatrix c E B` gives `2 (B² - E²/c²)` and `E⃗·B⃗/c`; since
   `Λ F Λᵀ` is antisymmetric it is `faradayMatrix c E' B'`, which gives the invariants for the
   fields.
4. For the boost, write `β⃗ = v⃗/c`, `K = γ²/(1+γ)`; the two identities `γ² = K(1+γ)` and
   `K β² = γ - 1` (from `γ² (1 - β²) = 1`) reduce membership in the Lorentz group, `det = 1` and the
   component formulas to `linear_combination` steps.
5. A pure electric field has `E² - c² B² = E² > 0`, so `E⃗' = 0` would force `-c² B'² > 0`.

Catalogue id SR-15 (propositions SR-15.1 … SR-15.11).
-/

open Matrix

namespace Coelestis.SpecialRelativity

/-- The contravariant electromagnetic field-strength tensor `F^{μν}` of an electric field `E⃗` and a
magnetic field `B⃗` (SI units, `x⁰ = ct`, time index `Sum.inl 0` first), in Jackson's convention:
```
         ⎛  0     -E₁/c  -E₂/c  -E₃/c ⎞
F^{μν} = ⎜ E₁/c     0     -B₃     B₂  ⎟
         ⎜ E₂/c    B₃      0     -B₁  ⎟
         ⎝ E₃/c   -B₂     B₁      0   ⎠
```
(components written `1, 2, 3` here and indexed `0, 1, 2` in Lean). It is antisymmetric
(`faradayMatrix_transpose`). -/
noncomputable def faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j => -E j / c) (Matrix.of fun i _ => E i / c)
    !![0, -B 2, B 1; B 2, 0, -B 0; -B 1, B 0, 0]

/-- The electric field read off an antisymmetric tensor `F^{μν}`: `E_i = c F^{i0}`. -/
def electricPart (c : ℝ) (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : Fin 3 → ℝ :=
  fun i => c * F (Sum.inr i) (Sum.inl 0)

/-- The magnetic field read off an antisymmetric tensor `F^{μν}`:
`B₁ = F^{32}`, `B₂ = F^{13}`, `B₃ = F^{21}`. -/
def magneticPart (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : Fin 3 → ℝ :=
  ![F (Sum.inr 2) (Sum.inr 1), F (Sum.inr 0) (Sum.inr 2), F (Sum.inr 1) (Sum.inr 0)]

/-- The scalar invariant `F_{μν} F^{μν}`, with indices lowered by Physlib's Minkowski matrix
`η = diag(1, -1, -1, -1)`: `F_{μν} = (η F η)_{μν}`. -/
def faradayScalar (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : ℝ :=
  ∑ μ, ∑ ν, (minkowskiMatrix * F * minkowskiMatrix :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) μ ν * F μ ν

/-- The Pfaffian `Pf F = F^{01} F^{23} - F^{02} F^{13} + F^{03} F^{12}` of a `4 × 4` matrix
(time index first). For antisymmetric `F` it equals `(1/8) ε_{μνρσ} F^{μν} F^{ρσ}` with
`ε_{0123} = 1`, the pseudoscalar invariant (the coefficient of `F ∧ F`, up to a
convention-dependent constant factor). -/
def faradayPfaffian (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) : ℝ :=
  F (Sum.inl 0) (Sum.inr 0) * F (Sum.inr 1) (Sum.inr 2)
    - F (Sum.inl 0) (Sum.inr 1) * F (Sum.inr 0) (Sum.inr 2)
    + F (Sum.inl 0) (Sum.inr 2) * F (Sum.inr 0) (Sum.inr 1)

/-- The Lorentz factor `γ = 1 / √(1 - |v⃗|²/c²)` of a velocity `v⃗`. -/
noncomputable def vectorBoostGamma (c : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  1 / Real.sqrt (1 - v ⬝ᵥ v / c ^ 2)

/-- The pure Lorentz boost with velocity `v⃗` (no rotation), acting on contravariant coordinates
`x = (ct, x⃗)` as `x' = Λ x`, where `S'` moves with velocity `v⃗` relative to `S`. With `β⃗ = v⃗/c`:
`Λ⁰₀ = γ`, `Λ⁰ⱼ = Λʲ₀ = -γ βⱼ`, `Λⁱⱼ = δᵢⱼ + γ²/(1+γ) βᵢ βⱼ`, i.e.
`t' = γ (t - v⃗·x⃗/c²)` and `x⃗' = x⃗ + (γ²/(1+γ)) (β⃗·x⃗) β⃗ - γ v⃗ t`. The factor `γ²/(1+γ)` equals
`(γ - 1)/β²` and avoids the division by `β²` at `v⃗ = 0`. -/
noncomputable def vectorBoostMatrix (c : ℝ) (v : Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => vectorBoostGamma c v)
    (Matrix.of fun _ j => -vectorBoostGamma c v * v j / c)
    (Matrix.of fun i _ => -vectorBoostGamma c v * v i / c)
    (1 + Matrix.of fun i j => vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * v i * v j / c ^ 2)

/-! ### Helpers -/

private lemma det_expand (Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    Λ.det =
      Λ (Sum.inl 0) (Sum.inl 0) *
        (Λ (Sum.inr 0) (Sum.inr 0) *
            (Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inr 1)) -
          Λ (Sum.inr 0) (Sum.inr 1) *
            (Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inr 0)) +
          Λ (Sum.inr 0) (Sum.inr 2) *
            (Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inr 1) -
              Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inr 0))) -
      Λ (Sum.inl 0) (Sum.inr 0) *
        (Λ (Sum.inr 0) (Sum.inl 0) *
            (Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inr 1)) -
          Λ (Sum.inr 0) (Sum.inr 1) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inl 0)) +
          Λ (Sum.inr 0) (Sum.inr 2) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 1) -
              Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inl 0))) +
      Λ (Sum.inl 0) (Sum.inr 1) *
        (Λ (Sum.inr 0) (Sum.inl 0) *
            (Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inr 0)) -
          Λ (Sum.inr 0) (Sum.inr 0) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 2) -
              Λ (Sum.inr 1) (Sum.inr 2) * Λ (Sum.inr 2) (Sum.inl 0)) +
          Λ (Sum.inr 0) (Sum.inr 2) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 0) -
              Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inl 0))) -
      Λ (Sum.inl 0) (Sum.inr 2) *
        (Λ (Sum.inr 0) (Sum.inl 0) *
            (Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inr 1) -
              Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inr 0)) -
          Λ (Sum.inr 0) (Sum.inr 0) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 1) -
              Λ (Sum.inr 1) (Sum.inr 1) * Λ (Sum.inr 2) (Sum.inl 0)) +
          Λ (Sum.inr 0) (Sum.inr 1) *
            (Λ (Sum.inr 1) (Sum.inl 0) * Λ (Sum.inr 2) (Sum.inr 0) -
              Λ (Sum.inr 1) (Sum.inr 0) * Λ (Sum.inr 2) (Sum.inl 0))) := by
  rw [← Matrix.det_reindex_self finSumFinEquiv Λ]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_isEmpty,
    Matrix.submatrix_apply, Matrix.reindex_apply]
  have timeIndex : (finSumFinEquiv.symm (0 : Fin 4) : Fin 1 ⊕ Fin 3) = Sum.inl 0 := rfl
  have spaceIndex0 : (finSumFinEquiv.symm (1 : Fin 4) : Fin 1 ⊕ Fin 3) = Sum.inr 0 := rfl
  have spaceIndex1 : (finSumFinEquiv.symm (2 : Fin 4) : Fin 1 ⊕ Fin 3) = Sum.inr 1 := rfl
  have spaceIndex2 : (finSumFinEquiv.symm (3 : Fin 4) : Fin 1 ⊕ Fin 3) = Sum.inr 2 := rfl
  simp [Fin.succAbove, timeIndex, spaceIndex0, spaceIndex1, spaceIndex2, Fin.lt_def]
  ring

/-- **Pseudoscalar invariant.** For any `4 × 4` matrix `Λ` and antisymmetric `F`,
`Pf(Λ F Λᵀ) = det Λ · Pf F`. -/
theorem faradayPfaffian_transform (Λ F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
    (hAnti : Fᵀ = -F) :
    faradayPfaffian (Λ * F * Λᵀ) = Λ.det * faradayPfaffian F := by
  have h : ∀ i j, F j i = - F i j := fun i j => by
    have := congrFun (congrFun hAnti i) j; simpa using this
  have hd : ∀ i, F i i = 0 := fun i => by have := h i i; linarith
  rw [det_expand]
  simp only [faradayPfaffian, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hd]
  rw [h (Sum.inr 0) (Sum.inl 0), h (Sum.inr 1) (Sum.inl 0), h (Sum.inr 2) (Sum.inl 0),
    h (Sum.inr 1) (Sum.inr 0), h (Sum.inr 2) (Sum.inr 0), h (Sum.inr 2) (Sum.inr 1)]
  ring


private lemma minkowski_eq : (minkowskiMatrix : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) =
    Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => -1) := rfl

/-! ### Fields and the tensor -/

/-- The electric part of `faradayMatrix c E B` is `E` (for `c ≠ 0`). -/
theorem electricPart_faradayMatrix {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (faradayMatrix c E B) = E := by
  funext i
  simp [electricPart, faradayMatrix]
  field_simp

/-- The magnetic part of `faradayMatrix c E B` is `B`. -/
theorem magneticPart_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    magneticPart (faradayMatrix c E B) = B := by
  funext i; fin_cases i <;> simp [magneticPart, faradayMatrix]

/-- `F^{μν}` is antisymmetric. -/
theorem faradayMatrix_transpose (c : ℝ) (E B : Fin 3 → ℝ) :
    (faradayMatrix c E B)ᵀ = -faradayMatrix c E B := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [faradayMatrix, neg_div]

/-- Every antisymmetric `4 × 4` matrix is the field tensor of its electric and magnetic parts:
fields at a point and antisymmetric rank-2 tensors are the same data (for `c ≠ 0`). -/
theorem faradayMatrix_electricPart_magneticPart {c : ℝ} (hc : c ≠ 0)
    {F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ} (hAnti : Fᵀ = -F) :
    faradayMatrix c (electricPart c F) (magneticPart F) = F := by
  have h : ∀ i j, F j i = - F i j := fun i j => by
    have := congrFun (congrFun hAnti i) j; simpa using this
  have hd : ∀ i, F i i = 0 := fun i => by have := h i i; linarith
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [faradayMatrix, electricPart, magneticPart, hd] <;> field_simp <;>
    (rw [h]; ring)

/-- The tensor transformation `F ↦ Λ F Λᵀ` preserves antisymmetry. -/
theorem faraday_transpose_conj_antisymm (Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
    {F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ} (hAnti : Fᵀ = -F) :
    (Λ * F * Λᵀ)ᵀ = -(Λ * F * Λᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAnti]
  simp [Matrix.mul_assoc]

/-! ### Invariants -/

private lemma faradayScalar_eq_trace (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    faradayScalar F = Matrix.trace (minkowskiMatrix * F * minkowskiMatrix * Fᵀ) := by
  simp [faradayScalar, Matrix.trace, Matrix.mul_apply (M := minkowskiMatrix * F * minkowskiMatrix)
    (N := Fᵀ)]

/-- **Scalar invariant.** `F_{μν} F^{μν}` is unchanged by `F ↦ Λ F Λᵀ` for every `Λ` in the
(full) Lorentz group. -/
theorem faradayScalar_lorentz {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    faradayScalar (Λ * F * Λᵀ) = faradayScalar F := by
  have hL : Λᵀ * minkowskiMatrix * Λ = minkowskiMatrix :=
    (LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ).mp hΛ
  rw [faradayScalar_eq_trace, faradayScalar_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc _ = Matrix.trace ((minkowskiMatrix * Λ * F) * ((Λᵀ * minkowskiMatrix * Λ) * (Fᵀ * Λᵀ))) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((minkowskiMatrix * Λ * F) * (minkowskiMatrix * (Fᵀ * Λᵀ))) := by rw [hL]
    _ = Matrix.trace ((minkowskiMatrix * (Fᵀ * Λᵀ)) * (minkowskiMatrix * Λ * F)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((minkowskiMatrix * Fᵀ) * ((Λᵀ * minkowskiMatrix * Λ) * F)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((minkowskiMatrix * Fᵀ) * (minkowskiMatrix * F)) := by rw [hL]
    _ = Matrix.trace ((minkowskiMatrix * F) * (minkowskiMatrix * Fᵀ)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `F_{μν} F^{μν} = 2 (B² - E²/c²)`. -/
theorem faradayScalar_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    faradayScalar (faradayMatrix c E B) = 2 * (B ⬝ᵥ B - E ⬝ᵥ E / c ^ 2) := by
  simp [faradayScalar, faradayMatrix, minkowski_eq, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_three, dotProduct]
  ring

/-- `Pf F = E⃗ · B⃗ / c`. -/
theorem faradayPfaffian_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    faradayPfaffian (faradayMatrix c E B) = E ⬝ᵥ B / c := by
  simp [faradayPfaffian, faradayMatrix, dotProduct, Fin.sum_univ_three]
  ring

/-! ### Boosts: algebraic core in `β = v / c` -/

/-- The boost matrix written with `β = v/c`, `γ = g` and `K = γ²/(1+γ)` as free parameters. -/
private def boostCore (g K : ℝ) (β : Fin 3 → ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => g) (Matrix.of fun _ j => -g * β j)
    (Matrix.of fun i _ => -g * β i) (1 + Matrix.of fun i j => K * β i * β j)

/-- The field tensor written with `ε = E/c`. -/
private def faradayCore (ε B : Fin 3 → ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j => -ε j) (Matrix.of fun i _ => ε i)
    !![0, -B 2, B 1; B 2, 0, -B 0; -B 1, B 0, 0]

private lemma vectorBoostMatrix_eq_core (c : ℝ) (v : Fin 3 → ℝ) :
    vectorBoostMatrix c v = boostCore (vectorBoostGamma c v) (vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v))
      (fun i => v i / c) := by
  ext (i | i) (j | j) <;> simp [vectorBoostMatrix, boostCore, Matrix.one_apply] <;> ring

private lemma faradayMatrix_eq_core (c : ℝ) (E B : Fin 3 → ℝ) :
    faradayMatrix c E B = faradayCore (fun i => E i / c) B := by
  ext (i | i) (j | j) <;> simp [faradayMatrix, faradayCore, neg_div]

section core
variable {g K : ℝ} {β : Fin 3 → ℝ}

private lemma core_mem (hg2 : g ^ 2 = K * (1 + g))
    (hK : K * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = g - 1) :
    (boostCore g K β)ᵀ * minkowskiMatrix * boostCore g K β = minkowskiMatrix := by
  rw [minkowski_eq]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
  simp [boostCore, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
    Matrix.one_apply] <;>
  first
  | linear_combination (-(β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2)) * hg2 - (1 + g) * hK
  | linear_combination ((β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2)) * hg2 + (1 + g) * hK
  | linear_combination (g * β 0) * hK
  | linear_combination (g * β 1) * hK
  | linear_combination (g * β 2) * hK
  | linear_combination (-g * β 0) * hK
  | linear_combination (-g * β 1) * hK
  | linear_combination (-g * β 2) * hK
  | linear_combination (β 0 * β 0) * hg2 - (β 0 * β 0 * K) * hK
  | linear_combination (β 0 * β 1) * hg2 - (β 0 * β 1 * K) * hK
  | linear_combination (β 0 * β 2) * hg2 - (β 0 * β 2 * K) * hK
  | linear_combination (β 1 * β 1) * hg2 - (β 1 * β 1 * K) * hK
  | linear_combination (β 1 * β 2) * hg2 - (β 1 * β 2 * K) * hK
  | linear_combination (β 2 * β 2) * hg2 - (β 2 * β 2 * K) * hK

private lemma core_det (hg2 : g ^ 2 = K * (1 + g))
    (hK : K * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = g - 1) :
    (boostCore g K β).det = 1 := by
  rw [det_expand]
  simp [boostCore]
  linear_combination (-(β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2)) * hg2 + (g - 1 - g) * hK

private lemma core_electric (ε B : Fin 3 → ℝ) (hg2 : g ^ 2 = K * (1 + g)) (i : Fin 3) :
    (boostCore g K β * faradayCore ε B * (boostCore g K β)ᵀ) (Sum.inr i) (Sum.inl 0) =
      g * (ε i + (β ⨯₃ B) i) - K * (β ⬝ᵥ ε) * β i := by
  fin_cases i <;>
  simp [boostCore, faradayCore, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
    Matrix.one_apply, cross_apply, dotProduct] <;>
  first
  | linear_combination (β 0 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2
  | linear_combination (-β 0 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2
  | linear_combination (β 1 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2
  | linear_combination (-β 1 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2
  | linear_combination (β 2 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2
  | linear_combination (-β 2 * (β 0 * ε 0 + β 1 * ε 1 + β 2 * ε 2)) * hg2

private lemma core_magnetic (ε B : Fin 3 → ℝ)
    (hK : K * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) = g - 1) (m : Fin 3) :
    magneticPart (boostCore g K β * faradayCore ε B * (boostCore g K β)ᵀ) m =
      g * (B m - (β ⨯₃ ε) m) - K * (β ⬝ᵥ B) * β m := by
  fin_cases m <;>
  simp [magneticPart, boostCore, faradayCore, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_three, Matrix.one_apply, cross_apply, dotProduct] <;>
  first
  | linear_combination (B 0) * hK
  | linear_combination (-B 0) * hK
  | linear_combination (B 1) * hK
  | linear_combination (-B 1) * hK
  | linear_combination (B 2) * hK

end core

/-! ### The Lorentz factor -/

private lemma vectorBoostGamma_nonneg (c : ℝ) (v : Fin 3 → ℝ) : 0 ≤ vectorBoostGamma c v := by
  unfold vectorBoostGamma; positivity

private lemma one_add_vectorBoostGamma_ne (c : ℝ) (v : Fin 3 → ℝ) : 1 + vectorBoostGamma c v ≠ 0 := by
  have := vectorBoostGamma_nonneg c v; positivity

private lemma vectorBoostGamma_hg2 (c : ℝ) (v : Fin 3 → ℝ) :
    vectorBoostGamma c v ^ 2 = vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * (1 + vectorBoostGamma c v) := by
  rw [div_mul_cancel₀ _ (one_add_vectorBoostGamma_ne c v)]

private lemma vectorBoostGamma_sq {c : ℝ} {v : Fin 3 → ℝ} (hc : c ≠ 0) (hv : v ⬝ᵥ v < c ^ 2) :
    vectorBoostGamma c v ^ 2 * (1 - v ⬝ᵥ v / c ^ 2) = 1 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hx : 0 < 1 - v ⬝ᵥ v / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]; exact hv
  rw [vectorBoostGamma, div_pow, Real.sq_sqrt hx.le]
  field_simp

private lemma vectorBoostGamma_hK {c : ℝ} {v : Fin 3 → ℝ} (hc : c ≠ 0) (hv : v ⬝ᵥ v < c ^ 2) :
    vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) *
      ((v 0 / c) ^ 2 + (v 1 / c) ^ 2 + (v 2 / c) ^ 2) = vectorBoostGamma c v - 1 := by
  have h := vectorBoostGamma_sq hc hv
  have h1 := one_add_vectorBoostGamma_ne c v
  simp only [dotProduct, Fin.sum_univ_three] at h
  field_simp
  field_simp at h
  linear_combination (-1 : ℝ) * h

/-! ### Main results -/

/-- For `|v⃗| < c` the boost is a proper orthochronous Lorentz transformation: it lies in Physlib's
`LorentzGroup 3` (`Λᵀ η Λ = η`), has determinant `1`, and `Λ⁰₀ = γ ≥ 1`. -/
theorem vectorBoostMatrix_properOrthochronous {c : ℝ} {v : Fin 3 → ℝ} (hc : c ≠ 0)
    (hv : v ⬝ᵥ v < c ^ 2) :
    vectorBoostMatrix c v ∈ LorentzGroup 3 ∧ (vectorBoostMatrix c v).det = 1 ∧
      1 ≤ vectorBoostMatrix c v (Sum.inl 0) (Sum.inl 0) := by
  have hg2 := vectorBoostGamma_hg2 c v
  have hK := vectorBoostGamma_hK hc hv
  refine ⟨?_, ?_, ?_⟩
  · rw [LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self, vectorBoostMatrix_eq_core]
    exact core_mem hg2 hK
  · rw [vectorBoostMatrix_eq_core]; exact core_det hg2 hK
  · have h := vectorBoostGamma_sq hc hv
    have hg := vectorBoostGamma_nonneg c v
    have hc2 : 0 < c ^ 2 := by positivity
    have hs : 0 ≤ v ⬝ᵥ v / c ^ 2 := div_nonneg (by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]) hc2.le
    simp only [vectorBoostMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    nlinarith

/-- **Boost formula for `E⃗`.** The electric field in the boosted frame, read off
`F' = Λ F Λᵀ`, is `E⃗' = γ (E⃗ + v⃗ × B⃗) - (γ²/(1+γ)) (v⃗·E⃗) v⃗ / c²`. -/
theorem vectorBoost_electricPart {c : ℝ} (hc : c ≠ 0) (v E B : Fin 3 → ℝ) :
    electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
      vectorBoostGamma c v • (E + v ⨯₃ B) -
        (vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * (v ⬝ᵥ E) / c ^ 2) • v := by
  funext i
  have h := core_electric (β := fun i => v i / c) (fun i => E i / c) B (vectorBoostGamma_hg2 c v) i
  rw [← vectorBoostMatrix_eq_core, ← faradayMatrix_eq_core] at h
  simp only [electricPart, h]
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> field_simp

/-- **Boost formula for `B⃗`.** The magnetic field in the boosted frame is
`B⃗' = γ (B⃗ - v⃗ × E⃗ / c²) - (γ²/(1+γ)) (v⃗·B⃗) v⃗ / c²`. -/
theorem vectorBoost_magneticPart {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B : Fin 3 → ℝ) :
    magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
      vectorBoostGamma c v • (B - (1 / c ^ 2) • (v ⨯₃ E)) -
        (vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * (v ⬝ᵥ B) / c ^ 2) • v := by
  funext m
  have h := core_magnetic (β := fun i => v i / c) (fun i => E i / c) B (vectorBoostGamma_hK hc hv) m
  rw [← vectorBoostMatrix_eq_core, ← faradayMatrix_eq_core] at h
  rw [h]
  fin_cases m <;> simp [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> field_simp

/-- **Parallel components are unchanged:** `v⃗·E⃗' = v⃗·E⃗` and `v⃗·B⃗' = v⃗·B⃗`, i.e.
`E'_∥ = E_∥` and `B'_∥ = B_∥`. -/
theorem vectorBoost_parallel {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B : Fin 3 → ℝ) :
    v ⬝ᵥ electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) = v ⬝ᵥ E ∧
      v ⬝ᵥ magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        v ⬝ᵥ B := by
  have h := vectorBoostGamma_sq hc hv
  have h1 := one_add_vectorBoostGamma_ne c v
  rw [vectorBoost_electricPart hc, vectorBoost_magneticPart hc hv]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dot_self_cross]
  field_simp at h
  constructor
  · field_simp; linear_combination (v ⬝ᵥ E) * h
  · field_simp; linear_combination (v ⬝ᵥ B) * h

/-- **Perpendicular components:** for every `w⃗ ⊥ v⃗`, `w⃗·E⃗' = γ w⃗·(E⃗ + v⃗ × B⃗)` and
`w⃗·B⃗' = γ w⃗·(B⃗ - v⃗ × E⃗/c²)`, i.e. `E'_⊥ = γ (E⃗ + v⃗ × B⃗)_⊥` and
`B'_⊥ = γ (B⃗ - v⃗ × E⃗/c²)_⊥`. -/
theorem vectorBoost_perpendicular {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B w : Fin 3 → ℝ) (hPerp : w ⬝ᵥ v = 0) :
    w ⬝ᵥ electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        vectorBoostGamma c v * (w ⬝ᵥ (E + v ⨯₃ B)) ∧
      w ⬝ᵥ magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        vectorBoostGamma c v * (w ⬝ᵥ (B - (1 / c ^ 2) • (v ⨯₃ E))) := by
  rw [vectorBoost_electricPart hc, vectorBoost_magneticPart hc hv]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hPerp, mul_zero, sub_zero]
  constructor <;> trivial

/-- **Field invariants under any Lorentz transformation.** For `Λ` in the Lorentz group and
`F' = Λ F Λᵀ`: `E'² - c² B'² = E² - c² B²` and `E⃗'·B⃗' = det Λ · E⃗·B⃗`. -/
theorem emField_invariants {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ electricPart c (Λ * faradayMatrix c E B * Λᵀ)
        - c ^ 2 * (magneticPart (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ
          magneticPart (Λ * faradayMatrix c E B * Λᵀ)) = E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B) ∧
      electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ magneticPart (Λ * faradayMatrix c E B * Λᵀ)
        = Λ.det * (E ⬝ᵥ B) := by
  set F' := Λ * faradayMatrix c E B * Λᵀ with hF'
  have hAnti := faraday_transpose_conj_antisymm Λ (faradayMatrix_transpose c E B)
  rw [← hF'] at hAnti
  have hrec := faradayMatrix_electricPart_magneticPart hc hAnti
  have hS := faradayScalar_lorentz hΛ (faradayMatrix c E B)
  have hP := faradayPfaffian_transform Λ (faradayMatrix c E B) (faradayMatrix_transpose c E B)
  rw [← hF', ← hrec, faradayScalar_faradayMatrix, faradayScalar_faradayMatrix] at hS
  rw [← hF', ← hrec, faradayPfaffian_faradayMatrix, faradayPfaffian_faradayMatrix] at hP
  constructor
  · field_simp at hS; linear_combination (-1 : ℝ) * hS
  · field_simp at hP; linear_combination hP

/-- **Field invariants under proper Lorentz transformations (SR-15 main result).** For `Λ` in the
Lorentz group with `det Λ = 1` (in particular every proper orthochronous `Λ`, such as the boosts
`vectorBoostMatrix c v`): `E'² - c² B'² = E² - c² B²` and `E⃗'·B⃗' = E⃗·B⃗`. -/
theorem emField_invariants_proper {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) (hProper : Λ.det = 1) {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ electricPart c (Λ * faradayMatrix c E B * Λᵀ)
        - c ^ 2 * (magneticPart (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ
          magneticPart (Λ * faradayMatrix c E B * Λᵀ)) = E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B) ∧
      electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ magneticPart (Λ * faradayMatrix c E B * Λᵀ)
        = E ⬝ᵥ B := by
  have h := emField_invariants hΛ hc E B
  rw [hProper, one_mul] at h
  exact h

private lemma dot_self_nonneg' (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

private lemma dot_self_pos' {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (dot_self_nonneg' x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

/-- **A pure electric field is never a pure magnetic field in another frame.** If `B⃗ = 0` and
`E⃗ ≠ 0` in one frame, the electric field after any Lorentz transformation is nonzero. -/
theorem pure_electric_not_pure_magnetic {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) {E : Fin 3 → ℝ} (hE : E ≠ 0) :
    electricPart c (Λ * faradayMatrix c E 0 * Λᵀ) ≠ 0 := by
  intro h0
  have h := (emField_invariants hΛ hc E 0).1
  rw [h0] at h
  have hEE : 0 < E ⬝ᵥ E := dot_self_pos' hE
  have hBB := dot_self_nonneg' (magneticPart (Λ * faradayMatrix c E 0 * Λᵀ))
  simp at h
  nlinarith [sq_nonneg c]

/-- **A pure magnetic field is never a pure electric field in another frame.** If `E⃗ = 0` and
`B⃗ ≠ 0`, the magnetic field after any Lorentz transformation is nonzero. -/
theorem pure_magnetic_not_pure_electric {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) {B : Fin 3 → ℝ} (hB : B ≠ 0) :
    magneticPart (Λ * faradayMatrix c 0 B * Λᵀ) ≠ 0 := by
  intro h0
  have h := (emField_invariants hΛ hc 0 B).1
  rw [h0] at h
  have hBB : 0 < B ⬝ᵥ B := dot_self_pos' hB
  have hEE := dot_self_nonneg' (electricPart c (Λ * faradayMatrix c 0 B * Λᵀ))
  have hc2 : 0 < c ^ 2 := by positivity
  simp at h
  nlinarith [mul_pos hc2 hBB]

end Coelestis.SpecialRelativity
