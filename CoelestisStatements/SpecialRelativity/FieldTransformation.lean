import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Physlib.Relativity.LorentzGroup.Basic

/-!
# SR-15 · Lorentz transformation of `E` and `B` and the field invariants (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/FieldTransformation.lean` under the same names,
and `lake comparator` checks that they prove exactly these statements. Catalogue id SR-15.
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

/-- **Pseudoscalar invariant.** For any `4 × 4` matrix `Λ` and antisymmetric `F`,
`Pf(Λ F Λᵀ) = det Λ · Pf F`. -/
theorem faradayPfaffian_transform (Λ F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
    (hAnti : Fᵀ = -F) :
    faradayPfaffian (Λ * F * Λᵀ) = Λ.det * faradayPfaffian F := by
  sorry

/-- The electric part of `faradayMatrix c E B` is `E` (for `c ≠ 0`). -/
theorem electricPart_faradayMatrix {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (faradayMatrix c E B) = E := by
  sorry

/-- The magnetic part of `faradayMatrix c E B` is `B`. -/
theorem magneticPart_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    magneticPart (faradayMatrix c E B) = B := by
  sorry

/-- `F^{μν}` is antisymmetric. -/
theorem faradayMatrix_transpose (c : ℝ) (E B : Fin 3 → ℝ) :
    (faradayMatrix c E B)ᵀ = -faradayMatrix c E B := by
  sorry

/-- Every antisymmetric `4 × 4` matrix is the field tensor of its electric and magnetic parts:
fields at a point and antisymmetric rank-2 tensors are the same data (for `c ≠ 0`). -/
theorem faradayMatrix_electricPart_magneticPart {c : ℝ} (hc : c ≠ 0)
    {F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ} (hAnti : Fᵀ = -F) :
    faradayMatrix c (electricPart c F) (magneticPart F) = F := by
  sorry

/-- The tensor transformation `F ↦ Λ F Λᵀ` preserves antisymmetry. -/
theorem faraday_transpose_conj_antisymm (Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
    {F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ} (hAnti : Fᵀ = -F) :
    (Λ * F * Λᵀ)ᵀ = -(Λ * F * Λᵀ) := by
  sorry

/-- **Scalar invariant.** `F_{μν} F^{μν}` is unchanged by `F ↦ Λ F Λᵀ` for every `Λ` in the
(full) Lorentz group. -/
theorem faradayScalar_lorentz {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) (F : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    faradayScalar (Λ * F * Λᵀ) = faradayScalar F := by
  sorry

/-- `F_{μν} F^{μν} = 2 (B² - E²/c²)`. -/
theorem faradayScalar_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    faradayScalar (faradayMatrix c E B) = 2 * (B ⬝ᵥ B - E ⬝ᵥ E / c ^ 2) := by
  sorry

/-- `Pf F = E⃗ · B⃗ / c`. -/
theorem faradayPfaffian_faradayMatrix (c : ℝ) (E B : Fin 3 → ℝ) :
    faradayPfaffian (faradayMatrix c E B) = E ⬝ᵥ B / c := by
  sorry

/-- For `|v⃗| < c` the boost is a proper orthochronous Lorentz transformation: it lies in Physlib's
`LorentzGroup 3` (`Λᵀ η Λ = η`), has determinant `1`, and `Λ⁰₀ = γ ≥ 1`. -/
theorem vectorBoostMatrix_properOrthochronous {c : ℝ} {v : Fin 3 → ℝ} (hc : c ≠ 0)
    (hv : v ⬝ᵥ v < c ^ 2) :
    vectorBoostMatrix c v ∈ LorentzGroup 3 ∧ (vectorBoostMatrix c v).det = 1 ∧
      1 ≤ vectorBoostMatrix c v (Sum.inl 0) (Sum.inl 0) := by
  sorry

/-- **Boost formula for `E⃗`.** The electric field in the boosted frame, read off
`F' = Λ F Λᵀ`, is `E⃗' = γ (E⃗ + v⃗ × B⃗) - (γ²/(1+γ)) (v⃗·E⃗) v⃗ / c²`. -/
theorem vectorBoost_electricPart {c : ℝ} (hc : c ≠ 0) (v E B : Fin 3 → ℝ) :
    electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
      vectorBoostGamma c v • (E + v ⨯₃ B) -
        (vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * (v ⬝ᵥ E) / c ^ 2) • v := by
  sorry

/-- **Boost formula for `B⃗`.** The magnetic field in the boosted frame is
`B⃗' = γ (B⃗ - v⃗ × E⃗ / c²) - (γ²/(1+γ)) (v⃗·B⃗) v⃗ / c²`. -/
theorem vectorBoost_magneticPart {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B : Fin 3 → ℝ) :
    magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
      vectorBoostGamma c v • (B - (1 / c ^ 2) • (v ⨯₃ E)) -
        (vectorBoostGamma c v ^ 2 / (1 + vectorBoostGamma c v) * (v ⬝ᵥ B) / c ^ 2) • v := by
  sorry

/-- **Parallel components are unchanged:** `v⃗·E⃗' = v⃗·E⃗` and `v⃗·B⃗' = v⃗·B⃗`, i.e.
`E'_∥ = E_∥` and `B'_∥ = B_∥`. -/
theorem vectorBoost_parallel {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B : Fin 3 → ℝ) :
    v ⬝ᵥ electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) = v ⬝ᵥ E ∧
      v ⬝ᵥ magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        v ⬝ᵥ B := by
  sorry

/-- **Perpendicular components:** for every `w⃗ ⊥ v⃗`, `w⃗·E⃗' = γ w⃗·(E⃗ + v⃗ × B⃗)` and
`w⃗·B⃗' = γ w⃗·(B⃗ - v⃗ × E⃗/c²)`, i.e. `E'_⊥ = γ (E⃗ + v⃗ × B⃗)_⊥` and
`B'_⊥ = γ (B⃗ - v⃗ × E⃗/c²)_⊥`. -/
theorem vectorBoost_perpendicular {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v < c ^ 2)
    (E B w : Fin 3 → ℝ) (hPerp : w ⬝ᵥ v = 0) :
    w ⬝ᵥ electricPart c (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        vectorBoostGamma c v * (w ⬝ᵥ (E + v ⨯₃ B)) ∧
      w ⬝ᵥ magneticPart (vectorBoostMatrix c v * faradayMatrix c E B * (vectorBoostMatrix c v)ᵀ) =
        vectorBoostGamma c v * (w ⬝ᵥ (B - (1 / c ^ 2) • (v ⨯₃ E))) := by
  sorry

/-- **Field invariants under any Lorentz transformation.** For `Λ` in the Lorentz group and
`F' = Λ F Λᵀ`: `E'² - c² B'² = E² - c² B²` and `E⃗'·B⃗' = det Λ · E⃗·B⃗`. -/
theorem emField_invariants {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ electricPart c (Λ * faradayMatrix c E B * Λᵀ)
        - c ^ 2 * (magneticPart (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ
          magneticPart (Λ * faradayMatrix c E B * Λᵀ)) = E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B) ∧
      electricPart c (Λ * faradayMatrix c E B * Λᵀ) ⬝ᵥ magneticPart (Λ * faradayMatrix c E B * Λᵀ)
        = Λ.det * (E ⬝ᵥ B) := by
  sorry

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
  sorry

/-- **A pure electric field is never a pure magnetic field in another frame.** If `B⃗ = 0` and
`E⃗ ≠ 0` in one frame, the electric field after any Lorentz transformation is nonzero. -/
theorem pure_electric_not_pure_magnetic {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) {E : Fin 3 → ℝ} (hE : E ≠ 0) :
    electricPart c (Λ * faradayMatrix c E 0 * Λᵀ) ≠ 0 := by
  sorry

/-- **A pure magnetic field is never a pure electric field in another frame.** If `E⃗ = 0` and
`B⃗ ≠ 0`, the magnetic field after any Lorentz transformation is nonzero. -/
theorem pure_magnetic_not_pure_electric {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) {c : ℝ} (hc : c ≠ 0) {B : Fin 3 → ℝ} (hB : B ≠ 0) :
    magneticPart (Λ * faradayMatrix c 0 B * Λᵀ) ≠ 0 := by
  sorry

end Coelestis.SpecialRelativity
