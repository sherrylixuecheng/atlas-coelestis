import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# EL-24 · Jones and Stokes polarization calculus and Malus's law (proof)

**Theory.** The transverse electric field of a monochromatic plane wave travelling along `z` is,
apart from the common factor `e^{i(kz − ωt)}`, a vector `E = (E_x, E_y) ∈ ℂ²`, its *Jones vector*.
A linear, non-depolarizing optical element (polarizer, wave plate, rotator, …) maps it to `M E` for a
2 × 2 complex *Jones matrix* `M`, and elements traversed one after the other compose by the matrix
product (last element on the left). Light that is only partially polarized (quasi-monochromatic,
an incoherent mixture of polarization states) is described by its 2 × 2 *coherency matrix*
`J = ⟨E E†⟩`, `J_ij = ⟨E_i E_j*⟩`, a positive semidefinite Hermitian matrix, and equivalently by its four
real *Stokes parameters*

  `S₀ = J_xx + J_yy`, `S₁ = J_xx − J_yy`, `S₂ = 2 Re J_yx`, `S₃ = 2 Im J_yx`,

so that for a pure state with `E_x = a₁e^{iδ₁}`, `E_y = a₂e^{iδ₂}`: `S₀ = a₁² + a₂²`, `S₁ = a₁² − a₂²`,
`S₂ = 2a₁a₂ cos(δ₂ − δ₁)`, `S₃ = 2a₁a₂ sin(δ₂ − δ₁)`. `S₀` is the intensity. Then

* a Jones element `M` acts on coherency matrices by `J ↦ M J M†`, preserving positivity;
* `S₀ ≥ 0` and `S₁² + S₂² + S₃² ≤ S₀²` for every physical (positive semidefinite) `J`, with equality
  exactly for completely polarized light, i.e. `J = E E†` for a single Jones vector `E`;
* the ideal linear polarizer with transmission axis at angle `θ` to `x` is the projector
  `P(θ) = u uᵀ`, `u = (cos θ, sin θ)`; it transmits the intensity `(S₀ + S₁ cos 2θ + S₂ sin 2θ)/2`;
* **Malus's law**: linearly polarized light of intensity `I` along angle `φ` leaves the polarizer
  with intensity `I cos²(θ − φ)`; unpolarized light `J = (I/2)·1` leaves it with intensity `I/2`.

**Setting.** Finite-dimensional: Jones vectors are `Fin 2 → ℂ` (component `0` is `x`, `1` is `y`),
Jones and coherency matrices are Mathlib's `Matrix (Fin 2) (Fin 2) ℂ`, positivity is Mathlib's
`Matrix.PosSemidef`, `Mᴴ` is the conjugate transpose. Intensity is `|E_x|² + |E_y|²` in units where
the factor `ε₀ c / 2` of the cycle-averaged Poynting flux is 1 (as in EL-03). The coherency matrix of
a pure state is `vecMulVec E (star E)`; a partially polarized beam is modelled as an incoherent
finite mixture `Σ_k p_k E_k E_k†` with weights `p_k ≥ 0` (time or ensemble average of a finite set of
states) or, more generally, as any positive semidefinite `J`.

Convention: the sign of `S₃` (handedness) follows the Jones-vector phase convention `E_j = a_j e^{iδ_j}`
above, with `S₃ = 2a₁a₂ sin(δ₂ − δ₁)` as in Born & Wolf; authors with the opposite time convention
`e^{+iωt}` get the opposite sign of `S₃`. The Stokes inequality and linear-polarizer
formulas are unchanged by this sign change.

**Not covered here.** The derivation of transverse plane waves from Maxwell's equations (EL-06; the
Physlib harmonic-wave polarization ellipse is not linked formally), Mueller matrices as 4 × 4 real
maps and depolarizing elements, the Poincaré sphere as a geometric object, the explicit Jones matrices
of wave plates and rotators, time averaging of genuinely continuous-spectrum fields (the coherency
matrix is taken as given or as a finite mixture), the decomposition of partially polarized light into
polarized plus unpolarized parts, the degree of polarization as a quantity, and non-ideal (partially
transmitting or absorbing) polarizers.

Proof of the statements in `CoelestisStatements/Electromagnetism/JonesStokes.lean`, under the same
names and with the same definitions. Mathlib only.

Proof sketch:
1. Cascading and the congruence `E E† ↦ M E E† M†` are associativity of matrix products
   (`Matrix.mulVec_mulVec`, entrywise computation).
2. For a pure state, `S₀² − S₁² − S₂² − S₃² = 4|E_x|²|E_y|² − 4|E_y E_x*|² = 0`; the polar form follows
   from `e^{iδ} = cos δ + i sin δ` and the subtraction formulas.
3. Mixtures are positive semidefinite by `Matrix.posSemidef_vecMulVec_self_star`,
   `PosSemidef.smul` and `Matrix.posSemidef_sum`; `M J M†` by `PosSemidef.mul_mul_conjTranspose_same`.
4. For positive semidefinite `J`, the diagonal is real and nonnegative, `J_xy = J_yx*`, and
   `det J ≥ 0` (`Matrix.PosSemidef.det_nonneg`), i.e. `|J_yx|² ≤ J_xx J_yy`; since
   `S₀² − S₁² − S₂² − S₃² = 4 (J_xx J_yy − |J_yx|²)`, this is the Stokes inequality. If it is an
   equality, `E = (√J_xx, J_yx/√J_xx)` (or `(0, √J_yy)` when `J_xx = 0`) satisfies `J = E E†`.
5. The polarizer identities and Malus's law are entrywise trigonometry with `cos² + sin² = 1`,
   `cos 2θ = 2cos²θ − 1`, `sin 2θ = 2 sin θ cos θ` and `cos(θ − φ) = cos θ cos φ + sin θ sin φ`.

Catalogue id EL-24 (propositions EL-24.1 – EL-24.13).
-/

namespace Coelestis.Electromagnetism

open Matrix Complex
open scoped ComplexOrder

/-- The coherency matrix `E E†` of a completely polarized beam with Jones vector `E`:
`(E E†)_ij = E_i E_j*`. -/
def jonesCoherency (E : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec E (star E)

/-- Stokes parameter `S₀ = J_xx + J_yy`, the intensity. -/
noncomputable def stokesS0 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (J 0 0).re + (J 1 1).re

/-- Stokes parameter `S₁ = J_xx − J_yy` (horizontal minus vertical linear polarization). -/
noncomputable def stokesS1 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (J 0 0).re - (J 1 1).re

/-- Stokes parameter `S₂ = 2 Re J_yx` (+45° minus −45° linear polarization). -/
noncomputable def stokesS2 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (J 1 0).re

/-- Stokes parameter `S₃ = 2 Im J_yx` (circular polarization; sign convention in the module
docstring). -/
noncomputable def stokesS3 (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (J 1 0).im

/-- Jones matrix of an ideal linear polarizer with transmission axis at angle `θ` to the `x` axis:
the orthogonal projector `u uᵀ` onto `u = (cos θ, sin θ)`. -/
noncomputable def linearPolarizer (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos θ ^ 2 : ℝ) : ℂ), ((Real.cos θ * Real.sin θ : ℝ) : ℂ);
     ((Real.cos θ * Real.sin θ : ℝ) : ℂ), ((Real.sin θ ^ 2 : ℝ) : ℂ)]

/-- Jones vector of linearly polarized light with complex amplitude `A` (so intensity `|A|²`)
along the direction at angle `φ` to the `x` axis: `A (cos φ, sin φ)`. -/
noncomputable def linearJones (A : ℂ) (φ : ℝ) : Fin 2 → ℂ :=
  ![A * (Real.cos φ : ℂ), A * (Real.sin φ : ℂ)]

/-- **Cascading optical elements.** Passing first through the element with Jones matrix `M₁` and
then through `M₂` is the same as passing through the single element `M₂ M₁`. -/
theorem jones_cascade (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (E : Fin 2 → ℂ) :
    (M₂ * M₁) *ᵥ E = M₂ *ᵥ (M₁ *ᵥ E) :=
  (Matrix.mulVec_mulVec E M₂ M₁).symm

/-- **Jones matrices act on coherency matrices by congruence.** If `E ↦ M E`, then
`E E† ↦ M (E E†) M†`. -/
theorem jonesCoherency_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (E : Fin 2 → ℂ) :
    jonesCoherency (M *ᵥ E) = M * jonesCoherency E * Mᴴ := by
  ext i j
  simp only [jonesCoherency, vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct,
    Fin.sum_univ_two, conjTranspose_apply, Pi.star_apply, star_add, star_mul']
  ring

/-- **`S₀` is the intensity.** For a pure state, `S₀ = |E_x|² + |E_y|²`. -/
theorem stokesS0_jonesCoherency (E : Fin 2 → ℂ) :
    stokesS0 (jonesCoherency E) = Complex.normSq (E 0) + Complex.normSq (E 1) := by
  simp [stokesS0, jonesCoherency, vecMulVec_apply, Complex.mul_conj]

/-- **Stokes parameters of a pure state.** For `E = (a₁ e^{iδ₁}, a₂ e^{iδ₂})`:
`S₀ = a₁² + a₂²`, `S₁ = a₁² − a₂²`, `S₂ = 2a₁a₂ cos(δ₂ − δ₁)`, `S₃ = 2a₁a₂ sin(δ₂ − δ₁)`. -/
theorem stokes_polarEllipse (a₁ a₂ δ₁ δ₂ : ℝ) :
    let J := jonesCoherency ![(a₁ : ℂ) * Complex.exp (δ₁ * Complex.I),
      (a₂ : ℂ) * Complex.exp (δ₂ * Complex.I)]
    stokesS0 J = a₁ ^ 2 + a₂ ^ 2 ∧ stokesS1 J = a₁ ^ 2 - a₂ ^ 2 ∧
      stokesS2 J = 2 * a₁ * a₂ * Real.cos (δ₂ - δ₁) ∧
      stokesS3 J = 2 * a₁ * a₂ * Real.sin (δ₂ - δ₁) := by
  intro J
  have h₁ := Real.sin_sq_add_cos_sq δ₁
  have h₂ := Real.sin_sq_add_cos_sq δ₂
  simp only [J, stokesS0, stokesS1, stokesS2, stokesS3, jonesCoherency, vecMulVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, mul_re, mul_im,
    conj_re, conj_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    Real.cos_sub, Real.sin_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a₁ ^ 2 * h₁ + a₂ ^ 2 * h₂
  · linear_combination a₁ ^ 2 * h₁ - a₂ ^ 2 * h₂
  · ring
  · ring

/-- **Completely polarized light lies on the Poincaré sphere:** `S₀² = S₁² + S₂² + S₃²` for every
Jones vector. -/
theorem stokes_sq_jonesCoherency (E : Fin 2 → ℂ) :
    stokesS1 (jonesCoherency E) ^ 2 + stokesS2 (jonesCoherency E) ^ 2 +
      stokesS3 (jonesCoherency E) ^ 2 = stokesS0 (jonesCoherency E) ^ 2 := by
  simp only [stokesS0, stokesS1, stokesS2, stokesS3, jonesCoherency, vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, mul_re, mul_im, conj_re, conj_im]
  ring

/-- **Incoherent mixtures are physical coherency matrices.** A nonnegative combination
`Σ_k p_k E_k E_k†` of pure-state coherency matrices is positive semidefinite. -/
theorem mixture_posSemidef {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (E : ι → Fin 2 → ℂ) :
    (∑ k, ((p k : ℝ) : ℂ) • jonesCoherency (E k)).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  exact (posSemidef_vecMulVec_self_star (E k)).smul (Complex.zero_le_real.mpr (hp k))

/-- **Optical elements map physical states to physical states.** If `J` is positive semidefinite,
so is the transmitted coherency matrix `M J M†`. -/
theorem jones_posSemidef {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * J * Mᴴ).PosSemidef :=
  hJ.mul_mul_conjTranspose_same M

/-- Entries of a positive semidefinite 2 × 2 matrix: real nonnegative diagonal, Hermitian
off-diagonal, and `|J_yx|² ≤ J_xx J_yy`. -/
private lemma psd_two_entries {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    0 ≤ (J 0 0).re ∧ 0 ≤ (J 1 1).re ∧ (J 0 0).im = 0 ∧ (J 1 1).im = 0 ∧
      J 0 1 = (starRingEnd ℂ) (J 1 0) ∧
      (J 1 0).re ^ 2 + (J 1 0).im ^ 2 ≤ (J 0 0).re * (J 1 1).re := by
  have h00 : 0 ≤ J 0 0 := hJ.diag_nonneg
  have h11 : 0 ≤ J 1 1 := hJ.diag_nonneg
  have hdet : 0 ≤ J.det := hJ.det_nonneg
  have hH : J 0 1 = (starRingEnd ℂ) (J 1 0) := by
    have := hJ.isHermitian.apply 0 1
    simpa [RCLike.star_def] using this.symm
  rw [Complex.nonneg_iff] at h00 h11 hdet
  obtain ⟨h00r, h00i⟩ := h00
  obtain ⟨h11r, h11i⟩ := h11
  refine ⟨h00r, h11r, h00i.symm, h11i.symm, hH, ?_⟩
  rw [Matrix.det_fin_two, hH] at hdet
  simp only [sub_re, mul_re, conj_re, conj_im] at hdet
  rw [← h00i, ← h11i] at hdet
  nlinarith [hdet.1]

/-- **Stokes inequality.** For partially polarized light (`J` positive semidefinite) the intensity
is nonnegative and `S₁² + S₂² + S₃² ≤ S₀²`. -/
theorem stokes_sq_le {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    0 ≤ stokesS0 J ∧ stokesS1 J ^ 2 + stokesS2 J ^ 2 + stokesS3 J ^ 2 ≤ stokesS0 J ^ 2 := by
  obtain ⟨h00, h11, -, -, -, hcs⟩ := psd_two_entries hJ
  simp only [stokesS0, stokesS1, stokesS2, stokesS3]
  constructor
  · linarith
  · nlinarith

/-- **Equality exactly for completely polarized light.** For positive semidefinite `J`,
`S₁² + S₂² + S₃² = S₀²` if and only if `J = E E†` for some Jones vector `E`. -/
theorem stokes_sq_eq_iff {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    stokesS1 J ^ 2 + stokesS2 J ^ 2 + stokesS3 J ^ 2 = stokesS0 J ^ 2 ↔
      ∃ E : Fin 2 → ℂ, J = jonesCoherency E := by
  constructor
  · intro hEq
    obtain ⟨h00, h11, h00i, h11i, hH, -⟩ := psd_two_entries hJ
    simp only [stokesS0, stokesS1, stokesS2, stokesS3] at hEq
    set a := (J 0 0).re with ha
    set d := (J 1 1).re with hd
    set x := (J 1 0).re with hx
    set y := (J 1 0).im with hy
    have hdet : x ^ 2 + y ^ 2 = a * d := by nlinarith
    have e00 : J 0 0 = (a : ℂ) := Complex.ext (by simp [a]) (by simp [h00i])
    have e11 : J 1 1 = (d : ℂ) := Complex.ext (by simp [d]) (by simp [h11i])
    rcases h00.eq_or_lt with ha0 | ha0
    · -- `J_xx = 0` forces `J_yx = 0`
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      have e10 : J 1 0 = 0 := Complex.ext (by simp [← hx, hx0]) (by simp [← hy, hy0])
      refine ⟨![0, (Real.sqrt d : ℂ)], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [jonesCoherency, e00, ← ha0]
      · simp [jonesCoherency, hH, e10]
      · simp [jonesCoherency, e10]
      · simp [jonesCoherency, e11, RCLike.star_def, ← ofReal_mul, Real.mul_self_sqrt h11]
    · have hsa : (Real.sqrt a : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr ha0).ne'
      have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = a := by
        rw [← ofReal_mul, Real.mul_self_sqrt h00]
      refine ⟨![(Real.sqrt a : ℂ), J 1 0 / (Real.sqrt a : ℂ)], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [jonesCoherency, e00, RCLike.star_def, hsq]
      · simp [jonesCoherency, RCLike.star_def, hH]
        field_simp
      · simp [jonesCoherency, RCLike.star_def]
        field_simp
      · simp [jonesCoherency, RCLike.star_def, e11]
        have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
        rw [div_mul_div_comm, hsq, Complex.mul_conj, eq_div_iff ha0', Complex.normSq_apply]
        have hda : d * a = (J 1 0).re * (J 1 0).re + (J 1 0).im * (J 1 0).im := by
          rw [← hx, ← hy]; linarith [hdet]
        rw [← hda]; push_cast; ring
  · rintro ⟨E, rfl⟩
    exact stokes_sq_jonesCoherency E

/-- **The ideal linear polarizer is an orthogonal projector:** `P(θ)² = P(θ)` and `P(θ)† = P(θ)`. -/
theorem linearPolarizer_projector (θ : ℝ) :
    linearPolarizer θ * linearPolarizer θ = linearPolarizer θ ∧
      (linearPolarizer θ)ᴴ = linearPolarizer θ := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearPolarizer, Matrix.mul_apply, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]
    · linear_combination (Real.cos θ : ℂ) ^ 2 * h
    · linear_combination (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * h
    · linear_combination (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * h
    · linear_combination (Real.sin θ : ℂ) ^ 2 * h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearPolarizer, conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal,
        -ofReal_cos, -ofReal_sin]

/-- **Polarizer transmission in Stokes form.** For any Hermitian coherency matrix `J`, the intensity
behind an ideal linear polarizer at angle `θ` is `(S₀ + S₁ cos 2θ + S₂ sin 2θ) / 2`. -/
theorem linearPolarizer_transmission {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.IsHermitian) (θ : ℝ) :
    stokesS0 (linearPolarizer θ * J * (linearPolarizer θ)ᴴ) =
      (stokesS0 J + stokesS1 J * Real.cos (2 * θ) + stokesS2 J * Real.sin (2 * θ)) / 2 := by
  have hH : J 0 1 = (starRingEnd ℂ) (J 1 0) := by
    have := hJ.apply 0 1
    simpa [RCLike.star_def] using this.symm
  have h := Real.cos_sq_add_sin_sq θ
  rw [(linearPolarizer_projector θ).2]
  simp only [stokesS0, stokesS1, stokesS2, linearPolarizer, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, add_re, mul_re, ofReal_re,
    ofReal_im, hH, conj_re, Real.cos_two_mul, Real.sin_two_mul]
  simp only [zero_mul, sub_zero, mul_zero]
  linear_combination ((J 0 0).re * Real.cos θ ^ 2 + 2 * (J 1 0).re * Real.cos θ * Real.sin θ +
    (J 1 1).re * Real.sin θ ^ 2) * h + (J 1 1).re * h

/-- **Malus's law.** Linearly polarized light of intensity `I = |A|²` with polarization direction at
angle `φ` leaves an ideal linear polarizer at angle `θ` with intensity `I cos²(θ − φ)`. -/
theorem malus_law (A : ℂ) (φ θ : ℝ) :
    stokesS0 (jonesCoherency (linearPolarizer θ *ᵥ linearJones A φ)) =
      stokesS0 (jonesCoherency (linearJones A φ)) * Real.cos (θ - φ) ^ 2 := by
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  rw [stokesS0_jonesCoherency, stokesS0_jonesCoherency, Real.cos_sub]
  simp only [linearPolarizer, linearJones, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.normSq_apply, add_re,
    add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  simp only [zero_mul, sub_zero, mul_zero, add_zero, zero_add]
  set X := Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ
  set N := A.re * A.re + A.im * A.im
  linear_combination N * X ^ 2 * hθ - N * X ^ 2 * hφ

/-- **Unpolarized light through a polarizer.** Unpolarized light of intensity `I`, coherency matrix
`(I/2)·1`, leaves an ideal linear polarizer at any angle with intensity `I/2`. -/
theorem unpolarized_transmission (I θ : ℝ) :
    stokesS0 (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I ∧
      stokesS0 (linearPolarizer θ * (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (linearPolarizer θ)ᴴ) = I / 2 := by
  have hHerm : (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal]
  have h0 : stokesS0 (((I / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = I := by
    simp [stokesS0]
  refine ⟨h0, ?_⟩
  rw [linearPolarizer_transmission hHerm, h0]
  simp [stokesS1, stokesS2]

end Coelestis.Electromagnetism
