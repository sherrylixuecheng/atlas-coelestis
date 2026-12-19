import Mathlib

/-!
# AM-24 · Multilevel low-saturation reduction for J_g = 1/2 → J_e = 3/2 in lin ⊥ lin

Dalibard and Cohen-Tannoudji, JOSA B 6, 2023–2045 (1989), Sec. III–IV.

**Theory.** For a J_g = 1/2 → J_e = 3/2 atom in a field with only σ⁺ and σ⁻
components, eliminating the optical coherences and excited populations at
lowest order in saturation gives a ground-state equation. In that equation the
light-shift operator is diagonal in the m_g = ±1/2 basis and the
spontaneous-emission feeding of the ground manifold creates no Zeeman coherence.
Diagonal ground states therefore obey a closed two-population rate equation.
Its pumping rates are (2/9) Γ κ |a|² and (2/9) Γ κ |b|², where a and b are the
σ⁺ and σ⁻ amplitudes. Its light shifts are δκ (|a|² + |b|²/3) and
δκ (|a|²/3 + |b|²). Here κ = Ω² / (Γ² + 4δ²). For the lin ⊥ lin intensities
|a|² = (1 + cos θ)/2 and |b|² = (1 − cos θ)/2, these are the rates
Γ s (1 ± cos θ)/9 and potentials δ s (2 ± cos θ)/3 (with s = κ). Earlier AM-24
modules (`SisyphusPopulationLag`, `SisyphusOpticalBlochReduction`) took these as
inputs.

**Setting** (ħ = 1, rotating frame). Ground indices `Fin 2`: 0 ↦ m = +1/2, 1 ↦ m = −1/2.
Excited indices `Fin 4`: 0 ↦ +3/2, 1 ↦ +1/2, 2 ↦ −1/2, 3 ↦ −3/2. The Hamiltonian is
`H = -δ P_e + (Ω/2)(V + Vᴴ)` with `V = a C₊ + b C₋`. Here `C_q` is the matrix of
Condon–Shortley Clebsch–Gordan coefficients ⟨1/2 m; 1 q | 3/2 m+q⟩, with entries
1, √(1/3) and √(2/3). Spontaneous emission at rate Γ feeds the ground block
through `Σ_q C_qᴴ ρ_ee C_q`.

**Assumptions** (explicit hypotheses or definitions):
* the field has no π component (both beams propagate along z, transverse polarization);
* lowest order in saturation: the ρ_ee V term is dropped from the coherence
  equation, and the coherences and ρ_ee are set to their steady values
  (adiabatic following), supplied as hypotheses `hCoh` and `hExc`;
* the Clebsch–Gordan table is an input definition, checked in the tests by the
  branching sum rule and the total line strength.

**Not covered.** Saturation corrections, the error of adiabatic elimination (the
single-channel version is `SisyphusChannelRelaxation`), atomic motion, momentum
diffusion, and the derivation of the lin ⊥ lin σ± intensities from the two beams.

**Proof sketch.** The steady coherence is `ρ_eg = z V ρ` with `(δ + iΓ/2) z = Ω/2`.
This gives `(Ω/2) z = κ(δ − iΓ/2)`. The excited steady state is `ρ_ee = κ V ρ Vᴴ`.
The coherent part of the ground drift is `-iδκ[A, ρ] - (Γκ/2){A, ρ}` with
`A = VᴴV`. A diagonal `A` and an entrywise evaluation of the recycling term give
the rate law.

Catalogue: AM-24.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex ComplexConjugate

/-- Weak-line Clebsch–Gordan magnitude √(1/3). -/
noncomputable def sisyphusWeakCG : ℝ := Real.sqrt (1 / 3)

/-- π-line Clebsch–Gordan magnitude √(2/3). -/
noncomputable def sisyphusPiCG : ℝ := Real.sqrt (2 / 3)

/-- σ⁺ (Δm = +1) coupling matrix, excited × ground. -/
noncomputable def sisyphusCGPlus : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, (sisyphusWeakCG : ℂ); 0, 0; 0, 0]

/-- σ⁻ (Δm = −1) coupling matrix, excited × ground. -/
noncomputable def sisyphusCGMinus : Matrix (Fin 4) (Fin 2) ℂ :=
  !![0, 0; 0, 0; (sisyphusWeakCG : ℂ), 0; 0, 1]

/-- π (Δm = 0) coupling matrix, excited × ground. -/
noncomputable def sisyphusCGPi : Matrix (Fin 4) (Fin 2) ℂ :=
  !![0, 0; (sisyphusPiCG : ℂ), 0; 0, (sisyphusPiCG : ℂ); 0, 0]

/-- Atom–field coupling for σ⁺ amplitude `a` and σ⁻ amplitude `b` (no π component). -/
noncomputable def sisyphusCoupling (a b : ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  a • sisyphusCGPlus + b • sisyphusCGMinus

/-- Spontaneous-emission feeding of the ground manifold from an excited density matrix. -/
noncomputable def sisyphusRecycle (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sisyphusCGPlusᴴ * X * sisyphusCGPlus + sisyphusCGMinusᴴ * X * sisyphusCGMinus +
    sisyphusCGPiᴴ * X * sisyphusCGPi

/-- Low-saturation drive parameter κ = Ω² / (Γ² + 4δ²). -/
noncomputable def sisyphusKappa (Γ δ Ω : ℝ) : ℝ := Ω ^ 2 / (Γ ^ 2 + 4 * δ ^ 2)

/-- Ground-manifold drift: coherent exchange with the optical coherences plus recycling. -/
noncomputable def sisyphusGroundDrift (Γ Ω : ℝ) (V : Matrix (Fin 4) (Fin 2) ℂ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(I * (Ω / 2 : ℂ)) • (Vᴴ * ρeg - ρegᴴ * V) + (Γ : ℂ) • sisyphusRecycle ρee

lemma sisyphusWeakCG_sq : (sisyphusWeakCG : ℂ) * (sisyphusWeakCG : ℂ) = 1 / 3 := by
  rw [← ofReal_mul, sisyphusWeakCG, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma sisyphusPiCG_sq : (sisyphusPiCG : ℂ) * (sisyphusPiCG : ℂ) = 2 / 3 := by
  rw [← ofReal_mul, sisyphusPiCG, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

/-- The scalar identity behind the elimination: `(Ω/2) z = κ (δ − iΓ/2)`. -/
lemma sisyphus_elim_scalar (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (z : ℂ)
    (hz : ((δ : ℂ) + I * (Γ / 2 : ℂ)) * z = (Ω / 2 : ℂ)) :
    (Ω / 2 : ℂ) * z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) - I * (Γ / 2 : ℂ)) := by
  have hD : (0 : ℝ) < Γ ^ 2 + 4 * δ ^ 2 := by positivity
  have hDc : ((Γ ^ 2 + 4 * δ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have hprod : ((δ : ℂ) - I * (Γ / 2 : ℂ)) * ((δ : ℂ) + I * (Γ / 2 : ℂ)) =
      ((Γ ^ 2 + 4 * δ ^ 2 : ℝ) : ℂ) / 4 := by
    push_cast; linear_combination (-(Γ : ℂ) ^ 2 / 4) * I_sq
  have hz' : ((Γ ^ 2 + 4 * δ ^ 2 : ℝ) : ℂ) * z = 4 * ((δ : ℂ) - I * (Γ / 2 : ℂ)) * (Ω / 2 : ℂ) := by
    linear_combination (-4 : ℂ) * hprod * z + 4 * ((δ : ℂ) - I * (Γ / 2 : ℂ)) * hz
  unfold sisyphusKappa
  push_cast at hDc hz' ⊢
  field_simp
  linear_combination (Ω : ℂ) * hz'

/-- The light-shift operator `VᴴV` is diagonal for every pair of σ± amplitudes. -/
theorem sisyphus_light_shift_operator_diagonal (a b : ℂ) :
    (sisyphusCoupling a b)ᴴ * sisyphusCoupling a b =
      diagonal ![(normSq a : ℂ) + (normSq b : ℂ) / 3, (normSq a : ℂ) / 3 + (normSq b : ℂ)] := by
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sisyphusCoupling, sisyphusCGPlus, sisyphusCGMinus, Matrix.mul_apply,
      Fin.sum_univ_succ, conjTranspose_apply, hw, normSq_eq_conj_mul_self]
  all_goals first
    | linear_combination ((starRingEnd ℂ) b * b) * sisyphusWeakCG_sq
    | linear_combination ((starRingEnd ℂ) a * a) * sisyphusWeakCG_sq

/-- The lowest-order steady optical coherence is `ρ_eg = z V ρ`, with
`(Ω/2) z = κ(δ − iΓ/2)` and its conjugate. -/
lemma sisyphus_coherence_solution (Γ δ Ω : ℝ) (hΓ : 0 < Γ)
    (V : Matrix (Fin 4) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ)) :
    ∃ z : ℂ, ρeg = z • (V * ρ) ∧
      (Ω / 2 : ℂ) * z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) - I * (Γ / 2 : ℂ)) ∧
      (Ω / 2 : ℂ) * star z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) + I * (Γ / 2 : ℂ)) := by
  have hne : ((δ : ℂ) + I * (Γ / 2 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  set c : ℂ := (δ : ℂ) + I * (Γ / 2 : ℂ) with hc
  refine ⟨(Ω / 2 : ℂ) / c, ?_, ?_⟩
  · have h1 : ρeg = c⁻¹ • (c • ρeg) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h1, hCoh, smul_smul]
    congr 1
    ring
  have hz : c * ((Ω / 2 : ℂ) / c) = (Ω / 2 : ℂ) := by
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hne
  have hs := sisyphus_elim_scalar Γ δ Ω hΓ _ hz
  refine ⟨hs, ?_⟩
  have := congrArg (starRingEnd ℂ) hs
  simp only [map_mul, map_sub, map_div₀, conj_ofReal, conj_I, map_ofNat] at this
  change (Ω / 2 : ℂ) * (starRingEnd ℂ) ((Ω / 2 : ℂ) / c) = _
  simp only [map_div₀, map_ofNat, conj_ofReal]
  rw [this, hc]; ring

/-- Adiabatic elimination of the excited populations: with the steady optical
coherence of `hCoh` (lowest order in saturation) and Hermitian `ρ`, the steady
excited density matrix is `κ V ρ Vᴴ`. -/
theorem sisyphus_excited_steady (Γ δ Ω : ℝ) (hΓ : 0 < Γ)
    (V : Matrix (Fin 4) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρᴴ = ρ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    ρee = (sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ) := by
  obtain ⟨z, hρeg, hs, hsc⟩ := sisyphus_coherence_solution Γ δ Ω hΓ V ρ ρeg hCoh
  have hΓc : (Γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΓ.ne'
  have key : (Γ : ℂ) • ρee = (Γ : ℂ) • ((sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)) := by
    rw [hExc, hρeg, conjTranspose_smul, conjTranspose_mul, hρ, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, ← sub_smul, smul_smul, smul_smul]
    congr 1
    linear_combination (-I) * hsc + I * hs + (-(sisyphusKappa Γ δ Ω : ℂ) * Γ) * I_sq
  have := congrArg (fun M => (Γ : ℂ)⁻¹ • M) key
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hΓc, one_mul, one_smul] using this

/-- The coherent part of the eliminated ground equation for any Hermitian `ρ`:
light shift `δκ VᴴV` as a commutator and optical-pumping depletion `Γκ VᴴV` as an
anticommutator. -/
theorem sisyphus_ground_effective (Γ δ Ω : ℝ) (hΓ : 0 < Γ)
    (V : Matrix (Fin 4) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρᴴ = ρ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ)) :
    -(I * (Ω / 2 : ℂ)) • (Vᴴ * ρeg - ρegᴴ * V) =
      -(I * ((δ * sisyphusKappa Γ δ Ω : ℝ) : ℂ)) • (Vᴴ * V * ρ - ρ * (Vᴴ * V)) -
        ((Γ * sisyphusKappa Γ δ Ω / 2 : ℝ) : ℂ) • (Vᴴ * V * ρ + ρ * (Vᴴ * V)) := by
  obtain ⟨z, hρeg, hs, hsc⟩ := sisyphus_coherence_solution Γ δ Ω hΓ V ρ ρeg hCoh
  rw [hρeg, conjTranspose_smul, conjTranspose_mul, hρ, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc ρ]
  have e1 : -(I * (Ω / 2 : ℂ)) * z =
      -(I * ((δ * sisyphusKappa Γ δ Ω : ℝ) : ℂ)) - ((Γ * sisyphusKappa Γ δ Ω / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-I) * hs + (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 4 : ℂ) * 2 * I_sq
  have e2 : -(I * (Ω / 2 : ℂ)) * star z =
      -(I * ((δ * sisyphusKappa Γ δ Ω : ℝ) : ℂ)) + ((Γ * sisyphusKappa Γ δ Ω / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-I) * hsc - (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 4 : ℂ) * 2 * I_sq
  rw [smul_sub, smul_smul, smul_smul, e1, e2, sub_smul, add_smul, smul_sub, smul_add]
  abel

/-- Two-population pumping rate into `m = +1/2`: `(2/9) Γ κ |a|²`. -/
noncomputable def sisyphusRateUp (Γ δ Ω : ℝ) (a : ℂ) : ℝ :=
  2 / 9 * Γ * sisyphusKappa Γ δ Ω * normSq a

/-- Two-population pumping rate into `m = −1/2`: `(2/9) Γ κ |b|²`. -/
noncomputable def sisyphusRateDown (Γ δ Ω : ℝ) (b : ℂ) : ℝ :=
  2 / 9 * Γ * sisyphusKappa Γ δ Ω * normSq b

/-- **Multilevel reduction.** For diagonal ground populations `pUp, pDn`, the
eliminated ground equation stays diagonal (no Zeeman coherence is created) and is
the two-population rate equation with rates `(2/9) Γ κ |a|²` and `(2/9) Γ κ |b|²`. -/
theorem sisyphus_ground_rate_equation (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (a b : ℂ) (pUp pDn : ℝ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg =
      (Ω / 2 : ℂ) • (sisyphusCoupling a b * diagonal ![(pUp : ℂ), (pDn : ℂ)]))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling a b * ρegᴴ - ρeg * (sisyphusCoupling a b)ᴴ)) :
    sisyphusGroundDrift Γ Ω (sisyphusCoupling a b) ρeg ρee =
      diagonal ![((sisyphusRateUp Γ δ Ω a * pDn - sisyphusRateDown Γ δ Ω b * pUp : ℝ) : ℂ),
        ((sisyphusRateDown Γ δ Ω b * pUp - sisyphusRateUp Γ δ Ω a * pDn : ℝ) : ℂ)] := by
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(pUp : ℂ), (pDn : ℂ)] with hρdef
  have hρ : ρᴴ = ρ := by
    rw [hρdef]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, conjTranspose_apply]
  unfold sisyphusGroundDrift
  rw [sisyphus_ground_effective Γ δ Ω hΓ _ ρ hρ ρeg hCoh,
    sisyphus_excited_steady Γ δ Ω hΓ _ ρ hρ ρeg ρee hCoh hExc,
    sisyphus_light_shift_operator_diagonal]
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  have hpi : (starRingEnd ℂ) (sisyphusPiCG : ℂ) = sisyphusPiCG := conj_ofReal _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sisyphusRecycle, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, conjTranspose_apply,
      hρdef, diagonal_apply] <;>
    simp [sisyphusCoupling, sisyphusCGPlus, sisyphusCGMinus, sisyphusCGPi, hw, hpi,
      sisyphusRateUp, sisyphusRateDown, normSq_eq_conj_mul_self]
  all_goals
    set W : ℂ := (sisyphusWeakCG : ℂ)
    set P : ℂ := (sisyphusPiCG : ℂ)
    set κ : ℂ := (sisyphusKappa Γ δ Ω : ℂ)
    first
    | linear_combination (Γ : ℂ) * κ * ((starRingEnd ℂ) b * b) * pUp * (W * W + 1 / 3) *
        sisyphusWeakCG_sq + (Γ : ℂ) * κ * ((starRingEnd ℂ) a * a) * pDn *
        (P * P * sisyphusWeakCG_sq + 1 / 3 * sisyphusPiCG_sq)
    | linear_combination (Γ : ℂ) * κ * ((starRingEnd ℂ) a * a) * pDn * (W * W + 1 / 3) *
        sisyphusWeakCG_sq + (Γ : ℂ) * κ * ((starRingEnd ℂ) b * b) * pUp *
        (P * P * sisyphusWeakCG_sq + 1 / 3 * sisyphusPiCG_sq)

/-- Light shift of `m = +1/2`: `δ κ (|a|² + |b|²/3)`. -/
noncomputable def sisyphusShiftUp (Γ δ Ω : ℝ) (a b : ℂ) : ℝ :=
  δ * sisyphusKappa Γ δ Ω * (normSq a + normSq b / 3)

/-- Light shift of `m = −1/2`: `δ κ (|a|²/3 + |b|²)`. -/
noncomputable def sisyphusShiftDown (Γ δ Ω : ℝ) (a b : ℂ) : ℝ :=
  δ * sisyphusKappa Γ δ Ω * (normSq a / 3 + normSq b)

/-- The Hermitian (light-shift) part `δκ VᴴV` of the eliminated ground equation is
`diag(U₊, U₋)`. -/
theorem sisyphus_light_shifts (Γ δ Ω : ℝ) (a b : ℂ) :
    ((δ * sisyphusKappa Γ δ Ω : ℝ) : ℂ) • ((sisyphusCoupling a b)ᴴ * sisyphusCoupling a b) =
      diagonal ![(sisyphusShiftUp Γ δ Ω a b : ℂ), (sisyphusShiftDown Γ δ Ω a b : ℂ)] := by
  rw [sisyphus_light_shift_operator_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal, sisyphusShiftUp, sisyphusShiftDown]

/-- The σ± amplitudes of the lin ⊥ lin field `E⁺ ∝ x̂ cos φ − i ŷ sin φ`
on the spherical basis `e_{±1} = ∓(x̂ ± i ŷ)/√2`. Their intensities are
`(1 ± cos θ)/2` with `θ = 2φ + π/2`. -/
theorem sisyphus_linperp_intensities (φ : ℝ) :
    normSq (-(Real.cos φ - Real.sin φ) / Real.sqrt 2 : ℝ) =
      (1 + Real.cos (2 * φ + Real.pi / 2)) / 2 ∧
    normSq ((Real.cos φ + Real.sin φ) / Real.sqrt 2 : ℝ) =
      (1 - Real.cos (2 * φ + Real.pi / 2)) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.cos_add_pi_div_two, Real.sin_two_mul]
  simp only [normSq_ofReal]
  have hsc := Real.sin_sq_add_cos_sq φ
  constructor <;> field_simp <;> rw [h2] <;> nlinarith [hsc]

/-- **lin ⊥ lin specialization.** With σ± intensities `(1 ± cos θ)/2` and `s = κ`,
the derived pumping rates are `Γ s (1 ± cos θ)/9` (the inputs of
`SisyphusPopulationLag`), their sum is `2Γs/9`, and the light shifts are
`δ s (2 ± cos θ)/3`. -/
theorem sisyphus_linperp_rates_shifts (Γ δ Ω θ : ℝ) (a b : ℂ)
    (ha : normSq a = (1 + Real.cos θ) / 2) (hb : normSq b = (1 - Real.cos θ) / 2) :
    sisyphusRateUp Γ δ Ω a = Γ * sisyphusKappa Γ δ Ω * (1 + Real.cos θ) / 9 ∧
    sisyphusRateDown Γ δ Ω b = Γ * sisyphusKappa Γ δ Ω * (1 - Real.cos θ) / 9 ∧
    sisyphusRateUp Γ δ Ω a + sisyphusRateDown Γ δ Ω b = 2 * Γ * sisyphusKappa Γ δ Ω / 9 ∧
    sisyphusShiftUp Γ δ Ω a b = δ * sisyphusKappa Γ δ Ω * (2 + Real.cos θ) / 3 ∧
    sisyphusShiftDown Γ δ Ω a b = δ * sisyphusKappa Γ δ Ω * (2 - Real.cos θ) / 3 := by
  simp only [sisyphusRateUp, sisyphusRateDown, sisyphusShiftUp, sisyphusShiftDown, ha, hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Coelestis.AMOPhysics
