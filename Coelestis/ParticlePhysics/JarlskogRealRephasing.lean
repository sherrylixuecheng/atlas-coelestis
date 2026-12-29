import CoelestisShared.Physlib.Particles
import Mathlib.Tactic.LinearCombination
import Physlib.Particles.FlavorPhysics.CKMMatrix.StandardParameterization.Basic

/-!
# PP-06 supplement · The Jarlskog invariant vanishes for a mixing matrix that is real up to
rephasing

**Theory.** CP violation in quark mixing is measured by the Jarlskog invariant
`J = Im(V_us V_cb V_ub* V_cs*)`. Rephasing the quark fields multiplies `V_ij` by
`e^{i(α_i − β_j)}`, which leaves the quartet `V_us V_cb V_ub* V_cs*` unchanged. Hence if `V` is
real up to rephasing, `V_ij = e^{i(α_i − β_j)} O_ij` with `O` real, the quartet is real and
`J = 0`: a CKM matrix whose phases can all be removed by rephasing conserves CP.

**Setting.** Complex `3 × 3` matrices with rows `u, c, t` and columns `d, s, b`
(indices `0, 1, 2`), and Physlib's `CKMMatrix` (the unitary group) with its complex Jarlskog
quantity `Invariant.jarlskogℂCKM V = V_us V_cb conj V_ub conj V_cs` and its phase-shift
equivalence `≈`.

**Assumptions.** The matrix identities hold for every complex matrix; unitarity is not used.
For the CKM forms, the real-up-to-rephasing hypothesis is explicit: either an entrywise
factorization with real phases `α, β` and a real matrix `O`, or `V ≈ U` with all entries of `U`
real.

**Version.** The rephasing-invariant quartet with Physlib's index choice (`us, cb, ub, cs`).

**Standard parametrization (PP-47.5–PP-47.9, appended 2026-12-25 by Claude Opus 5.5 medium for
the PP-06 restore).** For Physlib's `standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃`,
`Im J = s₁₂ c₁₂ s₁₃ c₁₃² s₂₃ c₂₃ sin δ₁₃` for all angles. With the six sines and cosines of the
angles nonzero (explicit hypotheses), the matrix is rephasing-equivalent to a CKM matrix with real
entries iff `sin δ₁₃ = 0`; in particular a phase with `sin δ₁₃ ≠ 0` cannot be rephased away.

**Not covered.** The general converse (`J = 0` implies that all phases can be removed when no
entry vanishes, for an arbitrary CKM matrix), the `n`-generation phase count `(n − 1)(n − 2)/2`,
and the equality of all nine Jarlskog quartets up to sign (which uses unitarity).

Catalogue parent PP-06 (extends PP-06.2). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.ParticlePhysics

open Complex ComplexConjugate CKMMatrix

/-- The Jarlskog quartet `V_us V_cb V_ub* V_cs*` of a complex `3 × 3` matrix. -/
noncomputable def jarlskogQuartet (V : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  V 0 1 * V 1 2 * conj (V 0 2) * conj (V 1 1)

/-- The quark rephasing `V_ij ↦ e^{i(α_i − β_j)} V_ij`. -/
noncomputable def rephase (α β : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => cexp (I * ((α i - β j : ℝ) : ℂ)) * V i j

/-- **Rephasing invariance** of the Jarlskog quartet, for every complex `3 × 3` matrix. -/
theorem jarlskogQuartet_rephase (α β : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    jarlskogQuartet (rephase α β V) = jarlskogQuartet V := by
  simp only [jarlskogQuartet, rephase, Matrix.of_apply, map_mul, ← exp_conj, conj_I,
    conj_ofReal]
  have h : cexp (I * ((α 0 - β 1 : ℝ) : ℂ)) * cexp (I * ((α 1 - β 2 : ℝ) : ℂ)) *
      cexp (-I * ((α 0 - β 2 : ℝ) : ℂ)) * cexp (-I * ((α 1 - β 1 : ℝ) : ℂ)) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_zero]
    congr 1
    push_cast; ring
  linear_combination (V 0 1 * V 1 2 * conj (V 0 2) * conj (V 1 1)) * h

/-- **Vanishing for real-up-to-rephasing matrices.** If `V_ij = e^{i(α_i − β_j)} O_ij` with `O`
real, then `Im(V_us V_cb V_ub* V_cs*) = 0`. -/
theorem jarlskogQuartet_im_eq_zero (α β : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) :
    (jarlskogQuartet (rephase α β (O.map ((↑) : ℝ → ℂ)))).im = 0 := by
  rw [jarlskogQuartet_rephase]
  simp only [jarlskogQuartet, Matrix.map_apply, conj_ofReal]
  norm_cast

/-- **Physlib's Jarlskog quantity, entrywise form.** A CKM matrix with
`V_ij = e^{i(α_i − β_j)} O_ij`, `O` real, has `Im J = 0`. -/
theorem jarlskogℂCKM_im_eq_zero_of_eq (V : CKMMatrix) (α β : Fin 3 → ℝ)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hV : V.1 = rephase α β (O.map ((↑) : ℝ → ℂ))) :
    (Invariant.jarlskogℂCKM V).im = 0 := by
  rw [show Invariant.jarlskogℂCKM V = jarlskogQuartet V.1 from rfl, hV]
  exact jarlskogQuartet_im_eq_zero α β O

/-- **Physlib's Jarlskog quantity, equivalence-class form.** If `V` is phase-shift equivalent to
a CKM matrix `U` with real entries, then `Im J(V) = 0`. -/
theorem jarlskogℂCKM_im_eq_zero_of_equiv (V U : CKMMatrix) (hEquiv : V ≈ U)
    (hReal : ∀ i j, (U.1 i j).im = 0) :
    (Invariant.jarlskogℂCKM V).im = 0 := by
  rw [Invariant.jarlskogℂCKM_equiv V U hEquiv]
  have hU : ∀ i j, U.1 i j = ((U.1 i j).re : ℂ) := fun i j => by
    apply Complex.ext <;> simp [hReal i j]
  simp only [Invariant.jarlskogℂCKM]
  rw [hU 0 1, hU 1 2, hU 0 2, hU 1 1]
  simp only [conj_ofReal]
  norm_cast

/-! ## PP-06 restore (appended 2026-12-25, Claude Opus 5.5 medium): the CP phase of the standard
parametrization is irremovable. -/

/-- **PP-47.5 · Jarlskog invariant of the standard parametrization.** For all angles and
phase, `Im J = s₁₂ c₁₂ s₁₃ c₁₃² s₂₃ c₂₃ sin δ₁₃`. -/
theorem jarlskogℂCKM_standParam_im (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ) :
    (Invariant.jarlskogℂCKM (standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃)).im =
      Real.sin θ₁₂ * Real.cos θ₁₂ * Real.sin θ₁₃ * Real.cos θ₁₃ ^ 2 *
        Real.sin θ₂₃ * Real.cos θ₂₃ * Real.sin δ₁₃ := by
  have hE : cexp (I * (δ₁₃ : ℂ)) = (Real.cos δ₁₃ : ℂ) + (Real.sin δ₁₃ : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hEn : cexp (-I * (δ₁₃ : ℂ)) = (Real.cos δ₁₃ : ℂ) - (Real.sin δ₁₃ : ℂ) * I := by
    rw [show -I * (δ₁₃ : ℂ) = ((-δ₁₃ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [Invariant.jarlskogℂCKM, standParam, standParamAsMatrix, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hE, hEn, map_mul, map_sub,
    map_add, conj_ofReal, conj_I, Fin.isValue]
  simp only [mul_im, mul_re, sub_im, sub_re, add_im, add_re, ofReal_re, ofReal_im, I_re, I_im,
    neg_re, neg_im]
  ring_nf

/-- **PP-47.6.** If `sin δ₁₃ = 0`, every entry of the standard parametrization is real. -/
theorem standParam_entries_real_of_sin_eq_zero (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ)
    (hδ : Real.sin δ₁₃ = 0) (i j : Fin 3) :
    ((standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃).1 i j).im = 0 := by
  have hE : cexp (I * (δ₁₃ : ℂ)) = (Real.cos δ₁₃ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hδ]
    simp
  have hEn : cexp (-(I * (δ₁₃ : ℂ))) = (Real.cos δ₁₃ : ℂ) := by
    rw [show -(I * (δ₁₃ : ℂ)) = ((-δ₁₃ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hδ]
    simp
  fin_cases i <;> fin_cases j <;>
    simp [standParam, standParamAsMatrix, hE, hEn]

/-- **PP-47.7 · The CP phase cannot be removed by rephasing.** With all six sines and
cosines of the mixing angles nonzero and `sin δ₁₃ ≠ 0`, no CKM matrix phase-shift equivalent to
the standard parametrization has only real entries (contrapositive of PP-47.4 with PP-47.5). -/
theorem standParam_not_equiv_real (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ)
    (hS12 : Real.sin θ₁₂ ≠ 0) (hC12 : Real.cos θ₁₂ ≠ 0) (hS13 : Real.sin θ₁₃ ≠ 0)
    (hC13 : Real.cos θ₁₃ ≠ 0) (hS23 : Real.sin θ₂₃ ≠ 0) (hC23 : Real.cos θ₂₃ ≠ 0)
    (hδ : Real.sin δ₁₃ ≠ 0) (U : CKMMatrix) (hEquiv : standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃ ≈ U) :
    ¬ ∀ i j, (U.1 i j).im = 0 := by
  intro hReal
  have hJ := jarlskogℂCKM_im_eq_zero_of_equiv _ U hEquiv hReal
  rw [jarlskogℂCKM_standParam_im] at hJ
  simp [hS12, hC12, hS13, hC13, hS23, hC23, hδ] at hJ

/-- **PP-47.8.** For nondegenerate angles, the standard parametrization is rephasing-equivalent
to a real CKM matrix iff `sin δ₁₃ = 0`. -/
theorem standParam_equiv_real_iff (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ)
    (hS12 : Real.sin θ₁₂ ≠ 0) (hC12 : Real.cos θ₁₂ ≠ 0) (hS13 : Real.sin θ₁₃ ≠ 0)
    (hC13 : Real.cos θ₁₃ ≠ 0) (hS23 : Real.sin θ₂₃ ≠ 0) (hC23 : Real.cos θ₂₃ ≠ 0) :
    (∃ U : CKMMatrix, standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃ ≈ U ∧ ∀ i j, (U.1 i j).im = 0) ↔
      Real.sin δ₁₃ = 0 := by
  constructor
  · rintro ⟨U, hEquiv, hReal⟩
    by_contra hδ
    exact standParam_not_equiv_real θ₁₂ θ₁₃ θ₂₃ δ₁₃ hS12 hC12 hS13 hC13 hS23 hC23 hδ U hEquiv
      hReal
  · intro hδ
    exact ⟨_, Setoid.refl _, standParam_entries_real_of_sin_eq_zero θ₁₂ θ₁₃ θ₂₃ δ₁₃ hδ⟩

/-- **PP-47.9.** For nondegenerate angles and `sin δ₁₃ ≠ 0`, the standard parametrization is
not rephasing-equivalent to any standard parametrization with `sin δ₁₃' = 0`, whatever its
angles. -/
theorem standParam_not_equiv_of_sin (θ₁₂ θ₁₃ θ₂₃ δ₁₃ θ₁₂' θ₁₃' θ₂₃' δ₁₃' : ℝ)
    (hS12 : Real.sin θ₁₂ ≠ 0) (hC12 : Real.cos θ₁₂ ≠ 0) (hS13 : Real.sin θ₁₃ ≠ 0)
    (hC13 : Real.cos θ₁₃ ≠ 0) (hS23 : Real.sin θ₂₃ ≠ 0) (hC23 : Real.cos θ₂₃ ≠ 0)
    (hδ : Real.sin δ₁₃ ≠ 0) (hδ' : Real.sin δ₁₃' = 0) :
    ¬ standParam θ₁₂ θ₁₃ θ₂₃ δ₁₃ ≈ standParam θ₁₂' θ₁₃' θ₂₃' δ₁₃' := by
  intro hEquiv
  exact standParam_not_equiv_real θ₁₂ θ₁₃ θ₂₃ δ₁₃ hS12 hC12 hS13 hC13 hS23 hC23 hδ _ hEquiv
      (standParam_entries_real_of_sin_eq_zero θ₁₂' θ₁₃' θ₂₃' δ₁₃' hδ')

end Coelestis.ParticlePhysics
