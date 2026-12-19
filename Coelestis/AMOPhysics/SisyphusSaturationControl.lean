import Mathlib
import Coelestis.AMOPhysics.SisyphusMultilevelReduction

/-!
# AM-24 · Saturation error of the multilevel J_g = 1/2 → J_e = 3/2 elimination

**Theory.** `SisyphusMultilevelReduction` (AM-44) eliminates the optical coherences
and excited populations of the J_g = 1/2 → J_e = 3/2 atom at lowest order in
saturation: its coherence hypothesis drops the term `ρ_ee V` of the optical
Bloch equation. Here that term is kept. With the exact stationary coherence and
excited-state equations slaved to a ground density matrix `ρ`, the ground drift
equals the AM-44 two-population rate equation plus an explicit remainder

  `R = Γκ Vᴴ ρ_ee V + Γ Σ_q C_qᴴ (ρ_ee − κ V ρ Vᴴ) C_q`,

and, in the Frobenius norm, `‖R‖ ≤ 5 Γ κ² ‖V‖⁴ ‖ρ‖`. For the σ± coupling
`V = a C₊ + b C₋` one has `‖V‖² = (4/3)(|a|² + |b|²)`, so the remainder is at most
`(80/9) Γ κ² (|a|² + |b|²)² ‖ρ‖`, that is `40 κ (|a|² + |b|²)` times the total
pumping rate `(2/9) Γ κ (|a|² + |b|²)`, uniformly in the detuning.

**Setting** (ħ = 1, rotating frame, conventions of AM-44). The exact stationary
coherence equation is `(δ + iΓ/2) ρ_eg = (Ω/2)(V ρ − ρ_ee V)` and the exact stationary
excited equation is `Γ ρ_ee = −i(Ω/2)(V ρ_egᴴ − ρ_eg Vᴴ)`; both follow from
`H = −δ P_e + (Ω/2)(V + Vᴴ)` with radiative damping Γ.

**Assumptions** (explicit hypotheses):
* the two stationary equations above (adiabatic slaving of the fast block to `ρ`;
  the time-dependent elimination error is not treated here);
* `ρ` and `ρ_ee` are Hermitian (blocks of a density matrix);
* for the main bound, `ρ` is diagonal (no ground Zeeman coherence), as in AM-44.

**Proof sketch.** The coherence is `ρ_eg = z (V ρ − ρ_ee V)` with
`(Ω/2) z = κ(δ − iΓ/2)`. The extra term contributes `Γκ Vᴴ ρ_ee V` to the ground
drift. Substituting into the excited equation gives
`Γ ρ_ee − iκδ [B, ρ_ee] + (Γκ/2){B, ρ_ee} = Γκ V ρ Vᴴ` with `B = V Vᴴ`. Pairing with
`ρ_ee` under the trace inner product, the commutator term is imaginary and the
anticommutator term is `‖Vᴴ ρ_ee‖² + ‖ρ_ee V‖² ≥ 0`, so the resolvent is a Frobenius
contraction for every detuning. Because `VᴴV` commutes with diagonal `ρ`,
`[B, κ V ρ Vᴴ] = 0`, and the deviation `ρ_ee − κ V ρ Vᴴ` solves the same equation
with source `−(κ/2){B, κ V ρ Vᴴ}`, which is `O(κ²)`.

**Not covered.** The time-dependent (Tikhonov-type) adiabatic-elimination error, the
sharp constant, ground Zeeman coherences, atomic motion and momentum diffusion.

Catalogue: AM-24.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex ComplexConjugate

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

section general

variable {e g : Type*} [Fintype e] [Fintype g]

lemma sisyphusSat_trace_self {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    trace (Xᴴ * X) = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  have h := Matrix.frobenius_norm_sq_eq_trace Xᴴ
  rw [conjTranspose_conjTranspose, frobenius_norm_conjTranspose] at h
  push_cast
  exact h.symm

/-- **Dissipative resolvent bound.** If `α X − iβ [B, X] + γ {B, X} = α F` with
`B = V Vᴴ`, `α > 0` and `γ ≥ 0`, then `‖X‖ ≤ ‖F‖` in the Frobenius norm, for every
real `β`. -/
theorem sisyphus_dissipative_resolvent_bound (V : Matrix e g ℂ) (α β γ : ℝ) (hα : 0 < α)
    (hγ : 0 ≤ γ) (X F : Matrix e e ℂ)
    (h : (α : ℂ) • X - (I * β) • (V * Vᴴ * X - X * (V * Vᴴ)) +
      (γ : ℂ) • (V * Vᴴ * X + X * (V * Vᴴ)) = (α : ℂ) • F) :
    ‖X‖ ≤ ‖F‖ := by
  have ht := congrArg (fun M => trace (Xᴴ * M)) h
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub,
    trace_smul, smul_eq_mul] at ht
  have h0 := sisyphusSat_trace_self X
  have h1 : trace (Xᴴ * (V * Vᴴ * X)) = ((‖Vᴴ * X‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sisyphusSat_trace_self, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h2 : trace (Xᴴ * (X * (V * Vᴴ))) = ((‖X * V‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sisyphusSat_trace_self, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h0, h1, h2] at ht
  have hre := congrArg Complex.re ht
  simp only [add_re, sub_re, sub_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero,
    sub_zero, sub_self] at hre
  have hcs : (trace (Xᴴ * F)).re ≤ ‖X‖ * ‖F‖ := by
    have := Matrix.norm_trace_mul_le_frobenius_norm Xᴴ F
    rw [frobenius_norm_conjTranspose] at this
    exact (re_le_norm _).trans this
  have hsq : α * ‖X‖ ^ 2 ≤ α * (‖X‖ * ‖F‖) := by
    have hp : 0 ≤ γ * (‖Vᴴ * X‖ ^ 2 + ‖X * V‖ ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hα.le]
  have hsq' : ‖X‖ ^ 2 ≤ ‖X‖ * ‖F‖ := le_of_mul_le_mul_left hsq hα
  nlinarith [norm_nonneg X, norm_nonneg F]

/-- The exact stationary coherence keeps the saturation term:
`ρ_eg = z (V ρ − ρ_ee V)` with `(Ω/2) z = κ(δ − iΓ/2)` and its conjugate. -/
lemma sisyphus_saturated_coherence_solution (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V)) :
    ∃ z : ℂ, ρeg = z • (V * ρ - ρee * V) ∧ ((δ : ℂ) + I * (Γ / 2 : ℂ)) * z = (Ω / 2 : ℂ) ∧
      (Ω / 2 : ℂ) * z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) - I * (Γ / 2 : ℂ)) ∧
      (Ω / 2 : ℂ) * star z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) + I * (Γ / 2 : ℂ)) := by
  have hne : ((δ : ℂ) + I * (Γ / 2 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  set c : ℂ := (δ : ℂ) + I * (Γ / 2 : ℂ) with hc
  have hz : c * ((Ω / 2 : ℂ) / c) = (Ω / 2 : ℂ) := by
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hne
  have hs := sisyphus_elim_scalar Γ δ Ω hΓ _ hz
  refine ⟨(Ω / 2 : ℂ) / c, ?_, hz, hs, ?_⟩
  · have h1 : ρeg = c⁻¹ • (c • ρeg) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h1, hCoh, smul_smul]
    congr 1
    ring
  have := congrArg (starRingEnd ℂ) hs
  simp only [map_mul, map_sub, map_div₀, conj_ofReal, conj_I, map_ofNat] at this
  change (Ω / 2 : ℂ) * (starRingEnd ℂ) ((Ω / 2 : ℂ) / c) = _
  simp only [map_div₀, map_ofNat, conj_ofReal]
  rw [this, hc]; ring

lemma sisyphusKappa_nonneg (Γ δ Ω : ℝ) : 0 ≤ sisyphusKappa Γ δ Ω := by
  unfold sisyphusKappa; positivity

/-- **Coherent ground drift with the saturation term kept.** Besides the AM-44 light
shift and pumping depletion, the exact coherence contributes `Γκ Vᴴ ρ_ee V`. -/
theorem sisyphus_saturated_coherent_drift (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V)) :
    -(I * (Ω / 2 : ℂ)) • (Vᴴ * ρeg - ρegᴴ * V) =
      -(I * ((δ * sisyphusKappa Γ δ Ω : ℝ) : ℂ)) • (Vᴴ * V * ρ - ρ * (Vᴴ * V)) -
        ((Γ * sisyphusKappa Γ δ Ω / 2 : ℝ) : ℂ) • (Vᴴ * V * ρ + ρ * (Vᴴ * V)) +
        ((Γ * sisyphusKappa Γ δ Ω : ℝ) : ℂ) • (Vᴴ * ρee * V) := by
  obtain ⟨z, hρeg, -, hs, hsc⟩ :=
    sisyphus_saturated_coherence_solution Γ δ Ω hΓ V ρ ρeg ρee hCoh
  rw [hρeg]
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, hρ, hee,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  match_scalars
  · linear_combination (-I) * hs + (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 2 : ℂ) * I_sq
  · linear_combination I * hs - I * hsc - (sisyphusKappa Γ δ Ω : ℂ) * Γ * I_sq
  · linear_combination I * hsc + (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 2 : ℂ) * I_sq

/-- **Exact stationary excited equation.** With the saturation term kept,
`Γ ρ_ee − iκδ [B, ρ_ee] + (Γκ/2){B, ρ_ee} = Γ κ V ρ Vᴴ`, `B = V Vᴴ`. -/
theorem sisyphus_saturated_excited_equation (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    (Γ : ℂ) • ρee - (I * ((sisyphusKappa Γ δ Ω * δ : ℝ) : ℂ)) •
        (V * Vᴴ * ρee - ρee * (V * Vᴴ)) +
      ((Γ * sisyphusKappa Γ δ Ω / 2 : ℝ) : ℂ) • (V * Vᴴ * ρee + ρee * (V * Vᴴ)) =
      (Γ : ℂ) • ((sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)) := by
  obtain ⟨z, hρeg, -, hs, hsc⟩ :=
    sisyphus_saturated_coherence_solution Γ δ Ω hΓ V ρ ρeg ρee hCoh
  rw [hExc, hρeg]
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, hρ, hee,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  match_scalars
  · linear_combination I * hs - I * hsc - (sisyphusKappa Γ δ Ω : ℂ) * Γ * I_sq
  · linear_combination I * hsc + (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 2 : ℂ) * I_sq
  · linear_combination (-I) * hs + (sisyphusKappa Γ δ Ω : ℂ) * (Γ / 2 : ℂ) * I_sq

/-- Without any smallness condition, `‖ρ_ee‖ ≤ κ ‖V‖² ‖ρ‖`. -/
theorem sisyphus_saturated_excited_bound (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    ‖ρee‖ ≤ sisyphusKappa Γ δ Ω * ‖V‖ ^ 2 * ‖ρ‖ := by
  have hκ := sisyphusKappa_nonneg Γ δ Ω
  have hb := sisyphus_dissipative_resolvent_bound V Γ (sisyphusKappa Γ δ Ω * δ)
    (Γ * sisyphusKappa Γ δ Ω / 2) hΓ (by positivity) ρee _
    (sisyphus_saturated_excited_equation Γ δ Ω hΓ V ρ hρ ρeg ρee hee hCoh hExc)
  refine hb.trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hκ, mul_assoc]
  gcongr
  calc ‖V * ρ * Vᴴ‖ ≤ ‖V * ρ‖ * ‖Vᴴ‖ := frobenius_norm_mul _ _
    _ ≤ ‖V‖ * ‖ρ‖ * ‖V‖ := by
        rw [frobenius_norm_conjTranspose]
        gcongr
        exact frobenius_norm_mul _ _
    _ = ‖V‖ ^ 2 * ‖ρ‖ := by ring

/-- **Second-order saturation deviation of the excited state.** If `VᴴV` commutes with
`ρ`, then `‖ρ_ee − κ V ρ Vᴴ‖ ≤ κ² ‖V‖⁴ ‖ρ‖` for every detuning. -/
theorem sisyphus_saturated_excited_deviation (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (hcomm : Vᴴ * V * ρ = ρ * (Vᴴ * V))
    (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ) (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    ‖ρee - (sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)‖ ≤
      sisyphusKappa Γ δ Ω ^ 2 * ‖V‖ ^ 4 * ‖ρ‖ := by
  set κ := sisyphusKappa Γ δ Ω with hκdef
  have hκ : 0 ≤ κ := sisyphusKappa_nonneg Γ δ Ω
  set P : Matrix e e ℂ := (κ : ℂ) • (V * ρ * Vᴴ) with hP
  set B : Matrix e e ℂ := V * Vᴴ with hB
  have hBP : B * P = P * B := by
    rw [hP, hB, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc V * Vᴴ * (V * ρ * Vᴴ) = V * (Vᴴ * V * ρ) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (ρ * (Vᴴ * V)) * Vᴴ := by rw [hcomm]
      _ = V * ρ * Vᴴ * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
  have E := sisyphus_saturated_excited_equation Γ δ Ω hΓ V ρ hρ ρeg ρee hee hCoh hExc
  rw [← hκdef, ← hB, ← hP] at E
  have hb := sisyphus_dissipative_resolvent_bound V Γ (κ * δ) (Γ * κ / 2) hΓ (by positivity)
    (ρee - P) (-((κ / 2 : ℝ) : ℂ) • (B * P + P * B)) (by
      rw [← hB]
      simp only [Matrix.mul_sub, Matrix.sub_mul] at E ⊢
      push_cast at E ⊢
      linear_combination (norm := module) E + (I * (κ : ℂ) * δ) • hBP)
  refine hb.trans ?_
  have hBn : ‖B‖ ≤ ‖V‖ ^ 2 := by
    calc ‖B‖ ≤ ‖V‖ * ‖Vᴴ‖ := frobenius_norm_mul _ _
      _ = ‖V‖ ^ 2 := by rw [frobenius_norm_conjTranspose]; ring
  have hPn : ‖P‖ ≤ κ * (‖V‖ ^ 2 * ‖ρ‖) := by
    rw [hP, norm_smul, Complex.norm_real, Real.norm_of_nonneg hκ]
    gcongr
    calc ‖V * ρ * Vᴴ‖ ≤ ‖V * ρ‖ * ‖Vᴴ‖ := frobenius_norm_mul _ _
      _ ≤ ‖V‖ * ‖ρ‖ * ‖V‖ := by
          rw [frobenius_norm_conjTranspose]
          gcongr
          exact frobenius_norm_mul _ _
      _ = ‖V‖ ^ 2 * ‖ρ‖ := by ring
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖B * P + P * B‖ ≤ 2 * (‖V‖ ^ 2 * (κ * (‖V‖ ^ 2 * ‖ρ‖))) := by
    calc ‖B * P + P * B‖ ≤ ‖B * P‖ + ‖P * B‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖P‖ + ‖P‖ * ‖B‖ := add_le_add (frobenius_norm_mul _ _) (frobenius_norm_mul _ _)
      _ ≤ ‖V‖ ^ 2 * (κ * (‖V‖ ^ 2 * ‖ρ‖)) + κ * (‖V‖ ^ 2 * ‖ρ‖) * ‖V‖ ^ 2 := by
          gcongr
      _ = 2 * (‖V‖ ^ 2 * (κ * (‖V‖ ^ 2 * ‖ρ‖))) := by ring
  calc κ / 2 * ‖B * P + P * B‖ ≤ κ / 2 * (2 * (‖V‖ ^ 2 * (κ * (‖V‖ ^ 2 * ‖ρ‖)))) := by gcongr
    _ = κ ^ 2 * ‖V‖ ^ 4 * ‖ρ‖ := by ring

end general

/-! ### The J_g = 1/2 → J_e = 3/2 σ± atom -/

/-- The saturation remainder of the ground equation: the coherent `ρ_ee V` feedback and
the recycling of the excited-state deviation from `κ V ρ Vᴴ`. -/
noncomputable def sisyphusSaturationRemainder (Γ δ Ω : ℝ) (V : Matrix (Fin 4) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((Γ * sisyphusKappa Γ δ Ω : ℝ) : ℂ) • (Vᴴ * ρee * V) +
    (Γ : ℂ) • sisyphusRecycle (ρee - (sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ))

lemma sisyphusSat_cg_norm_sq (C : Matrix (Fin 4) (Fin 2) ℂ) (h : trace (Cᴴ * C) = 4 / 3) :
    ‖C‖ ^ 2 = 4 / 3 := by
  have h1 := sisyphusSat_trace_self C
  rw [h] at h1
  have h2 : ((‖C‖ ^ 2 : ℝ) : ℂ) = ((4 / 3 : ℝ) : ℂ) := by rw [← h1]; push_cast; ring
  exact_mod_cast h2

lemma sisyphusSat_sandwich (C : Matrix (Fin 4) (Fin 2) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖Cᴴ * X * C‖ ≤ ‖C‖ ^ 2 * ‖X‖ := by
  calc ‖Cᴴ * X * C‖ ≤ ‖Cᴴ * X‖ * ‖C‖ := frobenius_norm_mul _ _
    _ ≤ ‖C‖ * ‖X‖ * ‖C‖ := by
        gcongr
        rw [← frobenius_norm_conjTranspose C]
        exact frobenius_norm_mul _ _
    _ = ‖C‖ ^ 2 * ‖X‖ := by ring

/-- Each of the three Clebsch–Gordan matrices has squared Frobenius norm 4/3, so
spontaneous-emission recycling is bounded by 4 in the Frobenius norm. -/
theorem sisyphus_recycle_norm_le (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖sisyphusRecycle X‖ ≤ 4 * ‖X‖ := by
  have hw : (starRingEnd ℂ) (sisyphusWeakCG : ℂ) = sisyphusWeakCG := conj_ofReal _
  have hpi : (starRingEnd ℂ) (sisyphusPiCG : ℂ) = sisyphusPiCG := conj_ofReal _
  have hP : ‖sisyphusCGPlus‖ ^ 2 = 4 / 3 := sisyphusSat_cg_norm_sq _ (by
    simp [trace, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, sisyphusCGPlus, hw]
    linear_combination sisyphusWeakCG_sq)
  have hM : ‖sisyphusCGMinus‖ ^ 2 = 4 / 3 := sisyphusSat_cg_norm_sq _ (by
    simp [trace, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, sisyphusCGMinus, hw]
    linear_combination sisyphusWeakCG_sq)
  have hZ : ‖sisyphusCGPi‖ ^ 2 = 4 / 3 := sisyphusSat_cg_norm_sq _ (by
    simp [trace, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, sisyphusCGPi, hpi]
    linear_combination 2 * sisyphusPiCG_sq)
  unfold sisyphusRecycle
  calc _ ≤ ‖sisyphusCGPlusᴴ * X * sisyphusCGPlus‖ + ‖sisyphusCGMinusᴴ * X * sisyphusCGMinus‖ +
        ‖sisyphusCGPiᴴ * X * sisyphusCGPi‖ := norm_add₃_le
    _ ≤ ‖sisyphusCGPlus‖ ^ 2 * ‖X‖ + ‖sisyphusCGMinus‖ ^ 2 * ‖X‖ +
        ‖sisyphusCGPi‖ ^ 2 * ‖X‖ := by
        gcongr <;> exact sisyphusSat_sandwich _ _
    _ = 4 * ‖X‖ := by rw [hP, hM, hZ]; ring

/-- `‖a C₊ + b C₋‖² = (4/3)(|a|² + |b|²)`. -/
theorem sisyphus_coupling_norm_sq (a b : ℂ) :
    ‖sisyphusCoupling a b‖ ^ 2 = 4 / 3 * (normSq a + normSq b) := by
  have h := sisyphusSat_trace_self (sisyphusCoupling a b)
  rw [sisyphus_light_shift_operator_diagonal, trace_diagonal, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h' : (((4 / 3 * (normSq a + normSq b) : ℝ)) : ℂ) = ((‖sisyphusCoupling a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h]; push_cast; ring
  exact_mod_cast h'.symm

/-- A diagonal ground population vector with `pUp, pDn ≥ 0` and `pUp + pDn = 1` has
Frobenius norm at most 1. -/
theorem sisyphus_population_norm_le_one (pUp pDn : ℝ) (hUp : 0 ≤ pUp) (hDn : 0 ≤ pDn)
    (hsum : pUp + pDn = 1) :
    ‖(diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
  have h := sisyphusSat_trace_self (diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)
  have ht : trace ((diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      diagonal ![(pUp : ℂ), (pDn : ℂ)]) = ((pUp ^ 2 + pDn ^ 2 : ℝ) : ℂ) := by
    simp [trace, Fin.sum_univ_succ]
    ring
  rw [ht] at h
  have hn : ‖(diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 =
      pUp ^ 2 + pDn ^ 2 := by exact_mod_cast h.symm
  have hle : pUp ^ 2 + pDn ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)]

/-- **Exact ground equation = rate equation + saturation remainder.** For diagonal
ground populations, with the exact stationary coherence (keeping `ρ_ee V`) and the
exact stationary excited equation, the ground drift is the AM-44 two-population rate
equation plus `sisyphusSaturationRemainder`. -/
theorem sisyphus_saturated_ground_decomposition (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (a b : ℂ)
    (pUp pDn : ℝ) (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) •
      (sisyphusCoupling a b * diagonal ![(pUp : ℂ), (pDn : ℂ)] - ρee * sisyphusCoupling a b)) :
    sisyphusGroundDrift Γ Ω (sisyphusCoupling a b) ρeg ρee =
      diagonal ![((sisyphusRateUp Γ δ Ω a * pDn - sisyphusRateDown Γ δ Ω b * pUp : ℝ) : ℂ),
        ((sisyphusRateDown Γ δ Ω b * pUp - sisyphusRateUp Γ δ Ω a * pDn : ℝ) : ℂ)] +
      sisyphusSaturationRemainder Γ δ Ω (sisyphusCoupling a b)
        (diagonal ![(pUp : ℂ), (pDn : ℂ)]) ρee := by
  set V := sisyphusCoupling a b with hV
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(pUp : ℂ), (pDn : ℂ)] with hρdef
  have hρ : ρᴴ = ρ := by
    rw [hρdef]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, conjTranspose_apply]
  obtain ⟨z, -, hz, hs, hsc⟩ :=
    sisyphus_saturated_coherence_solution Γ δ Ω hΓ V ρ ρeg ρee hCoh
  have hCoh' : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • (z • (V * ρ)) = (Ω / 2 : ℂ) • (V * ρ) := by
    rw [smul_smul, hz]
  have hExc' : (Γ : ℂ) • ((sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)) =
      -(I * (Ω / 2 : ℂ)) • (V * (z • (V * ρ))ᴴ - z • (V * ρ) * Vᴴ) := by
    simp only [conjTranspose_smul, conjTranspose_mul, hρ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, smul_smul, ← sub_smul]
    congr 1
    linear_combination I * hsc - I * hs + (sisyphusKappa Γ δ Ω : ℂ) * Γ * I_sq
  have h44 := sisyphus_ground_rate_equation Γ δ Ω hΓ a b pUp pDn _ _ hCoh' hExc'
  unfold sisyphusGroundDrift at h44 ⊢
  rw [sisyphus_ground_effective Γ δ Ω hΓ V ρ hρ _ hCoh'] at h44
  rw [sisyphus_saturated_coherent_drift Γ δ Ω hΓ V ρ hρ ρeg ρee hee hCoh, ← h44]
  unfold sisyphusSaturationRemainder sisyphusRecycle
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub]
  abel

/-- **Saturation error bound.** Under the exact stationary coherence and excited
equations, the ground drift differs from the AM-44 rate equation by at most
`(80/9) Γ κ² (|a|² + |b|²)² ‖ρ‖` in the Frobenius norm, for every detuning. -/
theorem sisyphus_saturation_remainder_bound (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (a b : ℂ)
    (pUp pDn : ℝ) (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) •
      (sisyphusCoupling a b * diagonal ![(pUp : ℂ), (pDn : ℂ)] - ρee * sisyphusCoupling a b))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling a b * ρegᴴ - ρeg * (sisyphusCoupling a b)ᴴ)) :
    ‖sisyphusSaturationRemainder Γ δ Ω (sisyphusCoupling a b)
        (diagonal ![(pUp : ℂ), (pDn : ℂ)]) ρee‖ ≤
      80 / 9 * Γ * sisyphusKappa Γ δ Ω ^ 2 * (normSq a + normSq b) ^ 2 *
        ‖(diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  set V := sisyphusCoupling a b with hV
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(pUp : ℂ), (pDn : ℂ)] with hρdef
  set κ := sisyphusKappa Γ δ Ω with hκdef
  have hκ : 0 ≤ κ := sisyphusKappa_nonneg Γ δ Ω
  have hρ : ρᴴ = ρ := by
    rw [hρdef]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, conjTranspose_apply]
  have hcomm : Vᴴ * V * ρ = ρ * (Vᴴ * V) := by
    rw [hV, sisyphus_light_shift_operator_diagonal, hρdef, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [mul_comm]
  have hee_b := sisyphus_saturated_excited_bound Γ δ Ω hΓ V ρ hρ ρeg ρee hee hCoh hExc
  have hdev := sisyphus_saturated_excited_deviation Γ δ Ω hΓ V ρ hρ hcomm ρeg ρee hee hCoh hExc
  rw [← hκdef] at hee_b hdev
  have hVn : ‖V‖ ^ 2 = 4 / 3 * (normSq a + normSq b) := sisyphus_coupling_norm_sq a b
  have h1 : ‖((Γ * κ : ℝ) : ℂ) • (Vᴴ * ρee * V)‖ ≤ Γ * κ * (‖V‖ ^ 2 * ‖ρee‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact sisyphusSat_sandwich V ρee
  have h2 : ‖(Γ : ℂ) • sisyphusRecycle (ρee - (κ : ℂ) • (V * ρ * Vᴴ))‖ ≤
      Γ * (4 * (κ ^ 2 * ‖V‖ ^ 4 * ‖ρ‖)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΓ.le]
    gcongr
    exact (sisyphus_recycle_norm_le _).trans (by gcongr)
  unfold sisyphusSaturationRemainder
  rw [← hκdef]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Γ * κ * (‖V‖ ^ 2 * (κ * ‖V‖ ^ 2 * ‖ρ‖)) + Γ * (4 * (κ ^ 2 * ‖V‖ ^ 4 * ‖ρ‖)) := by
        refine add_le_add (h1.trans ?_) h2
        gcongr
    _ = 5 * Γ * κ ^ 2 * (‖V‖ ^ 2) ^ 2 * ‖ρ‖ := by ring
    _ = _ := by rw [hVn]; ring

/-- **Relative saturation error.** For normalized populations, the deviation of the
exact ground drift from the AM-44 rate equation is at most `40 κ (|a|² + |b|²)` times
the total pumping rate `(2/9) Γ κ (|a|² + |b|²)`. -/
theorem sisyphus_saturation_relative_error (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (a b : ℂ)
    (pUp pDn : ℝ) (hUp : 0 ≤ pUp) (hDn : 0 ≤ pDn) (hsum : pUp + pDn = 1)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ) (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) •
      (sisyphusCoupling a b * diagonal ![(pUp : ℂ), (pDn : ℂ)] - ρee * sisyphusCoupling a b))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling a b * ρegᴴ - ρeg * (sisyphusCoupling a b)ᴴ)) :
    ‖sisyphusGroundDrift Γ Ω (sisyphusCoupling a b) ρeg ρee -
        diagonal ![((sisyphusRateUp Γ δ Ω a * pDn - sisyphusRateDown Γ δ Ω b * pUp : ℝ) : ℂ),
          ((sisyphusRateDown Γ δ Ω b * pUp - sisyphusRateUp Γ δ Ω a * pDn : ℝ) : ℂ)]‖ ≤
      40 * sisyphusKappa Γ δ Ω * (normSq a + normSq b) *
        (sisyphusRateUp Γ δ Ω a + sisyphusRateDown Γ δ Ω b) := by
  rw [sisyphus_saturated_ground_decomposition Γ δ Ω hΓ a b pUp pDn ρeg ρee hee hCoh,
    add_sub_cancel_left]
  refine (sisyphus_saturation_remainder_bound Γ δ Ω hΓ a b pUp pDn ρeg ρee hee hCoh hExc).trans ?_
  have hn := sisyphus_population_norm_le_one pUp pDn hUp hDn hsum
  have hκ := sisyphusKappa_nonneg Γ δ Ω
  have hI : 0 ≤ normSq a + normSq b := add_nonneg (normSq_nonneg a) (normSq_nonneg b)
  calc _ ≤ 80 / 9 * Γ * sisyphusKappa Γ δ Ω ^ 2 * (normSq a + normSq b) ^ 2 * 1 := by
        gcongr
    _ = _ := by unfold sisyphusRateUp sisyphusRateDown; ring

end Coelestis.AMOPhysics
