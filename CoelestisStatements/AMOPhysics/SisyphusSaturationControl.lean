import Mathlib
import CoelestisStatements.AMOPhysics.SisyphusMultilevelReduction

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
  sorry

/-- **Dissipative resolvent bound.** If `α X − iβ [B, X] + γ {B, X} = α F` with
`B = V Vᴴ`, `α > 0` and `γ ≥ 0`, then `‖X‖ ≤ ‖F‖` in the Frobenius norm, for every
real `β`. -/
theorem sisyphus_dissipative_resolvent_bound (V : Matrix e g ℂ) (α β γ : ℝ) (hα : 0 < α)
    (hγ : 0 ≤ γ) (X F : Matrix e e ℂ)
    (h : (α : ℂ) • X - (I * β) • (V * Vᴴ * X - X * (V * Vᴴ)) +
      (γ : ℂ) • (V * Vᴴ * X + X * (V * Vᴴ)) = (α : ℂ) • F) :
    ‖X‖ ≤ ‖F‖ := by
  sorry

/-- The exact stationary coherence keeps the saturation term:
`ρ_eg = z (V ρ − ρ_ee V)` with `(Ω/2) z = κ(δ − iΓ/2)` and its conjugate. -/
lemma sisyphus_saturated_coherence_solution (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V)) :
    ∃ z : ℂ, ρeg = z • (V * ρ - ρee * V) ∧ ((δ : ℂ) + I * (Γ / 2 : ℂ)) * z = (Ω / 2 : ℂ) ∧
      (Ω / 2 : ℂ) * z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) - I * (Γ / 2 : ℂ)) ∧
      (Ω / 2 : ℂ) * star z = (sisyphusKappa Γ δ Ω : ℂ) * ((δ : ℂ) + I * (Γ / 2 : ℂ)) := by
  sorry

lemma sisyphusKappa_nonneg (Γ δ Ω : ℝ) : 0 ≤ sisyphusKappa Γ δ Ω := by
  sorry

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
  sorry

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
  sorry

/-- Without any smallness condition, `‖ρ_ee‖ ≤ κ ‖V‖² ‖ρ‖`. -/
theorem sisyphus_saturated_excited_bound (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ)
    (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    ‖ρee‖ ≤ sisyphusKappa Γ δ Ω * ‖V‖ ^ 2 * ‖ρ‖ := by
  sorry

/-- **Second-order saturation deviation of the excited state.** If `VᴴV` commutes with
`ρ`, then `‖ρ_ee − κ V ρ Vᴴ‖ ≤ κ² ‖V‖⁴ ‖ρ‖` for every detuning. -/
theorem sisyphus_saturated_excited_deviation (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (V : Matrix e g ℂ)
    (ρ : Matrix g g ℂ) (hρ : ρᴴ = ρ) (hcomm : Vᴴ * V * ρ = ρ * (Vᴴ * V))
    (ρeg : Matrix e g ℂ) (ρee : Matrix e e ℂ) (hee : ρeeᴴ = ρee)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg = (Ω / 2 : ℂ) • (V * ρ - ρee * V))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) • (V * ρegᴴ - ρeg * Vᴴ)) :
    ‖ρee - (sisyphusKappa Γ δ Ω : ℂ) • (V * ρ * Vᴴ)‖ ≤
      sisyphusKappa Γ δ Ω ^ 2 * ‖V‖ ^ 4 * ‖ρ‖ := by
  sorry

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
  sorry

lemma sisyphusSat_sandwich (C : Matrix (Fin 4) (Fin 2) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖Cᴴ * X * C‖ ≤ ‖C‖ ^ 2 * ‖X‖ := by
  sorry

/-- Each of the three Clebsch–Gordan matrices has squared Frobenius norm 4/3, so
spontaneous-emission recycling is bounded by 4 in the Frobenius norm. -/
theorem sisyphus_recycle_norm_le (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖sisyphusRecycle X‖ ≤ 4 * ‖X‖ := by
  sorry

/-- `‖a C₊ + b C₋‖² = (4/3)(|a|² + |b|²)`. -/
theorem sisyphus_coupling_norm_sq (a b : ℂ) :
    ‖sisyphusCoupling a b‖ ^ 2 = 4 / 3 * (normSq a + normSq b) := by
  sorry

/-- A diagonal ground population vector with `pUp, pDn ≥ 0` and `pUp + pDn = 1` has
Frobenius norm at most 1. -/
theorem sisyphus_population_norm_le_one (pUp pDn : ℝ) (hUp : 0 ≤ pUp) (hDn : 0 ≤ pDn)
    (hsum : pUp + pDn = 1) :
    ‖(diagonal ![(pUp : ℂ), (pDn : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Coelestis.AMOPhysics
