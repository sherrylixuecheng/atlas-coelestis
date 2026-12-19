import Coelestis.QuantumFieldTheory.GellMannLowIncomingPropagator
import Coelestis.QuantumFieldTheory.GellMannLowEndpoint

/-!
# QF-31 · The incoming adiabatically switched state: existence and uniqueness

Units with ħ = 1. Let `H₀` and `W` be bounded operators on a complex Hilbert space `E`
(finite-dimensional spaces, where `E →L[ℂ] E` is the matrix algebra, are included), with `H₀`
self-adjoint. In the Gell-Mann–Low setting `Φ₀` is an eigenvector of `H₀` with real eigenvalue
`E₀`. Switch the interaction on as `H(t) = H₀ + exp (ε t) W` with a fixed rate `ε > 0`, for all
real `t`. Existence and uniqueness below hold for every vector `Φ₀` and real `E₀`; the eigenvector
property is what makes the incoming condition physical: for `W = 0` and `H₀ Φ₀ = E₀ Φ₀` the state
is the constant `Φ₀`, that is `ψ_S(t) = exp (-i E₀ t) Φ₀`.

The state is written in the frame with the free reference energy subtracted, as in the
Gell-Mann–Low switching identity: `ψ(t) = exp (i E₀ t) ψ_S(t)`, where `ψ_S` solves the
Schrödinger equation `i ψ_S' = H(t) ψ_S`. So `ψ` solves
`i ψ' = H₀ ψ + exp (ε t) W ψ - E₀ ψ`. The incoming condition is the interaction-picture limit
`exp (i (H₀ - E₀) t) ψ(t) → Φ₀` as `t → -∞` (`IsIncomingSwitchedState`).

Results:
- `globalIncomingPropagator_exists`: in a complete normed algebra, a continuous generator with
  `‖A t‖ ≤ M exp (ε t)` on the whole line has a propagator `U(t, -∞)` on all of `ℝ`, with
  `‖U(t, -∞) - 1‖ ≤ exp (M exp (ε t) / ε) - 1`. This is the sum of the Dyson-series terms
  `(M exp (ε t) / ε)ⁿ / n!` with `n ≥ 1`.
- `incomingSwitchedState_exists`: the incoming state exists, with
  `‖exp (i (H₀ - E₀) t) ψ(t) - Φ₀‖ ≤ (exp (‖W‖ exp (ε t) / ε) - 1) ‖Φ₀‖`.
- `incomingSwitchedState_unique`: it is unique.
- `incomingSwitchedState_existsUnique`: both together.
- `incomingSwitchedState_endpoint_eigenvector`: the incoming states, one for each `ε`, feed
  the endpoint theorem QF-137. If the overlap with `Φ₀` at unit coupling (time `0`) is
  eventually nonzero, the overlap-normalized state converges as `ε → 0`, and `i ε` times its
  coupling derivative at unit coupling tends to zero, then the limit is an eigenvector of
  `H₀ + W`. The coupling `g` enters through the time `log g / ε` at which the ramp
  `exp (ε t)` reaches `g`.

Proof sketch. Existence reuses the incoming propagator of `GellMannLowIncomingPropagator`
(Picard–Lindelöf on compact intervals, Grönwall in the time variable `exp (ε t)`, limit
`t₀ → -∞`). Propagators with different horizons agree, which yields one propagator on the whole
line. The interaction picture uses `W_I(t) = exp (i H₀ t) W exp (-i H₀ t)`, with
`‖W_I(t)‖ ≤ ‖W‖` because the free evolution is unitary. Uniqueness: the difference of two
solutions, viewed in the interaction picture, has norm `Y` with `Y' ≤ ‖W‖ exp (ε t) Y`.
Grönwall from time `a` gives `Y(t) ≤ Y(a) exp (‖W‖ exp (ε t) / ε)`, and `Y(a) → 0` as `a → -∞`.
`W` need not be self-adjoint.

Not covered:
- infinite-dimensional or unbounded Hamiltonians and field-theoretic versions;
- existence of the `ε → 0` limit in general: the nonzero overlap, the convergence of the
  normalized state and the decay of `ε ∂_g` of the normalized state stay hypotheses of the
  endpoint corollary;
- identification of the limit with the interacting ground state, and of the state with the
  perturbation series.

Catalogue: QF-31, using QF-137.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

section AbstractGlobal

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- **Global incoming propagator.** A continuous generator with `‖A t‖ ≤ M exp (ε t)` for all
real `t` has an incoming propagator `U(t, -∞)` on the whole line. It solves `U' = A U` and obeys
the Dyson-series bound `‖U(t, -∞) - 1‖ ≤ exp (M exp (ε t) / ε) - 1`. -/
theorem globalIncomingPropagator_exists (A : ℝ → B) (hA : Continuous A) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hBound : ∀ t, ‖A t‖ ≤ M * Real.exp (ε * t)) :
    ∃ Uin : ℝ → B, (∀ t, HasDerivAt Uin (A t * Uin t) t) ∧
      ∀ t, ‖Uin t - 1‖ ≤ Real.exp (M / ε * Real.exp (ε * t)) - 1 := by
  have hex : ∀ t₀ T : ℝ, ∃ P : ℝ → B, t₀ ≤ T → IsForwardPropagator A t₀ T P := fun t₀ T => by
    by_cases h : t₀ ≤ T
    · obtain ⟨P, hP⟩ := forwardPropagator_exists A hA h
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hex
  have hlim : ∀ T : ℝ, ∃ L : ℝ → B,
      (∀ t ≤ T, Tendsto (fun t₀ => P t₀ T t) atBot (𝓝 (L t))) ∧
      (∀ t ≤ T, HasDerivWithinAt L (A t * L t) (Iic T) t) := fun T => by
    obtain ⟨L, h1, -, -, h4⟩ := incomingPropagator_limit A hA hε hM (fun t _ => hBound t)
      (fun t t₀ => P t₀ T t) (fun t₀ ht₀ => hP t₀ T ht₀)
    exact ⟨L, h1, h4⟩
  choose L hL hLd using hlim
  -- propagators with different horizons agree
  have hagree : ∀ t₀ T T' t, t₀ ≤ t → t ≤ T → T ≤ T' → P t₀ T t = P t₀ T' t := by
    intro t₀ T T' t h0 h1 h2
    have hPT := hP t₀ T (h0.trans h1)
    have hPT' := hP t₀ T' ((h0.trans h1).trans h2)
    exact linearSolution_eqOn A hA hPT.2
      (fun s hs => (hPT'.2 s ⟨hs.1, hs.2.trans h2⟩).mono (Icc_subset_Icc_right h2))
      (hPT.1.trans hPT'.1.symm) ⟨h0, h1⟩
  have hLagree : ∀ T T' t, t ≤ T → T ≤ T' → L T t = L T' t := by
    intro T T' t h1 h2
    refine tendsto_nhds_unique (hL T t h1) ((hL T' t (h1.trans h2)).congr' ?_)
    filter_upwards [eventually_le_atBot t] with t₀ ht₀
    exact (hagree t₀ T T' t ht₀ h1 h2).symm
  have hLagree' : ∀ T T' t, t ≤ T → t ≤ T' → L T t = L T' t := by
    intro T T' t h1 h2
    rcases le_total T T' with h | h
    · exact hLagree T T' t h1 h
    · exact (hLagree T' T t h2 h).symm
  refine ⟨fun t => L (t + 1) t, fun t => ?_, fun t => ?_⟩
  · have hd := (hLd (t + 1) t (by linarith)).hasDerivAt (Iic_mem_nhds (by linarith))
    have heq : (fun s => L (s + 1) s) =ᶠ[𝓝 t] L (t + 1) := by
      filter_upwards [Iio_mem_nhds (show t < t + 1 by linarith)] with s hs
      exact hLagree' _ _ s (by linarith) (le_of_lt hs)
    exact hd.congr_of_eventuallyEq heq
  · set K := M / ε
    have hfin : ∀ t₀ ≤ t, ‖P t₀ (t + 1) t - 1‖ ≤ Real.exp (K * Real.exp (ε * t)) - 1 := by
      intro t₀ ht₀
      have hPt := hP t₀ (t + 1) (by linarith)
      have hsub : Icc t₀ t ⊆ Icc t₀ (t + 1) := Icc_subset_Icc_right (by linarith)
      have := norm_le_of_switched_deriv_bound (W := fun s => P t₀ (t + 1) s - 1) (c := 1)
        (a := t₀) (b := t) hε
        (fun s hs => ((hPt.2 s (hsub hs)).mono hsub).sub_const 1)
        (fun s hs => by
          have hU1 : ‖P t₀ (t + 1) s‖ ≤ ‖P t₀ (t + 1) s - 1‖ + 1 := by
            simpa using norm_add_le (P t₀ (t + 1) s - 1) 1
          calc ‖A s * P t₀ (t + 1) s‖ ≤ ‖A s‖ * ‖P t₀ (t + 1) s‖ := norm_mul_le _ _
            _ ≤ ‖A s‖ * (‖P t₀ (t + 1) s - 1‖ + 1) :=
                mul_le_mul_of_nonneg_left hU1 (norm_nonneg _)
            _ ≤ M * Real.exp (ε * s) * (‖P t₀ (t + 1) s - 1‖ + 1) :=
                mul_le_mul_of_nonneg_right (hBound s) (by positivity)) t ⟨ht₀, le_rfl⟩
      simp only [hPt.1, sub_self, norm_zero, zero_add, one_mul] at this
      refine this.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
      have hK : 0 ≤ K := div_nonneg hM hε.le
      nlinarith [Real.exp_pos (ε * t₀)]
    refine le_of_tendsto ((hL (t + 1) t (by linarith)).sub_const 1).norm ?_
    filter_upwards [eventually_le_atBot t] with t₀ ht₀
    exact hfin t₀ ht₀

end AbstractGlobal

section Concrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The interaction-picture map `exp (i (H₀ - E₀) t) = exp (-i E₀ t) exp (i H₀ t)`. -/
noncomputable def referenceFrame (H₀ : E →L[ℂ] E) (E₀ t : ℝ) : E →L[ℂ] E :=
  Complex.exp (-((t : ℂ) * ((E₀ : ℂ) * Complex.I))) • freeEvolution H₀ t

/-- `ψ` is the incoming switched state with rate `ε`: it is differentiable, solves
`i ψ' = H₀ ψ + exp (ε t) W ψ - E₀ ψ` for every real `t` (the Schrödinger equation of
`H₀ + exp (ε t) W` in the frame with the reference energy `E₀` subtracted), and its
interaction-picture form `exp (i (H₀ - E₀) t) ψ(t)` tends to `Φ₀` as `t → -∞`. -/
def IsIncomingSwitchedState (H₀ W : E →L[ℂ] E) (E₀ : ℝ) (Φ₀ : E) (ε : ℝ) (ψ : ℝ → E) :
    Prop :=
  Differentiable ℝ ψ ∧
    (∀ t, Complex.I • deriv ψ t =
      H₀ (ψ t) + ((Real.exp (ε * t) : ℝ) : ℂ) • W (ψ t) - (E₀ : ℂ) • ψ t) ∧
    Tendsto (fun t => referenceFrame H₀ E₀ t (ψ t)) atBot (𝓝 Φ₀)

/-- Unit-coupling ramp generator `-i exp (ε t) W_I(t)` of the interaction-picture equation. -/
private noncomputable def swRamp (H₀ W : E →L[ℂ] E) (ε t : ℝ) : E →L[ℂ] E :=
  (-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) • interactionPicture H₀ W t

private lemma sw_freeEvolution_add (H₀ : E →L[ℂ] E) (a b : ℝ) :
    freeEvolution H₀ (a + b) = freeEvolution H₀ a * freeEvolution H₀ b := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold freeEvolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left a).smul_right b)

private lemma sw_freeEvolution_inv (H₀ : E →L[ℂ] E) (a : ℝ) :
    freeEvolution H₀ (-a) * freeEvolution H₀ a = 1 := by
  rw [← sw_freeEvolution_add, neg_add_cancel]
  simp [freeEvolution]

private lemma sw_freeEvolution_inv' (H₀ : E →L[ℂ] E) (a : ℝ) :
    freeEvolution H₀ a * freeEvolution H₀ (-a) = 1 := by
  simpa using sw_freeEvolution_inv H₀ (-a)

private lemma sw_freeEvolution_continuous (H₀ : E →L[ℂ] E) : Continuous (freeEvolution H₀) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma sw_freeEvolution_hasDerivAt (H₀ : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (freeEvolution H₀) (freeEvolution H₀ t * (Complex.I • H₀)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H₀) t

private lemma sw_commute (H₀ : E →L[ℂ] E) (t : ℝ) :
    Commute (Complex.I • H₀) (freeEvolution H₀ t) :=
  ((Commute.refl _).smul_right t).exp_right

private lemma sw_mem_unitary (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) :
    freeEvolution H₀ t ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, hH₀.star_eq]; simp

private lemma sw_norm_apply (H₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (t : ℝ) (v : E) :
    ‖freeEvolution H₀ t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (sw_mem_unitary H₀ hH₀ t) v

private lemma sw_norm_phase (t E₀ : ℝ) :
    ‖Complex.exp (-((t : ℂ) * ((E₀ : ℂ) * Complex.I)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma sw_phase_hasDerivAt (E₀ t : ℝ) (c : ℂ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * ((s : ℂ) * ((E₀ : ℂ) * Complex.I))))
      (Complex.exp (c * ((t : ℂ) * ((E₀ : ℂ) * Complex.I))) * (c * ((E₀ : ℂ) * Complex.I))) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const ((E₀ : ℂ) * Complex.I)).const_mul c
  simpa using h.cexp

private lemma sw_norm_ramp_le [Nontrivial E] (H₀ W : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (ε t : ℝ) : ‖swRamp H₀ W ε t‖ ≤ ‖W‖ * Real.exp (ε * t) := by
  have hU (s : ℝ) : ‖freeEvolution H₀ s‖ = 1 :=
    CStarRing.norm_of_mem_unitary (sw_mem_unitary H₀ hH₀ s)
  unfold swRamp interactionPicture
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, mul_comm ‖W‖]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖freeEvolution H₀ t * W * freeEvolution H₀ (-t)‖
      ≤ ‖freeEvolution H₀ t‖ * ‖W‖ * ‖freeEvolution H₀ (-t)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖W‖ := by rw [hU, hU]; ring

private lemma sw_ramp_continuous (H₀ W : E →L[ℂ] E) (ε : ℝ) : Continuous (swRamp H₀ W ε) := by
  unfold swRamp interactionPicture
  have : Continuous fun t : ℝ => (-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) := by
    fun_prop
  exact this.smul (((sw_freeEvolution_continuous H₀).mul continuous_const).mul
    ((sw_freeEvolution_continuous H₀).comp continuous_neg))

/-- **Existence of the incoming switched state**, with the Dyson-series rate
`‖exp (i (H₀ - E₀) t) ψ(t) - Φ₀‖ ≤ (exp (‖W‖ exp (ε t) / ε) - 1) ‖Φ₀‖`. -/
theorem incomingSwitchedState_exists [Nontrivial E] (H₀ W : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → E, IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ ∧
      ∀ t, ‖referenceFrame H₀ E₀ t (ψ t) - Φ₀‖ ≤
        (Real.exp (‖W‖ / ε * Real.exp (ε * t)) - 1) * ‖Φ₀‖ := by
  obtain ⟨Uin, hUd, hUb⟩ := globalIncomingPropagator_exists (swRamp H₀ W ε)
    (sw_ramp_continuous H₀ W ε) hε (norm_nonneg W) (sw_norm_ramp_le H₀ W hH₀ ε)
  set c : ℝ → ℂ := fun s => Complex.exp (1 * ((s : ℂ) * ((E₀ : ℂ) * Complex.I)))
  set X : ℝ → E →L[ℂ] E := fun s => c s • (freeEvolution H₀ (-s) * Uin s)
  set ψ : ℝ → E := fun s => X s Φ₀
  -- the interaction-picture form of `ψ` is `Uin t Φ₀`
  have hFrame : ∀ t, referenceFrame H₀ E₀ t (ψ t) = Uin t Φ₀ := by
    intro t
    have hph : Complex.exp (-((t : ℂ) * ((E₀ : ℂ) * Complex.I))) * c t = 1 := by
      simp only [c, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hop : referenceFrame H₀ E₀ t * X t = Uin t := by
      simp only [referenceFrame, X]
      rw [smul_mul_smul_comm, hph, one_smul, ← mul_assoc, sw_freeEvolution_inv', one_mul]
    show (referenceFrame H₀ E₀ t * X t) Φ₀ = _
    rw [hop]
  -- derivative of the operator form
  set D : ℝ → E →L[ℂ] E := fun t =>
    c t • (-(freeEvolution H₀ (-t) * (Complex.I • H₀)) * Uin t +
        freeEvolution H₀ (-t) * (swRamp H₀ W ε t * Uin t)) +
      (c t * (1 * ((E₀ : ℂ) * Complex.I))) • (freeEvolution H₀ (-t) * Uin t)
  have hXd : ∀ t, HasDerivAt X (D t) t := by
    intro t
    have hNeg : HasDerivAt (fun s => freeEvolution H₀ (-s))
        (-(freeEvolution H₀ (-t) * (Complex.I • H₀))) t := by
      have := (sw_freeEvolution_hasDerivAt H₀ (-t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_neg t)
      simpa [Function.comp_def] using this
    exact (sw_phase_hasDerivAt E₀ t 1).smul (hNeg.mul (hUd t))
  have hXeq : ∀ t, Complex.I • D t =
      H₀ * X t + ((Real.exp (ε * t) : ℝ) : ℂ) • (W * X t) - (E₀ : ℂ) • X t := by
    intro t
    set a := freeEvolution H₀ (-t)
    set u := Uin t
    have hc : a * (Complex.I • H₀) = (Complex.I • H₀) * a := ((sw_commute H₀ (-t)).eq).symm
    have hW : a * (swRamp H₀ W ε t * u) =
        (-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) • (W * (a * u)) := by
      have h1 : a * freeEvolution H₀ t = 1 := by
        simpa using sw_freeEvolution_inv H₀ t
      simp only [swRamp, interactionPicture, smul_mul_assoc, mul_smul_comm]
      congr 1
      calc a * (freeEvolution H₀ t * W * freeEvolution H₀ (-t) * u)
          = (a * freeEvolution H₀ t) * W * (a * u) := by simp only [a]; noncomm_ring
        _ = W * (a * u) := by rw [h1, one_mul]
    simp only [D]
    rw [hW, hc]
    simp only [X, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, smul_add, smul_neg,
      smul_smul]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  have hψd : ∀ t, HasDerivAt ψ (D t Φ₀) t := by
    intro t
    let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E Φ₀).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt t (hXd t)
  refine ⟨ψ, ⟨fun t => (hψd t).differentiableAt, fun t => ?_, ?_⟩, fun t => ?_⟩
  · rw [(hψd t).deriv]
    have := congrArg (fun T : E →L[ℂ] E => T Φ₀) (hXeq t)
    exact this
  · have hT : Tendsto (fun t => Uin t Φ₀) atBot (𝓝 Φ₀) := by
      have hlim : Tendsto (fun t => Real.exp (‖W‖ / ε * Real.exp (ε * t)) - 1) atBot (𝓝 0) := by
        have h0 : Tendsto (fun t => Real.exp (ε * t)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)
        have := ((h0.const_mul (‖W‖ / ε)).rexp).sub_const 1
        simpa using this
      have h1 : Tendsto Uin atBot (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) hUb hlim
      exact ((ContinuousLinearMap.apply ℂ E Φ₀).continuous.tendsto 1).comp h1
    exact hT.congr fun t => (hFrame t).symm
  · rw [hFrame, show Uin t Φ₀ - Φ₀ = (Uin t - 1) Φ₀ by simp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hUb t) (norm_nonneg _))

/-- **Uniqueness of the incoming switched state.** Two incoming states with the same rate,
reference vector and energy coincide. `W` need not be self-adjoint. -/
theorem incomingSwitchedState_unique (H₀ W : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (Φ₀ : E) (E₀ : ℝ) {ε : ℝ} (hε : 0 < ε) {ψ₁ ψ₂ : ℝ → E}
    (h₁ : IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ₁)
    (h₂ : IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨hd₁, he₁, hl₁⟩ := h₁
  obtain ⟨hd₂, he₂, hl₂⟩ := h₂
  set χ : ℝ → E := fun t => ψ₁ t - ψ₂ t
  set p : ℝ → ℂ := fun s => Complex.exp (-1 * ((s : ℂ) * ((E₀ : ℂ) * Complex.I)))
  set Y : ℝ → E := fun t => p t • freeEvolution H₀ t (χ t)
  have hYeq : ∀ t, Y t = referenceFrame H₀ E₀ t (ψ₁ t) - referenceFrame H₀ E₀ t (ψ₂ t) := by
    intro t
    simp [Y, p, χ, referenceFrame, smul_sub]
  have hYlim : Tendsto Y atBot (𝓝 0) := by
    have := hl₁.sub hl₂
    rw [sub_self] at this
    exact this.congr fun t => (hYeq t).symm
  have hNorm : ∀ t, ‖Y t‖ = ‖χ t‖ := by
    intro t
    simp only [Y, p, norm_smul, sw_norm_apply H₀ hH₀]
    rw [show (-1 : ℂ) * ((t : ℂ) * ((E₀ : ℂ) * Complex.I)) =
      -((t : ℂ) * ((E₀ : ℂ) * Complex.I)) by ring, sw_norm_phase, one_mul]
  set Y' : ℝ → E := fun t => p t • freeEvolution H₀ t
    ((-(Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) • W (χ t))
  have hYd : ∀ t, HasDerivAt Y (Y' t) t := by
    intro t
    have hχ : HasDerivAt χ (deriv ψ₁ t - deriv ψ₂ t) t :=
      (hd₁ t).hasDerivAt.sub (hd₂ t).hasDerivAt
    have hUℝ := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (sw_freeEvolution_hasDerivAt H₀ t)
    have hUχ : HasDerivAt (fun s => freeEvolution H₀ s (χ s))
        ((freeEvolution H₀ t * (Complex.I • H₀)) (χ t) +
          freeEvolution H₀ t (deriv ψ₁ t - deriv ψ₂ t)) t :=
      hUℝ.clm_apply hχ
    have h := (sw_phase_hasDerivAt E₀ t (-1)).smul hUχ
    convert h using 1
    -- solve the equations for the derivatives
    have hs₁ : deriv ψ₁ t = (-Complex.I) • (H₀ (ψ₁ t) + ((Real.exp (ε * t) : ℝ) : ℂ) • W (ψ₁ t) -
        (E₀ : ℂ) • ψ₁ t) := by
      rw [← he₁ t, smul_smul]; simp
    have hs₂ : deriv ψ₂ t = (-Complex.I) • (H₀ (ψ₂ t) + ((Real.exp (ε * t) : ℝ) : ℂ) • W (ψ₂ t) -
        (E₀ : ℂ) • ψ₂ t) := by
      rw [← he₂ t, smul_smul]; simp
    simp only [Y', χ, hs₁, hs₂, mul_apply_eq_comp, _root_.smul_apply,
      map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]
    module
  have hY'b : ∀ t, ‖Y' t‖ ≤ ‖W‖ * Real.exp (ε * t) * (‖Y t‖ + 0) := by
    intro t
    simp only [Y', p, norm_smul, sw_norm_apply H₀ hH₀, norm_neg, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, add_zero, hNorm]
    rw [show (-1 : ℂ) * ((t : ℂ) * ((E₀ : ℂ) * Complex.I)) =
      -((t : ℂ) * ((E₀ : ℂ) * Complex.I)) by ring, sw_norm_phase, one_mul]
    calc Real.exp (ε * t) * ‖W (χ t)‖ ≤ Real.exp (ε * t) * (‖W‖ * ‖χ t‖) :=
          mul_le_mul_of_nonneg_left (W.le_opNorm _) (Real.exp_pos _).le
      _ = _ := by ring
  have hzero : ∀ t, Y t = 0 := by
    intro t
    have hbound : ∀ a ≤ t, ‖Y t‖ ≤ ‖Y a‖ * Real.exp (‖W‖ / ε * Real.exp (ε * t)) := by
      intro a ha
      have := norm_le_of_switched_deriv_bound (W := Y) (W' := Y') (c := 0) (a := a) (b := t) hε
        (fun s _ => (hYd s).hasDerivWithinAt) (fun s _ => hY'b s) t ⟨ha, le_rfl⟩
      simp only [add_zero, sub_zero] at this
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      have : 0 ≤ ‖W‖ / ε := div_nonneg (norm_nonneg _) hε.le
      nlinarith [Real.exp_pos (ε * a)]
    have hT : Tendsto (fun a => ‖Y a‖ * Real.exp (‖W‖ / ε * Real.exp (ε * t))) atBot (𝓝 0) := by
      simpa using hYlim.norm.mul_const (Real.exp (‖W‖ / ε * Real.exp (ε * t)))
    have := ge_of_tendsto hT (by
      filter_upwards [eventually_le_atBot t] with a ha
      exact hbound a ha)
    exact norm_le_zero_iff.1 this
  funext t
  have := hzero t
  rw [← norm_eq_zero, hNorm, norm_eq_zero] at this
  exact sub_eq_zero.1 this

/-- **Existence and uniqueness** of the incoming switched state. -/
theorem incomingSwitchedState_existsUnique [Nontrivial E] (H₀ W : E →L[ℂ] E)
    (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃! ψ : ℝ → E, IsIncomingSwitchedState H₀ W E₀ Φ₀ ε ψ := by
  obtain ⟨ψ, hψ, -⟩ := incomingSwitchedState_exists H₀ W hH₀ Φ₀ E₀ hε
  exact ⟨ψ, hψ, fun ψ' hψ' => incomingSwitchedState_unique H₀ W hH₀ Φ₀ E₀ hε hψ' hψ⟩

/-- **Gell-Mann–Low endpoint from the incoming switched states (QF-137).** For each rate
`ε > 0` let `ψ ε` be the incoming switched state. Coupling `g` is reached at time `log g / ε`,
so unit coupling is time `0`. If the overlap `⟨Φ₀, ψ ε 0⟩` is eventually nonzero, the
overlap-normalized state converges to `χ` as `ε → 0⁺`, and `i ε` times its coupling derivative
at `g = 1` tends to zero, then `χ` is an eigenvector of `H₀ + W` with unit overlap. -/
theorem incomingSwitchedState_endpoint_eigenvector (H₀ W : E →L[ℂ] E) (E₀ : ℝ) (Φ₀ : E)
    (ψ : ℝ → ℝ → E) (hψ : ∀ ε, 0 < ε → IsIncomingSwitchedState H₀ W E₀ Φ₀ ε (ψ ε))
    (χ : E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪Φ₀, ψ ε 0⟫_ℂ ≠ 0)
    (hLimit : Tendsto (fun ε => (⟪Φ₀, ψ ε 0⟫_ℂ)⁻¹ • ψ ε 0) (𝓝[>] (0 : ℝ)) (𝓝 χ))
    (hShape : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) •
        deriv (fun g => (⟪Φ₀, ψ ε (Real.log g / ε)⟫_ℂ)⁻¹ • ψ ε (Real.log g / ε)) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ⟪Φ₀, χ⟫_ℂ = 1 ∧ χ ≠ 0 ∧ (H₀ + W) χ = ⟪Φ₀, (H₀ + W) χ⟫_ℂ • χ := by
  set st : ℝ → ℝ → E := fun ε g => ψ ε (Real.log g / ε)
  set ov : ℝ → ℝ → ℂ := fun ε g => ⟪Φ₀, st ε g⟫_ℂ
  set nm : ℝ → ℝ → E := fun ε g => (ov ε g)⁻¹ • st ε g
  have hst1 : ∀ ε, st ε 1 = ψ ε 0 := fun ε => by simp [st]
  have hLimit' : Tendsto (fun ε => nm ε 1) (𝓝[>] (0 : ℝ)) (𝓝 χ) := by
    simpa [nm, ov, hst1] using hLimit
  have hmain := gellMannLow_endpoint_eigenvector (H₀ + W) (innerSL ℂ Φ₀) (E₀ : ℂ) ov nm
    (fun ε => deriv (ov ε) 1) (fun ε => deriv (nm ε) 1)
    (fun ε => deriv (fun g => ov ε g • nm ε g) 1) χ ?_ hLimit' hShape
  · simpa using hmain
  filter_upwards [self_mem_nhdsWithin, hOverlap] with ε (hε : 0 < ε) hov
  rw [← hst1] at hov
  obtain ⟨hdiff, heq, -⟩ := hψ ε hε
  -- the coupling coordinate `g ↦ log g / ε` at `g = 1`
  have hcoord : HasDerivAt (fun g : ℝ => Real.log g / ε) (1 / ε) 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).div_const ε
  have hd : HasDerivAt (st ε) ((1 / ε) • deriv (ψ ε) 0) 1 := by
    have := (hdiff (Real.log 1 / ε)).hasDerivAt.scomp 1 hcoord
    simpa [st, Function.comp_def] using this
  have hid : (Complex.I * (ε : ℂ)) • ((1 / ε) • deriv (ψ ε) 0) =
      (H₀ + W) (st ε 1) - (E₀ : ℂ) • st ε 1 := by
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    rw [hst1, _root_.add_apply, ← Complex.coe_smul (1 / ε : ℝ) (deriv (ψ ε) 0),
      smul_smul, show Complex.I * (ε : ℂ) * ((1 / ε : ℝ) : ℂ) = Complex.I by
        push_cast; field_simp]
    have := heq 0
    simpa using this
  have hovd : HasDerivAt (ov ε) (⟪Φ₀, (1 / ε) • deriv (ψ ε) 0⟫_ℂ) 1 := by
    exact ((innerSL ℂ Φ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 1 hd
  have hnmD : DifferentiableAt ℝ (nm ε) 1 :=
    (hovd.differentiableAt.inv hov).smul hd.differentiableAt
  have hraw : (fun g => ov ε g • nm ε g) =ᶠ[𝓝 1] st ε := by
    filter_upwards [hovd.continuousAt.eventually_ne hov] with g hg
    simp only [nm, smul_smul, mul_inv_cancel₀ hg, one_smul]
  have hrawD : HasDerivAt (fun g => ov ε g • nm ε g) ((1 / ε) • deriv (ψ ε) 0) 1 :=
    hd.congr_of_eventuallyEq hraw
  refine ⟨hov, ?_, hovd.differentiableAt.hasDerivAt, hnmD.hasDerivAt,
    hrawD.differentiableAt.hasDerivAt, ?_⟩
  · simp [nm, ov, inv_mul_cancel₀ hov]
  · rw [hrawD.deriv, hraw.eq_of_nhds]
    simpa [_root_.add_apply] using hid

end Concrete

end Coelestis.QuantumFieldTheory
