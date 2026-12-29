import Coelestis.Spectroscopy.QuantumDipoleLineShape
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SP-13 · Time-domain KMS condition and the first-order Dyson term (proof)

**Theory.** For a finite-dimensional system the thermal dipole correlation
`C(t) = Tr(ρ μ(t) μ)` (`ρ = e^{-βH}/Z`, `μ(t) = e^{itH} μ e^{-itH}`, ħ = 1) extends to complex
times, the extension is entire, and it satisfies the Kubo–Martin–Schwinger condition
`C(t - iβ) = C(-t)`, the time-domain form of detailed balance (`dipoleLineWeight_kms`/SP-13.18 give the frequency
form). Separately, the weak-drive amplitude used in SP-13.19/SP-13.20 is derived from the Schrödinger
equation: for `U' = -i (H + F e^{-iωt} μ) U`, `U(0) = 1`, the interaction-picture propagator
`U_I(T) = e^{iTH} U(T)` equals `1 + K(T)` up to an explicit remainder of order `|F|²`, where
`K(T) = -iF ∫₀ᵀ e^{-iωs} μ(s) ds` is `firstOrderDysonOperator`.

**Setting and assumptions.** `n` is a finite index type, `H μ : Matrix n n ℂ`, `β : ℝ`. The
complex-time correlation `thermalDipoleCorrelationComplex β H μ z` replaces `t` by `z` in both
exponentials. KMS (SP-13.21/`thermalDipoleCorrelation_kms`) and entireness (`thermalDipoleCorrelationComplex_entire`) need no hypothesis on `H`, `μ` or `β`;
if `Tr e^{-βH} = 0` both sides of the KMS identity vanish. The Bohr-sum form (`thermalDipoleCorrelationComplex_eq_sum`) uses a
unitary diagonalization of `H` and a Hermitian `μ`, as in SP-13.15. For the Dyson estimate
(`interactionPropagator_hasDerivAt`, `dysonRemainder_le`, `dysonRemainder_le_sq`): `H` Hermitian, `μ` arbitrary, `F : ℂ`, `ω : ℝ`, the rotating-wave drive
`H + F e^{-iωt} μ` (`rwaDrivenHamiltonian`), and a solution `U` of the Schrödinger equation on
`[0, T]` with `U(0) = 1` (existence is assumed, not proved). Norms are the operator norm on `ℂⁿ`
with its Euclidean norm (`matrixOpNorm`).

**Which version.** KMS for all complex `z`, plus the real-time corollary. "Extends to an entire
function" is stated as: differentiable on `ℂ`, and every entire function that agrees with `C` on
`ℝ` equals it. Dyson: `‖U_I(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT ≤ (aT)² e^{aT}/2` with
`a = |F| ‖μ‖`, for `T ≥ 0`.

**Not covered.** Existence of the solution `U` (the time-ordered exponential), Dyson terms of
order two and higher, the non-rotating-wave drive `F cos(ωt) μ` (the same proof applies but it is
not stated), infinite-dimensional Hamiltonians, and the KMS condition for general pairs of
observables.

**Proof sketch.** KMS: `e^{aH} e^{bH} = e^{(a+b)H}` (`Matrix.exp_add_of_commute`) turns
`e^{-βH} e^{i(z - iβ)H}` into `e^{izH}`, then cyclicity of the trace and commutation of
`e^{-βH}` with `e^{-izH}`. Entire: `z ↦ e^{czH}` is differentiable (Mathlib's
`differentiable_exp_smul_const`, with a local matrix norm), composed with the trace; uniqueness is
the identity theorem (`AnalyticOnNhd.eq_of_frequently_eq`) at an accumulation point of `ℝ`.
Bohr sum: both sides are entire and agree on `ℝ` by SP-13.15. Dyson: entrywise product rule and
the derivative of the matrix exponential give the interaction-picture equation
`U_I' = A U_I` with `A(t) = -iF e^{-iωt} μ(t)`; `K' = A` by the fundamental theorem of calculus.
Transferred to operators on `ℂⁿ`, where `e^{itH}` is unitary and `‖A(t)‖ ≤ |F| ‖μ‖`, Grönwall gives
`‖U_I(t) - 1‖ ≤ e^{at} - 1`, and the remainder `R = U_I - 1 - K` has `R' = A (U_I - 1)`, so the
fencing theorem (`image_norm_le_of_norm_deriv_right_le_deriv_boundary`) bounds `‖R(T)‖`.

Catalogue id SP-13 (propositions SP-13.21).
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Thermal dipole correlation at complex time `z`: `Tr(ρ e^{izH} μ e^{-izH} μ)`. On the real axis
it is `thermalDipoleCorrelation` (`thermalDipoleCorrelationComplex_ofReal`). -/
noncomputable def thermalDipoleCorrelationComplex (β : ℝ) (H μ : Matrix n n ℂ) (z : ℂ) : ℂ :=
  trace (gibbsState β H * (NormedSpace.exp ((Complex.I * z) • H) * μ *
    NormedSpace.exp ((-(Complex.I * z)) • H)) * μ)

/-- Rotating-wave driven Hamiltonian `H + F e^{-iωt} μ` (ħ = 1); its interaction-picture
perturbation `F e^{-iωs} μ(s)` is the integrand of `firstOrderDysonOperator`. -/
noncomputable def rwaDrivenHamiltonian (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) : Matrix n n ℂ :=
  H + (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))) • μ

/-- Second-order Dyson remainder `U_I(T) - 1 - K(T)` of the interaction-picture propagator
`U_I(T) = e^{iTH} U(T)`, with `K` the first-order Dyson operator. -/
noncomputable def dysonRemainder (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ) (U : ℝ → Matrix n n ℂ)
    (T : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (T : ℂ)) • H) * U T - 1 - firstOrderDysonOperator H μ F ω T

/-- Operator norm of a matrix acting on `ℂⁿ` with the Euclidean norm (the spectral norm); this
is the norm of Mathlib's scoped `Matrix.Norms.L2Operator` instance (`Matrix.cstar_norm_def`). -/
noncomputable def matrixOpNorm (M : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖

private lemma exp_smul_add (H : Matrix n n ℂ) (a b : ℂ) :
    NormedSpace.exp ((a + b) • H) = NormedSpace.exp (a • H) * NormedSpace.exp (b • H) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left a).smul_right b)

private lemma exp_smul_neg_mul (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp ((-a) • H) * NormedSpace.exp (a • H) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exp_smul_mul_neg (H : Matrix n n ℂ) (a : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp ((-a) • H) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- **The complex-time correlation extends the real-time one.**
`C(t)` for real `t` is the restriction of `thermalDipoleCorrelationComplex` to the real axis. -/
theorem thermalDipoleCorrelationComplex_ofReal (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) :
    thermalDipoleCorrelationComplex β H μ t = thermalDipoleCorrelation β H μ t := rfl

private lemma kms_core (P Q A B μ : Matrix n n ℂ) (c : ℂ) (hPQ : P * Q = 1)
    (hBP : B * P = P * B) :
    trace ((c • P) * (Q * A * μ * (B * P)) * μ) = trace ((c • P) * (B * μ * A) * μ) := by
  have h1 : (c • P) * (Q * A * μ * (B * P)) * μ = c • ((A * μ) * (B * P * μ)) := by
    simp only [Matrix.smul_mul, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h2 : (c • P) * (B * μ * A) * μ = c • ((B * P * μ) * (A * μ)) := by
    simp only [Matrix.smul_mul, ← Matrix.mul_assoc, hBP]
  rw [h1, h2, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm (A * μ)]

private lemma kms_of_exp_hom (E : ℂ → Matrix n n ℂ) (hadd : ∀ a b, E (a + b) = E a * E b)
    (h0 : E 0 = 1) (β : ℝ) (μ : Matrix n n ℂ) (z : ℂ) :
    trace (((trace (E (-(β : ℂ))))⁻¹ • E (-(β : ℂ))) *
        (E (Complex.I * (z - β * Complex.I)) * μ * E (-(Complex.I * (z - β * Complex.I)))) * μ) =
      trace (((trace (E (-(β : ℂ))))⁻¹ • E (-(β : ℂ))) *
        (E (Complex.I * -z) * μ * E (-(Complex.I * -z))) * μ) := by
  have e1 : Complex.I * (z - β * Complex.I) = (β : ℂ) + Complex.I * z := by
    linear_combination (-(β : ℂ)) * Complex.I_sq
  have e2 : -(Complex.I * (z - β * Complex.I)) = -(Complex.I * z) + -(β : ℂ) := by
    linear_combination (β : ℂ) * Complex.I_sq
  have e3 : Complex.I * -z = -(Complex.I * z) := by ring
  have e4 : -(Complex.I * -z) = Complex.I * z := by ring
  have hPQ : E (-(β : ℂ)) * E β = 1 := by rw [← hadd, neg_add_cancel, h0]
  have hBP : E (-(Complex.I * z)) * E (-(β : ℂ)) = E (-(β : ℂ)) * E (-(Complex.I * z)) := by
    rw [← hadd, ← hadd, add_comm]
  have k := kms_core (E (-(β : ℂ))) (E β) (E (Complex.I * z)) (E (-(Complex.I * z))) μ
    (trace (E (-(β : ℂ))))⁻¹ hPQ hBP
  rw [← hadd, ← hadd, ← e1, ← e2, ← e3, ← e4] at k
  exact k

/-- **SP-13.21 · KMS condition in the time domain.** For every complex `z`,
`C(z - iβ) = C(-z)`. No hypothesis on `H`, `μ` or `β` is needed. -/
theorem thermalDipoleCorrelationComplex_kms (β : ℝ) (H μ : Matrix n n ℂ) (z : ℂ) :
    thermalDipoleCorrelationComplex β H μ (z - β * Complex.I) =
      thermalDipoleCorrelationComplex β H μ (-z) := by
  unfold thermalDipoleCorrelationComplex gibbsState
  exact kms_of_exp_hom (fun c => NormedSpace.exp (c • H)) (exp_smul_add H)
    (by simp [NormedSpace.exp_zero]) β μ z

/-- **KMS condition for the real-time correlation.** `C(t - iβ) = C(-t)` for real
`t`, with `C(-t) = Tr(ρ μ(-t) μ)` the real-time thermal dipole correlation. -/
theorem thermalDipoleCorrelation_kms (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) :
    thermalDipoleCorrelationComplex β H μ (t - β * Complex.I) =
      thermalDipoleCorrelation β H μ (-t) := by
  rw [thermalDipoleCorrelationComplex_kms, ← Complex.ofReal_neg]
  rfl

private lemma differentiable_thermalDipoleCorrelationComplex (β : ℝ) (H μ : Matrix n n ℂ) :
    Differentiable ℂ (thermalDipoleCorrelationComplex β H μ) := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hA : Differentiable ℂ fun z : ℂ => NormedSpace.exp ((Complex.I * z) • H) :=
    (differentiable_exp_smul_const ℂ H).comp (differentiable_id.const_mul Complex.I)
  have hB : Differentiable ℂ fun z : ℂ => NormedSpace.exp ((-(Complex.I * z)) • H) :=
    (differentiable_exp_smul_const ℂ H).comp (differentiable_id.const_mul Complex.I).neg
  have hM : Differentiable ℂ fun z : ℂ => gibbsState β H *
      (NormedSpace.exp ((Complex.I * z) • H) * μ * NormedSpace.exp ((-(Complex.I * z)) • H)) * μ :=
    (((hA.mul_const μ).mul hB).const_mul _).mul_const μ
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    { toFun := fun M => trace M
      map_add' := fun _ _ => Matrix.trace_add _ _
      map_smul' := fun _ _ => Matrix.trace_smul _ _
      cont := by unfold Matrix.trace Matrix.diag; fun_prop }
  exact L.differentiable.comp hM

/-- **The complex-time correlation is entire and is the unique entire extension of
the real-time correlation.** -/
theorem thermalDipoleCorrelationComplex_entire (β : ℝ) (H μ : Matrix n n ℂ) :
    Differentiable ℂ (thermalDipoleCorrelationComplex β H μ) ∧
      ∀ G : ℂ → ℂ, Differentiable ℂ G →
        (∀ t : ℝ, G t = thermalDipoleCorrelation β H μ t) →
        G = thermalDipoleCorrelationComplex β H μ := by
  have hd := differentiable_thermalDipoleCorrelationComplex β H μ
  refine ⟨hd, fun G hG hGt => ?_⟩
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd) ?_
  have h_real : ∃ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      G x = thermalDipoleCorrelationComplex β H μ x :=
    .of_forall fun x => by rw [hGt, thermalDipoleCorrelationComplex_ofReal]
  rw [frequently_iff_seq_forall] at h_real ⊢
  obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
  refine ⟨fun k => (xs k : ℂ), ?_, fun k => hx_eq k⟩
  rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
  constructor
  · rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp hx_tendsto.1
  · simpa using hx_tendsto.2

/-- **Complex-time Bohr-line formula.** For `H = U diag(E) Uᴴ` with `U` unitary and a
Hermitian dipole, `C(z) = Σ_{a,b} p_a |M_ab|² e^{-iz(E_b - E_a)}` for every complex `z`
(`M = Uᴴ μ U`): the entire extension of SP-13.15 is the same finite sum of exponentials. -/
theorem thermalDipoleCorrelationComplex_eq_sum (β : ℝ) (H μ U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
    (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ) (hμ : μ.IsHermitian) (z : ℂ) :
    thermalDipoleCorrelationComplex β H μ z =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖(Uᴴ * μ * U) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(z * ((E b - E a : ℝ) : ℂ) * Complex.I)) := by
  have hG : Differentiable ℂ fun w : ℂ => ∑ a, ∑ b,
      ((boltzmannWeight β E a * ‖(Uᴴ * μ * U) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(w * ((E b - E a : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have h := (thermalDipoleCorrelationComplex_entire β H μ).2 _ hG
    (fun t => (thermalDipoleCorrelation_eq_sum β H μ U hU E hH hμ t).symm)
  exact (congrFun h z).symm

/-! ### First-order Dyson term from the Schrödinger equation -/

omit [Fintype n] [DecidableEq n] in
private lemma smul_eq_real_smul (H : Matrix n n ℂ) (c : ℂ) (s : ℝ) :
    (c * (s : ℂ)) • H = s • (c • H) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- Entrywise derivative of `s ↦ exp((c s) H)`. -/
private lemma exp_mul_smul_entry_hasDerivAt (H : Matrix n n ℂ) (c : ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((c * (s : ℂ)) • H) i j)
      ((NormedSpace.exp ((c * (t : ℂ)) • H) * (c • H)) i j) t := by
  simp only [smul_eq_real_smul]
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) (c • H) t)

private lemma expI_entry_hasDerivAt (H : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) i j)
      ((NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (Complex.I • H)) i j) t :=
  exp_mul_smul_entry_hasDerivAt H Complex.I t i j

private lemma expI_entry_continuous (H : Matrix n n ℂ) (i j : n) :
    Continuous fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) i j :=
  continuous_iff_continuousAt.2 fun t => (expI_entry_hasDerivAt H t i j).continuousAt

private lemma expNegI_entry_continuous (H : Matrix n n ℂ) (i j : n) :
    Continuous fun s : ℝ => NormedSpace.exp ((-(Complex.I * (s : ℂ))) • H) i j := by
  have h : (fun s : ℝ => NormedSpace.exp ((-(Complex.I * (s : ℂ))) • H) i j) =
      fun s : ℝ => NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) i j := by
    funext s; rw [neg_mul]
  rw [h]
  exact continuous_iff_continuousAt.2 fun t =>
    (exp_mul_smul_entry_hasDerivAt H (-Complex.I) t i j).continuousAt

lemma heisenbergDipole_entry_continuous (H μ : Matrix n n ℂ) (i j : n) :
    Continuous fun s : ℝ => heisenbergDipole H μ s i j := by
  simp only [heisenbergDipole, Matrix.mul_apply]
  exact continuous_finsetSum _ fun l _ =>
    (continuous_finsetSum _ fun k _ => (expI_entry_continuous H i k).mul continuous_const).mul
      (expNegI_entry_continuous H l j)

/-- The drive term `-i F e^{-iωt} μ(t)` of the interaction-picture equation. -/
private lemma drive_algebra (X Y H μ V : Matrix n n ℂ) (f : ℂ) (hYX : Y * X = 1) :
    X * (Complex.I • H) * V + X * ((-Complex.I) • ((H + f • μ) * V)) =
      ((-Complex.I) * f) • (X * μ * Y) * (X * V) := by
  have e1 : X * μ * Y * (X * V) = X * μ * V := by
    rw [Matrix.mul_assoc (X * μ) Y, ← Matrix.mul_assoc Y, hYX, Matrix.one_mul]
  rw [Matrix.smul_mul, e1]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
    smul_add]
  module

omit [DecidableEq n] in
lemma matrix_mul_hasDerivAt_of_entries (P Q : ℝ → Matrix n n ℂ) (P' Q' : Matrix n n ℂ) (t : ℝ)
    (hP : ∀ i k, HasDerivAt (fun s => P s i k) (P' i k) t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s => P s * Q s) (P' * Q t + P t * Q') t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have key := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasDerivAt.mul (hP i k) (hasDerivAt_pi.1 (hasDerivAt_pi.1 hQ k) j)
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, Pi.mul_apply] using key

/-- **Interaction-picture Schrödinger equation.** If `U` solves
`U' = -i (H + F e^{-iωt} μ) U` at `t`, then `U_I(s) = e^{isH} U(s)` satisfies
`U_I'(t) = -i F e^{-iωt} μ(t) U_I(t)` with the Heisenberg dipole `μ(t) = e^{itH} μ e^{-itH}`. -/
theorem interactionPropagator_hasDerivAt (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (t : ℝ)
    (hU : HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s)
      (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
        heisenbergDipole H μ t * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U t)) t := by
  have h := matrix_mul_hasDerivAt_of_entries (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) U
    _ _ t (expI_entry_hasDerivAt H t) hU
  have halg := drive_algebra (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))
    (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) H μ (U t)
    (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))) (exp_smul_neg_mul H (Complex.I * t))
  exact (congrArg (fun D : Matrix n n ℂ =>
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s) D t) halg).mp h

private lemma firstOrderDysonOperator_hasDerivAt (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) :
    HasDerivAt (firstOrderDysonOperator H μ F ω)
      (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
        heisenbergDipole H μ t) t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  have hg : Continuous fun s : ℝ =>
      Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) * heisenbergDipole H μ s i j :=
    (by fun_prop : Continuous fun s : ℝ => Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ)))).mul
      (heisenbergDipole_entry_continuous H μ i j)
  have h := HasDerivAt.const_mul (-Complex.I * F) (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hfun : (fun s => firstOrderDysonOperator H μ F ω s i j) = fun u => -Complex.I * F *
      ∫ s in (0 : ℝ)..u, Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) *
        heisenbergDipole H μ s i j := rfl
  rw [hfun]
  convert h using 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Grönwall and quadratic bounds for the first-order Dyson remainder of a bounded generator. -/
lemma norm_dysonRemainder_le_of_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedSpace ℝ 𝔸] (A W K : ℝ → 𝔸)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (hW0 : W 0 = 1) (hK0 : K 0 = 0)
    (hW : ∀ t ∈ Set.Icc 0 T, HasDerivAt W (A t * W t) t)
    (hK : ∀ t ∈ Set.Icc 0 T, HasDerivAt K (A t) t)
    (hA : ∀ t ∈ Set.Icc 0 T, ‖A t‖ ≤ a) :
    ‖W T - 1 - K T‖ ≤ Real.exp (a * T) - 1 - a * T ∧
      ‖W T - 1 - K T‖ ≤ (a * T) ^ 2 / 2 * Real.exp (a * T) := by
  have hIco : ∀ x ∈ Set.Ico (0 : ℝ) T, x ∈ Set.Icc (0 : ℝ) T :=
    fun x hx => Set.Ico_subset_Icc_self hx
  have hstep1 : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖W x - 1‖ ≤ Real.exp (a * x) - 1 := by
    have hcont : ContinuousOn (fun x => W x - 1) (Set.Icc 0 T) := fun x hx =>
      ((hW x hx).continuousAt.sub continuousAt_const).continuousWithinAt
    have hder : ∀ x ∈ Set.Ico (0 : ℝ) T,
        HasDerivWithinAt (fun x => W x - 1) (A x * W x) (Set.Ici x) x :=
      fun x hx => ((hW x (hIco x hx)).sub_const 1).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) T, ‖A x * W x‖ ≤ a * ‖W x - 1‖ + a := by
      intro x hx
      have hWx : ‖W x‖ ≤ ‖W x - 1‖ + 1 := by
        calc ‖W x‖ = ‖(W x - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖W x - 1‖ + ‖(1 : 𝔸)‖ := norm_add_le _ _
          _ ≤ ‖W x - 1‖ + 1 := by linarith
      calc ‖A x * W x‖ ≤ ‖A x‖ * ‖W x‖ := norm_mul_le _ _
        _ ≤ a * (‖W x - 1‖ + 1) := mul_le_mul (hA x (hIco x hx)) hWx (norm_nonneg _) ha
        _ = a * ‖W x - 1‖ + a := by ring
    intro x hx
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hcont hder (by simp [hW0]) hbound x hx
    rw [sub_zero] at this
    refine this.trans (le_of_eq ?_)
    rcases eq_or_ne a 0 with h0 | h0
    · subst h0; simp [gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 h0]; simp [div_self h0]
  have hg : ContinuousOn (fun x => W x - 1 - K x) (Set.Icc 0 T) := fun x hx =>
    (((hW x hx).continuousAt.sub continuousAt_const).sub (hK x hx).continuousAt).continuousWithinAt
  have hg' : ∀ x ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (fun x => W x - 1 - K x) (A x * (W x - 1)) (Set.Ici x) x := by
    intro x hx
    have := ((hW x (hIco x hx)).sub_const 1).sub (hK x (hIco x hx))
    rw [mul_sub, mul_one]
    exact this.hasDerivWithinAt
  have hg0 : ‖W 0 - 1 - K 0‖ ≤ 0 := by simp [hW0, hK0]
  have hdb : ∀ x ∈ Set.Ico (0 : ℝ) T, ‖A x * (W x - 1)‖ ≤ a * (Real.exp (a * x) - 1) :=
    fun x hx => (norm_mul_le _ _).trans
      (mul_le_mul (hA x (hIco x hx)) (hstep1 x (hIco x hx)) (norm_nonneg _) ha)
  constructor
  · have hB : ∀ x, HasDerivAt (fun x => Real.exp (a * x) - 1 - a * x)
        (a * Real.exp (a * x) - a) x := by
      intro x
      have h1 := ((hasDerivAt_id x).const_mul a).exp
      have h2 := (hasDerivAt_id x).const_mul a
      convert (h1.sub_const 1).sub h2 using 1
      · funext y; simp only [id, Pi.sub_apply]
      · simp only [id]; ring
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hg hg'
      (B := fun x => Real.exp (a * x) - 1 - a * x) (by simpa using hg0) hB
      (fun x hx => (hdb x hx).trans (le_of_eq (by ring))) ⟨hT, le_rfl⟩
  · have hB : ∀ x, HasDerivAt (fun x => a ^ 2 * Real.exp (a * T) * x ^ 2 / 2)
        (a ^ 2 * Real.exp (a * T) * x) x := by
      intro x
      convert ((hasDerivAt_pow 2 x).const_mul (a ^ 2 * Real.exp (a * T))).div_const 2 using 1
      push_cast; ring
    have hb : ∀ x ∈ Set.Ico (0 : ℝ) T, ‖A x * (W x - 1)‖ ≤ a ^ 2 * Real.exp (a * T) * x := by
      intro x hx
      have hx0 : 0 ≤ a * x := mul_nonneg ha hx.1
      have he : Real.exp (a * x) - 1 ≤ a * x * Real.exp (a * x) := by
        have h := Real.add_one_le_exp (-(a * x))
        have h2 : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (a * x)).le]
      have hmono : Real.exp (a * x) ≤ Real.exp (a * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le ha)
      calc ‖A x * (W x - 1)‖ ≤ a * (Real.exp (a * x) - 1) := hdb x hx
        _ ≤ a * (a * x * Real.exp (a * T)) := by
          apply mul_le_mul_of_nonneg_left _ ha
          exact he.trans (mul_le_mul_of_nonneg_left hmono hx0)
        _ = a ^ 2 * Real.exp (a * T) * x := by ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary hg hg'
      (B := fun x => a ^ 2 * Real.exp (a * T) * x ^ 2 / 2) (by simpa using hg0) hB hb
      ⟨hT, le_rfl⟩
    refine this.trans (le_of_eq ?_)
    ring

set_option backward.isDefEq.respectTransparency false in
lemma toEuclideanCLM_hasDerivAt (V : ℝ → Matrix n n ℂ) (V' : Matrix n n ℂ) (t : ℝ)
    (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (V s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) V') t := by
  have hexp : ∀ M : Matrix n n ℂ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M =
      ∑ i, ∑ j, M i j • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.single i j 1) := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [show (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (V s)) = fun s =>
      ∑ i, ∑ j, V s i j • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.single i j 1) from
    funext fun s => hexp (V s), hexp V']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.smul_const (hasDerivAt_pi.1 (hasDerivAt_pi.1 hV i) j)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.single i j 1))

private lemma toEuclideanCLM_mem_unitary (Z : Matrix n n ℂ) (h1 : star Z * Z = 1)
    (h2 : Z * star Z = 1) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Z ∈
      unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, h1, h2, map_one, and_self]

private lemma toEuclideanCLM_unitary_pair (X Y : Matrix n n ℂ) (hXs : star X = Y)
    (hYX : Y * X = 1) (hXY : X * Y = 1) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X ∈
        unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ∧
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Y ∈
        unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  have hYs : star Y = X := by rw [← hXs, star_star]
  exact ⟨toEuclideanCLM_mem_unitary X (by rw [hXs]; exact hYX) (by rw [hXs]; exact hXY),
    toEuclideanCLM_mem_unitary Y (by rw [hYs]; exact hXY) (by rw [hYs]; exact hYX)⟩

private lemma star_expI (H : Matrix n n ℂ) (hH : H.IsHermitian) (r : ℝ) :
    star (NormedSpace.exp ((Complex.I * (r : ℂ)) • H)) =
      NormedSpace.exp ((-(Complex.I * (r : ℂ))) • H) := by
  have hs : star (Complex.I * (r : ℂ)) = -(Complex.I * r) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, hs]

private lemma norm_drive_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω t : ℝ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
          heisenbergDipole H μ t)‖ ≤
      ‖F‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
  rw [map_smul, norm_smul]
  have h1 : ‖(-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))‖ = ‖F‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  obtain ⟨hX, hY⟩ := toEuclideanCLM_unitary_pair _ _ (star_expI H hH t)
    (exp_smul_neg_mul H (Complex.I * t)) (exp_smul_mul_neg H (Complex.I * t))
  have h2 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (heisenbergDipole H μ t)‖ =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) μ‖ := by
    unfold heisenbergDipole
    rw [map_mul, map_mul, CStarRing.norm_mul_mem_unitary _ hY, CStarRing.norm_mem_unitary_mul _ hX]
  rw [h1, h2]

set_option backward.isDefEq.respectTransparency false in
private lemma dysonRemainder_bounds (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (dysonRemainder H μ F ω U T) ≤
        Real.exp (‖F‖ * matrixOpNorm μ * T) - 1 - ‖F‖ * matrixOpNorm μ * T ∧
      matrixOpNorm (dysonRemainder H μ F ω U T) ≤
        (‖F‖ * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (‖F‖ * matrixOpNorm μ * T) := by
  have hW : ∀ t ∈ Set.Icc 0 T, HasDerivAt
      (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
            heisenbergDipole H μ t) *
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U t)) t := fun t ht =>
    HasDerivAt.congr_deriv
      (toEuclideanCLM_hasDerivAt _ _ t (interactionPropagator_hasDerivAt H μ F ω U t (hU t ht)))
      (map_mul _ _ _)
  have hK : ∀ t ∈ Set.Icc 0 T, HasDerivAt
      (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (firstOrderDysonOperator H μ F ω s))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
            heisenbergDipole H μ t)) t := fun t _ =>
    toEuclideanCLM_hasDerivAt _ _ t (firstOrderDysonOperator_hasDerivAt H μ F ω t)
  have hW0 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • H) * U 0) = 1 := by
    simp [hU0, NormedSpace.exp_zero]
  have hK0 : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (firstOrderDysonOperator H μ F ω 0) = 0 := by
    have : firstOrderDysonOperator H μ F ω 0 = 0 := by
      ext i j; simp [firstOrderDysonOperator]
    rw [this, map_zero]
  have h := norm_dysonRemainder_le_of_hasDerivAt
    (fun t : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
        heisenbergDipole H μ t))
    (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s))
    (fun s : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (firstOrderDysonOperator H μ F ω s))
    (mul_nonneg (norm_nonneg F) (norm_nonneg _)) hT
    ContinuousLinearMap.norm_id_le hW0 hK0 hW hK (fun t _ => norm_drive_le H μ hH F ω t)
  simpa only [matrixOpNorm, dysonRemainder, map_sub, map_one] using h

/-- **First-order Dyson expansion of the interaction-picture propagator, with a
Grönwall remainder bound.** Let `H` be Hermitian and let `U` solve the Schrödinger equation
`U' = -i (H + F e^{-iωt} μ) U` on `[0, T]` with `U(0) = 1`. Then
`‖e^{iTH} U(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT` with `a = |F| ‖μ‖`, where `K` is the first-order
Dyson operator of SP-13.19 and `‖·‖` is the operator norm on `ℂⁿ`. -/
theorem dysonRemainder_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (dysonRemainder H μ F ω U T) ≤
      Real.exp (‖F‖ * matrixOpNorm μ * T) - 1 - ‖F‖ * matrixOpNorm μ * T :=
  (dysonRemainder_bounds H μ hH F ω U hU0 hT hU).1

/-- **The Dyson remainder is second order in the drive.** Under the hypotheses of
`dysonRemainder_le`, `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ (|F| ‖μ‖ T)² e^{|F| ‖μ‖ T} / 2`, so
`U_I(T) = 1 + K(T) + O(|F|²)` uniformly for `T` in bounded intervals. -/
theorem dysonRemainder_le_sq (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (dysonRemainder H μ F ω U T) ≤
      (‖F‖ * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (‖F‖ * matrixOpNorm μ * T) :=
  (dysonRemainder_bounds H μ hH F ω U hU0 hT hU).2

end Coelestis.Spectroscopy
