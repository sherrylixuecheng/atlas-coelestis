import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# RT-17 · Flux–side and flux–flux correlation functions (finite-dimensional quantum version)

Theory: the structural identity behind the Miller–Schwartz–Tromp flux–flux correlation
formulation of quantum rate constants. For a Hamiltonian `H` and a dividing-surface operator `h`
(the side or step operator), the flux operator is `F = i[H, h]`. With the Boltzmann operator
`e^{-βH}` and Heisenberg evolution `A(t) = e^{iHt} A e^{-iHt}` (units with `ħ = 1`), the
flux–side correlation function is `C_fs(t) = tr(e^{-βH} F h(t))` and the flux–flux correlation
function is `C_ff(t) = tr(e^{-βH} F F(t))`.

Setting: a finite index type `n`, complex `n × n` matrices, real inverse temperature `β` and real
time `t`. The matrix exponential is `NormedSpace.exp`; the operator norm on matrices is used only
to differentiate it. The trace is unnormalized (no division by the partition function).

Version: the unsymmetrized Boltzmann-weighted traces above. The Boltzmann-symmetrized and
complex-time forms are separate versions and are not stated here.

Results:
* `heisenbergOp_hasDerivAt`: `d/dt A(t) = (i[H, A])(t)` (Heisenberg equation of motion).
* `fluxSideCorr_hasDerivAt`: `d/dt C_fs(t) = C_ff(t)` for every real `t`.
* `fluxSideCorr_sub_eq_integral`: `C_fs(t) - C_fs(0) = ∫₀ᵗ C_ff(s) ds`.
* `fluxSideCorr_zero`, `fluxFluxCorr_zero`: zero-time values `tr(e^{-βH} F h)` and
  `tr(e^{-βH} F F)`.
* `trace_boltzmannOp_mul_fluxOp`: the equilibrium average flux vanishes, `tr(e^{-βH} F) = 0`.
* `fluxOp_isHermitian`: for Hermitian `H` and `h`, the flux operator is Hermitian.

Assumptions: Hermiticity of `H` and `h` is an explicit hypothesis of `fluxOp_isHermitian`, the
only result that uses it. The time-derivative, integral, zero-time and stationarity identities
hold for arbitrary complex matrices `H` and `h` and carry no further hypotheses; in particular
they do not need `h` to be a projector (`h * h = h`), so that physical requirement is not a
hypothesis of any theorem here.

Proof sketch: differentiate `e^{t•(iH)} A e^{t•(-iH)}` with the product rule and
`hasDerivAt_exp_smul_const`, compose with the trace as a continuous real-linear map, and
integrate with the fundamental theorem of calculus. Stationarity uses that `e^{-βH}` commutes
with `H` and cyclicity of the trace.

Not covered: the statement that the long-time plateau value of `C_fs(t)` (or `∫₀^∞ C_ff`),
divided by the reactant partition function, equals the thermal rate constant. That requires
scattering (continuous-spectrum) dynamics, a reactant partition function and the long-time limit,
none of which are present in this finite-dimensional setting; in finite dimension `C_ff` is
almost periodic and has no plateau. Also not covered: Boltzmann-symmetrized or complex-time
correlation functions, real-valuedness of the symmetrized forms, the classical limit, and
transition-state-theory limits at `t → 0⁺`. The source paper was not checked for this draft.

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open NormedSpace
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Heisenberg-picture operator `A(t) = e^{iHt} A e^{-iHt}` (units with `ħ = 1`). -/
noncomputable def heisenbergOp (H A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  exp (t • (Complex.I • H)) * A * exp (t • -(Complex.I • H))

/-- Flux operator `F = i[H, h]` of the dividing-surface operator `h`. -/
noncomputable def fluxOp (H h : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (H * h - h * H)

/-- Unnormalized Boltzmann operator `e^{-βH}`. -/
noncomputable def boltzmannOp (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  exp ((-β) • H)

/-- Flux–side correlation function `C_fs(t) = tr(e^{-βH} F h(t))`. -/
noncomputable def fluxSideCorr (β : ℝ) (H h : Matrix n n ℂ) (t : ℝ) : ℂ :=
  (boltzmannOp β H * fluxOp H h * heisenbergOp H h t).trace

/-- Flux–flux correlation function `C_ff(t) = tr(e^{-βH} F F(t))`. -/
noncomputable def fluxFluxCorr (β : ℝ) (H h : Matrix n n ℂ) (t : ℝ) : ℂ :=
  (boltzmannOp β H * fluxOp H h * heisenbergOp H (fluxOp H h) t).trace

/-- At time zero the Heisenberg operator is the operator itself. -/
theorem heisenbergOp_zero (H A : Matrix n n ℂ) : heisenbergOp H A 0 = A := by
  simp [heisenbergOp, exp_zero]

private theorem fluxOp_eq_mul_sub (H A : Matrix n n ℂ) :
    fluxOp H A = (Complex.I • H) * A - A * (Complex.I • H) := by
  rw [fluxOp, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- Heisenberg equation of motion: `d/dt A(t) = (i[H, A])(t)`. -/
theorem heisenbergOp_hasDerivAt (H A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (heisenbergOp H A) (heisenbergOp H (fluxOp H A) t) t := by
  have hU := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t
  have hV := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(Complex.I • H)) t
  have hProd := (hU.fun_mul (hasDerivAt_const t A)).fun_mul hV
  unfold heisenbergOp
  rw [fluxOp_eq_mul_sub]
  convert hProd using 1 <;> try rfl
  · simp only [smul_eq_mul, mul_assoc, mul_add, add_mul, mul_neg, neg_mul]
    noncomm_ring

private theorem trace_mul_heisenbergOp_hasDerivAt (M H A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (M * heisenbergOp H A s).trace)
      (M * heisenbergOp H (fluxOp H A) t).trace t := by
  let T : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r B => Matrix.trace_smul r B
      cont := continuous_id.matrix_trace }
  have hM := (hasDerivAt_const t M).fun_mul (heisenbergOp_hasDerivAt H A t)
  have hT := T.hasFDerivAt.comp_hasDerivAt t hM
  convert hT using 1 <;> simp [T, Function.comp_def] <;> rfl

/-- Flux–side derivative identity: `d/dt C_fs(t) = C_ff(t)`. -/
theorem fluxSideCorr_hasDerivAt (β : ℝ) (H h : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fluxSideCorr β H h) (fluxFluxCorr β H h t) t :=
  trace_mul_heisenbergOp_hasDerivAt (boltzmannOp β H * fluxOp H h) H h t

private theorem fluxFluxCorr_continuous (β : ℝ) (H h : Matrix n n ℂ) :
    Continuous (fluxFluxCorr β H h) :=
  continuous_iff_continuousAt.2 fun t =>
    (trace_mul_heisenbergOp_hasDerivAt (boltzmannOp β H * fluxOp H h) H (fluxOp H h)
      t).continuousAt

/-- Integrated form: `C_fs(t) - C_fs(0) = ∫₀ᵗ C_ff(s) ds`. -/
theorem fluxSideCorr_sub_eq_integral (β : ℝ) (H h : Matrix n n ℂ) (t : ℝ) :
    fluxSideCorr β H h t - fluxSideCorr β H h 0 =
      ∫ s in (0 : ℝ)..t, fluxFluxCorr β H h s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => fluxSideCorr_hasDerivAt β H h s)
    ((fluxFluxCorr_continuous β H h).intervalIntegrable 0 t)]

/-- Zero-time flux–side value `C_fs(0) = tr(e^{-βH} F h)`. -/
theorem fluxSideCorr_zero (β : ℝ) (H h : Matrix n n ℂ) :
    fluxSideCorr β H h 0 = (boltzmannOp β H * fluxOp H h * h).trace := by
  unfold fluxSideCorr
  rw [heisenbergOp_zero]

/-- Zero-time flux–flux value `C_ff(0) = tr(e^{-βH} F F)`. -/
theorem fluxFluxCorr_zero (β : ℝ) (H h : Matrix n n ℂ) :
    fluxFluxCorr β H h 0 = (boltzmannOp β H * fluxOp H h * fluxOp H h).trace := by
  unfold fluxFluxCorr
  rw [heisenbergOp_zero]

/-- The equilibrium average of the flux vanishes: `tr(e^{-βH} F) = 0`. -/
theorem trace_boltzmannOp_mul_fluxOp (β : ℝ) (H h : Matrix n n ℂ) :
    (boltzmannOp β H * fluxOp H h).trace = 0 := by
  have hComm : Commute (boltzmannOp β H) H :=
    ((Commute.refl H).smul_left (-β)).exp_left
  unfold fluxOp
  rw [mul_smul_comm, Matrix.trace_smul, mul_sub, Matrix.trace_sub,
    ← mul_assoc (boltzmannOp β H) H h, hComm.eq, mul_assoc H (boltzmannOp β H) h,
    Matrix.trace_mul_comm H (boltzmannOp β H * h), mul_assoc (boltzmannOp β H) h H,
    sub_self, smul_zero]

/-- For Hermitian `H` and `h`, the flux operator `i[H, h]` is Hermitian. -/
theorem fluxOp_isHermitian {H h : Matrix n n ℂ} (hHerm : H.IsHermitian)
    (hSideHerm : h.IsHermitian) : (fluxOp H h).IsHermitian := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  unfold fluxOp Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hHerm.eq, hSideHerm.eq, hI, neg_smul, ← smul_neg, neg_sub]

end Coelestis.RateTheory
