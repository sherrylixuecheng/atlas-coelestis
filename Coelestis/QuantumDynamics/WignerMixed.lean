import Coelestis.QuantumDynamics.WignerJoint

/-!
# Wigner functions of mixed states (QD-13)

Theory. A finite ensemble with weights `wᵢ` and Schwartz states `ψᵢ` has the density operator
`ρ = ∑ᵢ wᵢ |ψᵢ⟩⟨ψᵢ|` with kernel `ρ(a, b) = ∑ᵢ wᵢ ψᵢ(a) conj ψᵢ(b)`. Its Wigner function is
`W_ρ(x,p) = (2πħ)⁻¹ ∫ ρ(x - y/2, x + y/2) e^{ipy/ħ} dy`. It is the weighted sum of the
pure-state Wigner functions, is real, has the marginals `ρ(x, x)` and `∑ᵢ wᵢ |ψ̃ᵢ(p)|²`, gives
`Tr(ρ Ŵ(f))` as the phase-space average of any polynomial symbol `f`, and obeys the Moyal
equation when every component evolves under the same Hamiltonian.

Version (one degree of freedom). A finite index type `ι`, real weights `w : ι → ℝ`, states
`ψ : ι → 𝓢(ℝ, ℂ)`. The linear identities hold for any real weights; convexity (`wᵢ ≥ 0`,
`∑ wᵢ = 1`) and normalised components are assumed only where used (positivity and normalisation
of the position density). `Tr(ρ Ŵ(f))` is written as `∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩`. For the evolution the
weights are time independent and each component satisfies the hypotheses of
`moyal_evolution_wigner` with the same `Ĥ = p̂²/2m + V(x̂)`, `V` a real polynomial.

Results.
* `wignerMixed_eq_sum`: `W_ρ = ∑ᵢ wᵢ W_{ψᵢ}`; `wignerMixed_conj`: `W_ρ` is real.
* `integral_wignerMixed_momentum`, `densityKernel_diag`: `∫ W_ρ dp = ∑ᵢ wᵢ |ψᵢ(x)|² = ρ(x, x)`.
* `integral_wignerMixed_position`: `∫ W_ρ dx = ∑ᵢ wᵢ (2πħ)⁻¹ |𝓕ψᵢ(p/2πħ)|²`.
* `integral_integral_wignerMixed`, `integral_wignerMixed_momentum_nonneg`: normalisation and
  positivity of the position density of a convex mixture of normalised states.
* `integral_prod_symbol_mul_wignerMixed`, `integral_symbol_mul_wignerMixed`: `f · W_ρ ∈ L¹(ℝ²)`
  and `∫_{ℝ²} f W_ρ = ∫ (∫ f W_ρ dp) dx = ∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩`.
* `moyal_evolution_wignerMixed`: `∂ₜW_ρ = -(p/m) ∂ₓW_ρ + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW_ρ`.

Proof sketch. The kernel at `(x - y/2, x + y/2)` is `∑ᵢ wᵢ conj ψᵢ(x + y/2) ψᵢ(x - y/2)`, and each
term times the phase is integrable, so the integral splits. The marginals, the Weyl
correspondence (with the joint integrability of `WignerJoint`) and the evolution then follow
from the pure-state results by linearity. For the evolution, `∂ₓ` and `∂ₚᵏ` commute with the
finite sum because each `W_{ψᵢ}` is differentiable in `x` and smooth in `p` (it is a rescaled
inverse Fourier transform of a Schwartz function).

Not covered: density operators that are not finite mixtures of Schwartz states (general trace-class
`ρ`), time-dependent weights, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate Filter Topology Finset Polynomial

variable {ι : Type*} [Fintype ι]

/-- Kernel `ρ(a, b) = ∑ᵢ wᵢ ψᵢ(a) conj ψᵢ(b)` of the density operator `ρ = ∑ᵢ wᵢ |ψᵢ⟩⟨ψᵢ|`. -/
noncomputable def densityKernel (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (a b : ℝ) : ℂ :=
  ∑ i, (w i : ℂ) * (ψ i a * conj (ψ i b))

/-- Wigner function of the density operator with kernel `ρ`:
`W_ρ(x,p) = (2πħ)⁻¹ ∫ ρ(x - y/2, x + y/2) e^{ipy/ħ} dy`. -/
noncomputable def wignerMixed (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, densityKernel w ψ (x - y / 2) (x + y / 2) *
      Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)

private lemma integrable_corr_phase (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    Integrable (fun y : ℝ => wignerCorr ψ x y * Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) := by
  refine ((wignerCorrS ψ x).integrable (μ := volume)).norm.mono' ?_
    (Eventually.of_forall fun y => ?_)
  · have hψ := ψ.continuous
    refine Continuous.aestronglyMeasurable ?_
    unfold wignerCorr
    fun_prop
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, wignerCorrS_apply]

/-- **The Wigner function of a mixture is the weighted sum of the pure-state Wigner functions.** -/
theorem wignerMixed_eq_sum (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wignerMixed ħ w ψ x p = ∑ i, (w i : ℂ) * wigner ħ (ψ i) x p := by
  have hPt : ∀ y : ℝ, densityKernel w ψ (x - y / 2) (x + y / 2) *
      Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I) =
      ∑ i, (w i : ℂ) * (wignerCorr (ψ i) x y * Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) := by
    intro y
    rw [densityKernel, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [wignerCorr]
    ring
  rw [wignerMixed, integral_congr_ae (Eventually.of_forall hPt),
    integral_finsetSum _ fun i _ => (integrable_corr_phase ħ (ψ i) x p).const_mul _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, wigner]
  ring

/-- The Wigner function of a mixture is real. -/
theorem wignerMixed_conj (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    conj (wignerMixed ħ w ψ x p) = wignerMixed ħ w ψ x p := by
  rw [wignerMixed_eq_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, wigner_conj]

/-- **Position marginal of a mixture.** `∫ W_ρ(x,p) dp = ρ(x, x) = ∑ᵢ wᵢ |ψᵢ(x)|²`. -/
theorem integral_wignerMixed_momentum (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (x : ℝ) :
    ∫ p, wignerMixed ħ w ψ x p = ((∑ i, w i * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [wignerMixed_eq_sum]
  rw [integral_finsetSum _ fun i _ => (integrable_wigner_momentum ħ hħ.ne' (ψ i) x).const_mul _]
  simp_rw [integral_const_mul, integral_wigner_momentum ħ hħ]
  push_cast
  rfl

/-- The position marginal is the diagonal of the density kernel. -/
theorem densityKernel_diag (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    densityKernel w ψ x x = ((∑ i, w i * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) := by
  rw [densityKernel]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj']

/-- **Momentum marginal of a mixture.** `∫ W_ρ(x,p) dx = ∑ᵢ wᵢ |ψ̃ᵢ(p)|²`. -/
theorem integral_wignerMixed_position (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wignerMixed ħ w ψ x p =
      ((∑ i, w i * ((2 * Real.pi * ħ)⁻¹ *
        ‖𝓕 (ψ i : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2) : ℝ) : ℂ) := by
  simp_rw [wignerMixed_eq_sum]
  rw [integral_finsetSum _ fun i _ => (integrable_wigner_position ħ (ψ i) p).const_mul _]
  simp_rw [integral_const_mul, integral_wigner_position ħ]
  push_cast
  rfl

/-- **Normalisation.** For a convex mixture (`∑ wᵢ = 1`) of normalised states, the position
density integrates to `1`. -/
theorem integral_integral_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (hSum : ∑ i, w i = 1) (hNorm : ∀ i, ∫ x, ‖ψ i x‖ ^ 2 = 1) :
    ∫ x, ∫ p, wignerMixed ħ w ψ x p = 1 := by
  have hInt : ∀ i, Integrable (fun x => ‖ψ i x‖ ^ 2) := by
    intro i
    have h := ((pairing (ContinuousLinearMap.mul ℂ ℂ)
      (postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (ψ i)) (ψ i)).integrable
      (μ := volume)).norm
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [pairing_apply_apply, sq]
  simp_rw [integral_wignerMixed_momentum ħ hħ]
  rw [integral_complex_ofReal, integral_finsetSum _ fun i _ => (hInt i).const_mul _]
  simp_rw [integral_const_mul, hNorm, mul_one, hSum]
  simp

/-- For nonnegative weights the position density of a mixture is nonnegative. -/
theorem integral_wignerMixed_momentum_nonneg (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (hPos : ∀ i, 0 ≤ w i) (ψ : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ (∫ p, wignerMixed ħ w ψ x p).re ∧ (∫ p, wignerMixed ħ w ψ x p).im = 0 := by
  rw [integral_wignerMixed_momentum ħ hħ, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (hPos i) (by positivity), rfl⟩

/-- **Weyl correspondence for mixed states.** For every polynomial symbol `f`, `f · W_ρ` is
integrable on `ℝ²` and `∫_{ℝ²} f W_ρ = ∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩ = Tr(ρ Ŵ(f))`. -/
theorem integral_prod_symbol_mul_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (ψ : ι → 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ =>
        MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2) ∧
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2 =
      ∑ i, (w i : ℂ) * ∫ x, conj (ψ i x) * ccrWeylQuant posOpS (momOpS ħ) f (ψ i) x := by
  have hEq : (fun z : ℝ × ℝ =>
      MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2) =
      fun z => ∑ i, (w i : ℂ) *
        (MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ (ψ i) z.1 z.2) := by
    funext z
    rw [wignerMixed_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hI : ∀ i ∈ (univ : Finset ι), Integrable (fun z : ℝ × ℝ => (w i : ℂ) *
      (MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ (ψ i) z.1 z.2)) :=
    fun i _ => (integrable_symbol_mul_wigner ħ hħ (ψ i) f).const_mul _
  rw [hEq]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_prod_symbol_mul_wigner ħ hħ]

/-- The same average as an iterated integral (`x` outside), by Fubini. -/
theorem integral_symbol_mul_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (ψ : ι → 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wignerMixed ħ w ψ x p =
      ∑ i, (w i : ℂ) * ∫ x, conj (ψ i x) * ccrWeylQuant posOpS (momOpS ħ) f (ψ i) x := by
  obtain ⟨hI, hJ⟩ := integral_prod_symbol_mul_wignerMixed ħ hħ w ψ f
  rw [← hJ]
  exact (integral_prod _ hI).symm

/-! ### Moyal evolution of mixtures -/

private lemma contDiff_wigner_momentum (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun p => wigner ħ ψ x p) := by
  simp_rw [wigner_eq_fourierInv]
  exact contDiff_const.mul ((((𝓕⁻ (wignerCorrS ψ x)).smooth ⊤).of_le
    (by exact_mod_cast le_top)).comp (contDiff_id.div_const _))

omit [Fintype ι] in
private lemma iteratedDeriv_sum_const_mul (s : Finset ι) (c : ι → ℂ) (f : ι → ℝ → ℂ) (k : ℕ)
    (hf : ∀ i, ContDiff ℝ k (f i)) (p : ℝ) :
    iteratedDeriv k (fun q => ∑ i ∈ s, c i * f i q) p = ∑ i ∈ s, c i * iteratedDeriv k (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hf a).contDiffAt)
      (ContDiff.sum (fun i _ => contDiff_const.mul (hf i))).contDiffAt,
      iteratedDeriv_const_mul _ (hf a).contDiffAt, ih]

/-- **Moyal evolution of a mixed state.** If every component `t ↦ ψᵢ t` of the ensemble is
Schwartz-differentiable at `t` and solves `iħ ∂ₜψᵢ = Ĥ ψᵢ` for the same `Ĥ = p̂²/2m + V(x̂)`, with
time-independent weights, then `W_ρ` obeys the Moyal equation
`∂ₜW_ρ = -(p/m) ∂ₓW_ρ + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW_ρ`. -/
theorem moyal_evolution_wignerMixed (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (w : ι → ℝ) (ψ ψ' : ι → ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : ∀ i, Tendsto (fun s => (s - t)⁻¹ • (ψ i s - ψ i t)) (𝓝[≠] t) (𝓝 (ψ' i t)))
    (hSchr : ∀ i, (Complex.I * ħ) • ψ' i t = schrodingerHam ħ m V (ψ i t)) (x p : ℝ) :
    HasDerivAt (fun s => wignerMixed ħ w (fun i => ψ i s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wignerMixed ħ w (fun i => ψ i t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wignerMixed ħ w (fun i => ψ i t) x p') p) t := by
  simp_rw [wignerMixed_eq_sum]
  have hEach : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun s => (w i : ℂ) * wigner ħ (ψ i s) x p)
      ((w i : ℂ) * (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ i t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ (ψ i t) x p') p)) t :=
    fun i _ => (moyal_evolution_wigner ħ m hħ hm V (ψ i) (ψ' i) t (hDeriv i) (hSchr i) x p).const_mul _
  refine (HasDerivAt.fun_sum hEach).congr_deriv ?_
  have hDx : deriv (fun x' => ∑ i, (w i : ℂ) * wigner ħ (ψ i t) x' p) x =
      ∑ i, (w i : ℂ) * deriv (fun x' => wigner ħ (ψ i t) x' p) x := by
    have h : HasDerivAt (fun x' => ∑ i, (w i : ℂ) * wigner ħ (ψ i t) x' p)
        (∑ i, (w i : ℂ) * deriv (fun x' => wigner ħ (ψ i t) x' p) x) x :=
      HasDerivAt.fun_sum fun i _ =>
        ((hasDerivAt_wigner_position ħ (ψ i t) x p).differentiableAt.hasDerivAt).const_mul _
    exact h.deriv
  rw [hDx]
  simp_rw [iteratedDeriv_sum_const_mul univ (fun i => (w i : ℂ))
    (fun i p' => wigner ħ (ψ i t) x p') _ (fun i => contDiff_wigner_momentum ħ (ψ i t) x _)]
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

end Coelestis.QuantumDynamics
