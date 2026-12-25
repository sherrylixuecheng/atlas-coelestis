import Coelestis.QuantumDynamics.WeylMoyalPolynomial
import Coelestis.QuantumDynamics.WignerSchwartz
import Coelestis.QuantumDynamics.WignerWeyl
import Coelestis.QuantumDynamics.WignerGaussian
import Coelestis.QuantumDynamics.WignerJoint
import Coelestis.QuantumDynamics.WignerMixed
import Coelestis.QuantumDynamics.WignerGaussianPath
import Coelestis.QuantumDynamics.WignerGaussianDynamics
import Coelestis.QuantumDynamics.WignerFirstExcited
import Coelestis.QuantumDynamics.WignerGaussianFamily
import Coelestis.QuantumDynamics.WignerSqueezed
import Coelestis.QuantumDynamics.WignerHermite
import Coelestis.QuantumDynamics.FreeSchrodingerFlow
import Coelestis.QuantumDynamics.WignerHermiteComplete

/-!
# Wigner function and Moyal bracket (QD-13), assembly

This module collects the parts of QD-13.

* `Coelestis.QuantumDynamics.WeylMoyalPolynomial`: the algebraic Weyl correspondence for polynomial
  symbols in one degree of freedom: `Ŵ(f ⋆ g) = Ŵ(f) Ŵ(g)`, injectivity, the Moyal bracket as the
  symbol of the commutator over `iħ`, its expansion as the Poisson bracket plus `ħ²` corrections,
  and the Moyal evolution of the symbol of a von Neumann path.
* `Coelestis.QuantumDynamics.WignerSchwartz`: Wigner functions of Schwartz states: reality,
  integrability in each variable, both marginals, and phase-space expectation values of
  position polynomials and momentum powers.
* `Coelestis.QuantumDynamics.WignerWeyl`: the Weyl correspondence `∫ (∫ f W dp) dx = ⟨ψ, Ŵ(f) ψ⟩`
  for every polynomial symbol (with `Ŵ` McCoy's ordering of `x̂` and `p̂ = -iħ d/dx` on
  `𝓢(ℝ, ℂ)`, the CCR-generic form of `weylQuant`), momentum polynomials, and the Moyal evolution
  `∂ₜW = {H, W}_M` of the Wigner function along a Schwartz-differentiable solution of the
  Schrödinger equation with `H = p²/2m + V(x)`, `V` a real polynomial. The bracket is written as
  its explicit odd-derivative series `-(p/m) ∂ₓW + ∑ⱼ V⁽²ʲ⁺¹⁾/(2j+1)! (-ħ²/4)ʲ ∂ₚ^(2j+1) W`; it is
  not linked by a theorem to the polynomial `moyalBracket`, since `W` is not a polynomial.
* `Coelestis.QuantumDynamics.WignerJoint`: `f · W` is integrable on `ℝ²` for every polynomial
  symbol, so `∫_{ℝ²} f W` equals both iterated integrals and `⟨ψ, Ŵ(f) ψ⟩`.
* `Coelestis.QuantumDynamics.WignerMixed`: Wigner functions of finite mixtures
  `ρ = ∑ᵢ wᵢ |ψᵢ⟩⟨ψᵢ|`, defined from the density kernel: weighted sum, reality, marginals,
  normalisation, `∫_{ℝ²} f W_ρ = Tr(ρ Ŵ(f))` and the Moyal evolution of `W_ρ`.
* `Coelestis.QuantumDynamics.WignerGaussian`: the Gaussian `e^{-x²/2}` in `𝓢(ℝ, ℂ)`, the
  harmonic-oscillator ground state, stationary paths `e^{-iEt/ħ} φ` as solutions of the
  Schrödinger equation (a nonzero instance of the Moyal evolution theorem), vanishing of the
  Moyal bracket at stationary Wigner functions, and `W = e^{-x²-p²}/√π` for the ground state.
* `Coelestis.QuantumDynamics.WignerGaussianPath`: Gaussian paths `λ(t) e^{-α(t)x² + w(t)x}`
  (`Re α > 0`) are differentiable in the Schwartz topology.
* `Coelestis.QuantumDynamics.WignerGaussianDynamics`: the oscillator coherent state and the free
  Gaussian packet as Schwartz-differentiable solutions of the Schrödinger equation, their Wigner
  functions in closed form (rigid rotation in phase space; free transport `W_t(x,p) = W_0(x - pt, p)`),
  the Moyal equation reducing to Liouville flow on both, and the first excited oscillator state with
  `W(0,0) < 0`.

* `Coelestis.QuantumDynamics.WignerFirstExcited`: the normalised first excited oscillator state and
  its Wigner function `π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}` (the `n = 1` Laguerre formula).
* `Coelestis.QuantumDynamics.WignerGaussianFamily`: the Wigner function of every Gaussian
  `λ e^{-αx² + wx}` in closed form, and oscillator coherent states with arbitrary centre as
  Schwartz-differentiable Schrödinger solutions transported by the classical flow.
* `Coelestis.QuantumDynamics.WignerSqueezed`: squeezed oscillator states of any width, the Riccati
  equation of the width, their Wigner functions in closed form and classical transport.
* `Coelestis.QuantumDynamics.WignerHermite`: Hermite functions as Schwartz functions, oscillator
  eigenstates with eigenvalue `n + 1/2`, orthonormality, and `W_n(0,0) = (-1)ⁿ/π`.
* `Coelestis.QuantumDynamics.WignerHermiteComplete`: the Hermite functions coincide with Physlib's
  oscillator eigenfunctions (characteristic length `1`) and form a Hilbert basis of `L²(ℝ)`
  (completeness imported from QA-19).
* `Coelestis.QuantumDynamics.FreeSchrodingerFlow`: the free Schrödinger propagator
  `U_t = 𝓕⁻¹ e^{-2π²iħtξ²/m} 𝓕` as a continuous linear map on `𝓢(ℝ, ℂ)`, differentiable in the
  Schwartz topology with `iħ ∂ₜ U_t ψ = p̂²/2m U_t ψ` for every Schwartz `ψ`, and the Moyal
  evolution of its Wigner function.

The assembly adds `wigner_hamiltonian_expectation`: for `H = p²/2m + V(x)` the energy
expectation is the phase-space average of `H` against the Wigner function (iterated integrals),
`wignerMixed_hamiltonian_expectation`: for a finite mixture, `H · W_ρ` is integrable on `ℝ²`
and `∫_{ℝ²} H W_ρ = Tr(ρ Ĥ)`, `moyal_evolution_nonstationary_witness`: a Schwartz-differentiable
solution of the Schrödinger equation whose Wigner function moves and obeys the Moyal (here
Liouville) equation, and `wigner_negative_witness`: an oscillator eigenstate whose Wigner function
is negative somewhere. It also restates the headline results of the newer modules:
`moyal_evolution_free_schwartz` (every Schwartz initial datum, free Hamiltonian),
`hermite_eigenbasis_wigner`, `wigner_gaussian_state_closed_form`,
`coherent_state_classical_transport`, `squeezed_width_riccati`,
`squeezed_state_classical_transport`, `wigner_first_excited_laguerre` and
`hermite_functions_complete`.

Every other numbered proposition of QD-13 is re-exposed here by a wrapper named `wm_<component>`
(or a short conjunction where the proposition bundles several component lemmas), with the
component's hypotheses unchanged, so that the catalogue entry can point at this single module.

Not covered: density operators beyond finite mixtures of Schwartz states, non-polynomial symbols
and potentials, existence of Schrödinger solutions for general initial data
when `V ≠ 0` (the path and its Schwartz-topology derivative are then hypotheses; stationary states,
coherent and squeezed states are the constructed examples; for `V = 0` every Schwartz initial
datum has a constructed solution), closed-form
Wigner functions `W_n` for `n ≥ 2`,
and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Finset
open scoped Topology FourierTransform

/-- **Energy from the Wigner function.** For `H = p²/2m + V(x)` with `V` a polynomial,
`⟨ψ, p̂² ψ⟩ / 2m + ⟨ψ, V(x̂) ψ⟩ = (2m)⁻¹ ∫ p² (∫ W dx) dp + ∫ (∫ V(x) W dp) dx`. -/
theorem wigner_hamiltonian_expectation (ħ : ℝ) (hħ : 0 < ħ) (m : ℝ) (V : Polynomial ℂ)
    (ψ : 𝓢(ℝ, ℂ)) :
    ((2 * m : ℝ) : ℂ)⁻¹ * (∫ p : ℝ, (p : ℂ) ^ 2 * ∫ x, wigner ħ ψ x p) +
        (∫ x : ℝ, ∫ p, V.eval (x : ℂ) * wigner ħ ψ x p) =
      ((2 * m : ℝ) : ℂ)⁻¹ * (∫ x, conj (ψ x) * (momOpS ħ ^ 2) ψ x) +
        ∫ x, conj (ψ x) * (V.eval (x : ℂ) * ψ x) := by
  rw [integral_momentum_pow_mul_wigner ħ hħ ψ 2, integral_polynomial_position_mul_wigner ħ hħ ψ V]

private lemma eval_aeval_X0 (V : Polynomial ℂ) (x p : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (p : ℂ)] (Polynomial.aeval (MvPolynomial.X 0 : PhaseSym) V) =
      V.eval (x : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have h : (MvPolynomial.eval ![(x : ℂ), (p : ℂ)]).comp (algebraMap ℂ PhaseSym) = RingHom.id ℂ := by
    ext r; simp [MvPolynomial.algebraMap_eq]
  rw [h, Polynomial.eval₂_id]
  rfl

/-- **Energy of a mixed state from its Wigner function.** For a finite ensemble of Schwartz states
and `H = p²/2m + V(x)` with `V` a polynomial, `H · W_ρ` is integrable on `ℝ²` and
`∫_{ℝ²} H W_ρ = ∑ᵢ wᵢ (⟨ψᵢ, p̂² ψᵢ⟩/2m + ⟨ψᵢ, V(x̂) ψᵢ⟩) = Tr(ρ Ĥ)`. -/
theorem wignerMixed_hamiltonian_expectation {ι : Type*} [Fintype ι] (ħ : ℝ) (hħ : 0 < ħ)
    (m : ℝ) (V : Polynomial ℂ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℝ × ℝ =>
        (((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 + V.eval (z.1 : ℂ)) * wignerMixed ħ w ψ z.1 z.2) ∧
    ∫ z : ℝ × ℝ, (((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 + V.eval (z.1 : ℂ)) *
        wignerMixed ħ w ψ z.1 z.2 =
      ∑ i, (w i : ℂ) * (((2 * m : ℝ) : ℂ)⁻¹ * (∫ x, conj (ψ i x) * (momOpS ħ ^ 2) (ψ i) x) +
        ∫ x, conj (ψ i x) * (V.eval (x : ℂ) * ψ i x)) := by
  set fK : PhaseSym := MvPolynomial.C (((2 * m : ℝ) : ℂ)⁻¹) * MvPolynomial.X 1 ^ 2 with hfK
  set fV : PhaseSym := Polynomial.aeval (MvPolynomial.X 0 : PhaseSym) V with hfV
  have hEvK : ∀ x p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] fK = ((2 * m : ℝ) : ℂ)⁻¹ * (p : ℂ) ^ 2 := by
    intro x p; simp [hfK]
  have hEvV : ∀ x p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] fV = V.eval (x : ℂ) :=
    fun x p => eval_aeval_X0 V x p
  have hPure : ∀ i, Integrable (fun z : ℝ × ℝ => ((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 *
        wigner ħ (ψ i) z.1 z.2) ∧
      Integrable (fun z : ℝ × ℝ => V.eval (z.1 : ℂ) * wigner ħ (ψ i) z.1 z.2) := by
    intro i
    have hK := integrable_symbol_mul_wigner ħ hħ (ψ i) fK
    have hV := integrable_symbol_mul_wigner ħ hħ (ψ i) fV
    simp only [hEvK, hEvV] at hK hV
    exact ⟨hK, hV⟩
  have hEq : (fun z : ℝ × ℝ => (((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 + V.eval (z.1 : ℂ)) *
      wignerMixed ħ w ψ z.1 z.2) = fun z => ∑ i, (w i : ℂ) *
        (((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 * wigner ħ (ψ i) z.1 z.2 +
          V.eval (z.1 : ℂ) * wigner ħ (ψ i) z.1 z.2) := by
    funext z
    rw [wignerMixed_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hI : ∀ i ∈ (univ : Finset ι), Integrable (fun z : ℝ × ℝ => (w i : ℂ) *
      (((2 * m : ℝ) : ℂ)⁻¹ * (z.2 : ℂ) ^ 2 * wigner ħ (ψ i) z.1 z.2 +
        V.eval (z.1 : ℂ) * wigner ħ (ψ i) z.1 z.2)) :=
    fun i _ => ((hPure i).1.add (hPure i).2).const_mul _
  rw [hEq]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (hPure i).1 (hPure i).2, Measure.volume_eq_prod,
    integral_prod_symm _ (hPure i).1, integral_prod _ (hPure i).2,
    ← wigner_hamiltonian_expectation ħ hħ m V (ψ i)]
  congr 2
  rw [← integral_const_mul]
  congr 1; funext p
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext x
  ring

/-- **A non-stationary instance of the Moyal evolution equation.** For every `a ≠ 0` the
oscillator coherent state (`ħ = m = 1`, `V = x²/2`) is a path of Schwartz states, differentiable in
the Schwartz topology and solving the Schrödinger equation at every time, whose Wigner function
obeys `∂ₜW = -p ∂ₓW + x ∂ₚW` and has nonzero time derivative at some phase-space point. -/
theorem moyal_evolution_nonstationary_witness (a : ℝ) (ha : a ≠ 0) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ),
      (∀ t, ∃ ψ' : 𝓢(ℝ, ℂ),
        Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
        (Complex.I * ((1 : ℝ) : ℂ)) • ψ' =
          schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) (ψ t)) ∧
      (∀ t x p : ℝ, HasDerivAt (fun s => wigner 1 (ψ s) x p)
        (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x +
          (x : ℂ) * deriv (fun p' => wigner 1 (ψ t) x p') p) t) ∧
      ∃ x p : ℝ, deriv (fun s => wigner 1 (ψ s) x p) 0 ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_coherent_path a
  exact ⟨ψ, coherent_solves_schrodinger a ψ hψ, wigner_coherent_moyal a ψ hψ, _, _,
    (wigner_coherent_not_stationary a ha ψ hψ 0).2⟩

/-- **Wigner functions take negative values.** The first excited oscillator state
`φ(x) = x e^{-x²/2}` (`ħ = m = 1`, `V = x²/2`) is a nonzero eigenfunction of `Ĥ` with eigenvalue
`3/2`, and its Wigner function is negative at the origin. -/
theorem wigner_negative_witness :
    ∃ φ : 𝓢(ℝ, ℂ), φ ≠ 0 ∧
      schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) φ = (3 / 2 : ℂ) • φ ∧
      (wigner 1 φ 0 0).re < 0 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_excited
  refine ⟨φ, fun h => ?_, schrodingerHam_excited φ hφ, (wigner_excited_origin_neg φ hφ).1⟩
  have h1 := congrArg (fun f : 𝓢(ℝ, ℂ) => f 1) h
  simp only [hφ, zero_apply, one_mul] at h1
  exact (Real.exp_pos _).ne' (by exact_mod_cast h1)

/-! ### Constructed solutions, Hermite functions and Moyal evolution of arbitrary free states -/

/-- **Moyal evolution of every Schwartz state under the free Hamiltonian.** For `ħ > 0`, `m ≠ 0`
and every `ψ₀ ∈ 𝓢(ℝ, ℂ)` there is a path `ψ` with `ψ 0 = ψ₀`, differentiable in the Schwartz
topology and solving `iħ ∂ₜψ = p̂²/2m ψ` at every time, whose Wigner function obeys
`∂ₜW = -(p/m) ∂ₓW`. -/
theorem moyal_evolution_free_schwartz (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (ψ₀ : 𝓢(ℝ, ℂ)) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ψ 0 = ψ₀ ∧
      (∀ t, ∃ ψ' : 𝓢(ℝ, ℂ),
        Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
        (Complex.I * ħ) • ψ' = schrodingerHam ħ m 0 (ψ t)) ∧
      ∀ t x p : ℝ, HasDerivAt (fun s => wigner ħ (ψ s) x p)
        (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x) t := by
  exact ⟨fun s => freeFlow ħ m s ψ₀, freeFlow_zero ħ m ψ₀,
    fun t => freeFlow_solves_schrodinger ħ m hm ψ₀ t,
    fun t x p => moyal_free_flow ħ m hħ hm ψ₀ t x p⟩

/-- **Hermite functions: oscillator eigenbasis and Wigner parity.** For every `n` the normalised
Hermite function `ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}` is a Schwartz function, an eigenstate
of `Ĥ = (p̂² + x̂²)/2` with eigenvalue `n + 1/2`, orthonormal to every `ψ_m`, and its Wigner function
takes the value `(-1)ⁿ/π` at the origin. -/
theorem hermite_eigenbasis_wigner (n : ℕ) :
    ∃ φ : 𝓢(ℝ, ℂ), (∀ x, φ x = hermiteFun n x) ∧
      schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) φ =
        ((n : ℂ) + 1 / 2) • φ ∧
      (∀ k : ℕ, ∫ x : ℝ, conj (hermiteFun k x) * φ x = if k = n then 1 else 0) ∧
      wigner 1 φ 0 0 = (((-1) ^ n / Real.pi : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_hermiteFun n
  refine ⟨φ, hφ, schrodingerHam_hermiteFun n φ hφ, fun k => ?_, wigner_hermiteFun_origin n φ hφ⟩
  simp_rw [hφ]
  exact integral_hermiteFun_mul k n

/-- **Wigner function of a Gaussian state.** For `φ(x) = λ e^{-αx² + wx}` with `Re α > 0`, the
Wigner function is the Gaussian `|λ|²/(2πħ) √(2π/Re α) exp(-2 Re α x² + 2 Re w x -
(p/ħ + 2 Im α x - Im w)²/(2 Re α))`. -/
theorem wigner_gaussian_state_closed_form (ħ : ℝ) (lam α w : ℂ) (hα : 0 < α.re)
    (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = lam * Complex.exp (-α * (x : ℂ) ^ 2 + w * x))
    (x p : ℝ) :
    wigner ħ φ x p =
      ((‖lam‖ ^ 2 / (2 * Real.pi * ħ) * Real.sqrt (2 * Real.pi / α.re) *
        Real.exp (-2 * α.re * x ^ 2 + 2 * w.re * x -
          (p / ħ + 2 * α.im * x - w.im) ^ 2 / (2 * α.re)) : ℝ) : ℂ) :=
  wigner_gaussian_state ħ lam α w hα φ hφ x p

/-- **Coherent states of `p²/2m + mω²x²/2`: Schrödinger solution and classical transport.** For
`ħ, m, ω > 0` and any centre `(x₀, p₀)` the coherent-state path is a Schwartz-differentiable
solution of the Schrödinger equation, its Wigner function is the initial one composed with the
inverse classical flow, and it obeys `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem coherent_state_classical_transport (ħ m ω x₀ p₀ : ℝ) (hħ : 0 < ħ) (hm : 0 < m)
    (hω : 0 < ω) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), (∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) ∧
      (∀ t, ∃ ψ' : 𝓢(ℝ, ℂ),
        Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
        (Complex.I * ħ) • ψ' =
          schrodingerHam ħ m (Polynomial.C (m * ω ^ 2 / 2) * Polynomial.X ^ 2) (ψ t)) ∧
      (∀ t x p, wigner ħ (ψ t) x p = wigner ħ (ψ 0)
        (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω))
        (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t))) ∧
      ∀ t x p : ℝ, HasDerivAt (fun s => wigner ħ (ψ s) x p)
        (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
          ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  obtain ⟨ψ, hψ⟩ := exists_coherentState_path x₀ p₀ hħ hm hω
  exact ⟨ψ, hψ, coherentState_solves_schrodinger x₀ p₀ hħ hm hω ψ hψ,
    wigner_coherentState_flow x₀ p₀ hħ hm hω ψ hψ, coherentState_moyal x₀ p₀ hħ hm hω ψ hψ⟩

/-- **Riccati equation of the squeezed width.** `α(t) = κ M(t)/B(t)` solves
`α' = -(iω/κ)(α² - κ²)` with `α(0) = β`. -/
theorem squeezed_width_riccati {κ β : ℝ} (ω : ℝ) (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s => (κ : ℂ) * squeezeM κ β ω s / squeezeB κ β ω s)
      (-(Complex.I * ω / κ) *
        (((κ : ℂ) * squeezeM κ β ω t / squeezeB κ β ω t) ^ 2 - (κ : ℂ) ^ 2)) t ∧
    (κ : ℂ) * squeezeM κ β ω 0 / squeezeB κ β ω 0 = β :=
  squeeze_riccati ω hκ hβ t

/-- **Squeezed states: Schrödinger solution and classical transport.** For `ħ, m, ω, β > 0` the
squeezed-state path is a Schwartz-differentiable solution of the Schrödinger equation for
`V = mω²x²/2`, its Wigner function is the initial squeezed Gaussian composed with the inverse
classical flow, and it obeys `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem squeezed_state_classical_transport (ħ m ω β : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (hβ : 0 < β) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), (∀ t x, ψ t x = squeezedWave ħ m ω β t x) ∧
      (∀ t, ∃ ψ' : 𝓢(ℝ, ℂ),
        Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
        (Complex.I * ħ) • ψ' =
          schrodingerHam ħ m (Polynomial.C (m * ω ^ 2 / 2) * Polynomial.X ^ 2) (ψ t)) ∧
      (∀ t x p, wigner ħ (ψ t) x p = wigner ħ (ψ 0)
        (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω))
        (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t))) ∧
      ∀ t x p : ℝ, HasDerivAt (fun s => wigner ħ (ψ s) x p)
        (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
          ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  obtain ⟨ψ, hψ⟩ := exists_squeezed_path hħ hm hω hβ
  refine ⟨ψ, hψ, squeezed_solves_schrodinger hħ hm hω hβ ψ hψ, fun t x p => ?_,
    squeezed_moyal hħ hm hω hβ ψ hψ⟩
  rw [wigner_squeezed hħ hm hω hβ ψ hψ, wigner_squeezed hħ hm hω hβ ψ hψ]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_div, sub_zero, add_zero]

/-- **The `n = 1` Laguerre formula.** For the normalised first excited oscillator state
`ψ(x) = √2 π^{-1/4} x e^{-x²/2}` (`ħ = 1`), `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`. -/
theorem wigner_first_excited_laguerre (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ x : ℝ, ψ x =
      ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 ψ x p =
      (((2 * (x ^ 2 + p ^ 2) - 1) * Real.exp (-(x ^ 2) - p ^ 2) / Real.pi : ℝ) : ℂ) :=
  wigner_first_excited_normalized ψ hψ x p

/-- **Completeness of the Hermite functions.** The normalised Hermite functions
`ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}` form a Hilbert basis of `L²(ℝ)`. -/
theorem hermite_functions_complete :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume] hermiteFun n :=
  hermiteFun_hilbertBasis

/-! ### Numbered propositions of QD-13

One wrapper per numbered proposition whose result lives in a component module; the wrapper
restates the component theorem with its hypotheses unchanged. -/

/-- **QD-13.3.** Canonical commutation [x̂, p̂] = iħ for x and −iħ d/dx on ℂ[x]
(`posOp_momOp_commutator`). -/
theorem wm_posOp_momOp_commutator (ħ : ℝ) :
    posOp * momOp ħ - momOp ħ * posOp = (Complex.I * ħ) • (1 : PolyOp) :=
  posOp_momOp_commutator ħ

/-- **QD-13.4.** The McCoy symmetric ordering is Weyl ordering: Ŵ((αx+βp)ⁿ) = (αx̂+βp̂)ⁿ
(`weylQuant_linear_pow`). -/
theorem wm_weylQuant_linear_pow (ħ : ℝ) (α β : ℂ) (n : ℕ) :
    weylQuant ħ ((MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1) ^ n) =
      (α • posOp + β • momOp ħ) ^ n :=
  weylQuant_linear_pow ħ α β n

/-- **QD-13.5.** The explicit Moyal series is a finite sum on polynomial symbols
(`moyalTerm_eq_zero_of_totalDegree_lt`). -/
theorem wm_moyalTerm_eq_zero_of_totalDegree_lt (n : ℕ) (f g : PhaseSym) (hDeg : f.totalDegree < n) :
    moyalTerm n f g = 0 :=
  moyalTerm_eq_zero_of_totalDegree_lt n f g hDeg

/-- **QD-13.6.** Moyal product with x and p on either side: `x ⋆ f`, `p ⋆ f`, `f ⋆ x` and `f ⋆ p`
(`moyalStar_X0_left`, `moyalStar_X1_left`, `moyalStar_X0_right`, `moyalStar_X1_right`). -/
theorem wm_moyalStar_linear (ħ : ℝ) (f : PhaseSym) :
    moyalStar ħ (MvPolynomial.X 0) f =
        MvPolynomial.X 0 * f + (Complex.I * ħ / 2) • MvPolynomial.pderiv 1 f ∧
      moyalStar ħ (MvPolynomial.X 1) f =
        MvPolynomial.X 1 * f - (Complex.I * ħ / 2) • MvPolynomial.pderiv 0 f ∧
      moyalStar ħ f (MvPolynomial.X 0) =
        MvPolynomial.X 0 * f - (Complex.I * ħ / 2) • MvPolynomial.pderiv 1 f ∧
      moyalStar ħ f (MvPolynomial.X 1) =
        MvPolynomial.X 1 * f + (Complex.I * ħ / 2) • MvPolynomial.pderiv 0 f :=
  ⟨moyalStar_X0_left ħ f, moyalStar_X1_left ħ f, moyalStar_X0_right ħ f, moyalStar_X1_right ħ f⟩

/-- **QD-13.7.** Weyl correspondence: Ŵ(f ⋆ g) = Ŵ(f)Ŵ(g) for all polynomial symbols
(`weylQuant_moyalStar`). -/
theorem wm_weylQuant_moyalStar (ħ : ℝ) (f g : PhaseSym) :
    weylQuant ħ (moyalStar ħ f g) = weylQuant ħ f * weylQuant ħ g :=
  weylQuant_moyalStar ħ f g

/-- **QD-13.8.** Weyl quantization of polynomial symbols is injective (ħ ≠ 0)
(`weylQuant_injective`). -/
theorem wm_weylQuant_injective (ħ : ℝ) (hħ : ħ ≠ 0) : Function.Injective (weylQuant ħ) :=
  weylQuant_injective ħ hħ

/-- **QD-13.9.** Associativity of the polynomial Moyal product (`moyalStar_assoc`). -/
theorem wm_moyalStar_assoc (ħ : ℝ) (hħ : ħ ≠ 0) (f g h : PhaseSym) :
    moyalStar ħ (moyalStar ħ f g) h = moyalStar ħ f (moyalStar ħ g h) :=
  moyalStar_assoc ħ hħ f g h

/-- **QD-13.10.** The Moyal bracket is the Weyl symbol of the commutator over iħ
(`weylQuant_moyalBracket`). -/
theorem wm_weylQuant_moyalBracket (ħ : ℝ) (f g : PhaseSym) :
    weylQuant ħ (moyalBracket ħ f g) =
      (Complex.I * ħ)⁻¹ • (weylQuant ħ f * weylQuant ħ g - weylQuant ħ g * weylQuant ħ f) :=
  weylQuant_moyalBracket ħ f g

/-- **QD-13.11.** Moyal bracket = Poisson bracket + ħ² × explicit polynomial remainder
(`moyalBracket_eq_poisson_add`). -/
theorem wm_moyalBracket_eq_poisson_add (ħ : ℝ) (hħ : ħ ≠ 0) (f g : PhaseSym) :
    moyalBracket ħ f g = poissonBracket f g + ((ħ : ℂ) ^ 2) • moyalRemainder ħ f g :=
  moyalBracket_eq_poisson_add ħ hħ f g

/-- **QD-13.12.** The Moyal bracket equals the Poisson bracket when one argument has degree at most
two (`moyalBracket_eq_poisson_of_left_degree_le_two`, `..._right_degree_le_two`). -/
theorem wm_moyalBracket_eq_poisson_of_degree_le_two (ħ : ℝ) (hħ : ħ ≠ 0) (f g : PhaseSym)
    (hDeg : f.totalDegree ≤ 2 ∨ g.totalDegree ≤ 2) : moyalBracket ħ f g = poissonBracket f g :=
  hDeg.elim (moyalBracket_eq_poisson_of_left_degree_le_two ħ hħ f g)
    (moyalBracket_eq_poisson_of_right_degree_le_two ħ hħ f g)

/-- **QD-13.13.** Moyal evolution: a von Neumann path of Weyl operators has symbol obeying ∂ₜρ = {H,
ρ}_M (`moyal_evolution`). -/
theorem wm_moyal_evolution (ħ : ℝ) (hħ : ħ ≠ 0) (H : PhaseSym) (ρ ρdot : ℝ → PhaseSym)
    (hDeriv : ∀ (t : ℝ) (s : Fin 2 →₀ ℕ), HasDerivAt (fun τ => (ρ τ).coeff s) ((ρdot t).coeff s) t)
    (hVonNeumann : ∀ t : ℝ, (Complex.I * ħ) • weylQuant ħ (ρdot t) =
      weylQuant ħ H * weylQuant ħ (ρ t) - weylQuant ħ (ρ t) * weylQuant ħ H)
    (t : ℝ) (s : Fin 2 →₀ ℕ) :
    HasDerivAt (fun τ => (ρ τ).coeff s) ((moyalBracket ħ H (ρ t)).coeff s) t :=
  moyal_evolution ħ hħ H ρ ρdot hDeriv hVonNeumann t s

/-- **QD-13.14.** The Wigner function of a Schwartz state is real (`wigner_conj`,
`wigner_im_eq_zero`). -/
theorem wm_wigner_real (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    conj (wigner ħ ψ x p) = wigner ħ ψ x p ∧ (wigner ħ ψ x p).im = 0 :=
  ⟨wigner_conj ħ ψ x p, wigner_im_eq_zero ħ ψ x p⟩

/-- **QD-13.15.** The Wigner function is integrable in p at fixed x and in x at fixed p
(`integrable_wigner_momentum`, `integrable_wigner_position`). -/
theorem wm_integrable_wigner (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    (∀ x : ℝ, Integrable (fun p => wigner ħ ψ x p)) ∧
      ∀ p : ℝ, Integrable (fun x => wigner ħ ψ x p) :=
  ⟨integrable_wigner_momentum ħ hħ ψ, integrable_wigner_position ħ ψ⟩

/-- **QD-13.16.** Position marginal: ∫ W(x,p) dp = |ψ(x)|² (`integral_wigner_momentum`). -/
theorem wm_integral_wigner_momentum (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ p, wigner ħ ψ x p = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
  integral_wigner_momentum ħ hħ ψ x

/-- **QD-13.17.** Momentum marginal: ∫ W(x,p) dx = |ψ̃(p)|² (`integral_wigner_position`). -/
theorem wm_integral_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wigner ħ ψ x p =
      (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) :=
  integral_wigner_position ħ ψ p

/-- **QD-13.18.** Position polynomials: ∫∫ V(x) W = ⟨ψ, V(x̂)ψ⟩
(`integral_polynomial_position_mul_wigner`). -/
theorem wm_integral_polynomial_position_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (V : Polynomial ℂ) :
    ∫ x : ℝ, ∫ p, V.eval (x : ℂ) * wigner ħ ψ x p = ∫ x, conj (ψ x) * (V.eval (x : ℂ) * ψ x) :=
  integral_polynomial_position_mul_wigner ħ hħ ψ V

/-- **QD-13.19.** Momentum powers: ∫ pᵇ (∫ W dx) dp = ⟨ψ, p̂ᵇψ⟩ with p̂ = −iħ d/dx (Plancherel)
(`integral_momentum_pow_mul_wigner`). -/
theorem wm_integral_momentum_pow_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * ∫ x, wigner ħ ψ x p = ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x :=
  integral_momentum_pow_mul_wigner ħ hħ ψ b

/-- **QD-13.21.** McCoy's x-symmetric and p-symmetric Weyl orderings agree for any pair with [X,P] =
c (`ccrWeylMono_eq_swap`). -/
theorem wm_ccrWeylMono_eq_swap {A : Type*} [Ring A] [Algebra ℂ A] (X P : A) (c : ℂ)
    (hCCR : X * P - P * X = c • 1) (a b : ℕ) : ccrWeylMono X P a b = ccrWeylMono P X b a :=
  ccrWeylMono_eq_swap X P c hCCR a b

/-- **QD-13.22.** Canonical commutation [x̂, p̂] = iħ on Schwartz space
(`posOpS_momOpS_commutator`). -/
theorem wm_posOpS_momOpS_commutator (ħ : ℝ) :
    posOpS * momOpS ħ - momOpS ħ * posOpS =
      (Complex.I * ħ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  posOpS_momOpS_commutator ħ

/-- **QD-13.23.** Momentum moments of W at fixed x: ∫ pᵇ W dp = 2^{-b} Σ C(b,j)
conj(p̂ʲψ)(x)(p̂^{b−j}ψ)(x) (`integral_momentum_pow_mul_wigner_at`). -/
theorem wm_integral_momentum_pow_mul_wigner_at (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * wigner ħ ψ x p =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1),
        (b.choose j : ℂ) * (conj ((momOpS ħ ^ j) ψ x) * (momOpS ħ ^ (b - j)) ψ x) :=
  integral_momentum_pow_mul_wigner_at ħ hħ ψ x b

/-- **QD-13.24.** Weyl correspondence for Wigner functions: ∫(∫ f W dp) dx = ⟨ψ, Ŵ(f)ψ⟩ for every
polynomial symbol (`integral_symbol_mul_wigner`). -/
theorem wm_integral_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x :=
  integral_symbol_mul_wigner ħ hħ ψ f

/-- **QD-13.25.** Momentum polynomials: ∫ K(p)(∫ W dx) dp = ⟨ψ, K(p̂)ψ⟩
(`integral_polynomial_momentum_mul_wigner`). -/
theorem wm_integral_polynomial_momentum_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (K : Polynomial ℂ) :
    ∫ p : ℝ, K.eval (p : ℂ) * ∫ x, wigner ħ ψ x p =
      ∫ x, conj (ψ x) * Polynomial.aeval (momOpS ħ) K ψ x :=
  integral_polynomial_momentum_mul_wigner ħ hħ ψ K

/-- **QD-13.26.** Phase-space derivatives of W: `∂ₓW` by differentiation under the integral, and
`∂ₚᵏW` as Fourier transforms of the correlation (`hasDerivAt_wigner_position`,
`iteratedDeriv_wigner_momentum`). -/
theorem wm_wigner_phase_space_derivs (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (fun x' => wigner ħ ψ x' p)
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, (conj (deriv (ψ : ℝ → ℂ) (x + y / 2)) * ψ (x - y / 2) +
            conj (ψ (x + y / 2)) * deriv (ψ : ℝ → ℂ) (x - y / 2)) *
          Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) x ∧
    ∀ k : ℕ, iteratedDeriv k (fun p' => wigner ħ ψ x p') p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ ((((Complex.I / ħ) • posOpS) ^ k) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ)) :=
  ⟨hasDerivAt_wigner_position ħ ψ x p, fun k => iteratedDeriv_wigner_momentum ħ hħ ψ x k p⟩

/-- **QD-13.27.** Moyal evolution of the Wigner function, with {H, W}_M written as its
odd-derivative series (`moyal_evolution_wigner`). -/
theorem wm_moyal_evolution_wigner (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (ψ ψ' : ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 (ψ' t)))
    (hSchr : (Complex.I * ħ) • ψ' t = schrodingerHam ħ m V (ψ t)) (x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((Polynomial.hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ (ψ t) x p') p) t :=
  moyal_evolution_wigner ħ m hħ hm V ψ ψ' t hDeriv hSchr x p

/-- **QD-13.28.** The Gaussian e^{−x²/2} is a Schwartz function (`exists_schwartz_gaussian`). -/
theorem wm_exists_schwartz_gaussian :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) :=
  exists_schwartz_gaussian

/-- **QD-13.29.** Harmonic-oscillator ground state: Ĥφ = φ/2 for φ = e^{−x²/2}, ħ = m = 1, V = x²/2
(`schrodingerHam_gaussian`). -/
theorem wm_schrodingerHam_gaussian (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) φ = (1 / 2 : ℂ) • φ :=
  schrodingerHam_gaussian φ hφ

/-- **QD-13.30.** Stationary states e^{−iEt/ħ}φ of an eigenfunction are Schwartz-differentiable
solutions of the Schrödinger equation (`stationary_solves_schrodinger`). -/
theorem wm_stationary_solves_schrodinger (ħ m : ℝ) (hħ : ħ ≠ 0) (V : Polynomial ℝ) (E : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (t : ℝ) :
    Filter.Tendsto (fun s => (s - t)⁻¹ • (Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ))) • φ -
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ)) (𝓝[≠] t)
      (𝓝 ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ)) ∧
    (Complex.I * ħ) • ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ) =
      schrodingerHam ħ m V (Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ) :=
  stationary_solves_schrodinger ħ m hħ V E φ hEig t

/-- **QD-13.31.** The Moyal bracket {H, W_φ}_M vanishes for every eigenfunction φ of Ĥ
(`moyal_bracket_eq_zero_of_eigen`). -/
theorem wm_moyal_bracket_eq_zero_of_eigen (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (E : ℝ) (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (x p : ℝ) :
    -((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ φ x' p) x +
        ∑ j ∈ Finset.range (V.natDegree + 1),
          (((Polynomial.hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ φ x p') p = 0 :=
  moyal_bracket_eq_zero_of_eigen ħ m hħ hm V E φ hEig x p

/-- **QD-13.32.** Wigner function of the oscillator ground state: W = e^{−x²−p²}/√π
(`wigner_gaussian`). -/
theorem wm_wigner_gaussian (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 φ x p = ((Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi : ℝ) : ℂ) :=
  wigner_gaussian φ hφ x p

/-- **QD-13.33.** Moyal stationarity of the oscillator ground state: −p∂ₓW + x∂ₚW = 0
(`wigner_gaussian_moyal_stationary`). -/
theorem wm_wigner_gaussian_moyal_stationary (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    -(p : ℂ) * deriv (fun x' => wigner 1 φ x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 φ x p') p = 0 :=
  wigner_gaussian_moyal_stationary φ hφ x p

/-- **QD-13.34.** Joint integrability: f·W ∈ L¹(ℝ²) for every polynomial symbol f and Schwartz ψ
(`integrable_symbol_mul_wigner`). -/
theorem wm_integrable_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ =>
        MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2) :=
  integrable_symbol_mul_wigner ħ hħ ψ f

/-- **QD-13.35.** Fubini for phase-space averages: ∫_ℝ² fW equals both iterated integrals
(`integral_symbol_mul_wigner_prod`). -/
theorem wm_integral_symbol_mul_wigner_prod (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) ∧
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ p : ℝ, ∫ x : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) :=
  integral_symbol_mul_wigner_prod ħ hħ ψ f

/-- **QD-13.36.** Weyl correspondence as a phase-space integral: ∫_ℝ² fW = ⟨ψ, Ŵ(f)ψ⟩
(`integral_prod_symbol_mul_wigner`). -/
theorem wm_integral_prod_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x :=
  integral_prod_symbol_mul_wigner ħ hħ ψ f

/-- **QD-13.37.** The Wigner function of a finite mixture (from its density kernel) is the weighted
sum of pure-state Wigner functions (`wignerMixed_eq_sum`). -/
theorem wm_wignerMixed_eq_sum {ι : Type*} [Fintype ι]
    (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wignerMixed ħ w ψ x p = ∑ i, (w i : ℂ) * wigner ħ (ψ i) x p :=
  wignerMixed_eq_sum ħ w ψ x p

/-- **QD-13.38.** The Wigner function of a mixture is real (`wignerMixed_conj`). -/
theorem wm_wignerMixed_conj {ι : Type*} [Fintype ι]
    (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    conj (wignerMixed ħ w ψ x p) = wignerMixed ħ w ψ x p :=
  wignerMixed_conj ħ w ψ x p

/-- **QD-13.39.** Position marginal of a mixture: ∫W_ρ dp = Σwᵢ|ψᵢ(x)|² = ρ(x,x)
(`integral_wignerMixed_momentum`). -/
theorem wm_integral_wignerMixed_momentum {ι : Type*} [Fintype ι]
    (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (x : ℝ) :
    ∫ p, wignerMixed ħ w ψ x p = ((∑ i, w i * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) :=
  integral_wignerMixed_momentum ħ hħ w ψ x

/-- **QD-13.40.** Momentum marginal of a mixture: ∫W_ρ dx = Σwᵢ|ψ̃ᵢ(p)|²
(`integral_wignerMixed_position`). -/
theorem wm_integral_wignerMixed_position {ι : Type*} [Fintype ι]
    (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wignerMixed ħ w ψ x p =
      ((∑ i, w i * ((2 * Real.pi * ħ)⁻¹ *
        ‖𝓕 (ψ i : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2) : ℝ) : ℂ) :=
  integral_wignerMixed_position ħ w ψ p

/-- **QD-13.41.** Normalisation of the Wigner function of a convex mixture of normalised states
(`integral_integral_wignerMixed`). -/
theorem wm_integral_integral_wignerMixed {ι : Type*} [Fintype ι]
    (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (hSum : ∑ i, w i = 1) (hNorm : ∀ i, ∫ x, ‖ψ i x‖ ^ 2 = 1) :
    ∫ x, ∫ p, wignerMixed ħ w ψ x p = 1 :=
  integral_integral_wignerMixed ħ hħ w ψ hSum hNorm

/-- **QD-13.42.** The position density of a mixture with nonnegative weights is real and nonnegative
(`integral_wignerMixed_momentum_nonneg`). -/
theorem wm_integral_wignerMixed_momentum_nonneg {ι : Type*} [Fintype ι]
    (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (hPos : ∀ i, 0 ≤ w i) (ψ : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ (∫ p, wignerMixed ħ w ψ x p).re ∧ (∫ p, wignerMixed ħ w ψ x p).im = 0 :=
  integral_wignerMixed_momentum_nonneg ħ hħ w hPos ψ x

/-- **QD-13.43.** Weyl correspondence for mixed states: ∫_ℝ² fW_ρ = Tr(ρŴ(f))
(`integral_prod_symbol_mul_wignerMixed`). -/
theorem wm_integral_prod_symbol_mul_wignerMixed {ι : Type*} [Fintype ι]
    (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (ψ : ι → 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ =>
        MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2) ∧
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2 =
      ∑ i, (w i : ℂ) * ∫ x, conj (ψ i x) * ccrWeylQuant posOpS (momOpS ħ) f (ψ i) x :=
  integral_prod_symbol_mul_wignerMixed ħ hħ w ψ f

/-- **QD-13.44.** Moyal evolution of the Wigner function of a mixed state
(`moyal_evolution_wignerMixed`). -/
theorem wm_moyal_evolution_wignerMixed {ι : Type*} [Fintype ι]
    (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (w : ι → ℝ) (ψ ψ' : ι → ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : ∀ i, Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ i s - ψ i t)) (𝓝[≠] t) (𝓝 (ψ' i t)))
    (hSchr : ∀ i, (Complex.I * ħ) • ψ' i t = schrodingerHam ħ m V (ψ i t)) (x p : ℝ) :
    HasDerivAt (fun s => wignerMixed ħ w (fun i => ψ i s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wignerMixed ħ w (fun i => ψ i t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((Polynomial.hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wignerMixed ħ w (fun i => ψ i t) x p') p) t :=
  moyal_evolution_wignerMixed ħ m hħ hm V w ψ ψ' t hDeriv hSchr x p

/-- **QD-13.46.** Polynomial × complex Gaussian q(x)e^{−αx²+wx} (Re α > 0) is a Schwartz function
(`exists_schwartz_poly_gaussian`). -/
theorem wm_exists_schwartz_poly_gaussian (q : Polynomial ℂ) (α w : ℂ) (hα : 0 < α.re) :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = q.eval (x : ℂ) * Complex.exp (-α * (x : ℂ) ^ 2 + w * x) :=
  exists_schwartz_poly_gaussian q α w hα

/-- **QD-13.47.** Gaussian paths λ(t)e^{−α(t)x²+w(t)x} are differentiable in the Schwartz topology
(`gaussian_path_hasDeriv`). -/
theorem wm_gaussian_path_hasDeriv (α α' α'' w w' w'' lam : ℝ → ℂ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : ∀ s, HasDerivAt α' (α'' s) s)
    (hα'' : Continuous α'') (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : ∀ s, HasDerivAt w' (w'' s) s) (hw'' : Continuous w'')
    (hpos : ∀ s, 0 < (α s).re) (t : ℝ) (lam' : ℂ) (hlam : HasDerivAt lam lam' t)
    (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ s x, ψ s x = lam s * Complex.exp (-α s * (x : ℂ) ^ 2 + w s * x))
    (ψ' : 𝓢(ℝ, ℂ))
    (hψ' : ∀ x : ℝ, ψ' x = (lam' + lam t * (-α' t * (x : ℂ) ^ 2 + w' t * x)) *
      Complex.exp (-α t * (x : ℂ) ^ 2 + w t * x)) :
    Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') :=
  gaussian_path_hasDeriv α α' α'' w w' w'' lam hα hα' hα'' hw hw' hw'' hpos t lam' hlam ψ hψ ψ' hψ'

/-- **QD-13.48.** The harmonic-oscillator coherent state is a Schwartz-differentiable solution of
iψ̇ = (p̂² + x̂²)/2 ψ (`coherent_solves_schrodinger`). -/
theorem wm_coherent_solves_schrodinger (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' =
        schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) (ψ t) :=
  coherent_solves_schrodinger a ψ hψ t

/-- **QD-13.49.** Wigner function of the coherent state: π⁻¹exp(−(x − a cos t)² − (p + a sin t)²)
(`wigner_coherent`). -/
theorem wm_wigner_coherent (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentWave a t x)
    (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      ((Real.exp (-(x - a * Real.cos t) ^ 2 - (p + a * Real.sin t) ^ 2) / Real.pi : ℝ) : ℂ) :=
  wigner_coherent a ψ hψ t x p

/-- **QD-13.50.** The coherent-state Wigner function rotates rigidly in phase space
(`wigner_coherent_rotation`). -/
theorem wm_wigner_coherent_rotation (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      wigner 1 (ψ 0) (x * Real.cos t - p * Real.sin t) (x * Real.sin t + p * Real.cos t) :=
  wigner_coherent_rotation a ψ hψ t x p

/-- **QD-13.51.** The coherent-state Wigner function is not stationary for a ≠ 0 (∂ₜW = −2ae⁻¹/π at
one point) (`wigner_coherent_not_stationary`). -/
theorem wm_wigner_coherent_not_stationary (a : ℝ) (ha : a ≠ 0) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t) (Real.cos t - a * Real.sin t)) t =
        ((-2 * a * Real.exp (-1) / Real.pi : ℝ) : ℂ) ∧
      deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t)
        (Real.cos t - a * Real.sin t)) t ≠ 0 :=
  wigner_coherent_not_stationary a ha ψ hψ t

/-- **QD-13.52.** Moyal evolution of the coherent state is the classical Liouville flow ∂ₜW = −p∂ₓW
+ x∂ₚW (`wigner_coherent_moyal`). -/
theorem wm_wigner_coherent_moyal (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 (ψ t) x p') p) t :=
  wigner_coherent_moyal a ψ hψ t x p

/-- **QD-13.53.** The free Gaussian packet is a Schwartz-differentiable solution of iψ̇ = p̂²/2 ψ
(`free_solves_schrodinger`). -/
theorem wm_free_solves_schrodinger (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' = schrodingerHam 1 1 0 (ψ t) :=
  free_solves_schrodinger ψ hψ t

/-- **QD-13.54.** Wigner function of the free packet: π⁻¹exp(−(x−pt)² − p²) (`wigner_free`). -/
theorem wm_wigner_free (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p = ((Real.exp (-(x - p * t) ^ 2 - p ^ 2) / Real.pi : ℝ) : ℂ) :=
  wigner_free ψ hψ t x p

/-- **QD-13.55.** Free transport of the Wigner function: W_t(x,p) = W_0(x − pt, p)
(`wigner_free_transport`). -/
theorem wm_wigner_free_transport (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x)
    (t x p : ℝ) : wigner 1 (ψ t) x p = wigner 1 (ψ 0) (x - p * t) p :=
  wigner_free_transport ψ hψ t x p

/-- **QD-13.56.** Moyal evolution of the free packet: ∂ₜW = −p∂ₓW (`wigner_free_moyal`). -/
theorem wm_wigner_free_moyal (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x) t :=
  wigner_free_moyal ψ hψ t x p

/-- **QD-13.57.** First excited oscillator state: Ĥ(xe^{−x²/2}) = (3/2)xe^{−x²/2}
(`schrodingerHam_excited`). -/
theorem wm_schrodingerHam_excited (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) φ = (3 / 2 : ℂ) • φ :=
  schrodingerHam_excited φ hφ

/-- **QD-13.58.** The excited-state Wigner function is negative at the origin
(`wigner_excited_origin_neg`). -/
theorem wm_wigner_excited_origin_neg (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    (wigner 1 φ 0 0).re < 0 ∧ (wigner 1 φ 0 0).im = 0 :=
  wigner_excited_origin_neg φ hφ

/-- **QD-13.62.** Coherent state of p²/2m + mω²x²/2 solves the Schrödinger equation (Schwartz
topology) (`coherentState_solves_schrodinger`). -/
theorem wm_coherentState_solves_schrodinger {ħ m ω : ℝ} (x₀ p₀ : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' =
        schrodingerHam ħ m (Polynomial.C (m * ω ^ 2 / 2) * Polynomial.X ^ 2) (ψ t) :=
  coherentState_solves_schrodinger x₀ p₀ hħ hm hω ψ hψ t

/-- **QD-13.63.** Coherent-state Wigner function: Gaussian on the classical orbit
(`wigner_coherentState`). -/
theorem wm_wigner_coherentState {ħ m ω : ℝ} (x₀ p₀ : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-(m * ω / ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 -
        (p - classicalP m ω x₀ p₀ t) ^ 2 / (m * ω * ħ)) / (Real.pi * ħ) : ℝ) : ℂ) :=
  wigner_coherentState x₀ p₀ hħ hm hω ψ hψ t x p

/-- **QD-13.64.** Coherent-state Wigner function transported by the classical flow
(`wigner_coherentState_flow`). -/
theorem wm_wigner_coherentState_flow {ħ m ω : ℝ} (x₀ p₀ : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p = wigner ħ (ψ 0)
      (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω))
      (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) :=
  wigner_coherentState_flow x₀ p₀ hħ hm hω ψ hψ t x p

/-- **QD-13.65.** Moyal evolution of the general coherent state is the Liouville flow
(`coherentState_moyal`). -/
theorem wm_coherentState_moyal {ħ m ω : ℝ} (x₀ p₀ : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t :=
  coherentState_moyal x₀ p₀ hħ hm hω ψ hψ t x p

/-- **QD-13.67.** The squeezed oscillator state solves the Schrödinger equation
(`squeezed_solves_schrodinger`). -/
theorem wm_squeezed_solves_schrodinger {ħ m ω β : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Filter.Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' =
        schrodingerHam ħ m (Polynomial.C (m * ω ^ 2 / 2) * Polynomial.X ^ 2) (ψ t) :=
  squeezed_solves_schrodinger hħ hm hω hβ ψ hψ t

/-- **QD-13.68.** Squeezed-state Wigner function: initial squeezed Gaussian carried by the classical
flow (`wigner_squeezed`). -/
theorem wm_wigner_squeezed {ħ m ω β : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-2 * β * (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω)) ^ 2 -
        (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) ^ 2 / (2 * β * ħ ^ 2)) /
          (Real.pi * ħ) : ℝ) : ℂ) :=
  wigner_squeezed hħ hm hω hβ ψ hψ t x p

/-- **QD-13.69.** Moyal evolution of the squeezed state is the Liouville flow (`squeezed_moyal`). -/
theorem wm_squeezed_moyal {ħ m ω β : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t :=
  squeezed_moyal hħ hm hω hβ ψ hψ t x p

/-- **QD-13.71.** Hermite ladder identity Heₙ₊₁′ = (n+1)Heₙ (`derivative_hermite_succ`). -/
theorem wm_derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n : ℤ) + 1) * Polynomial.hermite n :=
  derivative_hermite_succ n

/-- **QD-13.72.** Hermite functions are Schwartz functions (`exists_schwartz_hermiteFun`). -/
theorem wm_exists_schwartz_hermiteFun (n : ℕ) : ∃ φ : 𝓢(ℝ, ℂ), ∀ x, φ x = hermiteFun n x :=
  exists_schwartz_hermiteFun n

/-- **QD-13.73.** Hermite functions are oscillator eigenstates with eigenvalue n + ½
(`schrodingerHam_hermiteFun`). -/
theorem wm_schrodingerHam_hermiteFun (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    schrodingerHam 1 1 (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2) φ = ((n : ℂ) + 1 / 2) • φ :=
  schrodingerHam_hermiteFun n φ hφ

/-- **QD-13.74.** Orthonormality of the Hermite functions (`integral_hermiteFun_mul`). -/
theorem wm_integral_hermiteFun_mul (m n : ℕ) :
    ∫ x : ℝ, conj (hermiteFun m x) * hermiteFun n x = if m = n then 1 else 0 :=
  integral_hermiteFun_mul m n

/-- **QD-13.75.** Wigner function of the n-th Hermite function at the origin is (−1)ⁿ/π
(`wigner_hermiteFun_origin`). -/
theorem wm_wigner_hermiteFun_origin (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    wigner 1 φ 0 0 = (((-1) ^ n / Real.pi : ℝ) : ℂ) :=
  wigner_hermiteFun_origin n φ hφ

/-- **QD-13.76.** The chirp e^{−icξ²} has temperate growth (`chirp_hasTemperateGrowth`). -/
theorem wm_chirp_hasTemperateGrowth (c : ℝ) : (chirp c).HasTemperateGrowth :=
  chirp_hasTemperateGrowth c

/-- **QD-13.77.** The free propagator U_t = 𝓕⁻¹ e^{−2π²iħtξ²/m} 𝓕 on 𝓢 is differentiable in t with
derivative (iħ/2m)(U_tψ)″ (`freeFlow_hasDeriv`). -/
theorem wm_freeFlow_hasDeriv (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Filter.Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t)
      (𝓝 ((Complex.I * ħ / (2 * m)) •
        derivCLM ℂ ℂ (derivCLM ℂ ℂ (freeFlow ħ m t ψ)))) :=
  freeFlow_hasDeriv ħ m hm ψ t

/-- **QD-13.78.** The free flow solves iħ∂ₜψ = p̂²/2m ψ for every Schwartz initial datum
(`freeFlow_solves_schrodinger`). -/
theorem wm_freeFlow_solves_schrodinger (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ),
      Filter.Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m 0 (freeFlow ħ m t ψ) :=
  freeFlow_solves_schrodinger ħ m hm ψ t

end Coelestis.QuantumDynamics
