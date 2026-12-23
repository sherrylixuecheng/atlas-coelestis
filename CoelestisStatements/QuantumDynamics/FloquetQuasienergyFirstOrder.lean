import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# QD-40 · First-order perturbation of a Floquet quasienergy (Hellmann–Feynman form)

Theory. For a Hamiltonian `H(t) + g V(t)` with period `T`, a Floquet solution has the form
`ψ_g(t) = exp(-i ε_g t) u_g(t)` with a `T`-periodic Floquet mode `u_g` and real quasienergy
`ε_g` (units with ℏ = 1). Equivalently `u_g` solves the quasienergy eigenvalue equation
`(H(t) + g V(t) - i ∂ₜ) u_g = ε_g u_g` with `u_g(T) = u_g(0)`, so `ψ_g(0)` is an eigenvector of
the one-period propagator with eigenvalue `exp(-i ε_g T)`. The first-order result is the
Hellmann–Feynman theorem for quasienergies: the derivative of the quasienergy at `g = 0` is
the time average over one period of the expectation of `V(t)` in the unperturbed mode,
`dε/dg (0) = T⁻¹ ∫₀ᵀ ⟨u₀(t), V(t) u₀(t)⟩ dt`.

Setting and assumptions, each an explicit hypothesis of `floquet_quasienergy_hasDerivAt`:
* a complex inner-product space `E` and bounded operators `H t, V t : E →L[ℂ] E`
  (the intended case is a finite-dimensional state space; finite dimension is not used);
* `hT`: the period `T` is positive;
* `hVcont`: `t ↦ V t` is continuous in operator norm;
* `hHerm`: every unperturbed `H t` is Hermitian (symmetric);
* `hCont`: the family of modes `(g, t) ↦ u g t` is jointly continuous;
* `hBranch`: for every coupling `g` near `0`, `u g` solves the Floquet-mode equation
  `u_g'(t) = -i (H(t) u_g(t) + g V(t) u_g(t) - ε_g u_g(t))` for all `t` and is periodic,
  `u g T = u g 0`; the quasienergies `ε g` are real;
* `hNorm`: the unperturbed mode is normalized, `‖u 0 t‖ = 1` for all `t`.

Only the one-period boundary condition `u g T = u g 0` is used, so periodicity of `H` and `V`
is not imposed as a hypothesis; in the Floquet setting `H(t + T) = H(t)` and `V(t + T) = V(t)`.
Hermiticity of `V` is not needed: the quasienergies are assumed real, and the formula takes the
real part of the time-averaged expectation, which equals it when `V` is Hermitian.

Version: exact finite-difference (Güttinger-style) proof of the first-order formula. The
existence and continuity of the quasienergy branch are inputs, as in the time-independent
Hellmann–Feynman theorem; differentiability of the mode in `g` is not assumed.

Proof sketch. Integrating `d/dt ⟨u₀, u_g⟩` over one period and using periodicity and the
symmetry of `H(t)` gives the exact identity
`g ∫₀ᵀ ⟨u₀, V u_g⟩ = (ε_g - ε₀) ∫₀ᵀ ⟨u₀, u_g⟩`. Joint continuity makes both integrals
continuous in `g`; the second tends to `T ≠ 0`. Dividing by `g` and letting `g → 0` gives the
slope limit.

Not covered: existence of a quasienergy branch (for example from a nondegenerate Floquet
multiplier), degenerate quasienergies, the Floquet theorem itself, second- and higher-order
corrections including the `2n + 1` rule, the infinite-dimensional Sambe-space formulation,
unbounded Hamiltonians, and the relation to the propagator of QD-01 (the hypotheses are stated
on Floquet modes, not on the propagator).

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open Filter Topology

/-- **Hellmann–Feynman theorem for Floquet quasienergies.** For a continuous branch of
normalized Floquet modes `u g` with real quasienergies `ε g` of `H(t) + g V(t)`, the
quasienergy is differentiable at `g = 0` with derivative equal to the one-period time average
of `⟨u₀(t), V(t) u₀(t)⟩`. -/
theorem floquet_quasienergy_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} (hT : 0 < T)
    (H V : ℝ → E →L[ℂ] E) (hVcont : Continuous V)
    (hHerm : ∀ t, (H t).toLinearMap.IsSymmetric)
    (ε : ℝ → ℝ) (u : ℝ → ℝ → E) (hCont : Continuous (Function.uncurry u))
    (hBranch : ∀ᶠ g in 𝓝 (0 : ℝ),
      (∀ t, HasDerivAt (u g)
        (-(Complex.I • (H t (u g t) + (g : ℂ) • V t (u g t) - (ε g : ℂ) • u g t))) t) ∧
      u g T = u g 0)
    (hNorm : ∀ t, ‖u 0 t‖ = 1) :
    HasDerivAt ε
      (T⁻¹ * (∫ t in (0 : ℝ)..T, inner ℂ (u 0 t) (V t (u 0 t))).re) 0 := by
  sorry

end Coelestis.QuantumDynamics
