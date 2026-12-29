import CoelestisStatements.ParticlePhysics.PartonShellConvolution

/-!
# PP-22 · Naive-parton convolution of the hadronic tensor

Version: unpolarized deep-inelastic scattering in one-photon exchange, naive parton model with
massless collinear spin-1/2 partons and no target mass (Manohar, *An introduction to spin dependent
deep inelastic scattering*, arXiv:hep-ph/9204208, Sec. 8, eqs. (8.1)–(8.6)).

Setting. Metric signature (+,−,−,−) through `disDot`. The parent momentum `P` is null, the
transfer `q` is spacelike and `P·q > 0`. A finite set of flavours `i` carries charges `e i` and
momentum-fraction densities `f i`, each continuous with support in `[a, b]`, `0 < a`.
The parton with momentum `ξP` absorbs the photon and leaves as a free massless quark of momentum
`ξP + q`. After the outgoing phase-space integral (Manohar (8.2)) each flavour contributes

  `e_i² ∫ dξ f_i(ξ) · (1/4π) · (1/ξ) · 2 N^{μν}(ξP, ξP+q) · 2π δ((ξP+q)²)`,

with `N` the spin-averaged vector-current numerator `spinHalfPartonNumerator`. Here the shell
factor `2π δ(y)` is the weak limit of `i · ((y+iε)⁻¹ − (y−iε)⁻¹)` as `ε → 0⁺` (QF-87); the
definition `naivePartonTensor` keeps `ε` and the theorem takes the limit.

Result. The limit is the transverse DIS tensor with `F₁ = ½ Σ e_i² f_i(x)` and
`F₂ = x Σ e_i² f_i(x)`, `x = −q²/(2P·q)`: both structure functions depend on `(P, q)` only
through `x` (Bjorken scaling) and `F₂ = 2xF₁` (Callan–Gross).

Proof sketch. For null `P`, `(ξP+q)² = 2P·q (ξ − x)`; the affine shell jump gives the Jacobian
`1/(2P·q)` (`parton_affine_shell_jump`), the flavour sum passes through the limit, and the
numerator at `ξ = x` is decomposed by PP-38.

Not covered: the parton model itself (the impulse approximation from the hadron matrix element
of the current product), densities singular at `ξ → 0`, antiquarks as separate terms (they enter
as further flavours), target-mass and higher-twist terms, QCD scaling violations.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace Coelestis.ParticlePhysics

open Coelestis.QuantumFieldTheory
open scoped minkowskiMatrix

/-- Regulated naive-parton hadronic tensor (Manohar, arXiv:hep-ph/9204208, eqs. (8.1)–(8.2)):
the flavour sum of `e_i² ∫ dξ f_i(ξ) (1/4π)(1/ξ) 2N^{μν}(ξP, ξP+q)` with the outgoing shell
factor `2π δ((ξP+q)²)` represented by `i` times the regulated propagator jump at `ε`. -/
noncomputable def naivePartonTensor {ι : Type*} (s : Finset ι) (e : ι → ℝ) (f : ι → ℝ → ℝ)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) (μ ν : Fin 1 ⊕ Fin 3) : ℂ :=
  ∑ i ∈ s, ((e i ^ 2 : ℝ) : ℂ) * ∫ ξ : ℝ,
    (Complex.I / (4 * Real.pi)) *
      scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
      (((f i ξ / ξ) * (2 * spinHalfPartonNumerator (fun k => ξ * P k)
        (fun k => ξ * P k + q k) μ ν) : ℝ) : ℂ)

/-- For a null parent momentum the outgoing virtuality is the affine shell `2P·q (ξ − x)`. -/
theorem naive_parton_shell (P q : Fin 1 ⊕ Fin 3 → ℝ) (ξ : ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) :
    disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k) =
      (2 * disDot P q) * (ξ - -disDot q q / (2 * disDot P q)) := by
  sorry

/-- **Naive-parton convolution (PP-22).** For a null parent momentum, spacelike transfer with
`P·q > 0`, and continuous flavour densities supported in `[a, b]` with `0 < a`, the regulated
naive-parton hadronic tensor converges, as `ε → 0⁺`, to the transverse DIS tensor with
`F₁ = ½ Σ e_i² f_i(x)` and `F₂ = x Σ e_i² f_i(x)`, `x = −q²/(2P·q)`; in particular
`F₂ = 2xF₁`. -/
theorem naive_parton_hadronic_tensor {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (f : ι → ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hf : ∀ i, Continuous (f i)) (hsupp : ∀ i, ∀ ξ, ξ ∉ Set.Icc a b → f i ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0) (hPq : 0 < disDot P q)
    (hq : disDot q q < 0) (μ ν : Fin 1 ⊕ Fin 3) :
    let x := -disDot q q / (2 * disDot P q)
    let ρ := fun ξ : ℝ => ∑ i ∈ s, e i ^ 2 * f i ξ
    Tendsto (fun ε : ℝ => naivePartonTensor s e f P q ε μ ν) (𝓝[>] 0)
      (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ)) ∧
    x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
