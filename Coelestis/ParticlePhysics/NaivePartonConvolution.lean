import Coelestis.ParticlePhysics.PartonShellConvolution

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

private theorem naive_disDot_expand (a b c d : Fin 1 ⊕ Fin 3 → ℝ) (r s : ℝ) :
    disDot (fun μ => r * a μ + b μ) (fun μ => s * c μ + d μ) =
      r * s * disDot a c + r * disDot a d + s * disDot b c + disDot b d := by
  simp only [disDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem naive_disDot_comm (a b : Fin 1 ⊕ Fin 3 → ℝ) :
    disDot a b = disDot b a := by
  unfold disDot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (η j i : ℝ) = η i j by
    rw [minkowskiMatrix.as_diagonal]
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h]]
  ring

/-- For a null parent momentum the outgoing virtuality is the affine shell `2P·q (ξ − x)`. -/
theorem naive_parton_shell (P q : Fin 1 ⊕ Fin 3 → ℝ) (ξ : ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) :
    disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k) =
      (2 * disDot P q) * (ξ - -disDot q q / (2 * disDot P q)) := by
  rw [naive_disDot_expand, hP, naive_disDot_comm q P]
  field_simp
  ring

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
  intro x ρ
  refine ⟨?_, by ring⟩
  have hxpos : 0 < x := div_pos (neg_pos.mpr hq) (by positivity)
  -- the weighted numerator of each flavour as a real function of ξ
  set G : ι → ℝ → ℝ := fun i ξ => (f i ξ / ξ) * (2 * spinHalfPartonNumerator
    (fun k => ξ * P k) (fun k => ξ * P k + q k) μ ν) with hGdef
  have hNcont : Continuous (fun ξ : ℝ => 2 * spinHalfPartonNumerator
      (fun k => ξ * P k) (fun k => ξ * P k + q k) μ ν) := by
    unfold spinHalfPartonNumerator disDot
    fun_prop
  have hGcont : ∀ i, Continuous (G i) := by
    intro i
    refine Continuous.mul ?_ hNcont
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      -- f i vanishes on (-∞, a), a neighbourhood of 0
      have hev : (fun t : ℝ => f i t / t) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ha] with t ht
        rw [hsupp i t (fun h => absurd h.1 (not_le.mpr ht)), zero_div]
      have h0 : f i 0 / 0 = 0 := by simp
      have hc : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
      exact hc.congr hev.symm
    · exact ((hf i).continuousAt).div continuousAt_id hξ
  have hGsupp : ∀ i, HasCompactSupport (G i) := by
    intro i
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) ?_
    intro ξ hξ
    simp only [hGdef, hsupp i ξ hξ, zero_div, zero_mul]
  have hGbdd : ∀ i, ∃ C, ∀ ξ, ‖G i ξ‖ ≤ C := fun i =>
    (hGcont i).bounded_above_of_compact_support (hGsupp i)
  choose C hC using hGbdd
  let g : ι → ℝ →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (G i) (hGcont i) (C i) (hC i)
  have hgval : ∀ i ξ, g i ξ = G i ξ := fun _ _ => rfl
  -- each flavour converges
  have hTerm : ∀ i ∈ s, Tendsto (fun ε : ℝ => ((e i ^ 2 : ℝ) : ℂ) * ∫ ξ : ℝ,
      (Complex.I / (4 * Real.pi)) *
        scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
        ((G i ξ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (((e i ^ 2 * (G i x / (4 * disDot P q)) : ℝ) : ℂ))) := by
    intro i _
    have h := (parton_affine_shell_jump (g i) x (2 * disDot P q) (by positivity)).const_mul
      (Complex.I / (4 * Real.pi))
    have hEq : ∀ ε : ℝ, (∫ ξ : ℝ, (Complex.I / (4 * Real.pi)) *
        scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
        ((G i ξ : ℝ) : ℂ)) = (Complex.I / (4 * Real.pi)) *
          ∫ ξ, scalarPropagatorJump (2 * disDot P q * (ξ - x)) ε * ((g i ξ : ℝ) : ℂ) := by
      intro ε
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [naive_parton_shell P q ξ hP hPq, hgval]
      ring
    have hVal : (Complex.I / (4 * Real.pi)) *
        ((↑(-2 * Real.pi * g i x / (2 * disDot P q)) : ℂ) * Complex.I) =
        (((G i x / (4 * disDot P q)) : ℝ) : ℂ) := by
      rw [hgval]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hpq : (disDot P q : ℂ) ≠ 0 := by exact_mod_cast hPq.ne'
      push_cast
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hVal] at h
    have h2 := h.const_mul ((e i ^ 2 : ℝ) : ℂ)
    simp only [← hEq] at h2
    simpa only [Complex.ofReal_mul] using h2
  have hSum := tendsto_finsetSum s hTerm
  -- identify the limit with the transverse tensor
  have hLim : (∑ i ∈ s, (((e i ^ 2 * (G i x / (4 * disDot P q)) : ℝ) : ℂ))) =
      ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    have hOut : disDot (fun k => x * P k + q k) (fun k => x * P k + q k) = 0 := by
      rw [naive_parton_shell P q x hP hPq]
      ring
    have ht := (spin_half_parton_tensor_decomposition P q x ρ hP hPq hq hOut).1
    have htμν := congrArg (fun A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ => A μ ν) ht
    change (ρ x / (2 * x * disDot P q)) *
        spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν = _ at htμν
    rw [← htμν]
    simp only [hGdef, ρ, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    ring
  rw [hLim] at hSum
  exact hSum

end Coelestis.ParticlePhysics
