import Coelestis.QuantumDynamics.DiracFrenkel

/-!
# Tests for QD-04 · The Dirac–Frenkel time-dependent variational principle

1. **The hypotheses can hold together** (the statements are not vacuous).
   * QD-04.7: the QD-01 propagator exists for a constant Hamiltonian (`QM.Finite.exists_propagator`),
     so the hypothesis `IsPropagator` is satisfiable and gives a Dirac–Frenkel solution.
   * QD-04.3–04.5: a genuine moving solution on a linear (Galerkin) space, below.
2. **Known answers.**
   * Two-level system `V = ℂ²`, tangent space `W = ℂ e₀`, `H = [[1, 1], [1, 0]]`, `ψ = e₀`: the
     Dirac–Frenkel velocity is `−i e₀` (QD-04.1), so the projection `P_W (H e₀) = e₀`: the leakage
     `e₁` out of `W` is discarded.
   * Galerkin space `W = ℂ e₀` in `ℂ²`, `H = id`, `ψ(t) = e^{−i t} e₀` with `ψ'(t) = −i e^{−i t} e₀`
     on `[0, 1]`: a Dirac–Frenkel solution that stays in `W`, with constant norm `‖ψ t‖ = 1` and
     constant energy `⟪ψ t, H ψ t⟫ = 1` (QD-04.4, QD-04.5).
   * Full tangent space on `V = ℂ`, `H = id`: the same `e^{−i t}` solves the Schrödinger equation, and
     QD-04.6 identifies it as a Dirac–Frenkel solution.
-/

namespace Coelestis.QuantumDynamics.DiracFrenkelTest

open scoped InnerProductSpace
open Set

/-- Test 1 for QD-04.7: for the constant Hamiltonian `H = 1` on `ℂ`, the QD-01 propagator exists and
`s ↦ U s 1` is a Dirac–Frenkel solution for the full tangent space. -/
example : ∃ U : ℝ → ℂ →L[ℂ] ℂ, IsDiracFrenkelSolution (fun _ => ⊤)
    ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) 0 1 (fun s => U s 1)
    (fun s => -(Complex.I • (1 : ℂ →L[ℂ] ℂ) (U s 1))) := by
  obtain ⟨U, hU⟩ := QM.Finite.exists_propagator (E := ℂ) (H := fun _ => 1) continuous_const 1
  exact ⟨U, propagator_isDiracFrenkelSolution 1 hU 1⟩

/-- The two-level space. -/
private abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- The basis vectors `e₀`, `e₁`. -/
private noncomputable abbrev e (i : Fin 2) : C2 := EuclideanSpace.single i 1

/-- `H = [[1, 1], [1, 0]]`, a real symmetric two-level Hamiltonian. -/
private noncomputable def H2 : C2 →ₗ[ℂ] C2 := Matrix.toEuclideanLin !![1, 1; 1, 0]

/-- The one-dimensional complex variational space `ℂ e₀`. -/
private noncomputable def W0 : Submodule ℂ C2 := Submodule.span ℂ {e 0}

private theorem H2_e0 : H2 (e 0) = e 0 + e 1 := by
  ext i; fin_cases i <;> simp [H2, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private theorem e0_mem : e 0 ∈ W0 := Submodule.subset_span rfl

/-- Test 2a (QD-04.1): the Dirac–Frenkel velocity at `e₀` is `−i e₀`, so `P_W (H e₀) = e₀`. -/
example : W0.starProjection (H2 (e 0)) = e 0 := by
  have hmem : -(Complex.I • e 0) ∈ W0 := W0.neg_mem (W0.smul_mem _ e0_mem)
  have hDF : DiracFrenkel (W0.restrictScalars ℝ) H2 (e 0) (-(Complex.I • e 0)) := by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show w ∈ W0 from hw)
    have : residual H2 (e 0) (-(Complex.I • e 0)) = -e 1 := by
      rw [residual, H2_e0, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
    rw [this, inner_neg_right, inner_smul_left]
    simp [EuclideanSpace.inner_single_left]
  have h := (diracFrenkel_iff_eq_projection W0 H2 (e 0) _).1 ⟨hmem, hDF⟩
  have h' := congrArg (fun x => Complex.I • x) (neg_injective h)
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, neg_inj] at h'
  exact h'.symm

/-- The phase `e^{−i t}`. -/
private noncomputable def phase (t : ℝ) : ℂ := Complex.exp (-(Complex.I * t))

private theorem hasDerivAt_phase (t : ℝ) : HasDerivAt phase (-(Complex.I * phase t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * (s : ℂ))) (-(Complex.I * 1)) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).neg
  have h2 := h1.cexp
  simp only [mul_one] at h2
  convert h2 using 1
  · rfl
  · simp only [phase]; ring

private theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, Complex.norm_exp]; simp

/-- The Galerkin trajectory `ψ(t) = e^{−i t} e₀` and its velocity `−i e^{−i t} e₀`. -/
private noncomputable def ψG (t : ℝ) : C2 := phase t • e 0
private noncomputable def ψG' (t : ℝ) : C2 := -(Complex.I * phase t) • e 0

private theorem ψG_solution :
    IsDiracFrenkelSolution (fun _ => W0) (LinearMap.id : C2 →ₗ[ℂ] C2) 0 1 ψG ψG' := by
  intro t _
  refine ⟨((hasDerivAt_phase t).smul_const (e 0)).hasDerivWithinAt,
    W0.smul_mem _ e0_mem, fun w _ => ?_⟩
  have : residual (LinearMap.id : C2 →ₗ[ℂ] C2) (ψG t) (ψG' t) = 0 := by
    simp only [residual, ψG, ψG', LinearMap.id_apply, smul_smul]
    rw [← sub_smul]
    have : Complex.I * -(Complex.I * phase t) - phase t = 0 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, zero_smul]
  rw [this, inner_zero_right]

/-- Test 1 and 2b (QD-04.4, QD-04.5): the Galerkin solution `e^{−i t} e₀` stays in `ℂ e₀`, keeps
norm `1` and energy `⟪ψ, ψ⟫ = 1`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, ψG t ∈ W0 ∧ ‖ψG t‖ = 1 ∧
    ⟪ψG t, (LinearMap.id : C2 →ₗ[ℂ] C2) (ψG t)⟫_ℂ = 1 := by
  have hsym : (LinearMap.id : C2 →ₗ[ℂ] C2).IsSymmetric := fun _ _ => rfl
  have h0 : ψG 0 ∈ W0 := W0.smul_mem _ e0_mem
  have hn0 : ‖ψG 0‖ = 1 := by simp [ψG, norm_smul, norm_phase]
  have hE0 : ⟪ψG 0, (LinearMap.id : C2 →ₗ[ℂ] C2) (ψG 0)⟫_ℂ = 1 := by
    rw [LinearMap.id_apply, inner_self_eq_norm_sq_to_K, hn0]; simp
  intro t ht
  obtain ⟨hmem, hn⟩ := galerkin_mem_and_norm_conserved W0 hsym ψG_solution h0 t ht
  exact ⟨hmem, hn.trans hn0, (energy_conserved _ hsym ψG_solution t ht).trans hE0⟩

/-- Test 2c (QD-04.6): on `ℂ` with `H = id`, `e^{−i t}` solves the Schrödinger equation, hence is a
Dirac–Frenkel solution for the full tangent space, with constant norm (QD-04.3). -/
example : IsDiracFrenkelSolution (fun _ => ⊤) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 0 1 phase
      (fun t => -(Complex.I * phase t)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖phase t‖ = ‖phase 0‖ := by
  have hsol : IsDiracFrenkelSolution (fun _ => ⊤) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 0 1 phase
      (fun t => -(Complex.I * phase t)) :=
    (isDiracFrenkelSolution_top_iff _ fun t _ => (hasDerivAt_phase t).hasDerivWithinAt).2
      fun t _ => by simp
  exact ⟨hsol, norm_conserved _ (fun _ _ => rfl) hsol fun _ _ => Submodule.mem_top⟩

end Coelestis.QuantumDynamics.DiracFrenkelTest
