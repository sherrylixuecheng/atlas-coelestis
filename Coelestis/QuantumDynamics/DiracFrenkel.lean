import Coelestis.QuantumDynamics.McLachlanDiracFrenkel
import QM.Finite.Propagator

/-!
# QD-04 · The Dirac–Frenkel time-dependent variational principle

**Theory.** The exact state obeys the Schrödinger equation `i ψ̇ = H ψ` (ħ = 1). When the trial state
is restricted to a family of states (a variational manifold: a linear Galerkin space, Slater
determinants, Hartree products, Gaussians, ...), the Dirac–Frenkel principle chooses the velocity
`ψ̇` inside the tangent space `T_ψ` of the family at the current state, such that the residual
`i ψ̇ − H ψ` is orthogonal to every tangent direction:

  `⟪δψ, i ψ̇ − H ψ⟫ = 0` for all `δψ ∈ T_ψ`.

When the tangent spaces are complex subspaces, this is the same as the projected equation
`ψ̇ = −i P_{T_ψ} H ψ`, where `P_{T_ψ}` is the orthogonal projector onto `T_ψ`. Along a solution
the energy `⟪ψ, H ψ⟫` is conserved, and the norm `‖ψ‖` is conserved if the state lies in its own tangent
space (`ψ ∈ T_ψ`, true for every family closed under multiplication by complex numbers, and for any
linear Galerkin space). With `T_ψ` the whole space it is the exact Schrödinger equation, whose
solutions are given by the propagator of QD-01.

**Setting.** `V` is a complex inner product space; finite-dimensional (for example `ℂⁿ`) wherever
projectors or the continuity of `H` are needed. `H : V →ₗ[ℂ] V` is time independent and, for the
conservation laws, self-adjoint (`H.IsSymmetric`, i.e. Hermitian). The variational manifold is not
modelled as a smooth manifold: it is represented only by its tangent spaces, a map
`T : V → Submodule ℂ V` assigning to each state a complex subspace, given as a hypothesis. A
linear (Galerkin) variational space `W` is the constant map `fun _ => W`. A solution is a curve
`ψ` on a time interval `[a, b]` together with a velocity `ψ'` (its derivative within `[a, b]`) such
that at every time `ψ' t ∈ T (ψ t)` and the Dirac–Frenkel condition holds. The pointwise condition
`DiracFrenkel` and the residual `i v − H ψ` are the definitions of QD-05
(`CoelestisStatements/QuantumDynamics/McLachlanDiracFrenkel.lean`); QD-05 compares Dirac–Frenkel with
McLachlan's principle at one instant, while this file is about solutions in time.

**Statements.**
* QD-04.1 `diracFrenkel_iff_eq_projection`: for a complex subspace `T` (finite dimension), a
  velocity `v` lies in `T` and satisfies Dirac–Frenkel iff `v = −i P_T (H ψ)`.
* QD-04.2 `isDiracFrenkelSolution_iff_projected`: a curve with derivative `ψ'` on `[a, b]` is a
  Dirac–Frenkel solution iff `ψ' t = −i P_{T(ψ t)} H ψ t` for all `t ∈ [a, b]`.
* QD-04.3 `norm_conserved`: for self-adjoint `H`, along a solution with `ψ t ∈ T (ψ t)` the norm is
  constant: `‖ψ t‖ = ‖ψ a‖`.
* QD-04.4 `energy_conserved`: for self-adjoint `H` (finite dimension), along every solution the
  energy is constant: `⟪ψ t, H ψ t⟫ = ⟪ψ a, H ψ a⟫`.
* QD-04.5 `galerkin_mem_and_norm_conserved`: for a linear variational space `W` (finite dimension)
  and a solution starting in `W`, the state stays in `W` and its norm is constant (for self-adjoint
  `H`).
* QD-04.6 `isDiracFrenkelSolution_top_iff`: with the whole space as tangent space, a curve is a
  Dirac–Frenkel solution iff it solves the Schrödinger equation `ψ' t = −i H ψ t`.
* QD-04.7 `propagator_isDiracFrenkelSolution`: for a constant `H` and the QD-01 propagator `U` of
  `i U' = H U` on `[0, 1]` (`QM.Finite.IsPropagator` with `ε = 1`), the curve `s ↦ U s ψ₀` is a
  Dirac–Frenkel solution for the whole space.

**Not covered here.** Smooth manifolds, parametrizations `ψ(z)` and the equations of motion for the
parameters `ż` (and singular, redundant parametrizations); real (not complex) tangent spaces, where
Dirac–Frenkel may have no solution (QD-05.6); existence and uniqueness of solutions for a general
state-dependent `T` (a nonlinear ODE), and existence for the Galerkin case; time-dependent `H`;
infinite-dimensional Hilbert spaces and unbounded `H`. Time-dependent Hartree–Fock (QD-06) and
MCTDH (QD-07) are separate entries.

**Proof sketch.** QD-04.1 combines QD-05.3–05.5: `−i P_T H ψ` satisfies Dirac–Frenkel and is the
unique McLachlan velocity, and Dirac–Frenkel and McLachlan agree on complex `T`. QD-04.2 applies it
at every time. For QD-04.3, `d/dt ⟪ψ, ψ⟫ = 2 Re ⟪ψ, ψ'⟫`, which vanishes by QD-05.7 (taking
`δψ = ψ`); for QD-04.4, `d/dt ⟪ψ, H ψ⟫ = 2 Re ⟪H ψ, ψ'⟫` (self-adjointness), which vanishes by
QD-05.8 (taking `δψ = ψ'`); a function with zero derivative on `[a, b]` is constant (mean value
inequality). For QD-04.5, `ψ − P_W ψ` has derivative `ψ' − P_W ψ' = 0`, so it stays `0`. For
QD-04.6, taking `δψ` equal to the residual itself makes the residual zero. QD-04.7 differentiates
`s ↦ U s ψ₀` using the propagator equation `U' = −i H U`.

Catalogue id QD-04 (propositions QD-04.1–QD-04.7).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace
open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Dirac–Frenkel solution.** On the time interval `[a, b]`, the curve `ψ` with velocity `ψ'`
(its derivative within `[a, b]`) moves in the tangent spaces `T (ψ t)` and satisfies the
Dirac–Frenkel condition `⟪δψ, i ψ' t − H ψ t⟫ = 0` for every `δψ ∈ T (ψ t)`. -/
def IsDiracFrenkelSolution (T : V → Submodule ℂ V) (H : V →ₗ[ℂ] V) (a b : ℝ) (ψ ψ' : ℝ → V) :
    Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t ∧ ψ' t ∈ T (ψ t) ∧
    DiracFrenkel ((T (ψ t)).restrictScalars ℝ) H (ψ t) (ψ' t)

/-- A function with zero derivative within `[a, b]` is constant on `[a, b]`. -/
private lemma const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : E)) (C := 0) hf
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- With the whole space as tangent space, Dirac–Frenkel is the Schrödinger velocity `−i H ψ`. -/
private lemma diracFrenkel_top_iff (H : V →ₗ[ℂ] V) (ψ v : V) :
    DiracFrenkel ((⊤ : Submodule ℂ V).restrictScalars ℝ) H ψ v ↔ v = -(Complex.I • H ψ) := by
  constructor
  · intro h
    have h0 := h (residual H ψ v) (Submodule.mem_top (R := ℂ))
    rw [inner_self_eq_zero, residual, sub_eq_zero] at h0
    rw [← h0, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rintro rfl w _
    simp [residual, smul_smul]

/-- **QD-04.1. Dirac–Frenkel = projected Schrödinger velocity.** In finite dimension, for a complex
tangent space `T`, a velocity `v` lies in `T` and satisfies the Dirac–Frenkel condition iff
`v = −i P_T (H ψ)`. -/
theorem diracFrenkel_iff_eq_projection [FiniteDimensional ℂ V] (T : Submodule ℂ V)
    (H : V →ₗ[ℂ] V) (ψ v : V) :
    v ∈ T ∧ DiracFrenkel (T.restrictScalars ℝ) H ψ v ↔
      v = -(Complex.I • T.starProjection (H ψ)) := by
  constructor
  · rintro ⟨hv, hDF⟩
    have hMc := ((mcLachlan_tfae T H hv).out 1 4).2 hDF
    obtain ⟨-, -, hMcP⟩ := diracFrenkel_projection T H ψ
    exact (existsUnique_mcLachlan_velocity T H ψ).unique hMc hMcP
  · rintro rfl
    obtain ⟨hm, hDF, -⟩ := diracFrenkel_projection T H ψ
    exact ⟨hm, hDF⟩

/-- **QD-04.2. The Dirac–Frenkel equation of motion.** In finite dimension, a curve `ψ` with
derivative `ψ'` on `[a, b]` is a Dirac–Frenkel solution iff `ψ' t = −i P_{T(ψ t)} H ψ t` for every
`t ∈ [a, b]`. -/
theorem isDiracFrenkelSolution_iff_projected [FiniteDimensional ℂ V] (T : V → Submodule ℂ V)
    (H : V →ₗ[ℂ] V) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t) :
    IsDiracFrenkelSolution T H a b ψ ψ' ↔
      ∀ t ∈ Icc a b, ψ' t = -(Complex.I • (T (ψ t)).starProjection (H (ψ t))) := by
  constructor
  · intro h t ht
    obtain ⟨-, hm, hDF⟩ := h t ht
    exact (diracFrenkel_iff_eq_projection _ H _ _).1 ⟨hm, hDF⟩
  · intro h t ht
    exact ⟨hderiv t ht, (diracFrenkel_iff_eq_projection _ H _ _).2 (h t ht)⟩

/-- **QD-04.3. Norm conservation.** For self-adjoint `H`, along a Dirac–Frenkel solution whose
state lies in its own tangent space (`ψ t ∈ T (ψ t)`), the norm is constant. -/
theorem norm_conserved (T : V → Submodule ℂ V) {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) {a b : ℝ}
    {ψ ψ' : ℝ → V} (hsol : IsDiracFrenkelSolution T H a b ψ ψ')
    (hψT : ∀ t ∈ Icc a b, ψ t ∈ T (ψ t)) :
    ∀ t ∈ Icc a b, ‖ψ t‖ = ‖ψ a‖ := by
  have hconst : ∀ t ∈ Icc a b, ⟪ψ t, ψ t⟫_ℂ = ⟪ψ a, ψ a⟫_ℂ := by
    refine const_of_hasDerivWithinAt_zero fun t ht => ?_
    obtain ⟨hd, hm, hDF⟩ := hsol t ht
    have hstat := ((mcLachlan_tfae (T (ψ t)) H (ψ := ψ t) hm).out 2 4).2 hDF
    have hre := re_inner_eq_zero_of_mcLachlanStationary _ hH (hψT t ht) hstat
    have h0 : ⟪ψ t, ψ' t⟫_ℂ + ⟪ψ' t, ψ t⟫_ℂ = 0 := by
      have hc : ⟪ψ' t, ψ t⟫_ℂ = (starRingEnd ℂ) ⟪ψ t, ψ' t⟫_ℂ := (inner_conj_symm _ _).symm
      rw [hc, Complex.add_conj, hre]
      simp
    simpa [h0] using hd.inner ℂ hd
  intro t ht
  have h := hconst t ht
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖ψ t‖ ^ 2 = ‖ψ a‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **QD-04.4. Energy conservation.** In finite dimension and for self-adjoint, time-independent
`H`, the energy `⟪ψ, H ψ⟫` is constant along every Dirac–Frenkel solution. -/
theorem energy_conserved [FiniteDimensional ℂ V] (T : V → Submodule ℂ V) {H : V →ₗ[ℂ] V}
    (hH : H.IsSymmetric) {a b : ℝ} {ψ ψ' : ℝ → V} (hsol : IsDiracFrenkelSolution T H a b ψ ψ') :
    ∀ t ∈ Icc a b, ⟪ψ t, H (ψ t)⟫_ℂ = ⟪ψ a, H (ψ a)⟫_ℂ := by
  refine const_of_hasDerivWithinAt_zero fun t ht => ?_
  obtain ⟨hd, hm, hDF⟩ := hsol t ht
  have hact := ((mcLachlan_tfae (T (ψ t)) H (ψ := ψ t) hm).out 3 4).2 hDF
  have hre := re_inner_H_eq_zero_of_actionStationary _ H hm hact
  have hHd : HasDerivWithinAt (fun s => H (ψ s)) (H (ψ' t)) (Icc a b) t := by
    have h := ((LinearMap.toContinuousLinearMap H).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt t hd
    simp only [ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap'] at h
    exact h
  have h0 : ⟪ψ t, H (ψ' t)⟫_ℂ + ⟪ψ' t, H (ψ t)⟫_ℂ = 0 := by
    have hc : ⟪ψ' t, H (ψ t)⟫_ℂ = (starRingEnd ℂ) ⟪H (ψ t), ψ' t⟫_ℂ := (inner_conj_symm _ _).symm
    rw [← hH (ψ t) (ψ' t), hc, Complex.add_conj, hre]
    simp
  simpa [h0] using hd.inner ℂ hHd

/-- **QD-04.5. Linear (Galerkin) variational space.** In finite dimension, for a fixed complex
subspace `W` used as the tangent space everywhere, a Dirac–Frenkel solution that starts in `W`
stays in `W`, and for self-adjoint `H` its norm is constant. -/
theorem galerkin_mem_and_norm_conserved [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hsol : IsDiracFrenkelSolution (fun _ => W) H a b ψ ψ') (h0 : ψ a ∈ W) :
    ∀ t ∈ Icc a b, ψ t ∈ W ∧ ‖ψ t‖ = ‖ψ a‖ := by
  set P : V →L[ℂ] V := W.starProjection
  have hconst : ∀ t ∈ Icc a b, ψ t - P (ψ t) = ψ a - P (ψ a) := by
    refine const_of_hasDerivWithinAt_zero fun t ht => ?_
    obtain ⟨hd, hm, -⟩ := hsol t ht
    have hPd : HasDerivWithinAt (fun s => P (ψ s)) (P (ψ' t)) (Icc a b) t :=
      (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hP : P (ψ' t) = ψ' t := Submodule.starProjection_eq_self_iff.2 hm
    have h := hd.sub hPd
    rw [hP, sub_self] at h
    exact h
  have hmem : ∀ t ∈ Icc a b, ψ t ∈ W := by
    intro t ht
    have h := hconst t ht
    rw [Submodule.starProjection_eq_self_iff.2 h0, sub_self, sub_eq_zero] at h
    rw [h]
    exact W.starProjection_apply_mem _
  intro t ht
  exact ⟨hmem t ht, norm_conserved (fun _ => W) hH hsol hmem t ht⟩

/-- **QD-04.6. Full tangent space: the Schrödinger equation.** When the tangent space is the whole
space, a curve with derivative `ψ'` on `[a, b]` is a Dirac–Frenkel solution iff it solves the
Schrödinger equation `ψ' t = −i H ψ t`. -/
theorem isDiracFrenkelSolution_top_iff (H : V →ₗ[ℂ] V) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t) :
    IsDiracFrenkelSolution (fun _ => ⊤) H a b ψ ψ' ↔
      ∀ t ∈ Icc a b, ψ' t = -(Complex.I • H (ψ t)) := by
  constructor
  · intro h t ht
    obtain ⟨-, -, hDF⟩ := h t ht
    exact (diracFrenkel_top_iff H _ _).1 hDF
  · intro h t ht
    exact ⟨hderiv t ht, Submodule.mem_top, (diracFrenkel_top_iff H _ _).2 (h t ht)⟩

/-- **QD-04.7. The QD-01 propagator gives Dirac–Frenkel solutions.** In finite dimension, if `U` is
the propagator of `i U' = H U` on `[0, 1]` for a constant `H` (`QM.Finite.IsPropagator` with
`ε = 1`), then `s ↦ U s ψ₀` is a Dirac–Frenkel solution on `[0, 1]` for the whole space as tangent
space, with velocity `−i H (U s ψ₀)`. -/
theorem propagator_isDiracFrenkelSolution [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    {U : ℝ → V →L[ℂ] V} (hU : QM.Finite.IsPropagator (fun _ => H) 1 U) (ψ₀ : V) :
    IsDiracFrenkelSolution (fun _ => ⊤) (H : V →ₗ[ℂ] V) 0 1 (fun s => U s ψ₀)
      (fun s => -(Complex.I • H (U s ψ₀))) := by
  intro s hs
  refine ⟨?_, Submodule.mem_top, (diracFrenkel_top_iff _ _ _).2 rfl⟩
  have h := ((ContinuousLinearMap.apply ℂ V ψ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
    s (hU.2 s hs)
  simp at h
  exact h

end Coelestis.QuantumDynamics
