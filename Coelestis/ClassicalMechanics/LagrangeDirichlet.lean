import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CM-09 · Lagrange–Dirichlet stability theorem

**Theory.** A particle of mass `m > 0` moves in configuration space `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`, Euclidean norm) under a conservative force `−∇U` with potential
`U : ℝⁿ → ℝ`. In phase-space form the equation of motion `m q̈ = −∇U(q)` reads
`q̇ = p / m`, `ṗ = −∇U(q)` (`IsNewtonSolution`); the energy is
`H(q, p) = |p|² / (2m) + U(q)` (`mechanicalEnergy`).

**Results.**
1. `isNewtonSolution_of_newton`: a curve `q` with velocity `v = q̇` satisfying Newton's law
   `d/dt (m v) = −∇U(q)` gives a phase-space solution with momentum `p = m v` (for `m ≠ 0`).
2. `mechanicalEnergy_conserved`: along every solution, `H(q(t), p(t)) = H(q(0), p(0))` for all
   `t` (conservation of energy; proved, not assumed).
3. `exists_energy_gap`: if `U` is continuous with a strict local minimum at `q₀`, there is
   `r > 0` such that on every sphere `|q − q₀| = ρ` with `0 < ρ < r` the potential exceeds
   `U(q₀)` by a uniform gap `α > 0` (compactness of the sphere in finite dimension).
4. `lagrangeDirichlet_stable` (Lagrange–Dirichlet theorem): if `U` is differentiable with a strict
   local minimum at `q₀`, then the equilibrium `(q₀, 0)` is Lyapunov stable: for every `ε > 0`
   there is `δ > 0` such that every solution with `|q(0) − q₀| + |p(0)| < δ` satisfies
   `|q(t) − q₀| + |p(t)| < ε` for all `t ≥ 0`. `δ` depends only on `ε`, not on the solution.

**Assumptions (explicit).** `U` is differentiable on all of `ℝⁿ` (the catalogue asks for `C¹`;
differentiability suffices and is weaker). The strict local minimum is
`∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x`: `U(x) > U(q₀)` for all `x ≠ q₀` near `q₀`. Solutions are
differentiable curves defined for all real times; their existence is a hypothesis of the
theorem (any solution that exists is covered), not something proved here.

**Not covered.** Existence or uniqueness of solutions (no Picard–Lindelöf; `∇U` need not be
Lipschitz); asymptotic stability (false for conservative systems) and the converse (instability
at a non-minimum, Lyapunov–Chetaev); position-dependent mass matrices `½ q̇ᵀ M(q) q̇` and
holonomically constrained systems in generalised coordinates (CM-04 supplies Lagrange's
equations but is not used: the theorem is stated directly for Newton's law in ℝⁿ); several
particles with different masses (these reduce to this form after mass-weighting coordinates,
which is not formalised); manifolds; degenerate (non-strict) minima.

**Proof sketch.** Energy: `d/dt H = ⟨p, ṗ⟩ / m + DU(q) q̇ = −⟨p, ∇U⟩ / m + ⟨∇U, p⟩ / m = 0`.
Stability: take `ρ ≤ ε/2` inside the strict-minimum ball and the gap `α` on the sphere of radius
`ρ`; choose `δ` so that the initial energy is below `U(q₀) + β`, `β = min(α, (ε/2)² / (2m))`.
If `|q(t) − q₀|` reached `ρ`, by the intermediate value theorem some `s ∈ [0, t]` has
`|q(s) − q₀| = ρ`, so `H ≥ U(q(s)) ≥ U(q₀) + α`, contradicting conservation. Inside the ball
`U(q(t)) ≥ U(q₀)`, so `|p(t)|² / (2m) < β` gives `|p(t)| < ε/2`.

Reused: Mathlib only (`EuclideanSpace`, `gradient`, `HasDerivAt.norm_sq`,
`IsCompact.exists_isMinOn`, `isCompact_sphere`, `intermediate_value_Icc`,
`is_const_of_deriv_eq_zero`). The vendored lean-mechanics subset (Noether, Hamiltonian,
SmallOscillations, …) contains no Lagrange–Dirichlet theorem (SmallOscillations only proves
`ω² > 0` for a positive-definite stiffness matrix in the linearised system); the upstream
lean-mechanics module listed in the census is not vendored. CM-07's `naturalHamiltonian` uses
`Fin n → ℝ` with dot products, so the Euclidean-norm form is stated here directly.

Catalogue: CM-09.
-/

open scoped InnerProductSpace Topology

namespace Coelestis.ClassicalMechanics

variable {n : ℕ}

/-- Mechanical energy `H(q, p) = |p|² / (2m) + U(q)` of a particle of mass `m` at position `x`
with momentum `p`. -/
noncomputable def mechanicalEnergy (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + U x

/-- `(q, p)` solves Newton's equation `m q̈ = −∇U(q)` in phase-space form:
`q̇ = p / m` and `ṗ = −∇U(q)` at every time `t`. -/
def IsNewtonSolution (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, HasDerivAt q ((1 / m) • p t) t ∧ HasDerivAt p (-gradient U (q t)) t

/-- Newton's law `d/dt (m q̇) = −∇U(q)` for a curve `q` with velocity `v` gives a phase-space
solution with momentum `p = m v`. -/
theorem isNewtonSolution_of_newton {m : ℝ} (hm : m ≠ 0) {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin n)} (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt (fun s => m • v s) (-gradient U (q t)) t) :
    IsNewtonSolution m U q (fun t => m • v t) := by
  intro t
  refine ⟨?_, hv t⟩
  rw [smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]
  exact hq t

/-- Conservation of energy along every solution. -/
theorem mechanicalEnergy_conserved {m : ℝ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q p : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsNewtonSolution m U q p) (t : ℝ) :
    mechanicalEnergy m U (q t) (p t) = mechanicalEnergy m U (q 0) (p 0) := by
  have hderiv : ∀ s, HasDerivAt (fun s => mechanicalEnergy m U (q s) (p s)) 0 s := by
    intro s
    obtain ⟨hq, hp⟩ := hsol s
    have hK : HasDerivAt (fun s => ‖p s‖ ^ 2) (2 * ⟪p s, -gradient U (q s)⟫_ℝ) s := by
      simpa using hp.norm_sq
    have hUq : HasDerivAt (fun s => U (q s)) ⟪gradient U (q s), (1 / m) • p s⟫_ℝ s := by
      have h1 := (hU (q s)).hasFDerivAt.comp_hasDerivAt s hq
      have h2 : ⟪gradient U (q s), (1 / m) • p s⟫_ℝ = fderiv ℝ U (q s) ((1 / m) • p s) := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      rw [h2]; exact h1
    have := (hK.div_const (2 * m)).add hUq
    convert this using 1
    · rfl
    rw [inner_neg_right, inner_smul_right, real_inner_comm]
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
      ring
  exact is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0

private theorem ball_of_strictLocalMin {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n)} (hmin : ∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x) :
    ∃ r > 0, ∀ x, dist x q₀ < r → x ≠ q₀ → U q₀ < U x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  exact ⟨r, hr, fun x hx hne => hball hx hne⟩

/-- Energy gap: near a strict local minimum, `U` exceeds `U(q₀)` by a uniform `α > 0` on every
small sphere around `q₀`. -/
theorem exists_energy_gap {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Continuous U)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hmin : ∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x) :
    ∃ r > 0, ∀ ρ, 0 < ρ → ρ < r → ∃ α > 0, ∀ x, dist x q₀ = ρ → U q₀ + α ≤ U x := by
  obtain ⟨r, hr, hball⟩ := ball_of_strictLocalMin hmin
  refine ⟨r, hr, fun ρ hρ hρr => ?_⟩
  rcases (Metric.sphere q₀ ρ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have hmem : x ∈ Metric.sphere q₀ ρ := Metric.mem_sphere.mpr hx
    rw [hemp] at hmem
    exact hmem.elim
  · obtain ⟨x₀, hx₀, hmin'⟩ := (isCompact_sphere q₀ ρ).exists_isMinOn hne hU.continuousOn
    have hd : dist x₀ q₀ = ρ := Metric.mem_sphere.mp hx₀
    have hx₀ne : x₀ ≠ q₀ := by
      intro h
      rw [h, dist_self] at hd
      linarith
    have hlt : U q₀ < U x₀ := hball x₀ (by rw [hd]; exact hρr) hx₀ne
    refine ⟨U x₀ - U q₀, by linarith, fun x hx => ?_⟩
    have := hmin' (Metric.mem_sphere.mpr hx)
    simp only [Set.mem_ofPred_eq] at this
    linarith

/-- **Lagrange–Dirichlet theorem.** A strict local minimum `q₀` of the potential is a Lyapunov
stable equilibrium: small initial displacement and momentum stay small for all `t ≥ 0`. -/
theorem lagrangeDirichlet_stable {m : ℝ} (hm : 0 < m) {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x) :
    ∀ ε > 0, ∃ δ > 0, ∀ q p : ℝ → EuclideanSpace ℝ (Fin n), IsNewtonSolution m U q p →
      ‖q 0 - q₀‖ + ‖p 0‖ < δ → ∀ t, 0 ≤ t → ‖q t - q₀‖ + ‖p t‖ < ε := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := ball_of_strictLocalMin hmin
  obtain ⟨r', hr', hgap⟩ := exists_energy_gap hU.continuous hmin
  set ρ := min (ε / 2) (min r r' / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by have := lt_min hr hr'; linarith)
  have hρε : ρ ≤ ε / 2 := min_le_left _ _
  have hρr : ρ < r := lt_of_le_of_lt (min_le_right _ _)
    (by have := min_le_left r r'; have := lt_min hr hr'; linarith)
  have hρr' : ρ < r' := lt_of_le_of_lt (min_le_right _ _)
    (by have := min_le_right r r'; have := lt_min hr hr'; linarith)
  obtain ⟨α, hα, hgapρ⟩ := hgap ρ hρ hρr'
  set β := min α ((ε / 2) ^ 2 / (2 * m)) with hβdef
  have hβ : 0 < β := lt_min hα (by positivity)
  have hβα : β ≤ α := min_le_left _ _
  have hβε : β ≤ (ε / 2) ^ 2 / (2 * m) := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuous_iff.mp hU.continuous q₀ (β / 2) (by positivity)
  have hmβ : 0 < Real.sqrt (m * β) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min (min δ₁ ρ) (Real.sqrt (m * β)), lt_min (lt_min hδ₁ hρ) hmβ, ?_⟩
  intro q p hsol h0 t ht
  have hq0 : ‖q 0 - q₀‖ < min (min δ₁ ρ) (Real.sqrt (m * β)) := by
    have := norm_nonneg (p 0); linarith
  have hp0 : ‖p 0‖ < min (min δ₁ ρ) (Real.sqrt (m * β)) := by
    have := norm_nonneg (q 0 - q₀); linarith
  have hq0δ : ‖q 0 - q₀‖ < δ₁ := lt_of_lt_of_le hq0 ((min_le_left _ _).trans (min_le_left _ _))
  have hq0ρ : ‖q 0 - q₀‖ < ρ := lt_of_lt_of_le hq0 ((min_le_left _ _).trans (min_le_right _ _))
  have hp0s : ‖p 0‖ < Real.sqrt (m * β) := lt_of_lt_of_le hp0 (min_le_right _ _)
  have hU0 : U (q 0) < U q₀ + β / 2 := by
    have := hcont (q 0) (by rw [dist_eq_norm]; exact hq0δ)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hK0 : ‖p 0‖ ^ 2 / (2 * m) < β / 2 := by
    have hsq : ‖p 0‖ ^ 2 < m * β := (Real.lt_sqrt (norm_nonneg _)).mp hp0s
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hE : ∀ s, mechanicalEnergy m U (q s) (p s) < U q₀ + β := by
    intro s
    rw [mechanicalEnergy_conserved hU hsol s, mechanicalEnergy]
    linarith
  have hcontq : Continuous q :=
    continuous_iff_continuousAt.2 fun s => (hsol s).1.continuousAt
  have hconf : ‖q t - q₀‖ < ρ := by
    by_contra hge
    push Not at hge
    have hcf : ContinuousOn (fun s => ‖q s - q₀‖) (Set.Icc 0 t) :=
      ((hcontq.sub continuous_const).norm).continuousOn
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcf ⟨hq0ρ.le, hge⟩
    have hgs := hgapρ (q s) (by rw [dist_eq_norm]; exact hs)
    have hEs := hE s
    rw [mechanicalEnergy] at hEs
    have : 0 ≤ ‖p s‖ ^ 2 / (2 * m) := by positivity
    linarith
  have hUt : U q₀ ≤ U (q t) := by
    by_cases heq : q t = q₀
    · rw [heq]
    · exact (hball (q t) (by rw [dist_eq_norm]; linarith) heq).le
  have hpt : ‖p t‖ < ε / 2 := by
    have hEt := hE t
    rw [mechanicalEnergy] at hEt
    have h1 : ‖p t‖ ^ 2 / (2 * m) < (ε / 2) ^ 2 / (2 * m) := by linarith
    have h2 : ‖p t‖ ^ 2 < (ε / 2) ^ 2 := by
      have := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * m)).mp h1
      exact this
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  linarith

end Coelestis.ClassicalMechanics
