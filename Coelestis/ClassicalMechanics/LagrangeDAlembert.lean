import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# CM-04 · Lagrange's equations from d'Alembert's principle (holonomic constraints)

**Theory.** `N` point particles with masses `mᵢ` move in physical space `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`). Holonomic (possibly time-dependent) constraints are described by a
parametrisation of the allowed configurations by `k` generalised coordinates,
`rᵢ = rᵢ(q, t)` with `q ∈ ℝᵏ` (`Fin k → ℝ`). Along a motion `q(t)` the particle positions are
`rᵢ(q(t), t)`.

* Velocity as a function of `(q, q̇, t)`: `ṙᵢ(q, q̇, t) = Σⱼ (∂rᵢ/∂qⱼ) q̇ⱼ + ∂rᵢ/∂t`
  (`constrainedVelocity`, written with the Fréchet derivative in `q` applied to `q̇`).
* Kinetic energy `T(q, q̇, t) = ½ Σᵢ mᵢ |ṙᵢ(q, q̇, t)|²` (`constrainedKineticEnergy`).
* Generalised force `Qⱼ = Σᵢ Fᵢ · ∂rᵢ/∂qⱼ` (`generalizedForce`).
* d'Alembert's principle (`DAlembertPrinciple`): the applied forces minus the inertial forces do
  no work in any virtual displacement compatible with the constraints at fixed time,
  `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · ∂rᵢ/∂qⱼ = 0` for every `j`; equivalently (`dAlembert_iff_virtualWork`)
  `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · δrᵢ = 0` for every `δrᵢ = (∂rᵢ/∂q) δq`.
* Lagrange's equations (`LagrangeEquations`): `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for every `j`.

**Results.**
1. The true velocity `d/dt rᵢ(q(t), t)` is `ṙᵢ(q(t), q̇(t), t)` (`hasDerivAt_position`).
2. The two classical lemmas: `∂ṙᵢ/∂q̇ⱼ = ∂rᵢ/∂qⱼ` (`partialQDot_constrainedVelocity`, no hypotheses:
   `ṙ` is affine in `q̇` by definition) and `d/dt (∂rᵢ/∂qⱼ) = ∂ṙᵢ/∂qⱼ`
   (`hasDerivAt_constraintTangent`, from the symmetry of second derivatives of a `C²` map).
3. The key identity `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Σᵢ mᵢ r̈ᵢ · ∂rᵢ/∂qⱼ` (`lagrange_lhs_eq_inertia`),
   hence d'Alembert's principle holds at time `t` iff Lagrange's equations hold at `t`
   (`dAlembert_iff_lagrange`).
4. For potential forces `Fᵢ = −∇ᵢ V(r, t)` (`particleGradient`: gradient in the `i`-th particle's
   position), `Qⱼ = −∂/∂qⱼ V(r(q, t), t)` (`generalizedForce_potential`), and Lagrange's equations
   are the Euler–Lagrange equations `d/dt ∂L/∂q̇ⱼ = ∂L/∂qⱼ` of `L = T − V(r(q, t), t)`
   (`lagrange_iff_eulerLagrange`, `dAlembert_iff_eulerLagrange`).

**Regularity hypotheses (explicit).** Each map `(q, t) ↦ rᵢ(q, t)` on `ℝᵏ × ℝ` is `C²`
(`ContDiff ℝ 2`); the motion `t ↦ q(t)` is `C²`; for the potential case, `x ↦ V(x, t)` is
differentiable at the configuration `r(q(t), t)`. Lemma 1 needs only differentiability at the point.
Masses are arbitrary reals: positivity is not needed for these identities. All equations are
pointwise in time; "for all `t`" versions follow by quantifying.
Partial derivatives in generalised coordinates are Fréchet derivatives along coordinate directions,
`∂f/∂qⱼ = D_q f · eⱼ` (`partialQ`, `partialQDot`); `d/dt` is `deriv` along the motion and the
acceleration is `r̈ᵢ = deriv (deriv (s ↦ rᵢ(q(s), s)))`.

**Not covered.** That the `∂rᵢ/∂qⱼ` span the tangent space of the constraint manifold (the
parametrisation is not assumed to be an immersion; d'Alembert's principle is stated for the
virtual displacements it generates, which is the textbook form); constraint manifolds given
implicitly by equations `f(r, t) = 0`, or covered by several charts; nonholonomic constraints and
Lagrange multipliers; velocity-dependent (generalised) potentials such as the Lorentz force;
existence and uniqueness of motions; the variational principle (Hamilton's principle is CM-06).

**Proof sketch.** Write `R(q, t) = r(q, t)` and `DR` for its derivative on `ℝᵏ × ℝ`; then
`ṙ = DR(q, t)(q̇, 1)` and `∂r/∂qⱼ = DR(q, t)(eⱼ, 0)`. Differentiating `t ↦ DR(q(t), t)(eⱼ, 0)` gives
`D²R((q̇, 1), (eⱼ, 0))`, while `∂ṙ/∂qⱼ = D²R((eⱼ, 0), (q̇, 1))`; these agree because `D²R` is
symmetric for `C²` maps. With `∂T/∂q̇ⱼ = Σ mᵢ ṙᵢ · ∂rᵢ/∂qⱼ` and `∂T/∂qⱼ = Σ mᵢ ṙᵢ · ∂ṙᵢ/∂qⱼ` the
product rule gives the key identity. For potential forces, the chain rule for `V(r(q, t), t)`
splits into the particle gradients.

Reused: Mathlib (`fderiv`, `deriv`, `ContDiff`, `IsSymmSndFDerivAt` via
`ContDiffAt.isSymmSndFDerivAt`, `gradient`, `EuclideanSpace`). No vendored library contains this
derivation (physlib `ClassicalMechanics` has the Euler–Lagrange operator and worked constrained
systems such as pendulums, but not d'Alembert's principle; lean-mechanics has none).

Catalogue: CM-04.
-/

open scoped InnerProductSpace

namespace Coelestis.ClassicalMechanics

variable {N k : ℕ}

/-- `∂rᵢ/∂qⱼ (q, t)`: the derivative of particle `i`'s position along generalised coordinate `j` at
fixed time. These span the virtual displacements compatible with the constraints. -/
noncomputable def constraintTangent (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q : Fin k → ℝ) (t : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q' => r i q' t) q (Pi.single j 1)

/-- Velocity of particle `i` as a function of `(q, q̇, t)`:
`ṙᵢ = (∂rᵢ/∂q) q̇ + ∂rᵢ/∂t = Σⱼ (∂rᵢ/∂qⱼ) q̇ⱼ + ∂rᵢ/∂t`. -/
noncomputable def constrainedVelocity (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q qdot : Fin k → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q' => r i q' t) q qdot + deriv (fun t' => r i q t') t

section partials

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `∂f/∂qⱼ (q, q̇, t)` for a function `f(q, q̇, t)` of generalised coordinates, velocities and
time. -/
noncomputable def partialQ (f : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → X) (q qdot : Fin k → ℝ) (t : ℝ)
    (j : Fin k) : X :=
  fderiv ℝ (fun q' => f q' qdot t) q (Pi.single j 1)

/-- `∂f/∂q̇ⱼ (q, q̇, t)` for a function `f(q, q̇, t)`. -/
noncomputable def partialQDot (f : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → X) (q qdot : Fin k → ℝ)
    (t : ℝ) (j : Fin k) : X :=
  fderiv ℝ (fun qdot' => f q qdot' t) qdot (Pi.single j 1)

end partials

/-- Kinetic energy in generalised coordinates, `T(q, q̇, t) = ½ Σᵢ mᵢ |ṙᵢ(q, q̇, t)|²`. -/
noncomputable def constrainedKineticEnergy (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (q qdot : Fin k → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∑ i, m i * ‖constrainedVelocity r i q qdot t‖ ^ 2

/-- Generalised force `Qⱼ = Σᵢ Fᵢ · ∂rᵢ/∂qⱼ` of applied forces `Fᵢ` at configuration `q`, time `t`. -/
noncomputable def generalizedForce (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : Fin k → ℝ) (t : ℝ) (j : Fin k) : ℝ :=
  ∑ i, ⟪F i, constraintTangent r i q t j⟫_ℝ

/-- **d'Alembert's principle** at time `t` for the motion `q(·)` and applied forces `Fᵢ` (their
values at time `t`): `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · ∂rᵢ/∂qⱼ = 0` for every generalised coordinate `j`, where
`r̈ᵢ` is the second time derivative of `s ↦ rᵢ(q(s), s)`. -/
def DAlembertPrinciple (m : Fin N → ℝ) (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) : Prop :=
  ∀ j, ∑ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
    constraintTangent r i (q t) t j⟫_ℝ = 0

/-- **Lagrange's equations** at time `t`: `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for every `j`, with `T` and
its partial derivatives evaluated along `(q(t), q̇(t), t)`. -/
def LagrangeEquations (m : Fin N → ℝ) (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) : Prop :=
  ∀ j, deriv (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) t -
      partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j =
    generalizedForce r F (q t) t j

/-- **Euler–Lagrange equations** of a Lagrangian `L(q, q̇, t)` at time `t`:
`d/dt ∂L/∂q̇ⱼ = ∂L/∂qⱼ` for every `j`, along `(q(t), q̇(t), t)`. -/
def EulerLagrangeEquations (L : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → ℝ) (q : ℝ → Fin k → ℝ) (t : ℝ) :
    Prop :=
  ∀ j, deriv (fun s => partialQDot L (q s) (deriv q s) s j) t = partialQ L (q t) (deriv q t) t j

/-- `∇ᵢ V(x, t)`: the gradient of a potential `V(x₁, …, x_N, t)` with respect to the position of
particle `i`, the others held fixed. -/
noncomputable def particleGradient (V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  gradient (fun y => V (Function.update x i y) t) (x i)

/-- Lagrangian in generalised coordinates, `L(q, q̇, t) = T(q, q̇, t) − V(r(q, t), t)`. -/
noncomputable def constrainedLagrangian (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ) (q qdot : Fin k → ℝ) (t : ℝ) : ℝ :=
  constrainedKineticEnergy m r q qdot t - V (fun i => r i q t) t

/-! ### Auxiliary lemmas (proof file only) -/

section helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem fderiv_slice_fst {R : (Fin k → ℝ) × ℝ → X} {q : Fin k → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R (q, t)) :
    fderiv ℝ (fun q' => R (q', t)) q = (fderiv ℝ R (q, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ) :=
  (hR.hasFDerivAt.comp q (hasFDerivAt_prodMk_left q t)).fderiv

private theorem deriv_slice_snd {R : (Fin k → ℝ) × ℝ → X} {q : Fin k → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R (q, t)) :
    deriv (fun t' => R (q, t')) t = fderiv ℝ R (q, t) (0, 1) := by
  have := (hR.hasFDerivAt.comp t (hasFDerivAt_prodMk_right q t)).hasDerivAt.deriv
  simpa [Function.comp_def] using this

end helpers

/-- `ṙᵢ(q, q̇, t) = DR(q, t)(q̇, 1)`. -/
private theorem constrainedVelocity_eq {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {i : Fin N} {q qdot : Fin k → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q, t)) :
    constrainedVelocity r i q qdot t =
      fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q, t) (qdot, 1) := by
  have h1 := fderiv_slice_fst hR
  have h2 := deriv_slice_snd hR
  simp only at h1 h2
  rw [constrainedVelocity, h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ← map_add, Prod.mk_add_mk]
  simp

/-- `∂rᵢ/∂qⱼ (q, t) = DR(q, t)(eⱼ, 0)`. -/
private theorem constraintTangent_eq {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {i : Fin N} {q : Fin k → ℝ} {t : ℝ} {j : Fin k}
    (hR : DifferentiableAt ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q, t)) :
    constraintTangent r i q t j =
      fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q, t) (Pi.single j 1, 0) := by
  have h1 := fderiv_slice_fst hR
  simp only at h1
  rw [constraintTangent, h1]
  simp

/-- `q ↦ ṙᵢ(q, q̇, t)` has derivative `w ↦ D²R(q, t)(w, 0)(q̇, 1)`. -/
private theorem hasFDerivAt_velocity_q
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin N}
    (hR : ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) (q qdot : Fin k → ℝ) (t : ℝ) :
    HasFDerivAt (fun q' => constrainedVelocity r i q' qdot t)
      (ContinuousLinearMap.flip ((fderiv ℝ (fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
        (q, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) (qdot, 1)) q := by
  have hdiff := hR.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) :=
    (hR.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun q' => constrainedVelocity r i q' qdot t) =
      fun q' => fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q', t) (qdot, 1) :=
    funext fun q' => constrainedVelocity_eq (hdiff _)
  rw [hfun]
  have h1 : HasFDerivAt (fun q' => fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q', t))
      ((fderiv ℝ (fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) (q, t)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)) q :=
    HasFDerivAt.comp (f := fun e => (e, t)) q (hD (q, t)).hasFDerivAt (hasFDerivAt_prodMk_left q t)
  have := h1.clm_apply (hasFDerivAt_const ((qdot, (1:ℝ)) : (Fin k → ℝ) × ℝ) q)
  simpa using this

/-- Derivative of `½ Σᵢ mᵢ |gᵢ(y)|²`. -/
private theorem fderiv_halfMassNormSq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Fin N → ℝ) {g : Fin N → Y → EuclideanSpace ℝ (Fin 3)}
    {g' : Fin N → Y →L[ℝ] EuclideanSpace ℝ (Fin 3)} {y : Y} (hg : ∀ i, HasFDerivAt (g i) (g' i) y)
    (w : Y) :
    fderiv ℝ (fun y => (1 / 2) * ∑ i, m i * ‖g i y‖ ^ 2) y w = ∑ i, m i * ⟪g i y, g' i w⟫_ℝ := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ((hg i).norm_sq).const_mul (m i)).const_mul (1 / 2 : ℝ)
  rw [h.fderiv]
  simp [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `∂T/∂q̇ⱼ = Σᵢ mᵢ ṙᵢ · ∂rᵢ/∂qⱼ`. -/
private theorem partialQDot_kineticEnergy (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (q qdot : Fin k → ℝ) (t : ℝ)
    (j : Fin k) :
    partialQDot (constrainedKineticEnergy m r) q qdot t j =
      ∑ i, m i * ⟪constrainedVelocity r i q qdot t, constraintTangent r i q t j⟫_ℝ := by
  have hg : ∀ i, HasFDerivAt (fun qd' => constrainedVelocity r i q qd' t)
      (fderiv ℝ (fun q' => r i q' t) q) qdot :=
    fun i => (fderiv ℝ (fun q' => r i q' t) q).hasFDerivAt.add_const _
  exact fderiv_halfMassNormSq m hg _

/-- `∂T/∂qⱼ = Σᵢ mᵢ ṙᵢ · ∂ṙᵢ/∂qⱼ`. -/
private theorem partialQ_kineticEnergy (m : Fin N → ℝ)
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) (q qdot : Fin k → ℝ) (t : ℝ)
    (j : Fin k) :
    partialQ (constrainedKineticEnergy m r) q qdot t j =
      ∑ i, m i * ⟪constrainedVelocity r i q qdot t,
        partialQ (constrainedVelocity r i) q qdot t j⟫_ℝ := by
  unfold partialQ constrainedKineticEnergy
  rw [fderiv_halfMassNormSq m (fun i => hasFDerivAt_velocity_q (hR i) q qdot t)]
  simp only [(hasFDerivAt_velocity_q (hR _) q qdot t).fderiv]

/-! ### Kinematics: the two classical lemmas -/

/-- **True velocity.** If `(q, t) ↦ rᵢ(q, t)` is differentiable at `(q(t), t)` and `q` is
differentiable at `t`, then `d/dt rᵢ(q(t), t) = ṙᵢ(q(t), q̇(t), t)`. -/
theorem hasDerivAt_position {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin N}
    {q : ℝ → Fin k → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s => r i (q s) s) (constrainedVelocity r i (q t) (deriv q t) t) t := by
  have hγ : HasDerivAt (fun s => (q s, s)) (deriv q t, (1:ℝ)) t :=
    hq.hasDerivAt.prodMk (hasDerivAt_id t)
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s => (q s, s)) t hR.hasFDerivAt hγ
  rw [constrainedVelocity_eq hR]
  exact h1

/-- **Cancellation of the dots**, `∂ṙᵢ/∂q̇ⱼ = ∂rᵢ/∂qⱼ`. -/
theorem partialQDot_constrainedVelocity (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q qdot : Fin k → ℝ) (t : ℝ) (j : Fin k) :
    partialQDot (constrainedVelocity r i) q qdot t j = constraintTangent r i q t j := by
  have h : HasFDerivAt (fun qd' => constrainedVelocity r i q qd' t)
      (fderiv ℝ (fun q' => r i q' t) q) qdot :=
    (fderiv ℝ (fun q' => r i q' t) q).hasFDerivAt.add_const _
  rw [partialQDot, h.fderiv, constraintTangent]

/-- **Interchange of `d/dt` and `∂/∂qⱼ`**, `d/dt (∂rᵢ/∂qⱼ (q(t), t)) = ∂ṙᵢ/∂qⱼ (q(t), q̇(t), t)`,
for a `C²` parametrisation and a motion differentiable at `t`. -/
theorem hasDerivAt_constraintTangent {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {i : Fin N} (hR : ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {q : ℝ → Fin k → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (j : Fin k) :
    HasDerivAt (fun s => constraintTangent r i (q s) s j)
      (partialQ (constrainedVelocity r i) (q t) (deriv q t) t j) t := by
  have hdiff := hR.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) :=
    (hR.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun s => constraintTangent r i (q s) s j) =
      fun s => fderiv ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q s, s) (Pi.single j 1, 0) :=
    funext fun s => constraintTangent_eq (hdiff _)
  rw [hfun, partialQ, (hasFDerivAt_velocity_q hR (q t) (deriv q t) t).fderiv]
  have hγ : HasDerivAt (fun s => (q s, s)) (deriv q t, (1:ℝ)) t :=
    hq.hasDerivAt.prodMk (hasDerivAt_id t)
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s => (q s, s)) t (hD (q t, t)).hasFDerivAt hγ
  have := h1.clm_apply
    (hasDerivAt_const t ((Pi.single j 1, 0) : (Fin k → ℝ) × ℝ))
  have hsymm := (hR.contDiffAt (x := (q t, t))).isSymmSndFDerivAt (by simp)
  refine this.congr_deriv ?_
  rw [map_zero, add_zero, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, hsymm.eq]

/-! ### Lagrange's equations from d'Alembert's principle -/

/-- **Key identity.** For a `C²` parametrisation and a `C²` motion,
`d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Σᵢ mᵢ r̈ᵢ · ∂rᵢ/∂qⱼ`. -/
theorem lagrange_lhs_eq_inertia {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) {q : ℝ → Fin k → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) (j : Fin k) :
    deriv (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) t -
        partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j =
      ∑ i, m i * ⟪deriv (deriv fun s => r i (q s) s) t, constraintTangent r i (q t) t j⟫_ℝ := by
  have hqd : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hderiv : ∀ i, deriv (fun s => r i (q s) s) =
      fun s => constrainedVelocity r i (q s) (deriv q s) s :=
    fun i => funext fun s => (hasDerivAt_position (((hR i).differentiable (by norm_num)) _) (hqd s)).deriv
  have hx2 : ∀ i, ContDiff ℝ (1 + 1) (fun s => r i (q s) s) := fun i =>
    (hR i).comp (hq.prodMk contDiff_id)
  have hv : ∀ i, DifferentiableAt ℝ (deriv fun s => r i (q s) s) t := fun i =>
    ((contDiff_succ_iff_deriv.mp (hx2 i)).2.2.differentiable (by norm_num)) t
  have hfun : (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) =
      fun s => ∑ i, m i * ⟪deriv (fun s => r i (q s) s) s, constraintTangent r i (q s) s j⟫_ℝ := by
    funext s
    rw [partialQDot_kineticEnergy]
    simp only [hderiv]
  have hD : HasDerivAt
      (fun s => ∑ i, m i * ⟪deriv (fun s => r i (q s) s) s, constraintTangent r i (q s) s j⟫_ℝ)
      (∑ i, m i * (⟪deriv (fun s => r i (q s) s) t,
          partialQ (constrainedVelocity r i) (q t) (deriv q t) t j⟫_ℝ +
        ⟪deriv (deriv fun s => r i (q s) s) t, constraintTangent r i (q t) t j⟫_ℝ)) t :=
    HasDerivAt.fun_sum fun i _ =>
      (((hv i).hasDerivAt).inner ℝ (hasDerivAt_constraintTangent (hR i) (hqd t) j)).const_mul (m i)
  rw [hfun, hD.deriv, partialQ_kineticEnergy m hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hderiv]
  ring

/-- **Virtual-work form.** d'Alembert's principle for the coordinate directions is equivalent to
`Σᵢ (Fᵢ − mᵢ r̈ᵢ) · δrᵢ = 0` for every virtual displacement `δrᵢ = (∂rᵢ/∂q) δq` tangent to the
constraints at fixed time. -/
theorem dAlembert_iff_virtualWork (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) :
    DAlembertPrinciple m r F q t ↔
      ∀ δq : Fin k → ℝ, ∑ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
        fderiv ℝ (fun q' => r i q' t) (q t) δq⟫_ℝ = 0 := by
  constructor
  · intro h δq
    have hδ : δq = ∑ j, δq j • (Pi.single j 1 : Fin k → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single δq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have : ∀ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
        fderiv ℝ (fun q' => r i q' t) (q t) δq⟫_ℝ = ∑ j, δq j *
          ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t, constraintTangent r i (q t) t j⟫_ℝ := by
      intro i
      conv_lhs => rw [hδ]
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, constraintTangent]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
  · intro h j
    exact h (Pi.single j 1)

/-- **Lagrange's equations (CM-04).** For a `C²` parametrisation of the holonomic constraints and a
`C²` motion, d'Alembert's principle holds at time `t` iff `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for all `j`. -/
theorem dAlembert_iff_lagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) {q : ℝ → Fin k → ℝ}
    (hq : ContDiff ℝ 2 q) (F : Fin N → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    DAlembertPrinciple m r F q t ↔ LagrangeEquations m r F q t := by
  have key : ∀ j, ∑ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
      constraintTangent r i (q t) t j⟫_ℝ = generalizedForce r F (q t) t j -
      (deriv (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) t -
        partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j) := by
    intro j
    rw [lagrange_lhs_eq_inertia hR hq, generalizedForce, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left, real_inner_smul_left]
  simp only [DAlembertPrinciple, LagrangeEquations, key]
  exact forall_congr' fun j => by constructor <;> intro h <;> linarith

/-! ### Potential forces: the Lagrangian `L = T − V` -/

/-- **Generalised force of a potential.** If `Fᵢ = −∇ᵢ V(r(q, t), t)` with `V(·, t)`
differentiable at `r(q, t)` and each `rᵢ(·, t)` differentiable at `q`, then
`Qⱼ = −∂/∂qⱼ V(r(q, t), t)`. -/
theorem generalizedForce_potential {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : Fin k → ℝ} {t : ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (fun q' => r i q' t) q)
    (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i q t)) (j : Fin k) :
    generalizedForce r (fun i => -particleGradient V (fun i => r i q t) t i) q t j =
      -fderiv ℝ (fun q' => V (fun i => r i q' t) t) q (Pi.single j 1) := by
  set x : Fin N → EuclideanSpace ℝ (Fin 3) := fun i => r i q t with hx
  have hgrad : ∀ i (w : EuclideanSpace ℝ (Fin 3)), ⟪particleGradient V x t i, w⟫_ℝ =
      fderiv ℝ (fun x => V x t) x (Pi.single i w) := by
    intro i w
    have hV' : HasFDerivAt (fun x => V x t) (fderiv ℝ (fun x => V x t) x)
        (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hV.hasFDerivAt
    have hcomp := hV'.comp (x i) (hasFDerivAt_update (𝕜 := ℝ) x (x i))
    rw [particleGradient, gradient, InnerProductSpace.toDual_symm_apply]
    rw [show (fun y => V (Function.update x i y) t) = (fun x => V x t) ∘ Function.update x i
      from rfl, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  have hpi : HasFDerivAt (fun q' => fun i => r i q' t)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (fun q' => r i q' t) q) q :=
    hasFDerivAt_pi.2 fun i => (hr i).hasFDerivAt
  have hc := hV.hasFDerivAt.comp q hpi
  rw [show (fun q' => V (fun i => r i q' t) t) = (fun x => V x t) ∘ (fun q' => fun i => r i q' t)
    from rfl, hc.fderiv, generalizedForce]
  simp only [inner_neg_left, Finset.sum_neg_distrib, hgrad, ← map_sum, Finset.univ_sum_single]
  rfl

/-- **Lagrange's equations are Euler–Lagrange equations.** For a `C²` parametrisation and forces
`Fᵢ = −∇ᵢ V` with `V(·, t)` differentiable at `r(q(t), t)`, Lagrange's equations at time `t` are
the Euler–Lagrange equations of `L = T − V(r(q, t), t)`. -/
theorem lagrange_iff_eulerLagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : ℝ → Fin k → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i (q t) t)) :
    LagrangeEquations m r (fun i => -particleGradient V (fun i => r i (q t) t) t i) q t ↔
      EulerLagrangeEquations (constrainedLagrangian m r V) q t := by
  have hdot : ∀ q₀ qd₀ s j, partialQDot (constrainedLagrangian m r V) q₀ qd₀ s j =
      partialQDot (constrainedKineticEnergy m r) q₀ qd₀ s j := by
    intro q₀ qd₀ s j
    simp only [partialQDot, constrainedLagrangian, fderiv_sub_const]
  have hr : ∀ i, DifferentiableAt ℝ (fun q' => r i q' t) (q t) := fun i =>
    DifferentiableAt.comp (f := fun e => (e, t)) (q t)
      (((hR i).differentiable (by norm_num)) (q t, t))
      (hasFDerivAt_prodMk_left (q t) t).differentiableAt
  have hT : DifferentiableAt ℝ (fun q' => constrainedKineticEnergy m r q' (deriv q t) t) (q t) := by
    unfold constrainedKineticEnergy
    refine (DifferentiableAt.fun_sum fun i _ => ?_).const_mul _
    exact ((hasFDerivAt_velocity_q (hR i) (q t) (deriv q t) t).differentiableAt.norm_sq ℝ).const_mul _
  have hVr : DifferentiableAt ℝ (fun q' => V (fun i => r i q' t) t) (q t) :=
    DifferentiableAt.comp (g := fun x => V x t) (q t) hV (differentiableAt_pi.2 hr)
  have hcoord : ∀ j, partialQ (constrainedLagrangian m r V) (q t) (deriv q t) t j =
      partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j -
        fderiv ℝ (fun q' => V (fun i => r i q' t) t) (q t) (Pi.single j 1) := by
    intro j
    simp only [partialQ, constrainedLagrangian]
    rw [fderiv_fun_sub hT hVr]
    rfl
  simp only [LagrangeEquations, EulerLagrangeEquations, hdot, hcoord,
    generalizedForce_potential hr hV]
  exact forall_congr' fun j => by constructor <;> intro h <;> linarith

/-- **d'Alembert ⇔ Euler–Lagrange for potential forces.** For a `C²` parametrisation, a `C²`
motion and `Fᵢ = −∇ᵢ V(r, t)` with `V(·, t)` differentiable at `r(q(t), t)`, d'Alembert's principle
at time `t` holds iff `q` satisfies the Euler–Lagrange equations of `L = T − V` at `t`. -/
theorem dAlembert_iff_eulerLagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : ℝ → Fin k → ℝ} (hq : ContDiff ℝ 2 q)
    {t : ℝ} (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i (q t) t)) :
    DAlembertPrinciple m r (fun i => -particleGradient V (fun i => r i (q t) t) t i) q t ↔
      EulerLagrangeEquations (constrainedLagrangian m r V) q t := by
  exact (dAlembert_iff_lagrange hR hq _ t).trans (lagrange_iff_eulerLagrange hR hV)

end Coelestis.ClassicalMechanics
