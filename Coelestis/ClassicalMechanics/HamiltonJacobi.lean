import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# CM-08 · Hamilton–Jacobi equation and Jacobi's theorem on complete integrals

**Setting (finite-dimensional, time-dependent).** Positions `q`, momenta `p` and parameters `α`
all live in `ℝⁿ` (`Fin n → ℝ`). A Hamiltonian is any function `H(q, p, t)`; a generating function
is any function `S(q, α, t)`. Partial derivatives are Fréchet derivatives along coordinate
directions, `(∇_q S)ᵢ = D(S(·, α, t))(q) eᵢ` (`gradFst`), `(∇_α S)ⱼ = D(S(q, ·, t))(α) eⱼ`
(`gradSnd`), `∂S/∂t` (`timeDeriv`). The same `gradFst`/`gradSnd` applied to `H` give `∂H/∂q` and
`∂H/∂p`. The mixed Hessian is the `n × n` matrix `(∂²S/∂qᵢ∂αⱼ)` (`mixedHessian`).

**Hamilton–Jacobi equation.** `∂S/∂t (q, α, t) + H(q, ∇_q S(q, α, t), t) = 0`.

**Complete integral** (`IsCompleteIntegral H S`): `S` is jointly `C²` in `(q, α, t)`, solves the
Hamilton–Jacobi equation for every `q`, `α`, `t`, and its mixed Hessian `∂²S/∂q∂α` is invertible
everywhere (determinant `≠ 0`).

**Results.**
1. `hamiltonJacobi_action` (the action companion): if `S(·, α, ·)` is differentiable and solves the
   Hamilton–Jacobi equation for one fixed `α`, then along *any* differentiable curve `q(t)`, with
   `p(t) := ∇_q S(q(t), α, t)`,
   `d/dt S(q(t), α, t) = p(t) · q̇(t) − H(q(t), p(t), t)`.
   Along trajectories of result 2, `p · q̇ − H` is the phase-space action density. Thus, on any
   interval from `t₀` to `t`, `S(q(t), α, t) − S(q(t₀), α, t₀)` is the corresponding action integral;
   identifying `S` itself with the action requires a chosen reference value.
2. `jacobi_hamilton` (Jacobi's theorem): let `S` be a complete integral and `H` differentiable
   (jointly in `(q, p, t)`). If `q(t)` is a differentiable curve along which
   `∇_α S(q(t), α, t) = β` is constant, then `q(t)` together with
   `p(t) := ∇_q S(q(t), α, t)` solves Hamilton's equations
   `q̇ = ∂H/∂p (q, p, t)`, `ṗ = −∂H/∂q (q, p, t)` at every time.

**Assumptions (explicit).** Joint `C²` regularity of `S`, joint differentiability of `H` (weaker
than the usual `C¹`/`C²`), the invertibility of the mixed Hessian and the existence of the curve
`q(t)` are hypotheses. The curve is required to be defined and differentiable for all real `t`.

**Not covered.** The construction of `q(t)` from `(α, β)` by the implicit function theorem
(here the existence of the curve is a hypothesis; invertibility of the mixed Hessian is what makes
it exist locally); existence of complete integrals for general Hamiltonians; local versions on open subsets of phase space;
separation of variables; canonical transformations and the symplectic/manifold formulation;
Hamilton's characteristic function for autonomous systems; the converse statement that every
solution of Hamilton's equations arises this way.

**Proof sketch.** Differentiate the Hamilton–Jacobi equation in `αⱼ` and in `qₖ` (chain rule) and
differentiate `∇_α S` and `∇_q S` along the curve. Symmetry of second derivatives (Schwarz, `S`
is `C²`) turns the first pair into `Σᵢ (q̇ − ∂H/∂p)ᵢ ∂²S/∂qᵢ∂αⱼ = 0`, so `q̇ = ∂H/∂p` by the
invertibility of the mixed Hessian; the second pair then gives `ṗ = −∂H/∂q`.

Catalogue: CM-08.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : ℕ}

/-- Coordinate gradient in the first vector slot: `(∇₁F)ᵢ (x, y, t) = D(F(·, y, t))(x) eᵢ`.
For `S(q, α, t)` this is `∇_q S`; for `H(q, p, t)` it is `∂H/∂q`. -/
noncomputable def gradFst (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun i => fderiv ℝ (fun x' => F x' y t) x (Pi.single i 1)

/-- Coordinate gradient in the second vector slot: `(∇₂F)ⱼ (x, y, t) = D(F(x, ·, t))(y) eⱼ`.
For `S(q, α, t)` this is `∇_α S`; for `H(q, p, t)` it is `∂H/∂p`. -/
noncomputable def gradSnd (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun j => fderiv ℝ (fun y' => F x y' t) y (Pi.single j 1)

/-- Partial time derivative `∂F/∂t (x, y, t)`. -/
noncomputable def timeDeriv (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    ℝ :=
  deriv (fun t' => F x y t') t

/-- The mixed Hessian `(∂²S/∂qᵢ∂αⱼ)ᵢⱼ`: entry `(i, j)` is the derivative in `αⱼ` of `∂S/∂qᵢ`. -/
noncomputable def mixedHessian (S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q α : Fin n → ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun α' => gradFst S q α' t i) α (Pi.single j 1)

/-- `S(q, α, t)` is a **complete integral** of the Hamilton–Jacobi equation for `H(q, p, t)`:
`S` is jointly `C²`, satisfies `∂S/∂t + H(q, ∇_q S, t) = 0` for every `q`, `α`, `t`, and its mixed
Hessian `∂²S/∂q∂α` is invertible everywhere. -/
structure IsCompleteIntegral (H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => S x.1 x.2.1 x.2.2)
  hamiltonJacobi : ∀ q α t, timeDeriv S q α t + H q (gradFst S q α t) t = 0
  det_mixedHessian_ne_zero : ∀ q α t, (mixedHessian S q α t).det ≠ 0

/-! ### Auxiliary calculus lemmas -/

/-- A continuous linear functional on `ℝⁿ` is determined by its values on the coordinate basis. -/
private lemma clm_apply_eq_sum (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (b : Fin n → ℝ) :
    ℓ b = ∑ i, b i * ℓ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' b]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Partial derivative in the first slot via the joint derivative. -/
private lemma fderiv_slot₁ {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q α : Fin n → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2)
      (q, α, t)) (v : Fin n → ℝ) :
    fderiv ℝ (fun q' => G q' α t) q v =
      fderiv ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2) (q, α, t) (v, 0, 0) := by
  have hl : HasFDerivAt (fun q' : Fin n → ℝ => ((q', α, t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const _ _)
  have h2 := HasFDerivAt.comp q h.hasFDerivAt hl
  rw [show (fun q' => G q' α t) = (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2) ∘
    (fun q' : Fin n → ℝ => ((q', α, t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)) from rfl, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rfl

/-- Partial derivative in the second slot via the joint derivative. -/
private lemma fderiv_slot₂ {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q α : Fin n → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2)
      (q, α, t)) (v : Fin n → ℝ) :
    fderiv ℝ (fun α' => G q α' t) α v =
      fderiv ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2) (q, α, t) (0, v, 0) := by
  have hl : HasFDerivAt (fun α' : Fin n → ℝ => ((q, α', t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) α :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id α).prodMk (hasFDerivAt_const _ _))
  have h2 := HasFDerivAt.comp α h.hasFDerivAt hl
  rw [show (fun α' => G q α' t) = (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2) ∘
    (fun α' : Fin n → ℝ => ((q, α', t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)) from rfl, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]

/-- Partial time derivative via the joint derivative. -/
private lemma deriv_slot₃ {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q α : Fin n → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2)
      (q, α, t)) :
    deriv (fun t' => G q α t') t =
      fderiv ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => G x.1 x.2.1 x.2.2) (q, α, t) (0, 0, 1) := by
  have hl : HasDerivAt (fun t' : ℝ => ((q, α, t') : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))
      ((0, 0, 1) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) t :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _)
      (hasDerivAt_id t))
  exact (HasFDerivAt.comp_hasDerivAt t h.hasFDerivAt hl).deriv

/-- Derivative of `x ↦ L(x) w` for a differentiable family of functionals `L`. -/
private lemma hasFDerivAt_apply_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : X → X →L[ℝ] ℝ} {x : X} (hL : DifferentiableAt ℝ L x) (w : X) :
    HasFDerivAt (fun y => L y w) ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ L x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hL.hasFDerivAt

/-- **The action along a curve.** If `S(·, α, ·)` is differentiable and solves the Hamilton–Jacobi
equation for the fixed parameter `α`, then along any curve `q(t)` with velocity `v(t)`, and with
`p(t) = ∇_q S(q(t), α, t)`, the rate of change of `S` is `p · q̇ − H(q, p, t)`. -/
theorem hamiltonJacobi_action (H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (α : Fin n → ℝ)
    (hS : Differentiable ℝ (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2))
    (hHJ : ∀ q t, timeDeriv S q α t + H q (gradFst S q α t) t = 0)
    (q v : ℝ → Fin n → ℝ) (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => S (q s) α s)
      (gradFst S (q t) α t ⬝ᵥ v t - H (q t) (gradFst S (q t) α t) t) t := by
  have hc : HasDerivAt (fun s => ((q s, s) : (Fin n → ℝ) × ℝ)) (v t, 1) t :=
    HasDerivAt.prodMk (hq t) (hasDerivAt_id t)
  have h1 : HasDerivAt (fun s => S (q s) α s)
      (fderiv ℝ (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2) (q t, t) (v t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (hS _).hasFDerivAt hc
  have hq' : ∀ w, fderiv ℝ (fun q' => S q' α t) (q t) w =
      fderiv ℝ (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2) (q t, t) (w, 0) := by
    intro w
    have hl : HasFDerivAt (fun q' : Fin n → ℝ => ((q', t) : (Fin n → ℝ) × ℝ))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) (q t) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have h2 := HasFDerivAt.comp (q t) (hS _).hasFDerivAt hl
    rw [show (fun q' => S q' α t) = (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2) ∘
      (fun q' : Fin n → ℝ => ((q', t) : (Fin n → ℝ) × ℝ)) from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
  have ht' : timeDeriv S (q t) α t =
      fderiv ℝ (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2) (q t, t) (0, 1) := by
    have hl : HasDerivAt (fun t' : ℝ => ((q t, t') : (Fin n → ℝ) × ℝ)) ((0, 1) : (Fin n → ℝ) × ℝ) t :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id t)
    exact (HasFDerivAt.comp_hasDerivAt t (hS _).hasFDerivAt hl).deriv
  convert h1 using 1
  have hsplit : ((v t, 1) : (Fin n → ℝ) × ℝ) = (v t, 0) + (0, 1) := by simp
  rw [hsplit, map_add, ← hq', ← ht', clm_apply_eq_sum _ (v t)]
  have hT : timeDeriv S (q t) α t = -H (q t) (gradFst S (q t) α t) t := by
    linarith [hHJ (q t) t]
  rw [hT]
  simp only [dotProduct, gradFst]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
  ring

/-- **Jacobi's theorem (CM-08).** Let `S` be a complete integral of the Hamilton–Jacobi equation
for a differentiable Hamiltonian `H`. If a differentiable curve `q(t)` keeps
`∇_α S(q(t), α, t) = β` constant, then `(q(t), p(t))` with `p(t) = ∇_q S(q(t), α, t)` solves
Hamilton's equations `q̇ = ∂H/∂p`, `ṗ = −∂H/∂q` at every time. -/
theorem jacobi_hamilton {H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (hCI : IsCompleteIntegral H S)
    (hH : Differentiable ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => H x.1 x.2.1 x.2.2))
    (α β : Fin n → ℝ) (q : ℝ → Fin n → ℝ) (hq : Differentiable ℝ q)
    (hβ : ∀ t, gradSnd S (q t) α t = β) (t : ℝ) :
    HasDerivAt q (gradSnd H (q t) (gradFst S (q t) α t) t) t ∧
      HasDerivAt (fun s => gradFst S (q s) α s)
        (-gradFst H (q t) (gradFst S (q t) α t) t) t := by
  classical
  -- Joint regularity of `S` and symmetry of its second derivative.
  have hF2 := hCI.contDiff
  set F : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ := fun x => S x.1 x.2.1 x.2.2 with hFdef
  set Hu : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ := fun x => H x.1 x.2.1 x.2.2 with hHudef
  have hFd : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ F) := hF2.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ F) := hD1.differentiable (by norm_num)
  have hsymm : ∀ x, IsSymmSndFDerivAt ℝ F x := fun x =>
    hF2.contDiffAt.isSymmSndFDerivAt (by simp)
  have hgq : ∀ q' α' t', gradFst S q' α' t' =
      fun i => fderiv ℝ F (q', α', t') (Pi.single i 1, 0, 0) :=
    fun q' α' t' => funext fun i => fderiv_slot₁ (hFd _) _
  have hga : ∀ q' α' t', gradSnd S q' α' t' =
      fun j => fderiv ℝ F (q', α', t') (0, Pi.single j 1, 0) :=
    fun q' α' t' => funext fun j => fderiv_slot₂ (hFd _) _
  have htd : ∀ q' α' t', timeDeriv S q' α' t' = fderiv ℝ F (q', α', t') (0, 0, 1) :=
    fun q' α' t' => deriv_slot₃ (hFd _)
  set P : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → Fin n → ℝ :=
    fun y i => fderiv ℝ F y (Pi.single i 1, 0, 0) with hPdef
  set a := fderiv ℝ (fderiv ℝ F) (q t, α, t) with hadef
  set P0 := gradFst S (q t) α t with hP0def
  have hP0 : P (q t, α, t) = P0 := (hgq _ _ _).symm
  set dH := fderiv ℝ Hu (q t, P0, t) with hdHdef
  -- Differentiate the Hamilton–Jacobi equation in an arbitrary direction `w`.
  have hP : HasFDerivAt P (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.apply ℝ ℝ ((Pi.single i 1, 0, 0) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)).comp
        a) (q t, α, t) :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_apply_const (hDd _) _
  have hm := (hasFDerivAt_fst (p := ((q t, α, t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))).prodMk
    (hP.prodMk (hasFDerivAt_snd (p := ((q t, α, t) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))).snd)
  have hHd : DifferentiableAt ℝ Hu (q t, P0, t) := hH _
  have hHd' : DifferentiableAt ℝ Hu ((fun y : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      ((y.1, P y, y.2.2) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)) (q t, α, t)) := by
    simpa [hP0] using hHd
  have hG := (hasFDerivAt_apply_const (hDd (q t, α, t))
    ((0, 0, 1) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)).add (HasFDerivAt.comp (q t, α, t) hHd'.hasFDerivAt hm)
  have hG0 : HasFDerivAt (fun y : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      fderiv ℝ F y (0, 0, 1) + Hu (y.1, P y, y.2.2)) (0 : _ →L[ℝ] ℝ) (q t, α, t) := by
    apply (hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
    filter_upwards with y
    have := hCI.hamiltonJacobi y.1 y.2.1 y.2.2
    rw [htd, hgq] at this
    simpa [Hu, P] using this
  have hkey : ∀ w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ,
      a w (0, 0, 1) + dH (w.1, (fun i => a w (Pi.single i 1, 0, 0)), w.2.2) = 0 := by
    intro w
    have := congrArg (fun L => L w) (hG.unique hG0)
    simpa [hP0, dH, a] using this
  -- Linear-algebra bookkeeping for `dH` and `a`.
  have hdHp : ∀ b : Fin n → ℝ, dH (0, b, 0) = ∑ i, b i * gradSnd H (q t) P0 t i := by
    intro b
    have := clm_apply_eq_sum (dH.comp ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0))) b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradSnd, fderiv_slot₂ hHd]
  have hdHq : ∀ k, dH (Pi.single k 1, 0, 0) = gradFst H (q t) P0 t k := by
    intro k
    rw [gradFst, fderiv_slot₁ hHd]
  have haq : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) (b : Fin n → ℝ),
      a w (b, 0, 0) = ∑ i, b i * a w (Pi.single i 1, 0, 0) := by
    intro w b
    have := clm_apply_eq_sum ((a w).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at this
    exact this
  have hsym : ∀ v w, a v w = a w v := fun v w => (hsymm (q t, α, t)).eq v w
  -- Velocity of the configuration curve.
  set dq := deriv q t with hdqdef
  have hc : HasDerivAt (fun s => ((q s, α, s) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ))
      ((dq, 0, 1) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) t :=
    HasDerivAt.prodMk (hq t).hasDerivAt (HasDerivAt.prodMk (hasDerivAt_const _ _)
      (hasDerivAt_id t))
  have hsplit : ((dq, 0, 1) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) = (dq, 0, 0) + (0, 0, 1) := by
    simp
  -- Constancy of `∇_α S` along the curve.
  have hbeta : ∀ j, a (dq, 0, 1) (0, Pi.single j 1, 0) = 0 := by
    intro j
    have hd := HasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_apply_const (hDd (q t, α, t))
        ((0, Pi.single j 1, 0) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)) hc
    have hconst : (fun s => fderiv ℝ F (q s, α, s) (0, Pi.single j 1, 0)) = fun _ => β j := by
      funext s
      rw [← hβ s, hga]
    have hd' : HasDerivAt (fun s => fderiv ℝ F (q s, α, s) (0, Pi.single j 1, 0))
        (a (dq, 0, 1) (0, Pi.single j 1, 0)) t := by
      exact hd
    rw [hconst] at hd'
    exact hd'.unique (hasDerivAt_const _ _)
  -- The mixed Hessian in terms of `a`.
  have hM : ∀ i j, mixedHessian S (q t) α t i j = a (0, Pi.single j 1, 0) (Pi.single i 1, 0, 0) := by
    intro i j
    have hfun : (fun α' => gradFst S (q t) α' t i) =
        fun α' => fderiv ℝ F (q t, α', t) (Pi.single i 1, 0, 0) := by
      funext α'
      rw [hgq]
    have hA : HasFDerivAt (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
        fderiv ℝ F (x.1, x.2.1, x.2.2) (Pi.single i 1, 0, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((Pi.single i 1, 0, 0) :
          (Fin n → ℝ) × (Fin n → ℝ) × ℝ)).comp a) (q t, α, t) :=
      hasFDerivAt_apply_const (hDd _) _
    rw [mixedHessian, hfun,
      fderiv_slot₂ (G := fun q' α' t' => fderiv ℝ F (q', α', t') (Pi.single i 1, 0, 0))
        hA.differentiableAt, hA.fderiv]
    simp
  -- Step 1: `q̇ = ∂H/∂p`.
  have hvel : dq = gradSnd H (q t) P0 t := by
    have hzero : (dq - gradSnd H (q t) P0 t) ᵥ* mixedHessian S (q t) α t = 0 := by
      funext j
      have h1 := hbeta j
      rw [hsplit, map_add, add_apply, hsym (dq, 0, 0), hsym (0, 0, 1),
        haq] at h1
      have h2 := hkey (0, Pi.single j 1, 0)
      simp only at h2
      rw [hdHp] at h2
      simp only [vecMul, dotProduct, hM, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      have hc2 : ∑ i, gradSnd H (q t) P0 t i * a (0, Pi.single j 1, 0) (Pi.single i 1, 0, 0) =
          ∑ i, a (0, Pi.single j 1, 0) (Pi.single i 1, 0, 0) * gradSnd H (q t) P0 t i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    exact sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero (hCI.det_mixedHessian_ne_zero _ _ _)
      hzero)
  refine ⟨?_, ?_⟩
  · rw [← hvel]
    exact (hq t).hasDerivAt
  -- Step 2: `ṗ = −∂H/∂q`.
  · have hfun : (fun s => gradFst S (q s) α s) =
        fun s i => fderiv ℝ F (q s, α, s) (Pi.single i 1, 0, 0) := by
      funext s
      rw [hgq]
    rw [hfun]
    refine hasDerivAt_pi.2 fun k => ?_
    have hd := HasFDerivAt.comp_hasDerivAt t
      (hasFDerivAt_apply_const (hDd (q t, α, t))
        ((Pi.single k 1, 0, 0) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)) hc
    have hd' : HasDerivAt (fun s => fderiv ℝ F (q s, α, s) (Pi.single k 1, 0, 0))
        (a (dq, 0, 1) (Pi.single k 1, 0, 0)) t := hd
    refine hd'.congr_deriv ?_
    rw [ hsplit, map_add, add_apply, hsym (dq, 0, 0),
      hsym (0, 0, 1), haq]
    have h2 := hkey (Pi.single k 1, 0, 0)
    simp only at h2
    have hsplit2 : ((Pi.single k 1, fun i => a (Pi.single k 1, 0, 0) (Pi.single i 1, 0, 0), 0) :
        (Fin n → ℝ) × (Fin n → ℝ) × ℝ) =
        (Pi.single k 1, 0, 0) + (0, fun i => a (Pi.single k 1, 0, 0) (Pi.single i 1, 0, 0), 0) := by
      simp
    rw [hsplit2, map_add, hdHq, hdHp, ← hvel] at h2
    have hc2 : ∑ i, a (Pi.single k 1, 0, 0) (Pi.single i 1, 0, 0) * dq i =
        ∑ i, dq i * a (Pi.single k 1, 0, 0) (Pi.single i 1, 0, 0) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [Pi.neg_apply]
    linarith

/-- Free-particle Hamiltonian `p · p / (2m)`. -/
noncomputable def freeH (m : ℝ) (_q p : Fin n → ℝ) (_t : ℝ) : ℝ := (p ⬝ᵥ p) / (2 * m)

/-- Free-particle complete integral `α · q − (α · α) t / (2m)`. -/
noncomputable def freeS (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) : ℝ :=
  α ⬝ᵥ q - (α ⬝ᵥ α) * t / (2 * m)

private lemma hasFDerivAt_dot (c x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => c ⬝ᵥ y)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  have h : HasFDerivAt (fun y : Fin n → ℝ => ∑ i, c i * y i)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).const_mul (c i)
  exact h

private lemma dot_single (c : Fin n → ℝ) (j : Fin n) :
    (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      (Pi.single j 1) = c j := by
  simp [Pi.single_apply]

private lemma hasFDerivAt_selfDot (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y ⬝ᵥ y)
      (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℝ) i x) (hasFDerivAt_apply (𝕜 := ℝ) i x))
  have hfun : (fun y : Fin n → ℝ => y ⬝ᵥ y) = fun y => ∑ i, y i * y i := by
    funext y; rfl
  rw [hfun]
  convert h using 1
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, add_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem freeS_gradFst (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) : gradFst (freeS m) q α t = α := by
  funext j
  have h := (hasFDerivAt_dot α q).sub_const ((α ⬝ᵥ α) * t / (2 * m))
  simp only [gradFst, freeS]
  rw [h.fderiv, dot_single]

private theorem freeS_gradSnd {m : ℝ} (hm : m ≠ 0) (q α : Fin n → ℝ) (t : ℝ) :
    gradSnd (freeS m) q α t = q - (t / m) • α := by
  funext j
  have h := ((hasFDerivAt_dot q α).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y => dotProduct_comm y q)).sub ((hasFDerivAt_selfDot α).mul_const (t / (2 * m)))
  have hfun : (fun α' => freeS m q α' t) =
      fun α' => α' ⬝ᵥ q - (α' ⬝ᵥ α') * (t / (2 * m)) := by
    funext α'; simp only [freeS]; ring
  have h' : HasFDerivAt (fun α' : Fin n → ℝ => α' ⬝ᵥ q - (α' ⬝ᵥ α') * (t / (2 * m))) _ α := h
  simp only [gradSnd, hfun]
  rw [h'.fderiv]
  simp only [sub_apply, smul_apply, dot_single,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem freeS_timeDeriv (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) :
    timeDeriv (freeS m) q α t = -(α ⬝ᵥ α) / (2 * m) := by
  have h : HasDerivAt (fun t' => freeS m q α t') (-(α ⬝ᵥ α) / (2 * m)) t := by
    have := ((hasDerivAt_id t).const_mul ((α ⬝ᵥ α) / (2 * m))).const_sub (α ⬝ᵥ q)
    convert this using 1
    · funext t'; simp only [freeS, id]; ring
    · ring
  exact h.deriv

private theorem freeS_mixedHessian (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) :
    mixedHessian (freeS m) q α t = 1 := by
  ext i j
  have hfun : (fun α' => gradFst (freeS m) q α' t i) = fun α' => α' i := by
    funext α'; rw [freeS_gradFst]
  simp only [mixedHessian, hfun]
  rw [(hasFDerivAt_apply i α).fderiv]
  simp [Pi.single_apply, Matrix.one_apply]

private theorem freeH_gradSnd {m : ℝ} (hm : m ≠ 0) (q p : Fin n → ℝ) (t : ℝ) :
    gradSnd (freeH m) q p t = (1 / m) • p := by
  funext j
  have h : HasFDerivAt (fun p' : Fin n → ℝ => (p' ⬝ᵥ p') * (1 / (2 * m))) _ p :=
    HasFDerivAt.mul_const (hasFDerivAt_selfDot p) (1 / (2 * m))
  have hfun : (fun p' => freeH m q p' t) = fun p' => (p' ⬝ᵥ p') * (1 / (2 * m)) := by
    funext p'; simp only [freeH]; ring
  simp only [gradSnd, hfun]
  rw [h.fderiv]
  simp only [smul_apply, dot_single, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem freeH_gradFst (m : ℝ) (q p : Fin n → ℝ) (t : ℝ) : gradFst (freeH m) q p t = 0 := by
  funext j
  simp [gradFst, freeH]

theorem freeS_isCompleteIntegral {m : ℝ} (hm : 0 < m) :
    IsCompleteIntegral (freeH m) (freeS (n := n) m) where
  contDiff := by
    simp only [freeS, dotProduct]
    fun_prop
  hamiltonJacobi q α t := by
    rw [freeS_timeDeriv, freeS_gradFst, freeH]
    ring
  det_mixedHessian_ne_zero q α t := by
    rw [freeS_mixedHessian, det_one]
    exact one_ne_zero

private theorem freeH_differentiable (m : ℝ) :
    Differentiable ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => freeH m x.1 x.2.1 x.2.2) := by
  simp only [freeH, dotProduct]
  fun_prop

/-- The curve `q(t) = β + (t/m) α` keeps `∇_α S = β`; Jacobi's theorem then gives the uniform
velocity `q̇ = α / m` and constant momentum `p = α`. -/
theorem free_jacobi_straight_line {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => β + (s / m) • α) ((1 / m) • α) t ∧
      HasDerivAt (fun s : ℝ => gradFst (freeS m) (β + (s / m) • α) α s) 0 t := by
  have hq : Differentiable ℝ (fun s : ℝ => β + (s / m) • α) := by fun_prop
  have hβ : ∀ s, gradSnd (freeS m) (β + (s / m) • α) α s = β := by
    intro s; rw [freeS_gradSnd (ne_of_gt hm)]; simp
  obtain ⟨h1, h2⟩ := jacobi_hamilton (freeS_isCompleteIntegral hm) (freeH_differentiable m)
    α β _ hq hβ t
  rw [freeS_gradFst, freeH_gradSnd (ne_of_gt hm)] at h1
  rw [freeS_gradFst, freeH_gradFst, neg_zero] at h2
  exact ⟨h1, h2⟩

/-- Along the straight line, `d/dt S = p · q̇ − H = α · α / (2m)`, the free Lagrangian. -/
theorem free_action_rate {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => freeS m (β + (s / m) • α) α s) ((α ⬝ᵥ α) / (2 * m)) t := by
  have hS : Differentiable ℝ (fun x : (Fin n → ℝ) × ℝ => freeS m x.1 α x.2) := by
    simp only [freeS, dotProduct]; fun_prop
  have hv : ∀ s, HasDerivAt (fun s : ℝ => β + (s / m) • α) ((1 / m) • α) s :=
    fun s => (free_jacobi_straight_line hm α β s).1
  have h := hamiltonJacobi_action (freeH m) (freeS m) α hS
    (fun q t => (freeS_isCompleteIntegral hm).hamiltonJacobi q α t) _ _ hv t
  rw [freeS_gradFst, freeH, dotProduct_smul, smul_eq_mul] at h
  convert h using 1
  field_simp
  ring

end Coelestis.ClassicalMechanics
