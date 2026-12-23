import Mathlib

/-!
# QF-161 · Field-theory Noether theorem for spacetime translations: the canonical energy–momentum tensor

**Theory.** For a first-order Lagrangian density `L(φ, ∂φ)` with no explicit dependence on the
spacetime point, translation invariance gives a conserved current for each translation direction:
the canonical energy–momentum tensor
`T^μ_ν = (∂L/∂(∂_μ φ)) ∂_ν φ − δ^μ_ν L`
is divergence-free on every solution of the Euler–Lagrange equation, `∂_μ T^μ_ν = 0`.

**Setting and version.** One real scalar field `φ : ℝⁿ → ℝ` on `ℝⁿ = Fin n → ℝ` (for spacetime take
`n = 1 + d`; the general theorem uses no metric). This is the single-component version; a finite
number of real components is a separate, not yet written, version. Partial derivatives are
Fréchet derivatives along the coordinate vectors (`coordPartial`). The Lagrangian density is a
function `L(a, p)` of the field value `a` and the gradient `p = (∂_μ φ)_μ`, with no `x`-dependence.

**Assumptions (explicit hypotheses).**
* `hL`: `L` is Fréchet differentiable on the jet space `ℝ × ℝⁿ` at every point, with partial
  derivatives `∂L/∂φ = Lφ` and `∂L/∂(∂_μ φ) = Lp_μ` (derivative `jetDeriv`).
* `hφ`: the field is `C²` (used for the chain rule and for the symmetry of second derivatives).
* `hMom`: each conjugate momentum `π^μ(x) = Lp_μ(φ(x), ∂φ(x))` is differentiable (implied, e.g.,
  by `L ∈ C²`, which is not assumed).
* `hEL`: the Euler–Lagrange equation `∂_μ π^μ = ∂L/∂φ` holds at every point.

**Klein–Gordon corollary.** For `L = ½ η^{μμ} ∂_μφ ∂_μφ − ½ m² φ²` with the diagonal Minkowski
metric `η = diag(+1, −1, …, −1)` (index `0` is time, `c = 1`), `π^μ = η^{μμ} ∂_μ φ = ∂^μ φ`, the
Euler–Lagrange equation is `□φ + m²φ = 0` with `□ = ∂_t² − Δ`, and
`T^μ_ν = ∂^μφ ∂_νφ − δ^μ_ν L` is divergence-free on every `C²` solution. Its time–time component
is the energy density `T^0_0 = ½ (∂_t φ)² + ½ |∇φ|² + ½ m² φ²`.

**Proof sketch.** Product rule: `∂_μ(π^μ ∂_νφ) = (∂_μπ^μ) ∂_νφ + π^μ ∂_μ∂_νφ`. Chain rule:
`∂_ν L(φ, ∂φ) = (∂L/∂φ) ∂_νφ + π^μ ∂_ν∂_μφ`. Insert the Euler–Lagrange equation and use the
symmetry of second derivatives of a `C²` function (Schwarz); the two expressions cancel.

**Not covered.** Several field components or complex fields; general continuous (Lie-group)
symmetries and their Noether currents; Lagrangians with explicit `x`-dependence; integral
conservation laws (energy and momentum of a solution on a time slice, which need decay or
compact-support hypotheses); the symmetric (Belinfante) energy–momentum tensor. The
finite-dimensional point-mechanics Noether theorem is CM-13 (imported from lean-mechanics,
`ClassicalMechanics.noether`); the classical Klein–Gordon solution theory is QF-17.

Catalogue id: not yet assigned (field Noether, gap row 32). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

noncomputable section

/-- The coordinate partial derivative `∂_μ f (x) = Df(x) e_μ` on `ℝⁿ = Fin n → ℝ`. -/
def coordPartial {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The field gradient `(∂_μ φ (x))_μ`, the second argument of a first-order Lagrangian. -/
def fieldGradient {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun μ => coordPartial μ φ x

/-- The coordinate `p_μ` on the jet space `ℝ × ℝⁿ ∋ (φ, p)`, as a continuous linear map. -/
def jetCoord {n : ℕ} (μ : Fin n) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) μ).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))

/-- The derivative of a Lagrangian density on the jet space with partial derivatives
`∂L/∂φ = dφ` and `∂L/∂(∂_μ φ) = dp μ`: `(u, w) ↦ dφ u + Σ_μ dp_μ w_μ`. -/
def jetDeriv {n : ℕ} (dφ : ℝ) (dp : Fin n → ℝ) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  dφ • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) + ∑ μ, dp μ • jetCoord μ

/-- The canonical energy–momentum tensor
`T^μ_ν (x) = (∂L/∂(∂_μ φ)) ∂_ν φ - δ^μ_ν L`, evaluated on the field `φ`. -/
def canonicalStress {n : ℕ} (L : ℝ → (Fin n → ℝ) → ℝ) (Lp : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  Lp (φ x) (fieldGradient φ x) μ * coordPartial ν φ x -
    (if μ = ν then 1 else 0) * L (φ x) (fieldGradient φ x)

/-- The diagonal Minkowski metric `η = diag(+1, -1, …, -1)`; index `0` is time. -/
def minkowskiSign {n : ℕ} (μ : Fin n) : ℝ :=
  if (μ : ℕ) = 0 then 1 else -1

/-- The Klein–Gordon Lagrangian density
`L(φ, p) = ½ Σ_μ η_μμ p_μ p_μ - ½ m² φ²` (signature `(+, -, …, -)`, `c = ħ = 1`). -/
def kgLagrangian {n : ℕ} (m : ℝ) (a : ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ μ, minkowskiSign μ / 2 * (p μ * p μ) - m ^ 2 / 2 * (a * a)

/-- The Klein–Gordon conjugate momenta `∂L/∂(∂_μ φ) = η_μμ ∂_μ φ = ∂^μ φ`. -/
def kgMomentum {n : ℕ} (_a : ℝ) (p : Fin n → ℝ) (μ : Fin n) : ℝ :=
  minkowskiSign μ * p μ

/-- Evaluation of `jetDeriv`. -/
private lemma jetDeriv_apply {n : ℕ} (dφ : ℝ) (dp : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) :
    jetDeriv dφ dp z = dφ * z.1 + ∑ μ, dp μ * z.2 μ := by
  simp [jetDeriv, jetCoord]

/-- For a `C²` field, `∂_ν φ` has derivative `v ↦ D²φ(x) v e_ν`. -/
private lemma hasFDerivAt_coordPartial {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (ν : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (coordPartial ν φ) ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single ν 1)) x := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h := (hd x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single ν (1 : ℝ)) x)
  refine h.congr_fderiv ?_
  simp

private lemma differentiable_coordPartial {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (ν : Fin n) : Differentiable ℝ (coordPartial ν φ) :=
  fun x => (hasFDerivAt_coordPartial hφ ν x).differentiableAt

private lemma coordPartial_const_mul {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (μ : Fin n) :
    coordPartial μ (fun y => c * f y) x = c * coordPartial μ f x := by
  unfold coordPartial
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

/-- **Noether's theorem for spacetime translations (one real scalar field).** If the first-order
Lagrangian density `L(φ, ∂φ)` does not depend explicitly on `x`, is differentiable on the jet space
with partial derivatives `Lφ = ∂L/∂φ` and `Lp_μ = ∂L/∂(∂_μ φ)`, and the `C²` field `φ` solves the
Euler–Lagrange equation `∂_μ (∂L/∂(∂_μ φ)) = ∂L/∂φ`, then the canonical energy–momentum tensor
`T^μ_ν = (∂L/∂(∂_μ φ)) ∂_ν φ − δ^μ_ν L` is divergence-free: `∂_μ T^μ_ν = 0` for every `ν`. -/
theorem canonicalStress_divergence_free {n : ℕ}
    (L Lφ : ℝ → (Fin n → ℝ) → ℝ) (Lp : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (hL : ∀ a p, HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => L z.1 z.2)
      (jetDeriv (Lφ a p) (Lp a p)) (a, p))
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hMom : ∀ μ, Differentiable ℝ (fun x => Lp (φ x) (fieldGradient φ x) μ))
    (hEL : ∀ x, ∑ μ, coordPartial μ (fun y => Lp (φ y) (fieldGradient φ y) μ) x =
      Lφ (φ x) (fieldGradient φ x))
    (ν : Fin n) (x : Fin n → ℝ) :
    ∑ μ, coordPartial μ (canonicalStress L Lp φ μ ν) x = 0 := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hS : IsSymmSndFDerivAt ℝ φ x := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hgrad : HasFDerivAt (fieldGradient φ)
      (ContinuousLinearMap.pi fun μ => (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single μ 1)) x :=
    hasFDerivAt_pi.2 fun μ => hasFDerivAt_coordPartial hφ μ x
  -- chain rule for `x ↦ L(φ(x), ∂φ(x))`
  have hΛ : HasFDerivAt (fun y => L (φ y) (fieldGradient φ y))
      ((jetDeriv (Lφ (φ x) (fieldGradient φ x)) (Lp (φ x) (fieldGradient φ x))).comp
        ((fderiv ℝ φ x).prod
          (ContinuousLinearMap.pi fun μ => (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single μ 1)))) x :=
    have hinner : HasFDerivAt (fun y => (φ y, fieldGradient φ y))
        ((fderiv ℝ φ x).prod
          (ContinuousLinearMap.pi fun μ => (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single μ 1))) x :=
      (hdφ x).hasFDerivAt.prodMk hgrad
    have hcomp := HasFDerivAt.comp (𝕜 := ℝ) (g := fun z : ℝ × (Fin n → ℝ) => L z.1 z.2)
      (f := fun y => (φ y, fieldGradient φ y)) x (hL (φ x) (fieldGradient φ x)) hinner
    hcomp
  have hΛν : ∀ ν' : Fin n, coordPartial ν' (fun y => L (φ y) (fieldGradient φ y)) x =
      Lφ (φ x) (fieldGradient φ x) * coordPartial ν' φ x +
        ∑ μ, Lp (φ x) (fieldGradient φ x) μ *
          fderiv ℝ (fderiv ℝ φ) x (Pi.single ν' 1) (Pi.single μ 1) := by
    intro ν'
    show fderiv ℝ (fun y => L (φ y) (fieldGradient φ y)) x (Pi.single ν' 1) = _
    rw [hΛ.fderiv, ContinuousLinearMap.comp_apply, jetDeriv_apply]
    simp [coordPartial]
  -- product rule for each component `T^μ_ν`
  have hterm : ∀ μ : Fin n, coordPartial μ (canonicalStress L Lp φ μ ν) x =
      coordPartial μ (fun y => Lp (φ y) (fieldGradient φ y) μ) x * coordPartial ν φ x +
        Lp (φ x) (fieldGradient φ x) μ *
          fderiv ℝ (fderiv ℝ φ) x (Pi.single μ 1) (Pi.single ν 1) -
        (if μ = ν then 1 else 0) * coordPartial μ (fun y => L (φ y) (fieldGradient φ y)) x := by
    intro μ
    have hT : HasFDerivAt (canonicalStress L Lp φ μ ν)
        ((Lp (φ x) (fieldGradient φ x) μ • (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single ν 1) +
            coordPartial ν φ x • fderiv ℝ (fun y => Lp (φ y) (fieldGradient φ y) μ) x) -
          (if μ = ν then (1 : ℝ) else 0) •
            fderiv ℝ (fun y => L (φ y) (fieldGradient φ y)) x) x :=
      ((hMom μ x).hasFDerivAt.fun_mul (hasFDerivAt_coordPartial hφ ν x)).fun_sub
        (hΛ.differentiableAt.hasFDerivAt.const_mul (if μ = ν then (1 : ℝ) else 0))
    show fderiv ℝ (canonicalStress L Lp φ μ ν) x (Pi.single μ 1) = _
    rw [hT.fderiv]
    by_cases hμν : μ = ν <;> simp [coordPartial, hμν] <;> ring
  have hδ : ∑ μ : Fin n, (if μ = ν then (1 : ℝ) else 0) *
      coordPartial μ (fun y => L (φ y) (fieldGradient φ y)) x =
      coordPartial ν (fun y => L (φ y) (fieldGradient φ y)) x := by
    simp
  have hsym : ∑ μ, Lp (φ x) (fieldGradient φ x) μ *
      fderiv ℝ (fderiv ℝ φ) x (Pi.single μ 1) (Pi.single ν 1) =
      ∑ μ, Lp (φ x) (fieldGradient φ x) μ *
        fderiv ℝ (fderiv ℝ φ) x (Pi.single ν 1) (Pi.single μ 1) :=
    Finset.sum_congr rfl fun μ _ => by rw [hS.eq]
  calc ∑ μ, coordPartial μ (canonicalStress L Lp φ μ ν) x
      = ∑ μ, (coordPartial μ (fun y => Lp (φ y) (fieldGradient φ y) μ) x * coordPartial ν φ x +
          Lp (φ x) (fieldGradient φ x) μ *
            fderiv ℝ (fderiv ℝ φ) x (Pi.single μ 1) (Pi.single ν 1) -
          (if μ = ν then 1 else 0) *
            coordPartial μ (fun y => L (φ y) (fieldGradient φ y)) x) :=
        Finset.sum_congr rfl fun μ _ => hterm μ
    _ = (∑ μ, coordPartial μ (fun y => Lp (φ y) (fieldGradient φ y) μ) x) * coordPartial ν φ x +
          ∑ μ, Lp (φ x) (fieldGradient φ x) μ *
            fderiv ℝ (fderiv ℝ φ) x (Pi.single μ 1) (Pi.single ν 1) -
          ∑ μ : Fin n, (if μ = ν then (1 : ℝ) else 0) *
            coordPartial μ (fun y => L (φ y) (fieldGradient φ y)) x := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    _ = 0 := by
        rw [hEL x, hδ, hΛν ν, hsym]
        ring

/-- The Klein–Gordon density is differentiable on the jet space with `∂L/∂φ = −m² φ` and
`∂L/∂(∂_μ φ) = η^{μμ} ∂_μ φ`. -/
theorem kgLagrangian_hasFDerivAt {n : ℕ} (m a : ℝ) (p : Fin n → ℝ) :
    HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => kgLagrangian m z.1 z.2)
      (jetDeriv (-(m ^ 2) * a) (kgMomentum a p)) (a, p) := by
  have hkin : ∀ μ ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => minkowskiSign μ / 2 * (z.2 μ * z.2 μ))
        (kgMomentum a p μ • jetCoord μ) (a, p) := by
    intro μ _
    have hsnd : HasFDerivAt (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
        (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)) (a, p) := hasFDerivAt_snd
    have happ : HasFDerivAt (fun f : Fin n → ℝ => f μ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) μ) p :=
      hasFDerivAt_apply μ p
    have hc : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => z.2 μ) (jetCoord μ) (a, p) := by
      have h := HasFDerivAt.comp (𝕜 := ℝ) (g := fun f : Fin n → ℝ => f μ)
        (f := (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ))) (a, p) happ hsnd
      exact h
    refine ((hc.fun_mul hc).const_mul (minkowskiSign μ / 2)).congr_fderiv ?_
    rw [← add_smul, smul_smul]
    congr 1
    simp only [kgMomentum]
    ring
  have hfst : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => z.1)
      (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) (a, p) := hasFDerivAt_fst
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) hkin).fun_sub
    ((hfst.fun_mul hfst).const_mul (m ^ 2 / 2))
  refine h.congr_fderiv ?_
  rw [jetDeriv, ← add_smul, smul_smul, sub_eq_neg_add, ← neg_smul]
  congr 2
  show -(m ^ 2 / 2 * (a + a)) = -(m ^ 2) * a
  ring

/-- **Klein–Gordon corollary.** On `ℝ^{1+d}` with signature `(+, −, …, −)`, every `C²` solution of
`∂_t² φ − Δφ + m² φ = 0` has a divergence-free canonical energy–momentum tensor
`T^μ_ν = ∂^μφ ∂_νφ − δ^μ_ν L_KG`. -/
theorem kleinGordon_canonicalStress_divergence_free {d : ℕ} (m : ℝ)
    (φ : (Fin (d + 1) → ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hKG : ∀ x, ∑ μ, minkowskiSign μ * coordPartial μ (coordPartial μ φ) x + m ^ 2 * φ x = 0)
    (ν : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
    ∑ μ, coordPartial μ (canonicalStress (kgLagrangian m) kgMomentum φ μ ν) x = 0 := by
  refine canonicalStress_divergence_free (kgLagrangian m) (fun a _ => -(m ^ 2) * a) kgMomentum
    (fun a p => kgLagrangian_hasFDerivAt m a p) φ hφ ?_ ?_ ν x
  · intro μ
    exact (differentiable_coordPartial hφ μ).const_mul (minkowskiSign μ)
  · intro y
    have hsum : ∑ μ, coordPartial μ (fun z => kgMomentum (φ z) (fieldGradient φ z) μ) y =
        ∑ μ, minkowskiSign μ * coordPartial μ (coordPartial μ φ) y :=
      Finset.sum_congr rfl fun μ _ =>
        coordPartial_const_mul ((differentiable_coordPartial hφ μ) y) (minkowskiSign μ) μ
    show _ = -(m ^ 2) * φ y
    rw [hsum]
    linear_combination hKG y

/-- **Klein–Gordon energy density.** The time–time component of the canonical tensor is
`T^0_0 = ½ (∂_t φ)² + ½ Σ_i (∂_i φ)² + ½ m² φ²`. -/
theorem kleinGordon_energyDensity {d : ℕ} (m : ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (x : Fin (d + 1) → ℝ) :
    canonicalStress (kgLagrangian m) kgMomentum φ 0 0 x =
      coordPartial 0 φ x ^ 2 / 2 + ∑ i : Fin d, coordPartial i.succ φ x ^ 2 / 2 +
        m ^ 2 / 2 * φ x ^ 2 := by
  have h0 : minkowskiSign (0 : Fin (d + 1)) = 1 := by simp [minkowskiSign]
  have hs : ∀ i : Fin d, minkowskiSign i.succ = -1 := fun i => by simp [minkowskiSign]
  have hsum : ∑ i : Fin d, minkowskiSign i.succ / 2 *
      (coordPartial i.succ φ x * coordPartial i.succ φ x) =
      -∑ i : Fin d, coordPartial i.succ φ x ^ 2 / 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i]; ring
  rw [canonicalStress, ite_eq_left (rfl : (0 : Fin (d + 1)) = 0)]
  simp only [kgMomentum, kgLagrangian, fieldGradient]
  rw [Fin.sum_univ_succ, hsum, h0]
  ring

end

end Coelestis.QuantumFieldTheory
