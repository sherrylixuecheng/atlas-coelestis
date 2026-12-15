import Mathlib

/-!
# Conservation and the Bianchi identity do not imply Einstein's field equations

Module `Proofs.ConservationDoesNotImplyEinstein` (PROOF-1).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`, no other
trust-expanding step. It imports Mathlib only and no module of the Gemini package. Its last
section prints the axioms of every theorem; each rests on `propext`, `Classical.choice` and
`Quot.sound` only.

## The statement known to be false

"From ∇_μ T^{μν} = 0 (local conservation of energy and momentum) and ∇_μ G^{μν} = 0 (the
contracted Bianchi identity) it follows that G_{μν} = κ T_{μν}, for every metric and every
source." As a pure implication this is false: `conservation_and_bianchi_do_not_imply_einstein`.
The witness is T = 0 with g = diag(−1, t⁴, t⁴, t⁴), the spatially flat expanding metric with
scale factor a(t) = t², on U = {x | 0 < x 0}. Both divergences vanish on U, and G_00 = 12/t² ≠ 0.

## What is a premise here

Section 1 holds the standard coordinate formulas: inverse metric, partial derivative,
Christoffel symbols, Riemann, Ricci, scalar and Einstein tensors, the raised Einstein tensor and
the covariant divergence. They are mathematics (definitions), not premises of physics.
Section 2 states the implication under test as a `Prop`; it is never assumed, and Section 5
proves its negation. No equation of general relativity is a premise of any theorem here: every
value is computed from the definitions. Einstein's equations appear only inside the statements
whose negation is proved.

## Main results

* `conservation_and_bianchi_do_not_imply_einstein` (Theorem C, the name for referencing): for
  every κ, `¬ ConservationAndBianchiImplyEinstein κ`.
* `conservation_and_bianchi_do_not_imply_einstein_lambda` and
  `conservation_and_bianchi_do_not_imply_einstein_lorentzian` (Theorem D and the narrowest
  form): the same with a cosmological term −Λg, for every κ and Λ, also for Lorentzian metrics.
* `einstein_flrwT2` (Theorem A): G_00 = 12/t², G_11 = G_22 = G_33 = −8t², off-diagonal 0.
* `covDiv_einsteinUp_flrwT2`, `covDiv_zero` (Theorem B): ∇_μ G^{μν} = 0 on U and ∇_μ 0 = 0.

## What the module does not show

It says nothing about which equations hold in nature, and it is not a derivation of any
model's clocks or rulers. It shows that the step from the two divergence identities to
G = κT (or to G = κT − Λg) is not forced by them: whatever closes that step is a further premise.
-/

open Filter Topology

namespace Proofs.KnownFalse

/-! ## 1. Definitions: the standard coordinate formulas (mathematics, not premises)

Index order (t, x, y, z) = (0, 1, 2, 3), signature (−, +, +, +), c = 1. Repeated indices are
summed over `Fin 4`. -/

/-- A point: `x : Fin 4 → ℝ`, with t = x 0 and (x, y, z) = (x 1, x 2, x 3). -/
abbrev X4 := Fin 4 → ℝ

/-- The partial derivative ∂_μ f (x) = fderiv ℝ f x (Pi.single μ 1): the derivative of f at x
along the μ-th coordinate direction. -/
noncomputable def pd (μ : Fin 4) (f : X4 → ℝ) (x : X4) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

section Formulas

variable (g : X4 → Matrix (Fin 4) (Fin 4) ℝ)

/-- The inverse metric g^{μν}(x) = ((g x)⁻¹)_{μν}, the matrix inverse of g_{μν}(x). -/
noncomputable def metricInv (x : X4) : Matrix (Fin 4) (Fin 4) ℝ := (g x)⁻¹

/-- The Christoffel symbols Γ^a_{mn} = ½ g^{ab} (∂_m g_{bn} + ∂_n g_{bm} − ∂_b g_{mn}). -/
noncomputable def christoffel (x : X4) (a m n : Fin 4) : ℝ :=
  (1 / 2) * ∑ b, metricInv g x a b *
    (pd m (fun y => g y b n) x + pd n (fun y => g y b m) x - pd b (fun y => g y m n) x)

/-- The Riemann tensor
R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} − Γ^ρ_{νλ} Γ^λ_{μσ}. -/
noncomputable def riemann (x : X4) (ρ σ μ ν : Fin 4) : ℝ :=
  pd μ (fun y => christoffel g y ρ ν σ) x - pd ν (fun y => christoffel g y ρ μ σ) x
    + ∑ l, christoffel g x ρ μ l * christoffel g x l ν σ
    - ∑ l, christoffel g x ρ ν l * christoffel g x l μ σ

/-- The Ricci tensor R_{μν} = R^a_{μaν}. -/
noncomputable def ricci (x : X4) (μ ν : Fin 4) : ℝ := ∑ a, riemann g x a μ a ν

/-- The scalar curvature R = g^{μν} R_{μν}. -/
noncomputable def scalarCurv (x : X4) : ℝ := ∑ μ, ∑ ν, metricInv g x μ ν * ricci g x μ ν

/-- The Einstein tensor G_{μν} = R_{μν} − ½ R g_{μν}. -/
noncomputable def einstein (x : X4) (μ ν : Fin 4) : ℝ :=
  ricci g x μ ν - (1 / 2) * scalarCurv g x * g x μ ν

/-- The Einstein tensor with both indices raised, G^{μν} = g^{μα} g^{νβ} G_{αβ}. -/
noncomputable def einsteinUp (x : X4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ α, ∑ β, metricInv g x μ α * metricInv g x ν β * einstein g x α β

/-- A (2,0) tensor with both indices lowered, S_{μν} = g_{μα} g_{νβ} S^{αβ}. -/
noncomputable def lower (S : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (μ ν : Fin 4) : ℝ :=
  ∑ α, ∑ β, g x μ α * g x ν β * S x α β

/-- The covariant divergence of a (2,0) tensor S,
(∇·S)^ν = ∂_μ S^{μν} + Γ^μ_{μλ} S^{λν} + Γ^ν_{μλ} S^{μλ}. -/
noncomputable def covDiv (S : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (ν : Fin 4) : ℝ :=
  ∑ μ, pd μ (fun y => S y μ ν) x
    + ∑ μ, ∑ l, christoffel g x μ μ l * S x l ν
    + ∑ μ, ∑ l, christoffel g x ν μ l * S x μ l

end Formulas

/-- Every component of S is smooth (C^∞, `(⊤ : ℕ∞)`) on the set s. -/
def SmoothOn (s : Set X4) (S : X4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x i j) s

/-- g is a metric on s: smooth components, symmetric, and nondegenerate (det ≠ 0) at every
point of s. -/
def IsMetricOn (s : Set X4) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  SmoothOn s g ∧ (∀ x ∈ s, (g x).transpose = g x) ∧ ∀ x ∈ s, (g x).det ≠ 0

/-- The Minkowski matrix η = diag(−1, 1, 1, 1). -/
noncomputable def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = 0 then -1 else 1

/-- g is a Lorentzian metric on s: a metric on s that is congruent to η at every point of s
(Pᵀ g P = η for an invertible P), that is, of signature (−, +, +, +). -/
def IsLorentzianOn (s : Set X4) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsMetricOn s g ∧
    ∀ x ∈ s, ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P.det ≠ 0 ∧ P.transpose * g x * P = eta

/-- The open set U = {x | 0 < x 0} (t > 0). -/
def U : Set X4 := {x | 0 < x 0}

/-! ## 2. The statements under test (stated, never assumed) -/

/-- The implication known to be false, for a coupling constant κ: for every smooth symmetric
metric g nondegenerate on U and every smooth symmetric (2,0) tensor T on U, if ∇_μ T^{μν} = 0
on U and ∇_μ G^{μν} = 0 on U, then G_{μν} = κ T_{μν} on U (T_{μν} = g_{μα} g_{νβ} T^{αβ}). -/
def ConservationAndBianchiImplyEinstein (κ : ℝ) : Prop :=
  ∀ g T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
    IsMetricOn U g → SmoothOn U T → (∀ x ∈ U, (T x).transpose = T x) →
    (∀ x ∈ U, ∀ ν, covDiv g T x ν = 0) →
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) →
    ∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * lower g T x μ ν

/-- The same implication with a cosmological term: the conclusion is
G_{μν} = κ T_{μν} − Λ g_{μν} on U. -/
def ConservationAndBianchiImplyEinsteinLambda (κ Λ : ℝ) : Prop :=
  ∀ g T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
    IsMetricOn U g → SmoothOn U T → (∀ x ∈ U, (T x).transpose = T x) →
    (∀ x ∈ U, ∀ ν, covDiv g T x ν = 0) →
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) →
    ∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * lower g T x μ ν - Λ * g x μ ν

/-- The narrowest form: the implication with a cosmological term, restricted to Lorentzian
metrics: for every smooth metric g of signature (−, +, +, +) on U and every smooth symmetric
(2,0) tensor T on U, if ∇_μ T^{μν} = 0 and ∇_μ G^{μν} = 0 on U, then
G_{μν} = κ T_{μν} − Λ g_{μν} on U. With Λ = 0 it is G = κT for Lorentzian metrics. -/
def ConservationAndBianchiImplyEinsteinLorentzian (κ Λ : ℝ) : Prop :=
  ∀ g T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
    IsLorentzianOn U g → SmoothOn U T → (∀ x ∈ U, (T x).transpose = T x) →
    (∀ x ∈ U, ∀ ν, covDiv g T x ν = 0) →
    (∀ x ∈ U, ∀ ν, covDiv g (einsteinUp g) x ν = 0) →
    ∀ x ∈ U, ∀ μ ν, einstein g x μ ν = κ * lower g T x μ ν - Λ * g x μ ν

/-! ## 3. The witness: g = diag(−1, t⁴, t⁴, t⁴), a(t) = t², and T = 0 -/

/-- The witness metric g = diag(−1, t⁴, t⁴, t⁴) with t = x 0: spatially flat, with scale factor
a(t) = t², so that g_{11} = g_{22} = g_{33} = a² = t⁴. -/
noncomputable def flrwT2 : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal fun i => if i = 0 then -1 else x 0 ^ 4

/-- U is open. -/
theorem isOpen_U : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)

/-- The point with every coordinate 1 (t = 1) lies in U. -/
theorem one_mem_U : (fun _ => (1 : ℝ)) ∈ U := by
  change (0 : ℝ) < 1
  norm_num

/-- The components of the witness, written as c₁ t⁴ + c₀ with constant coefficients. -/
theorem flrwT2_apply (x : X4) (b n : Fin 4) :
    flrwT2 x b n =
      (if b = n ∧ b ≠ 0 then 1 else 0) * x 0 ^ 4 + (if b = n ∧ b = 0 then -1 else 0) := by
  unfold flrwT2
  rw [Matrix.diagonal_apply]
  by_cases h1 : b = n
  · subst h1
    by_cases h2 : b = 0 <;> simp [h2]
  · simp [h1]

/-- Every component of the witness is smooth on all of X4. -/
theorem flrwT2_contDiff (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => flrwT2 x i j) := by
  simp only [flrwT2_apply]
  fun_prop

/-- The witness is symmetric. -/
theorem flrwT2_symm (x : X4) : (flrwT2 x).transpose = flrwT2 x := by
  unfold flrwT2
  exact Matrix.diagonal_transpose _

/-- det g = −t¹². -/
theorem flrwT2_det (x : X4) : (flrwT2 x).det = -(x 0 ^ 12) := by
  unfold flrwT2
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

/-- The witness is a smooth, symmetric metric, nondegenerate on U (det = −t¹² < 0 there). -/
theorem flrwT2_isMetricOn : IsMetricOn U flrwT2 := by
  refine ⟨fun i j => (flrwT2_contDiff i j).contDiffOn, fun x _ => flrwT2_symm x, ?_⟩
  intro x hx
  rw [flrwT2_det]
  have : (0 : ℝ) < x 0 := hx
  exact neg_ne_zero.mpr (by positivity)

/-- The witness has signature (−, +, +, +) on U: with P = diag(1, t⁻², t⁻², t⁻²),
Pᵀ g P = η. -/
theorem flrwT2_isLorentzianOn : IsLorentzianOn U flrwT2 := by
  refine ⟨flrwT2_isMetricOn, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  refine ⟨Matrix.diagonal fun i => if i = 0 then 1 else (x 0 ^ 2)⁻¹, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp [h0]
  · unfold flrwT2 eta
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
      field_simp

/-- The source T = 0 is smooth and symmetric. -/
theorem zero_smoothOn : SmoothOn U (0 : X4 → Matrix (Fin 4) (Fin 4) ℝ) := by
  intro i j
  simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : X4 => (0 : ℝ)) U)

/-! ## 4. The computation from the definitions -/

/-- A partial derivative of a function of t alone, at x: if f agrees with h(t) near x and h has
derivative h' at t = x 0, then ∂_μ f(x) = h' for μ = 0 and 0 otherwise. -/
theorem pd_of_eventuallyEq {f : X4 → ℝ} {h : ℝ → ℝ} {h' : ℝ} {x : X4}
    (hf : f =ᶠ[𝓝 x] fun y => h (y 0)) (hh : HasDerivAt h h' (x 0)) (μ : Fin 4) :
    pd μ f x = if μ = 0 then h' else 0 := by
  have hd := hh.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
  unfold pd
  rw [hf.fderiv_eq, show (fun y : X4 => h (y 0)) = h ∘ (fun f : X4 => f 0) from rfl, hd.fderiv]
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · simp [hμ, Ne.symm hμ]

/-- ∂_μ g_{bn} = 4t³ when μ = 0 and b = n ≠ 0, and 0 otherwise (at every point). -/
theorem pd_flrwT2 (μ b n : Fin 4) (x : X4) :
    pd μ (fun y => flrwT2 y b n) x =
      if μ = 0 then (if b = n ∧ b ≠ 0 then 1 else 0) * (4 * x 0 ^ 3) else 0 := by
  apply pd_of_eventuallyEq
    (h := fun t => (if b = n ∧ b ≠ 0 then 1 else 0) * t ^ 4 + (if b = n ∧ b = 0 then -1 else 0))
  · exact Eventually.of_forall (fun y => flrwT2_apply y b n)
  · have h4 := ((hasDerivAt_pow 4 (x 0)).const_mul
      (if b = n ∧ b ≠ 0 then (1 : ℝ) else 0)).add_const (if b = n ∧ b = 0 then (-1 : ℝ) else 0)
    refine h4.congr_deriv ?_
    norm_num

/-- The inverse metric at t ≠ 0: g^{μν} = diag(−1, t⁻⁴, t⁻⁴, t⁻⁴). -/
theorem metricInv_flrwT2 (x : X4) (hx : x 0 ≠ 0) :
    metricInv flrwT2 x = Matrix.diagonal fun i => if i = 0 then -1 else (x 0 ^ 4)⁻¹ := by
  unfold metricInv flrwT2
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, hx]

/-- Coefficient of Γ^0_{ii} = 2t³ (i ≠ 0). -/
def cA (a m n : Fin 4) : ℝ := if a = 0 ∧ m = n ∧ m ≠ 0 then 1 else 0

/-- Coefficient of Γ^i_{0i} = Γ^i_{i0} = 2/t (i ≠ 0). -/
def cB (a m n : Fin 4) : ℝ := if a ≠ 0 ∧ ((m = 0 ∧ n = a) ∨ (n = 0 ∧ m = a)) then 1 else 0

/-- The computed Christoffel symbols as functions of t:
Γ^0_{ii} = 2t³, Γ^i_{0i} = Γ^i_{i0} = 2/t (i = 1, 2, 3), all others 0. -/
noncomputable def gammaT2 (a m n : Fin 4) (t : ℝ) : ℝ :=
  cA a m n * (2 * t ^ 3) + cB a m n * (2 * t⁻¹)

/-- The Christoffel symbols of the witness at t ≠ 0, computed from the definition. -/
theorem christoffel_flrwT2 (x : X4) (hx : x 0 ≠ 0) (a m n : Fin 4) :
    christoffel flrwT2 x a m n = gammaT2 a m n (x 0) := by
  unfold christoffel
  simp only [metricInv_flrwT2 x hx, pd_flrwT2, Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases m <;> fin_cases n <;> simp [gammaT2, cA, cB] <;> field_simp <;> ring

/-- The nonzero Christoffel symbols of the witness on U: Γ^0_{ii} = 2t³ and
Γ^i_{0i} = Γ^i_{i0} = 2/t for i = 1, 2, 3. Every other component is 0 (`gammaT2`). -/
theorem christoffel_flrwT2_values (x : X4) (hx : x ∈ U) (i : Fin 4) (hi : i ≠ 0) :
    christoffel flrwT2 x 0 i i = 2 * x 0 ^ 3 ∧ christoffel flrwT2 x i 0 i = 2 / x 0 ∧
      christoffel flrwT2 x i i 0 = 2 / x 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  simp only [christoffel_flrwT2 x h0, gammaT2, cA, cB]
  simp [hi, div_eq_mul_inv]

/-- d/dt of the computed Christoffel symbols at t ≠ 0. -/
theorem hasDerivAt_gammaT2 (a m n : Fin 4) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (gammaT2 a m n)
      (cA a m n * (2 * (3 * t ^ 2)) + cB a m n * (2 * (-(t ^ 2)⁻¹))) t := by
  have h1 := ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).const_mul (cA a m n)
  have h2 := ((hasDerivAt_inv ht).const_mul (2 : ℝ)).const_mul (cB a m n)
  refine (h1.add h2).congr_deriv ?_
  norm_num

/-- ∂_k Γ^a_{mn} for the witness on U: only ∂_0 is nonzero, ∂_0 Γ^0_{ii} = 6t² and
∂_0 Γ^i_{0i} = ∂_0 Γ^i_{i0} = −2/t². -/
theorem pd_christoffel_flrwT2 (x : X4) (hx : x ∈ U) (k a m n : Fin 4) :
    pd k (fun y => christoffel flrwT2 y a m n) x =
      if k = 0 then cA a m n * (2 * (3 * x 0 ^ 2)) + cB a m n * (2 * (-(x 0 ^ 2)⁻¹)) else 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  apply pd_of_eventuallyEq _ (hasDerivAt_gammaT2 a m n hx0.ne')
  filter_upwards [isOpen_U.mem_nhds hx] with y hy
  have hy0 : (0 : ℝ) < y 0 := hy
  exact christoffel_flrwT2 y hy0.ne' a m n

/-- The Ricci tensor of the witness on U: R_00 = −6/t², R_11 = R_22 = R_33 = 10t², all others
0. -/
theorem ricci_flrwT2 (x : X4) (hx : x ∈ U) (μ ν : Fin 4) :
    ricci flrwT2 x μ ν =
      if μ = ν then (if μ = 0 then -6 / x 0 ^ 2 else 10 * x 0 ^ 2) else 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  unfold ricci riemann
  simp only [pd_christoffel_flrwT2 x hx, christoffel_flrwT2 x h0]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, gammaT2, cA, cB] <;> field_simp <;>
    ring

/-- The scalar curvature of the witness on U: R = 36/t². -/
theorem scalarCurv_flrwT2 (x : X4) (hx : x ∈ U) : scalarCurv flrwT2 x = 36 / x 0 ^ 2 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  unfold scalarCurv
  simp only [metricInv_flrwT2 x h0, ricci_flrwT2 x hx, Matrix.diagonal_apply]
  simp [Fin.sum_univ_four]
  field_simp
  ring

/-- **Theorem A (all components).** The Einstein tensor of the witness on U, computed from the
definitions: G_00 = 12/t², G_11 = G_22 = G_33 = −8t², all off-diagonal components 0. -/
theorem einstein_flrwT2 (x : X4) (hx : x ∈ U) (μ ν : Fin 4) :
    einstein flrwT2 x μ ν =
      if μ = ν then (if μ = 0 then 12 / x 0 ^ 2 else -8 * x 0 ^ 2) else 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  unfold einstein
  rw [ricci_flrwT2 x hx, scalarCurv_flrwT2 x hx, flrwT2_apply]
  fin_cases μ <;> fin_cases ν <;> simp <;> field_simp <;> ring

/-- **Theorem A.** G_00 = 12/(x 0)² at every point of U. -/
theorem einstein_flrwT2_00 (x : X4) (hx : x ∈ U) : einstein flrwT2 x 0 0 = 12 / x 0 ^ 2 := by
  rw [einstein_flrwT2 x hx]
  simp

/-- **Theorem A.** G_11 = G_22 = G_33 = −8 (x 0)² at every point of U. -/
theorem einstein_flrwT2_spatial (x : X4) (hx : x ∈ U) (i : Fin 4) (hi : i ≠ 0) :
    einstein flrwT2 x i i = -8 * x 0 ^ 2 := by
  rw [einstein_flrwT2 x hx]
  simp [hi]

/-- **Theorem A.** The off-diagonal components vanish on U. -/
theorem einstein_flrwT2_offdiag (x : X4) (hx : x ∈ U) (μ ν : Fin 4) (h : μ ≠ ν) :
    einstein flrwT2 x μ ν = 0 := by
  rw [einstein_flrwT2 x hx]
  simp [h]

/-- The raised Einstein tensor of the witness as a function of t:
G^00 = 12/t², G^11 = G^22 = G^33 = −8/t⁶, all others 0. -/
noncomputable def einsteinUpT2 (μ ν : Fin 4) (t : ℝ) : ℝ :=
  (if μ = ν ∧ μ = 0 then 1 else 0) * (12 * t⁻¹ ^ 2) +
    (if μ = ν ∧ μ ≠ 0 then 1 else 0) * (-8 * t⁻¹ ^ 6)

/-- The raised Einstein tensor of the witness on U, computed from G_{μν} and g^{μν}. -/
theorem einsteinUp_flrwT2 (x : X4) (hx : x ∈ U) (μ ν : Fin 4) :
    einsteinUp flrwT2 x μ ν = einsteinUpT2 μ ν (x 0) := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  unfold einsteinUp
  simp only [Matrix.of_apply, metricInv_flrwT2 x h0, einstein_flrwT2 x hx, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, einsteinUpT2] <;> field_simp

/-- d/dt of the raised Einstein tensor at t ≠ 0: d(12/t²)/dt and d(−8/t⁶)/dt. -/
theorem hasDerivAt_einsteinUpT2 (μ ν : Fin 4) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (einsteinUpT2 μ ν)
      ((if μ = ν ∧ μ = 0 then 1 else 0) * (12 * (2 * t⁻¹ * (-(t ^ 2)⁻¹))) +
        (if μ = ν ∧ μ ≠ 0 then 1 else 0) * (-8 * (6 * t⁻¹ ^ 5 * (-(t ^ 2)⁻¹)))) t := by
  have h1 := (((hasDerivAt_inv ht).fun_pow 2).const_mul (12 : ℝ)).const_mul
    (if μ = ν ∧ μ = 0 then (1 : ℝ) else 0)
  have h2 := (((hasDerivAt_inv ht).fun_pow 6).const_mul (-8 : ℝ)).const_mul
    (if μ = ν ∧ μ ≠ 0 then (1 : ℝ) else 0)
  refine (h1.add h2).congr_deriv ?_
  norm_num

/-- ∂_k G^{μν} for the witness on U: only ∂_0 is nonzero, ∂_0 G^00 = −24/t³ and
∂_0 G^ii = 48/t⁷. -/
theorem pd_einsteinUp_flrwT2 (x : X4) (hx : x ∈ U) (k μ ν : Fin 4) :
    pd k (fun y => einsteinUp flrwT2 y μ ν) x =
      if k = 0 then
        (if μ = ν ∧ μ = 0 then 1 else 0) * (12 * (2 * (x 0)⁻¹ * (-(x 0 ^ 2)⁻¹))) +
          (if μ = ν ∧ μ ≠ 0 then 1 else 0) * (-8 * (6 * (x 0)⁻¹ ^ 5 * (-(x 0 ^ 2)⁻¹)))
      else 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  apply pd_of_eventuallyEq _ (hasDerivAt_einsteinUpT2 μ ν hx0.ne')
  filter_upwards [isOpen_U.mem_nhds hx] with y hy
  exact einsteinUp_flrwT2 y hy μ ν

/-- **Theorem B (the Bianchi identity's instance).** ∇_μ G^{μν} = 0 at every point of U, by
explicit computation for the witness. -/
theorem covDiv_einsteinUp_flrwT2 (x : X4) (hx : x ∈ U) (ν : Fin 4) :
    covDiv flrwT2 (einsteinUp flrwT2) x ν = 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  unfold covDiv
  simp only [pd_einsteinUp_flrwT2 x hx, christoffel_flrwT2 x h0, einsteinUp_flrwT2 x hx]
  fin_cases ν
  · simp [Fin.sum_univ_four, gammaT2, cA, cB, einsteinUpT2]
    field_simp
    ring
  all_goals simp [Fin.sum_univ_four, gammaT2, cA, cB, einsteinUpT2]

/-- **Theorem B (the source).** The source T = 0 has zero covariant divergence, for every metric
and at every point. -/
theorem covDiv_zero (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (ν : Fin 4) :
    covDiv g 0 x ν = 0 := by
  simp [covDiv, pd]

/-- The source T = 0 has T_{μν} = 0 for every metric. -/
theorem lower_zero (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (μ ν : Fin 4) :
    lower g 0 x μ ν = 0 := by
  simp [lower]

/-- Control: for the constant metric η the definitions give G_{μν} = 0 at every point, so the
conclusion of the implication can hold, and its failure for the witness does not come from
degenerate definitions. -/
theorem einstein_minkowski (x : X4) (μ ν : Fin 4) : einstein (fun _ => eta) x μ ν = 0 := by
  simp [einstein, scalarCurv, ricci, riemann, christoffel, pd]

/-! ## 5. The theorems -/

/-- **Theorem C (the main theorem).** For every κ, the implication
"∇_μ T^{μν} = 0 and ∇_μ G^{μν} = 0 on U imply G_{μν} = κ T_{μν} on U, for every smooth
symmetric metric nondegenerate on U and every smooth symmetric (2,0) tensor T" is false.
Witness: (flrwT2, 0). -/
theorem conservation_and_bianchi_do_not_imply_einstein (κ : ℝ) :
    ¬ ConservationAndBianchiImplyEinstein κ := by
  intro h
  have hU : (fun _ => (1 : ℝ)) ∈ U := one_mem_U
  have key := h flrwT2 0 flrwT2_isMetricOn zero_smoothOn (fun x _ => by simp)
    (fun x _ ν => covDiv_zero flrwT2 x ν) covDiv_einsteinUp_flrwT2 _ hU 0 0
  rw [einstein_flrwT2_00 _ hU, lower_zero] at key
  norm_num at key

/-- No coupling constant works: there is no κ for which the implication holds. -/
theorem no_coupling_constant_makes_it_true :
    ¬ ∃ κ : ℝ, ConservationAndBianchiImplyEinstein κ := by
  rintro ⟨κ, hκ⟩
  exact conservation_and_bianchi_do_not_imply_einstein κ hκ

/-- The implication fails at every point of U: for the witness, G_00(x) = 12/t² ≠ κ·0. -/
theorem einstein_fails_at_every_point (κ : ℝ) (x : X4) (hx : x ∈ U) :
    einstein flrwT2 x 0 0 ≠ κ * lower flrwT2 0 x 0 0 := by
  have hx0 : (0 : ℝ) < x 0 := hx
  rw [einstein_flrwT2_00 x hx, lower_zero, mul_zero]
  positivity

/-- **Theorem D (every point).** For every κ and Λ, at every point of U some component of the
witness has G_{μν} ≠ κ·0 − Λ g_{μν}: G_00 = Λ would need Λ = 12/t², G_11 = −Λ t⁴ would need
Λ = 8/t². -/
theorem not_cosmological_vacuum_at_every_point (κ Λ : ℝ) (x : X4) (hx : x ∈ U) :
    ∃ μ ν : Fin 4, einstein flrwT2 x μ ν ≠ κ * 0 - Λ * flrwT2 x μ ν := by
  have hx0 : (0 : ℝ) < x 0 := hx
  have h0 : x 0 ≠ 0 := hx0.ne'
  by_cases hΛ : Λ * x 0 ^ 2 = 12
  · refine ⟨1, 1, ?_⟩
    rw [einstein_flrwT2_spatial x hx 1 (by decide), flrwT2_apply]
    simp only [mul_zero, zero_sub]
    intro hc
    have h2 : (0 : ℝ) < x 0 ^ 2 := by positivity
    norm_num at hc
    nlinarith
  · refine ⟨0, 0, ?_⟩
    rw [einstein_flrwT2_00 x hx, flrwT2_apply]
    intro hc
    apply hΛ
    norm_num at hc
    field_simp at hc
    linarith

/-- **Theorem D.** For every κ and every Λ there is a point of U where
G_{μν} ≠ κ·0 − Λ g_{μν}: the witness is not the vacuum with a cosmological constant. -/
theorem not_cosmological_vacuum (κ Λ : ℝ) :
    ∃ x ∈ U, ∃ μ ν : Fin 4, einstein flrwT2 x μ ν ≠ κ * 0 - Λ * flrwT2 x μ ν := by
  have hU : (fun _ => (1 : ℝ)) ∈ U := one_mem_U
  exact ⟨_, hU, not_cosmological_vacuum_at_every_point κ Λ _ hU⟩

/-- **Theorem D (the implication with a cosmological term).** For every κ and Λ, the
implication "∇_μ T^{μν} = 0 and ∇_μ G^{μν} = 0 on U imply G_{μν} = κ T_{μν} − Λ g_{μν} on U"
is false. Witness: (flrwT2, 0). -/
theorem conservation_and_bianchi_do_not_imply_einstein_lambda (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLambda κ Λ := by
  intro h
  have hU : (fun _ => (1 : ℝ)) ∈ U := one_mem_U
  obtain ⟨μ, ν, hne⟩ := not_cosmological_vacuum_at_every_point κ Λ _ hU
  apply hne
  have key := h flrwT2 0 flrwT2_isMetricOn zero_smoothOn (fun x _ => by simp)
    (fun x _ ν => covDiv_zero flrwT2 x ν) covDiv_einsteinUp_flrwT2 _ hU μ ν
  rw [key, lower_zero]

/-- **Theorem C, narrowest form.** For every κ and Λ, the implication restricted to Lorentzian
metrics, with a cosmological term, is false. Witness: (flrwT2, 0). -/
theorem conservation_and_bianchi_do_not_imply_einstein_lorentzian (κ Λ : ℝ) :
    ¬ ConservationAndBianchiImplyEinsteinLorentzian κ Λ := by
  intro h
  have hU : (fun _ => (1 : ℝ)) ∈ U := one_mem_U
  obtain ⟨μ, ν, hne⟩ := not_cosmological_vacuum_at_every_point κ Λ _ hU
  apply hne
  have key := h flrwT2 0 flrwT2_isLorentzianOn zero_smoothOn (fun x _ => by simp)
    (fun x _ ν => covDiv_zero flrwT2 x ν) covDiv_einsteinUp_flrwT2 _ hU μ ν
  rw [key, lower_zero]

end Proofs.KnownFalse

/-! ## 6. Axioms of every theorem -/

#print axioms Proofs.KnownFalse.isOpen_U
#print axioms Proofs.KnownFalse.one_mem_U
#print axioms Proofs.KnownFalse.flrwT2_apply
#print axioms Proofs.KnownFalse.flrwT2_contDiff
#print axioms Proofs.KnownFalse.flrwT2_symm
#print axioms Proofs.KnownFalse.flrwT2_det
#print axioms Proofs.KnownFalse.flrwT2_isMetricOn
#print axioms Proofs.KnownFalse.flrwT2_isLorentzianOn
#print axioms Proofs.KnownFalse.zero_smoothOn
#print axioms Proofs.KnownFalse.pd_of_eventuallyEq
#print axioms Proofs.KnownFalse.pd_flrwT2
#print axioms Proofs.KnownFalse.metricInv_flrwT2
#print axioms Proofs.KnownFalse.christoffel_flrwT2
#print axioms Proofs.KnownFalse.christoffel_flrwT2_values
#print axioms Proofs.KnownFalse.hasDerivAt_gammaT2
#print axioms Proofs.KnownFalse.pd_christoffel_flrwT2
#print axioms Proofs.KnownFalse.ricci_flrwT2
#print axioms Proofs.KnownFalse.scalarCurv_flrwT2
#print axioms Proofs.KnownFalse.einstein_flrwT2
#print axioms Proofs.KnownFalse.einstein_flrwT2_00
#print axioms Proofs.KnownFalse.einstein_flrwT2_spatial
#print axioms Proofs.KnownFalse.einstein_flrwT2_offdiag
#print axioms Proofs.KnownFalse.einsteinUp_flrwT2
#print axioms Proofs.KnownFalse.hasDerivAt_einsteinUpT2
#print axioms Proofs.KnownFalse.pd_einsteinUp_flrwT2
#print axioms Proofs.KnownFalse.covDiv_einsteinUp_flrwT2
#print axioms Proofs.KnownFalse.covDiv_zero
#print axioms Proofs.KnownFalse.lower_zero
#print axioms Proofs.KnownFalse.einstein_minkowski
#print axioms Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein
#print axioms Proofs.KnownFalse.no_coupling_constant_makes_it_true
#print axioms Proofs.KnownFalse.einstein_fails_at_every_point
#print axioms Proofs.KnownFalse.not_cosmological_vacuum_at_every_point
#print axioms Proofs.KnownFalse.not_cosmological_vacuum
#print axioms Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein_lambda
#print axioms Proofs.KnownFalse.conservation_and_bianchi_do_not_imply_einstein_lorentzian
