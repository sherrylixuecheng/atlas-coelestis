/-
  ProductEfronStein.lean
  Unconditional product-space Efron-Stein variance inequality via exact
  martingale-difference orthogonal decomposition, Jensen contraction,
  independent-copy symmetrization, additive saturation, parity overshoot,
  and measure-free general-distribution seminorm bound.
  Module 2 of ARR-2026-6TNWJANDFS91097E (v2), Theorems 13-24.
-/

import OrderedFieldAndProb

namespace EfronSteinPolymerB6

open Lean.Grind

section ProductEfronStein

variable {K : Type} [OrdFieldEnv K]

/-- Finite product configuration space indexed by a list of finite alphabet sizes. -/
def ProdSpace : List Nat → Type
  | [] => Unit
  | m :: ms => Fin m × ProdSpace ms

/-- Product probability distribution on `ProdSpace dims`. -/
def ProdDist (K : Type) [OrdFieldEnv K] : List Nat → Type
  | [] => Unit
  | m :: ms => FinDist K m × ProdDist K ms

/-- Expectation under a product distribution `μ` on `ProdSpace dims`. -/
def prodExp : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) → K
  | [], _, f => f ()
  | _ :: _, (μ0, μr), f => finExp μ0 (fun a => prodExp μr (fun b => f (a, b)))

/-- Variance under a product distribution `μ` on `ProdSpace dims`. -/
def prodVar {dims : List Nat} (μ : ProdDist K dims) (f : ProdSpace dims → K) : K :=
  let m := prodExp μ f
  prodExp μ (fun x => (f x - m) * (f x - m))

/-- Covariance under a product distribution `μ` on `ProdSpace dims`. -/
def prodCov {dims : List Nat} (μ : ProdDist K dims) (f h : ProdSpace dims → K) : K :=
  let mf := prodExp μ f
  let mh := prodExp μ h
  prodExp μ (fun x => (f x - mf) * (h x - mh))

theorem finExp_congr' {n : Nat} (μ : FinDist K n) {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finExp μ f = finExp μ g := by
  simp only [finExp]
  exact finSum_congr (fun i => by rw [h i])

theorem prodExp_const : {dims : List Nat} → (μ : ProdDist K dims) → (c : K) →
    prodExp μ (fun _ => c) = c
  | [], _, _ => rfl
  | _ :: _, (μ0, μr), c => by
    simp only [prodExp]
    rw [finExp_congr' μ0 (fun _ => prodExp_const μr c), finExp_const]

theorem prodExp_congr : {dims : List Nat} → (μ : ProdDist K dims) →
    {f g : ProdSpace dims → K} → (∀ x, f x = g x) → prodExp μ f = prodExp μ g
  | [], _, _, _, h => h ()
  | _ :: _, (μ0, μr), _, _, h => by
    simp only [prodExp, finExp]
    exact finSum_congr (fun a => by rw [prodExp_congr μr (fun b => h (a, b))])

theorem prodExp_add : {dims : List Nat} → (μ : ProdDist K dims) →
    (f g : ProdSpace dims → K) → prodExp μ (fun x => f x + g x) = prodExp μ f + prodExp μ g
  | [], _, _, _ => rfl
  | _ :: _, (μ0, μr), f, g => by
    simp only [prodExp]
    have h1 : (fun a => prodExp μr (fun b => f (a, b) + g (a, b))) =
        (fun a => prodExp μr (fun b => f (a, b)) + prodExp μr (fun b => g (a, b))) := by
      funext a; exact prodExp_add μr _ _
    rw [h1, finExp_add]

theorem prodExp_sub : {dims : List Nat} → (μ : ProdDist K dims) →
    (f g : ProdSpace dims → K) → prodExp μ (fun x => f x - g x) = prodExp μ f - prodExp μ g
  | [], _, _, _ => rfl
  | _ :: _, (μ0, μr), f, g => by
    simp only [prodExp]
    have h1 : (fun a => prodExp μr (fun b => f (a, b) - g (a, b))) =
        (fun a => prodExp μr (fun b => f (a, b)) - prodExp μr (fun b => g (a, b))) := by
      funext a; exact prodExp_sub μr _ _
    rw [h1, finExp_sub]

theorem prodExp_mul_left : {dims : List Nat} → (μ : ProdDist K dims) →
    (c : K) → (f : ProdSpace dims → K) → prodExp μ (fun x => c * f x) = c * prodExp μ f
  | [], _, _, _ => rfl
  | _ :: _, (μ0, μr), c, f => by
    simp only [prodExp]
    have h1 : (fun a => prodExp μr (fun b => c * f (a, b))) =
        (fun a => c * prodExp μr (fun b => f (a, b))) := by
      funext a; exact prodExp_mul_left μr c _
    rw [h1, finExp_mul_left]

theorem prodExp_nonneg : {dims : List Nat} → (μ : ProdDist K dims) →
    {f : ProdSpace dims → K} → (∀ x, (0 : K) ≤ f x) → (0 : K) ≤ prodExp μ f
  | [], _, _, hf => hf ()
  | _ :: _, (μ0, μr), _, hf => by
    simp only [prodExp]
    exact finExp_nonneg μ0 (fun a => prodExp_nonneg μr (fun b => hf (a, b)))

theorem prodExp_le : {dims : List Nat} → (μ : ProdDist K dims) →
    {f g : ProdSpace dims → K} → (∀ x, f x ≤ g x) → prodExp μ f ≤ prodExp μ g
  | [], _, _, _, h => h ()
  | _ :: _, (μ0, μr), _, _, h => by
    simp only [prodExp]
    exact finExp_le μ0 (fun a => prodExp_le μr (fun b => h (a, b)))

theorem prodExp_jensen_sq : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) →
    prodExp μ f * prodExp μ f ≤ prodExp μ (fun x => f x * f x)
  | [], _, f => by
    simp only [prodExp]; grind
  | _ :: _, (μ0, μr), f => by
    simp only [prodExp]
    have h1 := finSum_jensen_sq μ0.w (fun a => prodExp μr (fun b => f (a, b))) μ0.nonneg μ0.sum_one
    have h2 : finExp μ0 (fun a => prodExp μr (fun b => f (a, b)) * prodExp μr (fun b => f (a, b))) ≤
        finExp μ0 (fun a => prodExp μr (fun b => f (a, b) * f (a, b))) :=
      finExp_le μ0 (fun a => prodExp_jensen_sq μr (fun b => f (a, b)))
    exact Std.IsPreorder.le_trans _ _ _ h1 h2

theorem prodExp_cauchy_schwarz_sq : {dims : List Nat} → (μ : ProdDist K dims) →
    (f h : ProdSpace dims → K) →
    prodExp μ (fun x => f x * h x) * prodExp μ (fun x => f x * h x) ≤
      prodExp μ (fun x => f x * f x) * prodExp μ (fun x => h x * h x) := by
  intro dims μ f h
  let A := prodExp μ (fun x => f x * f x)
  let B := prodExp μ (fun x => f x * h x)
  let C := prodExp μ (fun x => h x * h x)
  change B * B ≤ A * C
  have hA : (0 : K) ≤ A := prodExp_nonneg μ (fun x => sq_nonneg (f x))
  have hC : (0 : K) ≤ C := prodExp_nonneg μ (fun x => sq_nonneg (h x))
  have hquad : ∀ t : K, (0 : K) ≤ A * (t * t) + (2 * B) * t + C := by
    intro t
    have hnn : (0 : K) ≤ prodExp μ (fun x => (f x * t + h x) * (f x * t + h x)) :=
      prodExp_nonneg μ (fun x => sq_nonneg (f x * t + h x))
    have hexp : prodExp μ (fun x => (f x * t + h x) * (f x * t + h x)) =
        A * (t * t) + (2 * B) * t + C := by
      have h1 : prodExp μ (fun x => (f x * t + h x) * (f x * t + h x)) =
          prodExp μ (fun x => (t * t) * (f x * f x) + ((2 * t) * (f x * h x) + h x * h x)) :=
        prodExp_congr μ (fun x => by grind)
      rw [h1, prodExp_add, prodExp_add, prodExp_mul_left, prodExp_mul_left]
      change (t * t) * A + ((2 * t) * B + C) = A * (t * t) + 2 * B * t + C
      grind
    rw [hexp] at hnn; exact hnn
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_cases hBz : B = 0
      · exact hBz
      · exfalso
        have ht := hquad (-(C + 1) / (2 * B))
        rw [hA0] at ht
        have h2B : 2 * B ≠ 0 := by
          have h2 : (0 : K) < 2 := zero_lt_two_k; grind
        have hsimp : (2 * B) * (-(C + 1) / (2 * B)) = -(C + 1) := by grind
        have h1 : (0 : K) < 1 := zero_lt_one_k
        grind
    rw [hA0, hB0]; grind
  · have ht := hquad (-B / A)
    have hmul := mul_le_mul_left_nonneg hA ht
    have h1 : A * (-B / A) = -B := by grind
    have hsimp : A * (A * ((-B / A) * (-B / A)) + 2 * B * (-B / A) + C) = A * C - B * B := by
      calc A * (A * ((-B / A) * (-B / A)) + 2 * B * (-B / A) + C)
          = (A * (-B / A)) * (A * (-B / A)) + 2 * B * (A * (-B / A)) + A * C := by grind
        _ = (-B) * (-B) + 2 * B * (-B) + A * C := by rw [h1]
        _ = A * C - B * B := by grind
    grind

theorem prodVar_expand {dims : List Nat} (μ : ProdDist K dims) (f : ProdSpace dims → K) :
    prodVar μ f = prodExp μ (fun x => f x * f x) - prodExp μ f * prodExp μ f := by
  let m := prodExp μ f
  change prodExp μ (fun x => (f x - m) * (f x - m)) = prodExp μ (fun x => f x * f x) - m * m
  have h1 : prodExp μ (fun x => (f x - m) * (f x - m)) =
      prodExp μ (fun x => f x * f x - ((2 * m) * f x - m * m)) :=
    prodExp_congr μ (fun x => by grind)
  rw [h1, prodExp_sub, prodExp_sub, prodExp_mul_left, prodExp_const]
  change prodExp μ (fun x => f x * f x) - (2 * m * m - m * m) =
    prodExp μ (fun x => f x * f x) - m * m
  grind

theorem prodVar_nonneg {dims : List Nat} (μ : ProdDist K dims) (f : ProdSpace dims → K) :
    (0 : K) ≤ prodVar μ f :=
  prodExp_nonneg μ (fun x => sq_nonneg (f x - prodExp μ f))

/-- Doob martingale difference `D_k(x) = E[f | x_0..x_k] - E[f | x_0..x_{k-1}]` on `ProdSpace dims`. -/
def martingaleDiff : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) →
    Fin dims.length → ProdSpace dims → K
  | [], _, _, k, _ => Fin.elim0 k
  | _ :: _, (μ0, μr), f, k, (a, b) =>
    if _ : k.val = 0 then
      prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))
    else
      martingaleDiff μr (fun b' => f (a, b'))
        ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩ b

/-- Doob martingale seminorm squared `sigma_Doob(f)^2 = sum_k E[D_k^2]`. -/
def doobSeminormSq : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) → K
  | [], _, _ => 0
  | _ :: _, (μ0, μr), f =>
    finVar μ0 (fun a => prodExp μr (fun b => f (a, b))) +
      finExp μ0 (fun a => doobSeminormSq μr (fun b => f (a, b)))

/-- Single-coordinate conditional variance `E_μ[Var_{μ_k}(f)]` for coordinate `k`. -/
def coordCondVar : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) →
    Fin dims.length → K
  | [], _, _, k => Fin.elim0 k
  | _ :: _, (μ0, μr), f, k =>
    if _ : k.val = 0 then
      prodExp μr (fun b => finVar μ0 (fun a => f (a, b)))
    else
      finExp μ0 (fun a => coordCondVar μr (fun b => f (a, b))
        ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩)

/-- Efron-Stein influence seminorm squared `sigma_ES(f)^2 = sum_k E_μ[Var_{μ_k}(f)]`. -/
def efronSteinSq : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) → K
  | [], _, _ => 0
  | _ :: _, (μ0, μr), f =>
    prodExp μr (fun b => finVar μ0 (fun a => f (a, b))) +
      finExp μ0 (fun a => efronSteinSq μr (fun b => f (a, b)))

/-- Independent-copy symmetrized squared difference `(1/2) sum_k E[(f(X) - f(X^(k)))^2]`. -/
def symmDiffSq : {dims : List Nat} → ProdDist K dims → (ProdSpace dims → K) → K
  | [], _, _ => 0
  | _ :: _, (μ0, μr), f =>
    (prodExp μr (fun b =>
      finSum (fun a => finSum (fun a' => μ0.w a * μ0.w a' * ((f (a, b) - f (a', b)) * (f (a, b) - f (a', b))))))) / 2 +
    finExp μ0 (fun a => symmDiffSq μr (fun b => f (a, b)))

/-- Headline Theorem 13: Every Doob martingale difference has exact mean zero `E[D_k] = 0`. -/
theorem martingale_diff_zero_mean : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) → (k : Fin dims.length) →
    prodExp μ (martingaleDiff μ f k) = 0
  | [], _, _, k => Fin.elim0 k
  | _ :: _, (μ0, μr), f, k => by
    simp only [prodExp, martingaleDiff]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]
      have hconst : ∀ a, prodExp μr (fun _ =>
          prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) =
          prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b'))) :=
        fun a => prodExp_const μr _
      have h1 : finExp μ0 (fun a => prodExp μr (fun _ =>
          prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b'))))) =
          finExp μ0 (fun a => prodExp μr (fun b' => f (a, b')) -
            finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) :=
        finExp_congr' μ0 (fun a => hconst a)
      rw [h1, finExp_sub, finExp_const]; grind
    · simp only [hk, ↓reduceDIte]
      have h1 : ∀ a, prodExp μr (martingaleDiff μr (fun b' => f (a, b'))
          ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩) = 0 :=
        fun a => martingale_diff_zero_mean μr (fun b' => f (a, b')) _
      have h2 : finExp μ0 (fun a => prodExp μr (martingaleDiff μr (fun b' => f (a, b'))
          ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩)) =
          finExp μ0 (fun _ => (0 : K)) :=
        finExp_congr' μ0 (fun a => h1 a)
      rw [h2, finExp_const]

/-- Headline Theorem 14: Exact pairwise orthogonality of Doob martingale differences `E[D_j * D_k] = 0` for `j != k`. -/
theorem martingale_diff_orthogonal : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) → {j k : Fin dims.length} → j ≠ k →
    prodExp μ (fun x => martingaleDiff μ f j x * martingaleDiff μ f k x) = 0
  | [], _, _, j, _, _ => Fin.elim0 j
  | _ :: ms, (μ0, μr), f, j, k, hne => by
    simp only [prodExp, martingaleDiff]
    by_cases hj : j.val = 0
    · by_cases hk : k.val = 0
      · exfalso; apply hne; exact Fin.ext (by omega)
      · simp only [hj, hk, ↓reduceDIte]
        have hinner : ∀ a, prodExp μr (fun b =>
            (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩ b) = 0 := by
          intro a
          rw [prodExp_mul_left, martingale_diff_zero_mean μr (fun b' => f (a, b'))]
          grind
        have hsum : finExp μ0 (fun a => prodExp μr (fun b =>
            (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩ b)) =
            finExp μ0 (fun _ => (0 : K)) :=
          finExp_congr' μ0 (fun a => hinner a)
        rw [hsum, finExp_const]
    · by_cases hk : k.val = 0
      · simp only [hj, hk, ↓reduceDIte]
        have hinner : ∀ a, prodExp μr (fun b =>
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ b *
            (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b'))))) = 0 := by
          intro a
          have hcomm : prodExp μr (fun b =>
              martingaleDiff μr (fun b' => f (a, b'))
                ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ b *
              (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b'))))) =
            prodExp μr (fun b =>
              (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
              martingaleDiff μr (fun b' => f (a, b'))
                ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ b) :=
            prodExp_congr μr (fun b => by grind)
          rw [hcomm, prodExp_mul_left, martingale_diff_zero_mean μr (fun b' => f (a, b'))]
          grind
        have hsum : finExp μ0 (fun a => prodExp μr (fun b =>
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ b *
            (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))))) =
            finExp μ0 (fun _ => (0 : K)) :=
          finExp_congr' μ0 (fun a => hinner a)
        rw [hsum, finExp_const]
      · simp only [hj, hk, ↓reduceDIte]
        have hne' : (⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ : Fin ms.length) ≠
            ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩ := by
          intro heq; apply hne; apply Fin.ext
          have hv : j.val - 1 = k.val - 1 := congrArg Fin.val heq
          omega
        have hinner : ∀ a, prodExp μr (fun b =>
            martingaleDiff μr (fun b' => f (a, b')) _ b *
            martingaleDiff μr (fun b' => f (a, b')) _ b) = 0 :=
          fun a => martingale_diff_orthogonal μr (fun b' => f (a, b')) hne'
        have hsum : finExp μ0 (fun a => prodExp μr (fun b =>
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩ b *
            martingaleDiff μr (fun b' => f (a, b'))
              ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩ b)) =
            finExp μ0 (fun _ => (0 : K)) :=
          finExp_congr' μ0 (fun a => hinner a)
        rw [hsum, finExp_const]

/-- Headline Theorem 15: Exact Doob martingale-difference variance telescoping `Var(f) = sigma_Doob(f)^2`. -/
theorem martingale_var_telescoping : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) →
    prodVar μ f = doobSeminormSq μ f
  | [], _, f => by
    simp only [prodVar, prodExp, doobSeminormSq]; grind
  | m :: ms, (μ0, μr), f => by
    rw [prodVar_expand (dims := m :: ms) (μ0, μr) f]
    simp only [prodExp, doobSeminormSq]
    have ih : ∀ a, prodVar μr (fun b => f (a, b)) = doobSeminormSq μr (fun b => f (a, b)) :=
      fun a => martingale_var_telescoping μr (fun b => f (a, b))
    have hsum : finExp μ0 (fun a => doobSeminormSq μr (fun b => f (a, b))) =
        finExp μ0 (fun a => prodExp μr (fun b => f (a, b) * f (a, b)) -
          prodExp μr (fun b => f (a, b)) * prodExp μr (fun b => f (a, b))) :=
      finExp_congr' μ0 (fun a => by rw [← ih a, prodVar_expand])
    rw [hsum, finExp_sub, finProb_var_expand]
    grind

/-- Headline Theorem 16: Jensen contraction of conditional variance under product marginals
    `Var_{μ0}(E_{μr}[f]) <= E_{μr}[Var_{μ0}(f)]`. -/
theorem jensen_conditional_var_contraction {m : Nat} {ms : List Nat}
    (μ0 : FinDist K m) (μr : ProdDist K ms) (f : Fin m → ProdSpace ms → K) :
    finVar μ0 (fun a => prodExp μr (fun b => f a b)) ≤
      prodExp μr (fun b => finVar μ0 (fun a => f a b)) := by
  have h2pos : (0 : K) < (2 : K) := zero_lt_two_k
  have hlhs := finProb_var_symmetrization μ0 (fun a => prodExp μr (fun b => f a b))
  have hcomm_sum : ∀ {k : Nat} (g : Fin k → ProdSpace ms → K),
      prodExp μr (fun b => finSum (fun i => g i b)) =
      finSum (fun i => prodExp μr (fun b => g i b)) := by
    intro k g
    induction k with
    | zero => simp only [finSum]; exact prodExp_const μr 0
    | succ r ihr =>
      simp only [finSum]
      rw [prodExp_add, ihr (fun i b => g i.castSucc b)]
  have hrhs : 2 * prodExp μr (fun b => finVar μ0 (fun a => f a b)) =
      finSum (fun a => finSum (fun a' => μ0.w a * μ0.w a' *
        prodExp μr (fun b => (f a b - f a' b) * (f a b - f a' b)))) := by
    calc 2 * prodExp μr (fun b => finVar μ0 (fun a => f a b))
        = prodExp μr (fun b => 2 * finVar μ0 (fun a => f a b)) := (prodExp_mul_left μr _ _).symm
      _ = prodExp μr (fun b => finSum (fun a => finSum (fun a' =>
            μ0.w a * μ0.w a' * ((f a b - f a' b) * (f a b - f a' b))))) :=
          prodExp_congr μr (fun b => finProb_var_symmetrization μ0 (fun a => f a b))
      _ = finSum (fun a => prodExp μr (fun b => finSum (fun a' =>
            μ0.w a * μ0.w a' * ((f a b - f a' b) * (f a b - f a' b))))) := hcomm_sum _
      _ = finSum (fun a => finSum (fun a' => prodExp μr (fun b =>
            μ0.w a * μ0.w a' * ((f a b - f a' b) * (f a b - f a' b))))) :=
          finSum_congr (fun a => hcomm_sum _)
      _ = finSum (fun a => finSum (fun a' => μ0.w a * μ0.w a' *
            prodExp μr (fun b => (f a b - f a' b) * (f a b - f a' b)))) :=
          finSum_congr (fun a => finSum_congr (fun a' => prodExp_mul_left μr _ _))
  have h2le : 2 * finVar μ0 (fun a => prodExp μr (fun b => f a b)) ≤
      2 * prodExp μr (fun b => finVar μ0 (fun a => f a b)) := by
    rw [hlhs, hrhs]
    apply finSum_le_finSum; intro a
    apply finSum_le_finSum; intro a'
    have hdiff : prodExp μr (fun b => f a b) - prodExp μr (fun b => f a' b) =
        prodExp μr (fun b => f a b - f a' b) := (prodExp_sub μr _ _).symm
    rw [hdiff]
    exact mul_le_mul_left_nonneg (mul_nonneg_of (μ0.nonneg a) (μ0.nonneg a'))
      (prodExp_jensen_sq μr (fun b => f a b - f a' b))
  have hdiv := div_le_div_of_pos h2le h2pos
  have h2ne : (2 : K) ≠ 0 := by grind
  grind

/-- Headline Theorem 17: Per-coordinate domination `E[D_k^2] <= E[Var_k(f)]` under product measure. -/
theorem doob_le_coord_cond_var : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) → (k : Fin dims.length) →
    prodExp μ (fun x => martingaleDiff μ f k x * martingaleDiff μ f k x) ≤ coordCondVar μ f k
  | [], _, _, k => Fin.elim0 k
  | _ :: _, (μ0, μr), f, k => by
    simp only [prodExp, martingaleDiff, coordCondVar]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]
      have hconst : ∀ a, prodExp μr (fun _ =>
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b'))))) =
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) :=
        fun a => prodExp_const μr _
      have hlhs : finExp μ0 (fun a => prodExp μr (fun _ =>
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))) *
          (prodExp μr (fun b' => f (a, b')) - finExp μ0 (fun a' => prodExp μr (fun b' => f (a', b')))))) =
          finVar μ0 (fun a => prodExp μr (fun b' => f (a, b'))) :=
        finExp_congr' μ0 (fun a => hconst a)
      rw [hlhs]
      exact jensen_conditional_var_contraction μ0 μr (fun a b => f (a, b))
    · simp only [hk, ↓reduceDIte]
      exact finExp_le μ0 (fun a => doob_le_coord_cond_var μr (fun b => f (a, b))
        ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩)

/-- Headline Theorem 18: Unconditional Product-Space Efron-Stein Inequality
    `Var_μ(f) <= sigma_ES(f)^2` for arbitrary finite product spaces `ProdSpace dims`. -/
theorem efron_stein_product_inequality : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) →
    prodVar μ f ≤ efronSteinSq μ f
  | [], _, f => by
    simp only [prodVar, prodExp, efronSteinSq]; grind
  | m :: ms, (μ0, μr), f => by
    rw [martingale_var_telescoping (dims := m :: ms) (μ0, μr) f]
    simp only [doobSeminormSq, efronSteinSq]
    have hhead := jensen_conditional_var_contraction μ0 μr (fun a b => f (a, b))
    have htail : finExp μ0 (fun a => doobSeminormSq μr (fun b => f (a, b))) ≤
        finExp μ0 (fun a => efronSteinSq μr (fun b => f (a, b))) := by
      apply finExp_le μ0; intro a
      rw [← martingale_var_telescoping μr (fun b => f (a, b))]
      exact efron_stein_product_inequality μr (fun b => f (a, b))
    grind

/-- Headline Theorem 19: Exact independent-copy symmetrization identity
    `sigma_ES(f)^2 = (1/2) sum_k E[(f(X) - f(X^(k)))^2]`. -/
theorem efron_stein_symmetrization_identity : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) →
    efronSteinSq μ f = symmDiffSq μ f
  | [], _, _ => rfl
  | _ :: _, (μ0, μr), f => by
    simp only [efronSteinSq, symmDiffSq]
    have h2ne : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
    have hhead : prodExp μr (fun b => finVar μ0 (fun a => f (a, b))) =
        (prodExp μr (fun b => finSum (fun a => finSum (fun a' =>
          μ0.w a * μ0.w a' * ((f (a, b) - f (a', b)) * (f (a, b) - f (a', b))))))) / 2 := by
      have h1 : prodExp μr (fun b => finSum (fun a => finSum (fun a' =>
          μ0.w a * μ0.w a' * ((f (a, b) - f (a', b)) * (f (a, b) - f (a', b)))))) =
          2 * prodExp μr (fun b => finVar μ0 (fun a => f (a, b))) := by
        rw [← prodExp_mul_left]
        exact prodExp_congr μr (fun b => (finProb_var_symmetrization μ0 (fun a => f (a, b))).symm)
      rw [h1]; grind
    have htail : finExp μ0 (fun a => efronSteinSq μr (fun b => f (a, b))) =
        finExp μ0 (fun a => symmDiffSq μr (fun b => f (a, b))) :=
      finExp_congr' μ0 (fun a => efron_stein_symmetrization_identity μr (fun b => f (a, b)))
    rw [hhead, htail]

/-- Sum of quarter squared coordinate oscillation bounds `(1/4) sum_k c_k^2`. -/
def quarterOscSum : {dims : List Nat} → (Fin dims.length → K) → K
  | [], _ => 0
  | _ :: _, c => (c ⟨0, by simp⟩ * c ⟨0, by simp⟩) / 4 +
      quarterOscSum (fun k => c ⟨k.val + 1, by have := k.isLt; simp; omega⟩)

/-- Bounded-differences coordinate predicate on `ProdSpace dims`. -/
def HasBoundedDiffs : {dims : List Nat} → (ProdSpace dims → K) → (Fin dims.length → K) → Prop
  | [], _, _ => True
  | _ :: _, f, c =>
    (0 : K) ≤ c ⟨0, by simp⟩ ∧
    (∀ b, ∃ lo hi : K, hi - lo ≤ c ⟨0, by simp⟩ ∧ (∀ a, lo ≤ f (a, b)) ∧ (∀ a, f (a, b) ≤ hi)) ∧
    (∀ a, HasBoundedDiffs (fun b => f (a, b)) (fun k => c ⟨k.val + 1, by have := k.isLt; simp only [List.length_cons]; omega⟩))

/-- Headline Theorem 20: Unconditional bounded-differences variance inequality
    `Var_μ(f) <= (1/4) sum_k c_k^2` on arbitrary finite product spaces. -/
theorem efron_stein_bounded_differences : {dims : List Nat} → (μ : ProdDist K dims) →
    (f : ProdSpace dims → K) → (c : Fin dims.length → K) →
    HasBoundedDiffs f c →
    prodVar μ f ≤ quarterOscSum c := by
  intro dims μ f c hbd
  have hes : efronSteinSq μ f ≤ quarterOscSum c := by
    induction dims with
    | nil => simp only [efronSteinSq, quarterOscSum]; grind
    | cons m ms ih =>
      rcases μ with ⟨μ0, μr⟩
      rcases hbd with ⟨hc0, hosc0, hrest⟩
      simp only [efronSteinSq, quarterOscSum]
      have hhead : prodExp μr (fun b => finVar μ0 (fun a => f (a, b))) ≤
          (c ⟨0, by simp⟩ * c ⟨0, by simp⟩) / 4 := by
        have hpt : ∀ b, finVar μ0 (fun a => f (a, b)) ≤ (c ⟨0, by simp⟩ * c ⟨0, by simp⟩) / 4 := by
          intro b
          rcases hosc0 b with ⟨lo, hi, hdiff, hlo, hhi⟩
          have hpop := popoviciu_var_le_quarter_osc_sq μ0 (fun a => f (a, b)) hlo hhi
          have hlo_le_hi : lo ≤ hi := by
            cases m with
            | zero =>
              exfalso
              have hsum0 : finSum μ0.w = 0 := rfl
              have h1 := μ0.sum_one
              have h01 : (0 : K) < 1 := zero_lt_one_k
              grind
            | succ k =>
              have h1 := hlo ⟨0, by omega⟩
              have h2 := hhi ⟨0, by omega⟩
              grind
          have hsq := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ hi - lo) hdiff
          have hsq2 := mul_le_mul_left_nonneg hc0 hdiff
          have hle := Std.IsPreorder.le_trans _ _ _ hsq hsq2
          exact Std.IsPreorder.le_trans _ _ _ hpop (div_le_div_of_pos hle zero_lt_four_k)
        have h1 := prodExp_le μr hpt
        rw [prodExp_const] at h1
        exact h1
      have htail : finExp μ0 (fun a => efronSteinSq μr (fun b => f (a, b))) ≤
          quarterOscSum (fun k => c ⟨k.val + 1, by have := k.isLt; simp; omega⟩) := by
        have h1 := finExp_le μ0 (fun a => ih μr (fun b => f (a, b)) _ (hrest a))
        rw [finExp_const] at h1
        exact h1
      grind
  exact Std.IsPreorder.le_trans _ _ _ (efron_stein_product_inequality μ f) hes

/-- Additive functional on `ProdSpace dims`: `c0 + sum_k g_k(x_k)`. -/
def AdditiveFunc (K : Type) : List Nat → Type
  | [] => K
  | m :: ms => (Fin m → K) × AdditiveFunc K ms

/-- Evaluation of an additive functional. -/
def evalAdditive : {dims : List Nat} → AdditiveFunc K dims → ProdSpace dims → K
  | [], c0, _ => c0
  | _ :: _, (g0, gr), (a, b) => g0 a + evalAdditive gr b

/-- Sum of marginal variances of an additive functional. -/
def sumMarginalVars : {dims : List Nat} → ProdDist K dims → AdditiveFunc K dims → K
  | [], _, _ => 0
  | _ :: _, (μ0, μr), (g0, gr) => finVar μ0 g0 + sumMarginalVars μr gr

/-- Headline Theorem 21: Exact saturation of Efron-Stein on ALL additive functionals
    `Var_μ(c0 + sum_k g_k) = sigma_ES(c0 + sum_k g_k)^2 = sum_k Var_{μ_k}(g_k)`. -/
theorem efron_stein_additive_saturation : {dims : List Nat} → (μ : ProdDist K dims) →
    (G : AdditiveFunc K dims) →
    prodVar μ (evalAdditive G) = efronSteinSq μ (evalAdditive G) ∧
    efronSteinSq μ (evalAdditive G) = sumMarginalVars μ G
  | [], _, _ => by
    simp only [prodVar, prodExp, efronSteinSq, sumMarginalVars, evalAdditive]; grind
  | m :: ms, (μ0, μr), (g0, gr) => by
    have ih := efron_stein_additive_saturation μr gr
    have hes : efronSteinSq (dims := m :: ms) (μ0, μr) (evalAdditive (dims := m :: ms) (g0, gr)) =
        sumMarginalVars (dims := m :: ms) (μ0, μr) (g0, gr) := by
      simp only [efronSteinSq, sumMarginalVars, evalAdditive]
      have hhead : prodExp μr (fun b => finVar μ0 (fun a => g0 a + evalAdditive gr b)) = finVar μ0 g0 := by
        have h1 : prodExp μr (fun b => finVar μ0 (fun a => g0 a + evalAdditive gr b)) =
            prodExp μr (fun _ => finVar μ0 g0) :=
          prodExp_congr μr (fun b => finProb_var_shift_invariant μ0 g0 (evalAdditive gr b))
        rw [h1, prodExp_const]
      have htail : finExp μ0 (fun a => efronSteinSq μr (fun b => g0 a + evalAdditive gr b)) =
          sumMarginalVars μr gr := by
        have hshift : ∀ a, efronSteinSq μr (fun b => g0 a + evalAdditive gr b) =
            efronSteinSq μr (evalAdditive gr) := by
          intro a
          have hgen : ∀ {ds : List Nat} (ν : ProdDist K ds) (h : ProdSpace ds → K) (c : K),
              efronSteinSq ν (fun y => c + h y) = efronSteinSq ν h := by
            intro ds
            induction ds with
            | nil => intro _ _ _; rfl
            | cons m' ms' ih' =>
              intro ⟨ν0, νr⟩ h c
              simp only [efronSteinSq]
              have ha : prodExp νr (fun b => finVar ν0 (fun x => c + h (x, b))) =
                  prodExp νr (fun b => finVar ν0 (fun x => h (x, b))) := by
                apply prodExp_congr νr; intro b
                have hcomm : (fun x => c + h (x, b)) = (fun x => h (x, b) + c) := by funext x; grind
                rw [hcomm, finProb_var_shift_invariant]
              have hb : finExp ν0 (fun x => efronSteinSq νr (fun b => c + h (x, b))) =
                  finExp ν0 (fun x => efronSteinSq νr (fun b => h (x, b))) := by
                simp only [finExp]
                exact finSum_congr (fun x => by rw [ih' νr (fun b => h (x, b)) c])
              rw [ha, hb]
          exact hgen μr (evalAdditive gr) (g0 a)
        have h1 : finExp μ0 (fun a => efronSteinSq μr (fun b => g0 a + evalAdditive gr b)) =
            finExp μ0 (fun _ => efronSteinSq μr (evalAdditive gr)) := by
          simp only [finExp]; exact finSum_congr (fun a => by rw [hshift a])
        rw [h1, finExp_const, ih.2]
      rw [hhead, htail]
    have hvar : prodVar (dims := m :: ms) (μ0, μr) (evalAdditive (dims := m :: ms) (g0, gr)) =
        sumMarginalVars (dims := m :: ms) (μ0, μr) (g0, gr) := by
      rw [martingale_var_telescoping (dims := m :: ms) (μ0, μr)]
      simp only [doobSeminormSq, sumMarginalVars, evalAdditive]
      have hhead : finVar μ0 (fun a => prodExp μr (fun b => g0 a + evalAdditive gr b)) = finVar μ0 g0 := by
        have h1 : (fun a => prodExp μr (fun b => g0 a + evalAdditive gr b)) =
            (fun a => g0 a + prodExp μr (evalAdditive gr)) := by
          funext a; rw [prodExp_add, prodExp_const]
        rw [h1, finProb_var_shift_invariant]
      have htail : finExp μ0 (fun a => doobSeminormSq μr (fun b => g0 a + evalAdditive gr b)) =
          sumMarginalVars μr gr := by
        have h1 : ∀ a, doobSeminormSq μr (fun b => g0 a + evalAdditive gr b) = sumMarginalVars μr gr := by
          intro a
          rw [← martingale_var_telescoping μr (fun b => g0 a + evalAdditive gr b)]
          have hshift : prodVar μr (fun b => g0 a + evalAdditive gr b) = prodVar μr (evalAdditive gr) := by
            simp only [prodVar]
            have hm : prodExp μr (fun b => g0 a + evalAdditive gr b) =
                g0 a + prodExp μr (evalAdditive gr) := by
              rw [prodExp_add, prodExp_const]
            rw [hm]
            exact prodExp_congr μr (fun b => by grind)
          rw [hshift, ih.1, ih.2]
        have h2 : finExp μ0 (fun a => doobSeminormSq μr (fun b => g0 a + evalAdditive gr b)) =
            finExp μ0 (fun _ => sumMarginalVars μr gr) := by
          simp only [finExp]; exact finSum_congr (fun a => by rw [h1 a])
        rw [h2, finExp_const]
      rw [hhead, htail]
    exact ⟨by rw [hvar, hes], hes⟩

/-- Headline Theorem 22: Product-measure covariance bound `Cov_μ(f,h)^2 <= sigma_ES(f)^2 * sigma_ES(h)^2`. -/
theorem efron_stein_product_covariance_sq {dims : List Nat} (μ : ProdDist K dims)
    (f h : ProdSpace dims → K) :
    prodCov μ f h * prodCov μ f h ≤ efronSteinSq μ f * efronSteinSq μ h := by
  have hcs : prodCov μ f h * prodCov μ f h ≤ prodVar μ f * prodVar μ h :=
    prodExp_cauchy_schwarz_sq μ (fun x => f x - prodExp μ f) (fun x => h x - prodExp μ h)
  have hf := efron_stein_product_inequality μ f
  have hh := efron_stein_product_inequality μ h
  have hvf := prodVar_nonneg μ f
  have hvh := prodVar_nonneg μ h
  have hes_f : (0 : K) ≤ efronSteinSq μ f := Std.IsPreorder.le_trans _ _ _ hvf hf
  have hprod_le : prodVar μ f * prodVar μ h ≤ efronSteinSq μ f * efronSteinSq μ h :=
    Std.IsPreorder.le_trans _ _ _
      (mul_le_mul_right_nonneg hvh hf)
      (mul_le_mul_left_nonneg hes_f hh)
  exact Std.IsPreorder.le_trans _ _ _ hcs hprod_le

/-- Uniform product measure on `n` binary spins `{-1, +1}^n`. -/
def unifBinaryDims : Nat → List Nat
  | 0 => []
  | n + 1 => 2 :: unifBinaryDims n

def unifBinaryDist (K : Type) [OrdFieldEnv K] : (n : Nat) → ProdDist K (unifBinaryDims n)
  | 0 => ()
  | n + 1 => (bernoulliHalf K, unifBinaryDist K n)

/-- Spin value `±1` for `Fin 2`. -/
def spinVal (i : Fin 2) : K := if i.val = 0 then (1 : K) else -(1 : K)

/-- `n`-spin parity observable `f_n(σ) = prod_{k=1}^n σ_k`. -/
def parityObs : (n : Nat) → ProdSpace (unifBinaryDims n) → K
  | 0, _ => 1
  | n + 1, (a, b) => spinVal a * parityObs n b

theorem parity_mean_zero (n : Nat) (hn : 0 < n) :
    prodExp (unifBinaryDist K n) (parityObs n) = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    change finExp (bernoulliHalf K) (fun a => prodExp (unifBinaryDist K k) (fun b => spinVal a * parityObs k b)) = 0
    have h1 : finExp (bernoulliHalf K) (fun a => prodExp (unifBinaryDist K k) (fun b => spinVal a * parityObs k b)) =
        finExp (bernoulliHalf K) (fun a => spinVal a * prodExp (unifBinaryDist K k) (parityObs k)) :=
      finExp_congr' (bernoulliHalf K) (fun a => prodExp_mul_left (unifBinaryDist K k) (spinVal a) (parityObs k))
    rw [h1]
    simp only [finExp, bernoulliHalf, spinVal]
    rw [finSum_two]
    grind

theorem parity_sq_one : (n : Nat) → (x : ProdSpace (unifBinaryDims n)) →
    parityObs (K := K) n x * parityObs n x = 1
  | 0, _ => by simp only [parityObs]; grind
  | n + 1, (a, b) => by
    change (spinVal (K := K) a * parityObs n b) * (spinVal (K := K) a * parityObs n b) = 1
    have ih := parity_sq_one n b
    have hs : spinVal (K := K) a * spinVal a = 1 := by
      simp only [spinVal]
      split <;> grind
    calc (spinVal (K := K) a * parityObs n b) * (spinVal (K := K) a * parityObs n b)
        = (spinVal (K := K) a * spinVal a) * (parityObs n b * parityObs n b) := by grind
      _ = 1 * 1 := by rw [hs, ih]
      _ = 1 := by grind

/-- Headline Theorem 23: Exact factor-`n` reverse overshoot of Efron-Stein over Doob on uniform `n`-spin parity:
    for every `n >= 1`, `Var(f_n) = sigma_Doob(f_n)^2 = 1` while `sigma_ES(f_n)^2 = n`. -/
theorem product_parity_overshoot_ratio (n : Nat) (hn : 0 < n) :
    prodVar (unifBinaryDist K n) (parityObs n) = 1 ∧
    doobSeminormSq (unifBinaryDist K n) (parityObs n) = 1 ∧
    efronSteinSq (unifBinaryDist K n) (parityObs n) = natToField n := by
  have hvar : prodVar (unifBinaryDist K n) (parityObs n) = 1 := by
    rw [prodVar_expand, parity_mean_zero n hn]
    have hsq : prodExp (unifBinaryDist K n) (fun x => parityObs n x * parityObs n x) = 1 := by
      rw [prodExp_congr _ (parity_sq_one n), prodExp_const]
    rw [hsq]; grind
  have hdoob : doobSeminormSq (unifBinaryDist K n) (parityObs n) = 1 := by
    rw [← martingale_var_telescoping, hvar]
  have hes : ∀ m : Nat, efronSteinSq (unifBinaryDist K m) (parityObs m) = natToField m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      change prodExp (unifBinaryDist K k) (fun b => finVar (bernoulliHalf K) (fun a => spinVal a * parityObs k b)) +
          finExp (bernoulliHalf K) (fun a => efronSteinSq (unifBinaryDist K k) (fun b => spinVal a * parityObs k b)) =
          natToField k + 1
      have hhead : prodExp (unifBinaryDist K k) (fun b => finVar (bernoulliHalf K) (fun a => spinVal a * parityObs k b)) = 1 := by
        have hpt : ∀ b, finVar (bernoulliHalf K) (fun a => spinVal a * parityObs k b) = 1 := by
          intro b
          let v : K := parityObs k b
          have hsat := popoviciu_bernoulli_saturation (K := K) v (-v)
          have hfn : (fun a : Fin 2 => spinVal (K := K) a * v) =
              (fun i : Fin 2 => if i.val = 0 then v else -v) := by
            funext i; simp only [spinVal]; split <;> grind
          change finVar (bernoulliHalf K) (fun a => spinVal (K := K) a * v) = 1
          rw [hfn, hsat]
          have hsq : v * v = 1 := parity_sq_one k b
          have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
          calc (-v - v) * (-v - v) / 4
              = (4 * (v * v)) / 4 := by grind
            _ = (4 * 1) / 4 := by rw [hsq]
            _ = 1 := by grind
        rw [prodExp_congr _ hpt, prodExp_const]
      have htail : finExp (bernoulliHalf K) (fun a => efronSteinSq (unifBinaryDist K k) (fun b => spinVal a * parityObs k b)) =
          natToField k := by
        have hscale : ∀ {ds : List Nat} (ν : ProdDist K ds) (g : ProdSpace ds → K) (c : K),
            efronSteinSq ν (fun y => c * g y) = (c * c) * efronSteinSq ν g := by
          intro ds
          induction ds with
          | nil => intro _ _ _; simp only [efronSteinSq]; grind
          | cons m' ms' ih' =>
            intro ⟨ν0, νr⟩ g c
            simp only [efronSteinSq]
            have ha : prodExp νr (fun b => finVar ν0 (fun x => c * g (x, b))) =
                (c * c) * prodExp νr (fun b => finVar ν0 (fun x => g (x, b))) := by
              rw [← prodExp_mul_left]
              apply prodExp_congr νr; intro b
              rw [finProb_var_expand, finProb_var_expand, finExp_mul_left]
              have hsq : finExp ν0 (fun x => (c * g (x, b)) * (c * g (x, b))) =
                  (c * c) * finExp ν0 (fun x => g (x, b) * g (x, b)) := by
                rw [← finExp_mul_left]
                exact finExp_congr' ν0 (fun x => by grind)
              rw [hsq]; grind
            have hb : finExp ν0 (fun x => efronSteinSq νr (fun b => c * g (x, b))) =
                (c * c) * finExp ν0 (fun x => efronSteinSq νr (fun b => g (x, b))) := by
              rw [← finExp_mul_left]
              exact finExp_congr' ν0 (fun x => ih' νr (fun b => g (x, b)) c)
            rw [ha, hb]; grind
        have hpt : ∀ a : Fin 2, efronSteinSq (unifBinaryDist K k) (fun b => spinVal a * parityObs k b) = natToField k := by
          intro a
          rw [hscale, ih]
          have hs : spinVal (K := K) a * spinVal a = 1 := by simp only [spinVal]; split <;> grind
          rw [hs]; grind
        rw [finExp_congr' (bernoulliHalf K) hpt, finExp_const]
      rw [hhead, htail]; grind
  exact ⟨hvar, hdoob, hes n⟩

/-- Headline Theorem 24: Measure-free Efron-Stein seminorm bound for ANY collection of
    coordinate conditional-variance decompositions (NO product-measure assumption!). -/
theorem measure_free_efron_stein_seminorm_bound {M : Nat}
    (m_e n_e : Fin M → Nat)
    (ν : (e : Fin M) → JointDist K (m_e e) (n_e e))
    (f : (e : Fin M) → Fin (m_e e) → Fin (n_e e) → K)
    (Δ : Fin M → K)
    (hΔ : ∀ e, (0 : K) ≤ Δ e)
    (hosc : ∀ e j, ∃ lo hi : K, hi - lo ≤ Δ e ∧ (∀ i, lo ≤ f e i j) ∧ (∀ i, f e i j ≤ hi)) :
    finSum (fun e => finExp (ν e).margB (condVarB (ν e) (f e))) ≤
      (finSum (fun e => Δ e * Δ e)) / 4 := by
  have hterm : ∀ e : Fin M,
      finExp (ν e).margB (condVarB (ν e) (f e)) ≤ (Δ e * Δ e) / 4 :=
    fun e => cond_var_le_quarter_osc_sq (ν e) (f e) (hΔ e) (hosc e)
  have hsum := finSum_le_finSum hterm
  have hdiv : finSum (fun e => (Δ e * Δ e) / 4) = (finSum (fun e => Δ e * Δ e)) / 4 := by
    calc finSum (fun e => (Δ e * Δ e) / 4)
        = finSum (fun e => (Δ e * Δ e) * (1 / 4)) := finSum_congr (fun e => by grind)
      _ = finSum (fun e => Δ e * Δ e) * (1 / 4) := finSum_mul_right _ _
      _ = (finSum (fun e => Δ e * Δ e)) / 4 := by grind
  rw [hdiv] at hsum
  exact hsum

end ProductEfronStein
end EfronSteinPolymerB6
