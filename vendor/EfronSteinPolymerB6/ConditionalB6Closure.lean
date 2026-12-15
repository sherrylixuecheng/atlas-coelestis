/-
  ConditionalB6Closure.lean
  Approximate tensorization (H-AT), heat-bath Glauber spectral gap equivalence,
  exact discrete Duhamel interpolation bound, conditional (B6) RG-Cauchy
  geometric summability & tail decay, exact 2-spin Ising sharp tensorization
  constant C_AT^* = 1/(1-|τ|), Dobrushin coincidence, bilateral Doob/ES spectrum,
  and exact n-spin open Ising chain magnetization ratio R_n(τ).
  Module 4 of ARR-2026-6TNWJANDFS91097E (v2), Theorems 37-46.
-/

import PolymerClusterInfluence

namespace EfronSteinPolymerB6

open Lean.Grind

section ConditionalB6Closure

variable {K : Type} [OrdFieldEnv K]

/-- Headline Theorem 37: Approximate tensorization `(H-AT)` implies the squared covariance bound
    `Cov_μ(f, h)^2 <= C_AT^2 * sigma_f^2 * sigma_h^2`. -/
theorem hat_implies_covariance_sq_bound {n : Nat} (μ : FinDist K n) (f h : Fin n → K)
    {C_AT sigmaF_sq sigmaH_sq : K}
    (_hC : (0 : K) ≤ C_AT)
    (hAT_f : finVar μ f ≤ C_AT * sigmaF_sq)
    (hAT_h : finVar μ h ≤ C_AT * sigmaH_sq) :
    finCov μ f h * finCov μ f h ≤ (C_AT * C_AT) * (sigmaF_sq * sigmaH_sq) := by
  have hcs := finProb_cov_cauchy_schwarz_sq μ f h
  have hvf := finProb_var_nonneg μ f
  have hvh := finProb_var_nonneg μ h
  have hCf_nn : (0 : K) ≤ C_AT * sigmaF_sq := Std.IsPreorder.le_trans _ _ _ hvf hAT_f
  have hprod : finVar μ f * finVar μ h ≤ (C_AT * sigmaF_sq) * (C_AT * sigmaH_sq) :=
    Std.IsPreorder.le_trans _ _ _
      (mul_le_mul_right_nonneg hvh hAT_f)
      (mul_le_mul_left_nonneg hCf_nn hAT_h)
  have hre : (C_AT * sigmaF_sq) * (C_AT * sigmaH_sq) = (C_AT * C_AT) * (sigmaF_sq * sigmaH_sq) := by
    grind
  rw [hre] at hprod
  exact Std.IsPreorder.le_trans _ _ _ hcs hprod

/-- Headline Theorem 38: Exact heat-bath Glauber spectral gap equivalence for `(H-AT)`.
    With Dirichlet form `E_HB = (1/n) * sigma_ES^2` on an `n`-coordinate system (`n >= 1`)
    and `C_AT > 0`, approximate tensorization `Var <= C_AT * sigma_ES^2` is EQUIVALENT to
    the heat-bath Poincaré spectral gap inequality `(1 / (n * C_AT)) * Var <= E_HB`. -/
theorem glauber_heat_bath_dirichlet_equivalence (n : Nat) (hn : 0 < n)
    {varF esSq C_AT : K} (hC : (0 : K) < C_AT) :
    let nK : K := natToField n
    let dirichletHB : K := esSq / nK
    let gapLB : K := 1 / (nK * C_AT)
    (varF ≤ C_AT * esSq) ↔ (gapLB * varF ≤ dirichletHB) := by
  intro nK dirichletHB gapLB
  have hn_pos : (0 : K) < nK := natToField_pos hn
  have hden_pos : (0 : K) < nK * C_AT := mul_pos_of hn_pos hC
  have hn_ne : nK ≠ 0 := by grind
  have hC_ne : C_AT ≠ 0 := by grind
  have hden_ne : nK * C_AT ≠ 0 := by grind
  constructor
  · intro hAT
    have hdiv := div_le_div_of_pos hAT hden_pos
    have hl : varF / (nK * C_AT) = gapLB * varF := by
      change varF / (nK * C_AT) = (1 / (nK * C_AT)) * varF
      grind
    have hr : (C_AT * esSq) / (nK * C_AT) = dirichletHB := by
      change (C_AT * esSq) / (nK * C_AT) = esSq / nK
      grind
    rw [hl, hr] at hdiv
    exact hdiv
  · intro hgap
    have hmul := mul_le_mul_left_nonneg (by grind : (0 : K) ≤ nK * C_AT) hgap
    have hl : (nK * C_AT) * (gapLB * varF) = varF := by
      change (nK * C_AT) * ((1 / (nK * C_AT)) * varF) = varF
      grind
    have hr : (nK * C_AT) * dirichletHB = C_AT * esSq := by
      change (nK * C_AT) * (esSq / nK) = C_AT * esSq
      grind
    rw [hl, hr] at hmul
    exact hmul

/-- Headline Theorem 39: Exact discrete Duhamel interpolation bound under uniform `(H-AT)`.
    Given quadrature weights `w_j >= 0` with `sum_j w_j = 1`, step discrepancies `d_j` obeying
    `|d_j| <= w_j * C_AT * B_f * B_V`, the total interpolation discrepancy obeys
    `|sum_j d_j| <= C_AT * B_f * B_V`. -/
theorem duhamel_discrete_quadrature_bound {m : Nat}
    (w d : Fin m → K) {C_AT B_f B_V : K}
    (hw : ∀ j, (0 : K) ≤ w j) (hsum : finSum w = 1)
    (hlo : ∀ j, -(w j * (C_AT * B_f * B_V)) ≤ d j)
    (hhi : ∀ j, d j ≤ w j * (C_AT * B_f * B_V)) :
    -(C_AT * B_f * B_V) ≤ finSum d ∧ finSum d ≤ C_AT * B_f * B_V := by
  have hup : finSum d ≤ finSum (fun j => w j * (C_AT * B_f * B_V)) := finSum_le_finSum hhi
  rw [finSum_mul_right, hsum] at hup
  have hdn : finSum (fun j => -(w j * (C_AT * B_f * B_V))) ≤ finSum d := finSum_le_finSum hlo
  have hneg : finSum (fun j => -(w j * (C_AT * B_f * B_V))) = -(C_AT * B_f * B_V) := by
    calc finSum (fun j => -(w j * (C_AT * B_f * B_V)))
        = finSum (fun j => w j * (-(C_AT * B_f * B_V))) := finSum_congr (fun j => by grind)
      _ = finSum w * (-(C_AT * B_f * B_V)) := finSum_mul_right _ _
      _ = 1 * (-(C_AT * B_f * B_V)) := by rw [hsum]
      _ = -(C_AT * B_f * B_V) := by grind
  rw [hneg] at hdn
  have _ := hw
  exact ⟨hdn, by grind⟩

/-- Partial telescoping sum `sum_{k=0}^{N-1} δ(k)`. -/
def partialSum (δ : Nat → K) : Nat → K
  | 0 => 0
  | N + 1 => partialSum δ N + δ N

theorem partialSum_le {δ1 δ2 : Nat → K} (h : ∀ k, δ1 k ≤ δ2 k) :
    ∀ N : Nat, partialSum δ1 N ≤ partialSum δ2 N
  | 0 => by simp only [partialSum]; grind
  | N + 1 => by
    simp only [partialSum]
    have ih := partialSum_le h N
    have hk := h N
    grind

theorem partialSum_geom_closed (B0 ρ : K) : ∀ N : Nat,
    (1 - ρ) * partialSum (fun k => B0 * ρ ^ k) N = B0 * (1 - ρ ^ N)
  | 0 => by simp only [partialSum]; grind
  | N + 1 => by
    simp only [partialSum]
    have ih := partialSum_geom_closed B0 ρ N
    have hp : ρ ^ (N + 1) = ρ ^ N * ρ := by grind
    calc (1 - ρ) * (partialSum (fun k => B0 * ρ ^ k) N + B0 * ρ ^ N)
        = (1 - ρ) * partialSum (fun k => B0 * ρ ^ k) N + (1 - ρ) * (B0 * ρ ^ N) := by grind
      _ = B0 * (1 - ρ ^ N) + (1 - ρ) * (B0 * ρ ^ N) := by rw [ih]
      _ = B0 * (1 - ρ ^ (N + 1)) := by rw [hp]; grind

/-- Headline Theorem 40: Conditional `(B6)` RG-Cauchy geometric summability.
    Combining the unconditional 4D scale-uniform seminorm bound `B_V`, uniform `(H-AT)`
    constant `C_AT`, and blocking contraction `δ_k <= C_AT * C_lip * B_V * ρ^k` (`0 <= ρ < 1`),
    the telescoping sum `sum_{k=0}^{N-1} δ_k` is uniformly bounded for all `N` by
    `C_AT * C_lip * B_V / (1 - ρ)`. -/
theorem conditional_b6_rg_cauchy_summability
    (δ : Nat → K) {C_AT C_lip B_V ρ : K}
    (hB : (0 : K) ≤ C_AT * C_lip * B_V)
    (hρ0 : (0 : K) ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ k : Nat, δ k ≤ (C_AT * C_lip * B_V) * ρ ^ k)
    (N : Nat) :
    partialSum δ N ≤ (C_AT * C_lip * B_V) / (1 - ρ) := by
  have h1ρ : (0 : K) < 1 - ρ := by grind
  have hle1 := partialSum_le hstep N
  have hcl := partialSum_geom_closed (C_AT * C_lip * B_V) ρ N
  have hpow : (0 : K) ≤ ρ ^ N := pow_nonneg hρ0 N
  have hprod : (0 : K) ≤ (C_AT * C_lip * B_V) * ρ ^ N := mul_nonneg_of hB hpow
  have hle2 : (1 - ρ) * partialSum (fun k => (C_AT * C_lip * B_V) * ρ ^ k) N ≤ C_AT * C_lip * B_V := by
    rw [hcl]; grind
  have hle3 : partialSum (fun k => (C_AT * C_lip * B_V) * ρ ^ k) N ≤ (C_AT * C_lip * B_V) / (1 - ρ) := by
    rw [le_div_iff_mul_le h1ρ]; grind
  exact Std.IsPreorder.le_trans _ _ _ hle1 hle3

/-- Tail telescoping sum `sum_{k=M}^{M+L-1} δ(k)`. -/
def tailSum (δ : Nat → K) (M : Nat) : Nat → K
  | 0 => 0
  | L + 1 => tailSum δ M L + δ (M + L)

/-- Headline Theorem 41: Explicit RG-Cauchy geometric tail decay
    `sum_{k=M}^{M+L-1} δ_k <= ρ^M * (C_AT * C_lip * B_V) / (1 - ρ)`. -/
theorem conditional_b6_cauchy_tail_decay
    (δ : Nat → K) {C_AT C_lip B_V ρ : K}
    (hB : (0 : K) ≤ C_AT * C_lip * B_V)
    (hρ0 : (0 : K) ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ k : Nat, δ k ≤ (C_AT * C_lip * B_V) * ρ ^ k)
    (M L : Nat) :
    tailSum δ M L ≤ (ρ ^ M * (C_AT * C_lip * B_V)) / (1 - ρ) := by
  have hpow_add : ∀ a b : Nat, ρ ^ (a + b) = ρ ^ a * ρ ^ b := by
    intro a b
    induction b with
    | zero => simp only [Nat.add_zero]; grind
    | succ r ih =>
      have h1 : a + (r + 1) = (a + r) + 1 := by omega
      rw [h1]
      have h2 : ρ ^ ((a + r) + 1) = ρ ^ (a + r) * ρ := by grind
      have h3 : ρ ^ (r + 1) = ρ ^ r * ρ := by grind
      rw [h2, h3, ih]; grind
  have hshift : tailSum δ M L = partialSum (fun r => δ (M + r)) L := by
    induction L with
    | zero => rfl
    | succ r ih => simp only [tailSum, partialSum, ih]
  rw [hshift]
  have hB' : (0 : K) ≤ ρ ^ M * (C_AT * C_lip * B_V) :=
    mul_nonneg_of (pow_nonneg hρ0 M) hB
  have hstep' : ∀ r : Nat, δ (M + r) ≤ (ρ ^ M * (C_AT * C_lip * B_V)) * ρ ^ r := by
    intro r
    have h1 := hstep (M + r)
    rw [hpow_add M r] at h1
    grind
  have h1ρ : (0 : K) < 1 - ρ := by grind
  have hle1 := partialSum_le hstep' L
  have hcl := partialSum_geom_closed (ρ ^ M * (C_AT * C_lip * B_V)) ρ L
  have hpow : (0 : K) ≤ ρ ^ L := pow_nonneg hρ0 L
  have hprod : (0 : K) ≤ (ρ ^ M * (C_AT * C_lip * B_V)) * ρ ^ L := mul_nonneg_of hB' hpow
  have hle2 : (1 - ρ) * partialSum (fun r => (ρ ^ M * (C_AT * C_lip * B_V)) * ρ ^ r) L ≤
      ρ ^ M * (C_AT * C_lip * B_V) := by
    rw [hcl]; grind
  have hle3 : partialSum (fun r => (ρ ^ M * (C_AT * C_lip * B_V)) * ρ ^ r) L ≤
      (ρ ^ M * (C_AT * C_lip * B_V)) / (1 - ρ) := by
    rw [le_div_iff_mul_le h1ρ]; grind
  exact Std.IsPreorder.le_trans _ _ _ hle1 hle3

/-! ### Exact Two-Spin Ferromagnetic Ising Model & Optimal Tensorization Constant -/

/-- Two-spin coupled Ising joint distribution `ν_τ(σ1, σ2) = (1 + τ * σ1 * σ2) / 4` on `Fin 2 × Fin 2`.
    Here index `0` represents spin `+1` and index `1` represents spin `-1`. -/
def twoSpinIsing (τ : K) (hlo : -(1 : K) ≤ τ) (hhi : τ ≤ 1) : JointDist K 2 2 where
  w := fun i j => (1 + τ * spinVal i * spinVal j) / 4
  nonneg := fun i j => by
    have h4 : (0 : K) < 4 := zero_lt_four_k
    have hnum : (0 : K) ≤ 1 + τ * spinVal i * spinVal j := by
      simp only [spinVal]
      split <;> split <;> grind
    exact div_nonneg_of hnum h4
  sum_one := by
    have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
    rw [finSum_two, finSum_two, finSum_two]
    simp only [spinVal]
    grind

/-- Exact Efron-Stein seminorm squared on a 2-coordinate joint distribution `ν` on `Fin 2 × Fin 2`:
    `E[Var(f | X_2)] + E[Var(f | X_1)]`. -/
noncomputable def twoSpinESSq (ν : JointDist K 2 2) (f : Fin 2 → Fin 2 → K) : K :=
  let νSwap : JointDist K 2 2 := {
    w := fun j i => ν.w i j
    nonneg := fun j i => ν.nonneg i j
    sum_one := by rw [← finSum_comm]; exact ν.sum_one
  }
  finExp ν.margB (condVarB ν f) + finExp νSwap.margB (condVarB νSwap (fun j i => f i j))

/-- Exact Doob seminorm squared on a 2-coordinate joint distribution `ν` (ordering `(X_2, X_1)`):
    `Var(E[f | X_2]) + E[Var(f | X_2)]`. -/
noncomputable def twoSpinDoobSq (ν : JointDist K 2 2) (f : Fin 2 → Fin 2 → K) : K :=
  finVar ν.margB (condExpB ν f) + finExp ν.margB (condVarB ν f)

theorem twoSpinIsing_margB_half (τ : K) (hlo : -(1 : K) ≤ τ) (hhi : τ ≤ 1) (j : Fin 2) :
    (twoSpinIsing τ hlo hhi).margB.w j = (1 : K) / 2 := by
  simp only [JointDist.margB, twoSpinIsing]
  rw [finSum_two]
  have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
  have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
  simp only [spinVal]
  split <;> grind

/-- Headline Theorem 42: Exact Walsh-Fourier closed form for BOTH `Var_{ν_τ}(f)` and `sigma_ES(f)^2`
    on the two-spin Ising model `ν_τ(σ1,σ2) = (1 + τ σ1 σ2)/4` for ALL observables `f : Fin 2 → Fin 2 → K`! -/
theorem two_spin_ising_exact_var_and_es (τ : K) (hlo : -(1 : K) ≤ τ) (hhi : τ ≤ 1)
    (f : Fin 2 → Fin 2 → K) :
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let fpp := f i0 i0
    let fpm := f i0 i1
    let fmp := f i1 i0
    let fmm := f i1 i1
    let a := (fpp + fpm - fmp - fmm) / 4
    let b := (fpp - fpm + fmp - fmm) / 4
    let c := (fpp - fpm - fmp + fmm) / 4
    jointVar (twoSpinIsing τ hlo hhi) f =
      a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c) ∧
    twoSpinESSq (twoSpinIsing τ hlo hhi) f =
      (1 - τ * τ) * (a * a + b * b + 2 * (c * c)) := by
  intro i0 i1 fpp fpm fmp fmm a b c
  have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
  have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
  have hhalf_ne : ((1 : K) / 2) ≠ 0 := by grind
  let ν := twoSpinIsing τ hlo hhi
  have hmean : jointExp ν f = (fpp + fpm + fmp + fmm) / 4 + τ * c := by
    simp only [jointExp, ν, twoSpinIsing]
    rw [finSum_two, finSum_two, finSum_two]
    simp only [spinVal]
    change (1 + τ * 1 * 1) / 4 * fpp + (1 + τ * 1 * -1) / 4 * fpm +
      ((1 + τ * -1 * 1) / 4 * fmp + (1 + τ * -1 * -1) / 4 * fmm) = _
    grind
  have hvar : jointVar ν f = a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c) := by
    unfold jointVar
    rw [hmean]
    simp only [ν, twoSpinIsing]
    rw [finSum_two, finSum_two, finSum_two]
    simp only [spinVal]
    change (1 + τ * 1 * 1) / 4 * ((fpp - ((fpp + fpm + fmp + fmm) / 4 + τ * c)) * (fpp - ((fpp + fpm + fmp + fmm) / 4 + τ * c))) +
      (1 + τ * 1 * -1) / 4 * ((fpm - ((fpp + fpm + fmp + fmm) / 4 + τ * c)) * (fpm - ((fpp + fpm + fmp + fmm) / 4 + τ * c))) +
      ((1 + τ * -1 * 1) / 4 * ((fmp - ((fpp + fpm + fmp + fmm) / 4 + τ * c)) * (fmp - ((fpp + fpm + fmp + fmm) / 4 + τ * c))) +
      (1 + τ * -1 * -1) / 4 * ((fmm - ((fpp + fpm + fmp + fmm) / 4 + τ * c)) * (fmm - ((fpp + fpm + fmp + fmm) / 4 + τ * c)))) = _
    grind
  have hcond1 : finExp ν.margB (condVarB ν f) = (1 - τ * τ) * (a * a + c * c) := by
    have hm0 : ν.margB.w i0 = (1 : K) / 2 := twoSpinIsing_margB_half τ hlo hhi i0
    have hm1 : ν.margB.w i1 = (1 : K) / 2 := twoSpinIsing_margB_half τ hlo hhi i1
    have hce0 : condExpB ν f i0 = ((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fmp := by
      unfold condExpB; rw [hm0]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * 1) / 4 * fpp + (1 + τ * -1 * 1) / 4 * fmp) / (1 / 2) = _
      grind
    have hce1 : condExpB ν f i1 = ((1 - τ) / 2) * fpm + ((1 + τ) / 2) * fmm := by
      unfold condExpB; rw [hm1]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * -1) / 4 * fpm + (1 + τ * -1 * -1) / 4 * fmm) / (1 / 2) = _
      grind
    have hcv0 : condVarB ν f i0 = (1 - τ * τ) * ((fpp - fmp) / 2) * ((fpp - fmp) / 2) := by
      unfold condVarB; rw [hm0, hce0]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * 1) / 4 / (1 / 2)) * ((fpp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fmp)) *
          (fpp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fmp))) +
        ((1 + τ * -1 * 1) / 4 / (1 / 2)) * ((fmp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fmp)) *
          (fmp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fmp))) = _
      grind
    have hcv1 : condVarB ν f i1 = (1 - τ * τ) * ((fpm - fmm) / 2) * ((fpm - fmm) / 2) := by
      unfold condVarB; rw [hm1, hce1]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * -1) / 4 / (1 / 2)) * ((fpm - (((1 - τ) / 2) * fpm + ((1 + τ) / 2) * fmm)) *
          (fpm - (((1 - τ) / 2) * fpm + ((1 + τ) / 2) * fmm))) +
        ((1 + τ * -1 * -1) / 4 / (1 / 2)) * ((fmm - (((1 - τ) / 2) * fpm + ((1 + τ) / 2) * fmm)) *
          (fmm - (((1 - τ) / 2) * fpm + ((1 + τ) / 2) * fmm))) = _
      grind
    simp only [finExp]
    rw [finSum_two]
    change ν.margB.w i0 * condVarB ν f i0 + ν.margB.w i1 * condVarB ν f i1 = _
    rw [hm0, hm1, hcv0, hcv1]
    grind
  have hcond2 :
      let νSwap : JointDist K 2 2 := {
        w := fun j i => ν.w i j
        nonneg := fun j i => ν.nonneg i j
        sum_one := by rw [← finSum_comm]; exact ν.sum_one
      }
      finExp νSwap.margB (condVarB νSwap (fun j i => f i j)) = (1 - τ * τ) * (b * b + c * c) := by
    intro νSwap
    have hswap_eq : νSwap = ν := by
      have hExt : ∀ {a b : JointDist K 2 2}, a.w = b.w → a = b := by
        intro ⟨wa, _, _⟩ ⟨wb, _, _⟩ hw; simp only at hw; subst hw; rfl
      apply hExt
      funext j i
      change (1 + τ * spinVal i * spinVal j) / 4 = (1 + τ * spinVal j * spinVal i) / 4
      grind
    have hsym_f : finExp νSwap.margB (condVarB νSwap (fun j i => f i j)) =
        finExp ν.margB (condVarB ν (fun j i => f i j)) := by rw [hswap_eq]
    rw [hsym_f]
    -- Apply same calculation to transposed function g(i, j) = f(j, i):
    have hm0 : ν.margB.w i0 = (1 : K) / 2 := twoSpinIsing_margB_half τ hlo hhi i0
    have hm1 : ν.margB.w i1 = (1 : K) / 2 := twoSpinIsing_margB_half τ hlo hhi i1
    have hce0 : condExpB ν (fun j i => f i j) i0 = ((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fpm := by
      unfold condExpB; rw [hm0]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * 1) / 4 * fpp + (1 + τ * -1 * 1) / 4 * fpm) / (1 / 2) = _
      grind
    have hce1 : condExpB ν (fun j i => f i j) i1 = ((1 - τ) / 2) * fmp + ((1 + τ) / 2) * fmm := by
      unfold condExpB; rw [hm1]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * -1) / 4 * fmp + (1 + τ * -1 * -1) / 4 * fmm) / (1 / 2) = _
      grind
    have hcv0 : condVarB ν (fun j i => f i j) i0 = (1 - τ * τ) * ((fpp - fpm) / 2) * ((fpp - fpm) / 2) := by
      unfold condVarB; rw [hm0, hce0]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * 1) / 4 / (1 / 2)) * ((fpp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fpm)) *
          (fpp - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fpm))) +
        ((1 + τ * -1 * 1) / 4 / (1 / 2)) * ((fpm - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fpm)) *
          (fpm - (((1 + τ) / 2) * fpp + ((1 - τ) / 2) * fpm))) = _
      grind
    have hcv1 : condVarB ν (fun j i => f i j) i1 = (1 - τ * τ) * ((fmp - fmm) / 2) * ((fmp - fmm) / 2) := by
      unfold condVarB; rw [hm1, hce1]; simp only [hhalf_ne, ↓reduceIte, ν, twoSpinIsing]
      rw [finSum_two]; simp only [spinVal]
      change ((1 + τ * 1 * -1) / 4 / (1 / 2)) * ((fmp - (((1 - τ) / 2) * fmp + ((1 + τ) / 2) * fmm)) *
          (fmp - (((1 - τ) / 2) * fmp + ((1 + τ) / 2) * fmm))) +
        ((1 + τ * -1 * -1) / 4 / (1 / 2)) * ((fmm - (((1 - τ) / 2) * fmp + ((1 + τ) / 2) * fmm)) *
          (fmm - (((1 - τ) / 2) * fmp + ((1 + τ) / 2) * fmm))) = _
      grind
    simp only [finExp]
    rw [finSum_two]
    change ν.margB.w i0 * condVarB ν (fun j i => f i j) i0 +
      ν.margB.w i1 * condVarB ν (fun j i => f i j) i1 = _
    rw [hm0, hm1, hcv0, hcv1]
    grind
  refine ⟨hvar, ?_⟩
  unfold twoSpinESSq
  change finExp ν.margB (condVarB ν f) + _ = _
  rw [hcond1, hcond2]
  grind

/-- Headline Theorem 43: Exact optimal approximate tensorization constant on the 2-spin Ising model:
    for ALL `τ ∈ [0, 1)` and ALL `f : Fin 2 → Fin 2 → K`,
    `Var_{ν_τ}(f) <= (1 / (1 - τ)) * sigma_ES(f)^2`,
    AND equality is attained identically by the magnetization `f(σ1, σ2) = σ1 + σ2`! -/
theorem two_spin_ising_sharp_hat_constant (τ : K) (h0 : (0 : K) ≤ τ) (h1 : τ < 1) :
    let ν := twoSpinIsing τ (by have := zero_lt_one_k (K := K); grind) (by grind)
    (∀ f : Fin 2 → Fin 2 → K, jointVar ν f ≤ (1 / (1 - τ)) * twoSpinESSq ν f) ∧
    (let fmag : Fin 2 → Fin 2 → K := fun i j => spinVal i + spinVal j
     jointVar ν fmag = (1 / (1 - τ)) * twoSpinESSq ν fmag ∧
     (0 : K) < twoSpinESSq ν fmag) := by
  intro ν
  have h1t : (0 : K) < 1 - τ := by grind
  have h1pt : (0 : K) < 1 + τ := by have := zero_lt_one_k (K := K); grind
  have h1t_ne : 1 - τ ≠ 0 := by grind
  constructor
  · intro f
    have hex := two_spin_ising_exact_var_and_es τ (by have := zero_lt_one_k (K := K); grind) (by grind) f
    rcases hex with ⟨hv, he⟩
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let a := (f i0 i0 + f i0 i1 - f i1 i0 - f i1 i1) / 4
    let b := (f i0 i0 - f i0 i1 + f i1 i0 - f i1 i1) / 4
    let c := (f i0 i0 - f i0 i1 - f i1 i0 + f i1 i1) / 4
    change jointVar ν f ≤ (1 / (1 - τ)) * twoSpinESSq ν f
    rw [hv, he]
    have hdiff : (1 / (1 - τ)) * ((1 - τ * τ) * (a * a + b * b + 2 * (c * c))) -
        (a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c)) =
        τ * ((a - b) * (a - b)) + (1 + 2 * τ + τ * τ) * (c * c) := by
      have hfac : (1 / (1 - τ)) * (1 - τ * τ) = 1 + τ := by grind
      calc (1 / (1 - τ)) * ((1 - τ * τ) * (a * a + b * b + 2 * (c * c))) -
            (a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c))
          = ((1 / (1 - τ)) * (1 - τ * τ)) * (a * a + b * b + 2 * (c * c)) -
            (a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c)) := by grind
        _ = (1 + τ) * (a * a + b * b + 2 * (c * c)) -
            (a * a + b * b + 2 * τ * a * b + (1 - τ * τ) * (c * c)) := by rw [hfac]
        _ = τ * ((a - b) * (a - b)) + (1 + 2 * τ + τ * τ) * (c * c) := by grind
    have hnn1 : (0 : K) ≤ τ * ((a - b) * (a - b)) := mul_nonneg_of h0 (sq_nonneg (a - b))
    have hnn2 : (0 : K) ≤ (1 + 2 * τ + τ * τ) * (c * c) := by
      have hsq1 : (0 : K) ≤ (1 + τ) * (1 + τ) := sq_nonneg (1 + τ)
      have heq : 1 + 2 * τ + τ * τ = (1 + τ) * (1 + τ) := by grind
      rw [heq]; exact mul_nonneg_of hsq1 (sq_nonneg c)
    grind
  · intro fmag
    have hex := two_spin_ising_exact_var_and_es τ (by have := zero_lt_one_k (K := K); grind) (by grind) fmag
    rcases hex with ⟨hv, he⟩
    have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
    have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
    have hv' : jointVar ν fmag = 2 * (1 + τ) := by
      rw [hv]; simp only [fmag, spinVal]; grind
    have he' : twoSpinESSq ν fmag = 2 * (1 - τ * τ) := by
      rw [he]; simp only [fmag, spinVal]; grind
    rw [hv', he']
    refine ⟨by grind, ?_⟩
    have h2p : (0 : K) < 2 := zero_lt_two_k
    have hprod := mul_pos_of h1t h1pt
    have heq : 1 - τ * τ = (1 - τ) * (1 + τ) := by grind
    rw [heq]
    exact mul_pos_of h2p hprod

/-- Headline Theorem 44: Exact Dobrushin uniqueness coincidence on the 2-spin Ising model.
    The single-site conditional TV distance between conditioning on `+1` vs `-1` equals `τ`,
    so Dobrushin's uniqueness criterion `α_Dob = τ < 1` yields the EXACT sharp constant `1/(1 - α_Dob)`. -/
theorem two_spin_ising_dobrushin_coincidence (τ : K) (_h0 : (0 : K) ≤ τ) (h1 : τ < 1) :
    let p_plus_given_plus := (1 + τ) / 2
    let p_plus_given_minus := (1 - τ) / 2
    let α_Dob := p_plus_given_plus - p_plus_given_minus
    α_Dob = τ ∧ α_Dob < 1 ∧ (1 / (1 - α_Dob)) = 1 / (1 - τ) := by
  intro p1 p2 α
  have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
  have hα : α = τ := by grind
  exact ⟨hα, by rw [hα]; exact h1, by rw [hα]⟩

/-- Headline Theorem 45: Exact bilateral Doob vs Efron-Stein spectrum on the 2-spin Ising model `ν_τ`.
    For all `τ ∈ [0, 1)`, `sigma_Doob^2 = Var` satisfies:
    - at `f_+ = σ1 + σ2`: `sigma_Doob^2 = (1 / (1 - τ)) * sigma_ES^2` (diverging as `τ → 1`);
    - at `f_- = σ1 - σ2`: `sigma_Doob^2 = (1 / (1 + τ)) * sigma_ES^2` (strictly `< sigma_ES^2` for `τ > 0`);
    - at `f_× = σ1 * σ2`: `sigma_Doob^2 = (1 / 2) * sigma_ES^2` (exact half!). -/
theorem two_spin_doob_vs_es_bilateral_spectrum (τ : K) (h0 : (0 : K) ≤ τ) (h1 : τ < 1) :
    let ν := twoSpinIsing τ (by have := zero_lt_one_k (K := K); grind) (by grind)
    let fp : Fin 2 → Fin 2 → K := fun i j => spinVal i + spinVal j
    let fm : Fin 2 → Fin 2 → K := fun i j => spinVal i - spinVal j
    let fx : Fin 2 → Fin 2 → K := fun i j => spinVal i * spinVal j
    twoSpinDoobSq ν fp = (1 / (1 - τ)) * twoSpinESSq ν fp ∧
    twoSpinDoobSq ν fm = (1 / (1 + τ)) * twoSpinESSq ν fm ∧
    twoSpinDoobSq ν fx = (1 / 2) * twoSpinESSq ν fx := by
  intro ν fp fm fx
  have hdoob_eq : ∀ f, twoSpinDoobSq ν f = jointVar ν f := by
    intro f
    unfold twoSpinDoobSq
    rw [law_of_total_variance_block ν f]
    grind
  rw [hdoob_eq fp, hdoob_eq fm, hdoob_eq fx]
  have hp := two_spin_ising_exact_var_and_es τ (by have := zero_lt_one_k (K := K); grind) (by grind) fp
  have hm := two_spin_ising_exact_var_and_es τ (by have := zero_lt_one_k (K := K); grind) (by grind) fm
  have hx := two_spin_ising_exact_var_and_es τ (by have := zero_lt_one_k (K := K); grind) (by grind) fx
  have h2 : (2 : K) ≠ 0 := by have := zero_lt_two_k (K := K); grind
  have h4 : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
  have h1t : 1 - τ ≠ 0 := by grind
  have h1pt : 1 + τ ≠ 0 := by have := zero_lt_one_k (K := K); grind
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.1, hp.2]; simp only [fp, spinVal]; grind
  · rw [hm.1, hm.2]; simp only [fm, spinVal]; grind
  · rw [hx.1, hx.2]; simp only [fx, spinVal]; grind

/-! ### Exact `n`-Spin Open Ferromagnetic Ising Chain Magnetization Ratio -/

/-- Exact pair-correlation sum `Var(M_n) = sum_{i,j=0}^{n-1} τ^|i-j|` on the `n`-spin open Ising chain. -/
def isingChainVar (τ : K) : Nat → K
  | 0 => 0
  | n + 1 => isingChainVar τ n + 1 + 2 * geomSum0 τ n

/-- Exact Efron-Stein seminorm squared `sigma_ES(M_n)^2` of magnetization on the `n`-spin open Ising chain (`n >= 2`):
    2 boundary sites each contribute `(1 - τ^2)`, and `(n - 2)` interior sites each contribute `(1 - τ^2)/(1 + τ^2)`. -/
def isingChainES (τ : K) (n : Nat) : K :=
  2 * (1 - τ * τ) + natToField (n - 2) * ((1 - τ * τ) / (1 + τ * τ))

/-- Headline Theorem 46: Exact closed-form magnetization variance, Efron-Stein seminorm, and
    thermodynamic-limit bracket for the `n`-spin open ferromagnetic Ising chain (`n >= 2`, `0 <= τ < 1`).
    Proves:
    (i) `Var(M_n) = (n*(1 - τ^2) - 2*τ*(1 - τ^n)) / (1 - τ)^2`;
    (ii) `sigma_ES(M_n)^2 = (n + 2*τ^2) * (1 - τ^2) / (1 + τ^2)`;
    (iii) `R_n(τ) = Var(M_n) / sigma_ES(M_n)^2 <= (1 + τ^2) / (1 - τ)^2` for all `n >= 2`;
    (iv) lower bound `(n*(1 - τ^2) - 2*τ) / ((n + 2)*(1 - τ^2)) * ((1 + τ^2)/(1 - τ)^2) <= R_n(τ)`. -/
theorem ising_chain_exact_magnetization_ratio (τ : K) (h0 : (0 : K) ≤ τ) (h1 : τ < 1)
    (n : Nat) (hn : 2 ≤ n) :
    let R_inf : K := (1 + τ * τ) / ((1 - τ) * (1 - τ))
    isingChainVar τ n = (natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n)) / ((1 - τ) * (1 - τ)) ∧
    isingChainES τ n = (natToField n + 2 * τ * τ) * (1 - τ * τ) / (1 + τ * τ) ∧
    (0 : K) < isingChainES τ n ∧
    isingChainVar τ n / isingChainES τ n ≤ R_inf ∧
    ((natToField n * (1 - τ * τ) - 2 * τ) / ((natToField n + 2) * (1 - τ * τ))) * R_inf ≤
      isingChainVar τ n / isingChainES τ n := by
  intro R_inf
  have h1t : (0 : K) < 1 - τ := by grind
  have h1pt : (0 : K) < 1 + τ := by have := zero_lt_one_k (K := K); grind
  have h1t2 : (0 : K) < (1 - τ) * (1 - τ) := mul_pos_of h1t h1t
  have h1mt2 : (0 : K) < 1 - τ * τ := by
    have heq : 1 - τ * τ = (1 - τ) * (1 + τ) := by grind
    rw [heq]; exact mul_pos_of h1t h1pt
  have h1pt2 : (0 : K) < 1 + τ * τ := by
    have hsq := sq_nonneg τ; have := zero_lt_one_k (K := K); grind
  have h1t_ne : 1 - τ ≠ 0 := by grind
  have h1t2_ne : (1 - τ) * (1 - τ) ≠ 0 := by grind
  have h1mt2_ne : 1 - τ * τ ≠ 0 := by grind
  have h1pt2_ne : 1 + τ * τ ≠ 0 := by grind
  -- (i) Exact closed form of isingChainVar τ m for ALL m:
  have hvar_all : ∀ m : Nat,
      (1 - τ) * (1 - τ) * isingChainVar τ m = natToField m * (1 - τ * τ) - 2 * τ * (1 - τ ^ m) := by
    intro m
    induction m with
    | zero => simp only [isingChainVar, natToField]; grind
    | succ k ih =>
      simp only [isingChainVar]
      have hg := geomSum0_closed τ k
      have hnat : natToField (K := K) (k + 1) = natToField k + 1 := rfl
      have hp : τ ^ (k + 1) = τ ^ k * τ := by grind
      calc (1 - τ) * (1 - τ) * (isingChainVar τ k + 1 + 2 * geomSum0 τ k)
          = (1 - τ) * (1 - τ) * isingChainVar τ k + (1 - τ) * (1 - τ) +
            2 * (1 - τ) * ((1 - τ) * geomSum0 τ k) := by grind
        _ = (natToField k * (1 - τ * τ) - 2 * τ * (1 - τ ^ k)) + (1 - τ) * (1 - τ) +
            2 * (1 - τ) * (τ - τ ^ (k + 1)) := by rw [ih, hg]
        _ = natToField (k + 1) * (1 - τ * τ) - 2 * τ * (1 - τ ^ (k + 1)) := by
            rw [hnat, hp]; grind
  have hvar : isingChainVar τ n = (natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n)) / ((1 - τ) * (1 - τ)) := by
    have h1 := hvar_all n
    grind
  -- (ii) Exact closed form of isingChainES τ n for n >= 2:
  have hnat_sub : natToField (K := K) (n - 2) + 2 = natToField n := by
    have hsplit : natToField (K := K) ((n - 2) + 2) = natToField (K := K) n :=
      congrArg (natToField (K := K)) (by omega)
    simp only [natToField] at hsplit
    grind
  have hes : isingChainES τ n = (natToField n + 2 * τ * τ) * (1 - τ * τ) / (1 + τ * τ) := by
    unfold isingChainES
    have hsub : natToField (K := K) (n - 2) = natToField n - 2 := by grind
    rw [hsub]
    grind
  -- (iii) Positivity of isingChainES τ n:
  have hn_pos : (0 : K) < natToField (K := K) n := natToField_pos (by omega)
  have hden_fac_pos : (0 : K) < natToField n + 2 * τ * τ := by
    have hsq := sq_nonneg τ; grind
  have hes_pos : (0 : K) < isingChainES τ n := by
    rw [hes]
    exact div_pos_of (mul_pos_of hden_fac_pos h1mt2) h1pt2
  -- (iv) Upper bound R_n(τ) <= R_inf:
  have hupper : isingChainVar τ n / isingChainES τ n ≤ R_inf := by
    rw [div_le_iff_le_mul hes_pos, hvar, hes]
    have hpow_le : τ ^ n ≤ 1 := by
      have h := pow_le_pow_of_le h0 (by grind : τ ≤ 1) n
      have h1pow : ∀ r : Nat, (1 : K) ^ r = 1 := by
        intro r; induction r with | zero => grind | succ m ihm =>
          have : (1 : K) ^ (m + 1) = (1 : K) ^ m * 1 := by grind
          rw [this, ihm]; grind
      rw [h1pow n] at h; exact h
    have h2t_nn : (0 : K) ≤ 2 * τ * (1 - τ ^ n) :=
      mul_nonneg_of (by grind) (by grind)
    have h2t2_nn : (0 : K) ≤ (2 * (τ * τ)) * (1 - τ * τ) :=
      mul_nonneg_of (mul_nonneg_of (by have := zero_lt_two_k (K := K); grind) (sq_nonneg τ)) (by grind)
    have hnum_le : natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n) ≤
        (natToField n + 2 * τ * τ) * (1 - τ * τ) := by grind
    have hdiv := div_le_div_of_pos hnum_le h1t2
    have hrhs_eq : R_inf * ((natToField n + 2 * τ * τ) * (1 - τ * τ) / (1 + τ * τ)) =
        ((natToField n + 2 * τ * τ) * (1 - τ * τ)) / ((1 - τ) * (1 - τ)) := by
      change ((1 + τ * τ) / ((1 - τ) * (1 - τ))) *
        ((natToField n + 2 * τ * τ) * (1 - τ * τ) / (1 + τ * τ)) = _
      grind
    rw [hrhs_eq]
    exact hdiv
  -- (v) Lower bound:
  have hlower : ((natToField n * (1 - τ * τ) - 2 * τ) / ((natToField n + 2) * (1 - τ * τ))) * R_inf ≤
      isingChainVar τ n / isingChainES τ n := by
    rw [le_div_iff_mul_le hes_pos, hvar, hes]
    have hnp2_pos : (0 : K) < natToField (K := K) n + 2 := by
      have := zero_lt_two_k (K := K); grind
    have hdenL_pos : (0 : K) < (natToField n + 2) * (1 - τ * τ) := mul_pos_of hnp2_pos h1mt2
    have hdenL_ne : (natToField n + 2) * (1 - τ * τ) ≠ 0 := by grind
    have hpow_nn : (0 : K) ≤ τ ^ n := pow_nonneg h0 n
    have hnum_ge : natToField n * (1 - τ * τ) - 2 * τ ≤
        natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n) := by
      have : (0 : K) ≤ 2 * τ * τ ^ n := mul_nonneg_of (by grind) hpow_nn
      grind
    have hfac_le : natToField n + 2 * τ * τ ≤ natToField n + 2 := by
      have hsq : τ * τ ≤ 1 := by
        have := mul_le_mul_right_nonneg h0 (by grind : τ ≤ 1)
        grind
      grind
    -- Note: ((n(1-τ^2) - 2τ) / ((n+2)(1-τ^2))) * R_inf * ((n+2τ^2)(1-τ^2)/(1+τ^2))
    --     = ((n(1-τ^2) - 2τ) * (n+2τ^2) / (n+2)) / (1-τ)^2
    have hratio_le : (natToField n + 2 * τ * τ) / (natToField n + 2) ≤ 1 := by
      rw [div_le_iff_le_mul hnp2_pos]; grind
    have hnum_nn : (0 : K) ≤ natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n) := by
      have h2le : (2 : K) ≤ natToField n := by
        have := hnat_sub
        have hnn := natToField_nonneg (K := K) (n - 2)
        grind
      -- For n >= 2: Var(M_n) >= 0 directly from definition!
      have hvar_nn : ∀ m : Nat, (0 : K) ≤ isingChainVar τ m := by
        intro m
        induction m with
        | zero => simp only [isingChainVar]; grind
        | succ k ihk =>
          simp only [isingChainVar]
          have hg0 : ∀ r : Nat, (0 : K) ≤ geomSum0 τ r := by
            intro r; induction r with
            | zero => simp only [geomSum0]; grind
            | succ s ihs =>
              simp only [geomSum0]
              have hp := pow_nonneg h0 (s + 1); grind
          have := hg0 k; have := zero_lt_one_k (K := K); grind
      have h0le := mul_nonneg_of (by grind : (0 : K) ≤ (1 - τ) * (1 - τ)) (hvar_nn n)
      rw [hvar_all n] at h0le; exact h0le
    have hstep1 : (natToField n * (1 - τ * τ) - 2 * τ) * ((natToField n + 2 * τ * τ) / (natToField n + 2)) ≤
        natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n) := by
      have hfrac_nn : (0 : K) ≤ (natToField n + 2 * τ * τ) / (natToField n + 2) :=
        div_nonneg_of (by grind) hnp2_pos
      have h1 := mul_le_mul_right_nonneg hfrac_nn hnum_ge
      have h2 := mul_le_mul_left_nonneg hnum_nn hratio_le
      have h3 : (natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n)) * 1 =
          natToField n * (1 - τ * τ) - 2 * τ * (1 - τ ^ n) := by grind
      rw [h3] at h2
      exact Std.IsPreorder.le_trans _ _ _ h1 h2
    have hdiv := div_le_div_of_pos hstep1 h1t2
    have hlhs_eq : ((natToField n * (1 - τ * τ) - 2 * τ) / ((natToField n + 2) * (1 - τ * τ))) * R_inf *
        ((natToField n + 2 * τ * τ) * (1 - τ * τ) / (1 + τ * τ)) =
        ((natToField n * (1 - τ * τ) - 2 * τ) * ((natToField n + 2 * τ * τ) / (natToField n + 2))) /
          ((1 - τ) * (1 - τ)) := by
      have hnp2_ne : natToField (K := K) n + 2 ≠ 0 := by grind
      let A : K := natToField n * (1 - τ * τ) - 2 * τ
      let B : K := natToField n + 2
      let C : K := 1 - τ * τ
      let D : K := 1 + τ * τ
      let E : K := (1 - τ) * (1 - τ)
      let F : K := natToField n + 2 * τ * τ
      have hB : B ≠ 0 := hnp2_ne
      have hC : C ≠ 0 := h1mt2_ne
      have hD : D ≠ 0 := h1pt2_ne
      have hE : E ≠ 0 := h1t2_ne
      have hBC : B * C ≠ 0 := hdenL_ne
      change (A / (B * C)) * (D / E) * (F * C / D) = (A * (F / B)) / E
      have hinvBC : (1 : K) / (B * C) = (1 / B) * (1 / C) := by
        have hB1 : B * (1 / B) = 1 := by grind
        have hC1 : C * (1 / C) = 1 := by grind
        have hBC1 : (B * C) * (1 / (B * C)) = 1 := by grind
        have h1 : (B * C) * ((1 / B) * (1 / C)) = 1 := by
          calc (B * C) * ((1 / B) * (1 / C)) = (B * (1 / B)) * (C * (1 / C)) := by grind
            _ = 1 * 1 := by rw [hB1, hC1]
            _ = 1 := by grind
        have hmul := congrArg ((1 / (B * C)) * ·) h1
        have h2 : (1 / (B * C)) * ((B * C) * ((1 / B) * (1 / C))) = ((B * C) * (1 / (B * C))) * ((1 / B) * (1 / C)) := by grind
        rw [h2, hBC1] at hmul
        grind
      have hA_split : A / (B * C) = (A / B) * (1 / C) := by
        calc A / (B * C) = A * (1 / (B * C)) := by grind
          _ = A * ((1 / B) * (1 / C)) := by rw [hinvBC]
          _ = (A / B) * (1 / C) := by grind
      rw [hA_split]
      have hC_can : (1 / C) * C = 1 := by grind
      have hD_can : D * (1 / D) = 1 := by grind
      calc (A / B) * (1 / C) * (D / E) * (F * C / D)
          = (A / B) * F * (1 / E) * ((1 / C) * C) * (D * (1 / D)) := by grind
        _ = (A / B) * F * (1 / E) * 1 * 1 := by rw [hC_can, hD_can]
        _ = (A * (F / B)) / E := by grind
    rw [hlhs_eq]
    exact hdiv
  exact ⟨hvar, hes, hes_pos, hupper, hlower⟩

end ConditionalB6Closure
end EfronSteinPolymerB6
