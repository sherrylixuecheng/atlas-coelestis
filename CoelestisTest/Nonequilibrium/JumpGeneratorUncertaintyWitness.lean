import Coelestis.Nonequilibrium.JumpGeneratorUncertainty

/-!
# NE-16 · Non-vacuity witness for `jump_uncertainty_of_generator`

The hypotheses of `Coelestis.Nonequilibrium.jump_uncertainty_of_generator` hold together for a
concrete nonequilibrium network: the uniformly biased three-state ring.

* States and edges `Fin 3`, edge `e` goes from `e` to `e + 1`.
* Stationary law `π i = 1/3`; forward rate 6 and backward rate 3 on every edge, so the
  stationary one-way fluxes are `a e = 2` and `b e = 1`. Their difference is a constant ring
  flux, hence divergence-free (`hstat`).
* The current counts each forward jump `+1` and each backward jump `-1` (`w e = 1`), so the
  integrated current is `X t = N₊ t - N₋ t` for two independent Poisson counts of rates 6
  and 3. The edge score is `networkScore 2 1 = 1/3`, and the compensated score count is
  `Z t = (X t - 3 t)/3`, so `X t = 3 t + 3 Z t` pathwise.
* In the Hilbert space `EuclideanSpace ℝ (Fin 2)` we represent the constant random variable by
  `one = e₀` and `Z t` by `√t • e₁`; then `⟪one, X t⟫ = 3 t`, `‖Z t‖² = t`,
  `⟪X t, Z t⟫ = 3 t`, and the conditional score means `m` vanish. These are exactly the first
  and second moments of the Poisson representation above.

Known answers: mean current `3 T`, current variance `9 T` (the Poisson value
`(6 + 3) T`), entropy-production rate `3 log 2`, and the instance of the bound reduces to
`2 · (3T)² ≤ 9T · 3T log 2`, i.e. `log 2 ≥ 2/3`.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace

namespace CoelestisTest.Nonequilibrium.JumpGeneratorWitness

open Coelestis.Nonequilibrium

/-- Hilbert space carrying the constant and the compensated score count. -/
abbrev H := EuclideanSpace ℝ (Fin 2)

noncomputable def e₀ : H := EuclideanSpace.single 0 1
noncomputable def e₁ : H := EuclideanSpace.single 1 1

def src : Fin 3 → Fin 3 := fun e => e
def dst : Fin 3 → Fin 3 := fun e => e + 1
def a : Fin 3 → ℝ := fun _ => 2
def b : Fin 3 → ℝ := fun _ => 1
def w : Fin 3 → ℝ := fun _ => 1
noncomputable def π : Fin 3 → ℝ := fun _ => 1/3

/-- Compensated score count `Z t = √t • e₁`. -/
noncomputable def Z (t : ℝ) : H := Real.sqrt t • e₁
/-- Integrated current `X t = 3 t • one + 3 • Z t`. -/
noncomputable def X (t : ℝ) : H := (3 * t) • e₀ + (3 : ℝ) • Z t
/-- Conditional means of the current (irrelevant to the hypotheses). -/
def j : ℝ → Fin 3 → ℝ := fun t _ => 3 * t
/-- Conditional means of the score count vanish. -/
def m : ℝ → Fin 3 → ℝ := fun _ _ => 0
def dm : ℝ → Fin 3 → ℝ := fun _ _ => 0

lemma inner_e₀_e₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
lemma inner_e₀_e₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
  rw [e₀, e₁, EuclideanSpace.inner_single_left]; simp
lemma inner_e₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by
  rw [e₀, e₁, EuclideanSpace.inner_single_left]; simp
lemma inner_e₁_e₁ : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]

lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

lemma inner_one_X (t : ℝ) : ⟪e₀, X t⟫_ℝ = 3 * t := by
  simp [X, Z, inner_add_right, real_inner_smul_right, norm_e₀, inner_e₀_e₁]

lemma inner_one_Z (t : ℝ) : ⟪e₀, Z t⟫_ℝ = 0 := by
  simp [Z, real_inner_smul_right, inner_e₀_e₁]

lemma norm_Z_sq {t : ℝ} (ht : 0 ≤ t) : ‖Z t‖ ^ 2 = t := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Z, real_inner_smul_left, real_inner_smul_right, inner_e₁_e₁, mul_one]
  exact Real.mul_self_sqrt ht

lemma inner_X_Z {t : ℝ} (ht : 0 ≤ t) : ⟪X t, Z t⟫_ℝ = 3 * t := by
  have h := norm_Z_sq ht
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [X, inner_add_left, real_inner_smul_left, h]
  simp [Z, real_inner_smul_right, inner_e₀_e₁]

lemma score_val : networkScore 2 1 = 1/3 := by
  unfold networkScore; norm_num

lemma hstat (u : Fin 3 → ℝ) : (∑ e, (a e - b e) * (u (dst e) - u (src e))) = 0 := by
  simp only [Fin.sum_univ_three, a, b, dst, src]
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  simp only [zero_add, h2]
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  rw [h1]
  ring

lemma continuous_Z : Continuous Z :=
  Real.continuous_sqrt.smul continuous_const

lemma continuous_X : Continuous X :=
  ((continuous_const.mul continuous_id).smul continuous_const).add
    (continuous_Z.const_smul (3 : ℝ))

/-- The generator right-hand side of the ring equals `3A + B + 3C`. -/
lemma generator_rhs (t A B C : ℝ) (u : Fin 3 → ℝ) :
    ((∑ e, a e * jumpTestIncrement A B C (u (src e)) (u (dst e))
          (j t (src e)) (m t (src e)) (w e) (networkScore (a e) (b e))) +
      ∑ e, b e * jumpTestIncrement A B C (u (dst e)) (u (src e))
          (j t (dst e)) (m t (dst e)) (-w e) (-networkScore (a e) (b e))) =
      3 * A + B + 3 * C := by
  simp only [jump_test_affine, a, b, w, m, score_val, Fin.sum_univ_three, src, dst]
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  simp only [zero_add, h1, h2]
  ring

lemma hgen (t : ℝ) (ht : 0 < t) (A B C : ℝ) (u : Fin 3 → ℝ) :
    HasDerivAt (fun s => A * ⟪e₀, X s⟫_ℝ + B * ‖Z s‖^2 + C * ⟪X s, Z s⟫_ℝ +
        ∑ i, π i * m s i * u i)
      ((∑ e, a e * jumpTestIncrement A B C (u (src e)) (u (dst e))
          (j t (src e)) (m t (src e)) (w e) (networkScore (a e) (b e))) +
        ∑ e, b e * jumpTestIncrement A B C (u (dst e)) (u (src e))
          (j t (dst e)) (m t (dst e)) (-w e) (-networkScore (a e) (b e))) t := by
  rw [generator_rhs]
  have hlin : HasDerivAt (fun s : ℝ => (3 * A + B + 3 * C) * s) (3 * A + B + 3 * C) t := by
    simpa using (hasDerivAt_id t).const_mul (3 * A + B + 3 * C)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  simp only [inner_one_X, norm_Z_sq hs0, inner_X_Z hs0, m]
  simp
  ring

/-- The hypotheses of `jump_uncertainty_of_generator` hold simultaneously for the biased ring;
the conclusion is the resulting finite-time uncertainty bound. -/
theorem ring_witness (T : ℝ) (hT : 0 < T) :
    2 * ⟪e₀, X T⟫_ℝ ^ 2 ≤ ‖X T - ⟪e₀, X T⟫_ℝ • e₀‖^2 *
      (T * ∑ e, (a e - b e) * Real.log (a e / b e)) :=
  jump_uncertainty_of_generator src dst a b w π e₀ X Z j m dm
    (fun _ => by norm_num [a]) (fun _ => by norm_num [b]) (fun _ => by norm_num [π])
    hstat norm_e₀
    (by simp [X, Z]) (by simp [Z]) (fun _ => rfl)
    (fun _ => continuousOn_const)
    (fun _ _ _ => hasDerivAt_const _ _)
    (fun t _ => by simp [inner_one_Z, m])
    ((continuous_const.inner continuous_X).continuousOn)
    ((continuous_Z.norm.pow 2).continuousOn)
    ((continuous_X.inner continuous_Z).continuousOn)
    hgen T hT

/-- Known answer: the mean current is `3 T`. -/
example (T : ℝ) : ⟪e₀, X T⟫_ℝ = 3 * T := inner_one_X T

/-- Known answer: the current variance is the Poisson value `(6 + 3) T = 9 T`. -/
theorem ring_variance {T : ℝ} (hT : 0 ≤ T) : ‖X T - ⟪e₀, X T⟫_ℝ • e₀‖ ^ 2 = 9 * T := by
  have h : X T - ⟪e₀, X T⟫_ℝ • e₀ = (3 : ℝ) • Z T := by
    rw [inner_one_X]; simp [X]
  rw [h, norm_smul, mul_pow, norm_Z_sq hT]
  norm_num

/-- Known answer: the entropy-production rate of the ring is `3 log 2`. -/
theorem ring_entropy_production :
    (∑ e, (a e - b e) * Real.log (a e / b e)) = 3 * Real.log 2 := by
  simp [a, b]
  ring

/-- Known answer: the score information `∑ s² (a + b)` of the ring is `1`. -/
example : (∑ e, networkScore (a e) (b e) ^ 2 * (a e + b e)) = 1 := by
  simp only [a, b, score_val, Fin.sum_univ_three]
  norm_num

end CoelestisTest.Nonequilibrium.JumpGeneratorWitness
