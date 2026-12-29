import Coelestis.Nonequilibrium.MarkovJumpCurrentUncertainty
import Coelestis.Nonequilibrium.FiniteMarkovGenerator

/-!
# NE-16 · Uniformization reproduces the jump process: semigroup, counting statistics,
irreducible case

Theory. The NE-16 uncertainty relation (`MarkovJumpCurrentUncertainty`) represents the
stationary jump process by uniformization: a Poisson(`ΛT`) number of steps of `P = I + Q/Λ`.
This file checks that representation against the standard generator description of a finite
Markov jump process and removes one explicit hypothesis of the headline.

Results.
* `uniformized_semigroup_hasSum` (Jensen's uniformization identity). For every real matrix `Q`,
  `Λ > 0` and `T ≥ 0`, `Σ_n Poisson(ΛT){n} · P^n = exp(T Q)` entrywise. No generator property
  is used. So the uniformized state at time `T` has the transition matrix
  `markovSemigroup Q T` of NE-38.
* `uniformized_tilted_hasSum` (full counting statistics). For an antisymmetric increment `d`,
  every initial vector `π`, every `θ` and every terminal weight `g`, the Poisson mixture of the
  skeleton expectations of `e^{θ J} g(X)` equals `π · exp(T Q_θ) g`, where the tilted generator is
  `(Q_θ)_xy = Q_xy e^{θ d_xy}`. This is the generator (Feynman–Kac) formula for the joint law of
  the counting current and the final state of the jump process. The right side does not involve
  `Λ`, so the uniformized law of `(J_T, X_T)` is the same for every `Λ > 0`.
  `jump_current_mgf` is the case `g = 1`: `E[e^{θ J_T}] = π · exp(T Q_θ) 1`.
* `markov_jump_current_uncertainty_irreducible`. For an irreducible generator, the positivity
  hypothesis `hPos` of `markov_jump_current_uncertainty` follows from the other hypotheses.
  It uses the NE-38 results `markov_stationary_exists` and `markov_stationary_unique`.

Setting and assumptions. A finite state space; real matrices throughout; Poisson weights from
Mathlib's `poissonMeasure`.

Not covered. A process on càdlàg path space is not built. The identification with the jump
process is through its transition semigroup and its tilted semigroup. These are the textbook
generator characterizations; Mathlib has no path-space construction. Microscopic
reversibility (`hRev`) cannot be dropped. The test file gives a one-way ring that satisfies all
other hypotheses, where the conclusion fails.

Catalogue id: NE-16 (supplement to `MarkovJumpCurrentUncertainty`). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The tilted generator `(Q_θ)_xy = Q_xy e^{θ d_xy}` of the counting current with increments
`d`. With `d x x = 0` its diagonal is that of `Q`. -/
noncomputable def tiltedGenerator {V : Type*} (Q : Matrix V V ℝ) (d : V → V → ℝ) (θ : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun x y => Q x y * Real.exp (θ * d x y)

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jensen's uniformization identity: `Σ_n Poisson(ΛT){n} (I + Q/Λ)^n = exp(T Q)`, entrywise. -/
theorem uniformized_semigroup_hasSum (Q : Matrix V V ℝ) (Λ T : ℝ) (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (i j : V) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        (uniformizedKernel Q Λ ^ n) i j) (markovSemigroup Q T i j) := by
  let _ : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
  set a : ℝ := Λ * T with ha
  have ha0 : 0 ≤ a := mul_nonneg hΛ.le hT
  set P : Matrix V V ℝ := uniformizedKernel Q Λ with hP
  have hsplit : T • Q = a • P + algebraMap ℝ (Matrix V V ℝ) (-a) := by
    rw [hP, uniformizedKernel, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one]
    have : a * Λ⁻¹ = T := by rw [ha]; field_simp
    rw [this, neg_smul]
    abel
  have hexp : markovSemigroup Q T =
      NormedSpace.exp (a • P) * algebraMap ℝ (Matrix V V ℝ) (NormedSpace.exp (-a)) := by
    rw [markovSemigroup, hsplit,
      Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _)]
    congr 1
    exact (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix V V ℝ) (-a)).symm
  have hentry : markovSemigroup Q T i j = Real.exp (-a) * NormedSpace.exp (a • P) i j := by
    rw [hexp, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Matrix.smul_apply,
      smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (a • P)
  have hij : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (a • P) ^ n) i j)
      (NormedSpace.exp (a • P) i j) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (a • P), Matrix.tsum_apply hs]
    exact ((Pi.summable.mp (Pi.summable.mp hs i)) j).hasSum
  rw [hentry]
  convert hij.mul_left (Real.exp (-a)) using 1
  funext n
  rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal _ ha0, smul_pow,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The tilted skeleton kernel is the uniformized kernel of the tilted generator. -/
private theorem tilted_kernel (Q : Matrix V V ℝ) (d : V → V → ℝ) (Λ θ : ℝ)
    (hDiag : ∀ x, d x x = 0) :
    (Matrix.of fun x y => uniformizedKernel Q Λ x y * Real.exp (θ * d x y)) =
      uniformizedKernel (tiltedGenerator Q d θ) Λ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [uniformizedKernel, tiltedGenerator, hDiag]
  · simp [uniformizedKernel, tiltedGenerator, Matrix.one_apply, hxy]
    ring

/-- `n`-step skeleton expectation of `e^{θ J} w(X)` as a matrix power of the tilted kernel. -/
private theorem path_exp_tilted (K : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (θ : ℝ)
    (n : ℕ) (w : V → ℝ) :
    networkPathExpectation (fun x y => K x y) π d n (fun i s => Real.exp (θ * s) * w i) =
      π ⬝ᵥ ((Matrix.of fun x y => K x y * Real.exp (θ * d x y)) ^ n *ᵥ w) := by
  induction n generalizing w with
  | zero => simp [networkPathExpectation, dotProduct]
  | succ n ih =>
    have hf : (fun i s => ∑ j, K i j * (Real.exp (θ * (s + d i j)) * w j)) =
        fun i s => Real.exp (θ * s) *
          ((Matrix.of fun x y => K x y * Real.exp (θ * d x y)) *ᵥ w) i := by
      funext i s
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, Real.exp_add, Matrix.of_apply]
      ring
    simp only [networkPathExpectation]
    rw [hf, ih, Matrix.mulVec_mulVec, ← pow_succ]

/-- Counting statistics: the uniformized joint law of `(J_T, X_T)` is given by the tilted
generator, `Σ_n Poisson(ΛT){n} E_n[e^{θ J} g(X_n)] = π · exp(T Q_θ) g`, for every `Λ > 0`. -/
theorem uniformized_tilted_hasSum (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) (θ : ℝ) (g : V → ℝ) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n
          (fun i s => Real.exp (θ * s) * g i))
      (π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ g)) := by
  have hDiag (x : V) : d x x = 0 := by have := hAnti x x; linarith
  have hterm (n : ℕ) :
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
        networkPathExpectation (fun x y => uniformizedKernel Q Λ x y) π d n
          (fun i s => Real.exp (θ * s) * g i) =
        ∑ i, ∑ j, π i * g j *
          ((ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T))).real {n} *
            (uniformizedKernel (tiltedGenerator Q d θ) Λ ^ n) i j) := by
    rw [path_exp_tilted, tilted_kernel Q d Λ θ hDiag, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have htarget : π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ g) =
      ∑ i, ∑ j, π i * g j * markovSemigroup (tiltedGenerator Q d θ) T i j := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htarget]
  convert hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun j (_ : j ∈ Finset.univ) =>
    (uniformized_semigroup_hasSum (tiltedGenerator Q d θ) Λ T hΛ hT i j).mul_left (π i * g j)
    using 1
  funext n
  exact hterm n

/-- Moment generating function of the counting current: `E[e^{θ J_T}] = π · exp(T Q_θ) 1`,
whatever the uniformization rate `Λ > 0`. -/
theorem jump_current_mgf (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T) (θ : ℝ) :
    jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s)) =
      π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ fun _ => 1) := by
  have h := (uniformized_tilted_hasSum Q π d Λ T hAnti hΛ hT θ fun _ => 1).tsum_eq
  simp only [mul_one] at h
  rw [jumpCurrentExpect, h]

/-- The uncertainty relation for an irreducible generator: positivity of the stationary law is
derived, not assumed. -/
theorem markov_jump_current_uncertainty_irreducible (Q : Matrix V V ℝ) (π : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    2 * jumpCurrentMean Q π d Λ T ^ 2 ≤
      jumpCurrentVariance Q π d Λ T * (T * markovEntropyRate Q π) := by
  have hNe : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp at hNorm
  have hGen : IsMarkovGenerator Q := ⟨hOff, hRow⟩
  have hπQ : π ᵥ* Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hStat y
  obtain ⟨π₀, hPos₀, hNorm₀, hStat₀⟩ := markov_stationary_exists Q hGen hIrr
  have hEq : π = π₀ := markov_stationary_unique Q hGen hIrr π₀ π hStat₀ hNorm₀ hπQ hNorm
  have hPos : ∀ x, 0 < π x := by rw [hEq]; exact hPos₀
  exact markov_jump_current_uncertainty Q π d Λ T hOff hRow hRev hPos hNorm hStat hAnti hΛ hT

end Proofs

end Coelestis.Nonequilibrium
