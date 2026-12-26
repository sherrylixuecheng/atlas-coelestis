import CsdLean4.LF6.AmplitudeDamping
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# QA-24 · Generator and uniqueness for amplitude damping; the coherence bound

Setting: one qubit, index `0` the ground level, rate `γ` real. The imported map
`CSD.LF6.dampingChannel` is given by a formula. Here it is tied to its master equation.

* `dampingChannel_hasDerivAt`: entrywise, `d/dt Φ_t ρ = γ (σ (Φ_t ρ) σ† - ½ {σ†σ, Φ_t ρ})`.
* `dampingChannel_unique`: every entrywise differentiable solution of that equation is `Φ_t ρ₀`.
* `coherence_sq_le_of_positive`: a map with population survival `p` and coherence factor `c`
  that sends positive matrices to positive matrices has `c² ≤ p`. With `p = e^{-t/T₁}` and
  `c = e^{-t/T₂}` this is `T₂ ≤ 2 T₁`.

Proof idea: entrywise the equation is triangular; `x' = c x` is solved by multiplying with
`e^{-ct}`, and the trace is constant. For the bound, test on the vectors `(1, b)`, `b² = c² - p`.

Catalogue id QA-24. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped ComplexOrder

/-- The lowering operator `|0⟩⟨1|`. -/
def dampingLowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The amplitude-damping generator `γ (σ ρ σ† - ½ (σ†σ ρ + ρ σ†σ))`. -/
noncomputable def dampingGenerator (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (γ : ℂ) • (dampingLowering * ρ * dampingLoweringᴴ -
    (1 / 2 : ℂ) • (dampingLoweringᴴ * dampingLowering * ρ +
      ρ * (dampingLoweringᴴ * dampingLowering)))

/-- The qubit map with population survival `p` and coherence factor `c`. -/
def coherenceMap (p c : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ 0 0 + (1 - (p : ℂ)) * ρ 1 1, (c : ℂ) * ρ 0 1; (c : ℂ) * ρ 1 0, (p : ℂ) * ρ 1 1]

private theorem dampingGenerator_eq (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dampingGenerator γ ρ =
      !![(γ : ℂ) * ρ 1 1, -((γ : ℂ) / 2) * ρ 0 1;
        -((γ : ℂ) / 2) * ρ 1 0, -(γ : ℂ) * ρ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dampingGenerator, dampingLowering, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem hasDerivAt_expFactor (c : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (c * s) : ℂ) * z) ((c : ℂ) * ((Real.exp (c * t) : ℂ) * z))
      t := by
  have hInner : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h := (hInner.exp.ofReal_comp).mul_const z
  convert h using 1
  push_cast
  ring

/-- **QA-24 · The imported formula solves the master equation.** -/
theorem dampingChannel_hasDerivAt (γ t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    HasDerivAt (fun s => CSD.LF6.dampingChannel γ s ρ i j)
      (dampingGenerator γ (CSD.LF6.dampingChannel γ t ρ) i j) t := by
  have ePop (s : ℝ) : -(γ * s) = -γ * s := by ring
  have eCoh (s : ℝ) : -(γ * s) / 2 = -γ / 2 * s := by ring
  have hPop : HasDerivAt (fun s : ℝ => (Real.exp (-(γ * s)) : ℂ) * ρ 1 1)
      (-(γ : ℂ) * ((Real.exp (-(γ * t)) : ℂ) * ρ 1 1)) t := by
    simp only [ePop]
    exact (hasDerivAt_expFactor (-γ) (ρ 1 1) t).congr_deriv (by push_cast; ring)
  have hCoh (z : ℂ) : HasDerivAt (fun s : ℝ => (Real.exp (-(γ * s) / 2) : ℂ) * z)
      (-((γ : ℂ) / 2) * ((Real.exp (-(γ * t) / 2) : ℂ) * z)) t := by
    simp only [eCoh]
    exact (hasDerivAt_expFactor (-γ / 2) z t).congr_deriv (by push_cast; ring)
  rw [dampingGenerator_eq]
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun s : ℝ => ρ 0 0 + (1 - (Real.exp (-(γ * s)) : ℂ)) * ρ 1 1)
      ((γ : ℂ) * ((Real.exp (-(γ * t)) : ℂ) * ρ 1 1)) t
    have hFun : (fun s : ℝ => ρ 0 0 + (1 - (Real.exp (-(γ * s)) : ℂ)) * ρ 1 1) =
        fun s : ℝ => ρ 0 0 + ρ 1 1 - (Real.exp (-(γ * s)) : ℂ) * ρ 1 1 := by
      funext s
      ring
    rw [hFun]
    exact (hPop.const_sub (ρ 0 0 + ρ 1 1)).congr_deriv (by ring)
  · exact hCoh (ρ 0 1)
  · exact hCoh (ρ 1 0)
  · exact hPop

private theorem eq_exp_of_hasDerivAt {c : ℝ} {x : ℝ → ℂ}
    (hx : ∀ t, HasDerivAt x ((c : ℂ) * x t) t) (t : ℝ) :
    x t = (Real.exp (c * t) : ℂ) * x 0 := by
  have hD : ∀ s, HasDerivAt (fun s : ℝ => (Real.exp (-c * s) : ℂ) * x s) 0 s := by
    intro s
    have h1 := hasDerivAt_expFactor (-c) 1 s
    simp only [mul_one] at h1
    exact (h1.mul (hx s)).congr_deriv (by push_cast; ring)
  have hConst := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  have hCancel : (Real.exp (c * t) : ℂ) * (Real.exp (-c * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at hConst
  rw [← hConst, ← mul_assoc, hCancel, one_mul]

/-- **QA-24 · Uniqueness.** An entrywise differentiable solution of the amplitude-damping master
equation on the whole line is the imported map applied to its initial value. -/
theorem dampingChannel_unique (γ : ℝ) (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hEvolution : ∀ t i j, HasDerivAt (fun s => ρ s i j) (dampingGenerator γ (ρ t) i j) t)
    (t : ℝ) : ρ t = CSD.LF6.dampingChannel γ t (ρ 0) := by
  simp only [dampingGenerator_eq] at hEvolution
  have h00 : ∀ s, HasDerivAt (fun s => ρ s 0 0) ((γ : ℂ) * ρ s 1 1) s := fun s => hEvolution s 0 0
  have h01 : ∀ s, HasDerivAt (fun s => ρ s 0 1) (((-γ / 2 : ℝ) : ℂ) * ρ s 0 1) s := fun s => by
    have h : HasDerivAt (fun s => ρ s 0 1) (-((γ : ℂ) / 2) * ρ s 0 1) s := hEvolution s 0 1
    exact h.congr_deriv (by push_cast; ring)
  have h10 : ∀ s, HasDerivAt (fun s => ρ s 1 0) (((-γ / 2 : ℝ) : ℂ) * ρ s 1 0) s := fun s => by
    have h : HasDerivAt (fun s => ρ s 1 0) (-((γ : ℂ) / 2) * ρ s 1 0) s := hEvolution s 1 0
    exact h.congr_deriv (by push_cast; ring)
  have h11 : ∀ s, HasDerivAt (fun s => ρ s 1 1) (((-γ : ℝ) : ℂ) * ρ s 1 1) s := fun s => by
    have h : HasDerivAt (fun s => ρ s 1 1) (-(γ : ℂ) * ρ s 1 1) s := hEvolution s 1 1
    exact h.congr_deriv (by push_cast; ring)
  have hTrace : ρ t 0 0 + ρ t 1 1 = ρ 0 0 0 + ρ 0 1 1 := by
    have hD : ∀ s, HasDerivAt (fun s => ρ s 0 0 + ρ s 1 1) 0 s := fun s =>
      ((h00 s).add (h11 s)).congr_deriv (by push_cast; ring)
    exact is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0
  have ePop : -(γ * t) = -γ * t := by ring
  have eCoh : -(γ * t) / 2 = -γ / 2 * t := by ring
  have e01 : ρ t 0 1 = (Real.exp (-(γ * t) / 2) : ℂ) * ρ 0 0 1 := by
    rw [eCoh]
    exact eq_exp_of_hasDerivAt h01 t
  have e10 : ρ t 1 0 = (Real.exp (-(γ * t) / 2) : ℂ) * ρ 0 1 0 := by
    rw [eCoh]
    exact eq_exp_of_hasDerivAt h10 t
  have e11 : ρ t 1 1 = (Real.exp (-(γ * t)) : ℂ) * ρ 0 1 1 := by
    rw [ePop]
    exact eq_exp_of_hasDerivAt h11 t
  ext i j
  fin_cases i <;> fin_cases j
  · change ρ t 0 0 = ρ 0 0 0 + (1 - (Real.exp (-(γ * t)) : ℂ)) * ρ 0 1 1
    linear_combination hTrace - e11
  · exact e01
  · exact e10
  · exact e11

/-- The imported map is `coherenceMap` with `p = e^{-γt}` and `c = e^{-γt/2}`. -/
theorem dampingChannel_eq_coherenceMap (γ t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    CSD.LF6.dampingChannel γ t ρ =
      coherenceMap (Real.exp (-(γ * t))) (Real.exp (-(γ * t) / 2)) ρ := rfl

/-- **QA-24 · Coherence bound.** If the map with survival `0 ≤ p` and coherence factor `c` preserves
positivity, then `c² ≤ p`. Complete positivity is not needed. -/
theorem coherence_sq_le_of_positive {p c : ℝ} (hSurvival : 0 ≤ p)
    (hPositive : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → (coherenceMap p c ρ).PosSemidef) :
    c ^ 2 ≤ p := by
  by_contra hLt
  have hGap : 0 < c ^ 2 - p := by linarith [not_le.1 hLt]
  set b : ℝ := √(c ^ 2 - p) with hb
  have hb2 : b ^ 2 = c ^ 2 - p := Real.sq_sqrt hGap.le
  have hInput : (vecMulVec (![1, (b : ℂ)]) (star ![1, (b : ℂ)])).PosSemidef :=
    posSemidef_vecMulVec_self_star _
  have hDet := (hPositive _ hInput).det_nonneg
  have hValue : (coherenceMap p c (vecMulVec (![1, (b : ℂ)]) (star ![1, (b : ℂ)]))).det =
      ((b ^ 2 * (p - c ^ 2 + p * (1 - p) * b ^ 2) : ℝ) : ℂ) := by
    simp [coherenceMap, Matrix.det_fin_two, vecMulVec_apply]
    ring
  rw [hValue] at hDet
  have hReal : 0 ≤ b ^ 2 * (p - c ^ 2 + p * (1 - p) * b ^ 2) := by exact_mod_cast hDet
  rw [hb2] at hReal
  have hBracket : p - c ^ 2 + p * (1 - p) * (c ^ 2 - p) < 0 := by
    nlinarith [mul_nonneg (sq_nonneg (p - 1 / 2)) hGap.le]
  nlinarith [mul_neg_of_pos_of_neg hGap hBracket]

end Coelestis.AdvancedQuantum
