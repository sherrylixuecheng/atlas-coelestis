import Coelestis.RateTheory.InstantonRingPolymer

/-!
# Tests for the multidimensional Laplace method and ring-polymer Im F (RT-13)

* Non-vacuity: the one-bead harmonic well `f(x) = x₀²/2` (Hessian `A = 1`) satisfies every
  hypothesis of `laplace_asymptotic_pi`, and with the barrier Hessian `H = −1` (one negative
  eigenvalue) every hypothesis of `ringPolymerImF_asymptotic`.
* Known answers: the prescription gives `Z_b = −i · ½ √(2πħ) e^{−Sb/ħ}` for `H = −1`; the
  ring-polymer action of a collapsed three-bead ring is `3 Δτ V(x)`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- The coordinate projection on `Fin 1 → ℝ`. -/
noncomputable abbrev P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- Hessian of the harmonic well. -/
noncomputable abbrev wellHess : (Fin 1 → ℝ) →L[ℝ] ((Fin 1 → ℝ) →L[ℝ] ℝ) := P.smulRight P

/-- The one-bead harmonic well. -/
noncomputable def well (x : Fin 1 → ℝ) : ℝ := x 0 ^ 2 / 2

theorem well_hasFDerivAt (x : Fin 1 → ℝ) : HasFDerivAt well (wellHess x) x := by
  have hfun : well = fun y => (1 / 2 : ℝ) • (y 0 ^ 2) := by
    funext y; simp only [well, smul_eq_mul]; ring
  rw [hfun]
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).pow 2).const_smul (1 / 2 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp [wellHess, P]
  ring

theorem well_norm_le (x : Fin 1 → ℝ) : ‖x‖ ≤ |x 0| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]

theorem well_sep : ∀ δ > 0, ∃ η > 0, ∀ x : Fin 1 → ℝ, δ ≤ ‖x - 0‖ → well 0 + η ≤ well x := by
  intro δ hδ
  refine ⟨δ ^ 2 / 2, by positivity, fun x hx => ?_⟩
  rw [sub_zero] at hx
  have h := hx.trans (well_norm_le x)
  have h2 : δ ^ 2 ≤ x 0 ^ 2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ hδ.le h 2
  simp only [well, Pi.zero_apply]
  linarith

theorem well_integrable : Integrable (fun x : Fin 1 → ℝ => Real.exp (-(well x - well 0))) := by
  have h : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hEmb := (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (g := fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))
  refine (hEmb.2 h).congr (Eventually.of_forall fun x => ?_)
  simp [well, MeasurableEquiv.funUnique, Function.comp]
  ring_nf

theorem well_hess (h : Fin 1 → ℝ) : wellHess h h = h ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ h) := by
  simp [wellHess, P, dotProduct]

/-- Non-vacuity and known answer of the `N`-dimensional Laplace method: the ratio for the
harmonic well with amplitude `1` tends to `1`. -/
theorem well_laplace :
    Tendsto (fun ħ => (∫ x, (fun _ : Fin 1 → ℝ => (1 : ℝ)) x * Real.exp (-(well x - well 0) / ħ)) /
      Real.sqrt ((2 * π * ħ) ^ Fintype.card (Fin 1) / (1 : Matrix (Fin 1) (Fin 1) ℝ).det))
      (𝓝[>] 0) (𝓝 1) :=
  laplace_asymptotic_pi well (fun _ => 1) (fun x => wellHess x) wellHess 0 1 1
    well_hasFDerivAt wellHess.hasFDerivAt well_hess Matrix.PosDef.one well_sep well_integrable
    continuous_const (fun _ => by simp)

/-- The barrier Hessian `H = −1` on one bead. -/
theorem negOne_hermitian : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
  simp [Matrix.IsHermitian]

theorem negOne_eigenvalue : negOne_hermitian.eigenvalues 0 = -1 := by
  have h := negOne_hermitian.det_eq_prod_eigenvalues
  simp at h
  linarith

theorem negOne_oneNeg :
    (Finset.univ.filter fun i => negOne_hermitian.eigenvalues i < 0).card = 1 := by
  have hAll : (Finset.univ.filter fun i => negOne_hermitian.eigenvalues i < 0) = Finset.univ := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [negOne_eigenvalue]
  rw [hAll]
  rfl

theorem negOne_det : (-1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by simp

/-- Known answer of the prescription: one bead, `H = −1`. -/
theorem negOne_rotated (Sb ħ : ℝ) (hħ : 0 < ħ) :
    rotatedSaddleIntegral (-1) negOne_hermitian Sb ħ =
      -Complex.I * ((1 / 2 * Real.sqrt (2 * π * ħ) * Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  rw [rotatedSaddleIntegral_eq _ negOne_hermitian Sb ħ hħ negOne_det negOne_oneNeg]
  simp

/-- Non-vacuity of the ring-polymer Im F theorem: harmonic well, `H = −1`, `Sb = 1`; the rate
behaves as `e^{−1/ħ}`. -/
theorem well_imF :
    Tendsto (fun ħ => ringPolymerImFRate well (-1) negOne_hermitian 1 ħ /
      (Real.sqrt ((1 : Matrix (Fin 1) (Fin 1) ℝ).det / |(-1 : Matrix (Fin 1) (Fin 1) ℝ).det|) *
        Real.exp (-(1 - well 0) / ħ))) (𝓝[>] 0) (𝓝 1) :=
  ringPolymerImF_asymptotic well (fun x => wellHess x) wellHess 0 1 well_hasFDerivAt
    wellHess.hasFDerivAt well_hess Matrix.PosDef.one well_sep well_integrable (-1)
    negOne_hermitian 1 negOne_det negOne_oneNeg (by simp [well])

/-- Known answer: a collapsed three-bead ring has action `3 Δτ V(x)`. -/
example (m Δτ x : ℝ) :
    ringPolymerAction 3 m Δτ (fun y => y ^ 2) (fun _ => x) = 3 * Δτ * x ^ 2 := by
  rw [ringPolymerAction_const]
  norm_num

end CoelestisTest.RateTheory
