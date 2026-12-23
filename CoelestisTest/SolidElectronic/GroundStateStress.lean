import Coelestis.SolidElectronic.GroundStateStress
import CoelestisTest.SolidElectronic.QuantumStress
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Coelestis.SolidElectronic.QuantumStressTest

example (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω toyStrainEv Δ = (inner ℂ (1 : ℂ) ((fderiv ℝ toyStrainH 0 Δ) 1)).re / Ω := by
  apply nm_ground_state_stress one_pos toyStrain_contDiff.contDiffOn
    (fun ε _ => real_smul_one_selfAdjoint (1 + ε 0 0)) toyStrainEv_continuous.continuousOn
    one_pos (fun ε _ e v hv h => Or.inl (toyStrain_gap ε e v hv h)) (by simp)
    (toyStrain_apply 0 1) (fun e v hv h => by
      have he : e = toyStrainEv 0 := toyStrain_gap 0 e v hv h
      linarith) Δ

end Coelestis.SolidElectronic.QuantumStressTest

/-!
## A genuine two-level example

On `E = ℂ²` take the strained diagonal Hamiltonian
`H(ε) = diag(−1 + ε₀₀, 2 + ε₁₁)`, which is not a multiple of the identity. On the ball
`‖ε‖ < 1/2` the lower level `Ev(ε) = −1 + ε₀₀` stays below `−1/2` and the upper level above
`3/2`, so it is isolated by the gap `g = 1`. The ground state at zero strain is `u = e₀`, and
`Ev 0 = −1` is the smallest eigenvalue of `H 0` (the other is `2`). Every hypothesis of
`nm_ground_state_stress`, including the unused ground-state one, therefore holds in a case where
`H 0` has two distinct eigenvalues. Known answer: `nmStress Ω Ev Δ = Δ₀₀ / Ω`, hence the
Hellmann–Feynman matrix element `Re⟨e₀, DH(0)Δ e₀⟩` equals `Δ₀₀`.
-/

namespace Coelestis.SolidElectronic.GroundStateStressTest

open Matrix WithLp

/-- The two-level Hilbert space `ℂ²`. -/
abbrev E2 := EuclideanSpace ℂ (Fin 2)

/-- Projection onto the first basis vector. -/
noncomputable def P0 : E2 →L[ℂ] E2 := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![(1 : ℂ), 0])

/-- Projection onto the second basis vector. -/
noncomputable def P1 : E2 →L[ℂ] E2 := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![(0 : ℂ), 1])

/-- Lower level `−1 + ε₀₀`. -/
noncomputable def lowEv (ε : NMStrain) : ℝ := -1 + ε 0 0

/-- Upper level `2 + ε₁₁`. -/
noncomputable def highEv (ε : NMStrain) : ℝ := 2 + ε 1 1

/-- The strained two-level Hamiltonian `diag(−1 + ε₀₀, 2 + ε₁₁)`. -/
noncomputable def H2 (ε : NMStrain) : E2 →L[ℂ] E2 :=
  ((lowEv ε : ℝ) : ℂ) • P0 + ((highEv ε : ℝ) : ℂ) • P1

/-- The ground state `e₀`. -/
noncomputable def u0 : E2 := EuclideanSpace.single 0 1

theorem H2_ofLp (ε : NMStrain) (v : E2) :
    ofLp (H2 ε v) 0 = (lowEv ε : ℂ) * ofLp v 0 ∧ ofLp (H2 ε v) 1 = (highEv ε : ℂ) * ofLp v 1 := by
  simp [H2, P0, P1, mulVec_diagonal]

theorem diag_selfAdjoint (a b : ℝ) :
    IsSelfAdjoint (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![(a : ℂ), (b : ℂ)])) := by
  have hM : star (diagonal ![(a : ℂ), (b : ℂ)]) = diagonal ![(a : ℂ), (b : ℂ)] := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [isSelfAdjoint_iff, ← map_star, hM]

theorem H2_eq (ε : NMStrain) :
    H2 ε = toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (diagonal ![((lowEv ε : ℝ) : ℂ), ((highEv ε : ℝ) : ℂ)]) := by
  ext v : 1
  apply (WithLp.ofLp_injective 2)
  funext i
  fin_cases i <;> simp [H2, P0, P1, mulVec_diagonal]

theorem H2_selfAdjoint (ε : NMStrain) : IsSelfAdjoint (H2 ε) := by
  rw [H2_eq]
  exact diag_selfAdjoint _ _

theorem H2_contDiff : ContDiff ℝ 2 H2 := by
  have hl : ContDiff ℝ 2 (fun ε : NMStrain => ((lowEv ε : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (by show ContDiff ℝ 2 (fun ε : NMStrain => -1 + ε 0 0); fun_prop)
  have hh : ContDiff ℝ 2 (fun ε : NMStrain => ((highEv ε : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (by show ContDiff ℝ 2 (fun ε : NMStrain => 2 + ε 1 1); fun_prop)
  exact (hl.smul contDiff_const).add (hh.smul contDiff_const)

theorem lowEv_continuous : Continuous lowEv := by unfold lowEv; fun_prop

theorem entry_lt {ε : NMStrain} (hε : ε ∈ Metric.ball (0 : NMStrain) (1 / 2)) (i j : Fin 3) :
    |ε i j| < 1 / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hε
  have h1 : ‖ε i‖ ≤ ‖ε‖ := norm_le_pi_norm ε i
  have h2 : ‖ε i j‖ ≤ ‖ε i‖ := norm_le_pi_norm (ε i) j
  rw [← Real.norm_eq_abs]
  linarith

/-- An eigenpair of `H2 ε` is either the lower level or the upper one. -/
theorem H2_eig (ε : NMStrain) (e : ℝ) (v : E2) (hv : v ≠ 0) (h : H2 ε v = (e : ℂ) • v) :
    e = lowEv ε ∨ e = highEv ε := by
  obtain ⟨h0, h1⟩ := H2_ofLp ε v
  have c0 := congrArg (fun w : E2 => ofLp w 0) h
  have c1 := congrArg (fun w : E2 => ofLp w 1) h
  simp only [ofLp_smul, Pi.smul_apply, smul_eq_mul] at c0 c1
  rw [h0] at c0
  rw [h1] at c1
  by_cases hv0 : ofLp v 0 = 0
  · have hv1 : ofLp v 1 ≠ 0 := by
      intro hv1
      apply hv
      apply (WithLp.ofLp_injective 2)
      funext i
      fin_cases i <;> simp [hv0, hv1]
    right
    exact Complex.ofReal_injective (mul_right_cancel₀ hv1 c1).symm
  · left
    exact Complex.ofReal_injective (mul_right_cancel₀ hv0 c0).symm

theorem H2_gap : ∀ ε ∈ Metric.ball (0 : NMStrain) (1 / 2), ∀ (e : ℝ) (v : E2), v ≠ 0 →
    H2 ε v = (e : ℂ) • v → e = lowEv ε ∨ 1 ≤ |e - lowEv ε| := by
  intro ε hε e v hv h
  rcases H2_eig ε e v hv h with he | he
  · exact Or.inl he
  · right
    have a := abs_lt.mp (entry_lt hε 0 0)
    have b := abs_lt.mp (entry_lt hε 1 1)
    rw [he, highEv, lowEv, abs_of_pos (by linarith)]
    linarith

theorem u0_norm : ‖u0‖ = 1 := by simp [u0]

theorem H2_u0 : H2 0 u0 = ((lowEv 0 : ℝ) : ℂ) • u0 := by
  apply (WithLp.ofLp_injective 2)
  funext i
  fin_cases i <;> simp [H2, P0, P1, u0, lowEv, highEv, mulVec_diagonal]

/-- Known answer: `e₁` is an eigenvector of `H2 0` with the other eigenvalue `2`, so `H2 0` is
not scalar. -/
example : H2 0 (EuclideanSpace.single 1 1) = ((2 : ℝ) : ℂ) • EuclideanSpace.single 1 1 := by
  apply (WithLp.ofLp_injective 2)
  funext i
  fin_cases i <;> simp [H2, P0, P1, lowEv, highEv, mulVec_diagonal]

theorem H2_ground : ∀ (e : ℝ) (v : E2), v ≠ 0 → H2 0 v = (e : ℂ) • v → lowEv 0 ≤ e := by
  intro e v hv h
  rcases H2_eig 0 e v hv h with he | he <;> norm_num [he, lowEv, highEv]

/-- Test: every hypothesis of `nm_ground_state_stress` holds for the two-level example. -/
theorem H2_stress (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω lowEv Δ = (inner ℂ u0 ((fderiv ℝ H2 0 Δ) u0)).re / Ω :=
  nm_ground_state_stress (by norm_num) H2_contDiff.contDiffOn (fun ε _ => H2_selfAdjoint ε)
    lowEv_continuous.continuousOn one_pos H2_gap u0_norm H2_u0 H2_ground Δ

/-- Known answer: the stress along `Δ` is `Δ₀₀ / Ω`. -/
theorem H2_stress_value (Ω : ℝ) (Δ : NMStrain) : nmStress Ω lowEv Δ = Δ 0 0 / Ω := by
  unfold nmStress lowEv
  congr 1
  have h : HasDerivAt (fun t : ℝ => -1 + (t • Δ) 0 0) (Δ 0 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δ 0 0)).const_add (-1)
  exact h.deriv

/-- Known answer: the Hellmann–Feynman matrix element `Re⟨e₀, DH(0)Δ e₀⟩` equals `Δ₀₀`. -/
example (Δ : NMStrain) : (inner ℂ u0 ((fderiv ℝ H2 0 Δ) u0)).re = Δ 0 0 := by
  have h := (H2_stress 1 Δ).symm.trans (H2_stress_value 1 Δ)
  simpa using h

end Coelestis.SolidElectronic.GroundStateStressTest
