import Coelestis.QuantumDynamics.WignerMixed
import Coelestis.QuantumDynamics.WignerGaussian

/-!
# Tests for Wigner functions of mixed states (QD-13)

* Known answers: a one-component ensemble with weight `1` reproduces the pure-state Wigner
  function; the equal-weight mixture of `ψ` and `-ψ` has the Wigner function of `ψ`; the diagonal
  of the density kernel is `∑ wᵢ |ψᵢ(x)|²`.
* Non-vacuity: a genuine two-component ensemble (the oscillator ground state and its phase-rotated
  copy, each on its stationary path) satisfies all hypotheses of `moyal_evolution_wignerMixed`, and
  convex weights satisfy the positivity hypotheses.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerMixed

open MeasureTheory SchwartzMap Filter Topology Polynomial Coelestis.QuantumDynamics

/-- Known answer: a single state with weight one. -/
example (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wignerMixed ħ (fun _ : Unit => 1) (fun _ => ψ) x p = wigner ħ ψ x p := by
  simp [wignerMixed_eq_sum]

/-- Known answer: mixing `ψ` and `-ψ` with weights `1/2` gives the Wigner function of `ψ`. -/
example (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wignerMixed ħ (fun _ : Bool => (1 / 2 : ℝ)) (fun b => if b then ψ else -ψ) x p =
      wigner ħ ψ x p := by
  rw [wignerMixed_eq_sum, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [show -ψ = (-1 : ℂ) • ψ from (neg_one_smul ℂ ψ).symm, wigner_smul]
  norm_num
  ring

/-- Known answer: the diagonal of the density kernel. -/
example (ψ χ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    densityKernel ![(1 / 3 : ℝ), 2 / 3] ![ψ, χ] x x =
      (((1 / 3) * ‖ψ x‖ ^ 2 + (2 / 3) * ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [densityKernel_diag, Fin.sum_univ_two]
  rfl

/-- Non-vacuity: convex weights satisfy the positivity hypothesis. -/
example (ψ χ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ (∫ p, wignerMixed 1 ![(1 / 3 : ℝ), 2 / 3] ![ψ, χ] x p).re :=
  (integral_wignerMixed_momentum_nonneg 1 one_pos _
    (fun i => by fin_cases i <;> norm_num) _ x).1

/-- Non-vacuity: a two-component ensemble of distinct stationary oscillator states (the ground
state `φ` and `iφ`) satisfies every hypothesis of the mixed-state Moyal evolution theorem. -/
example (t x p : ℝ) : ∃ φb : Bool → 𝓢(ℝ, ℂ), φb true ≠ φb false ∧
    HasDerivAt (fun s => wignerMixed 1 (fun _ : Bool => (1 / 2 : ℝ))
        (fun b => Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ))) • φb b) x p)
      (-((p / 1 : ℝ) : ℂ) * deriv (fun x' => wignerMixed 1 (fun _ : Bool => (1 / 2 : ℝ))
          (fun b => Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φb b) x' p) x +
        ∑ j ∈ Finset.range ((C (1 / 2 : ℝ) * X ^ 2).natDegree + 1),
          (((hasseDeriv (2 * j + 1) (C (1 / 2 : ℝ) * X ^ 2)).eval x *
              (-((1 : ℝ) ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wignerMixed 1 (fun _ : Bool => (1 / 2 : ℝ))
              (fun b => Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φb b)
                x p') p) t := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_gaussian
  obtain ⟨φb, hφb⟩ : ∃ φb : Bool → 𝓢(ℝ, ℂ), ∀ b, φb b = (if b then Complex.I else 1) • φ :=
    ⟨_, fun _ => rfl⟩
  have hEig : ∀ b : Bool, schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) (φb b) =
      (((1 / 2 : ℝ)) : ℂ) • φb b := by
    intro b
    rw [hφb, map_smul, schrodingerHam_gaussian φ hφ, smul_comm]
    push_cast; rfl
  have hDeriv : ∀ b : Bool, Tendsto (fun s => (s - t)⁻¹ •
      (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ))) • φb b -
        Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φb b)) (𝓝[≠] t)
      (𝓝 ((-(Complex.I * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ)))) • φb b)) :=
    fun b => (stationary_solves_schrodinger 1 1 one_ne_zero _ (1 / 2) _ (hEig b) t).1
  have hSchr : ∀ b : Bool, (Complex.I * ((1 : ℝ) : ℂ)) •
      ((-(Complex.I * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ)))) • φb b) =
      schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2)
        (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φb b) :=
    fun b => (stationary_solves_schrodinger 1 1 one_ne_zero _ (1 / 2) _ (hEig b) t).2
  refine ⟨φb, fun h => ?_, moyal_evolution_wignerMixed 1 1 one_pos one_ne_zero _
    (fun _ : Bool => (1 / 2 : ℝ))
    (fun b s => Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ))) • φb b)
    (fun b s => (-(Complex.I * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ)))) • φb b) t hDeriv hSchr x p⟩
  have h0 := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) h
  simp only [hφb, ite_true, Bool.false_eq_true, ite_false, smul_apply, hφ, smul_eq_mul] at h0
  norm_num at h0
  have hRe := congrArg Complex.re h0
  simp at hRe

end CoelestisTest.QuantumDynamics.WignerMixed
