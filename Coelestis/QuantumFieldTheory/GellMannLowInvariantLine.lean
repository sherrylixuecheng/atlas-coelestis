import Mathlib

/-!
# QF-31 · Exact incoming evolution on an invariant eigenline

If both parts of the switched Hamiltonian preserve the free eigenline, the
incoming Schrödinger solution is an explicit phase on that line. In the
free-reference frame its limit in the infinite past is the free vector.
Dividing by the reference overlap cancels the phase for all times and all
positive switching rates. The endpoint is an eigenvector of the full
Hamiltonian. The model requires an invariant eigenline and does not address
adiabatic transitions between evolving eigenlines.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Integrated scalar interaction along the exponential incoming ramp. -/
noncomputable def gellMannLowIncomingPhase (ε : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * w * (↑(Real.exp (ε * t) / ε) : ℂ))

/-- Exact switched solution, incoming boundary condition, and overlap-normalized endpoint
on the common eigenline of the free and perturbing bounded Hamiltonians. -/
theorem gellMannLow_invariantLine_exact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    (H₀ W : V →L[ℂ] V) (reference : V →L[ℂ] ℂ) (v : V) (E₀ w : ℂ)
    (hFree : H₀ v = E₀ • v) (hW : W v = w • v) (hRef : reference v = 1)
    (ε : ℝ) (hε : 0 < ε) :
    let ψ (t : ℝ) := gellMannLowIncomingPhase ε w t • v
    Tendsto ψ atBot (𝓝 v) ∧
      (∀ t, ∃ d : V, HasDerivAt ψ d t ∧ Complex.I • d =
        H₀ (ψ t) + (↑(Real.exp (ε * t)) : ℂ) • W (ψ t) - E₀ • ψ t) ∧
      (∀ t, reference (ψ t) ≠ 0 ∧ (reference (ψ t))⁻¹ • ψ t = v) ∧
      (H₀ + W) v = (E₀ + w) • v := by
  dsimp only
  let a (t : ℝ) := gellMannLowIncomingPhase ε w t
  have hRamp : Tendsto (fun t : ℝ => Real.exp (ε * t) / ε) atBot (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => ε * t) atBot atBot :=
      (tendsto_const_mul_atBot_of_pos hε).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).div_const ε
  have hPhase : Tendsto a atBot (𝓝 1) := by
    have hCont : Continuous (fun x : ℝ => Complex.exp (-Complex.I * w * (x : ℂ))) :=
      by fun_prop
    simpa [a, gellMannLowIncomingPhase, Function.comp_def] using
      hCont.continuousAt.tendsto.comp hRamp
  refine ⟨by simpa using hPhase.smul_const v, ?_, ?_, ?_⟩
  · intro t
    let r : ℂ := (Real.exp (ε * t) : ℂ)
    have hr : HasDerivAt (fun s : ℝ => Real.exp (ε * s) / ε) (Real.exp (ε * t)) t := by
      convert (((hasDerivAt_id t).const_mul ε).exp).div_const ε using 1
      simp only [id_eq, mul_one]
      field_simp [hε.ne']
      <;> rfl
    have hrC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    have ha : HasDerivAt a (a t * (-Complex.I * w * r)) t := by
      simpa [a, gellMannLowIncomingPhase, r] using (hrC.const_mul (-Complex.I * w)).cexp
    refine ⟨(a t * (-Complex.I * w * r)) • v, ha.smul_const v, ?_⟩
    change Complex.I • ((a t * (-Complex.I * w * r)) • v) =
      H₀ (a t • v) + r • W (a t • v) - E₀ • (a t • v)
    simp only [map_smul, hFree, hW, smul_smul]
    have hFirst : Complex.I * (a t * (-Complex.I * w * r)) = r * (a t * w) := by
      calc _ = -(Complex.I ^ 2) * (r * (a t * w)) := by ring
           _ = _ := by simp
    rw [hFirst, mul_comm E₀ (a t)]
    abel
  · intro t
    change reference (a t • v) ≠ 0 ∧ (reference (a t • v))⁻¹ • (a t • v) = v
    have ha : a t ≠ 0 := Complex.exp_ne_zero _
    simp [map_smul, hRef, smul_eq_mul, smul_smul, ha]
  · simp [hFree, hW, add_smul]

theorem gellMannLowIncomingPhase_ne_zero (ε : ℝ) (w : ℂ) (t : ℝ) :
    gellMannLowIncomingPhase ε w t ≠ 0 := by
  unfold gellMannLowIncomingPhase
  exact Complex.exp_ne_zero _

end Coelestis.QuantumFieldTheory
