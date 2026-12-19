import Mathlib

/-!
# QF-31 · Endpoint switching identity from incoming Schrödinger evolution

Along the exponential ramp the instantaneous coupling is a valid time
coordinate. Reparametrizing a differentiable solution by positive coupling
gives the exact incoming Gell–Mann–Low differential identity. The state is
already in the frame with the free reference energy subtracted. At unit
coupling the identity supplies the switching equation used by the endpoint
eigenvector theorem. Existence and limiting behavior of the incoming state
are separate problems.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- A switched Schrödinger solution written in the instantaneous coupling
coordinate. The equation uses the same interaction and reference energy
throughout the incoming exponential ramp and its smooth extension. -/
theorem gellMannLow_switching_identity {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (H₀ W : V →L[ℂ] V) (E₀ : ℂ) (ε : ℝ) (hε : 0 < ε)
    (ψ dψ : ℝ → V) (g : ℝ) (hg : 0 < g)
    (hd : HasDerivAt ψ (dψ (Real.log g / ε)) (Real.log g / ε))
    (hSch : Complex.I • dψ (Real.log g / ε) =
      H₀ (ψ (Real.log g / ε)) +
        (↑(Real.exp (ε * (Real.log g / ε))) : ℂ) • W (ψ (Real.log g / ε)) -
        E₀ • ψ (Real.log g / ε)) :
    ∃ d : V, HasDerivAt (fun x : ℝ => ψ (Real.log x / ε)) d g ∧
      (Complex.I * (↑(g * ε) : ℂ)) • d =
        H₀ (ψ (Real.log g / ε)) + (g : ℂ) • W (ψ (Real.log g / ε)) -
          E₀ • ψ (Real.log g / ε) := by
  have hcoord : HasDerivAt (fun x : ℝ => Real.log x / ε) ((g * ε)⁻¹) g := by
    convert (Real.hasDerivAt_log hg.ne').div_const ε using 1
    field_simp [hg.ne', hε.ne']
  refine ⟨(g * ε)⁻¹ • dψ (Real.log g / ε), hd.scomp g hcoord, ?_⟩
  have hexp : Real.exp (ε * (Real.log g / ε)) = g := by
    rw [show ε * (Real.log g / ε) = Real.log g by field_simp [hε.ne'], Real.exp_log hg]
  rw [hexp] at hSch
  have hscalar (r : ℝ) (v : V) : r • v = (r : ℂ) • v :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r v
  rw [← hSch, hscalar, smul_smul, mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (mul_ne_zero hg.ne' hε.ne'), Complex.ofReal_one, mul_one]

end Coelestis.QuantumFieldTheory
