import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Compressible barotropic Bernoulli along a streamline (FL-01)

Theory: for steady inviscid flow of a barotropic fluid with a conservative body force, the
quantity `v²/2 + h(ρ) + Φ` is constant along a streamline, where the specific enthalpy `h`
satisfies `h'(ρ) = P'(ρ)/ρ` for the equation of state `p = P(ρ)`. Two closed forms are
derived: isothermal `P = c² ρ` with `h = c² log ρ`, and polytropic `P = K ρ^γ` (`γ ≠ 1`) with
`h = K γ/(γ − 1) ρ^(γ − 1)`.

Setting and assumptions (all explicit hypotheses): a one-dimensional reduction along a
streamline with arclength-type parameter `s ∈ ℝ`; speed `v`, pressure `p`, density `ρ > 0`
and potential `Φ` are differentiable functions of `s` with derivatives `dv`, `dp`, `dρ`, `dΦ`;
the steady Euler equation projected on the streamline is `v v' = −p'/ρ − Φ'`; barotropy
`p(s) = P(ρ(s))` with `P` differentiable on `ρ > 0` (derivative `dP`); and an enthalpy `h`
with `h' = dP/ρ` on `ρ > 0`.

Version: streamline-reduced, all fields defined on the whole parameter line.

Not covered: the reduction of the three-dimensional Euler equations to the streamline
(see FL-01 and FL-35); existence of an enthalpy primitive for a general equation of state;
unsteady flow, shocks, and streamlines defined only on a subinterval.

Catalogue parent: FL-01 (Atlas extension FL-35 treats the domain version with `h` as a
function of pressure). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Barotropic Bernoulli theorem along a streamline, with enthalpy `h' = P'/ρ`. -/
theorem compressible_bernoulli_streamline (P h dP : ℝ → ℝ) (v p ρ Φ dv dp dρ dΦ : ℝ → ℝ)
    (hρPos : ∀ s, 0 < ρ s)
    (hP : ∀ x, 0 < x → HasDerivAt P (dP x) x)
    (hEnthalpy : ∀ x, 0 < x → HasDerivAt h (dP x / x) x)
    (hv : ∀ s, HasDerivAt v (dv s) s)
    (hp : ∀ s, HasDerivAt p (dp s) s)
    (hρ : ∀ s, HasDerivAt ρ (dρ s) s)
    (hΦ : ∀ s, HasDerivAt Φ (dΦ s) s)
    (hBarotropic : ∀ s, p s = P (ρ s))
    (hEuler : ∀ s, v s * dv s = -dp s / ρ s - dΦ s) (a b : ℝ) :
    v a ^ 2 / 2 + h (ρ a) + Φ a = v b ^ 2 / 2 + h (ρ b) + Φ b := by
  have hdp : ∀ s, dp s = dP (ρ s) * dρ s := by
    intro s
    have h1 := (hP (ρ s) (hρPos s)).comp s (hρ s)
    have h2 : P ∘ ρ = p := funext fun t => (hBarotropic t).symm
    rw [h2] at h1
    exact (hp s).unique h1
  have hB : ∀ s, HasDerivAt (fun t => v t ^ 2 / 2 + h (ρ t) + Φ t) 0 s := by
    intro s
    have hK := ((hv s).fun_pow 2).div_const 2
    have hH : HasDerivAt (fun t => h (ρ t)) (dP (ρ s) / ρ s * dρ s) s :=
      (hEnthalpy (ρ s) (hρPos s)).comp s (hρ s)
    refine ((hK.add hH).add (hΦ s)).congr_deriv ?_
    have hsq : ((2 : ℕ) : ℝ) * v s ^ (2 - 1) = 2 * v s := by norm_num
    linear_combination (dv s / 2) * hsq + hEuler s - (ρ s)⁻¹ * hdp s
  exact is_const_of_deriv_eq_zero (fun s => (hB s).differentiableAt) (fun s => (hB s).deriv) a b

/-- Isothermal enthalpy: `h(ρ) = c² log ρ` has derivative `c²/ρ = P'(ρ)/ρ` for `P = c² ρ`. -/
theorem isothermal_enthalpy_hasDerivAt (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => c ^ 2 * Real.log y) (c ^ 2 / x) x := by
  exact ((Real.hasDerivAt_log hx.ne').const_mul (c ^ 2)).congr_deriv (div_eq_mul_inv _ _).symm

/-- Isothermal Bernoulli: `v²/2 + c² log ρ + Φ` is constant along a streamline when
`p = c² ρ`. -/
theorem isothermal_bernoulli_streamline (c : ℝ) (v p ρ Φ dv dp dρ dΦ : ℝ → ℝ)
    (hρPos : ∀ s, 0 < ρ s)
    (hv : ∀ s, HasDerivAt v (dv s) s)
    (hp : ∀ s, HasDerivAt p (dp s) s)
    (hρ : ∀ s, HasDerivAt ρ (dρ s) s)
    (hΦ : ∀ s, HasDerivAt Φ (dΦ s) s)
    (hIsothermal : ∀ s, p s = c ^ 2 * ρ s)
    (hEuler : ∀ s, v s * dv s = -dp s / ρ s - dΦ s) (a b : ℝ) :
    v a ^ 2 / 2 + c ^ 2 * Real.log (ρ a) + Φ a =
      v b ^ 2 / 2 + c ^ 2 * Real.log (ρ b) + Φ b := by
  exact compressible_bernoulli_streamline (fun x => c ^ 2 * x) (fun x => c ^ 2 * Real.log x)
    (fun _ => c ^ 2) v p ρ Φ dv dp dρ dΦ hρPos
    (fun x _ => ((hasDerivAt_id' x).const_mul (c ^ 2)).congr_deriv (mul_one _))
    (fun x hx => isothermal_enthalpy_hasDerivAt c x hx) hv hp hρ hΦ hIsothermal hEuler a b

/-- Polytropic pressure `P = K ρ^γ` has derivative `K γ ρ^(γ − 1)` for `ρ > 0`. -/
theorem polytropic_pressure_hasDerivAt (K γ x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => K * y ^ γ) (K * (γ * x ^ (γ - 1))) x := by
  exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul K

/-- Polytropic enthalpy: `h(ρ) = K γ/(γ − 1) ρ^(γ − 1)` satisfies `h' = P'(ρ)/ρ` for
`P = K ρ^γ`, `γ ≠ 1`, `ρ > 0`. -/
theorem polytropic_enthalpy_hasDerivAt (K γ x : ℝ) (hγ : γ ≠ 1) (hx : 0 < x) :
    HasDerivAt (fun y => K * γ / (γ - 1) * y ^ (γ - 1)) (K * (γ * x ^ (γ - 1)) / x) x := by
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hx0 : x ≠ 0 := hx.ne'
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx0)).const_mul (K * γ / (γ - 1))).congr_deriv ?_
  rw [Real.rpow_sub_one hx0 (γ - 1)]
  linear_combination (x ^ (γ - 1) / x) * div_mul_cancel₀ (K * γ) hγ'

/-- Polytropic Bernoulli: `v²/2 + K γ/(γ − 1) ρ^(γ − 1) + Φ` is constant along a streamline
when `p = K ρ^γ` with `γ ≠ 1`. -/
theorem polytropic_bernoulli_streamline (K γ : ℝ) (hγ : γ ≠ 1) (v p ρ Φ dv dp dρ dΦ : ℝ → ℝ)
    (hρPos : ∀ s, 0 < ρ s)
    (hv : ∀ s, HasDerivAt v (dv s) s)
    (hp : ∀ s, HasDerivAt p (dp s) s)
    (hρ : ∀ s, HasDerivAt ρ (dρ s) s)
    (hΦ : ∀ s, HasDerivAt Φ (dΦ s) s)
    (hPolytropic : ∀ s, p s = K * ρ s ^ γ)
    (hEuler : ∀ s, v s * dv s = -dp s / ρ s - dΦ s) (a b : ℝ) :
    v a ^ 2 / 2 + K * γ / (γ - 1) * ρ a ^ (γ - 1) + Φ a =
      v b ^ 2 / 2 + K * γ / (γ - 1) * ρ b ^ (γ - 1) + Φ b := by
  exact compressible_bernoulli_streamline (fun x => K * x ^ γ)
    (fun x => K * γ / (γ - 1) * x ^ (γ - 1)) (fun x => K * (γ * x ^ (γ - 1)))
    v p ρ Φ dv dp dρ dΦ hρPos (fun x hx => polytropic_pressure_hasDerivAt K γ x hx)
    (fun x hx => polytropic_enthalpy_hasDerivAt K γ x hγ hx) hv hp hρ hΦ hPolytropic hEuler a b

end Coelestis.ContinuumMechanics
