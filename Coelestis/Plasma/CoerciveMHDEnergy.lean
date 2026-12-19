import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# PL-10 · Coercive energy stability of a linear MHD displacement model

In a mass-normalized real inner-product space, let the displacement satisfy
q′ = v, v′ = −Aq for a symmetric bounded force stiffness A. The perturbation
energy is the sum of the squared velocity norm and the stiffness quadratic
form, up to the common factor one half. Symmetry gives energy conservation.
A positive coercivity constant then bounds both displacement and velocity
from the initial energy. This abstract estimate is conditional on the
reduced equation, and does not derive the equilibrium force operator or
handle unbounded domains, marginal stability or the general converse.
-/

namespace Coelestis.Plasma

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Twice the total perturbation energy in mass-normalized variables. -/
noncomputable def mhdPerturbationEnergy (A : H →L[ℝ] H) (q v : H) : ℝ :=
  ⟪v, v⟫_ℝ + ⟪q, A q⟫_ℝ

/-- Symmetry of stiffness implies conservation of the linearized energy. -/
theorem mhd_perturbation_energy_conserved (A : H →L[ℝ] H)
    (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (q v : ℝ → H)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (-A (q t)) t)
    (s t : ℝ) : mhdPerturbationEnergy A (q t) (v t) =
      mhdPerturbationEnergy A (q s) (v s) := by
  have hE (t : ℝ) :
      HasDerivAt (fun t => mhdPerturbationEnergy A (q t) (v t)) 0 t := by
    have hAq : HasDerivAt (fun t => A (q t)) (A (v t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hq t)
    have hzero : (⟪v t, -A (q t)⟫_ℝ + ⟪-A (q t), v t⟫_ℝ) +
        (⟪q t, A (v t)⟫_ℝ + ⟪v t, A (q t)⟫_ℝ) = 0 := by
      simp only [inner_neg_left, inner_neg_right]
      rw [hSym (q t) (v t)]
      ring
    rw [← hzero]
    exact ((hv t).inner ℝ (hv t)).add ((hq t).inner ℝ hAq)
  exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t s

/-- Coercivity confines every classical trajectory in a fixed displacement and
velocity energy region determined by its initial data. -/
theorem mhd_coercive_perturbation_bound (A : H →L[ℝ] H)
    (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    {m : ℝ} (hm : 0 < m) (hCoerc : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ)
    (q v : ℝ → H) (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-A (q t)) t) (s t : ℝ) :
    ‖q t‖ ^ 2 ≤ mhdPerturbationEnergy A (q s) (v s) / m ∧
      ‖v t‖ ^ 2 ≤ mhdPerturbationEnergy A (q s) (v s) := by
  rw [← mhd_perturbation_energy_conserved A hSym q v hq hv s t]
  rw [mhdPerturbationEnergy, real_inner_self_eq_norm_sq, le_div_iff₀ hm]
  have hpotential : 0 ≤ ⟪q t, A (q t)⟫_ℝ :=
    (mul_nonneg hm.le (sq_nonneg _)).trans (hCoerc _)
  constructor
  · rw [mul_comm]
    exact (hCoerc _).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact le_add_of_nonneg_right hpotential

end Coelestis.Plasma
