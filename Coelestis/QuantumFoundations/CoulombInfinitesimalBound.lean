import QM.Schrodinger.Molecular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# QM-25 · Infinitesimal kinetic relative bound for Coulomb sums

The imported molecular Kato estimate fixes the relative-bound coefficient
at one half. The underlying Hardy estimate and a variable Young
inequality give every positive coefficient on the kinetic domain, with
explicit residual constant κ²/(4ε). This also supports transferring the
bound under graph-norm comparison, but no alternative kinetic closure is
constructed here.
-/
namespace Coelestis.QuantumFoundations

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap
open scoped SchwartzMap

/-- Every positive relative kinetic coefficient is admissible for the
same finite Coulomb potential sum. -/
theorem coulomb_infinitesimal_relative_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm d) (Q : SpaceDQuantumSystem d)
    (hQ : Q.potential = coulombSum T) {ε : ℝ} (hε : 0 < ε)
    (x : (kineticOperator (Q := Q)).domain) :
    ‖Q.potentialOperator ⟨x, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ x.2⟩‖ ≤
      ε * ‖kineticOperator (Q := Q) x‖ + Q.sumKappa T ^ 2 / (4 * ε) * ‖(x : Q.HS)‖ := by
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]
    exact x.2
  obtain ⟨f, hf⟩ := hx
  have ex : x = ⟨schwartzIncl volume f, Q.schwartzIncl_mem_kineticOperator_domain f⟩ := by
    ext1
    exact hf.symm
  subst ex
  rw [Q.potentialOperator_schwartz_sum T hQ f]
  set κ := Q.sumKappa T
  set u := ‖schwartzIncl volume f‖
  set v := ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖
  set r := (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re
  have hκ : 0 ≤ κ := Q.sumKappa_nonneg T
  have hr : r ≤ u * v := by
    have h := re_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)
    rwa [RCLike.re_to_complex] at h
  have hR : 0 ≤ r := Q.re_inner_kineticOperator_nonneg f
  have hYoung : κ * Real.sqrt r ≤ ε * v + κ ^ 2 / (4 * ε) * u := by
    rw [show κ * Real.sqrt r = Real.sqrt (κ ^ 2 * r) by
      rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ], Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc : 4 * (ε * v) * (κ ^ 2 / (4 * ε) * u) = κ ^ 2 * (u * v) := by
      field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg κ), hc,
      sq_nonneg (ε * v - (κ ^ 2 / (4 * ε) * u))]
  exact (Q.norm_coulombSum_le T f).trans hYoung

end Coelestis.QuantumFoundations
