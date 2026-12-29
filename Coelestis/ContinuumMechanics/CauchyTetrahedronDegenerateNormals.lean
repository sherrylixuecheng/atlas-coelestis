import Coelestis.ContinuumMechanics.CauchyTetrahedronLimitAssembly
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FL-04 · Continuous extension to degenerate tetrahedral normals

The inclined-face tetrahedron gives a local force identity for unit normals with
all coordinate components nonzero. For traction continuous on the unit sphere,
normalized perturbations of any unit normal yield the force identity at normals
with vanishing components. Coordinate action and reaction make the weighted
coordinate tractions linear in the normal components, so they converge as well.
The full force identity and the zero local couple then give a unique symmetric
Cauchy stress. The force identity for nondegenerate tetrahedra, coordinate action
and reaction, and the local couple identity are premises.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.ContinuumMechanics

/-- A continuous traction satisfying local force balance for nondegenerate
tetrahedra admits a unique symmetric stress when the coordinate tractions
obey action and reaction and have zero local couple. -/
theorem cauchy_stress_of_nondegenerate_tetrahedral_balance (T : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hContinuous : ContinuousOn T {n | (∑ i, n i ^ 2) = 1})
    (hOpposite : ∀ i, T (-cauchyAxis i) = -T (cauchyAxis i))
    (hForce : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      T n + ∑ i, |n i| • T (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) = 0)
    (hTorque : cauchyTractionCouple T = 0) :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = T n := by
  have hFace (n : Fin 3 → ℝ) (i : Fin 3) :
      |n i| • T (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) =
        -(n i) • T (cauchyAxis i) := by
    by_cases hi : 0 ≤ n i
    · simp [hi, hOpposite, abs_of_nonneg, neg_smul]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  simp_rw [hFace] at hForce
  refine cauchy_stress_of_tetrahedral_balance T hOpposite (fun n hn => ?_) hTorque
  simp_rw [hFace]
  -- Normalize a small common offset; only finitely many offsets can hit a coordinate plane.
  let radius (t : ℝ) : ℝ := Real.sqrt (∑ i : Fin 3, (n i + t) ^ 2)
  let path (t : ℝ) : Fin 3 → ℝ := fun i => (n i + t) / radius t
  have hRadius : Continuous radius := by
    unfold radius
    exact (continuous_finsetSum _ fun _ _ => by fun_prop).sqrt
  have hRadius0 : radius 0 = 1 := by simp [radius, hn]
  have hPath0 : path 0 = n := by ext i; simp [path, hRadius0]
  have hPath : ContinuousAt path 0 := by
    refine continuousAt_pi.2 fun i => ?_
    have hNe : radius 0 ≠ 0 := by rw [hRadius0]; exact one_ne_zero
    exact (continuousAt_const.add continuousAt_id).div hRadius.continuousAt hNe
  have hRadiusNe : ∀ᶠ t in 𝓝[≠] (0 : ℝ), radius t ≠ 0 :=
    (((hRadius.continuousAt.ne_iff_eventually_ne continuousAt_const).1
      (by simp [hRadius0])).filter_mono nhdsWithin_le_nhds)
  have hUnit : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∑ i, path t i ^ 2) = 1 := by
    filter_upwards [hRadiusNe] with t ht
    simp_rw [path, div_pow]
    have hSq : radius t ^ 2 = ∑ i, (n i + t) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (n i + t))
    rw [← Finset.sum_div, ← hSq, div_self (pow_ne_zero _ ht)]
  have hNumerator : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, n i + t ≠ 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : n i = 0
    · simpa [hi] using (eventually_mem_nhdsWithin :
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)
    · filter_upwards [eventually_ne_nhdsWithin (a := (0 : ℝ)) (b := -n i) (by simp [hi])]
        with t ht
      exact fun he => ht (by linarith)
  have hPathLimit : Tendsto path (𝓝[≠] (0 : ℝ)) (𝓝 n) := by
    simpa only [hPath0] using hPath.tendsto.mono_left nhdsWithin_le_nhds
  have hTraction : Tendsto (fun t => T (path t)) (𝓝[≠] (0 : ℝ)) (𝓝 (T n)) := by
    have hT : Tendsto T (𝓝[{v | (∑ i, v i ^ 2) = 1}] n) (𝓝 (T n)) := hContinuous n hn
    exact hT.comp (tendsto_nhdsWithin_iff.mpr ⟨hPathLimit, hUnit⟩)
  let axisForce (v : Fin 3 → ℝ) := ∑ i, -(v i) • T (cauchyAxis i)
  have hAxis : Continuous axisForce := by
    unfold axisForce
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).neg.smul continuous_const
  have hForceLimit : Tendsto (fun t => T (path t) + axisForce (path t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (T n + axisForce n)) :=
    hTraction.add (hAxis.continuousAt.tendsto.comp hPathLimit)
  have hZero : (fun t => T (path t) + axisForce (path t)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hUnit, hNumerator, hRadiusNe] with t htu htn htr
    exact hForce (path t) htu (fun i => div_ne_zero (htn i) htr)
  exact tendsto_nhds_unique hForceLimit (tendsto_const_nhds.congr' hZero.symm)

end Coelestis.ContinuumMechanics
