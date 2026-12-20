import Hilbert6.Spectral.ProjectionValuedMeasure
import Mathlib.Tactic

/-!
# QF-20 · Vacuum subtraction at zero joint momentum

For a joint momentum projection-valued measure whose projection at zero
momentum is the rank-one projection onto the normalized vacuum, subtracting
the vacuum amplitude leaves exactly the restriction of the original scalar
spectral measure to nonzero momenta. This allows nonzero null momenta and
does not supply the joint momentum measure or its mass-shell disintegration.
-/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Vacuum subtraction removes precisely the vacuum's joint momentum atom. -/
theorem kl_connected_momentum_measure
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ProjectionValuedMeasure X H) (origin : X)
    (hOrigin : MeasurableSet ({origin} : Set X)) (vacuum fieldVacuum : H)
    (hVac : ‖vacuum‖ = 1)
    (hProjection : ∀ v, P {origin} v = ⟪vacuum, v⟫_ℂ • vacuum) :
    P.assoc (fieldVacuum - ⟪vacuum, fieldVacuum⟫_ℂ • vacuum) =
      (P.assoc fieldVacuum).restrict ({origin} : Set X)ᶜ := by
  let connected := fieldVacuum - ⟪vacuum, fieldVacuum⟫_ℂ • vacuum
  have hConnected : ⟪vacuum, connected⟫_ℂ = 0 := by
    simp [connected, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hVac]
  have hAtom : P.assoc connected {origin} = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
    rw [P.assoc_apply _ hOrigin, hProjection connected, hConnected]
    simp
  have hEmpty (v : H) : P ∅ v = 0 := by
    have hSum := P.hasSum_apply (fun _ : ℕ => (∅ : Set X))
      (fun _ => MeasurableSet.empty) (by intro i j hij; simp) v
    exact (summable_const_iff (a := P ∅ v)).mp hSum.summable
  ext E hE
  let F := E \ {origin}
  have hF : MeasurableSet F := hE.diff hOrigin
  have hSplit : P.assoc connected E = P.assoc connected F := by
    have hNull : P.assoc connected (E ∩ {origin}) = 0 :=
      measure_mono_null Set.inter_subset_right hAtom
    rw [← measure_inter_add_sdiff E hOrigin, hNull, zero_add]
  rw [Measure.restrict_apply hE, ← Set.sdiff_eq]
  change P.assoc connected E = P.assoc fieldVacuum F
  rw [hSplit]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [P.assoc_apply _ hF, P.assoc_apply _ hF]
  have hVacProj : P {origin} vacuum = vacuum := by
    rw [hProjection]
    simp [inner_self_eq_norm_sq_to_K, hVac]
  have hFVac : P F vacuum = 0 := by
    rw [← hVacProj, show P F (P {origin} vacuum) = (P F * P {origin}) vacuum from rfl,
      ← P.apply_inter hF hOrigin]
    have hDisjoint : F ∩ {origin} = ∅ := by
      ext x
      simp [F]
    rw [hDisjoint]
    exact hEmpty vacuum
  have hAdj : (P F).adjoint = P F := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (P.isStarProjection_apply F).isSelfAdjoint
  have hCross : ⟪vacuum, P F fieldVacuum⟫_ℂ = 0 := by
    rw [← hAdj, ContinuousLinearMap.adjoint_inner_right, hFVac, inner_zero_left]
  simp [connected, map_sub, map_smul, hFVac, inner_sub_left, inner_smul_left, hCross]

end Coelestis.QuantumFieldTheory
