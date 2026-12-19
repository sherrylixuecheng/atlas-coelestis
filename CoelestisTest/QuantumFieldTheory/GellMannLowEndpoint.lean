import Coelestis.QuantumFieldTheory.GellMannLowEndpoint
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- For the one-level Hamiltonian (H_0=2), (V=1), integration of the
incoming exponential gives this overlap phase. -/
private noncomputable def oneLevelPhase (ε g : ℝ) : ℂ :=
  Complex.exp ((-Complex.I / (ε : ℂ)) * (g : ℂ))

/-- The oscillating raw phase satisfies the endpoint switching identity, whereas
the normalized state is identically one and has limiting energy three. -/
example :
    let H : ℂ →L[ℂ] ℂ := (3 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let reference := ContinuousLinearMap.id ℂ ℂ
    H 1 = reference (H 1) • (1 : ℂ) ∧ reference (H 1) = 3 := by
  dsimp
  let H : ℂ →L[ℂ] ℂ := (3 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let reference := ContinuousLinearMap.id ℂ ℂ
  let d (ε : ℝ) := oneLevelPhase ε 1 * (-Complex.I / (ε : ℂ))
  have hD (ε : ℝ) : HasDerivAt (oneLevelPhase ε) (d ε) 1 := by
    have hLinear : HasDerivAt (fun g : ℂ => (-Complex.I / (ε : ℂ)) * g)
        (-Complex.I / (ε : ℂ)) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (-Complex.I / (ε : ℂ))
    exact hLinear.cexp.comp_ofReal
  have hMain := gellMannLow_endpoint_eigenvector H reference 2 oneLevelPhase
    (fun _ _ => (1 : ℂ)) d (fun _ => 0) d 1 ?_ ?_ ?_
  · exact ⟨hMain.2.2, by simp⟩
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
    have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hε : ε ≠ 0)
    refine ⟨Complex.exp_ne_zero _, rfl, hD ε, hasDerivAt_const 1 1, ?_, ?_⟩
    · simpa [smul_eq_mul] using hD ε
    · simp only [d, H, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
  · exact tendsto_const_nhds
  · simp

end Coelestis.QuantumFieldTheory
