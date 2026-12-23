import Coelestis.MaterialsResponse.DriftDiffusionQuasiFermi

/-!
# Tests for the drift–diffusion quasi-Fermi current

1. **The hypotheses can hold together**: `q = μ = D = kT = N_c = 1` (Einstein relation holds),
   band edge `E_c(x) = x` in the uniform field `E = 1`, flat Fermi level `E_F = 0`; the
   equivalence gives zero current on `(0, 1)` although the density `e^{−x}` is nonuniform.
2. **Known answers**: `n(0) = N_c` when `E_F(0) = E_c(0)`; for `E_c = 0`, `E = 0`,
   `E_F(x) = x`, `μ = 2`, `N_c = 1`, the current at `x = 0` is `μ n(0) E_F' = 2`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Set

/-- Known answer: `n = N_c` where the Fermi level meets the band edge. -/
private theorem density_at_band_edge :
    quasiFermiElectronDensity 5 1 (fun _ => 0) (fun _ => 0) 0 = 5 := by
  simp [quasiFermiElectronDensity]

/-- Test 1: the current vanishes on `(0, 1)` for a flat Fermi level in a uniform field. -/
private theorem zero_current_witness :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      driftDiffusionElectronCurrent 1 1 1 (quasiFermiElectronDensity 1 1 (fun y => y)
        (fun _ => 0)) (fun _ => 1) x = 0 := by
  refine (driftDiffusion_current_zero_iff_flat (q := 1) (μ := 1) (D := 1) (kT := 1) (Nc := 1)
    one_ne_zero one_pos one_pos one_ne_zero (by norm_num)
    (fun x => by simpa using hasDerivAt_id' x) (fun _ => differentiableAt_const _)).mpr
    ⟨0, fun _ _ => rfl⟩

/-- Test 2: with `E_F(x) = x`, `E_c = 0`, `E = 0`, `μ = 2`, the current at `0` is `2`. -/
private theorem gradient_current_value :
    driftDiffusionElectronCurrent 1 2 2 (quasiFermiElectronDensity 1 1 (fun _ => 0)
      (fun y => y)) (fun _ => 0) 0 = 2 := by
  rw [driftDiffusion_eq_quasiFermi_gradient (EF' := 1) one_ne_zero one_pos (by norm_num)
    (by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id' 0)]
  simp [quasiFermiElectronDensity]

end Coelestis.MaterialsResponse.Test
