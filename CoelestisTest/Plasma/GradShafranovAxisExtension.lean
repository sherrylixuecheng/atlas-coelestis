import Coelestis.Plasma.GradShafranovAxisExtension

open Coelestis.Plasma

/-- For `ψ=R²` and `F(ψ)=3ψ`, the on-axis magnetic field and curl are
nonzero and axial. -/
example : gsAxisRegularField 0 (fun _ => 1) (fun _ => 3) ![0, 0, 2] = ![0, 0, 2] ∧
    partialCurl3 (gsAxisRegularField 0 (fun _ => 1) (fun _ => 3)) ![0, 0, 2] = ![0, 0, 6] := by
  have h := gradShafranov_axis_field_and_curl 0 (fun _ => 1) (fun _ => 3)
    contDiff_const contDiff_const ![0, 0, 2] (by simp) (by simp)
  norm_num at h
  exact h

/-- The same nonsingular toroidal profile gives a nonzero toroidal Cartesian
component at radius one. -/
example : gsAxisRegularField 0 (fun _ => 1) (fun _ => 3) ![1, 0, 2] 1 = 3 := by
  norm_num [gsAxisRegularField, gsSquaredCoords, fluxDerivZ]
