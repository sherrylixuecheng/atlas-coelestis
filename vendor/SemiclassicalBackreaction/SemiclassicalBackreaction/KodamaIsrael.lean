/-
  SemiclassicalBackreaction/KodamaIsrael.lean

  Zero-dependency Lean 4.35.0 formalization of Section 2 (Exact Covariant 4D Kodama-Israel
  Master System):
  1. `israel_mass_jump_identity`: From `R * (beta_m - beta_p) = m` and
     `R * (beta_m^2 - beta_p^2) = 2 * (M_p - M_m)`, proves `2 * (M_p - M_m) = m * (beta_m + beta_p)`
     and `2 * R * (2 * M_p - m * beta_p) = 2 * R * (M_p + M_m) + m^2`.
  2. `kodama_israel_acceleration_identity`: Division-free equivalence between the two-sided
     Israel angular equation `K_m - K_p = -m / R^2` (with `beta_pm * K_pm = du + M_pm / R^2 + P_pm`,
     where `P_pm = 4 * pi * R * p_r^pm`) and the exact covariant radial acceleration law
     `m * (4 * R^3 * du + 2 * R * (M_p + M_m) + m^2 + 4 * R^3 * P_p) + 4 * R^4 * beta_p * (P_p - P_m) = 0`.
  3. `kodama_normal_acceleration_jump`: Proves the exact normal-acceleration formulas
     `2 * R^2 * m * a_p = m^2 - 2 * R^3 * (P_p - P_m)` and
     `2 * R^2 * m * a_m = -m^2 - 2 * R^3 * (P_p - P_m)`.
  4. `double_null_flux_anomaly_cancellation`: Proves that in double-null projections, the
     conformal trace-anomaly component `T_uv` cancels identically from the outward comoving
     energy flux `q_out`.
  5. `transparent_contact_cancellation`: Proves that when normal pressure is continuous across a
     transparent dust shell (`P_p = P_m`), the `1 / sigma` contact force vanishes identically while
     Einstein's active radial pressure term `-4 * pi * R * p_r^+` survives independent of `m`.
-/

namespace SemiclassicalBackreaction

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-- Exact algebraic relation between the Misner-Sharp mass jump `M_p - M_m`, shell rest mass `m`,
    and radial boost factors `beta_m, beta_p`. -/
theorem israel_mass_jump_identity
    {R_ty : Type} [CommRing R_ty]
    (R m M_p M_m beta_m beta_p : R_ty)
    (hm : R * (beta_m - beta_p) = m)
    (hf : R * (beta_m * beta_m - beta_p * beta_p) = 2 * (M_p - M_m)) :
    2 * (M_p - M_m) = m * (beta_m + beta_p) ∧
      2 * R * (2 * M_p - m * beta_p) = 2 * R * (M_p + M_m) + m * m := by
  refine ⟨by grind, by grind⟩

/-- Division-free equivalence of the 4D Kodama-Israel angular junction equation `K_m - K_p = -m / R^2`
    and the covariant radial acceleration master equation (Theorem 1).
    Here `P_p = 4 * pi * R * p_r^+` and `P_m = 4 * pi * R * p_r^-`. -/
theorem kodama_israel_acceleration_identity
    {R_ty : Type} [CommRing R_ty]
    (R m M_p M_m beta_m beta_p du P_p P_m : R_ty)
    (hm : R * (beta_m - beta_p) = m)
    (hf : R * (beta_m * beta_m - beta_p * beta_p) = 2 * (M_p - M_m)) :
    4 * R * R * ((R * R * du + M_m + R * R * P_m) * beta_p -
      (R * R * du + M_p + R * R * P_p) * beta_m + m * beta_m * beta_p) =
      -(m * (4 * R * R * R * du + 2 * R * (M_p + M_m) + m * m + 4 * R * R * R * P_p) +
        4 * R * R * R * R * beta_p * (P_p - P_m)) := by
  grind

/-- Exact normal-extrinsic-curvature jump identity on a pressureless (`p = 0`) shell:
    `a_p = m / (2 R^2) - (p_r^+ - p_r^-) / sigma` and `a_m = -m / (2 R^2) - (p_r^+ - p_r^-) / sigma`,
    expressed division-free with `P_pm = 4 * pi * R * p_r^pm` so `(p_r^+ - p_r^-) / sigma = R * (P_p - P_m) / m`. -/
theorem kodama_normal_acceleration_jump
    {R_ty : Type} [CommRing R_ty]
    (R m M_p M_m beta_m beta_p a_p a_m P_p P_m : R_ty)
    (hm : R * (beta_m - beta_p) = m)
    (hf : R * (beta_m * beta_m - beta_p * beta_p) = 2 * (M_p - M_m))
    (h_israel_diff : R * R * (a_m - a_p) = -m)
    (h_kodama_diff : R * R * (beta_m * a_m - beta_p * a_p) = (M_m - M_p) + R * R * (P_m - P_p)) :
    2 * R * R * m * a_p = m * m - 2 * R * R * R * (P_p - P_m) ∧
      2 * R * R * m * a_m = -(m * m) - 2 * R * R * R * (P_p - P_m) := by
  refine ⟨by grind, by grind⟩

/-- Exact cancellation of the conformal trace-anomaly component `T_uv` in the double-null outward
    comoving energy flux `q_out`: in `u_u * n_v + u_v * n_u`, since `u_u = b_minus / f`,
    `n_u = -b_minus / f`, and `u_v = n_v`, the cross term vanishes identically. -/
theorem double_null_flux_anomaly_cancellation
    {R_ty : Type} [CommRing R_ty]
    (T_uu T_uv T_vv u_u u_v : R_ty) :
    -(T_uu * u_u * (-u_u) + T_uv * (u_u * u_v + u_v * (-u_u)) + T_vv * u_v * u_v) =
      T_uu * u_u * u_u - T_vv * u_v * u_v := by
  grind

/-- On a transparent dust shell (`P_p = P_m`), the `1 / sigma` normal-pressure jump vanishes
    identically while Einstein's active gravitational radial pressure `4 * R^3 * P_p` remains intact. -/
theorem transparent_contact_cancellation
    {R_ty : Type} [CommRing R_ty]
    (R m M_p M_m beta_p du P_p P_m : R_ty)
    (htrans : P_p = P_m) :
    m * (4 * R * R * R * du + 2 * R * (M_p + M_m) + m * m + 4 * R * R * R * P_p) +
      4 * R * R * R * R * beta_p * (P_p - P_m) =
      m * (4 * R * R * R * du + 2 * R * (M_p + M_m) + m * m + 4 * R * R * R * P_p) := by
  grind

end SemiclassicalBackreaction
