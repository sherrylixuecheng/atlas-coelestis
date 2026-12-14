import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# MK-06 · Grain-boundary mobility from rate theory (statement)

**Theory.** Atoms cross a grain boundary by thermally activated jumps (Turnbull 1951). Each jump
over a barrier of height `Q` happens at the transition-state rate `ν e^{−Q/k_B T}` (RT-05). A
driving pressure `P` on the boundary lowers the barrier for a forward jump, which moves a volume
`Ω`, by `PΩ/2` and raises the barrier for a backward jump by the same amount. Each net jump
advances the boundary by `λ`, so the net velocity is

`v(P) = λν [e^{−(Q − PΩ/2)/k_B T} − e^{−(Q + PΩ/2)/k_B T}] = 2λν e^{−Q/k_B T} sinh(PΩ / 2k_B T)`.

For small pressure `v ≈ M P` with the mobility `M = λνΩ e^{−Q/k_B T} / (k_B T)`.

**Setting.** Real numbers: jump distance `δ` (the `λ` above, renamed because `λ` is Lean syntax),
attempt frequency `ν`, activation energy `Q`, atomic volume `Ω`, Boltzmann constant `kB`,
temperature `T`, pressure `P`. The symmetric splitting of the work `PΩ` between the two barriers
is built into `netVelocity`; it is the model, not a derived fact. Positivity of `δ`, `ν`, `Ω`,
`kB` and `T` is an explicit hypothesis wherever it is used.

**Proved here.** The `sinh` form; `v(0) = 0`; `v` strictly increasing in `P`; `M > 0`;
`HasDerivAt v M 0` (the linear law `v ≈ MP` as a derivative at zero pressure); and `v(P) ≥ MP`
for `P ≥ 0` (from `sinh x ≥ x`), so the linear law underestimates the velocity.

**Not covered.** Derivation of the jump rate itself (RT-05), the value of the barrier-splitting
factor `1/2`, solute drag, anisotropic or structure-dependent `Q`, curvature as the source of `P`
(MK-09), and any statistical treatment of many boundary sites.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Microstructure/BoundaryMobility.lean` under the same names.
-/

namespace Coelestis.Microstructure

/-- Net boundary velocity from forward and backward thermally activated jumps under pressure `P`:
`δν [e^{−(Q − PΩ/2)/kB T} − e^{−(Q + PΩ/2)/kB T}]`. -/
noncomputable def netVelocity (δ ν Q Ω kB T P : ℝ) : ℝ :=
  δ * ν * (Real.exp (-(Q - P * Ω / 2) / (kB * T)) - Real.exp (-(Q + P * Ω / 2) / (kB * T)))

/-- Rate-theory boundary mobility `M = δνΩ e^{−Q/kB T} / (kB T)`. -/
noncomputable def rateMobility (δ ν Q Ω kB T : ℝ) : ℝ :=
  δ * ν * Ω * Real.exp (-Q / (kB * T)) / (kB * T)

/-- The net velocity in `sinh` form: `v(P) = 2δν e^{−Q/kB T} sinh(PΩ / 2kB T)`. -/
theorem netVelocity_eq_sinh (δ ν Q Ω kB T P : ℝ) :
    netVelocity δ ν Q Ω kB T P =
      2 * δ * ν * Real.exp (-Q / (kB * T)) * Real.sinh (P * Ω / (2 * (kB * T))) := by
  sorry

/-- No driving pressure, no net motion: `v(0) = 0`. -/
theorem netVelocity_zero (δ ν Q Ω kB T : ℝ) : netVelocity δ ν Q Ω kB T 0 = 0 := by
  sorry

/-- The net velocity is strictly increasing in the driving pressure. -/
theorem netVelocity_strictMono (δ ν Q Ω kB T : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (hΩ : 0 < Ω)
    (hkB : 0 < kB) (hT : 0 < T) :
    StrictMono (netVelocity δ ν Q Ω kB T) := by
  sorry

/-- The rate-theory mobility is positive. -/
theorem rateMobility_pos (δ ν Q Ω kB T : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (hΩ : 0 < Ω)
    (hkB : 0 < kB) (hT : 0 < T) :
    0 < rateMobility δ ν Q Ω kB T := by
  sorry

/-- **Turnbull mobility.** At zero pressure the net velocity has derivative `M`, so `v ≈ M P`
for small `P`. -/
theorem netVelocity_hasDerivAt_zero (δ ν Q Ω kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (netVelocity δ ν Q Ω kB T) (rateMobility δ ν Q Ω kB T) 0 := by
  sorry

/-- For nonnegative pressure the linear law is a lower bound: `M P ≤ v(P)`. -/
theorem rateMobility_mul_le_netVelocity (δ ν Q Ω kB T P : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (hΩ : 0 < Ω) (hkB : 0 < kB) (hT : 0 < T) (hP : 0 ≤ P) :
    rateMobility δ ν Q Ω kB T * P ≤ netVelocity δ ν Q Ω kB T P := by
  sorry

end Coelestis.Microstructure
