import Coelestis.DefectsDiffusion.NernstEinstein
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nernst–Einstein relation for several ion species (DD-01 extension)

A dilute electrolyte or ionic conductor contains finitely many mobile species `i : ι`
(`ι` a `Fintype`, for instance `Fin k`). Species `i` has charge `q_i`, uniform number
concentration `n_i`, diffusion coefficient `D_i` and absolute mobility `B_i` (drift velocity per
unit force), all in the per-particle units of DD-01 (`Coelestis.DefectsDiffusion.NernstEinstein`):
Boltzmann constant `k > 0`, temperature `T > 0`. In a uniform field `E` (potential
`φ(x) = −E x`) each species carries the Nernst–Planck particle flux of DD-01,
`J_i = −D_i n_i' + B_i n_i q_i E`; for a uniform concentration the diffusion term vanishes
and the species contributes the current density `q_i J_i`.

**Result.** If every species satisfies its own Einstein relation `D_i = B_i k T`, the total
current density `Σ_i q_i J_i` equals `σ E` with

  `σ = Σ_i n_i q_i² D_i / (k T)`   (`totalCurrent_eq_conductivity_mul`),

the sum of the DD-01 single-species conductivities. **Molar form.** With molar concentrations
`c_i` (so `n_i = N_A c_i`), charge numbers `z_i` (so `q_i = z_i e`), Faraday constant
`F = N_A e` and gas constant `R = N_A k`, the same conductivity is

  `σ = (F² / (R T)) Σ_i z_i² D_i c_i`   (`multiSpeciesConductivity_eq_molar`,
  `totalCurrent_eq_molarConductivity_mul`),

and `σ ≥ 0` when every `D_i, c_i ≥ 0` (`molarConductivity_nonneg`).

Assumptions (all explicit hypotheses): independent, non-interacting (dilute) species, so that
the conductivity is additive; linear response; one spatial dimension; uniform concentrations
and field; constant `D_i`, `B_i`; the Einstein relation for each species separately (it can be
derived per species from zero flux of the Boltzmann profile by DD-01.1).

Proof sketch: per species, `particleFlux` with a constant profile and linear potential is
`B_i n_i q_i E`, so `q_i J_i = driftCurrent n_i q_i B_i E`, which DD-01.2
(`driftCurrent_eq_nernstEinstein`) turns into `σ_i E`; then `Finset.sum_mul`. The molar form is
term-by-term algebra after substituting `n_i = N_A c_i`, `q_i = z_i e`, `F = N_A e`,
`R = N_A k`.

Not covered: cross-coefficients and ion–ion correlations (Onsager `L_ij`, `i ≠ j`), the Haven
ratio, activity and concentration dependence of `D_i` (Kohlrausch, Debye–Hückel–Onsager),
electroneutrality constraints, transference numbers, non-uniform concentrations
(diffusion potentials), AC response.

Catalogue id: DD-25 (extension of DD-01). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

open Finset

/-- Total electric current density `Σ_i q_i J_i` of several species with uniform concentrations
`n_i` in the uniform field `E`, each carrying the Nernst–Planck particle flux `J_i` of DD-01
(evaluated at the point `x`). -/
noncomputable def totalNernstPlanckCurrent {ι : Type*} [Fintype ι] (n q D B : ι → ℝ)
    (E x : ℝ) : ℝ :=
  ∑ i, q i * particleFlux (D i) (B i) (q i) (fun _ => n i) (uniformFieldPotential E) x

/-- Multi-species Nernst–Einstein conductivity `Σ_i n_i q_i² D_i / (k T)`, the sum of the DD-01
single-species conductivities. -/
noncomputable def multiSpeciesConductivity {ι : Type*} [Fintype ι] (n q D : ι → ℝ)
    (k T : ℝ) : ℝ :=
  ∑ i, nernstEinsteinConductivity (n i) (q i) (D i) k T

/-- Molar form of the conductivity, `(F² / (R T)) Σ_i z_i² D_i c_i`, with charge numbers `z_i`
and molar concentrations `c_i`. -/
noncomputable def molarConductivity {ι : Type*} [Fintype ι] (F R T : ℝ) (z c D : ι → ℝ) : ℝ :=
  F ^ 2 / (R * T) * ∑ i, z i ^ 2 * D i * c i

/-- For a uniform concentration in a uniform field the Nernst–Planck particle flux reduces to
the drift term `B n q E`, and the charge flux `q J` is the DD-01 drift current. -/
theorem charge_mul_particleFlux_uniform (n q D B E x : ℝ) :
    q * particleFlux D B q (fun _ => n) (uniformFieldPotential E) x = driftCurrent n q B E := by
  have hφ : HasDerivAt (uniformFieldPotential E) (-E) x := by
    unfold uniformFieldPotential
    simpa using (hasDerivAt_id x).const_mul (-E)
  simp only [particleFlux, driftCurrent, hφ.deriv, deriv_const]
  ring

/-- Multi-species Nernst–Einstein relation: if each species obeys its own Einstein relation
`D_i = B_i k T`, the total Nernst–Planck current density of uniform concentrations in a uniform
field `E` is `σ E` with `σ = Σ_i n_i q_i² D_i / (k T)`. -/
theorem totalCurrent_eq_conductivity_mul {ι : Type*} [Fintype ι] {n q D B : ι → ℝ}
    {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (hEinstein : ∀ i, D i = B i * k * T) (E x : ℝ) :
    totalNernstPlanckCurrent n q D B E x = multiSpeciesConductivity n q D k T * E := by
  unfold totalNernstPlanckCurrent multiSpeciesConductivity
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charge_mul_particleFlux_uniform]
  exact driftCurrent_eq_nernstEinstein hk hT (hEinstein i)

/-- The per-particle conductivity equals the molar form `(F² / (R T)) Σ_i z_i² D_i c_i` when
`n_i = N_A c_i`, `q_i = z_i e`, `F = N_A e` and `R = N_A k`. -/
theorem multiSpeciesConductivity_eq_molar {ι : Type*} [Fintype ι] {n q D c z : ι → ℝ}
    {NA e k T F R : ℝ} (hNA : 0 < NA) (hk : 0 < k) (hT : 0 < T)
    (hConc : ∀ i, n i = NA * c i) (hCharge : ∀ i, q i = z i * e)
    (hFaraday : F = NA * e) (hGas : R = NA * k) :
    multiSpeciesConductivity n q D k T = molarConductivity F R T z c D := by
  unfold multiSpeciesConductivity molarConductivity nernstEinsteinConductivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  have hRT : NA * k * T ≠ 0 := (mul_pos (mul_pos hNA hk) hT).ne'
  rw [hConc i, hCharge i, hFaraday, hGas, div_mul_eq_mul_div, div_eq_div_iff hkT hRT]
  ring

/-- Molar multi-species Nernst–Einstein relation: under the per-species Einstein relations the
total Nernst–Planck current density is `σ E` with `σ = (F² / (R T)) Σ_i z_i² D_i c_i`. -/
theorem totalCurrent_eq_molarConductivity_mul {ι : Type*} [Fintype ι] {n q D B c z : ι → ℝ}
    {NA e k T F R : ℝ} (hNA : 0 < NA) (hk : 0 < k) (hT : 0 < T)
    (hEinstein : ∀ i, D i = B i * k * T) (hConc : ∀ i, n i = NA * c i)
    (hCharge : ∀ i, q i = z i * e) (hFaraday : F = NA * e) (hGas : R = NA * k) (E x : ℝ) :
    totalNernstPlanckCurrent n q D B E x = molarConductivity F R T z c D * E := by
  rw [totalCurrent_eq_conductivity_mul hk hT hEinstein E x,
    multiSpeciesConductivity_eq_molar hNA hk hT hConc hCharge hFaraday hGas]

/-- The molar conductivity is non-negative for non-negative diffusivities and concentrations
and positive `R T`. -/
theorem molarConductivity_nonneg {ι : Type*} [Fintype ι] {z c D : ι → ℝ} {F R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hD : ∀ i, 0 ≤ D i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ molarConductivity F R T z c D := by
  unfold molarConductivity
  have hpre : 0 ≤ F ^ 2 / (R * T) := div_nonneg (sq_nonneg F) (mul_pos hR hT).le
  have hsum : 0 ≤ ∑ i, z i ^ 2 * D i * c i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (sq_nonneg (z i)) (hD i)) (hc i)
  exact mul_nonneg hpre hsum

end Coelestis.DefectsDiffusion
