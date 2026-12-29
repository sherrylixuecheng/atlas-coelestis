import Coelestis.Intermolecular.HamakerPlates
import Coelestis.Electrochemistry.PlanarPBProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# PS-09 · DLVO theory of colloid stability: plate–plate interaction potential (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/DLVO.lean`, under the same names;
see that file for the theory, the setting and what is not covered.

Proof sketch:
1. `V'(D) = A/(6πD³) − κZ e^{−κD}` by the chain rule (`D ≠ 0`).
2. Near `D = 0⁺` the van der Waals term `−A/(12π) · (D²)⁻¹` tends to `−∞` while `Z e^{−κD}` stays
   bounded (it tends to `Z`).
3. `D² V(D) = Z D² e^{−κD} − A/(12π)` and `(κD)² e^{−κD} → 0`, so `D² V(D) → −A/(12π) < 0`:
   `V` is eventually negative. Both terms of `V` tend to `0`, so `V → 0`.
4. `V = 0` gives `Z e^{−κD} = A/(12πD²)`; substituting into `V' = 0` gives
   `A/(6πD³) = κA/(12πD²)`, i.e. `κD = 2`; then `Z = A κ² e²/(48π)`. Conversely these values
   make both vanish.
5. At `D = 2/κ`, `V = e^{−2}(Z − Z_c)`, positive when `Z > Z_c`. For every `D > 0`,
   `x e^{−x} ≤ e^{−1}` (from `x ≤ e^{x−1}`) with `x = κD/2` gives `D² e^{−κD} ≤ 4/(κ²e²)`, hence
   `Z D² e^{−κD} ≤ (Z/Z_c) · A/(12π)`; this is `< A/(12π)` when `Z < Z_c` and `≤` when `Z = Z_c`.

6. (PS-09.10–PS-09.13) The two log terms of the EC-24 profile differ from `±q` by at most
   `q²/(1 − |q|)` (`abs_log_sub_add_sum_range_le`), giving the far-field bound and amplitude; the
   weak-overlap integral is `∫_D^∞ 64 nkT g² e^{−κs} ds` (`integral_exp_mul_Ioi`); the composition
   rewrites with IM-15's `halfSpaceEnergyPerArea_eq`.

Catalogue id PS-09 (propositions PS-09.1–PS-09.13).
-/

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- The DLVO plate–plate interaction energy per unit area at separation `D`:
`V(D) = −A/(12πD²) + Z e^{−κD}` (Hamaker constant `A`, double-layer prefactor `Z`, inverse Debye
length `κ`). -/
noncomputable def dlvoPotential (A Z κ D : ℝ) : ℝ :=
  -A / (12 * π * D ^ 2) + Z * exp (-(κ * D))

/-- The critical double-layer prefactor `Z_c = A κ² e² / (48π)` at which the barrier height is
exactly zero (critical coagulation). -/
noncomputable def dlvoCriticalZ (A κ : ℝ) : ℝ :=
  A * κ ^ 2 * exp 2 / (48 * π)

/-- PS-09.1: the derivative `V'(D) = A/(6πD³) − κ Z e^{−κD}` for `D ≠ 0`. -/
theorem dlvoPotential_hasDerivAt (A Z κ : ℝ) {D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (dlvoPotential A Z κ) (A / (6 * π * D ^ 3) - κ * Z * exp (-(κ * D))) D := by
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  have h1 : HasDerivAt (fun D : ℝ => -A / (12 * π * D ^ 2)) (A / (6 * π * D ^ 3)) D := by
    have hq : HasDerivAt (fun D : ℝ => 12 * π * D ^ 2) (12 * π * (2 * D)) D := by
      have := (hasDerivAt_pow 2 D).const_mul (12 * π)
      simpa using this
    have hne : 12 * π * D ^ 2 ≠ 0 := by positivity
    have := (hasDerivAt_const D (-A)).div hq hne
    refine this.congr_deriv ?_
    field_simp
    ring
  have h2 : HasDerivAt (fun D : ℝ => Z * exp (-(κ * D))) (Z * (exp (-(κ * D)) * (-(κ * 1)))) D :=
    ((((hasDerivAt_id' D).const_mul κ).neg).exp).const_mul Z
  refine (h1.add h2).congr_deriv ?_
  ring

/-- PS-09.2: `V(D) → −∞` as `D → 0⁺` (van der Waals attraction dominates at contact). -/
theorem dlvoPotential_tendsto_atBot_zero {A : ℝ} (Z κ : ℝ) (hA : 0 < A) :
    Tendsto (dlvoPotential A Z κ) (𝓝[>] 0) atBot := by
  have hc : 0 < A / (12 * π) := by positivity
  have hsq : Tendsto (fun D : ℝ => D ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun D : ℝ => D ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with D hD
      exact pow_pos (show (0:ℝ) < D from hD) 2
  have hinv : Tendsto (fun D : ℝ => (D ^ 2)⁻¹) (𝓝[>] 0) atTop := hsq.inv_tendsto_nhdsGT_zero
  have h1 : Tendsto (fun D : ℝ => -(A / (12 * π)) * (D ^ 2)⁻¹) (𝓝[>] 0) atBot :=
    hinv.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun D : ℝ => Z * exp (-(κ * D))) (𝓝[>] 0) (𝓝 (Z * exp (-(κ * 0)))) := by
    have : Continuous (fun D : ℝ => Z * exp (-(κ * D))) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (h1.atBot_add h2).congr' (Eventually.of_forall fun D => ?_)
  simp only [dlvoPotential]
  ring

/-- `D² e^{−κD} → 0` as `D → ∞` for `κ > 0`. -/
private lemma tendsto_sq_mul_exp_neg {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun D : ℝ => D ^ 2 * exp (-(κ * D))) atTop (𝓝 0) := by
  have hκD : Tendsto (fun D : ℝ => κ * D) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hκD).const_mul (κ ^ 2)⁻¹
  rw [mul_zero] at h
  refine h.congr fun D => ?_
  simp only [Function.comp]
  field_simp

/-- PS-09.3: `V(D) < 0` for all sufficiently large `D` (attraction wins at long range, the region
of the secondary minimum). -/
theorem dlvoPotential_neg_of_large {A κ : ℝ} (Z : ℝ) (hA : 0 < A) (hκ : 0 < κ) :
    ∃ D₀ > 0, ∀ D ≥ D₀, dlvoPotential A Z κ D < 0 := by
  have hc : 0 < A / (12 * π) := by positivity
  have h := (tendsto_sq_mul_exp_neg hκ).const_mul Z
  rw [mul_zero] at h
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨max a 1, by positivity, fun D hD => ?_⟩
  have hD1 : 0 < D := lt_of_lt_of_le one_pos (le_trans (le_max_right a 1) hD)
  have hlt := ha D (le_trans (le_max_left a 1) hD)
  have hD2 : 0 < D ^ 2 := by positivity
  have key : D ^ 2 * dlvoPotential A Z κ D = Z * (D ^ 2 * exp (-(κ * D))) - A / (12 * π) := by
    simp only [dlvoPotential]
    field_simp
    ring
  have : D ^ 2 * dlvoPotential A Z κ D < 0 := by rw [key]; linarith
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hD2.le hcon
  linarith

/-- PS-09.4: `V(D) → 0` as `D → ∞`. -/
theorem dlvoPotential_tendsto_zero_atTop (A Z : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (dlvoPotential A Z κ) atTop (𝓝 0) := by
  have hκD : Tendsto (fun D : ℝ => κ * D) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h2 : Tendsto (fun D : ℝ => Z * exp (-(κ * D))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp hκD).const_mul Z
    simpa using this
  have hsq : Tendsto (fun D : ℝ => D ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h1 : Tendsto (fun D : ℝ => (-A / (12 * π)) * (D ^ 2)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hsq).const_mul (-A / (12 * π))
    simpa using this
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun D => ?_
  simp only [dlvoPotential, div_eq_mul_inv, mul_inv]
  ring

/-- PS-09.5: critical coagulation condition. At a separation `D > 0`, `V(D) = 0` and `V'(D) = 0`
hold together if and only if `κD = 2` and `Z = Z_c = A κ² e²/(48π)`. -/
theorem dlvo_critical_iff {A Z κ D : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hD : 0 < D) :
    (dlvoPotential A Z κ D = 0 ∧ deriv (dlvoPotential A Z κ) D = 0) ↔
      (κ * D = 2 ∧ Z = dlvoCriticalZ A κ) := by
  rw [(dlvoPotential_hasDerivAt A Z κ hD.ne').deriv]
  have hpi : 0 < π := pi_pos
  have hE : 0 < exp (-(κ * D)) := exp_pos _
  simp only [dlvoPotential, dlvoCriticalZ]
  constructor
  · rintro ⟨hV, hV'⟩
    have hZE : Z * exp (-(κ * D)) = A / (12 * π * D ^ 2) := by
      rw [neg_div] at hV; linarith
    have hkD : κ * D = 2 := by
      have h' : A / (6 * π * D ^ 3) = κ * (A / (12 * π * D ^ 2)) := by
        rw [← hZE]; linarith
      field_simp at h'
      have hAD : 0 < A * D ^ 2 * π := by positivity
      nlinarith [h']
    refine ⟨hkD, ?_⟩
    rw [hkD] at hZE
    have hD' : D = 2 / κ := by field_simp; linarith
    rw [hD'] at hZE
    have he : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
    have : Z = Z * exp (-2) * exp 2 := by rw [mul_assoc, he, mul_one]
    rw [this, hZE]
    field_simp
    ring
  · rintro ⟨hkD, hZ⟩
    have hD' : D = 2 / κ := by field_simp; linarith
    have he : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
    subst hZ
    rw [hkD]
    rw [hD']
    rw [exp_neg]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- PS-09.6: the potential has a double zero (`V = V' = 0` at some `D > 0`) exactly when
`Z = Z_c`. -/
theorem dlvo_exists_critical_iff {A Z κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    (∃ D > 0, dlvoPotential A Z κ D = 0 ∧ deriv (dlvoPotential A Z κ) D = 0) ↔
      Z = dlvoCriticalZ A κ := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact ((dlvo_critical_iff hA hκ hD).1 h).2
  · intro hZ
    refine ⟨2 / κ, by positivity, (dlvo_critical_iff hA hκ (by positivity)).2 ⟨?_, hZ⟩⟩
    field_simp

/-- The value at `D = 2/κ`: `V(2/κ) = e^{−2} (Z − Z_c)`. -/
private lemma dlvoPotential_two_div {A Z κ : ℝ} (hκ : 0 < κ) :
    dlvoPotential A Z κ (2 / κ) = exp (-2) * (Z - dlvoCriticalZ A κ) := by
  have hpi : 0 < π := pi_pos
  have he : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
  simp only [dlvoPotential, dlvoCriticalZ]
  have : κ * (2 / κ) = 2 := by field_simp
  rw [this]
  have hm : exp (-2) * (A * κ ^ 2 * exp 2 / (48 * π)) = A * κ ^ 2 / (48 * π) := by
    rw [mul_div_assoc', mul_comm (exp (-2)), mul_assoc (A * κ ^ 2), mul_comm (exp 2), he, mul_one]
  rw [mul_sub, hm]
  field_simp
  ring

/-- PS-09.7: above the critical prefactor (`Z > Z_c`) there is a positive energy barrier. -/
theorem dlvo_barrier_of_gt {A Z κ : ℝ} (hκ : 0 < κ) (hZ : dlvoCriticalZ A κ < Z) :
    ∃ D > 0, 0 < dlvoPotential A Z κ D :=
  ⟨2 / κ, by positivity, by
    rw [dlvoPotential_two_div hκ]
    exact mul_pos (exp_pos _) (by linarith)⟩

/-- `D² e^{−κD} ≤ 4 e^{−2}/κ²` for `D ≥ 0`, `κ > 0` (maximum at `D = 2/κ`). -/
private lemma sq_mul_exp_neg_le {κ D : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) :
    D ^ 2 * exp (-(κ * D)) ≤ 4 * exp (-2) / κ ^ 2 := by
  set x := κ * D / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x * exp (-x) ≤ exp (-1) := by
    have := add_one_le_exp (x - 1)
    have hle : x ≤ exp (x - 1) := by linarith
    calc x * exp (-x) ≤ exp (x - 1) * exp (-x) :=
          mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; ring_nf
  have h0 : 0 ≤ x * exp (-x) := mul_nonneg hx0 (exp_pos _).le
  have h2 : (x * exp (-x)) ^ 2 ≤ exp (-1) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hsq : (x * exp (-x)) ^ 2 = x ^ 2 * exp (-(κ * D)) := by
    rw [mul_pow, ← exp_natCast_mul]
    congr 2
    rw [hx]; push_cast; ring
  have he1 : exp (-1) ^ 2 = exp (-2) := by rw [← exp_natCast_mul]; norm_num
  rw [hsq, he1] at h2
  have hDsq : D ^ 2 = 4 * x ^ 2 / κ ^ 2 := by rw [hx]; field_simp; ring
  rw [hDsq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [exp_pos (-(κ * D))]

/-- `Z D² e^{−κD} ≤ (Z/Z_c) · A/(12π)` in the form used below. -/
private lemma dlvo_sq_mul_le {A Z κ D : ℝ} (hA : 0 < A) (hZ : 0 ≤ Z) (hκ : 0 < κ) (hD : 0 < D) :
    D ^ 2 * dlvoPotential A Z κ D ≤
      A / (12 * π) * (Z / dlvoCriticalZ A κ - 1) := by
  have hpi : 0 < π := pi_pos
  have hb := sq_mul_exp_neg_le hκ hD.le
  have key : D ^ 2 * dlvoPotential A Z κ D = Z * (D ^ 2 * exp (-(κ * D))) - A / (12 * π) := by
    simp only [dlvoPotential]
    field_simp
    ring
  have hrhs : A / (12 * π) * (Z / dlvoCriticalZ A κ - 1) =
      Z * (4 * exp (-2) / κ ^ 2) - A / (12 * π) := by
    simp only [dlvoCriticalZ]
    have he : exp (-2) * exp 2 = 1 := by rw [← exp_add]; simp
    have hE : exp 2 ≠ 0 := (exp_pos 2).ne'
    have : exp (-2) = (exp 2)⁻¹ := by rw [exp_neg]
    rw [this]
    field_simp
    ring
  rw [key, hrhs]
  have := mul_le_mul_of_nonneg_left hb hZ
  linarith

/-- PS-09.8: below the critical prefactor (`Z < Z_c`) there is no barrier: `V(D) < 0` for every
`D > 0` (rapid coagulation). -/
theorem dlvo_noBarrier_of_lt {A Z κ : ℝ} (hA : 0 < A) (hZ : 0 < Z) (hκ : 0 < κ)
    (hZc : Z < dlvoCriticalZ A κ) :
    ∀ D > 0, dlvoPotential A Z κ D < 0 := by
  intro D hD
  have hpi : 0 < π := pi_pos
  have hc : 0 < dlvoCriticalZ A κ := by unfold dlvoCriticalZ; positivity
  have h := dlvo_sq_mul_le hA hZ.le hκ hD
  have hr : Z / dlvoCriticalZ A κ - 1 < 0 := by
    rw [sub_neg, div_lt_one hc]; exact hZc
  have : A / (12 * π) * (Z / dlvoCriticalZ A κ - 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hr
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (pow_pos hD 2).le hcon
  linarith

/-- PS-09.9: at the critical prefactor (`Z = Z_c`) the potential is `≤ 0` for every `D > 0`, and
its maximum `0` is attained at `D = 2/κ`. -/
theorem dlvo_critical_nonpos {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    (∀ D > 0, dlvoPotential A (dlvoCriticalZ A κ) κ D ≤ 0) ∧
      dlvoPotential A (dlvoCriticalZ A κ) κ (2 / κ) = 0 := by
  have hpi : 0 < π := pi_pos
  have hc : 0 < dlvoCriticalZ A κ := by unfold dlvoCriticalZ; positivity
  refine ⟨fun D hD => ?_, by rw [dlvoPotential_two_div hκ, sub_self, mul_zero]⟩
  have h := dlvo_sq_mul_le hA hc.le hκ hD
  rw [div_self hc.ne', sub_self, mul_zero] at h
  by_contra hcon
  push Not at hcon
  have := mul_pos (pow_pos hD 2) hcon
  linarith

-- ==== appended: R-PS09 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
### PS-09.10–PS-09.13 · Both DLVO terms from IM-03 (via IM-15) and EC-08 (via EC-24)

**Van der Waals term.** `Coelestis.Intermolecular.halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D` is the energy
per area of two half-spaces obtained by integrating the IM-03 London sheet energies
(`QM.Dispersion.sheetEnergyPerArea`) over both depths (IM-15). For `D > 0` it equals the DLVO
attraction `−A/(12πD²)` with `A = hamakerConstant C6 ρ₁ ρ₂ = π² C₆ ρ₁ ρ₂`.

**Double-layer term.** EC-24 (`Coelestis.Electrochemistry.planarPBPotential κ g`) is the exact
dimensionless Gouy–Chapman profile `ψ(x) = 2 log((1 + q)/(1 − q))`, `q = g e^{−κx}`, of a single
wall in a symmetric electrolyte, with wall parameter `g = tanh(ψ₀/4)`, `|g| < 1`. Its far field is
`ψ_far(x) = 4 g e^{−κx}`, with the explicit error `|ψ − ψ_far| ≤ 4g² e^{−2κx}/(1 − |g|)` for
`x ≥ 0` (PS-09.10). The weak-overlap approximation is a modelling step and is taken as the
definition `weakOverlapEnergy`: at separation `s` the midplane potential is the superposition
`ψ_m = 2 ψ_far(s/2)` of the two far fields, the excess osmotic pressure is its linearization
`n k_B T ψ_m²` (of `2 n k_B T (cosh ψ_m − 1)`), and the energy per area is `∫_D^∞` of that pressure.
`nkT` is `n k_B T`, with `n` the bulk number density of each ion species; `ψ` is
`z e φ/(k_B T)`. The integral is `Z e^{−κD}` with `Z = 64 n k_B T g²/κ` (PS-09.12).

**DLVO.** Hence the PS-09 potential with `A` and `Z` given by these two constructions is the sum of
the two energies (PS-09.13). Not covered: the superposition and linearization steps themselves (no
error bound for the exact two-plate Poisson–Boltzmann problem), constant-charge boundary
conditions, and nonretarded-versus-retarded corrections.
-/

open MeasureTheory Set

/-- Gouy–Chapman far field `ψ_far(x) = 4 g e^{−κx}` of the EC-24 profile with wall parameter `g`. -/
noncomputable def gouyChapmanFarField (κ g x : ℝ) : ℝ :=
  4 * g * exp (-(κ * x))

/-- Weak-overlap double-layer energy per area at separation `D`: superposed midplane potential
`2 ψ_far(s/2)`, linearized osmotic pressure `nkT · (2 ψ_far(s/2))²`, integrated over `s ∈ (D, ∞)`. -/
noncomputable def weakOverlapEnergy (nkT κ g D : ℝ) : ℝ :=
  ∫ s in Ioi D, nkT * (2 * gouyChapmanFarField κ g (s / 2)) ^ 2

/-- Weak-overlap double-layer prefactor `Z = 64 n k_B T g² / κ`. -/
noncomputable def weakOverlapPrefactor (nkT κ g : ℝ) : ℝ :=
  64 * nkT * g ^ 2 / κ

/-- PS-09.10: the EC-24 Gouy–Chapman profile approaches its far field `4 g e^{−κx}` with error at
most `4 g² e^{−2κx}/(1 − |g|)` for `x ≥ 0`. -/
theorem planarPB_farField_bound {κ g x : ℝ} (hκ : 0 < κ) (hg : |g| < 1) (hx : 0 ≤ x) :
    |Coelestis.Electrochemistry.planarPBPotential κ g x - gouyChapmanFarField κ g x| ≤
      4 * g ^ 2 * exp (-(2 * κ * x)) / (1 - |g|) := by
  have key : ∀ y : ℝ, |y| < 1 → |y + log (1 - y)| ≤ |y| ^ 2 / (1 - |y|) := by
    intro y hy
    simpa using abs_log_sub_add_sum_range_le hy 1
  have hepos : 0 < exp (-κ * x) := exp_pos _
  have he : exp (-κ * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hqle : |g * exp (-κ * x)| ≤ |g| := by
    rw [abs_mul, abs_of_pos hepos]; exact mul_le_of_le_one_right (abs_nonneg _) he
  have hsq : |g * exp (-κ * x)| ^ 2 = g ^ 2 * exp (-(2 * κ * x)) := by
    have hE : exp (-κ * x) ^ 2 = exp (-(2 * κ * x)) := by rw [sq, ← exp_add]; ring_nf
    rw [abs_mul, abs_of_pos hepos, mul_pow, sq_abs, hE]
  have hψ : Coelestis.Electrochemistry.planarPBPotential κ g x - gouyChapmanFarField κ g x =
      2 * (-(g * exp (-κ * x)) + log (1 + g * exp (-κ * x))) -
        2 * (g * exp (-κ * x) + log (1 - g * exp (-κ * x))) := by
    simp only [Coelestis.Electrochemistry.planarPBPotential, gouyChapmanFarField, neg_mul]
    ring
  rw [hψ]
  generalize g * exp (-κ * x) = q at hqle hsq ⊢
  have hq1 : |q| < 1 := hqle.trans_lt hg
  have h1 := key q hq1
  have h2 := key (-q) (by rwa [abs_neg])
  rw [abs_neg, sub_neg_eq_add] at h2
  have hden : 0 < 1 - |g| := by linarith
  have hden' : 1 - |g| ≤ 1 - |q| := by linarith
  have hnum : 0 ≤ |q| ^ 2 := by positivity
  calc |2 * (-q + log (1 + q)) - 2 * (q + log (1 - q))|
      ≤ |2 * (-q + log (1 + q))| + |2 * (q + log (1 - q))| := abs_sub _ _
    _ = 2 * |-q + log (1 + q)| + 2 * |q + log (1 - q)| := by
        rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * (|q| ^ 2 / (1 - |q|)) + 2 * (|q| ^ 2 / (1 - |q|)) := by linarith
    _ = 4 * (|q| ^ 2 / (1 - |q|)) := by ring
    _ ≤ 4 * (|q| ^ 2 / (1 - |g|)) := by
        have := div_le_div_of_nonneg_left hnum hden hden'
        linarith
    _ = 4 * g ^ 2 * exp (-(2 * κ * x)) / (1 - |g|) := by rw [hsq]; ring

/-- PS-09.11: the far-field amplitude of the EC-24 profile is `4g`:
`e^{κx} ψ(x) → 4 g` as `x → ∞`. -/
theorem planarPB_farField_amplitude {κ g : ℝ} (hκ : 0 < κ) (hg : |g| < 1) :
    Tendsto (fun x => exp (κ * x) * Coelestis.Electrochemistry.planarPBPotential κ g x) atTop
      (𝓝 (4 * g)) := by
  have hden : 0 < 1 - |g| := by linarith
  have hexp : Tendsto (fun x : ℝ => exp (-(κ * x))) atTop (𝓝 0) := by
    have := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun x : ℝ => 4 * g ^ 2 / (1 - |g|) * exp (-(κ * x))) atTop (𝓝 0) := by
    simpa using hexp.const_mul (4 * g ^ 2 / (1 - |g|))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hb := planarPB_farField_bound hκ hg hx
  have hE : exp (κ * x) * exp (-(κ * x)) = 1 := by rw [← exp_add]; simp
  have hkey : exp (κ * x) * Coelestis.Electrochemistry.planarPBPotential κ g x - 4 * g =
      exp (κ * x) *
        (Coelestis.Electrochemistry.planarPBPotential κ g x - gouyChapmanFarField κ g x) := by
    unfold gouyChapmanFarField
    linear_combination (4 * g) * hE
  have hE2 : exp (κ * x) * exp (-(2 * κ * x)) = exp (-(κ * x)) := by
    rw [← exp_add]; ring_nf
  rw [Real.norm_eq_abs, hkey, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (κ * x) *
        |Coelestis.Electrochemistry.planarPBPotential κ g x - gouyChapmanFarField κ g x|
      ≤ exp (κ * x) * (4 * g ^ 2 * exp (-(2 * κ * x)) / (1 - |g|)) :=
        mul_le_mul_of_nonneg_left hb (exp_pos _).le
    _ = 4 * g ^ 2 / (1 - |g|) * (exp (κ * x) * exp (-(2 * κ * x))) := by ring
    _ = 4 * g ^ 2 / (1 - |g|) * exp (-(κ * x)) := by rw [hE2]

/-- PS-09.12: the weak-overlap double-layer energy is `Z e^{−κD}` with `Z = 64 n k_B T g²/κ`. -/
theorem weakOverlapEnergy_eq (nkT g D : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    weakOverlapEnergy nkT κ g D = weakOverlapPrefactor nkT κ g * exp (-(κ * D)) := by
  unfold weakOverlapEnergy weakOverlapPrefactor gouyChapmanFarField
  have hint : ∀ s : ℝ, nkT * (2 * (4 * g * exp (-(κ * (s / 2))))) ^ 2 =
      (64 * nkT * g ^ 2) * exp ((-κ) * s) := by
    intro s
    have hE : exp (-(κ * (s / 2))) ^ 2 = exp ((-κ) * s) := by rw [sq, ← exp_add]; ring_nf
    rw [show (2 * (4 * g * exp (-(κ * (s / 2))))) ^ 2 =
      64 * g ^ 2 * exp (-(κ * (s / 2))) ^ 2 by ring, hE]
    ring
  simp_rw [hint]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -κ < 0)]
  have hκ0 : κ ≠ 0 := hκ.ne'
  rw [neg_mul]
  field_simp

/-- PS-09.13: for `D > 0` the DLVO plate–plate potential with Hamaker constant
`A = π² C₆ ρ₁ ρ₂` and prefactor `Z = 64 n k_B T g²/κ` is the IM-03 half-space London energy plus
the weak-overlap double-layer energy built on the EC-24 far field. -/
theorem dlvoPotential_eq_halfSpace_add_weakOverlap (C6 ρ₁ ρ₂ nkT g : ℝ) {κ D : ℝ} (hκ : 0 < κ)
    (hD : 0 < D) :
    dlvoPotential (Coelestis.Intermolecular.hamakerConstant C6 ρ₁ ρ₂)
        (weakOverlapPrefactor nkT κ g) κ D =
      Coelestis.Intermolecular.halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D + weakOverlapEnergy nkT κ g D := by
  rw [Coelestis.Intermolecular.halfSpaceEnergyPerArea_eq C6 ρ₁ ρ₂ hD, weakOverlapEnergy_eq nkT g D hκ]
  unfold dlvoPotential
  ring

end Coelestis.SoftMatter
