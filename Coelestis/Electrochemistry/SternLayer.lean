import Stoodfast.Chemistry.Grahame
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# EC-21 · Stern model: Helmholtz and diffuse-layer capacitances in series (proof)

**Theory (Stern 1924).** A planar metal electrode at `x = 0` carries the surface charge density
`σ`. Between the metal and the outer Helmholtz plane (OHP) at `x = d` lies a compact (Helmholtz)
layer of thickness `d > 0` and absolute permittivity `ε_H > 0` that holds no ions. Beyond the
OHP begins a Gouy–Chapman diffuse layer of a symmetric `z:z` electrolyte (EC-07). Measuring
potentials from the bulk solution, the electrode potential `E = φ(0)` is the sum of the drop
across the compact layer and the drop `ψ_d` across the diffuse layer:

  `E = σ / C_H + ψ_d`,   `C_H = ε_H / d`,   `σ = σ_GC(ψ_d)` (Grahame relation).

Differentiating in `σ` (chain rule, with `ψ_d = σ_GC⁻¹(σ)`), the differential capacitance
`C_d = dσ/dE` obeys the series law `1/C_d = 1/C_H + 1/C_GC` with the Gouy–Chapman differential
capacitance `C_GC = dσ_GC/dψ_d = sqrt(8 ε₀ ε_r c N_A k_B T) · (z e / (2 k_B T)) ·
cosh(z e ψ_d / (2 k_B T))`, using `c` for the bulk concentration of each ionic species; hence
`0 < C_d < min(C_H, C_GC)`.

**Setting and hypotheses (`SternLayer`).** For one double layer of charge `σ` with compact-layer
potential `φ` on `[0, d]` and diffuse-layer potential and field `ψ, ψ'` (coordinate measured from
the OHP, so the diffuse layer occupies `y ≥ 0`):
* charge-free compact layer: `φ` is linear on `[0, d]`;
* Gauss's law at the metal: `ε_H (φ(0) − φ(d)) / d = σ`;
* the diffuse layer solves the planar Poisson–Boltzmann problem of vendored stoodfast
  `Stoodfast.Chemistry.Grahame.FlatDoubleLayer` (decay to the bulk potential `0`);
* continuity of the potential at the OHP: `ψ(0) = φ(d)`;
* continuity of the displacement at the OHP: `ε_H (φ(0) − φ(d)) / d = −ε₀ ε_r ψ'(0)`;
* the sign condition `ψ'(0) ψ(0) ≤ 0` that stoodfast's Grahame derivation assumes (the field at
  the OHP points away from a like-signed plane; physically a consequence of decay, not
  formalised upstream).
All material constants `ε₀, ε_r, c, N_A, z, e, k_B, T, ε_H, d` are positive.

**Reused.** `Stoodfast.Chemistry.Grahame.FlatDoubleLayer`, `.grahame` and
`.spec_grahame_derived` (EC-07.1) for the diffuse layer; Mathlib's `Real.arsinh`, the inverse
function derivative `HasDerivAt.of_local_left_inverse` and order isomorphisms.

**Results.**
* EC-21.1 `stern_potential_drop`: `E = σ / C_H + ψ_d` and `σ = σ_GC(ψ_d)`.
* EC-21.2 `grahame_hasDerivAt`: `dσ_GC/dψ = C_GC(ψ) > 0` (differentiating the Grahame relation).
* EC-21.3 `stern_inverse_capacitance`: for double layers parametrized by the charge near `σ₀`,
  `dE/dσ = 1/C_H + 1/C_GC(ψ_d)`.
* EC-21.4 `stern_differential_capacitance`: for double layers parametrized by the electrode
  potential near `E₀`, `dσ/dE = (1/C_H + 1/C_GC(ψ_d))⁻¹`.
* EC-21.5 `stern_capacitance_lt_min`: under the same hypotheses
  `0 < dσ/dE < min(C_H, C_GC(ψ_d))`.

**Not covered.** Specific adsorption or any charge inside the compact layer (inner Helmholtz
plane), field-dependent permittivity, ion size beyond the OHP cut-off, non-symmetric
electrolytes, existence and uniqueness of the Poisson–Boltzmann solution (assumed through the
hypotheses; the test file exhibits explicit solutions), and the derivation of the sign condition
from decay.

**Proof sketch.** EC-21.1: Gauss's law gives `φ(0) − φ(d) = σ d / ε_H`; displacement continuity
and stoodfast's `spec_grahame_derived` give `σ = σ_GC(ψ(0))`. EC-21.2: chain rule on
`S sinh(a ψ)`. EC-21.3: `σ_GC` has the explicit inverse `(1/a) arsinh(σ/S)`, so near `σ₀`
`E(σ) = σ/C_H + (1/a) arsinh(σ/S)`; differentiate. EC-21.4: `ψ_d(E)` is a local left inverse of
the strictly increasing surjection `F(ψ) = σ_GC(ψ)/C_H + ψ`, hence agrees with its order-inverse
near `E₀` and is differentiable with derivative `1/F'`; then `σ = σ_GC ∘ ψ_d`. EC-21.5: harmonic
combination of two positive numbers lies strictly below both.

Catalogue id EC-21 (propositions EC-21.1 to EC-21.5).
-/

noncomputable section

namespace Coelestis.Electrochemistry

open Real Filter Topology Stoodfast.Chemistry.Grahame

/-- Helmholtz (compact-layer) capacitance per unit area, `C_H = ε_H / d`. -/
def helmholtzCapacitance (eps_H d : ℝ) : ℝ := eps_H / d

/-- Gouy–Chapman differential capacitance per unit area at diffuse-layer potential `ψ₀`,
`√(8 ε₀ ε_r c N_A k_B T) · (z e / (2 k_B T)) · cosh(z e ψ₀ / (2 k_B T))`, the `ψ₀`-derivative of
stoodfast's Grahame charge `grahame`. -/
def gcCapacitance (eps0 eps_r c N_A k_B T z e ψ0 : ℝ) : ℝ :=
  sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) * (z * e / (2 * k_B * T)) *
    cosh (z * e * ψ0 / (2 * k_B * T))

/-- **Stern double layer** of metal charge `σ`: compact-layer potential `φ` on `[0, d]`, diffuse
layer `ψ, ψ'` (coordinate from the outer Helmholtz plane) of a symmetric `z:z` electrolyte. -/
def SternLayer (eps0 eps_r c N_A z e k_B T eps_H d σ : ℝ) (φ ψ ψ' : ℝ → ℝ) : Prop :=
  -- charge-free compact layer: linear potential
  (∀ x ∈ Set.Icc 0 d, φ x = φ 0 + (φ d - φ 0) * (x / d)) ∧
  -- Gauss's law at the metal surface
  eps_H * (φ 0 - φ d) / d = σ ∧
  -- Gouy–Chapman diffuse layer (Poisson–Boltzmann with decay to the bulk potential 0)
  FlatDoubleLayer eps0 eps_r c N_A z e k_B T ψ ψ' ∧
  -- potential continuous at the outer Helmholtz plane
  ψ 0 = φ d ∧
  -- displacement continuous at the outer Helmholtz plane
  eps_H * (φ 0 - φ d) / d = -(eps0 * eps_r * ψ' 0) ∧
  -- sign condition of the Grahame derivation
  ψ' 0 * ψ 0 ≤ 0

/-- **Stern potential drop** (EC-21.1): `E = φ(0) = σ / C_H + ψ_d` and `σ = σ_GC(ψ_d)`. -/
theorem stern_potential_drop {eps0 eps_r c N_A z e k_B T eps_H d σ : ℝ} {φ ψ ψ' : ℝ → ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hH : 0 < eps_H) (hd : 0 < d)
    (hS : SternLayer eps0 eps_r c N_A z e k_B T eps_H d σ φ ψ ψ') :
    φ 0 = σ / helmholtzCapacitance eps_H d + ψ 0 ∧
      σ = grahame eps0 eps_r c N_A k_B T z e (ψ 0) := by
  obtain ⟨-, hGauss, hFlat, hpot, hdisp, hsign⟩ := hS
  refine ⟨?_, ?_⟩
  · rw [hpot, ← hGauss, helmholtzCapacitance]
    field_simp
    ring
  · rw [← hGauss, hdisp]
    exact spec_grahame_derived h0 hr hc hN hz he hk hT hFlat hsign

/-- **Gouy–Chapman differential capacitance** (EC-21.2): the Grahame charge has derivative
`C_GC(ψ₀) > 0` in the diffuse-layer potential. -/
theorem grahame_hasDerivAt {eps0 eps_r c N_A z e k_B T : ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (ψ0 : ℝ) :
    HasDerivAt (grahame eps0 eps_r c N_A k_B T z e)
        (gcCapacitance eps0 eps_r c N_A k_B T z e ψ0) ψ0 ∧
      0 < gcCapacitance eps0 eps_r c N_A k_B T z e ψ0 := by
  refine ⟨?_, by unfold gcCapacitance; positivity⟩
  have h := (((hasDerivAt_id ψ0).const_mul (z * e)).div_const (2 * k_B * T)).sinh.const_mul
    (sqrt (8 * eps0 * eps_r * c * N_A * k_B * T))
  convert h using 1
  · funext p; simp [grahame]
  · simp [gcCapacitance]; ring

/-- The Grahame charge is strictly increasing in the diffuse-layer potential. -/
lemma grahame_strictMono {eps0 eps_r c N_A z e k_B T : ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) : StrictMono (grahame eps0 eps_r c N_A k_B T z e) := by
  intro a b hab
  have hS : 0 < sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) := sqrt_pos.mpr (by positivity)
  unfold grahame
  apply mul_lt_mul_of_pos_left _ hS
  apply sinh_strictMono
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_left hab (by positivity)

/-- `grahame ψ` has the sign of `ψ`. -/
lemma grahame_nonneg {eps0 eps_r c N_A z e k_B T ψ : ℝ}
    (hz : 0 < z) (he : 0 < e) (hk : 0 < k_B) (hT : 0 < T) (hψ : 0 ≤ ψ) :
    0 ≤ grahame eps0 eps_r c N_A k_B T z e ψ := by
  unfold grahame
  apply mul_nonneg (sqrt_nonneg _)
  rw [sinh_nonneg_iff]; positivity

lemma grahame_nonpos {eps0 eps_r c N_A z e k_B T ψ : ℝ}
    (hz : 0 < z) (he : 0 < e) (hk : 0 < k_B) (hT : 0 < T) (hψ : ψ ≤ 0) :
    grahame eps0 eps_r c N_A k_B T z e ψ ≤ 0 := by
  unfold grahame
  apply mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
  rw [← not_lt, sinh_pos_iff, not_lt]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hψ

/-- A local left inverse of a strictly increasing continuous surjection `f : ℝ → ℝ` with nonzero
derivative is differentiable with derivative `f'⁻¹`. -/
private lemma hasDerivAt_of_eventually_left_inverse {f g : ℝ → ℝ} {f' a : ℝ} (hmono : StrictMono f)
    (hsurj : Function.Surjective f) (hfg : ∀ᶠ y in 𝓝 a, f (g y) = y)
    (hf : HasDerivAt f f' (g a)) (hf' : f' ≠ 0) : HasDerivAt g f'⁻¹ a := by
  set ι := StrictMono.orderIsoOfSurjective f hmono hsurj
  have hinv : ∀ y, f (ι.symm y) = y := fun y => ι.apply_symm_apply y
  have hEq : g =ᶠ[𝓝 a] ι.symm := by
    filter_upwards [hfg] with y hy
    exact hmono.injective (by rw [hy, hinv])
  have ha : g a = ι.symm a := hEq.eq_of_nhds
  rw [ha] at hf
  have := hf.of_local_left_inverse ι.symm.continuous.continuousAt hf'
    (Eventually.of_forall hinv)
  exact this.congr_of_eventuallyEq hEq

/-- **Series law, charge form** (EC-21.3): for Stern double layers of charge `σ` near `σ₀`,
the electrode potential `E(σ) = φ_σ(0)` has `dE/dσ = 1/C_H + 1/C_GC(ψ_d)` at `σ₀`. -/
theorem stern_inverse_capacitance {eps0 eps_r c N_A z e k_B T eps_H d σ0 : ℝ}
    {φ ψ ψ' : ℝ → ℝ → ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hH : 0 < eps_H) (hd : 0 < d)
    (hS : ∀ᶠ σ in 𝓝 σ0, SternLayer eps0 eps_r c N_A z e k_B T eps_H d σ (φ σ) (ψ σ) (ψ' σ)) :
    HasDerivAt (fun σ => φ σ 0)
      ((helmholtzCapacitance eps_H d)⁻¹ +
        (gcCapacitance eps0 eps_r c N_A k_B T z e (ψ σ0 0))⁻¹) σ0 := by
  set S := sqrt (8 * eps0 * eps_r * c * N_A * k_B * T)
  set a := z * e / (2 * k_B * T)
  have hSpos : 0 < S := sqrt_pos.mpr (by positivity)
  have hapos : 0 < a := by positivity
  have hg : ∀ p, grahame eps0 eps_r c N_A k_B T z e p = S * sinh (a * p) := fun p => by
    simp only [grahame, S, a]; ring_nf
  -- the diffuse potential is the explicit inverse of the Grahame relation
  have hinv : ∀ p, (1 / a) * arsinh (S * sinh (a * p) / S) = p := fun p => by
    rw [mul_div_cancel_left₀ _ hSpos.ne', arsinh_sinh]; field_simp
  have hEq : (fun σ => φ σ 0) =ᶠ[𝓝 σ0]
      fun σ => σ / helmholtzCapacitance eps_H d + (1 / a) * arsinh (σ / S) := by
    filter_upwards [hS] with σ hσ
    obtain ⟨hdrop, hgr⟩ := stern_potential_drop h0 hr hc hN hz he hk hT hH hd hσ
    rw [hdrop]; congr 1
    conv_rhs => rw [hgr, hg]
    exact (hinv _).symm
  have hψ0 : ψ σ0 0 = (1 / a) * arsinh (σ0 / S) := by
    obtain ⟨-, hgr⟩ := stern_potential_drop h0 hr hc hN hz he hk hT hH hd hS.self_of_nhds
    conv_rhs => rw [hgr, hg]
    exact (hinv _).symm
  have hD := ((hasDerivAt_id σ0).div_const (helmholtzCapacitance eps_H d)).add
    ((((hasDerivAt_id σ0).div_const S).arsinh).const_mul (1 / a))
  refine (hD.congr_of_eventuallyEq hEq).congr_deriv ?_
  -- algebra: (1/a) · (1/S) / √(1 + (σ₀/S)²) = 1 / (S a cosh(a ψ_d))
  have hgc : gcCapacitance eps0 eps_r c N_A k_B T z e (ψ σ0 0) = S * a * cosh (a * ψ σ0 0) := by
    simp only [gcCapacitance, S, a]; ring_nf
  rw [hgc, hψ0, show a * (1 / a * arsinh (σ0 / S)) = arsinh (σ0 / S) by field_simp,
    cosh_arsinh]
  simp only [id, smul_eq_mul]
  have hsq : 0 < sqrt (1 + (σ0 / S) ^ 2) := sqrt_pos.mpr (by positivity)
  generalize sqrt (1 + (σ0 / S) ^ 2) = q at hsq ⊢
  field_simp

/-- The total potential drop as a function of the diffuse-layer potential,
`F(ψ) = σ_GC(ψ) / C_H + ψ`. -/
lemma sternDrop_strictMono {eps0 eps_r c N_A z e k_B T C : ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hC : 0 < C) :
    StrictMono (fun p => grahame eps0 eps_r c N_A k_B T z e p / C + p) := by
  intro a b hab
  have := grahame_strictMono h0 hr hc hN hz he hk hT hab
  have : grahame eps0 eps_r c N_A k_B T z e a / C < grahame eps0 eps_r c N_A k_B T z e b / C :=
    div_lt_div_of_pos_right this hC
  linarith

lemma sternDrop_surjective {eps0 eps_r c N_A z e k_B T C : ℝ} (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hC : 0 < C) :
    Function.Surjective (fun p => grahame eps0 eps_r c N_A k_B T z e p / C + p) := by
  have hcont : Continuous (fun p => grahame eps0 eps_r c N_A k_B T z e p / C + p) := by
    unfold grahame; fun_prop
  apply hcont.surjective
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with p hp
    have := grahame_nonneg (eps0 := eps0) (eps_r := eps_r) (c := c) (N_A := N_A) hz he hk hT hp
    simp only [id]
    have : 0 ≤ grahame eps0 eps_r c N_A k_B T z e p / C := div_nonneg this hC.le
    linarith
  · refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with p hp
    have := grahame_nonpos (eps0 := eps0) (eps_r := eps_r) (c := c) (N_A := N_A) hz he hk hT hp
    simp only [id]
    have : grahame eps0 eps_r c N_A k_B T z e p / C ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hC.le
    linarith

/-- **Series law, differential capacitance** (EC-21.4): for Stern double layers at electrode
potential `E` near `E₀` (bulk at `0`) with metal charge `σ(E)`, the differential capacitance is
`dσ/dE = (1/C_H + 1/C_GC(ψ_d))⁻¹` at `E₀`. -/
theorem stern_differential_capacitance {eps0 eps_r c N_A z e k_B T eps_H d E0 : ℝ}
    {σ : ℝ → ℝ} {φ ψ ψ' : ℝ → ℝ → ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hH : 0 < eps_H) (hd : 0 < d)
    (hS : ∀ᶠ E in 𝓝 E0,
      SternLayer eps0 eps_r c N_A z e k_B T eps_H d (σ E) (φ E) (ψ E) (ψ' E) ∧ φ E 0 = E) :
    HasDerivAt σ ((helmholtzCapacitance eps_H d)⁻¹ +
      (gcCapacitance eps0 eps_r c N_A k_B T z e (ψ E0 0))⁻¹)⁻¹ E0 := by
  set CH := helmholtzCapacitance eps_H d
  have hCH : 0 < CH := div_pos hH hd
  set g := grahame eps0 eps_r c N_A k_B T z e
  set F : ℝ → ℝ := fun p => g p / CH + p
  set ψd : ℝ → ℝ := fun E => ψ E 0
  have hFψ : ∀ᶠ E in 𝓝 E0, F (ψd E) = E := by
    filter_upwards [hS] with E hEφ
    obtain ⟨hE, hφ⟩ := hEφ
    obtain ⟨hdrop, hgr⟩ := stern_potential_drop h0 hr hc hN hz he hk hT hH hd hE
    simp only [F, ψd, g]
    rw [← hgr, ← hdrop, hφ]
  have hσ : σ =ᶠ[𝓝 E0] fun E => g (ψd E) := by
    filter_upwards [hS] with E hE
    exact (stern_potential_drop h0 hr hc hN hz he hk hT hH hd hE.1).2
  obtain ⟨hg', hgpos⟩ := grahame_hasDerivAt h0 hr hc hN hz he hk hT (ψd E0)
  set G := gcCapacitance eps0 eps_r c N_A k_B T z e (ψd E0)
  have hF' : HasDerivAt F (G / CH + 1) (ψd E0) := (hg'.div_const CH).add (hasDerivAt_id _)
  have hne : G / CH + 1 ≠ 0 := by positivity
  have hψd := hasDerivAt_of_eventually_left_inverse
    (sternDrop_strictMono h0 hr hc hN hz he hk hT hCH)
    (sternDrop_surjective hz he hk hT hCH) hFψ hF' hne
  have hcomp := hg'.comp E0 hψd
  refine (hcomp.congr_of_eventuallyEq hσ).congr_deriv ?_
  change G * (G / CH + 1)⁻¹ = (CH⁻¹ + G⁻¹)⁻¹
  field_simp

/-- **Stern bound** (EC-21.5): the differential capacitance is positive and strictly smaller
than both the Helmholtz and the Gouy–Chapman capacitance. -/
theorem stern_capacitance_lt_min {eps0 eps_r c N_A z e k_B T eps_H d E0 : ℝ}
    {σ : ℝ → ℝ} {φ ψ ψ' : ℝ → ℝ → ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (hH : 0 < eps_H) (hd : 0 < d)
    (hS : ∀ᶠ E in 𝓝 E0,
      SternLayer eps0 eps_r c N_A z e k_B T eps_H d (σ E) (φ E) (ψ E) (ψ' E) ∧ φ E 0 = E) :
    0 < deriv σ E0 ∧ deriv σ E0 <
      min (helmholtzCapacitance eps_H d) (gcCapacitance eps0 eps_r c N_A k_B T z e (ψ E0 0)) := by
  rw [(stern_differential_capacitance h0 hr hc hN hz he hk hT hH hd hS).deriv]
  set CH := helmholtzCapacitance eps_H d
  have hCH : 0 < CH := div_pos hH hd
  set G := gcCapacitance eps0 eps_r c N_A k_B T z e (ψ E0 0)
  have hG : 0 < G := (grahame_hasDerivAt h0 hr hc hN hz he hk hT _).2
  have hform : (CH⁻¹ + G⁻¹)⁻¹ = CH * G / (CH + G) := by field_simp; ring
  rw [hform]
  refine ⟨by positivity, lt_min ?_ ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end Coelestis.Electrochemistry

end
