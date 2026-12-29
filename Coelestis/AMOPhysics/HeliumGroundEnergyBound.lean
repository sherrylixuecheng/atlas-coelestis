import Coelestis.AMOPhysics.HeliumElectronRepulsion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# AM-56 · Variational upper bound for the helium-like ground energy, derived

**What changes against AM-56.** AM-56.3 (`helium_ground_energy_le`) assumes the variational
principle as the hypothesis `hVariational : ∀ ζ > 0, E₀ ≤ ζ² − 2Zζ + (5/8)ζ`, and the trial
energy itself was a model input. `HeliumHydrogenicIntegrals` and `HeliumElectronRepulsion`
evaluate the three one-orbital integrals. Here the six-dimensional product-state expectation is
reduced to those integrals (Fubini/Tonelli on `ℝ³ × ℝ³`), and `hVariational` is derived for the
variational ground energy of the two-electron Hamiltonian.

**Setting.** Configuration space `ℝ³ × ℝ³` (electron positions `x`, `y`) with Lebesgue measure,
Hartree units, nonrelativistic, infinite nuclear mass at the origin, nuclear charge `Z`. Spin is
not modelled; real spatial wave functions, no symmetry constraint (the trial state is symmetric).
The energy functional of `H = −½Δₓ − ½Δ_y − Z/|x| − Z/|y| + 1/|x − y|` is
`ℰ_Z(Ψ) = ∫ ½(|∇ₓΨ|² + |∇_yΨ|²) − Z ∫ Ψ²/|x| − Z ∫ Ψ²/|y| + ∫ Ψ²/|x − y|`,
with the kinetic term in quadratic-form (gradient) form and partial gradients taken as Fréchet
derivatives. The admissible class is: Lipschitz, `∫ Ψ² = 1`, and all four integrands integrable.
Lipschitz functions with square-integrable gradient lie in `H¹(ℝ⁶)`, where the a.e. Fréchet
gradient (Rademacher) is the weak gradient, so `ℰ_Z` is the true quadratic form on this class; the
class contains `C_c^∞(ℝ⁶)`. The ground energy is the variational infimum
`E₀(Z) = inf { ℰ_Z(Ψ) : Ψ admissible }`, taken in `EReal` (so no boundedness below is assumed).

**Results.**
* `hydrogenicProduct_admissible`: `Ψ_ζ(x, y) = ψ_ζ(x) ψ_ζ(y)` is admissible for `ζ > 0`.
* `heliumEnergy_hydrogenicProduct`: `ℰ_Z(Ψ_ζ) = ζ² − 2Zζ + (5/8)ζ` (the AM-56 model energy).
* `heliumGroundEnergy_le_trial`: `E₀(Z) ≤ ζ² − 2Zζ + (5/8)ζ` for every `ζ > 0`.
* `heliumGroundEnergy_le`: for `Z > 5/16`, `E₀(Z) ≤ −(Z − 5/16)²`;
  `helium_groundEnergy_le_derived`: for helium, `E₀(2) ≤ −729/256` Hartree.
* `helium_variational_hypothesis`: every real `E₀ ≤ E₀(2)` satisfies AM-56.3's hypothesis
  `hVariational`, so `helium_ground_energy_le` applies without assuming it.

**Proof sketch.** The partial gradients of the product are `ψ(y)∇ψ(x)` and `ψ(x)∇ψ(y)` (at the
nucleus both sides are `0`). Each one-electron term factorizes (`integral_prod_mul`) into a
one-orbital integral times the normalization `1`. The repulsion integrand is nonnegative; its
sections are integrable because the 1s potential is finite and positive off the nucleus, and the
iterated integral `5ζ/8` is finite, so Fubini applies. `ψ_ζ` is bounded and Lipschitz
(`1 − e^{−u} ≤ u`), hence so is the product.

**Not covered.** The identification of `E₀(Z)` with the bottom of the spectrum of the self-adjoint
(Friedrichs) Hamiltonian on `L²(ℝ⁶)` (the operator form of the Rayleigh–Ritz principle), and the
density of `C_c^∞` in this form domain; boundedness of `E₀(Z)` from below (stability, Kato);
spin and the Pauli principle; nuclear motion; relativistic corrections; Hylleraas expansions.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Kinetic energy density `½(|∇ₓΨ|² + |∇_yΨ|²)` of a two-electron wave function on
`ℝ³ × ℝ³`, with the partial gradients taken as Fréchet derivatives in each electron position. -/
noncomputable def twoElectronKineticDensity
    (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 2 * (‖fderiv ℝ (fun x => Ψ (x, p.2)) p.1‖ ^ 2 + ‖fderiv ℝ (fun y => Ψ (p.1, y)) p.2‖ ^ 2)

/-- Energy functional (quadratic form) of the helium-like Hamiltonian
`−½Δₓ − ½Δ_y − Z/|x| − Z/|y| + 1/|x − y|` (Hartree units, nucleus fixed at the origin). -/
noncomputable def heliumEnergy (Z : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ p, twoElectronKineticDensity Ψ p) - Z * (∫ p, Ψ p ^ 2 / ‖p.1‖) -
    Z * (∫ p, Ψ p ^ 2 / ‖p.2‖) + ∫ p, Ψ p ^ 2 / ‖p.1 - p.2‖

/-- Admissible trial states: Lipschitz, normalized, with integrable kinetic, nuclear and
repulsion densities. -/
def HeliumAdmissible (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∃ K, LipschitzWith K Ψ) ∧ ∫ p, Ψ p ^ 2 = 1 ∧ Integrable (twoElectronKineticDensity Ψ) ∧
    Integrable (fun p => Ψ p ^ 2 / ‖p.1‖) ∧ Integrable (fun p => Ψ p ^ 2 / ‖p.2‖) ∧
    Integrable (fun p => Ψ p ^ 2 / ‖p.1 - p.2‖)

/-- Variational ground energy `inf ℰ_Z(Ψ)` over admissible states, in `EReal`. -/
noncomputable def heliumGroundEnergy (Z : ℝ) : EReal :=
  ⨅ (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (_ : HeliumAdmissible Ψ),
    (heliumEnergy Z Ψ : EReal)

/-- Product trial state `Ψ_ζ(x, y) = ψ_ζ(x) ψ_ζ(y)` of two hydrogenic 1s orbitals. -/
noncomputable def hydrogenicProduct (ζ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hydrogenic1s ζ p.1 * hydrogenic1s ζ p.2

/-! ### One-orbital facts -/

private theorem am56g_cont (ζ : ℝ) : Continuous (hydrogenic1s ζ) := by
  unfold hydrogenic1s
  fun_prop

private theorem am56g_pos (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < hydrogenic1s ζ x := by
  unfold hydrogenic1s
  have : 0 < ζ ^ 3 / π := by positivity
  positivity

private theorem am56g_le (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenic1s ζ x ≤ √(ζ ^ 3 / π) := by
  unfold hydrogenic1s
  have h1 : Real.exp (-ζ * ‖x‖) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := norm_nonneg x
    nlinarith
  have h2 : 0 ≤ √(ζ ^ 3 / π) := Real.sqrt_nonneg _
  nlinarith

/-- `|e^{−ζa} − e^{−ζb}| ≤ ζ|a − b|` for `a, b ≥ 0`, `ζ ≥ 0`. -/
private theorem am56g_exp_lip_aux (ζ a b : ℝ) (hζ : 0 ≤ ζ) (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-ζ * a) - Real.exp (-ζ * b)| ≤ ζ * |a - b| := by
  have hA : 0 < Real.exp (-ζ * a) := Real.exp_pos _
  have hA1 : Real.exp (-ζ * a) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hsplit : Real.exp (-ζ * b) = Real.exp (-ζ * a) * Real.exp (-(ζ * (b - a))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE1 : Real.exp (-(ζ * (b - a))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hE2 : 1 - ζ * (b - a) ≤ Real.exp (-(ζ * (b - a))) := by
    have := Real.add_one_le_exp (-(ζ * (b - a))); linarith
  have hd : 0 ≤ ζ * (b - a) := by nlinarith
  rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a), hsplit]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

private theorem am56g_lip (ζ : ℝ) (hζ : 0 < ζ) (x x' : EuclideanSpace ℝ (Fin 3)) :
    |hydrogenic1s ζ x - hydrogenic1s ζ x'| ≤ √(ζ ^ 3 / π) * ζ * dist x x' := by
  have hexp : |Real.exp (-ζ * ‖x‖) - Real.exp (-ζ * ‖x'‖)| ≤ ζ * |‖x‖ - ‖x'‖| := by
    rcases le_total ‖x‖ ‖x'‖ with h | h
    · exact am56g_exp_lip_aux ζ _ _ hζ.le (norm_nonneg _) h
    · rw [abs_sub_comm, abs_sub_comm ‖x‖]
      exact am56g_exp_lip_aux ζ _ _ hζ.le (norm_nonneg _) h
  have hn : |‖x‖ - ‖x'‖| ≤ dist x x' := by
    rw [dist_eq_norm]; exact abs_norm_sub_norm_le x x'
  unfold hydrogenic1s
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_left hn hζ.le))
    (Real.sqrt_nonneg _)

private theorem am56g_kin_int (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2) ∧
      ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2 = ζ ^ 2 := by
  have h := hydrogenic1s_kinetic ζ hζ
  have hv : ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2 = ζ ^ 2 := by linarith
  refine ⟨Integrable.of_integral_ne_zero ?_, hv⟩
  rw [hv]; positivity

private theorem am56g_norm_int (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => hydrogenic1s ζ x ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [hydrogenic1s_normalized ζ hζ]; norm_num

private theorem am56g_nuc_int (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => hydrogenic1s ζ x ^ 2 / ‖x‖) ∧
      ∫ x, hydrogenic1s ζ x ^ 2 / ‖x‖ = ζ := by
  have h := hydrogenic1s_nuclear ζ (-1) hζ
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) => hydrogenic1s ζ x ^ 2 / ‖x‖) =
      fun x => hydrogenic1s ζ x ^ 2 * (-(-1) / ‖x‖) := by
    funext x; ring
  have hv : ∫ x, hydrogenic1s ζ x ^ 2 / ‖x‖ = ζ := by rw [hfun, h]; ring
  refine ⟨Integrable.of_integral_ne_zero ?_, hv⟩
  rw [hv]; exact hζ.ne'

/-- The potential of the 1s density is positive off the nucleus. -/
private theorem am56g_pot_pos (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    0 < 1 / ‖x‖ - (ζ + 1 / ‖x‖) * Real.exp (-(2 * ζ * ‖x‖)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r := ‖x‖ with hrdef
  have hE : 0 < Real.exp (-(2 * ζ * r)) := Real.exp_pos _
  have hEE : Real.exp (-(2 * ζ * r)) * Real.exp (2 * ζ * r) = 1 := by
    rw [← Real.exp_add]; simp
  have hge : 2 * ζ * r + 1 ≤ Real.exp (2 * ζ * r) := Real.add_one_le_exp _
  have hzr : 0 < ζ * r := mul_pos hζ hr
  have hkey : (ζ * r + 1) * Real.exp (-(2 * ζ * r)) < 1 := by
    nlinarith [mul_pos hzr hE, mul_le_mul_of_nonneg_left hge hE.le]
  have hrw : 1 / r - (ζ + 1 / r) * Real.exp (-(2 * ζ * r)) =
      (1 - (ζ * r + 1) * Real.exp (-(2 * ζ * r))) / r := by
    field_simp
  rw [hrw]
  exact div_pos (by linarith) hr

/-! ### Partial gradients of the product state -/

private theorem am56g_fderiv_mul_const (ζ : ℝ) (c : ℝ) (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => hydrogenic1s ζ y * c) x = c • fderiv ℝ (hydrogenic1s ζ) x := by
  by_cases hd : DifferentiableAt ℝ (hydrogenic1s ζ) x
  · exact fderiv_mul_const hd c
  · have hnd : ¬ DifferentiableAt ℝ (fun y => hydrogenic1s ζ y * c) x := by
      intro h
      apply hd
      have h2 := h.mul_const c⁻¹
      have hfun : (fun y => hydrogenic1s ζ y * c * c⁻¹) = hydrogenic1s ζ := by
        funext y; field_simp
      rwa [hfun] at h2
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
      smul_zero]

private theorem am56g_fderiv_const_mul (ζ : ℝ) (c : ℝ) (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => c * hydrogenic1s ζ y) x = c • fderiv ℝ (hydrogenic1s ζ) x := by
  have hfun : (fun y => c * hydrogenic1s ζ y) = fun y => hydrogenic1s ζ y * c := by
    funext y; ring
  rw [hfun]
  exact am56g_fderiv_mul_const ζ c hc x

private theorem am56g_kin_density (ζ : ℝ) (hζ : 0 < ζ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    twoElectronKineticDensity (hydrogenicProduct ζ) p =
      1 / 2 * (‖fderiv ℝ (hydrogenic1s ζ) p.1‖ ^ 2 * hydrogenic1s ζ p.2 ^ 2 +
        hydrogenic1s ζ p.1 ^ 2 * ‖fderiv ℝ (hydrogenic1s ζ) p.2‖ ^ 2) := by
  unfold twoElectronKineticDensity hydrogenicProduct
  rw [am56g_fderiv_mul_const ζ _ (am56g_pos ζ hζ p.2).ne',
    am56g_fderiv_const_mul ζ _ (am56g_pos ζ hζ p.1).ne', norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-! ### The product state -/

/-- The product state is Lipschitz. -/
theorem hydrogenicProduct_lipschitz (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ K, LipschitzWith K (hydrogenicProduct ζ) := by
  set c := √(ζ ^ 3 / π)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨⟨2 * c ^ 2 * ζ, by positivity⟩, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  show dist _ _ ≤ (2 * c ^ 2 * ζ) * dist p q
  rw [Real.dist_eq]
  unfold hydrogenicProduct
  have h1 := am56g_lip ζ hζ p.1 q.1
  have h2 := am56g_lip ζ hζ p.2 q.2
  have hp1 := am56g_pos ζ hζ p.1
  have hq2 := am56g_pos ζ hζ q.2
  have hp1c := am56g_le ζ hζ p.1
  have hq2c := am56g_le ζ hζ q.2
  have hd1 : dist p.1 q.1 ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist p.2 q.2 ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hsplit : hydrogenic1s ζ p.1 * hydrogenic1s ζ p.2 - hydrogenic1s ζ q.1 * hydrogenic1s ζ q.2 =
      hydrogenic1s ζ p.1 * (hydrogenic1s ζ p.2 - hydrogenic1s ζ q.2) +
        hydrogenic1s ζ q.2 * (hydrogenic1s ζ p.1 - hydrogenic1s ζ q.1) := by ring
  rw [hsplit]
  have ha : |hydrogenic1s ζ p.1 * (hydrogenic1s ζ p.2 - hydrogenic1s ζ q.2)| ≤
      c * (c * ζ * dist p q) := by
    rw [abs_mul, abs_of_pos hp1]
    refine mul_le_mul hp1c (h2.trans ?_) (abs_nonneg _) hc
    exact mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hb : |hydrogenic1s ζ q.2 * (hydrogenic1s ζ p.1 - hydrogenic1s ζ q.1)| ≤
      c * (c * ζ * dist p q) := by
    rw [abs_mul, abs_of_pos hq2]
    refine mul_le_mul hq2c (h1.trans ?_) (abs_nonneg _) hc
    exact mul_le_mul_of_nonneg_left hd1 (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ c * (c * ζ * dist p q) + c * (c * ζ * dist p q) := add_le_add ha hb
    _ = 2 * c ^ 2 * ζ * dist p q := by ring

private theorem am56g_sq (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hydrogenicProduct ζ p ^ 2 = hydrogenic1s ζ p.1 ^ 2 * hydrogenic1s ζ p.2 ^ 2 := by
  unfold hydrogenicProduct; ring

/-- Normalization of the product state: `∫ Ψ_ζ² = 1`. -/
theorem hydrogenicProduct_normalized (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ p, hydrogenicProduct ζ p ^ 2 = 1 := by
  simp_rw [am56g_sq]
  rw [Measure.volume_eq_prod]
  refine (integral_prod_mul (fun x => hydrogenic1s ζ x ^ 2) (fun y => hydrogenic1s ζ y ^ 2)).trans ?_
  rw [hydrogenic1s_normalized ζ hζ, one_mul]

private theorem am56g_kin (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (twoElectronKineticDensity (hydrogenicProduct ζ)) ∧
      ∫ p, twoElectronKineticDensity (hydrogenicProduct ζ) p = ζ ^ 2 := by
  obtain ⟨hK, hKv⟩ := am56g_kin_int ζ hζ
  have hN := am56g_norm_int ζ hζ
  have hfun : twoElectronKineticDensity (hydrogenicProduct ζ) =
      fun p => 1 / 2 * (‖fderiv ℝ (hydrogenic1s ζ) p.1‖ ^ 2 * hydrogenic1s ζ p.2 ^ 2 +
        hydrogenic1s ζ p.1 ^ 2 * ‖fderiv ℝ (hydrogenic1s ζ) p.2‖ ^ 2) :=
    funext (am56g_kin_density ζ hζ)
  have hI1 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ‖fderiv ℝ (hydrogenic1s ζ) p.1‖ ^ 2 * hydrogenic1s ζ p.2 ^ 2) := hK.mul_prod hN
  have hI2 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenic1s ζ p.1 ^ 2 * ‖fderiv ℝ (hydrogenic1s ζ) p.2‖ ^ 2) := hN.mul_prod hK
  rw [hfun]
  refine ⟨(hI1.add hI2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hI1 hI2, Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x => ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2)
      (fun y => hydrogenic1s ζ y ^ 2),
    integral_prod_mul (fun x => hydrogenic1s ζ x ^ 2)
      (fun y => ‖fderiv ℝ (hydrogenic1s ζ) y‖ ^ 2), hKv, hydrogenic1s_normalized ζ hζ]
  ring

private theorem am56g_nuc1 (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.1‖) ∧
      ∫ p, hydrogenicProduct ζ p ^ 2 / ‖p.1‖ = ζ := by
  obtain ⟨hU, hUv⟩ := am56g_nuc_int ζ hζ
  have hN := am56g_norm_int ζ hζ
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.1‖) =
      fun p => hydrogenic1s ζ p.1 ^ 2 / ‖p.1‖ * hydrogenic1s ζ p.2 ^ 2 := by
    funext p; rw [am56g_sq]; ring
  rw [hfun]
  refine ⟨hU.mul_prod hN, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (integral_prod_mul (fun x => hydrogenic1s ζ x ^ 2 / ‖x‖)
    (fun y => hydrogenic1s ζ y ^ 2)).trans ?_
  rw [hUv, hydrogenic1s_normalized ζ hζ, mul_one]

private theorem am56g_nuc2 (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.2‖) ∧
      ∫ p, hydrogenicProduct ζ p ^ 2 / ‖p.2‖ = ζ := by
  obtain ⟨hU, hUv⟩ := am56g_nuc_int ζ hζ
  have hN := am56g_norm_int ζ hζ
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.2‖) =
      fun p => hydrogenic1s ζ p.1 ^ 2 * (hydrogenic1s ζ p.2 ^ 2 / ‖p.2‖) := by
    funext p; rw [am56g_sq]; ring
  rw [hfun]
  refine ⟨hN.mul_prod hU, ?_⟩
  rw [Measure.volume_eq_prod]
  refine (integral_prod_mul (fun x => hydrogenic1s ζ x ^ 2)
    (fun y => hydrogenic1s ζ y ^ 2 / ‖y‖)).trans ?_
  rw [hUv, hydrogenic1s_normalized ζ hζ, one_mul]

private theorem am56g_rep (ζ : ℝ) (hζ : 0 < ζ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.1 - p.2‖) ∧
      ∫ p, hydrogenicProduct ζ p ^ 2 / ‖p.1 - p.2‖ = 5 / 8 * ζ := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      hydrogenicProduct ζ p ^ 2 / ‖p.1 - p.2‖) =
      fun p => hydrogenic1s ζ p.1 ^ 2 * hydrogenic1s ζ p.2 ^ 2 / ‖p.1 - p.2‖ := by
    funext p; rw [am56g_sq]
  rw [hfun]
  have hc := am56g_cont ζ
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        hydrogenic1s ζ p.1 ^ 2 * hydrogenic1s ζ p.2 ^ 2 / ‖p.1 - p.2‖)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.div ?_ ?_
    · exact (((hc.comp continuous_fst).pow 2).mul ((hc.comp continuous_snd).pow 2)).measurable
    · exact (continuous_fst.sub continuous_snd).norm.measurable
  have hsec : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      Integrable (fun y => hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖) := by
    have h0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    have hV : Integrable (fun y => hydrogenic1s ζ y ^ 2 / ‖x - y‖) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [hydrogenic1s_potential ζ hζ x hx]
      exact (am56g_pot_pos ζ hζ x hx).ne'
    have hfx : (fun y => hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖) =
        fun y => hydrogenic1s ζ x ^ 2 * (hydrogenic1s ζ y ^ 2 / ‖x - y‖) := by
      funext y; ring
    rw [hfx]
    exact hV.const_mul _
  have hrep := helium_electron_repulsion ζ hζ
  have hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        hydrogenic1s ζ p.1 ^ 2 * hydrogenic1s ζ p.2 ^ 2 / ‖p.1 - p.2‖)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨hsec, ?_⟩
    have hnorm : (fun x : EuclideanSpace ℝ (Fin 3) =>
        ∫ y, ‖hydrogenic1s ζ (x, y).1 ^ 2 * hydrogenic1s ζ (x, y).2 ^ 2 /
          ‖(x, y).1 - (x, y).2‖‖) =
        fun x => ∫ y, hydrogenic1s ζ x ^ 2 * hydrogenic1s ζ y ^ 2 / ‖x - y‖ := by
      funext x
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      exact Real.norm_of_nonneg (by positivity)
    rw [hnorm]
    refine Integrable.of_integral_ne_zero ?_
    rw [hrep]; positivity
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  exact hrep

/-- **The product state is admissible** for `ζ > 0`. -/
theorem hydrogenicProduct_admissible (ζ : ℝ) (hζ : 0 < ζ) :
    HeliumAdmissible (hydrogenicProduct ζ) :=
  ⟨hydrogenicProduct_lipschitz ζ hζ, hydrogenicProduct_normalized ζ hζ, (am56g_kin ζ hζ).1,
    (am56g_nuc1 ζ hζ).1, (am56g_nuc2 ζ hζ).1, (am56g_rep ζ hζ).1⟩

/-- **Six-dimensional reduction.** The energy of the product state equals the AM-56 model
energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem heliumEnergy_hydrogenicProduct (Z ζ : ℝ) (hζ : 0 < ζ) :
    heliumEnergy Z (hydrogenicProduct ζ) = heliumTrialEnergy Z ζ := by
  unfold heliumEnergy
  rw [(am56g_kin ζ hζ).2, (am56g_nuc1 ζ hζ).2, (am56g_nuc2 ζ hζ).2, (am56g_rep ζ hζ).2,
    heliumTrialEnergy]
  ring

/-- **Variational bound (Rayleigh–Ritz, quadratic-form version).** For every `ζ > 0` the
ground energy is at most the trial energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem heliumGroundEnergy_le_trial (Z ζ : ℝ) (hζ : 0 < ζ) :
    heliumGroundEnergy Z ≤ (heliumTrialEnergy Z ζ : EReal) := by
  rw [← heliumEnergy_hydrogenicProduct Z ζ hζ]
  exact iInf₂_le (hydrogenicProduct ζ) (hydrogenicProduct_admissible ζ hζ)

/-- **Effective-charge bound.** For `Z > 5/16`, `E₀(Z) ≤ −(Z − 5/16)²`. -/
theorem heliumGroundEnergy_le (Z : ℝ) (hZ : 5 / 16 < Z) :
    heliumGroundEnergy Z ≤ ((-(Z - 5 / 16) ^ 2 : ℝ) : EReal) := by
  rw [← (helium_variational_charge Z).2.2]
  exact heliumGroundEnergy_le_trial Z (Z - 5 / 16) (by linarith)

/-- **Helium.** `E₀(2) ≤ −729/256` Hartree. -/
theorem helium_groundEnergy_le_derived :
    heliumGroundEnergy 2 ≤ ((-(729 / 256) : ℝ) : EReal) := by
  have h := heliumGroundEnergy_le 2 (by norm_num)
  norm_num at h ⊢
  exact h

/-- **AM-56.3's hypothesis, discharged.** Any real `E₀` not above the variational ground
energy of helium satisfies `hVariational`, so `helium_ground_energy_le` gives
`E₀ ≤ −729/256`. -/
theorem helium_variational_hypothesis {E₀ : ℝ} (hE₀ : (E₀ : EReal) ≤ heliumGroundEnergy 2) :
    ∀ ζ, 0 < ζ → E₀ ≤ heliumTrialEnergy 2 ζ := fun ζ hζ =>
  EReal.coe_le_coe_iff.mp (hE₀.trans (heliumGroundEnergy_le_trial 2 ζ hζ))

/-- `E₀ ≤ −729/256` for every real `E₀ ≤ E₀(2)`, through AM-56.3. -/
theorem helium_ground_energy_le_of_variational {E₀ : ℝ}
    (hE₀ : (E₀ : EReal) ≤ heliumGroundEnergy 2) : E₀ ≤ -(729 / 256) :=
  helium_ground_energy_le (helium_variational_hypothesis hE₀)

end Coelestis.AMOPhysics
