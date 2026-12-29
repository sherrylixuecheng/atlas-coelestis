import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# EA-63 · Rayleigh surface-wave speed from the secular equation (EA-?? · proposed)

Setting and assumptions: a homogeneous isotropic linear-elastic half-space with longitudinal
speed `c_L > 0` and transverse speed `c_T = κ c_L`, `0 < κ < 1`, so `κ² ∈ (0, 1)`. Write
`ξ = c_R² / c_T²` for the squared surface-wave speed in units of `c_T²`.
Version: assumption-based. The traction-free condition for a wave decaying into the solid,
`(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))` for `0 < ξ < 1`, is the starting point; its derivation from
the half-space wave equations is a separate proposition and is not proved here. The squared
(rationalized) form is the cubic `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`.
Results: (i) `R` has exactly one root in `(0, 1)`; (ii) on `(0, 1)` a root of `R` is the same as
a solution of the unsquared secular equation; (iii) with `c_T = κ c_L` there is exactly one
speed `c_R` with `0 < c_R < c_T` and `R(c_R² / c_T²) = 0`, and `c_T < c_L`.
The hypothesis `0 < κ²` is the physical range; the algebra below only uses `κ² < 1`.
Proof sketch: `R(0) = −16(1 − κ²) < 0 < 1 = R(1)` gives a root by the intermediate value
theorem. Uniqueness is strict concavity (`R'' = 6ξ − 16 < 0` on `(0, 1)`) in divided-difference
form: for roots `r₁ < r₂ < 1`, `(r₂ − r₁)((1 − r₂)(1 − r₁)(7 − r₁ − r₂) + 1)
= (1 − r₁)R(r₂) − (1 − r₂)R(r₁) = 0`, impossible. Squaring uses
`(2 − ξ)⁴ − 16(1 − ξ)(1 − κ²ξ) = ξ R(ξ)` with `ξ > 0` and both sides nonnegative.
Not covered: the derivation of the secular equation from the Navier equations with a
traction-free surface, the displacement field, roots outside `(0, 1)` (leaky waves), and
anisotropic or layered media.
Source: Lord Rayleigh, "On waves propagated along the plane surface of an elastic solid",
Proc. London Math. Soc. s1-17 (1885) 4–11, DOI 10.1112/plms/s1-17.1.4.
Catalogue id: EA-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Squared Rayleigh function `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`. The argument `κ2`
stands for `κ² = c_T² / c_L²` and `ξ` for `c_R² / c_T²`. -/
noncomputable def rayleighCubic (κ2 ξ : ℝ) : ℝ :=
  ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)

/-- Two roots `r₁ < r₂` of `R` in `(0, 1)` are impossible: strict concavity of `R` on `(0, 1)`,
written as the divided-difference identity with the third node `1`, where `R(1) = 1`. -/
private lemma rayleighCubic_no_two_roots (κ2 r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hr₂ : r₂ < 1) (hR₁ : rayleighCubic κ2 r₁ = 0) (hR₂ : rayleighCubic κ2 r₂ = 0) : False := by
  unfold rayleighCubic at hR₁ hR₂
  have hKey : (r₂ - r₁) * ((1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) + 1) = 0 := by
    linear_combination (1 - r₁) * hR₂ - (1 - r₂) * hR₁
  have hd : 0 < r₂ - r₁ := by linarith
  have hBr : 0 < (1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) := by
    have h2 : 0 < 1 - r₂ := by linarith
    have h3 : 0 < 1 - r₁ := by linarith
    have h4 : 0 < 7 - r₁ - r₂ := by linarith
    exact mul_pos (mul_pos h2 h3) h4
  have hPos : 0 < (r₂ - r₁) * ((1 - r₂) * (1 - r₁) * (7 - r₁ - r₂) + 1) :=
    mul_pos hd (by linarith)
  linarith

/-- (i) For `κ² ∈ (0, 1)` the squared Rayleigh function has exactly one root in `(0, 1)`. -/
theorem rayleigh_existsUnique_root (κ2 : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! ξ : ℝ, ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighCubic κ2 ξ = 0 := by
  have hCont : ContinuousOn (rayleighCubic κ2) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun ξ : ℝ =>
      ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)).continuousOn
  have hR0 : rayleighCubic κ2 0 = -16 * (1 - κ2) := by
    unfold rayleighCubic
    ring
  have hR1 : rayleighCubic κ2 1 = 1 := by
    unfold rayleighCubic
    ring
  have hZero : (0 : ℝ) ∈ Set.Ioo (rayleighCubic κ2 0) (rayleighCubic κ2 1) := by
    rw [hR0, hR1]
    exact ⟨by linarith [hκ.2], one_pos⟩
  obtain ⟨ξ, hξ, hRξ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hCont hZero
  refine ⟨ξ, ⟨hξ, hRξ⟩, ?_⟩
  rintro η ⟨hη, hRη⟩
  rcases lt_trichotomy η ξ with hlt | heq | hgt
  · exact (rayleighCubic_no_two_roots κ2 η ξ hη.1 hlt hξ.2 hRη hRξ).elim
  · exact heq
  · exact (rayleighCubic_no_two_roots κ2 ξ η hξ.1 hgt hη.2 hRξ hRη).elim

/-- (ii) On `(0, 1)`, a root of the squared Rayleigh function is exactly a solution of the
unsquared secular equation `(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))`. -/
theorem rayleigh_secular_iff (κ2 ξ : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    rayleighCubic κ2 ξ = 0 ↔ (2 - ξ) ^ 2 = 4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) := by
  obtain ⟨_, hκ1⟩ := hκ
  obtain ⟨hξ0, hξ1⟩ := hξ
  have hP : 0 ≤ (1 - ξ) * (1 - κ2 * ξ) := by
    have h1 : 0 ≤ 1 - ξ := by linarith
    have h2 : 0 ≤ 1 - κ2 * ξ := by nlinarith [mul_lt_mul_of_pos_right hκ1 hξ0]
    exact mul_nonneg h1 h2
  have hSq : Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) ^ 2 = (1 - ξ) * (1 - κ2 * ξ) :=
    Real.sq_sqrt hP
  have hId : (2 - ξ) ^ 4 - 16 * ((1 - ξ) * (1 - κ2 * ξ)) = ξ * rayleighCubic κ2 ξ := by
    unfold rayleighCubic
    ring
  constructor
  · intro hR
    have hFour : ((2 - ξ) ^ 2) ^ 2 = (4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ))) ^ 2 := by
      linear_combination hId + ξ * hR - 16 * hSq
    exact (pow_left_inj₀ (sq_nonneg _) (by positivity) two_ne_zero).mp hFour
  · intro hEq
    have hFour : ((2 - ξ) ^ 2) ^ 2 = (4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ))) ^ 2 := by
      rw [hEq]
    have hProd : ξ * rayleighCubic κ2 ξ = 0 := by
      linear_combination hFour - hId + 16 * hSq
    rcases mul_eq_zero.mp hProd with h | h
    · linarith
    · exact h

/-- (iii) With `c_T = κ c_L`, `0 < κ < 1`, `c_L > 0`: `c_T < c_L`, and there is exactly one speed
`c_R` with `0 < c_R < c_T` whose ratio `ξ = c_R² / c_T²` is a root of the squared Rayleigh
function; hence `0 < c_R < c_T < c_L`. -/
theorem rayleigh_speed_order (κ cL cT : ℝ) (hκpos : 0 < κ) (hκlt : κ < 1) (hcL : 0 < cL)
    (hcT : cT = κ * cL) :
    cT < cL ∧ ∃! cR : ℝ, 0 < cR ∧ cR < cT ∧ rayleighCubic (κ ^ 2) (cR ^ 2 / cT ^ 2) = 0 := by
  have hcTpos : 0 < cT := by
    rw [hcT]
    exact mul_pos hκpos hcL
  have hcT0 : cT ≠ 0 := hcTpos.ne'
  have hκ2 : κ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hκpos 2, by nlinarith⟩
  refine ⟨by rw [hcT]; nlinarith [mul_lt_mul_of_pos_right hκlt hcL], ?_⟩
  obtain ⟨ξ, ⟨hξ, hRξ⟩, hUniq⟩ := rayleigh_existsUnique_root (κ ^ 2) hκ2
  have hsξ : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ.1
  have hsξ1 : Real.sqrt ξ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hξ.2
  have hRatio : (cT * Real.sqrt ξ) ^ 2 / cT ^ 2 = ξ := by
    rw [mul_pow, Real.sq_sqrt hξ.1.le]
    exact mul_div_cancel_left₀ ξ (pow_ne_zero 2 hcT0)
  refine ⟨cT * Real.sqrt ξ, ⟨mul_pos hcTpos hsξ, ?_, by rw [hRatio]; exact hRξ⟩, ?_⟩
  · calc cT * Real.sqrt ξ < cT * 1 := mul_lt_mul_of_pos_left hsξ1 hcTpos
      _ = cT := mul_one cT
  · rintro y ⟨hy0, hyT, hRy⟩
    have hyRatio : y ^ 2 / cT ^ 2 = (y / cT) ^ 2 := (div_pow y cT 2).symm
    have hq0 : 0 < y / cT := div_pos hy0 hcTpos
    have hq1 : y / cT < 1 := (div_lt_one hcTpos).mpr hyT
    have hMem : y ^ 2 / cT ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hyRatio]
      exact ⟨pow_pos hq0 2, by nlinarith⟩
    have hEq : y ^ 2 / cT ^ 2 = ξ := hUniq _ ⟨hMem, hRy⟩
    rw [← hEq, hyRatio, Real.sqrt_sq hq0.le]
    exact (mul_div_cancel₀ y hcT0).symm

end Coelestis.Elasticity

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## EA-63.4–EA-63.7 · The secular equation derived from the Navier equations

**Theory.** Rayleigh (1885): a homogeneous isotropic elastic half-space `z > 0` with Lamé
constants `λ`, `μ` and density `ρ` carries a surface wave `u = ∇φ + ∇×(ψ ŷ)` built from a
P potential `φ = A e^{−kaz} cos k(x − ct)` and an SV potential `ψ = B e^{−kbz} sin k(x − ct)` that
decay into the solid. Such a field solves the plane-strain Navier equations
`ρ ü = (λ + 2μ) ∇(∇·u) − μ ∇×∇×u` when `(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, and its
surface `z = 0` is traction-free (`σ_xz = σ_zz = 0`) for some `(A, B) ≠ 0` iff
`(2 − ξ)² = 4ab` with `ξ = ρc²/μ = c²/c_T²`, which for `a = √(1 − κ²ξ)`, `b = √(1 − ξ)`,
`κ² = μ/(λ + 2μ) = c_T²/c_L²` is the secular equation of EA-63.2. Together with EA-63.1, for every
wavenumber `k > 0` there is exactly one speed `0 < c < c_T = √(μ/ρ)` that carries such a wave.

**Setting and assumptions** (explicit hypotheses). Displacement `(u, w)(t, x, z)` in the `x`-`z`
plane, solid `z > 0`, free surface `z = 0`. The Navier equations are imposed at every point with
`z > 0`, written with iterated one-variable derivatives (`PlaneNavierHalfSpace`); the traction-free
condition uses the first derivatives of the field at `z = 0` (`TractionFreeSurface`). For the
existence statements `μ > 0`, `ρ > 0`, `λ + μ > 0` (so `c_T < c_L`), `k > 0`, and the decay rates
are the positive roots `a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)`.

**Version.** The normal-mode (Ansatz) derivation: the field is the potential representation with
exponentially decaying amplitudes. It is not shown that every decaying
solution of the Navier equations with a free surface has this form.

**Not covered.** Leaky waves (`c ≥ c_T`), anisotropic or layered media, the energy and depth
profile of the wave beyond the formula for the field.

Catalogue ids EA-63.4–EA-63.7. Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.Elasticity

/-- Plane-strain Navier equations in the half-space `z > 0`:
`ρ u_tt = (λ + 2μ) u_xx + μ u_zz + (λ + μ) w_xz` and
`ρ w_tt = μ w_xx + (λ + 2μ) w_zz + (λ + μ) u_xz` for the displacement `(u, w)(t, x, z)`. -/
def PlaneNavierHalfSpace (lam mu rho : ℝ) (u w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x z : ℝ, 0 < z →
    rho * deriv (fun τ => deriv (fun τ' => u τ' x z) τ) t =
        (lam + 2 * mu) * deriv (fun ξ => deriv (fun ξ' => u t ξ' z) ξ) x +
          mu * deriv (fun ζ => deriv (fun ζ' => u t x ζ') ζ) z +
          (lam + mu) * deriv (fun ξ => deriv (fun ζ => w t ξ ζ) z) x ∧
      rho * deriv (fun τ => deriv (fun τ' => w τ' x z) τ) t =
        mu * deriv (fun ξ => deriv (fun ξ' => w t ξ' z) ξ) x +
          (lam + 2 * mu) * deriv (fun ζ => deriv (fun ζ' => w t x ζ') ζ) z +
          (lam + mu) * deriv (fun ξ => deriv (fun ζ => u t ξ ζ) z) x

/-- The surface `z = 0` is traction-free: `σ_xz = μ (u_z + w_x) = 0` and
`σ_zz = λ u_x + (λ + 2μ) w_z = 0` there. -/
def TractionFreeSurface (lam mu : ℝ) (u w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, mu * (deriv (fun ζ => u t x ζ) 0 + deriv (fun ξ => w t ξ 0) x) = 0 ∧
    lam * deriv (fun ξ => u t ξ 0) x + (lam + 2 * mu) * deriv (fun ζ => w t x ζ) 0 = 0

/-- Horizontal displacement `u = ∂ₓφ − ∂_zψ` of the potentials `φ = A e^{−kaz} cos k(x − ct)`,
`ψ = B e^{−kbz} sin k(x − ct)`. -/
noncomputable def rayleighU (k c a b A B : ℝ) (t x z : ℝ) : ℝ :=
  (-(k * A) * Real.exp (-(k * a * z)) + k * b * B * Real.exp (-(k * b * z))) *
    Real.sin (k * (x - c * t))

/-- Vertical displacement `w = ∂_zφ + ∂ₓψ` of the same potentials. -/
noncomputable def rayleighW (k c a b A B : ℝ) (t x z : ℝ) : ℝ :=
  (-(k * a * A) * Real.exp (-(k * a * z)) + k * B * Real.exp (-(k * b * z))) *
    Real.cos (k * (x - c * t))

/-! ### Derivatives of the potential field -/

private lemma d_sin_x (p k c t x : ℝ) :
    deriv (fun ξ => p * Real.sin (k * (ξ - c * t))) x = p * k * Real.cos (k * (x - c * t)) := by
  have h : HasDerivAt (fun ξ => k * (ξ - c * t)) (k * 1) x :=
    ((hasDerivAt_id' x).sub_const (c * t)).const_mul k
  exact ((h.sin).const_mul p).deriv.trans (by ring)

private lemma d_cos_x (p k c t x : ℝ) :
    deriv (fun ξ => p * Real.cos (k * (ξ - c * t))) x = -(p * k) * Real.sin (k * (x - c * t)) := by
  have h : HasDerivAt (fun ξ => k * (ξ - c * t)) (k * 1) x :=
    ((hasDerivAt_id' x).sub_const (c * t)).const_mul k
  exact ((h.cos).const_mul p).deriv.trans (by ring)

private lemma d_sin_t (p k c x t : ℝ) :
    deriv (fun τ => p * Real.sin (k * (x - c * τ))) t =
      -(p * k * c) * Real.cos (k * (x - c * t)) := by
  have h : HasDerivAt (fun τ => k * (x - c * τ)) (k * -(c * 1)) t :=
    (((hasDerivAt_id' t).const_mul c).const_sub x).const_mul k
  exact ((h.sin).const_mul p).deriv.trans (by ring)

private lemma d_cos_t (p k c x t : ℝ) :
    deriv (fun τ => p * Real.cos (k * (x - c * τ))) t =
      p * k * c * Real.sin (k * (x - c * t)) := by
  have h : HasDerivAt (fun τ => k * (x - c * τ)) (k * -(c * 1)) t :=
    (((hasDerivAt_id' t).const_mul c).const_sub x).const_mul k
  exact ((h.cos).const_mul p).deriv.trans (by ring)

private lemma d_prof (p q k a b s z : ℝ) :
    deriv (fun ζ => (p * Real.exp (-(k * a * ζ)) + q * Real.exp (-(k * b * ζ))) * s) z =
      (-(k * a) * p * Real.exp (-(k * a * z)) + -(k * b) * q * Real.exp (-(k * b * z))) * s := by
  have ha : HasDerivAt (fun ζ => -(k * a * ζ)) (-(k * a * 1)) z :=
    ((hasDerivAt_id' z).const_mul (k * a)).neg
  have hb : HasDerivAt (fun ζ => -(k * b * ζ)) (-(k * b * 1)) z :=
    ((hasDerivAt_id' z).const_mul (k * b)).neg
  exact ((((ha.exp).const_mul p).add ((hb.exp).const_mul q)).mul_const s).deriv.trans (by ring)

/-- **The decaying P/SV potential field solves the Navier equations** (EA-63.4). If
`(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, the displacement built from
`φ = A e^{−kaz} cos k(x − ct)` and `ψ = B e^{−kbz} sin k(x − ct)` satisfies the plane-strain Navier
equations. -/
theorem rayleigh_ansatz_navier (lam mu rho k c a b A B : ℝ)
    (ha : (lam + 2 * mu) * (1 - a ^ 2) = rho * c ^ 2) (hb : mu * (1 - b ^ 2) = rho * c ^ 2) :
    PlaneNavierHalfSpace lam mu rho (rayleighU k c a b A B) (rayleighW k c a b A B) := by
  intro t x z _
  simp only [rayleighU, rayleighW, d_sin_t, d_cos_t, d_sin_x, d_cos_x, d_prof]
  constructor
  · linear_combination
      (-(k ^ 3) * A * Real.exp (-(k * a * z)) * Real.sin (k * (x - c * t))) * ha +
      (k ^ 3 * b * B * Real.exp (-(k * b * z)) * Real.sin (k * (x - c * t))) * hb
  · linear_combination
      (-(k ^ 3) * a * A * Real.exp (-(k * a * z)) * Real.cos (k * (x - c * t))) * ha +
      (k ^ 3 * B * Real.exp (-(k * b * z)) * Real.cos (k * (x - c * t))) * hb

/-- The two surface tractions of the potential field. -/
private lemma rayleigh_tractions (lam mu k c a b A B t x : ℝ) :
    mu * (deriv (fun ζ => rayleighU k c a b A B t x ζ) 0 +
        deriv (fun ξ => rayleighW k c a b A B t ξ 0) x) =
      mu * k ^ 2 * (2 * a * A - (1 + b ^ 2) * B) * Real.sin (k * (x - c * t)) ∧
    lam * deriv (fun ξ => rayleighU k c a b A B t ξ 0) x +
        (lam + 2 * mu) * deriv (fun ζ => rayleighW k c a b A B t x ζ) 0 =
      k ^ 2 * (A * ((lam + 2 * mu) * a ^ 2 - lam) - 2 * mu * b * B) *
        Real.cos (k * (x - c * t)) := by
  simp only [rayleighU, rayleighW, d_sin_x, d_cos_x, d_prof, mul_zero, neg_zero, Real.exp_zero]
  constructor <;> ring

/-- **Traction-free surface iff the secular equation** (EA-63.5). For `k ≠ 0`, `μ ≠ 0`, a decay
rate `a > 0` and a rate `b` with `(λ + 2μ)(1 − a²) = ρc²` and `μ(1 − b²) = ρc²`, some nonzero
amplitude pair `(A, B)` makes the surface `z = 0` of the potential field traction-free iff
`(2 − ρc²/μ)² = 4ab`. -/
theorem rayleigh_traction_free_iff (lam mu rho k c a b : ℝ) (hk : k ≠ 0) (hmu : mu ≠ 0)
    (ha0 : 0 < a)
    (ha : (lam + 2 * mu) * (1 - a ^ 2) = rho * c ^ 2) (hb : mu * (1 - b ^ 2) = rho * c ^ 2) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      TractionFreeSurface lam mu (rayleighU k c a b A B) (rayleighW k c a b A B)) ↔
      (2 - rho * c ^ 2 / mu) ^ 2 = 4 * a * b := by
  set X := rho * c ^ 2 / mu with hXdef
  have hmX : mu * X = rho * c ^ 2 := by rw [hXdef]; field_simp
  have hbX : b ^ 2 = 1 - X := by
    have h : mu * (b ^ 2 - (1 - X)) = 0 := by linear_combination -hb + hmX
    have h' := (mul_eq_zero.1 h).resolve_left hmu
    linarith
  have haX : (lam + 2 * mu) * a ^ 2 - lam = mu * (2 - X) := by linear_combination -ha + hmX
  constructor
  · rintro ⟨A, B, hAB, hT⟩
    have hT1 := (hT 0 (Real.pi / (2 * k))).1
    have hT2 := (hT 0 0).2
    rw [(rayleigh_tractions lam mu k c a b A B 0 _).1] at hT1
    rw [(rayleigh_tractions lam mu k c a b A B 0 _).2] at hT2
    have hθ : k * (Real.pi / (2 * k) - c * 0) = Real.pi / 2 := by
      rw [mul_zero, sub_zero, mul_div_assoc', mul_comm k Real.pi, mul_div_mul_right _ _ hk]
    rw [hθ, Real.sin_pi_div_two, mul_one] at hT1
    simp only [mul_zero, sub_self, Real.cos_zero, mul_one] at hT2
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    have e1 : 2 * a * A - (1 + b ^ 2) * B = 0 :=
      (mul_eq_zero.1 hT1).resolve_left (mul_ne_zero hmu hk2)
    have e2 : A * ((lam + 2 * mu) * a ^ 2 - lam) - 2 * mu * b * B = 0 :=
      (mul_eq_zero.1 hT2).resolve_left hk2
    rw [hbX] at e1
    rw [haX] at e2
    have e2' : (2 - X) * A - 2 * b * B = 0 := by
      have h : mu * ((2 - X) * A - 2 * b * B) = 0 := by linear_combination e2
      exact (mul_eq_zero.1 h).resolve_left hmu
    by_contra hdet
    have hd : (2 - X) ^ 2 - 4 * a * b ≠ 0 := sub_ne_zero.2 hdet
    have hA : ((2 - X) ^ 2 - 4 * a * b) * A = 0 := by
      linear_combination (2 - X) * e2' - 2 * b * e1
    have hB : ((2 - X) ^ 2 - 4 * a * b) * B = 0 := by
      linear_combination 2 * a * e2' - (2 - X) * e1
    rcases hAB with hA0 | hB0
    · exact hA0 ((mul_eq_zero.1 hA).resolve_left hd)
    · exact hB0 ((mul_eq_zero.1 hB).resolve_left hd)
  · intro hsec
    refine ⟨2 - X, 2 * a, Or.inr (by positivity), fun t x => ⟨?_, ?_⟩⟩
    · rw [(rayleigh_tractions lam mu k c a b (2 - X) (2 * a) t x).1]
      linear_combination (-2 * mu * k ^ 2 * a * Real.sin (k * (x - c * t))) * hbX
    · rw [(rayleigh_tractions lam mu k c a b (2 - X) (2 * a) t x).2]
      linear_combination (k ^ 2 * Real.cos (k * (x - c * t)) * (2 - X)) * haX +
        (k ^ 2 * Real.cos (k * (x - c * t)) * mu) * hsec

/-- **Rayleigh surface waves from the secular equation** (EA-63.6). For `μ, ρ > 0`, `λ + μ > 0`,
`k > 0` and a speed `0 < c < c_T = √(μ/ρ)`, with the decay rates
`a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)`: a nonzero potential field solving the Navier
equations with a traction-free surface exists iff `ξ = ρc²/μ` is a root of the rationalized
Rayleigh cubic with `κ² = μ/(λ + 2μ)`. -/
theorem rayleigh_surface_wave_iff (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho)
    (hlm : 0 < lam + mu) (hk : 0 < k) (hc0 : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace lam mu rho
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) ∧
      TractionFreeSurface lam mu
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)) ↔
      rayleighCubic (mu / (lam + 2 * mu)) (rho * c ^ 2 / mu) = 0 := by
  have hL : 0 < lam + 2 * mu := by linarith
  have hc2 : c ^ 2 < mu / rho := (Real.lt_sqrt hc0.le).1 hcT
  have hX0 : 0 < rho * c ^ 2 / mu := by positivity
  have hX1 : rho * c ^ 2 / mu < 1 := by
    rw [div_lt_one hmu]
    have := (lt_div_iff₀ hrho).1 hc2
    linarith
  have hκ : mu / (lam + 2 * mu) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hL]; linarith⟩
  have hκX : rho * c ^ 2 / (lam + 2 * mu) = mu / (lam + 2 * mu) * (rho * c ^ 2 / mu) := by
    field_simp
  have hκX1 : 0 < 1 - mu / (lam + 2 * mu) * (rho * c ^ 2 / mu) := by
    nlinarith [hκ.1, hκ.2, hX0, hX1]
  have ha2 : 0 < 1 - rho * c ^ 2 / (lam + 2 * mu) := by rw [hκX]; exact hκX1
  have hb2 : 0 < 1 - rho * c ^ 2 / mu := by linarith
  have ha0 : 0 < Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)) := Real.sqrt_pos.2 ha2
  have ha : (lam + 2 * mu) * (1 - Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)) ^ 2) =
      rho * c ^ 2 := by
    rw [Real.sq_sqrt ha2.le]; field_simp; ring
  have hb : mu * (1 - Real.sqrt (1 - rho * c ^ 2 / mu) ^ 2) = rho * c ^ 2 := by
    rw [Real.sq_sqrt hb2.le]; field_simp; ring
  have hab : 4 * Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)) * Real.sqrt (1 - rho * c ^ 2 / mu) =
      4 * Real.sqrt ((1 - rho * c ^ 2 / mu) *
        (1 - mu / (lam + 2 * mu) * (rho * c ^ 2 / mu))) := by
    rw [Real.sqrt_mul hb2.le, ← hκX]
    ring
  rw [rayleigh_secular_iff (mu / (lam + 2 * mu)) (rho * c ^ 2 / mu) hκ ⟨hX0, hX1⟩, ← hab,
    ← rayleigh_traction_free_iff lam mu rho k c _ _ hk.ne' hmu.ne' ha0 ha hb]
  constructor
  · rintro ⟨A, B, hAB, -, hT⟩
    exact ⟨A, B, hAB, hT⟩
  · rintro ⟨A, B, hAB, hT⟩
    exact ⟨A, B, hAB, rayleigh_ansatz_navier lam mu rho k c _ _ A B ha hb, hT⟩

/-- **Rayleigh surface wave: existence and uniqueness of the speed** (EA-63.7). In an isotropic
elastic half-space with `μ, ρ > 0` and `λ + μ > 0`, for every wavenumber `k > 0` there is exactly
one speed `0 < c < c_T = √(μ/ρ)` for which a nonzero decaying P/SV potential field with decay
rates `a = √(1 − ρc²/(λ + 2μ))`, `b = √(1 − ρc²/μ)` solves the Navier equations with a
traction-free surface. -/
theorem rayleigh_surface_wave (lam mu rho k : ℝ) (hmu : 0 < mu) (hrho : 0 < rho)
    (hlm : 0 < lam + mu) (hk : 0 < k) :
    ∃! c : ℝ, 0 < c ∧ c < Real.sqrt (mu / rho) ∧ ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace lam mu rho
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) ∧
      TractionFreeSurface lam mu
        (rayleighU k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B)
        (rayleighW k c (Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu)))
          (Real.sqrt (1 - rho * c ^ 2 / mu)) A B) := by
  have hL : 0 < lam + 2 * mu := by linarith
  have hκ : mu / (lam + 2 * mu) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hL]; linarith⟩
  obtain ⟨ξ, ⟨hξ, hR⟩, huniq⟩ := rayleigh_existsUnique_root (mu / (lam + 2 * mu)) hκ
  have hξ0 : 0 < mu * ξ / rho := by have := hξ.1; positivity
  set c₀ := Real.sqrt (mu * ξ / rho) with hc₀
  have hc₀sq : c₀ ^ 2 = mu * ξ / rho := Real.sq_sqrt hξ0.le
  have hc₀0 : 0 < c₀ := Real.sqrt_pos.2 hξ0
  have hc₀X : rho * c₀ ^ 2 / mu = ξ := by rw [hc₀sq]; field_simp
  have hc₀T : c₀ < Real.sqrt (mu / rho) := by
    rw [hc₀]
    apply Real.sqrt_lt_sqrt hξ0.le
    rw [div_lt_div_iff_of_pos_right hrho]
    nlinarith [hξ.2]
  refine ⟨c₀, ⟨hc₀0, hc₀T, (rayleigh_surface_wave_iff lam mu rho k c₀ hmu hrho hlm hk hc₀0
    hc₀T).2 (by rw [hc₀X]; exact hR)⟩, ?_⟩
  rintro c ⟨hc0, hcT, hex⟩
  have hRc := (rayleigh_surface_wave_iff lam mu rho k c hmu hrho hlm hk hc0 hcT).1 hex
  have hc2 : c ^ 2 < mu / rho := (Real.lt_sqrt hc0.le).1 hcT
  have hX0 : 0 < rho * c ^ 2 / mu := by positivity
  have hX1 : rho * c ^ 2 / mu < 1 := by
    rw [div_lt_one hmu]
    have := (lt_div_iff₀ hrho).1 hc2
    linarith
  have hXξ : rho * c ^ 2 / mu = ξ := huniq _ ⟨⟨hX0, hX1⟩, hRc⟩
  have hcsq : c ^ 2 = mu * ξ / rho := by rw [← hXξ]; field_simp
  rw [hc₀, ← hcsq, Real.sqrt_sq hc0.le]

end Coelestis.Elasticity
