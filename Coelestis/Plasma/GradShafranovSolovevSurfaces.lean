import Coelestis.Plasma.GradShafranovLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# PL-11 · A polynomial Grad–Shafranov equilibrium with closed flux levels

The flux ψ(R,Z) = a(R²−R₀²)² + bR²Z² has Grad–Shafranov operator
(8a+2b)R². It solves the scalar equation with constant toroidal profile
and a linear pressure profile of slope −(8a+2b)/μ. For positive a and b,
the map (R,Z) ↦ (R²−R₀²,RZ) turns a positive-radius flux level into the
ellipse a u²+b v²=ℓ. For ℓ<aR₀⁴ the whole ellipse lies in the range
of the map, and the inverse maps it to a compact meridional level.

This is an explicit Solov’ev-type family. The general free-boundary
equilibrium problem and regularity at the geometric axis are separate.
Catalogue id: PL-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

/-- A polynomial axisymmetric flux with constant toroidal profile. -/
def solovevFlux (a b R₀ R Z : ℝ) : ℝ :=
  a * (R ^ 2 - R₀ ^ 2) ^ 2 + b * R ^ 2 * Z ^ 2

/-- The polynomial flux operator uses the actual coordinate derivatives. -/
theorem solovev_flux_operator (a b R₀ R Z : ℝ) (hR : 0 < R) :
    gradShafranovOperator R (deriv (fun r => solovevFlux a b R₀ r Z) R)
      (deriv (deriv (fun r => solovevFlux a b R₀ r Z)) R)
      (deriv (deriv (solovevFlux a b R₀ R)) Z) = (8 * a + 2 * b) * R ^ 2 := by
  have hRadial (r : ℝ) :
      deriv (fun x => solovevFlux a b R₀ x Z) r = 4 * a * r * (r ^ 2 - R₀ ^ 2) + 2 * b * r * Z ^ 2 := by
    have hPower := hasDerivAt_pow 2 r
    have h := (((hPower.sub_const (R₀ ^ 2)).pow 2).const_mul a).add
      ((hPower.const_mul b).mul_const (Z ^ 2))
    unfold solovevFlux
    exact (h.congr_deriv (by norm_num <;> ring)).deriv
  have hSecondR :
      deriv (deriv (fun r => solovevFlux a b R₀ r Z)) R =
        4 * a * (3 * R ^ 2 - R₀ ^ 2) + 2 * b * Z ^ 2 := by
    rw [show deriv (fun r => solovevFlux a b R₀ r Z) =
      fun r => 4 * a * r * (r ^ 2 - R₀ ^ 2) + 2 * b * r * Z ^ 2 from funext hRadial]
    have hId := hasDerivAt_id' R
    have h := (((hId.const_mul (4 * a)).mul ((hId.pow 2).sub_const (R₀ ^ 2)))).add
      ((hId.const_mul (2 * b)).mul_const (Z ^ 2))
    exact (h.congr_deriv (by norm_num <;> ring)).deriv
  have hVert (z : ℝ) : deriv (solovevFlux a b R₀ R) z = 2 * b * R ^ 2 * z := by
    have h := ((hasDerivAt_pow 2 z).const_mul (b * R ^ 2)).const_add
      (a * (R ^ 2 - R₀ ^ 2) ^ 2)
    exact (h.congr_deriv (by norm_num <;> ring)).deriv
  have hSecondZ : deriv (deriv (solovevFlux a b R₀ R)) Z = 2 * b * R ^ 2 := by
    rw [show deriv (solovevFlux a b R₀ R) = fun z => 2 * b * R ^ 2 * z from funext hVert]
    simpa using ((hasDerivAt_id' Z).const_mul (2 * b * R ^ 2)).deriv
  rw [hSecondR, hSecondZ, hRadial, gradShafranovOperator]
  field_simp [hR.ne'] <;> ring

/-- The flux solves the scalar equilibrium with a constant toroidal profile and linear pressure. -/
theorem solovev_flux_scalar_equilibrium (a b R₀ R Z μ p₀ : ℝ)
    (hR : 0 < R) (hμ : 0 < μ) :
    gradShafranovOperator R (deriv (fun r => solovevFlux a b R₀ r Z) R)
      (deriv (deriv (fun r => solovevFlux a b R₀ r Z)) R)
      (deriv (deriv (solovevFlux a b R₀ R)) Z) +
      μ * R ^ 2 * (deriv (fun ψ => p₀ - (8 * a + 2 * b) / μ * ψ)
        (solovevFlux a b R₀ R Z)) = 0 := by
  have hPressure (x : ℝ) :
      deriv (fun ψ : ℝ => p₀ - (8 * a + 2 * b) / μ * ψ) x = -((8 * a + 2 * b) / μ) := by
    simpa using (((hasDerivAt_id' x).const_mul ((8 * a + 2 * b) / μ)).const_sub p₀).deriv
  rw [solovev_flux_operator a b R₀ R Z hR, hPressure]
  field_simp [hμ.ne'] <;> ring

/-- Coordinates in which the flux levels are literal plane ellipses. -/
def solovevEllipseCoords (R₀ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 ^ 2 - R₀ ^ 2, x.1 * x.2)


private theorem solovev_ellipse_positive_radius {a b R₀ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀) (hLevel : ℓ < a * R₀ ^ 4)
    (u : ℝ × ℝ) (hu : a * u.1 ^ 2 + b * u.2 ^ 2 = ℓ) : 0 < u.1 + R₀ ^ 2 := by
  have hUpper : u.1 ^ 2 < R₀ ^ 4 := by
    apply (mul_lt_mul_iff_right₀ ha).1
    exact (show a * u.1 ^ 2 ≤ ℓ by nlinarith only [hu, mul_nonneg hb.le (sq_nonneg u.2)]).trans_lt hLevel
  by_contra! h
  have hLower := pow_le_pow_left₀ (sq_nonneg R₀)
    (show R₀ ^ 2 ≤ -u.1 by linarith) 2
  nlinarith only [hLower, hUpper]

/-- Below the geometric-axis threshold, the entire ellipse corresponds to positive-radius flux points. -/
theorem solovev_flux_ellipse_bijection {a b R₀ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀) (hLevel : ℓ < a * R₀ ^ 4) :
    BijOn (solovevEllipseCoords R₀)
      {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ}
      {u : ℝ × ℝ | a * u.1 ^ 2 + b * u.2 ^ 2 = ℓ} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change a * (x.1 ^ 2 - R₀ ^ 2) ^ 2 + b * (x.1 * x.2) ^ 2 = ℓ
    rw [← hx.2]
    unfold solovevFlux
    ring
  · intro x hx y hy he
    have h₁ : x.1 ^ 2 - R₀ ^ 2 = y.1 ^ 2 - R₀ ^ 2 := congrArg Prod.fst he
    have h₂ : x.1 * x.2 = y.1 * y.2 := congrArg Prod.snd he
    have hR : x.1 = y.1 := by
      have hPos := add_pos hx.1 hy.1
      have hProduct : (x.1 - y.1) * (x.1 + y.1) = 0 := by nlinarith only [h₁]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right hPos.ne')
    apply Prod.ext hR
    have hPos : 0 < x.1 := hx.1
    rw [← hR] at h₂
    exact mul_left_cancel₀ hPos.ne' h₂
  · intro u hu
    let R := Real.sqrt (u.1 + R₀ ^ 2)
    let Z := u.2 / R
    have hRadicand := solovev_ellipse_positive_radius ha hb hR₀ hLevel u hu
    have hR : 0 < R := Real.sqrt_pos.2 hRadicand
    have hRSq : R ^ 2 = u.1 + R₀ ^ 2 := Real.sq_sqrt hRadicand.le
    have hV : R * Z = u.2 := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hR.ne']
    have hU : R ^ 2 - R₀ ^ 2 = u.1 := by linarith
    refine ⟨(R, Z), ⟨hR, ?_⟩, Prod.ext hU hV⟩
    change solovevFlux a b R₀ R Z = ℓ
    unfold solovevFlux
    rw [hU, mul_assoc, ← mul_pow, hV]
    exact hu

/-- These flux levels are compact in the meridional plane. -/
theorem solovev_flux_level_compact {a b R₀ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR₀ : 0 < R₀) (hLevel : ℓ < a * R₀ ^ 4) :
    IsCompact {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ} := by
  let ellipse := {u : ℝ × ℝ | a * u.1 ^ 2 + b * u.2 ^ 2 = ℓ}
  let level := {x : ℝ × ℝ | 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ}
  let f : ℝ × ℝ → ℝ × ℝ := fun u =>
    (Real.sqrt (u.1 + R₀ ^ 2), u.2 / Real.sqrt (u.1 + R₀ ^ 2))
  have hClosed : IsClosed ellipse := by
    exact isClosed_eq (by fun_prop) continuous_const
  have hCompact : IsCompact ellipse := by
    apply (isCompact_Icc (a := (-(1 + ℓ / a), -(1 + ℓ / b)))
      (b := (1 + ℓ / a, 1 + ℓ / b))).of_isClosed_subset hClosed
    intro u hu
    change a * u.1 ^ 2 + b * u.2 ^ 2 = ℓ at hu
    have hu₁ : u.1 ^ 2 ≤ ℓ / a := (le_div_iff₀ ha).2 (by
      nlinarith only [hu, mul_nonneg hb.le (sq_nonneg u.2)])
    have hu₂ : u.2 ^ 2 ≤ ℓ / b := (le_div_iff₀ hb).2 (by
      nlinarith only [hu, mul_nonneg ha.le (sq_nonneg u.1)])
    exact ⟨⟨by nlinarith [sq_nonneg (u.1 + 1 / 2)], by nlinarith [sq_nonneg (u.2 + 1 / 2)]⟩,
      ⟨by nlinarith [sq_nonneg (u.1 - 1 / 2)], by nlinarith [sq_nonneg (u.2 - 1 / 2)]⟩⟩
  have hR (u : ℝ × ℝ) (hu : u ∈ ellipse) : 0 < Real.sqrt (u.1 + R₀ ^ 2) :=
    Real.sqrt_pos.2 (solovev_ellipse_positive_radius ha hb hR₀ hLevel u hu)
  have hf : ContinuousOn f ellipse := by
    have hs : Continuous (fun u : ℝ × ℝ => Real.sqrt (u.1 + R₀ ^ 2)) := by fun_prop
    exact hs.continuousOn.prodMk
      (continuous_snd.continuousOn.div hs.continuousOn (fun u hu => (hR u hu).ne'))
  have hImage : f '' ellipse = level := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hr := hR u hu
      have hrSq := Real.sq_sqrt (solovev_ellipse_positive_radius ha hb hR₀ hLevel u hu).le
      change 0 < (f u).1 ∧ solovevFlux a b R₀ (f u).1 (f u).2 = ℓ
      refine ⟨hr, ?_⟩
      change solovevFlux a b R₀ (Real.sqrt (u.1 + R₀ ^ 2))
        (u.2 / Real.sqrt (u.1 + R₀ ^ 2)) = ℓ
      have hU : (Real.sqrt (u.1 + R₀ ^ 2)) ^ 2 - R₀ ^ 2 = u.1 := by
        rw [hrSq, add_sub_cancel_right]
      have hV : Real.sqrt (u.1 + R₀ ^ 2) * (u.2 / Real.sqrt (u.1 + R₀ ^ 2)) = u.2 := by
        rw [mul_comm, div_mul_cancel₀ _ hr.ne']
      rw [solovevFlux, hU, mul_assoc, ← mul_pow, hV]
      exact hu
    · intro hx
      have hBij := solovev_flux_ellipse_bijection ha hb hR₀ hLevel
      refine ⟨solovevEllipseCoords R₀ x, hBij.mapsTo hx, ?_⟩
      change 0 < x.1 ∧ solovevFlux a b R₀ x.1 x.2 = ℓ at hx
      have hr : Real.sqrt (x.1 ^ 2 - R₀ ^ 2 + R₀ ^ 2) = x.1 := by
        rw [sub_add_cancel, Real.sqrt_sq hx.1.le]
      apply Prod.ext hr
      change x.1 * x.2 / Real.sqrt (x.1 ^ 2 - R₀ ^ 2 + R₀ ^ 2) = x.2
      rw [hr, mul_div_cancel_left₀ _ hx.1.ne']
  change IsCompact level
  rw [← hImage]
  exact hCompact.image_of_continuousOn hf

end Coelestis.Plasma
