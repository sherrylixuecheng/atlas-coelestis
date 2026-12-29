import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Blasius

/-!
# FL-23 · Blasius similarity reduction

For a steady incompressible flat-plate boundary layer with no imposed pressure
gradient, use the similarity variable `η = y / δ(x)` and the usual velocity
ansatz from stream function `U δ(x) f(η)`. The scale has
`δ² = ν x / U` and `δ' = δ / (2 x)` at the point under consideration.
The first three derivatives of the profile justify the chain rule. Continuity
holds identically, and the streamwise momentum equation is equivalent to the
coefficient-one-half Blasius equation (FL-23.1). FL-23.2–FL-23.4 add the
boundary conditions `f(0) = f'(0) = 0`, `f'(∞) = 1`: existence and uniqueness of
the half-line profile, obtained by rescaling FL-26's Weyl (1942) theorem for
`F''' + F F'' = 0` through `f(η) = √2 F(η/√2)`, and the resulting flat-plate
flow with `δ(x) = √(ν x / U)`. Not covered: the derivation of Prandtl's
boundary-layer equations from Navier–Stokes, the wall shear value
`f''(0) ≈ 0.332`, and stability of the profile.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Streamwise velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityU (U : ℝ) (δ f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  U * f' (y / δ x)

/-- Transverse velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityV (U : ℝ) (δ f f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let η := y / δ x
  U * (δ x / (2 * x)) * (η * f' η - f η)

/-- The similarity velocities solve continuity. The zero-pressure-gradient momentum
equation is equivalent pointwise to the Blasius profile equation. -/
theorem blasius_similarity_reduction (U ν x y : ℝ) (δ f f' f'' f''' : ℝ → ℝ)
    (hU : 0 < U) (_hν : 0 < ν) (hx : 0 < x) (hδ : 0 < δ x)
    (hscale : δ x ^ 2 = ν * x / U)
    (hscale' : HasDerivAt δ (δ x / (2 * x)) x)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (f'' η) η)
    (hf'' : ∀ η, HasDerivAt f'' (f''' η) η) :
    let η := y / δ x
    let u := blasiusSimilarityU U δ f'
    let v := blasiusSimilarityV U δ f f'
    deriv (fun a => u a y) x + deriv (v x) y = 0 ∧
      (u x y * deriv (fun a => u a y) x + v x y * deriv (u x) y =
        ν * deriv (deriv (u x)) y ↔ f''' η + f η * f'' η / 2 = 0) := by
  dsimp only
  let η := y / δ x
  have hηx : HasDerivAt (fun a => y / δ a) (-(η / (2 * x))) x := by
    refine ((hasDerivAt_const x y).div hscale' hδ.ne').congr_deriv ?_
    dsimp [η]
    field_simp
    ring
  have hηy (b : ℝ) : HasDerivAt (fun a => a / δ x) (1 / δ x) b := by
    exact (hasDerivAt_id b).div_const (δ x)
  have hux : deriv (fun a => blasiusSimilarityU U δ f' a y) x =
      U * (f'' η * -(η / (2 * x))) :=
    (((hf' η).comp x hηx).const_mul U).deriv
  have huy (b : ℝ) : deriv (blasiusSimilarityU U δ f' x) b =
      U * (f'' (b / δ x) * (1 / δ x)) :=
    (((hf' (b / δ x)).comp b (hηy b)).const_mul U).deriv
  have huyy : deriv (deriv (blasiusSimilarityU U δ f' x)) y =
      U * (f''' η * (1 / δ x) * (1 / δ x)) := by
    rw [show deriv (blasiusSimilarityU U δ f' x) = _ from funext huy]
    exact ((((hf'' η).comp y (hηy y)).mul_const (1 / δ x)).const_mul U).deriv
  have hvy : deriv (blasiusSimilarityV U δ f f' x) y =
      U * (δ x / (2 * x)) *
        ((1 / δ x) * f' η + η * (f'' η * (1 / δ x)) - f' η * (1 / δ x)) := by
    exact ((((hηy y).mul ((hf' η).comp y (hηy y))).sub ((hf η).comp y (hηy y))).const_mul
      (U * (δ x / (2 * x)))).deriv
  rw [hux, hvy, huy, huyy]
  change _ = 0 ∧
    (U * f' η * (U * (f'' η * -(η / (2 * x)))) +
      U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) =
      ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) ↔ _)
  have hc : ν * (U * (1 / δ x) * (1 / δ x)) = U ^ 2 / x := by
    have hs : δ x ^ 2 * U = ν * x := (eq_div_iff hU.ne').1 hscale
    field_simp
    nlinarith [congrArg (fun a => U * a) hs]
  constructor
  · field_simp
    ring
  · have hres :
        U * f' η * (U * (f'' η * -(η / (2 * x)))) +
          U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) -
          ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) =
          -(U ^ 2 / x) * (f''' η + f η * f'' η / 2) := by
      rw [show ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) =
        f''' η * (ν * (U * (1 / δ x) * (1 / δ x))) by ring, hc]
      field_simp
      ring
    rw [← sub_eq_zero, hres]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero _ hU.ne') hx.ne')),
      fun h => mul_eq_zero.mpr (Or.inr h)⟩


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-23.2–FL-23.4 · Profile existence, uniqueness and the full flat-plate flow

Appended 2026-12-25 by Claude Opus 5.5 medium (R-AM06-FL23-EA18); the host module and FL-23.1
are by GPT-6.2 Sol medium. The half-line boundary-value problem for the coefficient-one-half
profile, `f''' + f f''/2 = 0` on `η ≥ 0` with `f(0) = f'(0) = 0` and `f'(η) → 1`, is solved by
rescaling the Weyl (1942) existence and uniqueness theorem for the coefficient-one convention
(FL-26, vendored `BlasiusWeyl`): `f(η) = √2 F(η/√2)`. The third derivative is one-sided at
`η = 0`. Composing with FL-23.1 at every interior point gives the boundary-layer flow for
`δ(x) = √(ν x / U)`.
-/

open Filter Topology Set

/-- The half-line Blasius boundary-value problem in the coefficient-one-half convention:
`f₁ = f'`, `f₂ = f''` (one-sided derivatives on `[0, ∞)`), `f₂' = -f f₂ / 2`,
`f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
structure IsHalfBlasiusProfile (f f₁ f₂ : ℝ → ℝ) : Prop where
  d0 : ∀ η, 0 ≤ η → HasDerivWithinAt f (f₁ η) (Ici 0) η
  d1 : ∀ η, 0 ≤ η → HasDerivWithinAt f₁ (f₂ η) (Ici 0) η
  d2 : ∀ η, 0 ≤ η → HasDerivWithinAt f₂ (-(f η * f₂ η / 2)) (Ici 0) η
  z0 : f 0 = 0
  z1 : f₁ 0 = 0
  lim : Tendsto f₁ atTop (𝓝 1)

/-- Boundary-layer thickness `δ(x) = √(ν x / U)`. -/
noncomputable def blasiusThickness (U ν : ℝ) (x : ℝ) : ℝ := Real.sqrt (ν * x / U)

private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

private lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- Scaling map `η ↦ c η` of `[0, ∞)` into itself, `c > 0`. -/
private lemma hasDerivWithinAt_comp_mul {g : ℝ → ℝ} {g' c η : ℝ} (hc : 0 < c)
    (hg : HasDerivWithinAt g g' (Ici 0) (c * η)) :
    HasDerivWithinAt (fun t => g (c * t)) (g' * c) (Ici 0) η := by
  have hm : MapsTo (fun t : ℝ => c * t) (Ici 0) (Ici 0) := fun t ht =>
    mul_nonneg hc.le (mem_Ici.mp ht)
  have hl : HasDerivWithinAt (fun t : ℝ => c * t) c (Ici 0) η := by
    simpa using ((hasDerivAt_id η).const_mul c).hasDerivWithinAt
  exact hg.comp η hl hm

/-- Rescaling a coefficient-one solution (FL-26) to the coefficient-one-half convention. -/
private lemma isHalfBlasiusProfile_of_isBlasiusSol {F F₁ F₂ : ℝ → ℝ}
    (hF : Blasius.IsBlasiusSol F F₁ F₂) :
    IsHalfBlasiusProfile (fun η => Real.sqrt 2 * F ((Real.sqrt 2)⁻¹ * η))
      (fun η => F₁ ((Real.sqrt 2)⁻¹ * η))
      (fun η => (Real.sqrt 2)⁻¹ * F₂ ((Real.sqrt 2)⁻¹ * η)) := by
  have hs := sqrt_two_pos
  have hss := sqrt_two_mul_self
  have hsc : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hcc : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hss, one_div]
  have hc : 0 < (Real.sqrt 2)⁻¹ := inv_pos.2 hs
  have hmap : ∀ η, 0 ≤ η → 0 ≤ (Real.sqrt 2)⁻¹ * η := fun η hη => mul_nonneg hc.le hη
  refine ⟨fun η hη => ?_, fun η hη => ?_, fun η hη => ?_, by simp [hF.z0], by simp [hF.z1], ?_⟩
  · refine ((hasDerivWithinAt_comp_mul hc (hF.d0 _ (hmap η hη))).const_mul
      (Real.sqrt 2)).congr_deriv ?_
    generalize F₁ ((Real.sqrt 2)⁻¹ * η) = a
    linear_combination a * hsc
  · exact (hasDerivWithinAt_comp_mul hc (hF.d1 _ (hmap η hη))).congr_deriv (by ring)
  · refine ((hasDerivWithinAt_comp_mul hc (hF.d2 _ (hmap η hη))).const_mul
      (Real.sqrt 2)⁻¹).congr_deriv ?_
    generalize F ((Real.sqrt 2)⁻¹ * η) = a
    generalize F₂ ((Real.sqrt 2)⁻¹ * η) = b
    linear_combination (a * b / 2) * hsc - (a * b) * hcc
  · exact hF.lim.comp (tendsto_id.const_mul_atTop hc)

/-- Rescaling a coefficient-one-half solution back to the coefficient-one convention (FL-26). -/
private lemma isBlasiusSol_of_isHalfBlasiusProfile {f f₁ f₂ : ℝ → ℝ}
    (hf : IsHalfBlasiusProfile f f₁ f₂) :
    Blasius.IsBlasiusSol (fun η => (Real.sqrt 2)⁻¹ * f (Real.sqrt 2 * η))
      (fun η => f₁ (Real.sqrt 2 * η))
      (fun η => Real.sqrt 2 * f₂ (Real.sqrt 2 * η)) := by
  have hs := sqrt_two_pos
  have hss := sqrt_two_mul_self
  have hcs : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hs.ne'
  have hmap : ∀ η, 0 ≤ η → 0 ≤ Real.sqrt 2 * η := fun η hη => mul_nonneg hs.le hη
  refine ⟨fun η hη => ?_, fun η hη => ?_, fun η hη => ?_, by simp [hf.z0], by simp [hf.z1], ?_⟩
  · refine ((hasDerivWithinAt_comp_mul hs (hf.d0 _ (hmap η hη))).const_mul
      (Real.sqrt 2)⁻¹).congr_deriv ?_
    generalize f₁ (Real.sqrt 2 * η) = a
    linear_combination a * hcs
  · exact (hasDerivWithinAt_comp_mul hs (hf.d1 _ (hmap η hη))).congr_deriv (by ring)
  · refine ((hasDerivWithinAt_comp_mul hs (hf.d2 _ (hmap η hη))).const_mul
      (Real.sqrt 2)).congr_deriv ?_
    generalize f (Real.sqrt 2 * η) = a
    generalize f₂ (Real.sqrt 2 * η) = b
    linear_combination (a * b) * hcs - (a * b / 2) * hss
  · exact hf.lim.comp (tendsto_id.const_mul_atTop hs)

/-- FL-23.2 · Existence of a solution of the half-line Blasius problem in the
coefficient-one-half convention, by rescaling the Weyl solution (FL-26.1). The profile and its
first derivative are differentiable on all of `ℝ`. -/
theorem exists_isHalfBlasiusProfile :
    ∃ f f₁ f₂ : ℝ → ℝ, IsHalfBlasiusProfile f f₁ f₂ ∧
      (∀ η, HasDerivAt f (f₁ η) η) ∧ (∀ η, HasDerivAt f₁ (f₂ η) η) := by
  obtain ⟨F, F₁, F₂, h0, h1, h2, hF0, hF1, hlim⟩ := Blasius.blasius_exists
  have hF : Blasius.IsBlasiusSol F F₁ F₂ :=
    ⟨fun z _ => (h0 z).hasDerivWithinAt, fun z _ => (h1 z).hasDerivWithinAt, h2, hF0, hF1, hlim⟩
  have hs := sqrt_two_pos
  have hsc : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  refine ⟨_, _, _, isHalfBlasiusProfile_of_isBlasiusSol hF, fun η => ?_, fun η => ?_⟩
  · refine (((h0 ((Real.sqrt 2)⁻¹ * η)).comp η
      ((hasDerivAt_id η).const_mul (Real.sqrt 2)⁻¹)).const_mul (Real.sqrt 2)).congr_deriv ?_
    generalize F₁ ((Real.sqrt 2)⁻¹ * η) = a
    linear_combination a * hsc
  · refine ((h1 ((Real.sqrt 2)⁻¹ * η)).comp η
      ((hasDerivAt_id η).const_mul (Real.sqrt 2)⁻¹)).congr_deriv ?_
    simp only [mul_one]
    ring

/-- FL-23.3 · Uniqueness of the half-line Blasius profile and its first two derivatives on
`η ≥ 0`, by rescaling the Weyl uniqueness theorem (FL-26.2). -/
theorem IsHalfBlasiusProfile.unique {f f₁ f₂ p p₁ p₂ : ℝ → ℝ}
    (hf : IsHalfBlasiusProfile f f₁ f₂) (hp : IsHalfBlasiusProfile p p₁ p₂) :
    ∀ η, 0 ≤ η → f η = p η ∧ f₁ η = p₁ η ∧ f₂ η = p₂ η := by
  intro η hη
  have hs := sqrt_two_pos
  obtain ⟨e0, e1, e2⟩ := Blasius.IsBlasiusSol.unique (isBlasiusSol_of_isHalfBlasiusProfile hf)
    (isBlasiusSol_of_isHalfBlasiusProfile hp) ((Real.sqrt 2)⁻¹ * η) (mul_nonneg (by positivity) hη)
  have hη' : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * η) = η := by field_simp
  simp only [hη'] at e0 e1 e2
  refine ⟨?_, e1, ?_⟩
  · have := congrArg (fun t => Real.sqrt 2 * t) e0
    simpa [← mul_assoc, mul_inv_cancel₀ hs.ne'] using this
  · have := congrArg (fun t => (Real.sqrt 2)⁻¹ * t) e2
    simpa [← mul_assoc, inv_mul_cancel₀ hs.ne'] using this

/-- FL-23.1 at a single point: the momentum equivalence needs the third profile derivative
only at `η = y / δ(x)`. -/
private lemma blasius_similarity_reduction_at (U ν x y : ℝ) (δ f f' f'' : ℝ → ℝ) (f''' : ℝ)
    (hU : 0 < U) (hx : 0 < x) (hδ : 0 < δ x)
    (hscale : δ x ^ 2 = ν * x / U)
    (hscale' : HasDerivAt δ (δ x / (2 * x)) x)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (f'' η) η)
    (hf'' : HasDerivAt f'' f''' (y / δ x)) :
    let η := y / δ x
    let u := blasiusSimilarityU U δ f'
    let v := blasiusSimilarityV U δ f f'
    deriv (fun a => u a y) x + deriv (v x) y = 0 ∧
      (u x y * deriv (fun a => u a y) x + v x y * deriv (u x) y =
        ν * deriv (deriv (u x)) y ↔ f''' + f η * f'' η / 2 = 0) := by
  dsimp only
  let η := y / δ x
  have hηx : HasDerivAt (fun a => y / δ a) (-(η / (2 * x))) x := by
    refine ((hasDerivAt_const x y).div hscale' hδ.ne').congr_deriv ?_
    dsimp [η]
    field_simp
    ring
  have hηy (b : ℝ) : HasDerivAt (fun a => a / δ x) (1 / δ x) b := by
    exact (hasDerivAt_id b).div_const (δ x)
  have hux : deriv (fun a => blasiusSimilarityU U δ f' a y) x =
      U * (f'' η * -(η / (2 * x))) :=
    (((hf' η).comp x hηx).const_mul U).deriv
  have huy (b : ℝ) : deriv (blasiusSimilarityU U δ f' x) b =
      U * (f'' (b / δ x) * (1 / δ x)) :=
    (((hf' (b / δ x)).comp b (hηy b)).const_mul U).deriv
  have huyy : deriv (deriv (blasiusSimilarityU U δ f' x)) y =
      U * (f''' * (1 / δ x) * (1 / δ x)) := by
    rw [show deriv (blasiusSimilarityU U δ f' x) = _ from funext huy]
    exact (((hf''.comp y (hηy y)).mul_const (1 / δ x)).const_mul U).deriv
  have hvy : deriv (blasiusSimilarityV U δ f f' x) y =
      U * (δ x / (2 * x)) *
        ((1 / δ x) * f' η + η * (f'' η * (1 / δ x)) - f' η * (1 / δ x)) := by
    exact ((((hηy y).mul ((hf' η).comp y (hηy y))).sub ((hf η).comp y (hηy y))).const_mul
      (U * (δ x / (2 * x)))).deriv
  rw [hux, hvy, huy, huyy]
  change _ = 0 ∧
    (U * f' η * (U * (f'' η * -(η / (2 * x)))) +
      U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) =
      ν * (U * (f''' * (1 / δ x) * (1 / δ x))) ↔ _)
  have hc : ν * (U * (1 / δ x) * (1 / δ x)) = U ^ 2 / x := by
    have hs : δ x ^ 2 * U = ν * x := (eq_div_iff hU.ne').1 hscale
    field_simp
    nlinarith [congrArg (fun a => U * a) hs]
  constructor
  · field_simp
    ring
  · have hres :
        U * f' η * (U * (f'' η * -(η / (2 * x)))) +
          U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) -
          ν * (U * (f''' * (1 / δ x) * (1 / δ x))) =
          -(U ^ 2 / x) * (f''' + f η * f'' η / 2) := by
      rw [show ν * (U * (f''' * (1 / δ x) * (1 / δ x))) =
        f''' * (ν * (U * (1 / δ x) * (1 / δ x))) by ring, hc]
      field_simp
      ring
    rw [← sub_eq_zero, hres]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero _ hU.ne') hx.ne')),
      fun h => mul_eq_zero.mpr (Or.inr h)⟩

private lemma hasDerivAt_blasiusThickness {U ν x : ℝ} (hU : 0 < U) (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (blasiusThickness U ν) (blasiusThickness U ν x / (2 * x)) x := by
  have hpos : 0 < ν * x / U := by positivity
  have h := (((hasDerivAt_id x).const_mul ν).div_const U).sqrt (by simpa using hpos.ne')
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  have hq : Real.sqrt (ν * x / U) * Real.sqrt (ν * x / U) = ν * x / U :=
    Real.mul_self_sqrt hpos.le
  have hq0 : 0 < Real.sqrt (ν * x / U) := Real.sqrt_pos.2 hpos
  unfold blasiusThickness
  field_simp
  field_simp at hq
  linear_combination -hq

/-- FL-23.4 · Blasius flat-plate boundary layer for `U, ν > 0` with `δ(x) = √(ν x / U)`: there
is a profile solving the half-line problem (FL-23.2, unique by FL-23.3) whose similarity
velocities satisfy, at every point `x > 0`, `y > 0`, continuity and the zero-pressure-gradient
boundary-layer momentum equation `u u_x + v u_y = ν u_yy`; at the wall `u = v = 0`, and
`u(x, y) → U` as `y → ∞`. -/
theorem blasius_flat_plate_flow (U ν : ℝ) (hU : 0 < U) (hν : 0 < ν) :
    ∃ f f₁ f₂ : ℝ → ℝ, IsHalfBlasiusProfile f f₁ f₂ ∧
      ∀ x, 0 < x →
        let u := blasiusSimilarityU U (blasiusThickness U ν) f₁
        let v := blasiusSimilarityV U (blasiusThickness U ν) f f₁
        (∀ y, 0 < y →
          deriv (fun a => u a y) x + deriv (v x) y = 0 ∧
            u x y * deriv (fun a => u a y) x + v x y * deriv (u x) y =
              ν * deriv (deriv (u x)) y) ∧
        u x 0 = 0 ∧ v x 0 = 0 ∧ Tendsto (u x) atTop (𝓝 U) := by
  obtain ⟨f, f₁, f₂, hP, hd0, hd1⟩ := exists_isHalfBlasiusProfile
  refine ⟨f, f₁, f₂, hP, fun x hx => ?_⟩
  have hδ : 0 < blasiusThickness U ν x := Real.sqrt_pos.2 (by positivity)
  have hscale : blasiusThickness U ν x ^ 2 = ν * x / U := Real.sq_sqrt (by positivity)
  have hscale' := hasDerivAt_blasiusThickness hU hν hx
  refine ⟨fun y hy => ?_, ?_, ?_, ?_⟩
  · have hη : 0 < y / blasiusThickness U ν x := div_pos hy hδ
    have h3 := (hP.d2 _ hη.le).hasDerivAt (Ici_mem_nhds hη)
    have h := blasius_similarity_reduction_at U ν x y (blasiusThickness U ν) f f₁ f₂ _ hU hx hδ
      hscale hscale'
      hd0 hd1 h3
    refine ⟨h.1, h.2.2 ?_⟩
    ring
  · simp [blasiusSimilarityU, hP.z1]
  · simp [blasiusSimilarityV, hP.z0]
  · have ht : Tendsto (fun y => y / blasiusThickness U ν x) atTop atTop :=
      tendsto_id.atTop_div_const hδ
    have h := (hP.lim.comp ht).const_mul U
    rw [mul_one] at h
    exact h

end Coelestis.ContinuumMechanics
