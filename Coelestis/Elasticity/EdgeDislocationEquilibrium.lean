import Coelestis.Elasticity.EdgeAiryStress
import Coelestis.Elasticity.EdgeDislocationHookeStress
import Coelestis.Elasticity.EdgeDislocationEnergy

/-!
# EA-20 · Equilibrium of the edge-dislocation stress field off the core

Setting: isotropic infinitesimal linear elasticity, plane strain, an infinite
body containing a straight edge dislocation along the z-axis with Burgers
vector (b, 0, 0). With C = μ b / (2π (1 − ν)) the classical in-plane stress is

  σxx = −C y (3x² + y²)/ρ²,  σyy = C y (x² − y²)/ρ²,  σxy = C x (x² − y²)/ρ²,

with ρ = x² + y². The formulas are total functions on ℝ², and every statement
about them assumes (x, y) ≠ (0, 0), i.e. holds off the dislocation line.

What this module proves:
* `edgeStress_equilibrium`: ∂σxx/∂x + ∂σxy/∂y = 0 and ∂σxy/∂x + ∂σyy/∂y = 0
  at every (x, y) ≠ (0, 0), with partial derivatives written as `deriv` of the
  partial maps, as in the EA-20 drafts. There are no body forces, and the
  out-of-plane components do not enter because nothing depends on z.
* `edgeAiryXY_stress`: the field is the Airy stress of φ = −(C/2) y log ρ
  (σxx = ∂²φ/∂y², σyy = ∂²φ/∂x², σxy = −∂²φ/∂x∂y) on ℝ² ∖ {0};
  `edgeAiryXY_polar` identifies φ with the polar Airy function −C r log r sin θ
  of `EdgeAiryStress`, and `edgeStress_polar` rotates the Cartesian field to
  σrr = σθθ = −C sin θ / r and σrθ = C cos θ / r, the profile used by EA-37.
* `edgeHookeStress_equilibrium`: the stress obtained from the charted Volterra
  displacement by Hooke's law (`EdgeDislocationHookeStress`) is itself in
  equilibrium at every point with x ≠ 0 and y ≠ 0. That draft computes the
  displacement gradient only off both axes, so this is the largest domain on
  which the Hooke stress is identified with the explicit field; the explicit
  field is its smooth extension to ℝ² ∖ {0}.
* `edgeDislocation_assembly`: the reading of EA-20 fixed on 2026-12-18
  (Burgers displacement jump, Hooke's law, equilibrium off the core and the
  logarithmic line energy of EA-37), together with the Airy representation,
  in one statement.

Proof sketch: explicit `HasDerivAt` computations of the four partial
derivatives, then `field_simp` and `ring`. The Hooke stress agrees with the
explicit field on a neighbourhood of each point off the axes, so their
derivatives agree there.

Assumptions: 0 < μ (for the energy) and ν < 1/2 (so the Lamé constant
2μν/(1 − 2ν) is defined). Not covered: the core region (the field is singular
on the line and no core model is given), finite bodies and free surfaces,
image forces, anisotropy, mixed dislocations, and the derivation of the field
from the dislocation boundary-value problem or its uniqueness.

Catalogue id: EA-20 (with EA-37 for the line energy).
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- Classical normal stress σxx of a straight edge dislocation, C = μ b / (2π (1 − ν)). -/
noncomputable def edgeStressXX (C x y : ℝ) : ℝ :=
  -C * y * (3 * x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Classical normal stress σyy of a straight edge dislocation. -/
noncomputable def edgeStressYY (C x y : ℝ) : ℝ :=
  C * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Classical shear stress σxy of a straight edge dislocation. -/
noncomputable def edgeStressXY (C x y : ℝ) : ℝ :=
  C * x * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Cartesian Airy function −(C/2) y log(x² + y²), equal to −C r log r sin θ. -/
noncomputable def edgeAiryXY (C x y : ℝ) : ℝ :=
  -C / 2 * y * Real.log (x ^ 2 + y ^ 2)

private theorem hasDerivAt_edgeStressXX_x (C x y : ℝ) (h0 : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s => edgeStressXX C s y)
      (C * x * y * (6 * x ^ 2 - 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) x := by
  have hN := ((((hasDerivAt_id' x).pow 2).const_mul 3).add_const (y ^ 2)).const_mul (-C * y)
  have hD := (((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).pow 2
  refine (hN.div hD (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem hasDerivAt_edgeStressXY_y (C x y : ℝ) (h0 : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => edgeStressXY C x t)
      (C * x * y * (2 * y ^ 2 - 6 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 3) y := by
  have hN := (((hasDerivAt_id' y).pow 2).const_sub (x ^ 2)).const_mul (C * x)
  have hD := (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).pow 2
  refine (hN.div hD (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem hasDerivAt_edgeStressXY_x (C x y : ℝ) (h0 : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s => edgeStressXY C s y)
      (C * (6 * x ^ 2 * y ^ 2 - x ^ 4 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 3) x := by
  have hN := ((hasDerivAt_id' x).const_mul C).mul (((hasDerivAt_id' x).pow 2).sub_const (y ^ 2))
  have hD := (((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).pow 2
  refine ((hN.div hD (pow_ne_zero 2 h0))).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  · exact Eventually.of_forall fun s => by simp only [edgeStressXY, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]

private theorem hasDerivAt_edgeStressYY_y (C x y : ℝ) (h0 : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => edgeStressYY C x t)
      (C * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) / (x ^ 2 + y ^ 2) ^ 3) y := by
  have hN := ((hasDerivAt_id' y).const_mul C).mul (((hasDerivAt_id' y).pow 2).const_sub (x ^ 2))
  have hD := (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).pow 2
  refine ((hN.div hD (pow_ne_zero 2 h0))).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  · exact Eventually.of_forall fun t => by simp only [edgeStressYY, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]

private theorem radius_sq_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) : x ^ 2 + y ^ 2 ≠ 0 := by
  intro h0
  apply hxy
  have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  simp only [Prod.mk.injEq]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx, pow_eq_zero_iff two_ne_zero |>.mp hy⟩

/-- Equilibrium off the core: the divergence of the edge-dislocation stress
vanishes at every point (x, y) ≠ (0, 0). -/
theorem edgeStress_equilibrium (C x y : ℝ) (hxy : (x, y) ≠ (0, 0)) :
    deriv (fun s => edgeStressXX C s y) x + deriv (fun t => edgeStressXY C x t) y = 0 ∧
      deriv (fun s => edgeStressXY C s y) x + deriv (fun t => edgeStressYY C x t) y = 0 := by
  have h0 := radius_sq_ne_zero hxy
  rw [(hasDerivAt_edgeStressXX_x C x y h0).deriv, (hasDerivAt_edgeStressXY_y C x y h0).deriv,
    (hasDerivAt_edgeStressXY_x C x y h0).deriv, (hasDerivAt_edgeStressYY_y C x y h0).deriv]
  constructor
  · field_simp
    ring
  · field_simp
    ring

private theorem edgeAiryXY_deriv_y (C x t : ℝ) (ht : x ^ 2 + t ^ 2 ≠ 0) :
    deriv (fun t => edgeAiryXY C x t) t =
      -C / 2 * Real.log (x ^ 2 + t ^ 2) - C * t ^ 2 / (x ^ 2 + t ^ 2) := by
  have h : HasDerivAt (fun t => edgeAiryXY C x t)
      (-C / 2 * Real.log (x ^ 2 + t ^ 2) - C * t ^ 2 / (x ^ 2 + t ^ 2)) t := by
    refine (((hasDerivAt_id' t).const_mul (-C / 2)).mul
      ((((hasDerivAt_id' t).pow 2).const_add (x ^ 2)).log ht)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact h.deriv

private theorem edgeAiryXY_deriv_x (C s y : ℝ) (hs : s ^ 2 + y ^ 2 ≠ 0) :
    deriv (fun s => edgeAiryXY C s y) s = -C * s * y / (s ^ 2 + y ^ 2) := by
  have h : HasDerivAt (fun s => edgeAiryXY C s y) (-C * s * y / (s ^ 2 + y ^ 2)) s := by
    refine ((((hasDerivAt_id' s).pow 2).add_const (y ^ 2)).log hs).const_mul
      (-C / 2 * y) |>.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact h.deriv

/-- The edge stress is the Airy stress of `edgeAiryXY` on ℝ² ∖ {0}. -/
theorem edgeAiryXY_stress (C x y : ℝ) (hxy : (x, y) ≠ (0, 0)) :
    deriv (deriv (fun t => edgeAiryXY C x t)) y = edgeStressXX C x y ∧
      deriv (deriv (fun s => edgeAiryXY C s y)) x = edgeStressYY C x y ∧
      -deriv (fun t => deriv (fun s => edgeAiryXY C s t) x) y = edgeStressXY C x y := by
  have h0 := radius_sq_ne_zero hxy
  have hevy : ∀ᶠ t in 𝓝 y, x ^ 2 + t ^ 2 ≠ 0 :=
    (show Continuous fun t : ℝ => x ^ 2 + t ^ 2 by fun_prop).continuousAt.eventually_ne h0
  have hevx : ∀ᶠ s in 𝓝 x, s ^ 2 + y ^ 2 ≠ 0 :=
    (show Continuous fun s : ℝ => s ^ 2 + y ^ 2 by fun_prop).continuousAt.eventually_ne h0
  refine ⟨?_, ?_, ?_⟩
  · have heq : deriv (fun t => edgeAiryXY C x t) =ᶠ[𝓝 y]
        fun t => -C / 2 * Real.log (x ^ 2 + t ^ 2) - C * t ^ 2 / (x ^ 2 + t ^ 2) :=
      hevy.mono fun t ht => edgeAiryXY_deriv_y C x t ht
    rw [heq.deriv_eq]
    refine HasDerivAt.deriv ?_
    refine (((((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).log h0).const_mul (-C / 2)).sub
      ((((hasDerivAt_id' y).pow 2).const_mul C).div
        (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)) h0) |>.congr_deriv ?_
    simp only [Pi.pow_apply, edgeStressXX]
    field_simp
    ring
  · have heq : deriv (fun s => edgeAiryXY C s y) =ᶠ[𝓝 x]
        fun s => -C * s * y / (s ^ 2 + y ^ 2) :=
      hevx.mono fun s hs => edgeAiryXY_deriv_x C s y hs
    rw [heq.deriv_eq]
    refine HasDerivAt.deriv ?_
    refine (((hasDerivAt_id' x).const_mul (-C)).mul_const y).div
      (((hasDerivAt_id' x).pow 2).add_const (y ^ 2)) h0 |>.congr_deriv ?_
    simp only [Pi.pow_apply, edgeStressYY]
    field_simp
    ring
  · have heq : (fun t => deriv (fun s => edgeAiryXY C s t) x) =ᶠ[𝓝 y]
        fun t => -C * x * t / (x ^ 2 + t ^ 2) :=
      hevy.mono fun t ht => edgeAiryXY_deriv_x C x t ht
    rw [heq.deriv_eq]
    have h : HasDerivAt (fun t => -C * x * t / (x ^ 2 + t ^ 2))
        (-edgeStressXY C x y) y := by
      refine ((hasDerivAt_id' y).const_mul (-C * x)).div
        (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)) h0 |>.congr_deriv ?_
      simp only [Pi.pow_apply, edgeStressXY]
      field_simp
      ring
    rw [h.deriv, neg_neg]

/-- In polar coordinates the Cartesian Airy function is the polar one of `EdgeAiryStress`. -/
theorem edgeAiryXY_polar (C r θ : ℝ) :
    edgeAiryXY C (r * Real.cos θ) (r * Real.sin θ) = edgeAiry C r θ := by
  have hρ : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  unfold edgeAiryXY edgeAiry
  rw [hρ, Real.log_pow]
  push_cast
  ring

/-- Rotating the Cartesian field to polar axes gives σrr = σθθ = −C sin θ / r
and σrθ = C cos θ / r, the profile of `EdgeAiryStress` and EA-37. -/
theorem edgeStress_polar (C r θ : ℝ) (hr : 0 < r) :
    Real.cos θ ^ 2 * edgeStressXX C (r * Real.cos θ) (r * Real.sin θ) +
        Real.sin θ ^ 2 * edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) +
        2 * Real.sin θ * Real.cos θ * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      -C * Real.sin θ / r ∧
    Real.sin θ ^ 2 * edgeStressXX C (r * Real.cos θ) (r * Real.sin θ) +
        Real.cos θ ^ 2 * edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) -
        2 * Real.sin θ * Real.cos θ * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      -C * Real.sin θ / r ∧
    (edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) -
          edgeStressXX C (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      C * Real.cos θ / r := by
  have hsc := Real.sin_sq_add_cos_sq θ
  have hρ : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hXX : edgeStressXX C (r * Real.cos θ) (r * Real.sin θ) =
      -C * Real.sin θ * (3 * Real.cos θ ^ 2 + Real.sin θ ^ 2) / r := by
    unfold edgeStressXX; rw [hρ]; field_simp
  have hYY : edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) =
      C * Real.sin θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) / r := by
    unfold edgeStressYY; rw [hρ]; field_simp
  have hXY : edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      C * Real.cos θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) / r := by
    unfold edgeStressXY; rw [hρ]; field_simp
  rw [hXX, hYY, hXY]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (-(C * Real.sin θ / r) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1)) * hsc
  · linear_combination
      (-(C * Real.sin θ / r) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1)) * hsc
  · linear_combination
      (C * Real.cos θ / r * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1)) * hsc

/-- σxx from isotropic Hooke's law (Lamé constant 2μν/(1 − 2ν)) applied to the
displacement gradient of the charted Volterra displacement. -/
noncomputable def edgeHookeStressXX (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (fun s => edgeDisplacementX b ν s y) x +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σyy from Hooke's law applied to the charted displacement. -/
noncomputable def edgeHookeStressYY (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (edgeDisplacementY b ν x) y +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σxy = 2μ εxy from Hooke's law applied to the charted displacement. -/
noncomputable def edgeHookeStressXY (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ((deriv (edgeDisplacementX b ν x) y +
    deriv (fun s => edgeDisplacementY b ν s y) x) / 2)

/-- Out-of-plane σzz = λ (εxx + εyy) required by plane strain. -/
noncomputable def edgeHookeStressZZ (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ν / (1 - 2 * ν) *
    (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- Restatement of `edge_displacement_Hooke_stress` with named stress components. -/
theorem edgeHookeStress_eq (μ b ν x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hν : ν < 1 / 2) :
    edgeHookeStressXX μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressYY μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressXY μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressZZ μ b ν x y =
        -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2) :=
  edge_displacement_Hooke_stress μ b ν x y hx hy hν

/-- The Hooke stress of the charted displacement is in equilibrium off both axes. -/
theorem edgeHookeStress_equilibrium (μ b ν x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hν : ν < 1 / 2) :
    deriv (fun s => edgeHookeStressXX μ b ν s y) x +
        deriv (fun t => edgeHookeStressXY μ b ν x t) y = 0 ∧
      deriv (fun s => edgeHookeStressXY μ b ν s y) x +
        deriv (fun t => edgeHookeStressYY μ b ν x t) y = 0 := by
  have hXX : (fun s => edgeHookeStressXX μ b ν s y) =ᶠ[𝓝 x]
      fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y :=
    (eventually_ne_nhds hx).mono fun s hs => (edgeHookeStress_eq μ b ν s y hs hy hν).1
  have hXYx : (fun s => edgeHookeStressXY μ b ν s y) =ᶠ[𝓝 x]
      fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y :=
    (eventually_ne_nhds hx).mono fun s hs => (edgeHookeStress_eq μ b ν s y hs hy hν).2.2.1
  have hXYy : (fun t => edgeHookeStressXY μ b ν x t) =ᶠ[𝓝 y]
      fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t :=
    (eventually_ne_nhds hy).mono fun t ht => (edgeHookeStress_eq μ b ν x t hx ht hν).2.2.1
  have hYY : (fun t => edgeHookeStressYY μ b ν x t) =ᶠ[𝓝 y]
      fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t :=
    (eventually_ne_nhds hy).mono fun t ht => (edgeHookeStress_eq μ b ν x t hx ht hν).2.1
  rw [hXX.deriv_eq, hXYx.deriv_eq, hXYy.deriv_eq, hYY.deriv_eq]
  exact edgeStress_equilibrium _ x y (by simp [hx])

/-- EA-20 in the reading fixed on 2026-12-18: the classical explicit field of a
straight edge dislocation satisfies the Burgers displacement jump, Hooke's law,
the Airy representation, equilibrium off the core and the logarithmic line energy. -/
theorem edgeDislocation_assembly (μ b ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) :
    -- Burgers displacement jump across the cut on the negative x-axis
    (∀ x : ℝ, x < 0 →
      Tendsto (edgeDisplacementX b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
        Tendsto (edgeDisplacementX b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
        ContinuousAt (edgeDisplacementY b ν x) 0) ∧
    -- Hooke's law applied to the displacement gives the classical stress off the axes
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      edgeHookeStressXX μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressYY μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressXY μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressZZ μ b ν x y =
          -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2)) ∧
    -- the classical stress is the Airy stress of -(C/2) y log(x² + y²) off the core
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (deriv (fun t => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) x t)) y =
          edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        deriv (deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s y)) x =
          edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        -deriv (fun t => deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s t) x) y =
          edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y) ∧
    -- in polar coordinates: the same Airy function, its polar stresses, and the rotated field
    (∀ r θ : ℝ, 0 < r →
      edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) =
          edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r θ ∧
        (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ) r / r +
              deriv (deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r)) θ / r ^ 2 =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          deriv (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ)) r =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          -deriv (fun s => deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s) θ / s) r =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r) ∧
        (Real.cos θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.sin θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          Real.sin θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.cos θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) -
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          (edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) -
                edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                  (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r)) ∧
    -- equilibrium off the core, for the explicit field and for the Hooke stress itself
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0 ∧
        deriv (fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      deriv (fun s => edgeHookeStressXX μ b ν s y) x +
          deriv (fun t => edgeHookeStressXY μ b ν x t) y = 0 ∧
        deriv (fun s => edgeHookeStressXY μ b ν s y) x +
          deriv (fun t => edgeHookeStressYY μ b ν x t) y = 0) ∧
    -- line energy between a core cutoff r₀ and an outer radius R
    (∀ r₀ R : ℝ, 0 < r₀ → r₀ ≤ R →
      (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * edgeDislocationEnergyDensity μ b ν r θ) =
        μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀)) := by
  have hν1 : ν < 1 := by linarith
  refine ⟨fun x hx => edge_displacement_burgers_jump b ν x hx hν1,
    fun x y hx hy => edgeHookeStress_eq μ b ν x y hx hy hν,
    fun x y hxy => edgeAiryXY_stress _ x y hxy,
    fun r θ hr => ⟨edgeAiryXY_polar _ r θ, ?_, edgeStress_polar _ r θ hr⟩,
    fun x y hxy => edgeStress_equilibrium _ x y hxy,
    fun x y hx hy => edgeHookeStress_equilibrium μ b ν x y hx hy hν,
    fun r₀ R hr₀ hR => edge_dislocation_annular_line_energy μ b ν r₀ R hμ hν1 hr₀ hR⟩
  have h := edgeAiry_stress (μ * b / (2 * Real.pi * (1 - ν))) r θ hr
  simpa only [neg_mul] using h

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

/-- σxx from isotropic Hooke's law (Lamé constant 2μν/(1 − 2ν)) applied to the
displacement gradient of the Volterra displacement. -/
noncomputable def edgeHookeStressXX_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (fun s => edgeDisplacementX_singleCut b ν s y) x +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σyy from Hooke's law applied to the Volterra displacement. -/
noncomputable def edgeHookeStressYY_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (edgeDisplacementY b ν x) y +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σxy = 2μ εxy from Hooke's law applied to the Volterra displacement. -/
noncomputable def edgeHookeStressXY_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ((deriv (edgeDisplacementX_singleCut b ν x) y +
    deriv (fun s => edgeDisplacementY b ν s y) x) / 2)

/-- Out-of-plane σzz = λ (εxx + εyy) required by plane strain. -/
noncomputable def edgeHookeStressZZ_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ν / (1 - 2 * ν) *
    (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- Restatement of `edge_displacement_Hooke_stress_singleCut` with named stress components. -/
theorem edgeHookeStress_eq_singleCut (μ b ν x y : ℝ) (hcut : 0 < x ∨ y ≠ 0) (hν : ν < 1 / 2) :
    edgeHookeStressXX_singleCut μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressYY_singleCut μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressXY_singleCut μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressZZ_singleCut μ b ν x y =
        -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2) :=
  edge_displacement_Hooke_stress_singleCut μ b ν x y hcut hν

/-- The Hooke stress of the Volterra displacement is in equilibrium off the cut. -/
theorem edgeHookeStress_equilibrium_singleCut (μ b ν x y : ℝ) (hcut : 0 < x ∨ y ≠ 0)
    (hν : ν < 1 / 2) :
    deriv (fun s => edgeHookeStressXX_singleCut μ b ν s y) x +
        deriv (fun t => edgeHookeStressXY_singleCut μ b ν x t) y = 0 ∧
      deriv (fun s => edgeHookeStressXY_singleCut μ b ν s y) x +
        deriv (fun t => edgeHookeStressYY_singleCut μ b ν x t) y = 0 := by
  have hS : ∀ᶠ s in 𝓝 x, 0 < s ∨ y ≠ 0 := by
    rcases hcut with h | h
    · exact (lt_mem_nhds h).mono fun s hs => Or.inl hs
    · exact Eventually.of_forall fun _ => Or.inr h
  have hT : ∀ᶠ t in 𝓝 y, 0 < x ∨ t ≠ 0 := by
    by_cases h : 0 < x
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (eventually_ne_nhds (hcut.resolve_left h)).mono fun t ht => Or.inr ht
  have hXX : (fun s => edgeHookeStressXX_singleCut μ b ν s y) =ᶠ[𝓝 x]
      fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y :=
    hS.mono fun s hs => (edgeHookeStress_eq_singleCut μ b ν s y hs hν).1
  have hXYx : (fun s => edgeHookeStressXY_singleCut μ b ν s y) =ᶠ[𝓝 x]
      fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y :=
    hS.mono fun s hs => (edgeHookeStress_eq_singleCut μ b ν s y hs hν).2.2.1
  have hXYy : (fun t => edgeHookeStressXY_singleCut μ b ν x t) =ᶠ[𝓝 y]
      fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t :=
    hT.mono fun t ht => (edgeHookeStress_eq_singleCut μ b ν x t ht hν).2.2.1
  have hYY : (fun t => edgeHookeStressYY_singleCut μ b ν x t) =ᶠ[𝓝 y]
      fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t :=
    hT.mono fun t ht => (edgeHookeStress_eq_singleCut μ b ν x t ht hν).2.1
  rw [hXX.deriv_eq, hXYx.deriv_eq, hXYy.deriv_eq, hYY.deriv_eq]
  refine edgeStress_equilibrium _ x y ?_
  rintro ⟨⟩
  rcases hcut with h | h
  · exact lt_irrefl _ h
  · exact h rfl

/-- EA-20 in the reading fixed on 2026-12-18: the classical explicit field of a
straight edge dislocation satisfies the Burgers displacement jump, Hooke's law,
the Airy representation, equilibrium off the core and the logarithmic line energy. -/
theorem edgeDislocation_assembly_singleCut (μ b ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) :
    -- Burgers displacement jump across the cut on the negative x-axis
    (∀ x : ℝ, x < 0 →
      Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
        Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
        ContinuousAt (edgeDisplacementY b ν x) 0) ∧
    -- off the cut the displacement is continuous (no jump across the positive x-axis)
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementX_singleCut b ν p.1 p.2) (x, y) ∧
        ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementY b ν p.1 p.2) (x, y)) ∧
    -- Hooke's law applied to the displacement gives the classical stress off the cut
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      edgeHookeStressXX_singleCut μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressYY_singleCut μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressXY_singleCut μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressZZ_singleCut μ b ν x y =
          -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2)) ∧
    -- the classical stress is the Airy stress of -(C/2) y log(x² + y²) off the core
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (deriv (fun t => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) x t)) y =
          edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        deriv (deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s y)) x =
          edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        -deriv (fun t => deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s t) x) y =
          edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y) ∧
    -- in polar coordinates: the same Airy function, its polar stresses, and the rotated field
    (∀ r θ : ℝ, 0 < r →
      edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) =
          edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r θ ∧
        (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ) r / r +
              deriv (deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r)) θ / r ^ 2 =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          deriv (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ)) r =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          -deriv (fun s => deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s) θ / s) r =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r) ∧
        (Real.cos θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.sin θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          Real.sin θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.cos θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) -
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          (edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) -
                edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                  (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r)) ∧
    -- equilibrium off the core for the explicit field, and off the cut for the Hooke stress
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0 ∧
        deriv (fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0) ∧
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      deriv (fun s => edgeHookeStressXX_singleCut μ b ν s y) x +
          deriv (fun t => edgeHookeStressXY_singleCut μ b ν x t) y = 0 ∧
        deriv (fun s => edgeHookeStressXY_singleCut μ b ν s y) x +
          deriv (fun t => edgeHookeStressYY_singleCut μ b ν x t) y = 0) ∧
    -- line energy between a core cutoff r₀ and an outer radius R
    (∀ r₀ R : ℝ, 0 < r₀ → r₀ ≤ R →
      (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * edgeDislocationEnergyDensity μ b ν r θ) =
        μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀)) := by
  have hν1 : ν < 1 := by linarith
  refine ⟨fun x hx => edge_displacement_burgers_jump_singleCut b ν x hx hν1,
    fun x y hcut => edge_displacement_continuousAt_off_cut b ν x y hν1 hcut,
    fun x y hcut => edgeHookeStress_eq_singleCut μ b ν x y hcut hν,
    fun x y hxy => edgeAiryXY_stress _ x y hxy,
    fun r θ hr => ⟨edgeAiryXY_polar _ r θ, ?_, edgeStress_polar _ r θ hr⟩,
    fun x y hxy => edgeStress_equilibrium _ x y hxy,
    fun x y hcut => edgeHookeStress_equilibrium_singleCut μ b ν x y hcut hν,
    fun r₀ R hr₀ hR => edge_dislocation_annular_line_energy μ b ν r₀ R hμ hν1 hr₀ hR⟩
  have h := edgeAiry_stress (μ * b / (2 * Real.pi * (1 - ν))) r θ hr
  simpa only [neg_mul] using h

end Coelestis.Elasticity
