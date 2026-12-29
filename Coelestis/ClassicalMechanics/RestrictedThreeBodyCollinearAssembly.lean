import Coelestis.ClassicalMechanics.RestrictedThreeBody
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The three collinear equilibria of the circular restricted three-body problem (CM-27)

For a planar massless test body in the frame rotating with two circular primaries of
positive mass fractions `1 - μ` and `μ`, with unit total mass, separation and angular velocity,
there is exactly one equilibrium on each component of the axis minus the two primaries.
The zero set is computed from both partials of the existing rotating-frame potential.
The axis force increases strictly on each component, and a denominator-cleared polynomial
has opposite signs at finite brackets in the respective component closures. At each
of the three equilibria the existing linearization has a positive real eigenvalue.
The result concerns the collinear equilibria of the planar circular model.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

private lemma crtbp_axis_radii (μ x : ℝ) :
    crtbpR₁ μ x 0 = |x + μ| ∧ crtbpR₂ μ x 0 = |x - 1 + μ| := by
  simp [crtbpR₁, crtbpR₂, Real.sqrt_sq_eq_abs]

private lemma crtbp_axis_strictMonoOn (μ : ℝ) (hMass₂ : 0 < μ) (hMass₁ : μ < 1)
    {J : Set ℝ} (hConvex : Convex ℝ J)
    (hOff : ∀ x ∈ J, x ≠ -μ ∧ x ≠ 1 - μ) :
    StrictMonoOn (fun x => crtbpPotentialX μ x 0) J := by
  have hDeriv (x : ℝ) (hx : x ∈ J) :
      HasDerivAt (fun y => crtbpPotentialX μ y 0) (crtbpPotentialXX μ x 0) x :=
    (crtbp_hessian μ x 0
      (fun h => (hOff x hx).1 (congrArg Prod.fst h))
      (fun h => (hOff x hx).2 (congrArg Prod.fst h))).1
  refine strictMonoOn_of_deriv_pos hConvex
    (fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hDeriv x (interior_subset hx)).deriv]
  obtain ⟨hOff₁, hOff₂⟩ := hOff x (interior_subset hx)
  obtain ⟨hR₁, hR₂⟩ := crtbp_axis_radii μ x
  have hA : 0 < |x + μ| := abs_pos.mpr fun h => hOff₁ (by linarith)
  have hB : 0 < |x - 1 + μ| := abs_pos.mpr fun h => hOff₂ (by linarith)
  have hSimpl (m r : ℝ) (hr : r ≠ 0) : 3 * m * r ^ 2 / r ^ 5 = 3 * (m / r ^ 3) := by
    field_simp [hr]
  unfold crtbpPotentialXX
  rw [hR₁, hR₂, ← sq_abs (x + μ), ← sq_abs (x - 1 + μ),
    hSimpl _ _ hA.ne', hSimpl _ _ hB.ne']
  have h₁ : 0 < (1 - μ) / |x + μ| ^ 3 := div_pos (sub_pos.mpr hMass₁) (by positivity)
  have h₂ : 0 < μ / |x - 1 + μ| ^ 3 := div_pos hMass₂ (by positivity)
  linarith

/-- The polynomial numerator on an axis component, with its two fixed displacement signs. -/
private noncomputable def crtbp_axis_numerator (μ s₁ s₂ x : ℝ) : ℝ :=
  x * (x + μ) ^ 2 * (x - 1 + μ) ^ 2
    - (1 - μ) * s₁ * (x - 1 + μ) ^ 2 - μ * s₂ * (x + μ) ^ 2

private lemma crtbp_axis_numerator_eq
    (μ s₁ s₂ x : ℝ)
    (hA : x + μ ≠ 0) (hB : x - 1 + μ ≠ 0)
    (hSign₁ : x + μ = s₁ * |x + μ|) (hSign₂ : x - 1 + μ = s₂ * |x - 1 + μ|) :
    crtbp_axis_numerator μ s₁ s₂ x =
      ((x + μ) ^ 2 * (x - 1 + μ) ^ 2) * crtbpPotentialX μ x 0 := by
  obtain ⟨hR₁, hR₂⟩ := crtbp_axis_radii μ x
  have hDiv (d s : ℝ) (hd : d ≠ 0) (hs : d = s * |d|) :
      d / |d| ^ 3 = s / d ^ 2 := by
    calc
      d / |d| ^ 3 = (s * |d|) / |d| ^ 3 :=
        congrArg (fun a : ℝ => a / |d| ^ 3) hs
      _ = s / d ^ 2 := by
        rw [← sq_abs d]
        field_simp [(abs_pos.mpr hd).ne']
  unfold crtbpPotentialX crtbp_axis_numerator
  rw [hR₁, hR₂, mul_div_assoc, hDiv _ _ hA hSign₁, mul_div_assoc, hDiv _ _ hB hSign₂]
  field_simp [hA, hB]

private lemma crtbp_axis_numerator_zero (μ s₁ s₂ a b : ℝ) (hab : a < b)
    (hLeft : crtbp_axis_numerator μ s₁ s₂ a < 0)
    (hRight : 0 < crtbp_axis_numerator μ s₁ s₂ b) :
    ∃ x ∈ Set.Ioo a b, crtbp_axis_numerator μ s₁ s₂ x = 0 := by
  have hCont : Continuous (crtbp_axis_numerator μ s₁ s₂) := by
    unfold crtbp_axis_numerator
    fun_prop
  obtain ⟨x, hx, hZero⟩ :=
    intermediate_value_Icc hab.le hCont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (crtbp_axis_numerator μ s₁ s₂ a)
        (crtbp_axis_numerator μ s₁ s₂ b) from ⟨hLeft.le, hRight.le⟩)
  refine ⟨x, ⟨?_, ?_⟩, hZero⟩
  · exact lt_of_le_of_ne hx.1 fun h => hLeft.ne (h.symm ▸ hZero)
  · exact lt_of_le_of_ne hx.2 fun h => hRight.ne' (h ▸ hZero)

/-- The left, middle and right axis equilibria exist, exhaust the collision-free
collinear equilibria, and each has a strictly positive real linearized eigenvalue. -/
theorem crtbp_collinear_equilibria
    (μ : ℝ) (hMass₂ : 0 < μ) (hMass₁ : μ < 1) :
    ∃ left middle right : ℝ,
      left < -μ ∧ -μ < middle ∧ middle < 1 - μ ∧ 1 - μ < right ∧
      (∀ x : ℝ, (x ≠ -μ ∧ x ≠ 1 - μ ∧
          crtbpPotentialX μ x 0 = 0 ∧ crtbpPotentialY μ x 0 = 0) ↔
        x = left ∨ x = middle ∨ x = right) ∧
      (∀ x : ℝ, x = left ∨ x = middle ∨ x = right →
        ∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization μ x 0).charpoly.IsRoot ν) := by
  have hAxisY (x : ℝ) : crtbpPotentialY μ x 0 = 0 := by simp [crtbpPotentialY]
  have hNumeratorRoot (s₁ s₂ x : ℝ)
      (hA : x + μ ≠ 0) (hB : x - 1 + μ ≠ 0)
      (hSign₁ : x + μ = s₁ * |x + μ|) (hSign₂ : x - 1 + μ = s₂ * |x - 1 + μ|)
      (hZero : crtbp_axis_numerator μ s₁ s₂ x = 0) : crtbpPotentialX μ x 0 = 0 := by
    rw [crtbp_axis_numerator_eq μ s₁ s₂ x hA hB hSign₁ hSign₂] at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
  obtain ⟨left, hLeft, hLeftNum⟩ :=
    crtbp_axis_numerator_zero μ (-1) (-1) (-μ - 1) (-μ) (by linarith)
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₂])
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₁])
  obtain ⟨middle, hMiddle, hMiddleNum⟩ :=
    crtbp_axis_numerator_zero μ 1 (-1) (-μ) (1 - μ) (by linarith)
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₁])
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₂])
  obtain ⟨right, hRight, hRightNum⟩ :=
    crtbp_axis_numerator_zero μ 1 1 (1 - μ) (2 - μ) (by linarith)
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₂])
      (by unfold crtbp_axis_numerator; nlinarith only [hMass₁])
  have hL : left < -μ := hLeft.2
  have hM₁ : -μ < middle := hMiddle.1
  have hM₂ : middle < 1 - μ := hMiddle.2
  have hR : 1 - μ < right := hRight.1

  have hLeftA : left + μ < 0 := by linarith
  have hLeftB : left - 1 + μ < 0 := by linarith
  have hMiddleA : 0 < middle + μ := by linarith
  have hMiddleB : middle - 1 + μ < 0 := by linarith
  have hRightA : 0 < right + μ := by linarith
  have hRightB : 0 < right - 1 + μ := by linarith
  have hLeftRoot : crtbpPotentialX μ left 0 = 0 :=
    hNumeratorRoot (-1) (-1) left hLeftA.ne hLeftB.ne
      (by rw [abs_of_neg hLeftA]; ring) (by rw [abs_of_neg hLeftB]; ring) hLeftNum
  have hMiddleRoot : crtbpPotentialX μ middle 0 = 0 :=
    hNumeratorRoot 1 (-1) middle hMiddleA.ne' hMiddleB.ne
      (by rw [abs_of_pos hMiddleA, one_mul]) (by rw [abs_of_neg hMiddleB]; ring) hMiddleNum
  have hRightRoot : crtbpPotentialX μ right 0 = 0 :=
    hNumeratorRoot 1 1 right hRightA.ne' hRightB.ne'
      (by rw [abs_of_pos hRightA, one_mul]) (by rw [abs_of_pos hRightB, one_mul]) hRightNum

  have hPrimaries : -μ < 1 - μ := by
    simpa only [zero_sub] using sub_lt_sub_right (zero_lt_one : (0 : ℝ) < 1) μ
  have hPart (x : ℝ) : (x ≠ -μ ∧ x ≠ 1 - μ ∧
      crtbpPotentialX μ x 0 = 0 ∧ crtbpPotentialY μ x 0 = 0) ↔
      x = left ∨ x = middle ∨ x = right := by
    constructor
    · rintro ⟨hOff₁, hOff₂, hRoot, -⟩
      rcases lt_or_gt_of_ne hOff₁ with hLt | hGt
      · left
        have hMono := crtbp_axis_strictMonoOn μ hMass₂ hMass₁ (convex_Iio (-μ))
          (fun y hy => ⟨ne_of_lt hy, ne_of_lt (hy.trans hPrimaries)⟩)
        exact hMono.injOn hLt hL (hRoot.trans hLeftRoot.symm)
      · rcases lt_or_gt_of_ne hOff₂ with hLt | hGt'
        · right; left
          have hMono := crtbp_axis_strictMonoOn μ hMass₂ hMass₁ (convex_Ioo (-μ) (1 - μ))
            (fun _ hy => ⟨ne_of_gt hy.1, ne_of_lt hy.2⟩)
          exact hMono.injOn ⟨hGt, hLt⟩ hMiddle (hRoot.trans hMiddleRoot.symm)
        · right; right
          have hMono := crtbp_axis_strictMonoOn μ hMass₂ hMass₁ (convex_Ioi (1 - μ))
            (fun y hy => ⟨ne_of_gt (hPrimaries.trans hy), ne_of_gt hy⟩)
          exact hMono.injOn hGt' hR (hRoot.trans hRightRoot.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hL.ne, (hL.trans hPrimaries).ne, hLeftRoot, hAxisY _⟩
      · exact ⟨hM₁.ne', hM₂.ne, hMiddleRoot, hAxisY _⟩
      · exact ⟨(hPrimaries.trans hR).ne', hR.ne', hRightRoot, hAxisY _⟩
  refine ⟨left, middle, right, hL, hM₁, hM₂, hR, hPart, ?_⟩
  intro x hx
  obtain ⟨hOff₁, hOff₂, hX, -⟩ := (hPart x).mpr hx
  exact crtbp_collinear_unstable μ x hMass₂ hMass₁ hOff₁ hOff₂ hX

end Coelestis.ClassicalMechanics
