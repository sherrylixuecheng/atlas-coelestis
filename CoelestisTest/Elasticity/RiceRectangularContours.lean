import Coelestis.Elasticity.RiceRectangularContours

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity

example : riceRectangleFlux (fun _ => 1) (fun _ => 0) (0, 0) (2, 3) = 0 := by
  norm_num [riceRectangleFlux, intervalIntegral.integral_const]

example : riceRectangleFlux (fun _ => 1) (fun _ => 0) (0, 0) (3, 3) =
    riceRectangleFlux (fun _ => 1) (fun _ => 0) (1, 1) (2, 2) := by
  apply rice_nested_rectangle_flux _ _ (fun _ => 0) (fun _ => 0)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact continuous_const
  · exact continuous_const
  · intro x _ _
    exact ⟨hasFDerivAt_const 1 x, hasFDerivAt_const 0 x, by simp⟩

/-! ### EA-47: a current with a source inside the inner rectangle

`(P, Q) = (x, y)/max(x² + y², 1/4)` is continuous everywhere and equals the point-source
current `(x, y)/(x² + y²)` outside the disc of radius `1/2`. It is divergence-free on the frame
between `[-1, 1]²` and `[-2, 2]²`, but its divergence is positive inside the disc, so both
fluxes equal the nonzero value `2π`. -/

private noncomputable def srcP (p : ℝ × ℝ) : ℝ := p.1 / max (p.1 ^ 2 + p.2 ^ 2) (1 / 4)
private noncomputable def srcQ (p : ℝ × ℝ) : ℝ := p.2 / max (p.1 ^ 2 + p.2 ^ 2) (1 / 4)
private noncomputable def ptP (p : ℝ × ℝ) : ℝ := p.1 / (p.1 ^ 2 + p.2 ^ 2)
private noncomputable def ptQ (p : ℝ × ℝ) : ℝ := p.2 / (p.1 ^ 2 + p.2 ^ 2)

private lemma src_max_pos (p : ℝ × ℝ) : max (p.1 ^ 2 + p.2 ^ 2) (1 / 4) ≠ 0 :=
  ne_of_gt (lt_max_of_lt_right (by norm_num))

private lemma srcP_continuous : Continuous srcP :=
  continuous_fst.div (Continuous.max ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const) src_max_pos

private lemma srcQ_continuous : Continuous srcQ :=
  continuous_snd.div (Continuous.max ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const) src_max_pos

/-- Known answer: the flux of the source current around `[-1, 1]²` is `2π`. -/
private lemma src_inner_flux : riceRectangleFlux srcP srcQ (-1, -1) (1, 1) = 2 * Real.pi := by
  have hden : ∀ t : ℝ, max (1 + t ^ 2) (1 / 4) = 1 + t ^ 2 := fun t =>
    max_eq_left (by nlinarith [sq_nonneg t])
  have hQt : ∀ x : ℝ, srcQ (x, 1) = 1 / (1 + x ^ 2) := fun x => by
    simp only [srcQ]; rw [show x ^ 2 + 1 ^ 2 = 1 + x ^ 2 by ring, hden]
  have hQb : ∀ x : ℝ, srcQ (x, -1) = -(1 / (1 + x ^ 2)) := fun x => by
    simp only [srcQ]; rw [show x ^ 2 + (-1) ^ 2 = 1 + x ^ 2 by ring, hden]; ring
  have hPr : ∀ y : ℝ, srcP (1, y) = 1 / (1 + y ^ 2) := fun y => by
    simp only [srcP]; rw [show (1 : ℝ) ^ 2 + y ^ 2 = 1 + y ^ 2 by ring, hden]
  have hPl : ∀ y : ℝ, srcP (-1, y) = -(1 / (1 + y ^ 2)) := fun y => by
    simp only [srcP]; rw [show (-1 : ℝ) ^ 2 + y ^ 2 = 1 + y ^ 2 by ring, hden]; ring
  simp only [riceRectangleFlux, hQt, hQb, hPr, hPl, intervalIntegral.integral_neg]
  have hI : ∫ x in (-1 : ℝ)..1, 1 / (1 + x ^ 2) = Real.pi / 2 := by
    have h := integral_one_div_one_add_sq (a := (-1 : ℝ)) (b := 1)
    rw [h, Real.arctan_neg, Real.arctan_one]
    ring
  rw [hI]
  ring

/-- The frame between `[-1, 1]²` and `[-2, 2]²` avoids the regularized disc, and there the
current is the divergence-free point-source current. -/
private lemma src_frame (x : ℝ × ℝ) (hs : 1 ≤ x.1 ^ 2 + x.2 ^ 2) :
    HasFDerivAt srcP (fderiv ℝ ptP x) x ∧ HasFDerivAt srcQ (fderiv ℝ ptQ x) x ∧
      fderiv ℝ ptP x (1, 0) + fderiv ℝ ptQ x (0, 1) = 0 := by
  obtain ⟨x1, x2⟩ := x
  simp only at hs
  have hne : x1 ^ 2 + x2 ^ 2 ≠ 0 := by positivity
  have hP : DifferentiableAt ℝ ptP (x1, x2) := by
    show DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 / (p.1 ^ 2 + p.2 ^ 2)) (x1, x2)
    fun_prop (disch := simpa using hne)
  have hQ : DifferentiableAt ℝ ptQ (x1, x2) := by
    show DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2 / (p.1 ^ 2 + p.2 ^ 2)) (x1, x2)
    fun_prop (disch := simpa using hne)
  have hNear : ∀ᶠ p in nhds (x1, x2), (1 / 4 : ℝ) < p.1 ^ 2 + p.2 ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show (1 / 4 : ℝ) < x1 ^ 2 + x2 ^ 2 by
      linarith)
  have hEqP : srcP =ᶠ[nhds (x1, x2)] ptP := by
    filter_upwards [hNear] with p hp
    simp only [srcP, ptP, max_eq_left hp.le]
  have hEqQ : srcQ =ᶠ[nhds (x1, x2)] ptQ := by
    filter_upwards [hNear] with p hp
    simp only [srcQ, ptQ, max_eq_left hp.le]
  refine ⟨hP.hasFDerivAt.congr_of_eventuallyEq hEqP,
    hQ.hasFDerivAt.congr_of_eventuallyEq hEqQ, ?_⟩
  have hx : HasDerivAt (fun t : ℝ => ptP (t, x2)) (fderiv ℝ ptP (x1, x2) (1, 0)) x1 :=
    hP.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, x2)) x1
      ((hasDerivAt_id' x1).prodMk (hasDerivAt_const x1 x2))
  have hy : HasDerivAt (fun t : ℝ => ptQ (x1, t)) (fderiv ℝ ptQ (x1, x2) (0, 1)) x2 :=
    hQ.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (x1, t)) x2
      ((hasDerivAt_const x2 x1).prodMk (hasDerivAt_id' x2))
  have hx' := (hasDerivAt_id' x1).div ((hasDerivAt_pow 2 x1).add_const (x2 ^ 2)) hne
  have hy' := (hasDerivAt_id' x2).div ((hasDerivAt_pow 2 x2).const_add (x1 ^ 2)) hne
  rw [hx.unique hx', hy.unique hy']
  field_simp
  ring

/-- Non-vacuity with nonzero flux: both rectangles carry flux `2π`. -/
example : riceRectangleFlux srcP srcQ (-2, -2) (2, 2) = 2 * Real.pi ∧
    riceRectangleFlux srcP srcQ (-1, -1) (1, 1) = 2 * Real.pi := by
  refine ⟨?_, src_inner_flux⟩
  rw [rice_nested_rectangle_flux srcP srcQ (fun x => fderiv ℝ ptP x) (fun x => fderiv ℝ ptQ x)
    (-2, -2) (-1, -1) (1, 1) (2, 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ srcP_continuous srcQ_continuous]
  · exact src_inner_flux
  · rintro ⟨x1, x2⟩ _ hFrame
    apply src_frame
    simp only at hFrame ⊢
    rcases hFrame with h | h | h | h <;> nlinarith [sq_nonneg x1, sq_nonneg x2]

end CoelestisTest.Elasticity
