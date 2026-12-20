import Mathlib

/-!
# QA-07 · Jost matching for an arbitrary real interior potential

For any two solutions of the same radial Schrödinger equation, their
Wronskian is constant across the interaction interval. At an exterior
edge where the potential becomes zero, the outgoing Wronskian is
given by the edge value and slope of the regular solution.
It never vanishes at strictly positive real momentum for nontrivial real
edge data. At imaginary momentum, its zeros are exactly the decaying
matching conditions, and at zero momentum they are the constant-exterior
matching conditions. The global construction of solutions and the
winding-number proof of the Levinson count require further analysis.
-/

set_option autoImplicit false
open Set Complex

namespace Coelestis.AdvancedQuantum

/-- The Wronskian of two solutions with a common coefficient is independent of radius. -/
theorem radial_schrodinger_wronskian_constant (u du v dv : ℝ → ℂ) (V : ℝ → ℂ)
    (a b : ℝ)
    (hu : ∀ r ∈ Icc a b, HasDerivAt u (du r) r)
    (hv : ∀ r ∈ Icc a b, HasDerivAt v (dv r) r)
    (hdu : ∀ r ∈ Icc a b, HasDerivAt du (V r * u r) r)
    (hdv : ∀ r ∈ Icc a b, HasDerivAt dv (V r * v r) r)
    (r : ℝ) (hr : r ∈ Icc a b) :
    u r * dv r - du r * v r = u a * dv a - du a * v a := by
  let W (x : ℝ) := u x * dv x - du x * v x
  have hW (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt W 0 x := by
    refine (((hu x hx).mul (hdv x hx)).sub ((hdu x hx).mul (hv x hx))).congr_deriv ?_
    ring
  have hC : ContinuousOn W (Icc a b) := fun x hx => (hW x hx).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hC
    (fun x hx => (hW x (mem_Icc_of_Ico hx)).hasDerivWithinAt) r hr

/-- Exterior outgoing wave, normalized to have unit value at the interaction edge. -/
noncomputable def radialOutgoingWave (R : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * ((r - R : ℝ) : ℂ))

/-- The outward logarithmic derivative of the free outgoing wave at the edge is i k. -/
theorem radial_outgoing_edge (R : ℝ) (k : ℂ) :
    radialOutgoingWave R k R = 1 ∧ HasDerivAt (radialOutgoingWave R k) (Complex.I * k) R := by
  refine ⟨by simp [radialOutgoingWave], ?_⟩
  have hArg := ((((hasDerivAt_id R).sub_const R).ofReal_comp).const_mul (Complex.I * k))
  change HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * k * ((r - R : ℝ) : ℂ)))
    (Complex.I * k) R
  simpa using hArg.cexp

/-- Jost Wronskian with the unit-normalized outgoing wave. -/
noncomputable def radialEdgeJost (u du : ℝ) (k : ℂ) : ℂ :=
  (u : ℂ) * (Complex.I * k) - (du : ℂ)

/-- The outgoing Wronskian at every interior point equals the edge Jost value
when the second solution matches the outgoing exterior Cauchy data. -/
theorem radial_edge_jost_eq_interior_wronskian
    (u du f df : ℝ → ℂ) (V : ℝ → ℂ) (a R : ℝ) (hR : a ≤ R)
    (x dx : ℝ) (k : ℂ)
    (hu : ∀ r ∈ Icc a R, HasDerivAt u (du r) r)
    (hf : ∀ r ∈ Icc a R, HasDerivAt f (df r) r)
    (hdu : ∀ r ∈ Icc a R, HasDerivAt du (V r * u r) r)
    (hdf : ∀ r ∈ Icc a R, HasDerivAt df (V r * f r) r)
    (hU : u R = (x : ℂ)) (hDU : du R = (dx : ℂ))
    (hF : f R = 1) (hDF : df R = Complex.I * k)
    (r : ℝ) (hr : r ∈ Icc a R) :
    u r * df r - du r * f r = radialEdgeJost x dx k := by
  rw [radial_schrodinger_wronskian_constant u du f df V a R hu hf hdu hdf r hr,
    ← radial_schrodinger_wronskian_constant u du f df V a R hu hf hdu hdf R ⟨hR, le_rfl⟩,
    hU, hDU, hF, hDF, mul_one]
  rfl

/-- There is no purely outgoing root on the positive real axis for nonzero real edge data. -/
theorem radial_edge_jost_ne_zero_real (u du k : ℝ) (hk : 0 < k)
    (hData : u ≠ 0 ∨ du ≠ 0) :
    radialEdgeJost u du k ≠ 0 := by
  intro h
  have him : u * k = 0 := by
    simpa [radialEdgeJost, Complex.mul_im, Complex.mul_re] using congrArg Complex.im h
  have hre : du = 0 := by
    simpa [radialEdgeJost, Complex.mul_re] using congrArg Complex.re h
  exact hData.elim (fun hu => hu ((mul_eq_zero.mp him).resolve_right hk.ne'))
    (fun hdu => hdu hre)

/-- Positive imaginary roots match the decaying exponential in value and derivative. -/
theorem radial_edge_jost_imaginary_iff (u du κ : ℝ) :
    radialEdgeJost u du (Complex.I * (κ : ℂ)) = 0 ↔ du = -κ * u := by
  have hκ : Complex.I * (Complex.I * (κ : ℂ)) = - (κ : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [radialEdgeJost, hκ, sub_eq_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_inj]
  rw [mul_comm u (-κ), eq_comm]

/-- The zero-momentum root matches a constant exterior solution. -/
theorem radial_edge_jost_threshold_iff (u du : ℝ) :
    radialEdgeJost u du 0 = 0 ↔ du = 0 := by
  simp [radialEdgeJost]

end Coelestis.AdvancedQuantum
