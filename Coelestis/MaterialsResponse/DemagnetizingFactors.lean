import Mathlib

/-!
# MR-36 · Demagnetizing factors of an ellipsoid: sum rule and the sphere value 1/3

**Theory.** A uniformly magnetized ellipsoid with semi-axes a, b, c along its principal axes has
a uniform interior field H_in = −N M with a diagonal demagnetizing tensor. Its principal values
have the integral representation (Osborn 1945; Stoner 1945)
N_a = (abc/2) ∫₀^∞ ds / ((a² + s) √((a² + s)(b² + s)(c² + s))), and cyclically for N_b, N_c.
These satisfy the sum rule N_a + N_b + N_c = 1; for a sphere the three are equal, so
N = 1/3 and H_in = −M/3.

**Setting and assumptions.** Semi-axes `a b c` with explicit positivity hypotheses `ha hb hc`.
The integral representation is the definition `demagFactor` (an improper Bochner integral over
`(0, ∞)`); its derivation from magnetostatics (the solution of Laplace's equation in ellipsoidal
coordinates and the uniformity of the interior field) is assumed, not proved here.

**Version.** Principal demagnetizing factors of a general ellipsoid via the Osborn–Stoner
integral; magnetometric (uniform-magnetization) factors in SI convention (trace 1).

**Results.**
* `demagFactor_sum`: N_a + N_b + N_c = 1.
* `demagFactor_sphere`: N = 1/3 for a = b = c.
* `sphere_internalField`: the interior field of a uniformly magnetized sphere is −M/3.

**Proof sketch.** With P(s) = (a² + s)(b² + s)(c² + s), the sum of the three integrands equals
the derivative of −2/√P(s), which rises from −2/(abc) at s = 0 to 0 at infinity.

**Not covered.** The magnetostatic derivation of the integral representation or of the
uniform interior field, closed forms for prolate and oblate spheroids, non-ellipsoidal bodies
(ballistic or fluxmetric factors), and Gaussian units (trace 4π).

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open MeasureTheory Set Filter
open scoped Topology

/-- The cubic `P(s) = (a² + s)(b² + s)(c² + s)` of an ellipsoid with semi-axes `a, b, c`. -/
def ellipsoidCubic (a b c s : ℝ) : ℝ := (a ^ 2 + s) * (b ^ 2 + s) * (c ^ 2 + s)

/-- Principal demagnetizing factor along the semi-axis `a` (Osborn–Stoner integral):
`N_a = (abc/2) ∫₀^∞ ds / ((a² + s) √P(s))`. -/
noncomputable def demagFactor (a b c : ℝ) : ℝ :=
  a * b * c / 2 * ∫ s in Ioi (0 : ℝ), 1 / ((a ^ 2 + s) * Real.sqrt (ellipsoidCubic a b c s))

private lemma ellipsoidCubic_pos {a b c s : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : 0 < ellipsoidCubic a b c s := by
  unfold ellipsoidCubic
  positivity

/-- The integrand of `demagFactor a b c` at `s`. -/
private noncomputable def demagIntegrand (a b c s : ℝ) : ℝ :=
  1 / ((a ^ 2 + s) * Real.sqrt (ellipsoidCubic a b c s))

private lemma demagIntegrand_nonneg {a b c s : ℝ} (hs : 0 ≤ s) :
    0 ≤ demagIntegrand a b c s := by
  unfold demagIntegrand
  have : 0 ≤ a ^ 2 + s := by positivity
  positivity

private lemma demagIntegrand_continuousOn {a b c : ℝ} :
    ContinuousOn (demagIntegrand a b c) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hpos : 0 < a ^ 2 + s := by positivity
  have h1 : 0 < b ^ 2 + s := by positivity
  have h2 : 0 < c ^ 2 + s := by positivity
  have hne : (a ^ 2 + s) * Real.sqrt ((a ^ 2 + s) * (b ^ 2 + s) * (c ^ 2 + s)) ≠ 0 :=
    mul_ne_zero hpos.ne' (Real.sqrt_ne_zero'.2 (by positivity))
  have hg : ContinuousAt
      (fun t => (a ^ 2 + t) * Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t) * (c ^ 2 + t))) s := by
    fun_prop
  have hc : ContinuousAt
      (fun t => 1 / ((a ^ 2 + t) * Real.sqrt ((a ^ 2 + t) * (b ^ 2 + t) * (c ^ 2 + t)))) s :=
    continuousAt_const.div hg hne
  exact hc.continuousWithinAt

/-- The sum of the three integrands. -/
private noncomputable def sumIntegrand (a b c s : ℝ) : ℝ :=
  demagIntegrand a b c s + demagIntegrand b c a s + demagIntegrand c a b s

private lemma ellipsoidCubic_cycle (a b c s : ℝ) :
    ellipsoidCubic b c a s = ellipsoidCubic a b c s := by
  unfold ellipsoidCubic
  ring

/-- `−2/√P` is an antiderivative of the summed integrand. -/
private lemma hasDerivAt_antideriv {a b c s : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    HasDerivAt (fun t => -2 / Real.sqrt (ellipsoidCubic a b c t)) (sumIntegrand a b c s) s := by
  have hP := ellipsoidCubic_pos hs ha hb hc
  have hA : 0 < a ^ 2 + s := by positivity
  have hB : 0 < b ^ 2 + s := by positivity
  have hC : 0 < c ^ 2 + s := by positivity
  have hDP : HasDerivAt (fun t => ellipsoidCubic a b c t)
      ((b ^ 2 + s) * (c ^ 2 + s) + (a ^ 2 + s) * (c ^ 2 + s) + (a ^ 2 + s) * (b ^ 2 + s)) s := by
    unfold ellipsoidCubic
    have h1 := ((hasDerivAt_id' s).const_add (a ^ 2))
    have h2 := ((hasDerivAt_id' s).const_add (b ^ 2))
    have h3 := ((hasDerivAt_id' s).const_add (c ^ 2))
    convert (h1.fun_mul h2).fun_mul h3 using 1
    ring
  have hSq := hDP.sqrt hP.ne'
  have hInv := (hSq.inv (Real.sqrt_pos.2 hP).ne').const_mul (-2)
  convert hInv using 1
  · funext t
    simp [div_eq_mul_inv]
  · have hR := Real.sqrt_pos.2 hP
    have hRR : Real.sqrt (ellipsoidCubic a b c s) ^ 2 = ellipsoidCubic a b c s :=
      Real.sq_sqrt hP.le
    have e1 : ellipsoidCubic b c a s = ellipsoidCubic a b c s := ellipsoidCubic_cycle a b c s
    have e2 : ellipsoidCubic c a b s = ellipsoidCubic a b c s := (ellipsoidCubic_cycle c a b s).symm
    simp only [sumIntegrand, demagIntegrand]
    rw [e1, e2]
    have hE : ellipsoidCubic a b c s = (a ^ 2 + s) * (b ^ 2 + s) * (c ^ 2 + s) := rfl
    field_simp
    rw [hRR, hE]

/-- Sum rule for the demagnetizing factors of an ellipsoid: `N_a + N_b + N_c = 1`. -/
theorem demagFactor_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    demagFactor a b c + demagFactor b c a + demagFactor c a b = 1 := by
  set F : ℝ → ℝ := fun t => -2 / Real.sqrt (ellipsoidCubic a b c t) with hF
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (sumIntegrand a b c s) s :=
    fun s hs => hasDerivAt_antideriv (le_of_lt hs) ha hb hc
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (hasDerivAt_antideriv le_rfl ha hb hc).continuousAt.continuousWithinAt
  have hnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ sumIntegrand a b c s := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt hs
    unfold sumIntegrand
    have := demagIntegrand_nonneg (a := a) (b := b) (c := c) hs'
    have := demagIntegrand_nonneg (a := b) (b := c) (c := a) hs'
    have := demagIntegrand_nonneg (a := c) (b := a) (c := b) hs'
    linarith
  have hTendsP : Tendsto (fun t => ellipsoidCubic a b c t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    unfold ellipsoidCubic
    have h1 : 1 ≤ (a ^ 2 + t) * (b ^ 2 + t) := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : t ≤ c ^ 2 + t := by nlinarith [sq_nonneg c]
    simp only [id]
    nlinarith
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hS : Tendsto (fun t => Real.sqrt (ellipsoidCubic a b c t)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hTendsP
    have := (tendsto_inv_atTop_zero.comp hS).const_mul (-2)
    simpa [hF, div_eq_mul_inv] using this
  have hInt : IntegrableOn (sumIntegrand a b c) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim
  have hVal : ∫ s in Ioi (0 : ℝ), sumIntegrand a b c s = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  have hPiece : ∀ (x y z : ℝ), (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
      (x = c ∧ y = a ∧ z = b) → IntegrableOn (demagIntegrand x y z) (Ioi 0) := by
    intro x y z hxyz
    refine Integrable.mono' hInt
      (demagIntegrand_continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs' : 0 ≤ s := le_of_lt hs
    rw [Real.norm_of_nonneg (demagIntegrand_nonneg hs')]
    have h1 := demagIntegrand_nonneg (a := a) (b := b) (c := c) hs'
    have h2 := demagIntegrand_nonneg (a := b) (b := c) (c := a) hs'
    have h3 := demagIntegrand_nonneg (a := c) (b := a) (c := b) hs'
    unfold sumIntegrand
    rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  have hIa := hPiece a b c (Or.inl ⟨rfl, rfl, rfl⟩)
  have hIb := hPiece b c a (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hIc := hPiece c a b (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hSplit : ∫ s in Ioi (0 : ℝ), sumIntegrand a b c s =
      (∫ s in Ioi (0 : ℝ), demagIntegrand a b c s) + (∫ s in Ioi (0 : ℝ), demagIntegrand b c a s) +
        ∫ s in Ioi (0 : ℝ), demagIntegrand c a b s := by
    unfold sumIntegrand
    rw [integral_add (f := fun s => demagIntegrand a b c s + demagIntegrand b c a s)
      (hIa.add hIb) hIc, integral_add hIa hIb]
  have hF0 : F 0 = -2 / (a * b * c) := by
    simp only [hF, ellipsoidCubic, add_zero]
    rw [show a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hTotal : (∫ s in Ioi (0 : ℝ), demagIntegrand a b c s) +
      (∫ s in Ioi (0 : ℝ), demagIntegrand b c a s) +
      (∫ s in Ioi (0 : ℝ), demagIntegrand c a b s) = 2 / (a * b * c) := by
    rw [← hSplit, hVal, hF0]
    ring
  have hNb : demagFactor b c a = a * b * c / 2 * ∫ s in Ioi (0 : ℝ), demagIntegrand b c a s := by
    simp only [demagFactor, demagIntegrand]
    ring
  have hNc : demagFactor c a b = a * b * c / 2 * ∫ s in Ioi (0 : ℝ), demagIntegrand c a b s := by
    simp only [demagFactor, demagIntegrand]
    ring
  have hNa : demagFactor a b c = a * b * c / 2 * ∫ s in Ioi (0 : ℝ), demagIntegrand a b c s := rfl
  rw [hNa, hNb, hNc, ← mul_add, ← mul_add, hTotal]
  field_simp

/-- A sphere has demagnetizing factor `N = 1/3` along every axis. -/
theorem demagFactor_sphere (a : ℝ) (ha : 0 < a) : demagFactor a a a = 1 / 3 := by
  have h := demagFactor_sum a a a ha ha ha
  linarith

/-- Interior field of a uniformly magnetized sphere: `H_in = −N M = −M/3`. -/
theorem sphere_internalField (a : ℝ) (ha : 0 < a) (M : Fin 3 → ℝ) :
    -(demagFactor a a a) • M = -(1 / 3 : ℝ) • M := by
  rw [demagFactor_sphere a ha]

end Coelestis.MaterialsResponse
