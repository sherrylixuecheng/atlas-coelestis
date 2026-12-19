import Coelestis.CondensedMatter.HaldaneValleyIndex
import Coelestis.CondensedMatter.HaldaneBlochGaugeCharts

/-!
# CD-14 · Global occupied-band chart in the Haldane exterior region

When the squared onsite mass exceeds the squared critical mass, the two
valleys have the same mass sign. An explicit occupied eigenvector then
avoids its chart singularity everywhere on the Brillouin torus. The
section is smooth and periodic in both angles and trivializes the
occupied line in this parameter region. The nonzero winding in the
opposite-mass region is a separate calculation.
-/

set_option autoImplicit false
open Complex Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def haldaneAngleX (k : ℝ × ℝ) : ℝ :=
  1 + Real.cos k.1 + Real.cos k.2

noncomputable def haldaneAngleY (k : ℝ × ℝ) : ℝ :=
  Real.sin k.1 + Real.sin k.2

noncomputable def haldaneAngleZ (m c : ℝ) (k : ℝ × ℝ) : ℝ :=
  haldaneMass m c (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)

noncomputable def haldaneAngleRadius (m c : ℝ) (k : ℝ × ℝ) : ℝ :=
  Real.sqrt (haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2 + haldaneAngleZ m c k ^ 2)

/-- Pick the occupied chart using the sign of the onsite mass. -/
noncomputable def haldaneExteriorGauge (m c : ℝ) (k : ℝ × ℝ) : Fin 2 → ℂ :=
  let x := haldaneAngleX k
  let y := haldaneAngleY k
  let z := haldaneAngleZ m c k
  let r := haldaneAngleRadius m c k
  if 0 < m then haldaneSouthChart (-x) (-y) (-z) r
  else haldaneNorthChart (-x) (-y) (-z) r

theorem haldane_exterior_valley_sign (m c : ℝ) (k : ℝ × ℝ)
    (hg : 27 * c ^ 2 < m ^ 2) (hx : haldaneAngleX k = 0) (hy : haldaneAngleY k = 0) :
    0 < m * haldaneAngleZ m c k := by
  obtain ⟨_, _, _, hs, _, hm⟩ := haldane_valley_mass_orientation m c
    (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)
    (by linarith [Real.sin_sq_add_cos_sq k.1])
    (by linarith [Real.sin_sq_add_cos_sq k.2]) hx hy
  have hd : (6 * c * Real.sin k.1) ^ 2 = 27 * c ^ 2 := by
    linear_combination 36 * c ^ 2 * hs
  have hmabs : |6 * c * Real.sin k.1| < |m| := by
    by_contra! hn
    have hsq := mul_self_le_mul_self (abs_nonneg m) hn
    simp only [← pow_two, sq_abs, hd] at hsq
    linarith
  have hn := neg_abs_le (6 * c * Real.sin k.1)
  have hp := le_abs_self (6 * c * Real.sin k.1)
  rw [haldaneAngleZ, hm]
  rcases lt_or_ge 0 m with hm' | hm'
  · rw [abs_of_pos hm'] at hmabs
    exact mul_pos hm' (by linarith)
  · have hneg : m < 0 := lt_of_le_of_ne hm' (by
      intro h
      rw [h] at hg
      nlinarith [sq_nonneg c])
    rw [abs_of_neg hneg] at hmabs
    exact mul_pos_of_neg_of_neg hneg (by linarith)

theorem haldane_exterior_global_gauge (m c : ℝ) (hg : 27 * c ^ 2 < m ^ 2) :
    (∀ k, haldaneExteriorGauge m c k ≠ 0 ∧
      haldanePauliMatrix (haldaneAngleX k) (haldaneAngleY k) (haldaneAngleZ m c k) *ᵥ
        haldaneExteriorGauge m c k =
          (-(haldaneAngleRadius m c k : ℂ)) • haldaneExteriorGauge m c k) ∧
    (∀ i, ContDiff ℝ 2 (fun k => haldaneExteriorGauge m c k i)) ∧
    (∀ k, haldaneExteriorGauge m c (k.1 + 2 * Real.pi, k.2) = haldaneExteriorGauge m c k) ∧
    (∀ k, haldaneExteriorGauge m c (k.1, k.2 + 2 * Real.pi) = haldaneExteriorGauge m c k) := by
  have hrad (k : ℝ × ℝ) :
      0 < haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2 + haldaneAngleZ m c k ^ 2 := by
    by_contra! hn
    have hx : haldaneAngleX k = 0 := by
      by_contra hx
      nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (haldaneAngleY k), sq_nonneg (haldaneAngleZ m c k)]
    have hy : haldaneAngleY k = 0 := by
      by_contra hy
      nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (haldaneAngleX k), sq_nonneg (haldaneAngleZ m c k)]
    have hz : haldaneAngleZ m c k = 0 := by
      by_contra hz
      nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (haldaneAngleX k), sq_nonneg (haldaneAngleY k)]
    have hs := haldane_exterior_valley_sign m c k hg hx hy
    simpa only [hz, mul_zero, lt_self_iff_false] using hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    let x := haldaneAngleX k
    let y := haldaneAngleY k
    let z := haldaneAngleZ m c k
    let r := haldaneAngleRadius m c k
    have hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (hrad k).le
    have hrp : 0 < r := Real.sqrt_pos.mpr (hrad k)
    have hneg : haldanePauliMatrix (-x) (-y) (-z) = -haldanePauliMatrix x y z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [haldanePauliMatrix] <;> ring
    have hCharts := haldane_chart_eigenvectors (-x) (-y) (-z) r (by simpa using hr)
    have hEig (u : Fin 2 → ℂ)
        (h : haldanePauliMatrix (-x) (-y) (-z) *ᵥ u = (r : ℂ) • u) :
        haldanePauliMatrix x y z *ᵥ u = (-(r : ℂ)) • u := by
      rw [hneg, Matrix.neg_mulVec] at h
      rw [neg_smul, ← h, neg_neg]
    have hValley (he : r ^ 2 = z ^ 2) : 0 < m * z := by
      have hx : x = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn, sq_nonneg y]
      have hy : y = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn, sq_nonneg x]
      exact haldane_exterior_valley_sign m c k hg hx hy
    change (if 0 < m then haldaneSouthChart (-x) (-y) (-z) r
      else haldaneNorthChart (-x) (-y) (-z) r) ≠ 0 ∧
      haldanePauliMatrix x y z *ᵥ haldaneExteriorGauge m c k =
        (-(r : ℂ)) • haldaneExteriorGauge m c k
    by_cases hm : 0 < m
    · simp only [hm, if_true, haldaneExteriorGauge]
      refine ⟨(haldane_chart_nonzero (-x) (-y) (-z) r).2 ?_, hEig _ hCharts.2⟩
      intro hz
      have he : r = -z := by linarith
      have hs := hValley (by rw [he, neg_sq])
      have hzn : z < 0 := by linarith
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm.le hzn.le)) hs
    · simp only [hm, if_false, haldaneExteriorGauge]
      refine ⟨(haldane_chart_nonzero (-x) (-y) (-z) r).1 ?_, hEig _ hCharts.1⟩
      intro hz
      have he : r = z := by linarith
      have hs := hValley (by rw [he])
      have hzp : 0 < z := by linarith
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) hzp.le)) hs
  · intro i
    have hx : ContDiff ℝ 2 haldaneAngleX := by unfold haldaneAngleX; fun_prop
    have hy : ContDiff ℝ 2 haldaneAngleY := by unfold haldaneAngleY; fun_prop
    have hz : ContDiff ℝ 2 (haldaneAngleZ m c) := by
      unfold haldaneAngleZ haldaneMass
      fun_prop
    have hr : ContDiff ℝ 2 (haldaneAngleRadius m c) :=
      (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).sqrt (fun k => (hrad k).ne')
    have hxc := Complex.ofRealCLM.contDiff.comp hx
    have hyc := Complex.ofRealCLM.contDiff.comp hy
    have hzc := Complex.ofRealCLM.contDiff.comp hz
    have hrc := Complex.ofRealCLM.contDiff.comp hr
    by_cases hm : 0 < m <;> fin_cases i <;>
      simp [haldaneExteriorGauge, hm, haldaneNorthChart, haldaneSouthChart] <;>
      first | simpa using hrc.add hzc.neg | simpa using hrc.sub hzc.neg |
        simpa using hxc.neg.add (hyc.neg.mul (contDiff_const (c := I))) |
        simpa using hxc.neg.sub (hyc.neg.mul (contDiff_const (c := I)))
  · intro k
    simp [haldaneExteriorGauge, haldaneAngleRadius, haldaneAngleX, haldaneAngleY,
      haldaneAngleZ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro k
    simp [haldaneExteriorGauge, haldaneAngleRadius, haldaneAngleX, haldaneAngleY,
      haldaneAngleZ, Real.cos_add_two_pi, Real.sin_add_two_pi]

end Coelestis.CondensedMatter
