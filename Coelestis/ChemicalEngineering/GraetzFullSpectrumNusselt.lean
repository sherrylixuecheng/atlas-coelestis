import Coelestis.ChemicalEngineering.GraetzHilbertSchmidt

/-!
# CE-10 · Limiting Nusselt number of the full-spectrum Graetz series, without majorant inputs

Theory. The Graetz problem (fully developed Hagen–Poiseuille flow in a circular tube, uniform
wall temperature, axial conduction neglected). Consider the eigenfunction series
`θ(r,z) = ∑ c_q R_q(r) e^{−q z}` over **all** Graetz eigenvalues `q` (the zeros of the wall value
`Y(1; q)` of the CE-16 series), with weighted projection coefficients `c_q` of a positive
continuous inlet profile `f`.

Result (`graetz_full_spectrum_nusselt_limit`). The local Nusselt number of this series, defined
from its true wall derivative and mixing-cup integral, tends to `q₀/2`, where `q₀` is the
eigenvalue of the positive first mode, and `3.6565 < q₀/2 < 3.657`. No summability or
majorant hypothesis is assumed: they are discharged here.

Proof.
* The eigenvalue set is countable, since eigenvalues below any bound are finite (CE-10.14).
* Mode bounds on `[0,1]`: `R_q(r)² ≤ 4 q² ‖R_q‖²` (CE-10.16). At the axis `R_q(0) = 1`, so
  `‖R_q‖² ≥ 1/(4q²)`.
* Slope bound on `(0,2)` from the factorial coefficient bound of CE-16:
  `|R_q'(r)| ≤ 4 e^{8(1+q)}`.
* Coefficient bounds by Bessel's inequality (CE-10.9, CE-10.17): `|c_q| ‖R_q‖ ≤ ‖f‖` and
  `|c_q| ≤ 2 q ‖f‖`.
* Hence `|c_q| B_q e^{−q z} ≤ C e^{−q}` for `z ≥ 10`, which is summable by CE-10.15.
* CE-10.6 (in its `z ≥ z₀` form) then gives the limit.

Not covered: that this series is the solution of the Graetz PDE with inlet profile `f`
(completeness of the eigenfunctions in weighted `L²`, and the inlet limit `z → 0⁺`). The
majorant used here is crude and valid only for `z ≥ 10`, so the PDE statement of CE-10.8
(which needs every `z > 0`) is not discharged for the full spectrum.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Bound of the slope series from the factorial coefficient bound: `|Y'(x; q)| ≤ e^{8(1+|q|)}`
for `|x| ≤ 4`. -/
theorem graetzSeriesSlope_abs_le (q x : ℝ) (hx : |x| ≤ 4) :
    |graetzSeriesSlope q x| ≤ Real.exp (2 * (1 + |q|) * 4) := by
  have hS := NormedSpace.expSeries_div_hasSum_exp (2 * (1 + |q|) * 4 : ℝ)
  rw [← congrFun Real.exp_eq_exp_ℝ] at hS
  have h := tsum_of_norm_bounded hS (fun j => by
    rw [Real.norm_eq_abs]
    exact graetz_powerSeries_deriv_term_bound (graetzCoeff q) (1 + |q|) (by positivity)
      (graetzCoeff_bound' q) j x 4 (by norm_num) hx)
  simpa [graetzSeriesSlope, Real.norm_eq_abs] using h

/-- Slope bound of a regular profile on `(0,2)`. -/
theorem graetzModeSlope_abs_le (q r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 2) :
    |graetzModeSlope q r| ≤ 4 * Real.exp (2 * (1 + |q|) * 4) := by
  have hx : |r ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2]
  have h := graetzSeriesSlope_abs_le q (r ^ 2) hx
  unfold graetzModeSlope
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr.1]
  have hE := Real.exp_pos (2 * (1 + |q|) * 4)
  nlinarith [hr.1, hr.2, abs_nonneg (graetzSeriesSlope q (r ^ 2))]

/-- Lower bound of the weighted norm of a normalized mode: `1 ≤ 4 q² ‖R_q‖²`. -/
theorem graetz_mode_norm_lower (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    1 ≤ 4 * q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
  have hT : Tendsto (fun r => graetzMode q r ^ 2) (𝓝[>] 0) (𝓝 (graetzMode q 0 ^ 2)) :=
    (((graetzMode_continuous q).pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [graetzMode_zero, one_pow] at hT
  refine le_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact graetz_mode_sq_le q hWall ⟨hr.1, hr.2.le⟩

/-- Uniform bound of a normalized mode on `[0,1]`: `|R_q(r)| ≤ 2|q| ‖R_q‖ + 1`. -/
theorem graetz_mode_abs_le (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    |graetzMode q r| ≤ 2 * |q| *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1 := by
  set N := ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 with hN
  have hpos : 0 ≤ 2 * |q| * Real.sqrt N := by positivity
  rcases hr.1.eq_or_lt with h0 | h0
  · rw [← h0, graetzMode_zero]; norm_num; linarith
  · have h := Real.abs_le_sqrt (graetz_mode_sq_le q hWall ⟨h0, hr.2⟩)
    have e : Real.sqrt (4 * q ^ 2 * N) = 2 * |q| * Real.sqrt N := by
      have : 4 * q ^ 2 * N = (2 * |q|) ^ 2 * N := by rw [mul_pow, sq_abs]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [← hN, e] at h
    linarith

/-- Bessel bounds for a projection coefficient: `|c_q| ‖R_q‖ ≤ ‖f‖` and `|c_q| ≤ 2|q| ‖f‖`. -/
theorem graetz_proj_coeff_bounds (f : ℝ → ℝ) (hf : Continuous f) (q : ℝ)
    (hWall : graetzSeries q 1 = 0) :
    |graetzProjCoeff f q| *
        Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) ∧
    |graetzProjCoeff f q| ≤
      2 * |q| * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) := by
  set N := ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 with hN
  set P := ∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * graetzMode q s with hP
  set Ff := ∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s with hFf
  have hNpos : 0 < N := graetz_mode_norm_pos q
  have hNN : (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s * graetzMode q s) = N := by
    rw [hN]; congr 1; ext s; ring
  have hB := graetz_weighted_bessel f {q} graetzMode hf (fun k _ => graetzMode_continuous k)
    (fun k hk j hj hkj => by
      rw [Finset.mem_singleton] at hk hj; exact absurd (hk.trans hj.symm) hkj)
    (fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; rw [hNN]; exact hNpos)
  rw [Finset.sum_singleton, hNN] at hB
  have hc : graetzProjCoeff f q = P / N := rfl
  have hc1 : (graetzProjCoeff f q * Real.sqrt N) ^ 2 ≤ Ff := by
    rw [hc, mul_pow, Real.sq_sqrt hNpos.le, div_pow]
    calc P ^ 2 / N ^ 2 * N = P ^ 2 / N := by field_simp
      _ ≤ Ff := hB
  have hlow := graetz_mode_norm_lower q hWall
  rw [← hN] at hlow
  have hFf0 : 0 ≤ Ff := le_trans (div_nonneg (sq_nonneg _) hNpos.le) hB
  have hc2 : (graetzProjCoeff f q) ^ 2 ≤ (2 * |q|) ^ 2 * Ff := by
    rw [hc, div_pow]
    have h1 : P ^ 2 / N ^ 2 = (P ^ 2 / N) * (1 / N) := by field_simp
    have h2 : 1 / N ≤ 4 * q ^ 2 := by
      rw [div_le_iff₀ hNpos]; linarith
    rw [h1, mul_pow, sq_abs]
    calc P ^ 2 / N * (1 / N) ≤ Ff * (4 * q ^ 2) :=
          mul_le_mul hB h2 (by positivity) hFf0
      _ = 2 ^ 2 * q ^ 2 * Ff := by ring
  refine ⟨?_, ?_⟩
  · have := Real.abs_le_sqrt hc1
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  · have := Real.abs_le_sqrt hc2
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at this

/-- **Limiting Nusselt number of the full-spectrum Graetz series.** For a positive continuous
inlet profile, the series over all Graetz eigenvalues with projection coefficients has local
Nusselt number tending to `q₀/2`, with `3.6565 < q₀/2 < 3.657`, where `q₀` is the eigenvalue
of the positive first mode. -/
theorem graetz_full_spectrum_nusselt_limit (f : ℝ → ℝ) (hf : Continuous f)
    (hfPos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    ∃ q₀ : ℝ, graetzSeries q₀ 1 = 0 ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q₀ x) ∧
      Tendsto (graetzLocalNusselt (fun q : {q : ℝ // graetzSeries q 1 = 0} => q.1) f) atTop
        (𝓝 (q₀ / 2)) ∧ 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 := by
  obtain ⟨q₀, -, -, hWall₀, hFirst⟩ := graetz_first_mode_series
  -- the eigenvalues form a countable set
  have hcount : {q : ℝ | graetzSeries q 1 = 0}.Countable := by
    have e : {q : ℝ | graetzSeries q 1 = 0} =
        ⋃ n : ℕ, {q : ℝ | graetzSeries q 1 = 0 ∧ q ≤ n} := by
      ext q; simp only [Set.mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨⌈q⌉₊, h, Nat.le_ceil q⟩, fun ⟨_, h, _⟩ => h⟩
    rw [e]
    exact countable_iUnion fun n => (graetz_eigenvalues_le_finite n).countable
  have : Countable {q : ℝ // graetzSeries q 1 = 0} := hcount.to_subtype
  set ι := {q : ℝ // graetzSeries q 1 = 0}
  set qv : ι → ℝ := fun q => q.1 with hqv
  set F₀ := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) with hF₀
  set Nn : ℝ → ℝ := fun q => ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2
    with hNn
  set E : ℝ → ℝ := fun q => 4 * Real.exp (2 * (1 + |q|) * 4) with hE
  set B : ι → ℝ := fun i => 2 * |i.1| * Real.sqrt (Nn i.1) + 1 + E i.1 with hB
  have hqpos : ∀ i : ι, 0 < i.1 := fun i => by linarith [graetz_series_eigenvalue_gt i.1 i.2]
  have hEpos : ∀ q, 0 ≤ E q := fun q => by simp only [hE]; positivity
  have hBR : ∀ i : ι, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (qv i) r| ≤ B i := by
    intro i r hr
    have := graetz_mode_abs_le i.1 i.2 hr
    simp only [hB, hqv]; linarith [hEpos i.1]
  have hBS : ∀ i : ι, ∀ r ∈ Ioo (0 : ℝ) 2, |graetzModeSlope (qv i) r| ≤ B i := by
    intro i r hr
    have := graetzModeSlope_abs_le i.1 r hr
    have h1 : 0 ≤ 2 * |i.1| * Real.sqrt (Nn i.1) := by positivity
    simp only [hB, hqv, hE] at this ⊢; linarith
  -- the downstream majorant for `z ≥ 10`
  have hSum : ∀ z, 10 ≤ z → Summable fun i : ι =>
      |graetzProjCoeff f (qv i)| * B i * Real.exp (-(qv i * z)) := by
    intro z hz
    have hexp := graetz_eigenvalue_exp_summable qv Subtype.val_injective (fun i => i.2) one_pos
    refine Summable.of_nonneg_of_le (fun i => by
        have := hEpos i.1
        have : 0 ≤ B i := by simp only [hB]; positivity
        positivity) (fun i => ?_) (hexp.mul_left (12 * F₀ * Real.exp 8))
    have hq := hqpos i
    obtain ⟨hc1, hc2⟩ := graetz_proj_coeff_bounds f hf i.1 i.2
    simp only [hqv] at hc1 hc2 ⊢
    rw [abs_of_pos hq] at hc2
    set c := |graetzProjCoeff f i.1|
    have hF0 : 0 ≤ F₀ := Real.sqrt_nonneg _
    have hc0 : 0 ≤ c := abs_nonneg _
    -- `|c| B ≤ 12 F₀ e⁸ · q e^{8q}`
    have hE8 : E i.1 = 4 * Real.exp 8 * Real.exp (8 * i.1) := by
      simp only [hE, abs_of_pos hq]
      rw [mul_assoc 4 (Real.exp 8), ← Real.exp_add]; congr 2; ring
    have hexp8 : 1 ≤ Real.exp 8 * Real.exp (8 * i.1) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hcB : c * B i ≤ 12 * F₀ * Real.exp 8 * (i.1 * Real.exp (8 * i.1)) := by
      have hB' : B i = 2 * i.1 * Real.sqrt (Nn i.1) + 1 + E i.1 := by
        simp only [hB, abs_of_pos hq]
      rw [hB', hE8]
      have h1 : c * (2 * i.1 * Real.sqrt (Nn i.1)) ≤ 2 * i.1 * F₀ := by
        have : c * Real.sqrt (Nn i.1) ≤ F₀ := hc1
        nlinarith
      have hK := Real.exp_pos 8
      have hK' := Real.exp_pos (8 * i.1)
      have h2 : c ≤ 2 * i.1 * F₀ := hc2
      have h3 : c * (4 * Real.exp 8 * Real.exp (8 * i.1)) ≤
          2 * i.1 * F₀ * (4 * Real.exp 8 * Real.exp (8 * i.1)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : 2 * i.1 * F₀ ≤ 2 * i.1 * F₀ * (Real.exp 8 * Real.exp (8 * i.1)) := by
        have : 0 ≤ 2 * i.1 * F₀ := by positivity
        nlinarith
      nlinarith
    -- `q e^{8q} e^{−qz} ≤ e^{−q}` for `z ≥ 10`
    have hdecay : i.1 * Real.exp (8 * i.1) * Real.exp (-(i.1 * z)) ≤ Real.exp (-(i.1 * 1)) := by
      have hxe : i.1 * Real.exp (-i.1) ≤ 1 := by
        have h1 : i.1 ≤ Real.exp i.1 := by linarith [Real.add_one_le_exp i.1]
        calc i.1 * Real.exp (-i.1) ≤ Real.exp i.1 * Real.exp (-i.1) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have hz' : Real.exp (8 * i.1) * Real.exp (-(i.1 * z)) ≤
          Real.exp (-i.1) * Real.exp (-(i.1 * 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc i.1 * Real.exp (8 * i.1) * Real.exp (-(i.1 * z))
          = i.1 * (Real.exp (8 * i.1) * Real.exp (-(i.1 * z))) := by ring
        _ ≤ i.1 * (Real.exp (-i.1) * Real.exp (-(i.1 * 1))) :=
            mul_le_mul_of_nonneg_left hz' hq.le
        _ = (i.1 * Real.exp (-i.1)) * Real.exp (-(i.1 * 1)) := by ring
        _ ≤ 1 * Real.exp (-(i.1 * 1)) :=
            mul_le_mul_of_nonneg_right hxe (Real.exp_pos _).le
        _ = Real.exp (-(i.1 * 1)) := one_mul _
    have hK : 0 ≤ 12 * F₀ * Real.exp 8 := by positivity
    calc c * B i * Real.exp (-(i.1 * z))
        ≤ 12 * F₀ * Real.exp 8 * (i.1 * Real.exp (8 * i.1)) * Real.exp (-(i.1 * z)) :=
          mul_le_mul_of_nonneg_right hcB (Real.exp_pos _).le
      _ = 12 * F₀ * Real.exp 8 *
            (i.1 * Real.exp (8 * i.1) * Real.exp (-(i.1 * z))) := by ring
      _ ≤ 12 * F₀ * Real.exp 8 * Real.exp (-(i.1 * 1)) :=
          mul_le_mul_of_nonneg_left hdecay hK
  have h := graetz_series_nusselt_limit (ι := ι) ⟨q₀, hWall₀⟩ qv B f 10 (fun i => i.2) hFirst
    (fun i hi h => hi (Subtype.ext h)) hf.continuousOn hfPos hBR hBS hSum
  exact ⟨q₀, hWall₀, hFirst, h⟩

end Coelestis.ChemicalEngineering
