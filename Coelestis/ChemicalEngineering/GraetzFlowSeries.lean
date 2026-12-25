import Coelestis.ChemicalEngineering.GraetzInletLimit
import Coelestis.ChemicalEngineering.GraetzFullSpectrumNusselt
import Coelestis.ChemicalEngineering.GraetzSeriesPDE

/-!
# CE-10 · The full-spectrum Graetz series: PDE for every `z > 0`, and it is the `L²` flow

Theory. For a continuous inlet profile `f`, the Graetz temperature is the eigenfunction series
`θ(r,z) = ∑_q c_q R_q(r) e^{−q z}` over all Graetz eigenvalues `q` (`graetzSeries q 1 = 0`), with
projection coefficients `c_q = ∫ w f R_q / ∫ w R_q²` and `w(r) = r (1 − r²)`
(`graetzSeriesTemperature (fun q : GraetzIndex => q.1) f`). This module shows that this one
object solves the whole Graetz problem.

Results.
* `graetzModeSlope_abs_le_poly`: `|R_q'(r)| ≤ |q| (2|q| ‖R_q‖ + 1) r` on `(0,1]`, a bound polynomial
  in `q` (from the flux `r R' = −q ∫₀ʳ w R` and the sup bound of `GraetzFullSpectrumNusselt`).
* `graetz_coeff_mode_abs_le`: `|c_q R_q(r)| ≤ 4 q ‖f‖_w` on `[0,1]`.
* `graetz_full_spectrum_solves_pde`: for every `z > 0` and `r ∈ (0,1)` the series satisfies
  `∂_r (r ∂_r θ) = r (1 − r²) ∂_z θ`, with no majorant hypotheses.
* `graetzFlow_eq_series`: for `z > 0` the `L²` flow of `GraetzInletLimit` started from `√w f` is,
  almost everywhere on `(0,1)`, `√w · θ(·, z)`.
* `graetz_series_inlet_limit`: `∫₀¹ w (θ(·,z) − f)² → 0` as `z → 0⁺`.
* `graetz_problem_solution`: wall condition, `z`-differentiability and the Graetz equation for
  `z > 0`, and the weighted-`L²` inlet limit, all for the same series.

Assumptions: only that `f` is continuous (on `ℝ`; only its values on `[0,1]` matter).

Not covered: pointwise or uniform convergence at the inlet `z = 0`, regularity of the series on the
axis `r = 0` beyond continuity, exact zero counting of the modes (and `q_k ∼ k²`), uniqueness of
the PDE solution, and the Lévêque short-entrance limit `Nu ∝ Gz^{1/3}` of this series (Lévêque is
formalized only as the separate linear-shear model CE-14).

Proof sketch. The slope bound is the mean-value inequality for the flux. Summability of
`q e^{−qz}` and `q² e^{−qz}` comes from `x e^{−x} ≤ 1` and the summability of `e^{−qz}`
(`graetz_eigenvalue_exp_summable`). The identification compares Hilbert-basis coordinates:
`⟪e_q, √w θ(z)⟫` is computed by exchanging sum and integral (dominated convergence with the bound
`4 q ‖f‖ e^{−qz}`) and weighted orthogonality, giving `e^{−qz} ⟪e_q, √w f⟫`.

Catalogue: CE-10 (propositions CE-10.33 – CE-10.37). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville

private theorem fs_weight_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ graetzRadialWeight r := by
  unfold graetzRadialWeight
  exact mul_nonneg hr.1 (by nlinarith [hr.1, hr.2])

private theorem fs_weight_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : graetzRadialWeight r ≤ r := by
  unfold graetzRadialWeight
  nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sq_nonneg r)]

private theorem fs_sqrt_weight_le_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (graetzRadialWeight r) ≤ 1 := by
  rw [Real.sqrt_le_one]
  exact (fs_weight_le hr).trans hr.2

/-- `q e^{−qz} ≤ (2/z) e^{−qz/2}` for `q ≥ 0`, `z > 0`. -/
private theorem fs_mul_exp_le {q z : ℝ} (_hq : 0 ≤ q) (hz : 0 < z) :
    q * Real.exp (-(q * z)) ≤ 2 / z * Real.exp (-(q * (z / 2))) := by
  have hx : q * (z / 2) ≤ Real.exp (q * (z / 2)) := by
    linarith [Real.add_one_le_exp (q * (z / 2))]
  have hE := Real.exp_pos (-(q * (z / 2)))
  have hk : q * (z / 2) * Real.exp (-(q * (z / 2))) ≤ 1 := by
    calc q * (z / 2) * Real.exp (-(q * (z / 2)))
        ≤ Real.exp (q * (z / 2)) * Real.exp (-(q * (z / 2))) :=
          mul_le_mul_of_nonneg_right hx hE.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have he : Real.exp (-(q * z)) = Real.exp (-(q * (z / 2))) * Real.exp (-(q * (z / 2))) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have hz2 : 0 ≤ 2 / z := by positivity
  calc q * (Real.exp (-(q * (z / 2))) * Real.exp (-(q * (z / 2))))
      = 2 / z * (q * (z / 2) * Real.exp (-(q * (z / 2)))) * Real.exp (-(q * (z / 2))) := by
        field_simp
    _ ≤ 2 / z * 1 * Real.exp (-(q * (z / 2))) := by gcongr
    _ = 2 / z * Real.exp (-(q * (z / 2))) := by ring

/-- `∑_q q e^{−qz}` converges for `z > 0`. -/
theorem graetz_eigenvalue_mul_exp_summable {z : ℝ} (hz : 0 < z) :
    Summable fun i : GraetzIndex => i.1 * Real.exp (-(i.1 * z)) := by
  have hs := graetz_eigenvalue_exp_summable (fun i : GraetzIndex => i.1) Subtype.val_injective
    (fun i => i.2) (half_pos hz)
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (graetzIndex_pos i).le (Real.exp_pos _).le)
    (fun i => fs_mul_exp_le (graetzIndex_pos i).le hz) (hs.mul_left (2 / z))

/-- `∑_q q² e^{−qz}` converges for `z > 0`. -/
theorem graetz_eigenvalue_sq_mul_exp_summable {z : ℝ} (hz : 0 < z) :
    Summable fun i : GraetzIndex => i.1 ^ 2 * Real.exp (-(i.1 * z)) := by
  have hs := graetz_eigenvalue_mul_exp_summable (half_pos hz)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hs.mul_left (2 / z))
  have h := fs_mul_exp_le (graetzIndex_pos i).le hz
  have hq := (graetzIndex_pos i).le
  calc i.1 ^ 2 * Real.exp (-(i.1 * z)) = i.1 * (i.1 * Real.exp (-(i.1 * z))) := by ring
    _ ≤ i.1 * (2 / z * Real.exp (-(i.1 * (z / 2)))) := mul_le_mul_of_nonneg_left h hq
    _ = 2 / z * (i.1 * Real.exp (-(i.1 * (z / 2)))) := by ring

/-- **Polynomial slope bound** of a normalized Graetz mode on `(0,1]`:
`|R_q'(r)| ≤ |q| (2|q| ‖R_q‖ + 1) r`. -/
theorem graetzModeSlope_abs_le_poly (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    |graetzModeSlope q r| ≤ |q| * (2 * |q| *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1) * r := by
  set M := 2 * |q| *
    Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1 with hMdef
  have hM : ∀ s ∈ Icc (0 : ℝ) 1, |graetzMode q s| ≤ M := fun s hs => graetz_mode_abs_le q hWall hs
  have hMnn : 0 ≤ M := by positivity
  have hJ := norm_image_sub_le_of_norm_deriv_le_segment' (f := graetzModeFlux q)
    (f' := fun s => -q * (s * (1 - s ^ 2)) * graetzMode q s) (C := |q| * M * r)
    (fun s _ => (graetzModeFlux_hasDerivAt q s).hasDerivWithinAt) (fun s hs => by
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
      have hw0 := fs_weight_nonneg hsI
      have hw1 := fs_weight_le hsI
      have e : -q * (s * (1 - s ^ 2)) * graetzMode q s =
          -q * graetzRadialWeight s * graetzMode q s := rfl
      simp only [Real.norm_eq_abs]
      rw [e, abs_mul, abs_mul, abs_neg, abs_of_nonneg hw0]
      calc |q| * graetzRadialWeight s * |graetzMode q s| ≤ |q| * r * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hw1.trans hs.2.le) (abs_nonneg _))
              (hM s hsI) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hr.1.le)
        _ = |q| * M * r := by ring) r ⟨hr.1.le, le_rfl⟩
  rw [graetzModeFlux_zero, sub_zero, sub_zero, Real.norm_eq_abs, graetzModeFlux_eq, abs_mul,
    abs_of_pos hr.1] at hJ
  have h2 : r * |graetzModeSlope q r| ≤ r * (|q| * M * r) := by linarith
  exact le_of_mul_le_mul_left h2 hr.1

/-- `|c_q R_q(r)| ≤ 4 q ‖f‖_w` on `[0,1]`. -/
theorem graetz_coeff_mode_abs_le (f : ℝ → ℝ) (hf : Continuous f) (q : ℝ)
    (hWall : graetzSeries q 1 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |graetzProjCoeff f q * graetzMode q r| ≤
      4 * q * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) := by
  have hq : 0 < q := by linarith [graetz_series_eigenvalue_gt q hWall]
  obtain ⟨h1, h2⟩ := graetz_proj_coeff_bounds f hf q hWall
  have hM := graetz_mode_abs_le q hWall hr
  rw [abs_of_pos hq] at h2 hM
  rw [abs_mul]
  set N := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2)
  set Nf := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s)
  calc |graetzProjCoeff f q| * |graetzMode q r| ≤ |graetzProjCoeff f q| * (2 * q * N + 1) :=
        mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    _ = 2 * q * (|graetzProjCoeff f q| * N) + |graetzProjCoeff f q| := by ring
    _ ≤ 2 * q * Nf + 2 * q * Nf :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    _ = 4 * q * Nf := by ring

/-- **The full-spectrum Graetz series solves the Graetz equation for every `z > 0`.** For a
continuous inlet profile and `r ∈ (0,1)`, `∂_r (r ∂_r θ) = r (1 − r²) ∂_z θ`. -/
theorem graetz_full_spectrum_solves_pde (f : ℝ → ℝ) (hf : Continuous f) (z r : ℝ)
    (hz : 0 < z) (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
        (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z ∧
      HasDerivAt
        (fun r' => r' * deriv (fun s => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f s z) r')
        (graetzRadialWeight r *
          deriv (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z) r := by
  set Nf := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) with hNf
  have hNf0 : 0 ≤ Nf := Real.sqrt_nonneg _
  -- the mode bound `M_q = 2 q ‖R_q‖ + 1`
  have hMnn : ∀ i : GraetzIndex, 0 ≤ 2 * i.1 *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1 :=
    fun i => add_nonneg (mul_nonneg (mul_nonneg zero_le_two (graetzIndex_pos i).le)
      (Real.sqrt_nonneg _)) zero_le_one
  refine graetz_series_solves_pde (fun q : GraetzIndex => q.1)
    (fun i => (1 + i.1) * (2 * i.1 *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1))
    f (fun i => i.2) ?_ ?_ ?_ z r hz hr
  · intro i s hs
    have hq := graetzIndex_pos i
    have h := graetz_mode_abs_le i.1 i.2 hs
    rw [abs_of_pos hq] at h
    have hM0 := hMnn i
    nlinarith
  · intro i s hs
    have hq := graetzIndex_pos i
    have h := graetzModeSlope_abs_le_poly i.1 i.2 ⟨hs.1, hs.2.le⟩
    rw [abs_of_pos hq] at h
    have hM0 := hMnn i
    have hle : i.1 * (2 * i.1 *
        Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1) * s ≤
        (1 + i.1) * (2 * i.1 *
          Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1) := by
      have h1 : i.1 * (2 * i.1 *
          Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1) * s ≤
          i.1 * (2 * i.1 *
            Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hs.2.le (mul_nonneg hq.le hM0)
      nlinarith
    exact h.trans hle
  · intro z' hz'
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      (((graetz_eigenvalue_mul_exp_summable hz').add
        (graetz_eigenvalue_sq_mul_exp_summable hz')).mul_left (4 * Nf))
    · exact mul_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg (by linarith [graetzIndex_pos i]) (hMnn i))) (Real.exp_pos _).le
    · have hq := graetzIndex_pos i
      obtain ⟨h1, h2⟩ := graetz_proj_coeff_bounds f hf i.1 i.2
      rw [abs_of_pos hq] at h2
      set N := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode i.1 s ^ 2)
      set c := |graetzProjCoeff f i.1|
      set E := Real.exp (-(i.1 * z'))
      have hE : 0 < E := Real.exp_pos _
      have hcM : c * (2 * i.1 * N + 1) ≤ 4 * i.1 * Nf := by
        have : c * (2 * i.1 * N + 1) = 2 * i.1 * (c * N) + c := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * i.1)]
      have hpos : 0 ≤ (1 + i.1) * E := mul_nonneg (by linarith) hE.le
      calc c * ((1 + i.1) * (2 * i.1 * N + 1)) * E = (1 + i.1) * E * (c * (2 * i.1 * N + 1)) := by
            ring
        _ ≤ (1 + i.1) * E * (4 * i.1 * Nf) := mul_le_mul_of_nonneg_left hcM hpos
        _ = 4 * Nf * (i.1 * E + i.1 ^ 2 * E) := by ring

/-! ### The series is the `L²` flow -/

/-- The Graetz eigenvalues form a countable set. -/
instance graetzIndex_countable : Countable GraetzIndex := by
  have h : {q : ℝ | graetzSeries q 1 = 0} = ⋃ n : ℕ, {q | graetzSeries q 1 = 0 ∧ q ≤ n} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hq
      obtain ⟨n, hn⟩ := exists_nat_ge q
      exact ⟨n, hq, hn⟩
    · rintro ⟨n, hq, -⟩
      exact hq
  have hc : {q : ℝ | graetzSeries q 1 = 0}.Countable := by
    rw [h]
    exact Set.countable_iUnion fun n => (graetz_eigenvalues_le_finite n).countable
  exact hc.to_subtype

theorem graetzInletFun_memLp (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) * f r) 2 vol01 := by
  have hc : Continuous fun r => Real.sqrt (graetzRadialWeight r) * f r :=
    graetzRadialWeight_continuous.sqrt.mul hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C ((ae_mem_Icc).mono fun y hy => hC y hy)

/-- The inlet profile `√w · f` in `L²(0,1)`. -/
noncomputable def graetzInletVec (f : ℝ → ℝ) (hf : Continuous f) : HL :=
  (graetzInletFun_memLp f hf).toLp

private theorem fs_term_bound (f : ℝ → ℝ) (hf : Continuous f) (i : GraetzIndex) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ‖graetzProjCoeff f i.1 * graetzMode i.1 r * Real.exp (-(i.1 * z))‖ ≤
      4 * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) *
        (i.1 * Real.exp (-(i.1 * z))) := by
  rw [Real.norm_eq_abs, abs_mul (graetzProjCoeff f i.1 * graetzMode i.1 r),
    abs_of_pos (Real.exp_pos _)]
  have h := graetz_coeff_mode_abs_le f hf i.1 i.2 hr
  calc |graetzProjCoeff f i.1 * graetzMode i.1 r| * Real.exp (-(i.1 * z))
      ≤ 4 * i.1 * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) *
          Real.exp (-(i.1 * z)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by ring

private theorem fs_series_continuousOn (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fun r => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z)
      (Icc (0 : ℝ) 1) := by
  unfold graetzSeriesTemperature
  exact continuousOn_tsum (fun i => (((continuous_const.mul (graetzMode_continuous i.1)).mul
      continuous_const)).continuousOn)
    ((graetz_eigenvalue_mul_exp_summable hz).mul_left _)
    (fun i r hr => fs_term_bound f hf i hr z)

private theorem fs_series_abs_le (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z‖ ≤
      ∑' i : GraetzIndex, 4 * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) *
        (i.1 * Real.exp (-(i.1 * z))) :=
  tsum_of_norm_bounded ((graetz_eigenvalue_mul_exp_summable hz).mul_left _).hasSum
    (fun i => fs_term_bound f hf i hr z)

theorem graetzSeriesVec_memLp (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) *
      graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) 2 vol01 := by
  have hc : ContinuousOn (fun r => Real.sqrt (graetzRadialWeight r) *
      graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) (Icc (0 : ℝ) 1) :=
    graetzRadialWeight_continuous.sqrt.continuousOn.mul (fs_series_continuousOn f hf hz)
  refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (∑' i : GraetzIndex, 4 * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) *
        (i.1 * Real.exp (-(i.1 * z)))) ((ae_mem_Icc).mono fun y hy => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := fs_series_abs_le f hf hz hy
  calc Real.sqrt (graetzRadialWeight y) *
        ‖graetzSeriesTemperature (fun q : GraetzIndex => q.1) f y z‖
      ≤ 1 * ‖graetzSeriesTemperature (fun q : GraetzIndex => q.1) f y z‖ :=
        mul_le_mul_of_nonneg_right (fs_sqrt_weight_le_one hy) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h

/-- Inner product of a symmetrized mode with an `L²` element given by a function. -/
private theorem fs_inner_symMode {q : ℝ} {X : HL} {x : ℝ → ℝ} (hX : (X : ℝ → ℝ) =ᵐ[vol01] x) :
    inner ℝ (graetzSymMode q) X =
      ∫ r in (0 : ℝ)..1, Real.sqrt (graetzRadialWeight r) * graetzMode q r * x r := by
  have hcoe : (graetzSymMode q : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r := MemLp.coeFn_toLp _
  rw [L2.inner_def, ← integral_vol01]
  refine integral_congr_ae ?_
  filter_upwards [hcoe, hX] with y hy hxy
  rw [hy, hxy]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem fs_sqrt_mul_sqrt {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (graetzRadialWeight r) * Real.sqrt (graetzRadialWeight r) = graetzRadialWeight r :=
  Real.mul_self_sqrt (fs_weight_nonneg hr)

private theorem fs_integral_congr_Icc {g h : ℝ → ℝ} (hgh : ∀ r ∈ Icc (0 : ℝ) 1, g r = h r) :
    (∫ r in (0 : ℝ)..1, g r) = ∫ r in (0 : ℝ)..1, h r :=
  intervalIntegral.integral_congr fun r hr => by
    rw [uIcc_of_le zero_le_one] at hr
    exact hgh r hr

/-- The weighted pairing of a mode with the series: only the matching term survives. -/
private theorem fs_pairing (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) (i : GraetzIndex) :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode i.1 r *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) =
      Real.exp (-(i.1 * z)) *
        ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode i.1 r := by
  set Nf := Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s)
  -- a bound for `w R_i` on `[0,1]`
  have hci : Continuous fun r => graetzRadialWeight r * graetzMode i.1 r :=
    graetzRadialWeight_continuous.mul (graetzMode_continuous i.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hci.continuousOn
  set F : GraetzIndex → ℝ → ℝ := fun j r => graetzRadialWeight r * graetzMode i.1 r *
    (graetzProjCoeff f j.1 * graetzMode j.1 r * Real.exp (-(j.1 * z))) with hFdef
  have hFc : ∀ j, Continuous (F j) := fun j =>
    hci.mul ((continuous_const.mul (graetzMode_continuous j.1)).mul continuous_const)
  have hFb : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, ‖F j r‖ ≤ ‖C‖ * (4 * Nf * (j.1 * Real.exp (-(j.1 * z)))) :=
    fun j r hr => by
      simp only [hFdef]
      rw [norm_mul]
      exact mul_le_mul ((hC r hr).trans (le_abs_self C)) (fs_term_bound f hf j hr z)
        (norm_nonneg _) (norm_nonneg _)
  have hsum : Summable fun j : GraetzIndex => ‖C‖ * (4 * Nf * (j.1 * Real.exp (-(j.1 * z)))) :=
    ((graetz_eigenvalue_mul_exp_summable hz).mul_left _).mul_left _
  have hHas := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := F) (f := fun r => ∑' j, F j r)
    (fun j _ => ‖C‖ * (4 * Nf * (j.1 * Real.exp (-(j.1 * z)))))
    (fun j => (hFc j).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun r hr => hFb j r
      (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hr)))
    (Eventually.of_forall fun _ _ => hsum) intervalIntegrable_const
    (Eventually.of_forall fun r hr => by
      have hr' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hr)
      exact (Summable.of_norm_bounded hsum fun j => hFb j r hr').hasSum)
  -- the left side is the integral of the tsum
  have hL : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode i.1 r *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) =
      ∫ r in (0 : ℝ)..1, ∑' j, F j r := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hFdef, graetzSeriesTemperature]
    rw [tsum_mul_left]
  -- only the term `j = i` survives
  have hNi : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode i.1 r ^ 2) ≠ 0 :=
    (graetz_mode_norm_pos i.1).ne'
  have hterm : ∀ j : GraetzIndex, (∫ r in (0 : ℝ)..1, F j r) =
      if j = i then Real.exp (-(i.1 * z)) *
        ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode i.1 r else 0 := by
    intro j
    have e : (∫ r in (0 : ℝ)..1, F j r) = graetzProjCoeff f j.1 * Real.exp (-(j.1 * z)) *
        ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode i.1 r * graetzMode j.1 r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hFdef]
      ring
    rw [e]
    split_ifs with hji
    · subst hji
      have hsq : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode j.1 r * graetzMode j.1 r) =
          ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode j.1 r ^ 2 := by
        congr 1; ext r; ring
      rw [hsq, graetzProjCoeff]
      field_simp
    · rw [graetz_mode_orthogonal i.1 j.1 i.2 j.2 (fun h => hji (Subtype.ext h).symm), mul_zero]
  rw [hL, ← hHas.tsum_eq, tsum_congr hterm, tsum_ite_eq]

/-- **The `L²` Graetz flow is the full-spectrum series.** For a continuous inlet profile `f` and
`z > 0`, the flow of `√w f` equals `√w · θ(·, z)` almost everywhere on `(0,1)`. -/
theorem graetzFlow_eq_series (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    (graetzFlow z (graetzInletVec f hf) : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z := by
  set G : HL := (graetzSeriesVec_memLp f hf hz).toLp with hGdef
  have hGcoe : (G : ℝ → ℝ) =ᵐ[vol01] fun r => Real.sqrt (graetzRadialWeight r) *
      graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z := MemLp.coeFn_toLp _
  have hFcoe : (graetzInletVec f hf : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) * f r := MemLp.coeFn_toLp _
  suffices hEq : graetzFlow z (graetzInletVec f hf) = G by rw [hEq]; exact hGcoe
  apply graetzBasis.repr.injective
  have hrepr : graetzBasis.repr (graetzFlow z (graetzInletVec f hf)) =
      graetzFlowCoeff z (graetzInletVec f hf) := LinearIsometryEquiv.apply_symm_apply _ _
  rw [hrepr]
  refine lp.ext (funext fun i => ?_)
  show graetzDecay z i * graetzBasis.repr (graetzInletVec f hf) i = graetzBasis.repr G i
  rw [graetzBasis.repr_apply_apply, graetzBasis.repr_apply_apply, graetzBasis_coe]
  unfold graetzUnitMode graetzDecay
  rw [real_inner_smul_left, real_inner_smul_left, fs_inner_symMode hFcoe, fs_inner_symMode hGcoe,
    max_eq_left hz.le]
  have e1 : (∫ r in (0 : ℝ)..1, Real.sqrt (graetzRadialWeight r) * graetzMode i.1 r *
        (Real.sqrt (graetzRadialWeight r) * f r)) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode i.1 r :=
    fs_integral_congr_Icc fun r hr => by
      linear_combination (graetzMode i.1 r * f r) * fs_sqrt_mul_sqrt hr
  have e2 : (∫ r in (0 : ℝ)..1, Real.sqrt (graetzRadialWeight r) * graetzMode i.1 r *
        (Real.sqrt (graetzRadialWeight r) *
          graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z)) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode i.1 r *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z :=
    fs_integral_congr_Icc fun r hr => by
      linear_combination (graetzMode i.1 r *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) * fs_sqrt_mul_sqrt hr
  rw [e1, e2, fs_pairing f hf hz i]
  ring

/-- **Inlet limit for the full-spectrum series** in the weighted `L²` sense:
`∫₀¹ w (θ(·,z) − f)² → 0` as `z → 0⁺`. -/
theorem graetz_series_inlet_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  set F := graetzInletVec f hf
  have hlim := graetz_inlet_limit F
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
  have hsq := hlim.pow 2
  rw [zero_pow two_ne_zero] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : (0 : ℝ) < z := hz
  have hFcoe : (F : ℝ → ℝ) =ᵐ[vol01] fun r => Real.sqrt (graetzRadialWeight r) * f r :=
    MemLp.coeFn_toLp _
  have hD : ((graetzFlow z F - F : HL) : ℝ → ℝ) =ᵐ[vol01] fun r =>
      Real.sqrt (graetzRadialWeight r) *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) := by
    filter_upwards [Lp.coeFn_sub (graetzFlow z F) F, graetzFlow_eq_series f hf hz', hFcoe]
      with r h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ring
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_vol01]
  refine integral_congr_ae ?_
  filter_upwards [hD, ae_mem_Icc] with r hr hrI
  rw [hr]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination
    (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2 * fs_sqrt_mul_sqrt hrI

/-- **The Graetz problem is solved by the full-spectrum eigenfunction series.** For a continuous
inlet profile `f`, `θ = graetzSeriesTemperature (all eigenvalues) f` satisfies the wall condition
`θ(1,z) = 0`; for `z > 0`, `0 < r < 1` it is differentiable in `z` and satisfies the Graetz equation
`∂_r (r ∂_r θ) = r (1 − r²) ∂_z θ`; and the inlet condition `θ(·, z) → f` holds in weighted `L²` as
`z → 0⁺`. -/
theorem graetz_problem_solution (f : ℝ → ℝ) (hf : Continuous f) :
    (∀ z, graetzSeriesTemperature (fun q : GraetzIndex => q.1) f 1 z = 0) ∧
    (∀ z r, 0 < z → r ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ
          (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z ∧
      HasDerivAt
        (fun r' => r' * deriv (fun s => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f s z) r')
        (graetzRadialWeight r *
          deriv (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z) r) ∧
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  ⟨fun z => graetz_series_wall _ f (fun i => i.2) z,
    fun z r hz hr => graetz_full_spectrum_solves_pde f hf z r hz hr,
    graetz_series_inlet_limit f hf⟩

end Coelestis.ChemicalEngineering
