import CoelestisShared.Graetz.SeriesNusselt
import Coelestis.ChemicalEngineering.GraetzModeExistence
import Coelestis.ChemicalEngineering.GraetzFirstModeUnique
import Coelestis.ChemicalEngineering.GraetzNusseltEnclosure

/-!
# CE-10 · Spectral order, eigenfunction series and the limiting Graetz Nusselt number

Theory. The Graetz problem for fully developed Hagen–Poiseuille flow in a circular tube with
a uniform wall temperature, constant properties and axial conduction neglected. In units of
the tube radius and with a scaled axial variable `z`, the dimensionless temperature
`θ(r, z)` satisfies `r (1 − r²) ∂θ/∂z = ∂/∂r (r ∂θ/∂r)`, `θ(1, z) = 0`, regularity at the axis,
and an inlet profile `θ(r, 0) = f(r)`. Separation gives the radial eigenproblem
`(r R')' = −q r (1 − r²) R`, `R` regular at `r = 0`, `R(1) = 0`, with mode `R e^{−q z}`.
The diameter-based local Nusselt number is `Nu(z) = −2 ∂θ/∂r(1, z) / θ_b(z)` with the
mixing-cup temperature `θ_b(z) = 4 ∫₀¹ r (1 − r²) θ dr`.

Setting. The regular radial solutions are the entire Graetz series of CE-16,
`graetzMode q r = Y(r²; q)` with flux `graetzModeFlux q r = r R'(r)`; they are normalized by
`R(0) = 1`, so the profile of an eigenvalue is unique by construction. An eigenvalue is a `q`
with `Y(1; q) = 0`.

Results.
* `graetz_eigenvalue_ge_first` (Sturm comparison): every regular mode with `S(0) ≠ 0` has an
  eigenvalue at least that of the positive first mode. Proof: on `[0, r₁]`, `r₁` the first zero
  of `S`, the Lagrange–Wronskian `S J₀ − R₀ K` starts at `0`, has derivative
  `(μ − q₀) r (1 − r²) S R₀ < 0` if `μ < q₀`, and ends nonnegative because `S` enters its
  first zero from above. Consequently (`graetz_regular_eigenvalue_gt`) every such eigenvalue
  exceeds `7.313`, using the rational enclosure of CE-19; in particular all are positive.
* `graetz_expansion_coeff`: if a profile `f` has an eigenfunction expansion `∑ cᵢ Rᵢ` on
  `[0,1]` with a summable uniform majorant, the coefficients are the weighted projections
  `cᵢ = ∫ w f Rᵢ / ∫ w Rᵢ²` (weighted orthogonality of CE-21 plus dominated convergence);
  hence (`graetz_series_temperature_inlet`) the series temperature with projection
  coefficients reproduces the inlet profile.
* `graetz_series_nusselt_limit`: for the series temperature
  `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` with projection coefficients of a positive continuous inlet
  profile, if the eigenvalues other than the first are distinct from it and the downstream
  series converge with a summable majorant (`hSum`, for all `z ≥ z₀`), then
  `Nu(z) → q₀ / 2` as `z → ∞`, and `3.6565 < q₀ / 2 < 3.657` (the classical `3.657`).
  The wall gradient is the true derivative of the series (termwise differentiation), the
  bulk temperature its true weighted integral (dominated convergence), the per-mode wall flux
  equals `−qᵢ ∫ w Rᵢ` (fundamental theorem of calculus), the first coefficient is positive
  for a positive inlet profile, and the higher modes decay faster because of the spectral order.

Assumptions (explicit hypotheses): the index set of eigenvalues, the uniform bounds `B i`
on `|Rᵢ|` on `[0,1]` and on `|Rᵢ'|` on `(0,2)`, summability of the downstream majorant
`|cᵢ| Bᵢ e^{−qᵢ z}` for `z > 0`, and that no other listed eigenvalue equals the first.

Not covered (remaining inputs): completeness of the radial eigenfunctions (that every inlet
profile, in particular the uniform one, is represented by the series; the identification of
the series with the solution of the PDE therefore rests on that input), the existence of the
higher eigenvalues and their asymptotics (which would supply the majorants), uniqueness of
regular solutions with `S(0) = 0`, and the verification that the series satisfies the PDE
for all `z > 0`. The Lévêque entrance limit is CE-14.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- Weighted projection coefficient `∫ w f R / ∫ w R²` of an inlet profile `f` on the
regular Graetz profile with parameter `q`. -/
noncomputable def graetzProjCoeff (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode q r) /
    ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r ^ 2

/-- Eigenfunction-series temperature `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` with projection
coefficients of the inlet profile `f`. -/
noncomputable def graetzSeriesTemperature {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (r z : ℝ) : ℝ :=
  ∑' i, graetzProjCoeff f (q i) * graetzMode (q i) r * Real.exp (-(q i * z))

/-- Mixing-cup temperature `θ_b(z) = 4 ∫₀¹ r (1 − r²) θ(r,z) dr` of the series temperature. -/
noncomputable def graetzBulkTemperature {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzSeriesTemperature q f r z

/-- Diameter-based local Nusselt number `Nu(z) = −2 ∂θ/∂r(1,z) / θ_b(z)`. -/
noncomputable def graetzLocalNusselt {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  -2 * deriv (fun r => graetzSeriesTemperature q f r z) 1 / graetzBulkTemperature q f z

/-- A Graetz series eigenvalue whose profile is positive inside gives a positive first mode. -/
theorem graetzMode_isPositiveMode (q : ℝ) (hWall : graetzSeries q 1 = 0)
    (hFirst : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q x) :
    IsGraetzPositiveMode q (graetzMode q) (graetzModeFlux q) := by
  refine ⟨graetzMode_continuous q, graetzModeFlux_continuous q, graetzModeFlux_zero q,
    by rw [graetzMode_one]; exact hWall, ?_, fun r hr => graetzMode_equations q r hr.1.ne'⟩
  intro r hr
  exact hFirst (r ^ 2) ⟨by positivity [hr.1], by nlinarith [hr.1, hr.2]⟩

private theorem graetzRadialWeight_abs_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |graetzRadialWeight r| ≤ 1 := by
  unfold graetzRadialWeight
  rw [abs_of_nonneg (mul_nonneg hr.1 (by nlinarith [hr.1, hr.2]))]
  nlinarith [hr.1, hr.2, sq_nonneg r]

/-- **Expansion coefficients.** If `f = ∑ cᵢ Rᵢ` on `[0,1]` with a summable uniform majorant,
then `cₘ ∫ w Rₘ² = ∫ w f Rₘ` for every mode, by weighted orthogonality of distinct modes. -/
theorem graetz_expansion_coeff {ι : Type*} [Countable ι] (q c B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) (m : ι) :
    c m * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q m) r ^ 2) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode (q m) r := by
  have hBm : 0 ≤ B m := le_trans (abs_nonneg _) (hB m 0 ⟨le_rfl, zero_le_one⟩)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun i r => graetzRadialWeight r * (c i * graetzMode (q i) r) * graetzMode (q m) r)
    (f := fun r => graetzRadialWeight r * f r * graetzMode (q m) r) (a := 0) (b := 1)
    (μ := volume) (fun i _ => |c i| * B i * B m)
    (fun i => ((graetzRadialWeight_continuous.mul
      (continuous_const.mul (graetzMode_continuous _))).mul
      (graetzMode_continuous _)).aestronglyMeasurable)
    (fun i => ae_of_all _ fun t ht => by
      have ht' := hIoc t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h1 := graetzRadialWeight_abs_le ht'
      have h2 := hB i t ht'
      have h3 := hB m t ht'
      have hci : 0 ≤ |c i| * |graetzMode (q i) t| := by positivity
      have hBi : 0 ≤ B i := le_trans (abs_nonneg _) h2
      calc |graetzRadialWeight t| * (|c i| * |graetzMode (q i) t|) * |graetzMode (q m) t|
          ≤ 1 * (|c i| * B i) * B m := by gcongr
        _ = |c i| * B i * B m := by ring)
    (ae_of_all _ fun t _ => hcB.mul_right (B m))
    intervalIntegrable_const
    (ae_of_all _ fun t ht => ((hExp t (hIoc t ht)).mul_left (graetzRadialWeight t)).mul_right
      (graetzMode (q m) t))
  have hterm : ∀ i, (∫ r in (0 : ℝ)..1,
      graetzRadialWeight r * (c i * graetzMode (q i) r) * graetzMode (q m) r) =
      c i * ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q i) r * graetzMode (q m) r := by
    intro i
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext r; ring
  have hsingle : HasSum (fun i => ∫ r in (0 : ℝ)..1,
      graetzRadialWeight r * (c i * graetzMode (q i) r) * graetzMode (q m) r)
      (c m * ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q m) r ^ 2) := by
    have h := hasSum_single (f := fun i => ∫ r in (0 : ℝ)..1,
      graetzRadialWeight r * (c i * graetzMode (q i) r) * graetzMode (q m) r) m
      (fun i hi => by
        rw [hterm, graetz_mode_orthogonal (q i) (q m) (hWall i) (hWall m)
          (fun h => hi (hInj h)), mul_zero])
    convert h using 1
    rw [hterm]; congr 1
    congr 1; ext r; ring
  exact hsingle.unique hsum

/-- **Inlet condition of the series.** If the inlet profile has a dominated eigenfunction
expansion on `[0,1]`, its coefficients are the projection coefficients, so the series
temperature at `z = 0` reproduces the inlet profile. -/
theorem graetz_series_temperature_inlet {ι : Type*} [Countable ι] (q c B : ι → ℝ)
    (f : ℝ → ℝ) (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) :
    (∀ i, graetzProjCoeff f (q i) = c i) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, graetzSeriesTemperature q f r 0 = f r := by
  have hc : ∀ i, graetzProjCoeff f (q i) = c i := by
    intro i
    unfold graetzProjCoeff
    rw [← graetz_expansion_coeff q c B f hWall hInj hB hcB hExp i]
    field_simp [(graetz_mode_norm_pos (q i)).ne']
  refine ⟨hc, fun r hr => ?_⟩
  unfold graetzSeriesTemperature
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, hc]
  exact (hExp r hr).tsum_eq

/-- **Limiting Nusselt number of the Graetz series.** For the eigenfunction-series temperature
with projection coefficients of a positive continuous inlet profile, if no other listed
eigenvalue equals the first and the downstream series have a summable majorant, the local
Nusselt number tends to `q₀ / 2`, and `3.6565 < q₀ / 2 < 3.657`. -/
theorem graetz_series_nusselt_limit {ι : Type*} [Countable ι] (i₀ : ι) (q B : ι → ℝ)
    (f : ℝ → ℝ) (z₀ : ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hFirst : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries (q i₀) x)
    (hDistinct : ∀ i, i ≠ i₀ → q i ≠ q i₀)
    (hf : ContinuousOn f (Icc 0 1)) (hfPos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r)
    (hBR : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hBS : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 2, |graetzModeSlope (q i) r| ≤ B i)
    (hSum : ∀ z, z₀ ≤ z →
      Summable fun i => |graetzProjCoeff f (q i)| * B i * Real.exp (-(q i * z))) :
    Tendsto (graetzLocalNusselt q f) atTop (𝓝 (q i₀ / 2)) ∧
      3.6565 < q i₀ / 2 ∧ q i₀ / 2 < 3.657 := by
  classical
  set c : ι → ℝ := fun i => graetzProjCoeff f (q i) with hcdef
  set I : ι → ℝ := fun i => ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q i) r
    with hIdef
  set q₀ := q i₀ with hq₀
  have hMode₀ := graetzMode_isPositiveMode q₀ (hWall i₀) hFirst
  -- spectral order
  have hge : ∀ i, q₀ ≤ q i := fun i =>
    graetz_eigenvalue_ge_first q₀ (q i) _ _ (graetzMode (q i)) (graetzModeFlux (q i)) hMode₀
      (graetzMode_continuous _) (graetzModeFlux_continuous _) (graetzModeFlux_zero _)
      (by rw [graetzMode_one]; exact hWall i) (by rw [graetzMode_zero]; norm_num)
      (fun r hr => graetzMode_equations (q i) r hr.1.ne')
  have hgt : ∀ i, i ≠ i₀ → q₀ < q i := fun i hi =>
    lt_of_le_of_ne (hge i) (fun h => hDistinct i hi h.symm)
  -- enclosure of the first eigenvalue
  have hEnc : 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 := by
    obtain ⟨hR, hJ, hj, hr, hpos, he⟩ := hMode₀
    exact graetz_nusselt_enclosure _ _ q₀ hR hJ hj hr hpos
      (fun r hr' => by simpa [graetzRadialWeight] using he r hr')
  refine ⟨?_, hEnc⟩
  have hq₀pos : 0 < q₀ := by linarith [hEnc.1]
  -- bounds
  have hBnn : ∀ i, 0 ≤ B i := fun i => le_trans (abs_nonneg _) (hBR i 0 ⟨le_rfl, zero_le_one⟩)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  have hI_le : ∀ i, |I i| ≤ B i := by
    intro i
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := B i) (f := fun r => graetzRadialWeight r * graetzMode (q i) r) (fun t ht => by
        have ht' := hIoc t ht
        rw [Real.norm_eq_abs, abs_mul]
        calc |graetzRadialWeight t| * |graetzMode (q i) t| ≤ 1 * B i := by
              gcongr
              · exact graetzRadialWeight_abs_le ht'
              · exact hBR i t ht'
          _ = B i := one_mul _)
    simpa using h
  -- per-mode wall flux
  have hflux : ∀ i, graetzModeSlope (q i) 1 = -(q i) * I i := by
    intro i
    have hcont : Continuous fun r => -q i * (r * (1 - r ^ 2)) * graetzMode (q i) r :=
      (continuous_const.mul (by fun_prop : Continuous fun r : ℝ => r * (1 - r ^ 2))).mul
        (graetzMode_continuous _)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => graetzModeFlux_hasDerivAt (q i) r) (hcont.intervalIntegrable 0 1)
    rw [graetzModeFlux_zero, sub_zero, graetzModeFlux_eq, one_mul] at h
    rw [← h, hIdef, ← intervalIntegral.integral_const_mul]
    congr 1; ext r; unfold graetzRadialWeight; ring
  -- first coefficient and amplitude are positive
  have hI₀ : 0 < I i₀ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) zero_lt_one
    · exact (graetzRadialWeight_continuous.mul (graetzMode_continuous _)).intervalIntegrable _ _
    · unfold graetzRadialWeight
      exact mul_pos (mul_pos hx.1 (by nlinarith [hx.1, hx.2])) (hMode₀.2.2.2.2.1 x hx)
  have hc₀ : 0 < c i₀ := by
    simp only [hcdef, graetzProjCoeff]
    refine div_pos ?_ (graetz_mode_norm_pos _)
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) zero_lt_one
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      unfold graetzRadialWeight
      exact ((continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul hf).mul
        (graetzMode_continuous _).continuousOn
    · unfold graetzRadialWeight
      exact mul_pos (mul_pos (mul_pos hx.1 (by nlinarith [hx.1, hx.2])) (hfPos x hx))
        (hMode₀.2.2.2.2.1 x hx)
  have hA₀ : 0 < c i₀ * I i₀ := mul_pos hc₀ hI₀
  -- the series for the wall gradient and for the bulk temperature, for `z > 0`
  have hgrad : ∀ z, z₀ ≤ z → deriv (fun r => graetzSeriesTemperature q f r z) 1 =
      ∑' i, c i * graetzModeSlope (q i) 1 * Real.exp (-(q i * z)) := by
    intro z hz
    have h := hasDerivAt_tsum_of_isPreconnected (t := Ioo (0 : ℝ) 2) (y₀ := 1) (y := 1)
      (g := fun i r => c i * graetzMode (q i) r * Real.exp (-(q i * z)))
      (g' := fun i r => c i * graetzModeSlope (q i) r * Real.exp (-(q i * z)))
      (hSum z hz) isOpen_Ioo isPreconnected_Ioo
      (fun i r _ => ((graetzMode_hasDerivAt (q i) r).const_mul (c i)).mul_const _)
      (fun i r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBS i r hr)
      ⟨zero_lt_one, one_lt_two⟩
      ((hSum z hz).of_norm_bounded (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBR i 1 ⟨zero_le_one, le_rfl⟩))
      ⟨zero_lt_one, one_lt_two⟩
    exact h.deriv
  have hbulk : ∀ z, z₀ ≤ z → graetzBulkTemperature q f z =
      4 * ∑' i, c i * I i * Real.exp (-(q i * z)) := by
    intro z hz
    unfold graetzBulkTemperature
    congr 1
    have hs : Summable fun i => c i * graetzMode (q i) 1 * Real.exp (-(q i * z)) := by
      exact (hSum z hz).of_norm_bounded (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBR i 1 ⟨zero_le_one, le_rfl⟩)
    have h := intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun i r => graetzRadialWeight r * (c i * graetzMode (q i) r * Real.exp (-(q i * z))))
      (f := fun r => graetzRadialWeight r * graetzSeriesTemperature q f r z) (a := 0) (b := 1)
      (μ := volume) (fun i _ => |c i| * B i * Real.exp (-(q i * z)))
      (fun i => (graetzRadialWeight_continuous.mul
        ((continuous_const.mul (graetzMode_continuous _)).mul
          continuous_const)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun t ht => by
        have ht' := hIoc t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := graetzRadialWeight_abs_le ht'
        have h2 := hBR i t ht'
        calc |graetzRadialWeight t| * (|c i| * |graetzMode (q i) t| * Real.exp (-(q i * z)))
            ≤ 1 * (|c i| * B i * Real.exp (-(q i * z))) := by gcongr
          _ = |c i| * B i * Real.exp (-(q i * z)) := one_mul _)
      (ae_of_all _ fun t _ => hSum z hz)
      intervalIntegrable_const
      (ae_of_all _ fun t ht => by
        have hsum_t : Summable fun i => c i * graetzMode (q i) t * Real.exp (-(q i * z)) :=
          (hSum z hz).of_norm_bounded (fun i => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            gcongr
            exact hBR i t (hIoc t ht))
        exact hsum_t.hasSum.mul_left (graetzRadialWeight t))
    rw [← h.tsum_eq]
    congr 1; ext i
    rw [hIdef]
    simp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    congr 1; ext r; ring
  -- factor out the slowest exponential
  set N : ℝ → ℝ := fun z => ∑' i, q i * (c i * I i) * Real.exp (-((q i - q₀) * z)) with hN
  set D : ℝ → ℝ := fun z => ∑' i, c i * I i * Real.exp (-((q i - q₀) * z)) with hD
  have hsplit : ∀ i z, Real.exp (-(q i * z)) =
      Real.exp (-(q₀ * z)) * Real.exp (-((q i - q₀) * z)) := by
    intro i z; rw [← Real.exp_add]; ring_nf
  have hNu : ∀ z, z₀ ≤ z → graetzLocalNusselt q f z = 2 * N z / (4 * D z) := by
    intro z hz
    unfold graetzLocalNusselt
    rw [hgrad z hz, hbulk z hz]
    have hnum : (∑' i, c i * graetzModeSlope (q i) 1 * Real.exp (-(q i * z))) =
        -(Real.exp (-(q₀ * z)) * N z) := by
      rw [hN, ← tsum_mul_left, ← tsum_neg]
      congr 1; ext i
      rw [hflux, hsplit]; ring
    have hden : (∑' i, c i * I i * Real.exp (-(q i * z))) = Real.exp (-(q₀ * z)) * D z := by
      rw [hD, ← tsum_mul_left]
      congr 1; ext i
      rw [hsplit]; ring
    rw [hnum, hden]
    have he := Real.exp_pos (-(q₀ * z))
    field_simp
  -- domination for `z ≥ 1`
  set z₁ := max z₀ 1 with hz₁
  have hdecay : ∀ i z, z₁ ≤ z →
      Real.exp (-((q i - q₀) * z)) ≤ Real.exp (q₀ * z₁) * Real.exp (-(q i * z₁)) := by
    intro i z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hge i]
  have hdom := (hSum z₁ (le_max_left _ _)).mul_left (Real.exp (q₀ * z₁))
  have hexpLim : ∀ i, Tendsto (fun z => Real.exp (-((q i - q₀) * z))) atTop
      (𝓝 (if i = i₀ then 1 else 0)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [hq₀]
    · simp only [hi, ↓reduceIte]
      have hpos : 0 < q i - q₀ := by linarith [hgt i hi]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos))
  have hNlim : Tendsto N atTop (𝓝 (q₀ * (c i₀ * I i₀))) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun z i => q i * (c i * I i) * Real.exp (-((q i - q₀) * z)))
      (g := fun i => q i * (c i * I i) * (if i = i₀ then 1 else 0)) hdom
      (fun i => (hexpLim i).const_mul _)
      (by
        filter_upwards [eventually_ge_atTop z₁] with z hz i
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hqa : |q i * (c i * I i)| ≤ |c i| * B i := by
          have : q i * (c i * I i) = -(c i * graetzModeSlope (q i) 1) := by rw [hflux]; ring
          rw [this, abs_neg, abs_mul]
          gcongr
          exact hBS i 1 ⟨zero_lt_one, one_lt_two⟩
        calc |q i * (c i * I i)| * Real.exp (-((q i - q₀) * z))
            ≤ (|c i| * B i) * (Real.exp (q₀ * z₁) * Real.exp (-(q i * z₁))) :=
              mul_le_mul hqa (hdecay i z hz) (Real.exp_pos _).le
                (mul_nonneg (abs_nonneg _) (hBnn i))
          _ = Real.exp (q₀ * z₁) * (|c i| * B i * Real.exp (-(q i * z₁))) := by ring)
    simpa [tsum_ite_eq] using h
  have hDlim : Tendsto D atTop (𝓝 (c i₀ * I i₀)) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun z i => c i * I i * Real.exp (-((q i - q₀) * z)))
      (g := fun i => c i * I i * (if i = i₀ then 1 else 0)) hdom
      (fun i => (hexpLim i).const_mul _)
      (by
        filter_upwards [eventually_ge_atTop z₁] with z hz i
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hqa : |c i * I i| ≤ |c i| * B i := by
          rw [abs_mul]; gcongr; exact hI_le i
        calc |c i * I i| * Real.exp (-((q i - q₀) * z))
            ≤ (|c i| * B i) * (Real.exp (q₀ * z₁) * Real.exp (-(q i * z₁))) :=
              mul_le_mul hqa (hdecay i z hz) (Real.exp_pos _).le
                (mul_nonneg (abs_nonneg _) (hBnn i))
          _ = Real.exp (q₀ * z₁) * (|c i| * B i * Real.exp (-(q i * z₁))) := by ring)
    simpa [tsum_ite_eq] using h
  have hlim : Tendsto (fun z => 2 * N z / (4 * D z)) atTop
      (𝓝 (2 * (q₀ * (c i₀ * I i₀)) / (4 * (c i₀ * I i₀)))) :=
    (hNlim.const_mul 2).div (hDlim.const_mul 4) (by positivity)
  have hval : 2 * (q₀ * (c i₀ * I i₀)) / (4 * (c i₀ * I i₀)) = q₀ / 2 := by
    field_simp; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop z₀] with z hz
  exact (hNu z hz).symm

end Coelestis.ChemicalEngineering
