import Coelestis.ChemicalEngineering.GraetzSeriesNusselt

/-!
# CE-10 · The Graetz eigenfunction series solves the Graetz equation downstream

Theory. For the Graetz problem (fully developed Hagen–Poiseuille flow in a circular tube,
uniform wall temperature, axial conduction neglected), in units of the tube radius the
temperature satisfies `r (1 − r²) ∂θ/∂z = ∂/∂r (r ∂θ/∂r)` with `θ(1, z) = 0`.

Setting. `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` is the projection-coefficient series
`graetzSeriesTemperature` of `GraetzSeriesNusselt`, built from regular Graetz profiles with
`Y(1; qᵢ) = 0`. The hypotheses are the same as for the limiting Nusselt number: uniform
bounds `Bᵢ` on `|Rᵢ|` on `[0,1]` and on `|Rᵢ'|` on `(0,1)`, and summability of
`|cᵢ| Bᵢ e^{−qᵢ z}` for every `z > 0`.

Results. For every `z > 0`: the wall condition `θ(1,z) = 0` (`graetz_series_wall`), and for
every `r ∈ (0,1)` the flux `r ∂θ/∂r` is differentiable in `r` with derivative
`r (1 − r²) ∂θ/∂z` (`graetz_series_solves_pde`), where both partial derivatives are the true
derivatives of the series. Proof: termwise differentiation (`hasDerivAt_tsum_of_isPreconnected`)
in `z` on `(z/2, ∞)` and in `r` on `(0,1)`. The extra factor `qᵢ` from each
derivative is absorbed with `x e^{−x} ≤ 1`, i.e. `qᵢ e^{−2qᵢ s} ≤ s⁻¹ e^{−qᵢ s}`, which needs
`qᵢ ≥ 0`; that follows from the spectral bound `qᵢ > 7.313` (`graetz_series_eigenvalue_gt`).
No additional summability hypothesis is needed.

Not covered: the inlet limit `θ(·, z) → f` as `z → 0⁺` (this is where completeness of the
eigenfunctions enters), regularity on the axis `r = 0`, and existence and asymptotics of the
higher eigenvalues that would supply the majorants.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

private theorem graetz_mul_exp_le {x s : ℝ} (_hx : 0 ≤ x) (hs : 0 < s) :
    x * Real.exp (-(x * (2 * s))) ≤ s⁻¹ * Real.exp (-(x * s)) := by
  have hkey : x * s * Real.exp (-(x * s)) ≤ 1 := by
    have h1 : x * s ≤ Real.exp (x * s) := by linarith [Real.add_one_le_exp (x * s)]
    calc x * s * Real.exp (-(x * s)) ≤ Real.exp (x * s) * Real.exp (-(x * s)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have he : Real.exp (-(x * (2 * s))) = Real.exp (-(x * s)) * Real.exp (-(x * s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have hE := Real.exp_pos (-(x * s))
  calc x * (Real.exp (-(x * s)) * Real.exp (-(x * s)))
      = s⁻¹ * (x * s * Real.exp (-(x * s))) * Real.exp (-(x * s)) := by
        field_simp
    _ ≤ s⁻¹ * 1 * Real.exp (-(x * s)) := by gcongr
    _ = s⁻¹ * Real.exp (-(x * s)) := by ring

private theorem graetz_weight_abs_le_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |r * (1 - r ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hr.1.le (by nlinarith [hr.1, hr.2]))]
  nlinarith [hr.1, hr.2, sq_nonneg r]

/-- Wall condition of the series: `θ(1, z) = 0`. -/
theorem graetz_series_wall {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (z : ℝ) :
    graetzSeriesTemperature q f 1 z = 0 := by
  unfold graetzSeriesTemperature
  simp [graetzMode_one, hWall]

/-- **The Graetz series solves the Graetz equation for `z > 0`.** For `r ∈ (0,1)`,
`∂/∂r (r ∂θ/∂r) = r (1 − r²) ∂θ/∂z`, with both partial derivatives existing. -/
theorem graetz_series_solves_pde {ι : Type*} (q B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hBR : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hBS : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, |graetzModeSlope (q i) r| ≤ B i)
    (hSum : ∀ z, 0 < z →
      Summable fun i => |graetzProjCoeff f (q i)| * B i * Real.exp (-(q i * z)))
    (z r : ℝ) (hz : 0 < z) (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z' => graetzSeriesTemperature q f r z') z ∧
      HasDerivAt (fun r' => r' * deriv (fun s => graetzSeriesTemperature q f s z) r')
        (graetzRadialWeight r * deriv (fun z' => graetzSeriesTemperature q f r z') z) r := by
  set c : ι → ℝ := fun i => graetzProjCoeff f (q i) with hcdef
  have hq : ∀ i, 0 ≤ q i := fun i => by linarith [graetz_series_eigenvalue_gt (q i) (hWall i)]
  have hB : ∀ i, 0 ≤ B i := fun i => le_trans (abs_nonneg _) (hBR i 0 ⟨le_rfl, zero_le_one⟩)
  -- `q`-weighted majorant at decay rate `2s`
  have hqSum : ∀ s, 0 < s →
      Summable fun i => |c i| * B i * (q i * Real.exp (-(q i * (2 * s)))) := by
    intro s hs
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) ((hSum s hs).mul_left s⁻¹)
    · have := Real.exp_pos (-(q i * (2 * s)))
      have := hq i
      have := hB i
      positivity
    · calc |c i| * B i * (q i * Real.exp (-(q i * (2 * s))))
          ≤ |c i| * B i * (s⁻¹ * Real.exp (-(q i * s))) :=
            mul_le_mul_of_nonneg_left (graetz_mul_exp_le (hq i) hs)
              (mul_nonneg (abs_nonneg _) (hB i))
        _ = s⁻¹ * (|c i| * B i * Real.exp (-(q i * s))) := by ring
  -- derivative in `z`
  have hzD : HasDerivAt (fun z' => graetzSeriesTemperature q f r z')
      (∑' i, c i * graetzMode (q i) r * (Real.exp (-(q i * z)) * -(q i * 1))) z := by
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (z / 2)) (y₀ := z)
      (g := fun i z' => c i * graetzMode (q i) r * Real.exp (-(q i * z')))
      (g' := fun i z' => c i * graetzMode (q i) r * (Real.exp (-(q i * z')) * -(q i * 1)))
      (hqSum (z / 4) (by linarith)) isOpen_Ioi isPreconnected_Ioi
      (fun i y _ => (((hasDerivAt_id y).const_mul (q i)).neg.exp).const_mul _)
      (fun i y hy => ?_) (by simp; linarith) ?_ (by simp; linarith)
    · have hyz : q i * (2 * (z / 4)) ≤ q i * y := by
        have : 2 * (z / 4) ≤ y := by simp at hy; linarith
        exact mul_le_mul_of_nonneg_left this (hq i)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        mul_one, abs_of_nonneg (hq i)]
      have h1 := hBR i r hr'
      have h2 : Real.exp (-(q i * y)) ≤ Real.exp (-(q i * (2 * (z / 4)))) :=
        Real.exp_le_exp.2 (by linarith)
      calc |c i| * |graetzMode (q i) r| * (Real.exp (-(q i * y)) * q i)
          = |c i| * |graetzMode (q i) r| * (q i * Real.exp (-(q i * y))) := by ring
        _ ≤ |c i| * B i * (q i * Real.exp (-(q i * (2 * (z / 4))))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (hq i))
              (mul_nonneg (hq i) (Real.exp_pos _).le)
              (mul_nonneg (abs_nonneg _) (hB i))
    · exact (hSum z hz).of_norm_bounded (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBR i r hr')
  -- derivative in `r` on `(0,1)`
  have hrD : ∀ r' ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => graetzSeriesTemperature q f s z)
      (∑' i, c i * graetzModeSlope (q i) r' * Real.exp (-(q i * z))) r' := by
    intro r' hr'
    exact hasDerivAt_tsum_of_isPreconnected (t := Ioo (0 : ℝ) 1) (y₀ := 1 / 2)
      (g := fun i s => c i * graetzMode (q i) s * Real.exp (-(q i * z)))
      (g' := fun i s => c i * graetzModeSlope (q i) s * Real.exp (-(q i * z)))
      (hSum z hz) isOpen_Ioo isPreconnected_Ioo
      (fun i y _ => ((graetzMode_hasDerivAt (q i) y).const_mul (c i)).mul_const _)
      (fun i y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBS i y hy)
      ⟨by norm_num, by norm_num⟩
      ((hSum z hz).of_norm_bounded (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        exact hBR i (1 / 2) ⟨by norm_num, by norm_num⟩))
      hr'
  -- the flux series and its derivative on `(0,1)`
  have hfluxEq : ∀ r' ∈ Ioo (0 : ℝ) 1,
      r' * deriv (fun s => graetzSeriesTemperature q f s z) r' =
        ∑' i, c i * graetzModeFlux (q i) r' * Real.exp (-(q i * z)) := by
    intro r' hr'
    rw [(hrD r' hr').deriv, ← tsum_mul_left]
    congr 1; ext i
    rw [graetzModeFlux_eq]; ring
  have hfluxD : HasDerivAt (fun r' => ∑' i, c i * graetzModeFlux (q i) r' * Real.exp (-(q i * z)))
      (∑' i, c i * (-q i * (r * (1 - r ^ 2)) * graetzMode (q i) r) * Real.exp (-(q i * z))) r := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (0 : ℝ) 1) (y₀ := 1 / 2)
      (g := fun i s => c i * graetzModeFlux (q i) s * Real.exp (-(q i * z)))
      (g' := fun i s => c i * (-q i * (s * (1 - s ^ 2)) * graetzMode (q i) s) *
        Real.exp (-(q i * z)))
      (hqSum (z / 2) (by linarith)) isOpen_Ioo isPreconnected_Ioo
      (fun i y _ => ((graetzModeFlux_hasDerivAt (q i) y).const_mul (c i)).mul_const _)
      (fun i y hy => ?_) (by norm_num) ?_ hr
    · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hzz : 2 * (z / 2) = z := by ring
      rw [hzz, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_neg, abs_of_nonneg (hq i)]
      have hw := graetz_weight_abs_le_one hy
      have hRy := hBR i y hy'
      have hwR : |y * (1 - y ^ 2)| * |graetzMode (q i) y| ≤ 1 * B i :=
        mul_le_mul hw hRy (abs_nonneg _) zero_le_one
      calc |c i| * (q i * |y * (1 - y ^ 2)| * |graetzMode (q i) y|) * Real.exp (-(q i * z))
          = |c i| * (q i * (|y * (1 - y ^ 2)| * |graetzMode (q i) y|)) *
              Real.exp (-(q i * z)) := by ring
        _ ≤ |c i| * (q i * (1 * B i)) * Real.exp (-(q i * z)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hwR (hq i)) (abs_nonneg _)) (Real.exp_pos _).le
        _ = |c i| * B i * (q i * Real.exp (-(q i * z))) := by ring
    · exact (hSum z hz).of_norm_bounded (fun i => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        rw [graetzModeFlux_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := hBS i (1 / 2) ⟨by norm_num, by norm_num⟩
        nlinarith [abs_nonneg (graetzModeSlope (q i) (1 / 2))])
  refine ⟨hzD.differentiableAt, ?_⟩
  have hev : (fun r' => r' * deriv (fun s => graetzSeriesTemperature q f s z) r') =ᶠ[𝓝 r]
      fun r' => ∑' i, c i * graetzModeFlux (q i) r' * Real.exp (-(q i * z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr'
    exact hfluxEq r' hr'
  refine (hfluxD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hzD.deriv, ← tsum_mul_left]
  congr 1; ext i
  unfold graetzRadialWeight
  ring

end Coelestis.ChemicalEngineering
