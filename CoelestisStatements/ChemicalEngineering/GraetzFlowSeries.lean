import CoelestisStatements.ChemicalEngineering.GraetzInletLimit
import CoelestisStatements.ChemicalEngineering.GraetzFullSpectrumNusselt
import CoelestisStatements.ChemicalEngineering.GraetzSeriesPDE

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

/-- `∑_q q e^{−qz}` converges for `z > 0`. -/
theorem graetz_eigenvalue_mul_exp_summable {z : ℝ} (hz : 0 < z) :
    Summable fun i : GraetzIndex => i.1 * Real.exp (-(i.1 * z)) := by
  sorry

/-- `∑_q q² e^{−qz}` converges for `z > 0`. -/
theorem graetz_eigenvalue_sq_mul_exp_summable {z : ℝ} (hz : 0 < z) :
    Summable fun i : GraetzIndex => i.1 ^ 2 * Real.exp (-(i.1 * z)) := by
  sorry

/-- **Polynomial slope bound** of a normalized Graetz mode on `(0,1]`:
`|R_q'(r)| ≤ |q| (2|q| ‖R_q‖ + 1) r`. -/
theorem graetzModeSlope_abs_le_poly (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    |graetzModeSlope q r| ≤ |q| * (2 * |q| *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1) * r := by
  sorry

/-- `|c_q R_q(r)| ≤ 4 q ‖f‖_w` on `[0,1]`. -/
theorem graetz_coeff_mode_abs_le (f : ℝ → ℝ) (hf : Continuous f) (q : ℝ)
    (hWall : graetzSeries q 1 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |graetzProjCoeff f q * graetzMode q r| ≤
      4 * q * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) := by
  sorry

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
  sorry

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
  sorry

/-- The inlet profile `√w · f` in `L²(0,1)`. -/
noncomputable def graetzInletVec (f : ℝ → ℝ) (hf : Continuous f) : HL :=
  (graetzInletFun_memLp f hf).toLp

theorem graetzSeriesVec_memLp (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) *
      graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z) 2 vol01 := by
  sorry

/-- **The `L²` Graetz flow is the full-spectrum series.** For a continuous inlet profile `f` and
`z > 0`, the flow of `√w f` equals `√w · θ(·, z)` almost everywhere on `(0,1)`. -/
theorem graetzFlow_eq_series (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    (graetzFlow z (graetzInletVec f hf) : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z := by
  sorry

/-- **Inlet limit for the full-spectrum series** in the weighted `L²` sense:
`∫₀¹ w (θ(·,z) − f)² → 0` as `z → 0⁺`. -/
theorem graetz_series_inlet_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  sorry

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
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end Coelestis.ChemicalEngineering
