import CoelestisShared.Graetz.InletLimit
import Coelestis.ChemicalEngineering.GraetzCompleteness
import ForMathlib.Analysis.SturmLiouville.Expand

/-!
# CE-10 · Graetz Hilbert basis and the inlet limit `z → 0⁺` in `L²`

Theory. By completeness (`graetz_modes_complete`) the normalized symmetrized Graetz modes
`e_q = √w R_q / ‖√w R_q‖`, one for each Graetz eigenvalue `q` (`graetzSeries q 1 = 0`), form a
Hilbert basis of `L²(0,1)`. In this basis the Graetz temperature field for an inlet profile `F`
(already multiplied by `√w`, so that `L²(0,1)` norms are weighted `L²(w)` norms of the
temperature) is the flow
`θ(z) = ∑_q e^{−q z} ⟪e_q, F⟫ e_q`, `z ≥ 0` (axial coordinate in the scaling of `graetzMode`).

Results.
* `graetzSymMode_inner_eq_zero`, `graetzUnitMode_orthonormal`: distinct modes are orthogonal
  (symmetry of `graetzOp` and distinct eigenvalues `1/q`), so the normalized modes are orthonormal.
* `graetzBasis : HilbertBasis {q // graetzSeries q 1 = 0} ℝ HL`, with `graetzBasis_coe`.
* `graetzFlow_hasSum`: for `z ≥ 0` the flow is the convergent mode series above.
* `graetzFlow_zero`, `graetzFlow_mode`: `θ(0) = F`, and a single mode decays as `e^{−qz}`.
* `graetz_inlet_limit`: for every `F ∈ L²(0,1)`, `θ(z) → F` in `L²(0,1)` as `z → 0⁺`.
* `graetz_eigenvalues_infinite`, `graetz_eigenvalues_unbounded`: there are infinitely many
  Graetz eigenvalues and they are unbounded above (the Hilbert basis is infinite, since `L²(0,1)`
  contains `N` orthogonal indicators for every `N`).

Not covered. Pointwise or uniform convergence at the inlet (false in general for discontinuous
inlet data), and the identification of `θ(z)` with the pointwise series `graetzSeriesTemperature`
under the majorant hypotheses of CE-10.6.

Proof sketch. Orthogonality from `⟪T e, e'⟫ = ⟪e, T e'⟫`. The Hilbert basis is
`HilbertBasis.mkOfOrthogonalEqBot`. The flow multiplies the coordinates by `e^{−q max(z,0)} ∈ (0,1]`;
the inlet limit is dominated convergence for sums (`tendsto_tsum_of_dominated_convergence`) applied
to `‖θ(z) − F‖² = ∑ (1 − e^{−qz})² ⟪e_q, F⟫²`.

Catalogue: CE-10 (propositions CE-10.29 – CE-10.32).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville Submodule

theorem graetzBasis_coe : ⇑graetzBasis = graetzUnitMode :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

private theorem graetzFlowCoeff_apply (z : ℝ) (F : HL) (i : GraetzIndex) :
    graetzFlowCoeff z F i = graetzDecay z i * graetzBasis.repr F i := rfl

private theorem repr_graetzFlow (z : ℝ) (F : HL) :
    graetzBasis.repr (graetzFlow z F) = graetzFlowCoeff z F :=
  LinearIsometryEquiv.apply_symm_apply _ _

/-- The flow is the mode series. -/
theorem graetzFlow_hasSum {z : ℝ} (hz : 0 ≤ z) (F : HL) :
    HasSum (fun i : GraetzIndex =>
      (Real.exp (-(i.1 * z)) * inner ℝ (graetzUnitMode i) F) • graetzUnitMode i)
      (graetzFlow z F) := by
  have h := graetzBasis.hasSum_repr_symm (graetzFlowCoeff z F)
  simp only [graetzFlowCoeff_apply, graetzBasis.repr_apply_apply, graetzBasis_coe, graetzDecay,
    max_eq_left hz] at h
  exact h

/-- At the inlet the flow is the inlet profile. -/
theorem graetzFlow_zero (F : HL) : graetzFlow 0 F = F := by
  apply graetzBasis.repr.injective
  rw [repr_graetzFlow]
  refine lp.ext (funext fun i => ?_)
  rw [graetzFlowCoeff_apply]
  simp [graetzDecay]

/-- A single normalized mode decays exponentially: `θ(z) = e^{−qz} e_q`. -/
theorem graetzFlow_mode {z : ℝ} (hz : 0 ≤ z) (i : GraetzIndex) :
    graetzFlow z (graetzUnitMode i) = Real.exp (-(i.1 * z)) • graetzUnitMode i := by
  have hb : graetzUnitMode i = graetzBasis i := by rw [graetzBasis_coe]
  apply graetzBasis.repr.injective
  rw [repr_graetzFlow, map_smul]
  refine lp.ext (funext fun j => ?_)
  rw [graetzFlowCoeff_apply, hb, graetzBasis.repr_self]
  simp only [graetzDecay, max_eq_left hz]
  by_cases hij : j = i
  · subst hij; simp
  · simp [lp.single_apply, hij]

/-- **Inlet limit**: `θ(z) → F` in `L²(0,1)` as `z → 0⁺`, for every inlet profile `F`. -/
theorem graetz_inlet_limit (F : HL) :
    Tendsto (fun z => graetzFlow z F) (𝓝[>] 0) (𝓝 F) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := graetzBasis.repr F with hc
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  -- the norm in coordinates
  have hnorm : ∀ z, ‖graetzFlow z F - F‖ =
      (∑' i, ‖(graetzDecay z i - 1) * c i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro z
    rw [← graetzBasis.repr.norm_map, map_sub, repr_graetzFlow, lp.norm_eq_tsum_rpow hp]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    refine tsum_congr fun i => ?_
    congr 2
    rw [lp.coeFn_sub, Pi.sub_apply, graetzFlowCoeff_apply, ← hc]
    ring
  simp_rw [hnorm]
  have hsum : Summable fun i => ‖c i‖ ^ (2 : ℝ) := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp c)
    simpa using this
  have hlim : Tendsto (fun z => ∑' i, ‖(graetzDecay z i - 1) * c i‖ ^ (2 : ℝ)) (𝓝[>] 0)
      (𝓝 (∑' _i : GraetzIndex, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ?_) ?_
    · have hcont : Continuous fun z : ℝ => ‖(graetzDecay z i - 1) * c i‖ ^ (2 : ℝ) := by
        unfold graetzDecay
        exact ((((continuous_const.mul (continuous_id.max continuous_const)).neg.rexp).sub
          continuous_const).mul continuous_const).norm.rpow_const fun _ => Or.inr (by norm_num)
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [graetzDecay] using this
    · refine Eventually.of_forall fun z i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : |graetzDecay z i - 1| ≤ 1 := by
        have := graetzDecay_le_one z i
        have : 0 < graetzDecay z i := Real.exp_pos _
        rw [abs_le]; constructor <;> linarith
      rw [norm_mul]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
  rw [tsum_zero] at hlim
  have := hlim.rpow_const (p := 1 / (2 : ℝ)) (Or.inr (by norm_num))
  rwa [Real.zero_rpow (by norm_num)] at this

/-! ### Infinitely many eigenvalues -/

/-- **There are infinitely many Graetz eigenvalues.** A finite Hilbert basis would make
`L²(0,1)` finite-dimensional, but it contains `N` orthogonal nonzero indicator functions for
every `N`. -/
theorem graetz_eigenvalues_infinite : Infinite GraetzIndex := by
  by_contra hfin
  have _hfin' : Finite GraetzIndex := not_infinite_iff_finite.mp hfin
  let _ := Fintype.ofFinite GraetzIndex
  have ob := graetzBasis.toOrthonormalBasis
  have : FiniteDimensional ℝ HL := Module.Finite.of_basis ob.toBasis
  have h1 := (linearIndependent_cellV (Fintype.card GraetzIndex + 1)).fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis ob.toBasis, Fintype.card_fin] at h1
  omega

/-- **The Graetz eigenvalues are unbounded**: above every `Q` lies a Graetz eigenvalue. With
`graetz_eigenvalues_le_finite` they form a sequence increasing to `∞`. -/
theorem graetz_eigenvalues_unbounded (Q : ℝ) : ∃ q : ℝ, graetzSeries q 1 = 0 ∧ Q < q := by
  by_contra hno
  push Not at hno
  have hsub : {q : ℝ | graetzSeries q 1 = 0} ⊆ {q : ℝ | graetzSeries q 1 = 0 ∧ q ≤ Q} :=
    fun q hq => ⟨hq, hno q hq⟩
  have hInf : Infinite {q : ℝ | graetzSeries q 1 = 0} := graetz_eigenvalues_infinite
  exact (Set.infinite_coe_iff.mp hInf) ((graetz_eigenvalues_le_finite Q).subset hsub)

end Coelestis.ChemicalEngineering
