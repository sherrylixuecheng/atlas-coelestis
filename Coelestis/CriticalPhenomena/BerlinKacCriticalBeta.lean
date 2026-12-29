import Coelestis.CriticalPhenomena.BerlinKacHighTemperature

/-!
# CP-19 · Berlin–Kac spherical model: critical inverse temperature, finite iff `d > 2`

**Theory.** For the nearest-neighbour spherical model on `ℤ^d` in the conventions of
`BerlinKacHighTemperature` (CP-58), the continuum symbol on the unit cube `[0,1)^d` is
`g(x) = ∑ⱼ (1 - cos (2π xⱼ))` (`bkCubeGap`) and the infinite-volume spherical (saddle-point)
equation for the mass `m* > 0` is `∫_{[0,1)^d} (m* + g)⁻¹ = β`. The Berlin–Kac critical inverse
temperature is

`β_c(d) = ∫_{[0,1)^d} g⁻¹ ∈ [0, ∞]`   (`berlinKacCriticalBeta`, a Lebesgue integral in `ℝ≥0∞`).

We prove:

* `berlinKacCriticalBeta_eq_iSup`, `berlinKacCubeResolvent_tendsto`,
  `berlinKac_cube_resolvent_tendsto_criticalBeta`: `β_c = sup_{u>0} ∫ (u + g)⁻¹ =
  lim_{u→0+} ∫ (u + g)⁻¹` (monotone convergence);
* `berlinKacCriticalBeta_lt_top_iff`: `β_c(d) < ∞ ↔ 2 < d` (Berlin–Kac infrared criterion);
* `berlinKac_cube_resolvent_strictAntiOn`, `berlinKac_cube_mass_unique`: the resolvent
  `u ↦ ∫ (u + g)⁻¹` is strictly decreasing on `(0, ∞)`, so the root `m*` is unique;
* `berlinKac_cube_mass_exists_iff`: for `β > 0`, a root `m* > 0` exists iff `β < β_c`
  (in `ℝ≥0∞`); hence for `d ≤ 2` it exists for every `β > 0`
  (`berlinKac_cube_mass_exists_lowDim`) and for `d ≥ 3` exactly for `β < β_c < ∞`
  (`berlinKac_cube_mass_exists_iff_highDim`); no root exists for `β ≥ β_c`
  (`berlinKac_no_mass_of_criticalBeta_le`);
* `berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta`, `…_lowDim`, `…_highDim`: combined with
  CP-58's `berlinKac_torus_freeEnergy_limit`, the Berlin–Kac free energy formula holds for every
  `β > 0` when `d ∈ {1, 2}` and for every `β < β_c` when `d ≥ 3`;
* `berlinKac_phaseTransition_iff`: **the reading of "phase transition iff `d > 2`" proved here.**
  There is a finite `β_c > 0` such that, for every `β > 0`, the spherical equation has a positive
  root exactly when `β < β_c`, if and only if `d > 2`.

**Reading.** "Phase transition" here means the existence of a finite critical inverse
temperature that separates the uncondensed regime (positive root `m*`, where CP-58 gives the
thermodynamic limit of the free energy) from the regime `β ≥ β_c` where the infinite-volume
spherical equation has no positive root. The free energy in the condensed regime
(`d ≥ 3`, `β ≥ β_c`), its non-analyticity at `β_c`, the spontaneous magnetisation and the
critical exponents are **not covered**.

**Proof sketch.** Monotone convergence (`lintegral_tendsto_of_tendsto_of_monotone`) along
`u = 1/(n+1)` gives the supremum formula; antitonicity in `u` gives the one-sided limit. For
the criterion, `g` is `ℤ^d`-periodic, so `[0,1)^d` and its translate `[-1/2,1/2)^d` are both
fundamental domains of `ℤ^d` (`ZSpan.isAddFundamentalDomain`) and give the same integral.
On `[-1/2,1/2]^d` the comparison `8 ‖x‖² ≤ g(x) ≤ 2π² d ‖x‖²` (sup norm; `1 - cos t ≥ 2t²/π²`
for `|t| ≤ π` and `1 - cos t ≤ t²/2`) reduces finiteness to integrability of `‖x‖⁻²` near the
origin, which polar coordinates (`integrableOn_fun_norm_addHaar`) turn into integrability of
`r^(d-3)` on `(0, r₀)`, i.e. `d > 2`. The existence statements use CP-58's intermediate-value
lemma `berlinKac_cube_mass_exists` and the supremum formula; uniqueness uses
`(u + g)⁻¹ - (v + g)⁻¹ ≥ (v - u)/((u + 2d)(v + 2d))`.

**Assumptions.** `β > 0`; `d ≥ 1` where CP-58's free-energy limit is invoked; the symbol at the
origin, where `g = 0`, is inverted in `ℝ≥0∞` (value `∞`, a null set when `d ≥ 1`).

Catalogue: CP-19 (critical inverse temperature; uncondensed phase for all `β` iff `d ≤ 2`).
-/

open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal Pointwise

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The resolvent `R_d(u) = ∫_{[0,1)^d} (u + g)⁻¹` as a Lebesgue integral in `[0, ∞]`. -/
noncomputable def berlinKacCubeResolvent (d : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in bkCube d, (ENNReal.ofReal (u + bkCubeGap x))⁻¹

/-- The Berlin–Kac critical inverse temperature `β_c(d) = ∫_{[0,1)^d} g⁻¹ ∈ [0, ∞]`. -/
noncomputable def berlinKacCriticalBeta (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in bkCube d, (ENNReal.ofReal (bkCubeGap x))⁻¹

section Resolvent

variable (d : ℕ)

lemma measurable_bkCubeGap : Measurable (bkCubeGap (d := d)) :=
  (continuous_bkCubeGap d).measurable

lemma berlinKacCubeResolvent_zero : berlinKacCubeResolvent d 0 = berlinKacCriticalBeta d := by
  simp [berlinKacCubeResolvent, berlinKacCriticalBeta]

lemma berlinKacCubeResolvent_antitone : Antitone (berlinKacCubeResolvent d) := fun u v huv =>
  lintegral_mono fun x => ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))

/-- For `u > 0` the Lebesgue resolvent is the (finite) Bochner resolvent. -/
lemma berlinKacCubeResolvent_eq_ofReal {u : ℝ} (hu : 0 < u) :
    berlinKacCubeResolvent d u = ENNReal.ofReal (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) := by
  rw [ofReal_integral_eq_lintegral_ofReal (bk_cube_integrable_inv d hu)
    (Eventually.of_forall fun x =>
      (inv_pos.mpr (by linarith [bkCubeGap_nonneg x] : 0 < u + bkCubeGap x)).le)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_inv_of_pos (by linarith [bkCubeGap_nonneg x])]

/-- Lower bound `(u + 2d)⁻¹ ≤ ∫ (u + g)⁻¹`. -/
lemma berlinKac_cube_resolvent_ge {u : ℝ} (hu : 0 < u) :
    (u + 2 * d)⁻¹ ≤ ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ := by
  calc (u + 2 * d : ℝ)⁻¹ = ∫ _x in bkCube d, (u + 2 * d : ℝ)⁻¹ :=
        (bk_cube_integral_const d _).symm
    _ ≤ ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ :=
        integral_mono (bk_integrableOn_cube continuous_const) (bk_cube_integrable_inv d hu)
          fun x => inv_anti₀ (by linarith [bkCubeGap_nonneg x]) (by linarith [bkCubeGap_le x])

/-- **Monotone convergence.** `β_c = sup_{u > 0} ∫ (u + g)⁻¹`. -/
theorem berlinKacCriticalBeta_eq_iSup :
    berlinKacCriticalBeta d = ⨆ u > (0 : ℝ), berlinKacCubeResolvent d u := by
  apply le_antisymm
  · have hlim : Tendsto (fun n : ℕ => berlinKacCubeResolvent d (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (berlinKacCriticalBeta d)) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · intro n
        exact ((measurable_const.add (measurable_bkCubeGap d)).ennreal_ofReal.inv).aemeasurable
      · refine Eventually.of_forall fun x => ?_
        intro m n hmn
        refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
        linarith
      · refine Eventually.of_forall fun x => ?_
        refine (ENNReal.tendsto_ofReal ?_).inv
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const (bkCubeGap x)
    refine le_of_tendsto' hlim fun n => ?_
    exact le_iSup₂_of_le (f := fun u (_ : u > (0 : ℝ)) => berlinKacCubeResolvent d u)
      (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat le_rfl
  · refine iSup₂_le fun u hu => ?_
    rw [← berlinKacCubeResolvent_zero]
    exact berlinKacCubeResolvent_antitone d (le_of_lt hu)

/-- **One-sided limit.** `∫ (u + g)⁻¹ → β_c` as `u → 0+` (in `[0, ∞]`). -/
theorem berlinKacCubeResolvent_tendsto :
    Tendsto (berlinKacCubeResolvent d) (𝓝[>] 0) (𝓝 (berlinKacCriticalBeta d)) := by
  have h := (berlinKacCubeResolvent_antitone d).tendsto_nhdsGT 0
  rw [sSup_image] at h
  rw [berlinKacCriticalBeta_eq_iSup]
  simpa only [mem_Ioi, gt_iff_lt] using h

/-- The same limit for the real resolvent `∫ (u + g)⁻¹`, embedded in `[0, ∞]`. -/
theorem berlinKac_cube_resolvent_tendsto_criticalBeta :
    Tendsto (fun u : ℝ => ENNReal.ofReal (∫ x in bkCube d, (u + bkCubeGap x)⁻¹)) (𝓝[>] 0)
      (𝓝 (berlinKacCriticalBeta d)) :=
  (berlinKacCubeResolvent_tendsto d).congr'
    (eventually_nhdsWithin_of_forall fun _u hu => berlinKacCubeResolvent_eq_ofReal d hu)

/-- `β_c > 0`. -/
theorem berlinKacCriticalBeta_pos : 0 < berlinKacCriticalBeta d := by
  rw [← berlinKacCubeResolvent_zero]
  refine lt_of_lt_of_le ?_ (berlinKacCubeResolvent_antitone d zero_le_one)
  rw [berlinKacCubeResolvent_eq_ofReal d one_pos, ENNReal.ofReal_pos]
  exact lt_of_lt_of_le (by positivity) (berlinKac_cube_resolvent_ge d one_pos)

/-- **Strict monotonicity.** `u ↦ ∫ (u + g)⁻¹` is strictly decreasing on `(0, ∞)`. -/
theorem berlinKac_cube_resolvent_strictAntiOn :
    StrictAntiOn (fun u : ℝ => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹) (Ioi 0) := by
  intro u hu v hv huv
  simp only [mem_Ioi] at hu hv
  set c : ℝ := (v - u) / ((u + 2 * d) * (v + 2 * d)) with hc
  have hcpos : 0 < c := div_pos (by linarith) (by positivity)
  have hpt : ∀ x : Fin d → ℝ, (v + bkCubeGap x)⁻¹ + c ≤ (u + bkCubeGap x)⁻¹ := fun x => by
    have hg0 := bkCubeGap_nonneg x
    have hg1 := bkCubeGap_le x
    have hu' : 0 < u + bkCubeGap x := by linarith
    have hv' : 0 < v + bkCubeGap x := by linarith
    have hprod : (u + bkCubeGap x) * (v + bkCubeGap x) ≤ (u + 2 * d) * (v + 2 * d) :=
      mul_le_mul (by linarith) (by linarith) hv'.le (by positivity)
    have h1 : c ≤ (v - u) / ((u + bkCubeGap x) * (v + bkCubeGap x)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
    have h2 : (u + bkCubeGap x)⁻¹ - (v + bkCubeGap x)⁻¹ =
        (v - u) / ((u + bkCubeGap x) * (v + bkCubeGap x)) := by
      field_simp; ring
    linarith
  have hint : ∫ x in bkCube d, ((v + bkCubeGap x)⁻¹ + c) ≤ ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ :=
    integral_mono ((bk_cube_integrable_inv d hv).add (bk_integrableOn_cube continuous_const))
      (bk_cube_integrable_inv d hu) hpt
  rw [integral_add (bk_cube_integrable_inv d hv) (bk_integrableOn_cube continuous_const),
    bk_cube_integral_const] at hint
  show ∫ x in bkCube d, (v + bkCubeGap x)⁻¹ < ∫ x in bkCube d, (u + bkCubeGap x)⁻¹
  linarith

/-- **Uniqueness of the limiting mass.** -/
theorem berlinKac_cube_mass_unique {β m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : ∫ x in bkCube d, (m₁ + bkCubeGap x)⁻¹ = β)
    (h₂ : ∫ x in bkCube d, (m₂ + bkCubeGap x)⁻¹ = β) : m₁ = m₂ :=
  (berlinKac_cube_resolvent_strictAntiOn d).injOn hm₁ hm₂ (h₁.trans h₂.symm)

/-- **Existence criterion.** For `β > 0` the limiting spherical equation has a positive root iff
`β < β_c` (comparison in `[0, ∞]`). -/
theorem berlinKac_cube_mass_exists_iff {β : ℝ} (hβ : 0 < β) :
    (∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔
      ENNReal.ofReal β < berlinKacCriticalBeta d := by
  constructor
  · rintro ⟨ms, hms, hI⟩
    have hlt : β < ∫ x in bkCube d, (ms / 2 + bkCubeGap x)⁻¹ := by
      rw [← hI]
      exact berlinKac_cube_resolvent_strictAntiOn d (half_pos hms) hms (half_lt_self hms)
    calc ENNReal.ofReal β < ENNReal.ofReal (∫ x in bkCube d, (ms / 2 + bkCubeGap x)⁻¹) :=
          (ENNReal.ofReal_lt_ofReal_iff (hβ.trans hlt)).mpr hlt
      _ = berlinKacCubeResolvent d (ms / 2) :=
          (berlinKacCubeResolvent_eq_ofReal d (half_pos hms)).symm
      _ ≤ berlinKacCubeResolvent d 0 := berlinKacCubeResolvent_antitone d (half_pos hms).le
      _ = berlinKacCriticalBeta d := berlinKacCubeResolvent_zero d
  · intro h
    rw [berlinKacCriticalBeta_eq_iSup, lt_iSup_iff] at h
    obtain ⟨u, hu⟩ := h
    rw [lt_iSup_iff] at hu
    obtain ⟨hu0, hlt⟩ := hu
    rw [berlinKacCubeResolvent_eq_ofReal d hu0, ENNReal.ofReal_lt_ofReal_iff'] at hlt
    obtain ⟨ms, hms, hI⟩ := berlinKac_cube_mass_exists d β u hβ hu0 hlt.1.le
    exact ⟨ms, hu0.trans_le hms, hI⟩

/-- **No root at or below the critical temperature.** If `β ≥ β_c` there is no positive root. -/
theorem berlinKac_no_mass_of_criticalBeta_le {β : ℝ} (hβ : 0 < β)
    (hβc : berlinKacCriticalBeta d ≤ ENNReal.ofReal β) :
    ¬ ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β := by
  rw [berlinKac_cube_mass_exists_iff d hβ]
  exact not_lt.mpr hβc

end Resolvent

section Infrared

variable {d : ℕ}

private lemma bk_gap_periodic (n : Fin d → ℝ) (hn : ∀ i, ∃ k : ℤ, n i = k) (x : Fin d → ℝ) :
    bkCubeGap (n + x) = bkCubeGap x := by
  unfold bkCubeGap
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk⟩ := hn i
  simp only [Pi.add_apply, hk]
  rw [show 2 * π * ((k : ℝ) + x i) = 2 * π * x i + (k : ℤ) * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma bk_shift_eq (d : ℕ) :
    (fun _ : Fin d => (-1 / 2 : ℝ)) +ᵥ bkCube d =
      Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2) := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [bkCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, vadd_eq_add,
    Pi.add_apply, Pi.neg_apply]
  refine forall_congr' fun j => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Periodicity: `β_c` is also the integral over the centred cube `[-1/2, 1/2)^d`. -/
private lemma bk_criticalBeta_centred (d : ℕ) :
    berlinKacCriticalBeta d = ∫⁻ x in Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2),
      (ENNReal.ofReal (bkCubeGap x))⁻¹ := by
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))))
  have h := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin d)) volume
  rw [ZSpan.fundamentalDomain_pi_basisFun] at h
  rw [← bk_shift_eq]
  refine h.setLIntegral_eq (h.vadd_of_comm (fun _ : Fin d => (-1 / 2 : ℝ))) _ fun g x => ?_
  have hg := g.2
  change (g : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) at hg
  rw [Module.Basis.mem_span_iff_repr_mem] at hg
  have hn : ∀ i, ∃ k : ℤ, (g : Fin d → ℝ) i = k := fun i => by
    obtain ⟨k, hk⟩ := hg i
    exact ⟨k, by simpa using hk.symm⟩
  change (ENNReal.ofReal (bkCubeGap ((g : Fin d → ℝ) + x)))⁻¹ = _
  rw [bk_gap_periodic _ hn]

private lemma bk_gap_le_norm (x : Fin d → ℝ) : bkCubeGap x ≤ 2 * π ^ 2 * d * ‖x‖ ^ 2 := by
  unfold bkCubeGap
  calc ∑ j, (1 - Real.cos (2 * π * x j)) ≤ ∑ _j : Fin d, 2 * π ^ 2 * ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * x j)
          have h2 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
          have h3 : x j ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          have h4 : 2 * π ^ 2 * x j ^ 2 ≤ 2 * π ^ 2 * ‖x‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left h3 (sq_nonneg π); linarith
          have h5 : (2 * π * x j) ^ 2 / 2 = 2 * π ^ 2 * x j ^ 2 := by ring
          linarith
    _ = 2 * π ^ 2 * d * ‖x‖ ^ 2 := by simp; ring

private lemma bk_norm_le_gap {x : Fin d → ℝ} (hx : ∀ j, |x j| ≤ 1 / 2) :
    8 * ‖x‖ ^ 2 ≤ bkCubeGap x := by
  have hπ := pi_pos
  have hj : ∀ j, 8 * x j ^ 2 ≤ 1 - Real.cos (2 * π * x j) := fun j => by
    have hb : |2 * π * x j| ≤ π := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      calc 2 * π * |x j| ≤ 2 * π * (1 / 2) := mul_le_mul_of_nonneg_left (hx j) (by positivity)
        _ = π := by ring
    have hc := Real.cos_le_one_sub_mul_cos_sq hb
    have : 2 / π ^ 2 * (2 * π * x j) ^ 2 = 8 * x j ^ 2 := by field_simp; ring
    linarith
  have hsum : 8 * ∑ j, x j ^ 2 ≤ bkCubeGap x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hj j
  have hn : ‖x‖ ^ 2 ≤ ∑ j, x j ^ 2 := by
    have : ‖x‖ ≤ √(∑ j, x j ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      fun j => by
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt
          (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j))
    calc ‖x‖ ^ 2 ≤ (√(∑ j, x j ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- Polar coordinates: `‖x‖⁻²` (sup norm) is integrable near the origin of `ℝ^d` iff `d > 2`. -/
private lemma bk_cube_radial [NeZero d] {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Fin d → ℝ => (‖x‖ ^ 2)⁻¹) (ball 0 r) ↔ 2 < d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [integrableOn_fun_norm_addHaar (volume : Measure (Fin d → ℝ))
    (f := fun y : ℝ => (y ^ 2)⁻¹)]
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  have he : EqOn (fun y : ℝ => y ^ (d - 1) * (y ^ 2)⁻¹)
      (fun y : ℝ => y ^ ((d : ℝ) - 1 - 2)) (Ioo 0 r) := by
    intro y hy
    change y ^ (d - 1) * (y ^ 2)⁻¹ = y ^ ((d : ℝ) - 1 - 2)
    rw [Real.rpow_sub hy.1, div_eq_mul_inv, ← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub hd, Real.rpow_natCast, Real.rpow_two]
  rw [integrableOn_congr_fun he measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  rw [show (-1 : ℝ) < (d : ℝ) - 1 - 2 ↔ (2 : ℝ) < d by constructor <;> intro h <;> linarith]
  norm_cast

private lemma bk_cube_radial_lintegral [NeZero d] {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in ball (0 : Fin d → ℝ) r, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) < ∞ ↔ 2 < d := by
  rw [← bk_cube_radial hr, IntegrableOn, Integrable,
    ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  have hm : Measurable (fun x : Fin d → ℝ => (‖x‖ ^ 2)⁻¹) := by fun_prop
  simp [hm.aestronglyMeasurable]

/-- **Berlin–Kac infrared criterion.** `β_c(d) = ∫_{[0,1)^d} g⁻¹` is finite iff `d > 2`. -/
theorem berlinKacCriticalBeta_lt_top_iff (d : ℕ) : berlinKacCriticalBeta d < ∞ ↔ 2 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hvol : volume (bkCube 0) = 1 := by simp [bkCube, Real.volume_pi_Ico]
    simp [berlinKacCriticalBeta, bkCubeGap, hvol]
  have : NeZero d := ⟨hd.ne'⟩
  have hmeas : MeasurableSet (Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [bk_criticalBeta_centred]
  constructor
  · intro h
    have hsub : ball (0 : Fin d → ℝ) (1 / 2) ⊆ Set.pi univ fun _ => Ico (-1 / 2 : ℝ) (1 / 2) := by
      intro x hx j _
      have h2 : |x j| < 1 / 2 := by
        have := norm_le_pi_norm x j
        rw [Real.norm_eq_abs] at this
        exact this.trans_lt (mem_ball_zero_iff.mp hx)
      rw [abs_lt] at h2
      exact ⟨by linarith, h2.2⟩
    set K : ℝ := 2 * π ^ 2 * d with hK
    have hKpos : 0 < K := by positivity
    have hpt : ∀ x : Fin d → ℝ, ENNReal.ofReal K⁻¹ * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) ≤
        (ENNReal.ofReal (bkCubeGap x))⁻¹ := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      have hn : 0 < ‖x‖ ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le), ← mul_inv,
        ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (bk_gap_le_norm x))
    have hle : ENNReal.ofReal K⁻¹ * ∫⁻ x in ball (0 : Fin d → ℝ) (1 / 2),
        ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) ≤ ∫⁻ x in Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2),
          (ENNReal.ofReal (bkCubeGap x))⁻¹ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (lintegral_mono fun x => hpt x).trans (lintegral_mono_set hsub)
    have hfin := ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt h).ne
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hKpos)).ne'
    exact (bk_cube_radial_lintegral (by norm_num)).mp hfin
  · intro hd2
    have hsub : (Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2)) ⊆ ball 0 1 := by
      intro x hx
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
        fun j => ?_) (by norm_num)
      obtain ⟨h1, h2⟩ := hx j (mem_univ j)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨h1.trans_eq' (by ring), h2.le⟩
    have hne : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ≠ 0 := by
      rw [ae_iff]; simp
    have hle : ∫⁻ x in Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2),
        (ENNReal.ofReal (bkCubeGap x))⁻¹ ≤
          ∫⁻ x in Set.pi univ fun _ : Fin d => Ico (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal 8⁻¹ * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hne] with x hx hx0
      have hb : ∀ j, |x j| ≤ 1 / 2 := fun j => by
        obtain ⟨h1, h2⟩ := hx j (mem_univ j)
        rw [abs_le]; exact ⟨h1.trans_eq' (by ring), h2.le⟩
      have hn : 0 < ‖x‖ ^ 2 := by positivity
      have hg := bk_norm_le_gap hb
      rw [← ENNReal.ofReal_mul (by norm_num), ← mul_inv,
        ← ENNReal.ofReal_inv_of_pos (by linarith)]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hg)
    refine hle.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set hsub).trans_lt ((bk_cube_radial_lintegral one_pos).mpr hd2))

theorem berlinKacCriticalBeta_eq_top_iff (d : ℕ) : berlinKacCriticalBeta d = ∞ ↔ d ≤ 2 := by
  rw [← not_lt_top_iff, berlinKacCriticalBeta_lt_top_iff, not_lt]

end Infrared

section Consequences

/-- **Low dimensions.** For `d ≤ 2` the limiting spherical equation has a (unique) positive
root for every `β > 0`: there is no finite critical temperature. -/
theorem berlinKac_cube_mass_exists_lowDim (d : ℕ) (hd : d ≤ 2) {β : ℝ} (hβ : 0 < β) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β := by
  rw [berlinKac_cube_mass_exists_iff d hβ, (berlinKacCriticalBeta_eq_top_iff d).mpr hd]
  exact ENNReal.ofReal_lt_top

/-- **High dimensions.** For `d ≥ 3`, `β_c` is a finite positive real and a positive root exists
iff `β < β_c`. -/
theorem berlinKac_cube_mass_exists_iff_highDim (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔
      β < (berlinKacCriticalBeta d).toReal := by
  rw [berlinKac_cube_mass_exists_iff d hβ, ENNReal.ofReal_lt_iff_lt_toReal hβ.le
    ((berlinKacCriticalBeta_lt_top_iff d).mpr (by omega)).ne]

theorem berlinKacCriticalBeta_toReal_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < (berlinKacCriticalBeta d).toReal :=
  ENNReal.toReal_pos (berlinKacCriticalBeta_pos d).ne'
    ((berlinKacCriticalBeta_lt_top_iff d).mpr (by omega)).ne

/-- **CP-58 below the critical temperature.** If `0 < β < β_c` (in `[0, ∞]`) the positive root
exists and the Berlin–Kac free energy limit holds. -/
theorem berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : 0 < β) (hβc : ENNReal.ofReal β < berlinKacCriticalBeta d) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) := by
  obtain ⟨ms, hms, hI⟩ := (berlinKac_cube_mass_exists_iff d hβ).mpr hβc
  exact ⟨ms, hms, hI, berlinKac_torus_freeEnergy_limit d hd β ms hβ hms hI⟩

/-- **`d ∈ {1, 2}`: uncondensed at every temperature.** For every `β > 0` the Berlin–Kac free
energy limit holds with the unique positive root `m*`. -/
theorem berlinKac_torus_freeEnergy_limit_lowDim (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (β : ℝ)
    (hβ : 0 < β) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) :=
  berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta d hd1 β hβ
    ((berlinKacCriticalBeta_eq_top_iff d).mpr hd2 ▸ ENNReal.ofReal_lt_top)

/-- **`d ≥ 3`: the whole high-temperature phase.** For every `0 < β < β_c < ∞` the Berlin–Kac
free energy limit holds. -/
theorem berlinKac_torus_freeEnergy_limit_highDim (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) :=
  berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta d (by omega) β hβ
    ((ENNReal.ofReal_lt_iff_lt_toReal hβ.le
      ((berlinKacCriticalBeta_lt_top_iff d).mpr (by omega)).ne).mpr hβc)

/-- **Berlin–Kac: a finite critical temperature exists iff `d > 2`.** There is a real
`β_c > 0` such that for every `β > 0` the infinite-volume spherical equation
`∫_{[0,1)^d} (m + g)⁻¹ = β` has a positive root exactly when `β < β_c`, if and only if `d > 2`
(then `β_c = ∫ g⁻¹`). -/
theorem berlinKac_phaseTransition_iff (d : ℕ) :
    (∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
      ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc)) ↔ 2 < d := by
  constructor
  · rintro ⟨βc, hβc, h⟩
    by_contra hd
    have hroot := berlinKac_cube_mass_exists_lowDim d (by omega) hβc
    exact lt_irrefl βc ((h βc hβc).mp hroot)
  · intro hd
    exact ⟨_, berlinKacCriticalBeta_toReal_pos d hd, fun β hβ =>
      berlinKac_cube_mass_exists_iff_highDim d hd hβ⟩

end Consequences

/-!
## CP-59.18–CP-59.28 · Non-analytic limiting free energy at `β_c` for `d ≥ 3`

Merged from the former module `BerlinKacNonAnalyticity` (written by Claude Opus 5.5 medium).
With `F_β(u) = β u - ∫ log (u + g)` (`berlinKacLimitAction`, CP-58) and `β_c = ∫ g⁻¹`, the
**limiting variational free energy** is `ψ_d(β) = inf_{u ≥ 0} F_β(u)`
(`berlinKacVariationalFreeEnergy`). For `d ≥ 3` we prove: `g > 0` a.e. on the cube, `g⁻¹` and
`log g` are integrable and `∫ g⁻¹ = β_c`; (i) `ψ_d(β) = -∫ log g` for `β ≥ β_c`; the infimum is
attained at the positive spherical root `m*` when it exists; (ii) `ψ_d(β) < -∫ log g` for
`0 < β < β_c`; (iii) no analytic germ at `β_c` agrees with `a ψ_d + b` (`a, b` analytic,
`a(β_c) ≠ 0`), in particular for the free energy per site `-(ψ_d/2 + log (2π/β)/2)/β`; and
`ψ_d` is the limit of the per-site hard-constraint log-partition function (up to
`log (2π/β)/2`) for `0 < β < β_c` and of the per-site torus saddle action for `β ≥ β_c`.

**Proof sketch.** The integrated logarithmic tangent inequality (`berlinKac_integrated_tangent`,
CP-56) at `b = g`, `b = m* + g` and `b = m*/2 + g`; the identity principle
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) for (iii); `β_c < ∞` for `d ≥ 3` gives
`g > 0` a.e. and `|log g| ≤ 2d + g⁻¹`.

**Not covered.** (The condensed-phase hard-constraint free energy and the non-analyticity of the
physical free energy, the real-space nearest-neighbour form and the analyticity of the physical
free energy for `d = 1, 2` are proved in the R-CP19 block appended at the end of this file.) The
order of the transition and critical exponents; analyticity of `ψ_d` itself for `d ≤ 2`.
`ψ_d` uses Lean's `Real.log 0 = 0` on the null set `{g = 0}`.
-/

/-- The limiting variational free energy `ψ_d(β) = inf_{u ≥ 0} (β u - ∫_{[0,1)^d} log (u + g))`. -/
noncomputable def berlinKacVariationalFreeEnergy (d : ℕ) (β : ℝ) : ℝ :=
  ⨅ u : Set.Ici (0 : ℝ), berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u

section Integrability

variable (d : ℕ)

/-- For `d ≥ 3` the symbol is positive almost everywhere on the cube. -/
theorem berlinKac_cube_gap_pos_ae (hd : 3 ≤ d) :
    ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x := by
  have hfin : berlinKacCriticalBeta d ≠ ∞ :=
    ((berlinKacCriticalBeta_lt_top_iff d).mpr (by omega)).ne
  have hmeas : AEMeasurable (fun x : Fin d → ℝ => (ENNReal.ofReal (bkCubeGap x))⁻¹)
      (volume.restrict (bkCube d)) :=
    (measurable_bkCubeGap d).ennreal_ofReal.inv.aemeasurable
  filter_upwards [ae_lt_top' hmeas hfin] with x hx
  exact ENNReal.ofReal_pos.mp (ENNReal.inv_lt_top.mp hx)

/-- For `d ≥ 3`, `∫⁻ ofReal (g⁻¹) = β_c`. -/
private lemma bk_lintegral_inv_gap (hd : 3 ≤ d) :
    ∫⁻ x in bkCube d, ENNReal.ofReal (bkCubeGap x)⁻¹ = berlinKacCriticalBeta d := by
  unfold berlinKacCriticalBeta
  refine lintegral_congr_ae ?_
  filter_upwards [berlinKac_cube_gap_pos_ae d hd] with x hx
  exact ENNReal.ofReal_inv_of_pos hx

/-- For `d ≥ 3`, `g⁻¹` is integrable on the cube. -/
theorem berlinKac_cube_integrable_inv_gap (hd : 3 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => (bkCubeGap x)⁻¹) (bkCube d) := by
  refine ⟨(measurable_bkCubeGap d).inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => inv_nonneg.mpr (bkCubeGap_nonneg x)),
    bk_lintegral_inv_gap d hd]
  exact (berlinKacCriticalBeta_lt_top_iff d).mpr (by omega)

/-- For `d ≥ 3`, `∫ g⁻¹ = β_c` as a real number. -/
theorem berlinKac_cube_integral_inv_gap (hd : 3 ≤ d) :
    ∫ x in bkCube d, (bkCubeGap x)⁻¹ = (berlinKacCriticalBeta d).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => inv_nonneg.mpr (bkCubeGap_nonneg x))
    (measurable_bkCubeGap d).inv.aestronglyMeasurable, bk_lintegral_inv_gap d hd]

/-- For `d ≥ 3`, `log g` is integrable on the cube (`|log g| ≤ 2d + g⁻¹`). -/
theorem berlinKac_cube_integrable_log_gap (hd : 3 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (bkCubeGap x)) (bkCube d) := by
  refine Integrable.mono' ((berlinKac_cube_integrable_inv_gap d hd).add
      (bk_integrableOn_cube (continuous_const (y := (2 * d : ℝ)))))
    (measurable_bkCubeGap d).log.aestronglyMeasurable ?_
  filter_upwards [berlinKac_cube_gap_pos_ae d hd] with x hx
  rw [Real.norm_eq_abs, abs_le]
  have hup : Real.log (bkCubeGap x) ≤ bkCubeGap x - 1 := Real.log_le_sub_one_of_pos hx
  have hlow : Real.log (bkCubeGap x)⁻¹ ≤ (bkCubeGap x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlow
  have hle := bkCubeGap_le x
  have hinv : 0 < (bkCubeGap x)⁻¹ := inv_pos.mpr hx
  simp only [Pi.add_apply]
  constructor <;> linarith

private lemma bk_integrable_log_shift (hd : 3 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (u + bkCubeGap x)) (bkCube d) := by
  rcases hu.eq_or_lt with rfl | hu
  · simpa only [zero_add] using berlinKac_cube_integrable_log_gap d hd
  · exact bk_cube_integrable_log d hu

end Integrability

section Variational

variable (d : ℕ)

/-- Abbreviation for the limiting action on the unit cube. -/
local notation "𝔉" => berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap

/-- If `u₀ ≥ 0` minimizes `F_β` on `[0, ∞)`, then `ψ_d(β) = F_β(u₀)`. -/
private lemma bk_psi_eq_of_min {β u₀ : ℝ} (hu₀ : 0 ≤ u₀) (hmin : ∀ u, 0 ≤ u → 𝔉 β u₀ ≤ 𝔉 β u) :
    berlinKacVariationalFreeEnergy d β = 𝔉 β u₀ := by
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  have hbdd : BddBelow (Set.range fun u : Set.Ici (0 : ℝ) => 𝔉 β u) := by
    refine ⟨𝔉 β u₀, ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact hmin u hu
  unfold berlinKacVariationalFreeEnergy
  apply le_antisymm
  · exact ciInf_le hbdd ⟨u₀, hu₀⟩
  · exact le_ciInf fun u => hmin u.1 u.2

/-- `F_β(0) = -∫ log g`. -/
private lemma bk_action_zero (β : ℝ) : 𝔉 β 0 = -∫ x in bkCube d, Real.log (bkCubeGap x) := by
  simp [berlinKacLimitAction]

/-- **(i) Condensed side.** For `d ≥ 3` and `β ≥ β_c`, `ψ_d(β) = -∫ log g`. -/
theorem berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : (berlinKacCriticalBeta d).toReal ≤ β) :
    berlinKacVariationalFreeEnergy d β = -∫ x in bkCube d, Real.log (bkCubeGap x) := by
  rw [← bk_action_zero d β]
  refine bk_psi_eq_of_min d le_rfl fun u hu => ?_
  have hpos := berlinKac_cube_gap_pos_ae d hd
  have ht := berlinKac_integrated_tangent (μ := volume.restrict (bkCube d))
    (fun x => u + bkCubeGap x) (fun x => bkCubeGap x) u
    (by filter_upwards [hpos] with x hx; linarith)
    hpos (Eventually.of_forall fun x => by simp)
    (bk_integrable_log_shift d hd hu) (berlinKac_cube_integrable_log_gap d hd)
    (berlinKac_cube_integrable_inv_gap d hd)
  rw [berlinKac_cube_integral_inv_gap d hd] at ht
  simp only [berlinKacLimitAction, zero_add, mul_zero, zero_sub] at ht ⊢
  nlinarith [ht]

/-- The positive root minimizes `F_β` on `[0, ∞)` (`d ≥ 3`). -/
private lemma bk_root_min (hd : 3 ≤ d) {β ms : ℝ} (hms : 0 < ms)
    (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) (u : ℝ) (hu : 0 ≤ u) :
    𝔉 β ms ≤ 𝔉 β u := by
  have hpos := berlinKac_cube_gap_pos_ae d hd
  have ht := berlinKac_integrated_tangent (μ := volume.restrict (bkCube d))
    (fun x => u + bkCubeGap x) (fun x => ms + bkCubeGap x) (u - ms)
    (by filter_upwards [hpos] with x hx; linarith)
    (Eventually.of_forall fun x => by linarith [bkCubeGap_nonneg x])
    (Eventually.of_forall fun x => by simp)
    (bk_integrable_log_shift d hd hu) (bk_cube_integrable_log d hms)
    (bk_cube_integrable_inv d hms)
  rw [hI] at ht
  simp only [berlinKacLimitAction] at ht ⊢
  nlinarith [ht]

/-- **The infimum is attained at the spherical root.** For `d ≥ 3`, if `m* > 0` solves
`∫ (m* + g)⁻¹ = β`, then `ψ_d(β) = F_β(m*)`. -/
theorem berlinKac_variationalFreeEnergy_eq_root (hd : 3 ≤ d) {β ms : ℝ} (hms : 0 < ms)
    (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) :
    berlinKacVariationalFreeEnergy d β =
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms :=
  bk_psi_eq_of_min d hms.le (bk_root_min d hd hms hI)

/-- **(ii) Uncondensed side.** For `d ≥ 3` and `0 < β < β_c`, `ψ_d(β) < -∫ log g`. -/
theorem berlinKac_variationalFreeEnergy_lt (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    berlinKacVariationalFreeEnergy d β < -∫ x in bkCube d, Real.log (bkCubeGap x) := by
  obtain ⟨ms, hms, hI⟩ := (berlinKac_cube_mass_exists_iff_highDim d hd hβ).mpr hβc
  have hu₀ : 0 < ms / 2 := half_pos hms
  have hlt : β < ∫ x in bkCube d, (ms / 2 + bkCubeGap x)⁻¹ := by
    rw [← hI]
    exact berlinKac_cube_resolvent_strictAntiOn d hu₀ hms (half_lt_self hms)
  have hpos := berlinKac_cube_gap_pos_ae d hd
  have ht := berlinKac_integrated_tangent (μ := volume.restrict (bkCube d))
    (fun x => bkCubeGap x) (fun x => ms / 2 + bkCubeGap x) (-(ms / 2))
    hpos (Eventually.of_forall fun x => by linarith [bkCubeGap_nonneg x])
    (Eventually.of_forall fun x => by simp)
    (berlinKac_cube_integrable_log_gap d hd) (bk_cube_integrable_log d hu₀)
    (bk_cube_integrable_inv d hu₀)
  have hF : 𝔉 β (ms / 2) < -∫ x in bkCube d, Real.log (bkCubeGap x) := by
    simp only [berlinKacLimitAction] at ht ⊢
    nlinarith [ht, mul_lt_mul_of_pos_left hlt hu₀]
  rw [berlinKac_variationalFreeEnergy_eq_root d hd hms hI]
  exact (bk_root_min d hd hms hI (ms / 2) hu₀.le).trans_lt hF

end Variational

section NonAnalytic

variable (d : ℕ)

/-- Core of (iii): no analytic germ at `β_c` agrees with `ψ_d`. -/
private lemma bk_psi_not_analyticAt (hd : 3 ≤ d) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal] berlinKacVariationalFreeEnergy d := by
  rintro ⟨f, hf, hfeq⟩
  have hβc : 0 < (berlinKacCriticalBeta d).toReal := berlinKacCriticalBeta_toReal_pos d hd
  obtain ⟨r, hr, hfan⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, hfε⟩ := Metric.eventually_nhds_iff_ball.mp hfeq
  have hρ : 0 < min r ε := lt_min hr hε
  have hfU : AnalyticOnNhd ℝ f (ball (berlinKacCriticalBeta d).toReal (min r ε)) :=
    hfan.mono (ball_subset_ball (min_le_left _ _))
  have hagree : ∀ y ∈ ball (berlinKacCriticalBeta d).toReal (min r ε),
      f y = berlinKacVariationalFreeEnergy d y :=
    fun y hy => hfε y (ball_subset_ball (min_le_right _ _) hy)
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => -∫ x in bkCube d, Real.log (bkCubeGap x))
      (ball (berlinKacCriticalBeta d).toReal (min r ε)) := fun _ _ => analyticAt_const
  have hz₀ : (berlinKacCriticalBeta d).toReal + min r ε / 2 ∈
      ball (berlinKacCriticalBeta d).toReal (min r ε) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hev : f =ᶠ[𝓝 ((berlinKacCriticalBeta d).toReal + min r ε / 2)]
      fun _ => -∫ x in bkCube d, Real.log (bkCubeGap x) := by
    have hopen : IsOpen (ball (berlinKacCriticalBeta d).toReal (min r ε) ∩
        Ioi (berlinKacCriticalBeta d).toReal) := isOpen_ball.inter isOpen_Ioi
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hz₀, ?_⟩) fun y hy => ?_
    · show (berlinKacCriticalBeta d).toReal < (berlinKacCriticalBeta d).toReal + min r ε / 2
      linarith
    · rw [hagree y hy.1]
      exact berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le d hd (le_of_lt hy.2)
  have heq := hfU.eqOn_of_preconnected_of_eventuallyEq hconst
    (convex_ball _ _).isPreconnected hz₀ hev
  have hm : 0 < min (min r ε) (berlinKacCriticalBeta d).toReal := lt_min hρ hβc
  have hm1 := min_le_left (min r ε) (berlinKacCriticalBeta d).toReal
  have hm2 := min_le_right (min r ε) (berlinKacCriticalBeta d).toReal
  have hy : (berlinKacCriticalBeta d).toReal - min (min r ε) (berlinKacCriticalBeta d).toReal / 2 ∈
      ball (berlinKacCriticalBeta d).toReal (min r ε) := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hlt := berlinKac_variationalFreeEnergy_lt d hd
    (β := (berlinKacCriticalBeta d).toReal - min (min r ε) (berlinKacCriticalBeta d).toReal / 2)
    (by linarith) (by linarith)
  rw [← hagree _ hy, heq hy] at hlt
  exact lt_irrefl _ hlt

/-- **(iii) Non-analyticity at `β_c`.** For `d ≥ 3`, for any functions `a, b` analytic at
`β_c` with `a(β_c) ≠ 0`, no function analytic at `β_c` agrees with `a ψ_d + b` on a
neighbourhood of `β_c`. With `a = 1`, `b = 0`: `ψ_d` is not real-analytic at `β_c`. -/
theorem berlinKac_variationalFreeEnergy_not_analyticAt (hd : 3 ≤ d) (a b : ℝ → ℝ)
    (ha : AnalyticAt ℝ a (berlinKacCriticalBeta d).toReal)
    (hb : AnalyticAt ℝ b (berlinKacCriticalBeta d).toReal)
    (ha0 : a (berlinKacCriticalBeta d).toReal ≠ 0) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal]
        fun β => a β * berlinKacVariationalFreeEnergy d β + b β := by
  rintro ⟨f, hf, hfeq⟩
  refine bk_psi_not_analyticAt d hd ⟨fun β => (f β - b β) / a β, (hf.sub hb).div ha ha0, ?_⟩
  have hne : ∀ᶠ β in 𝓝 (berlinKacCriticalBeta d).toReal, a β ≠ 0 :=
    ha.continuousAt.eventually_ne ha0
  filter_upwards [hfeq, hne] with β h1 h2
  rw [h1, add_sub_cancel_right, mul_div_cancel_left₀ _ h2]

/-- **The free energy per site is not analytic at `β_c`.** For `d ≥ 3`,
`f(β) = -(ψ_d(β)/2 + log (2π/β)/2)/β` admits no analytic germ at `β_c`. -/
theorem berlinKac_freeEnergyDensity_not_analyticAt (hd : 3 ≤ d) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal]
        fun β => -(berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2) / β := by
  have hβc := berlinKacCriticalBeta_toReal_pos d hd
  have h2β : AnalyticAt ℝ (fun β : ℝ => 2 * β) (berlinKacCriticalBeta d).toReal :=
    analyticAt_const.mul analyticAt_id
  have h2β0 : 2 * (berlinKacCriticalBeta d).toReal ≠ 0 := by positivity
  have hq : AnalyticAt ℝ (fun β : ℝ => 2 * π / β) (berlinKacCriticalBeta d).toReal :=
    analyticAt_const.div analyticAt_id hβc.ne'
  have hlog : AnalyticAt ℝ (fun β : ℝ => Real.log (2 * π / β)) (berlinKacCriticalBeta d).toReal :=
    (analyticAt_log (by positivity)).comp hq
  rintro ⟨f, hf, hfeq⟩
  refine berlinKac_variationalFreeEnergy_not_analyticAt d hd (fun β => -(1 / (2 * β)))
    (fun β => -(Real.log (2 * π / β) / (2 * β))) (analyticAt_const.div h2β h2β0).neg
    (hlog.div h2β h2β0).neg (neg_ne_zero.mpr (one_div_ne_zero h2β0)) ⟨f, hf, ?_⟩
  filter_upwards [hfeq] with β h
  rw [h]
  ring

end NonAnalytic

section Thermodynamic

variable (d : ℕ)

/-- **Uncondensed phase: `ψ_d` is the hard-constraint free energy.** For `d ≥ 3` and
`0 < β < β_c`, the per-site log-partition function of the hard spherical constraint on the
periodic hypercube converges to `ψ_d(β)/2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_limit_variational (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  obtain ⟨ms, hms, hI, hlim⟩ := berlinKac_torus_freeEnergy_limit_highDim d hd β hβ hβc
  rwa [berlinKac_variationalFreeEnergy_eq_root d hd hms hI]

/-- **Condensed phase: `ψ_d` is the limit of the torus saddle action.** For `d ≥ 3` and
`β ≥ β_c`, the per-site CP-44 saddle action converges to `ψ_d(β) = -∫ log g` (CP-57 with its
positivity and integrability hypotheses discharged). -/
theorem berlinKac_torus_condensed_limit_variational (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) :
    ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacVariationalFreeEnergy d β)) := by
  rw [berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le d hd hβc]
  exact berlinKac_torus_condensed_limit d β ((berlinKacCriticalBeta_toReal_pos d hd).trans_le hβc)
    (berlinKac_cube_gap_pos_ae d hd) (berlinKac_cube_integrable_log_gap d hd)
    (berlinKac_cube_integrable_inv_gap d hd)
    (by rw [berlinKac_cube_integral_inv_gap d hd]; exact hβc)

end Thermodynamic

-- ==== appended: R-CP19 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### Condensed phase: the hard-constraint free energy for `β ≥ β_c` (CP-19)

**Version proved.** Periodic hypercube `(ℤ/(L+1))^d`, `d ≥ 3`, couplings `-β g_L(k)` in
Fourier-diagonal form (the CP-58 conventions), hard constraint on the unit sphere with
Mathlib's surface measure. For `β ≥ β_c = ∫ g⁻¹`,
`(log Z_L + (N/2) log N)/N → -∫ log g / 2 + log (2π/β)/2` (`berlinKac_torus_freeEnergy_limit_condensed`);
with CP-59.27 this gives the Berlin–Kac formula `ψ_d(β)/2 + log (2π/β)/2` at every `β > 0`
(`berlinKac_torus_freeEnergy_limit_all`), and the physical free energy per site is not
real-analytic at `β_c` (`berlinKac_physicalFreeEnergy_not_analyticAt`).

**Proof sketch.** Upper bound: the exponential-tilt bound of CP-54 needs no saddle, so for every
fixed mass `u > 0` the per-site free energy is at most `F(u)/2 + log (2π/β)/2` up to mesh and
shell-width errors (`berlinKac_torus_hard_upper`); `F(u) ≤ βu - ∫ log g`. Lower bound: the zero
mode `k = 0` carries no coupling, so integrating it first over the shell gives a slice of length
`≥ δ√N/2` for every non-zero-mode configuration in the ball `∑ yⱼ² ≤ N(1-δ)`
(`berlinKacShellPartition_ge_slice`); a Chernoff bound with precisions `βu + β g_k ≥ βu` shows
that this ball carries all but `exp (-δ² βu N/16)` of the Gaussian mass once
`∫ (u + g)⁻¹ < β (1 - 2δ)` (`bk_gauss_ball_ge`), which holds for small `δ` because
`∫ (u + g)⁻¹ < β_c ≤ β`. Finally `∫ log (u + g) ≤ ∫ log g + u β_c` and `u, δ → 0`.

**Assumptions.** `d ≥ 3`, `β ≥ β_c` (finite by CP-59.3). No saddle, gap or root hypothesis.

**Real-space form.** `berlinKac_torus_nn_partition_eq` identifies the hard-sphere integral of the
real-space nearest-neighbour coupling `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus with
`exp (N β d)` times the Fourier-diagonal integral at couplings `-2β g_L(k)`: the complex Fourier
characters `exp (2πi k·x/(L+1))` diagonalise the coupling matrix (orthogonality from
`AddChar.sum_eq_ite` on `ZMod (L+1)`), so it has the characteristic polynomial, hence the
eigenvalues, of `diag (2β (d - g_L(k)))`, and the sphere-rotation invariance theorem
`berlinKacHard_matrix_eq` (CP-55.11) turns both into the eigenvalue form.

**Analyticity for `d = 1, 2`.** `R(u) = ∫ (u + g)⁻¹` and `∫ log (u + g)` extend holomorphically to
`Re u > 0` (differentiation under the integral sign), hence are real-analytic on `u > 0`, and
`R' < 0`; for `d ≤ 2` every `β > 0` is `R(m*)` with a unique `m* > 0`, and the free-energy limit
composed with `R` is `(R u · u - ∫ log (u + g))/2 + log (2π/R u)/2`, so the analytic inverse
function theorem (`analyticAt_comp_iff_of_deriv_ne_zero`) gives analyticity of the limit.

**Not covered.** The infinite-lattice limit along other exhaustions; analyticity of `ψ_d` itself
for `d ≤ 2` (that needs `log g` integrable on the cube in `d = 1, 2`, so that the infimum over
`u ≥ 0` is attained at `m*`); critical exponents; magnetisation.
-/

/-- The closed ball `∑ yⱼ² ≤ R` of `κ → ℝ`. -/
def bkSqBall (κ : Type*) [Fintype κ] (R : ℝ) : Set (κ → ℝ) :=
  {y | ∑ j, y j ^ 2 ≤ R}

/-- Real-space nearest-neighbour coupling matrix on the periodic torus `(ℤ/(L+1))^d`:
`K x y = ∑ⱼ ([y = x + eⱼ] + [y = x - eⱼ])`, so that `sᵀ K s = 2 ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}`. -/
def berlinKacTorusNN (d L : ℕ) :
    Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℝ :=
  fun x y => ∑ j, ((if y = x + Pi.single j 1 then 1 else 0) +
    (if y = x - Pi.single j 1 then 1 else 0))

/-- Hard spherical-constraint partition integral of the real-space nearest-neighbour model on
the torus: `∫_{‖ω‖=1} exp (N β ∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}) dσ(ω)`, `N = (L+1)^d`. With `s = √N ω` the
exponent is the Berlin–Kac `β ∑_{⟨xy⟩} sₓ s_y` on `∑ sₓ² = N`. -/
noncomputable def berlinKacTorusNNPartition (d L : ℕ) (β : ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
    Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β *
      ∑ x, ∑ j, (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) x *
        (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) (x + Pi.single j 1))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere

section CondensedFinite

/-- Gaussian weight with diagonal precision `a` (local copy). -/
private noncomputable def bkGaussW {κ : Type*} [Fintype κ] (a : κ → ℝ) (x : κ → ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ∑ i, a i * x i ^ 2)

private lemma bkGaussW_eq_prod {κ : Type*} [Fintype κ] (a : κ → ℝ) (x : κ → ℝ) :
    bkGaussW a x = ∏ i, Real.exp (-(a i / 2) * x i ^ 2) := by
  rw [bkGaussW, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma bkGaussW_integrable {κ : Type*} [Fintype κ] (a : κ → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (bkGaussW a) := by
  have h : Integrable (fun x : κ → ℝ => ∏ i, Real.exp (-(a i / 2) * x i ^ 2))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun i (y : ℝ) => Real.exp (-(a i / 2) * y ^ 2))
      (fun i => integrable_exp_neg_mul_sq (by linarith [ha i]))
  have hfun : bkGaussW a = fun x : κ → ℝ => ∏ i, Real.exp (-(a i / 2) * x i ^ 2) :=
    funext (bkGaussW_eq_prod a)
  rw [hfun]
  exact h

private lemma bkGaussW_integral {κ : Type*} [Fintype κ] (a : κ → ℝ) (ha : ∀ i, 0 < a i) :
    ∫ x, bkGaussW a x = ∏ i, Real.sqrt (2 * π / a i) := by
  simp_rw [bkGaussW_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun i (y : ℝ) => Real.exp (-(a i / 2) * y ^ 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_gaussian]
  congr 1
  have := ha i
  field_simp

private lemma bk_sqrt_factor_upper (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (htc : t ≤ c / 2) :
    Real.sqrt (2 * π / (c - t)) ≤
      Real.sqrt (2 * π / c) * Real.exp ((t / c + 2 * (t ^ 2 / c ^ 2)) / 2) := by
  rw [Real.exp_half, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hct : 0 < c - t := by linarith
  have hexp := Real.add_one_le_exp (t / c + 2 * (t ^ 2 / c ^ 2))
  have hpi : 0 < 2 * π := by positivity
  calc 2 * π / (c - t) ≤ 2 * π / c * (t / c + 2 * (t ^ 2 / c ^ 2) + 1) := by
        rw [div_le_iff₀ hct]
        have key : 1 ≤ (t / c + 2 * (t ^ 2 / c ^ 2) + 1) * ((c - t) / c) := by
          have hu : t / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
          have hu0 : 0 ≤ t / c := div_nonneg ht hc.le
          have e1 : (c - t) / c = 1 - t / c := by field_simp
          have e2 : t ^ 2 / c ^ 2 = (t / c) ^ 2 := by rw [div_pow]
          rw [e1, e2]
          nlinarith [mul_nonneg (sq_nonneg (t / c)) (by linarith : 0 ≤ 1 - 2 * (t / c))]
        calc 2 * π = 2 * π * 1 := by ring
          _ ≤ 2 * π * ((t / c + 2 * (t ^ 2 / c ^ 2) + 1) * ((c - t) / c)) :=
              mul_le_mul_of_nonneg_left key hpi.le
          _ = 2 * π / c * (t / c + 2 * (t ^ 2 / c ^ 2) + 1) * (c - t) := by
              field_simp
    _ ≤ 2 * π / c * Real.exp (t / c + 2 * (t ^ 2 / c ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)


private lemma bkSqBall_measurable (κ : Type*) [Fintype κ] (R : ℝ) : MeasurableSet (bkSqBall κ R) :=
  measurableSet_le (by fun_prop : Continuous fun y : κ → ℝ => ∑ j, y j ^ 2).measurable
    measurable_const

private lemma bkSqBall_measure_lt_top (κ : Type*) [Fintype κ] (R : ℝ) :
    volume (bkSqBall κ R) < ∞ := by
  have hsub : bkSqBall κ R ⊆ Set.pi univ fun _ => Icc (-√R) (√R) := by
    intro y hy j _
    have hj : y j ^ 2 ≤ R :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ j)).trans hy
    exact abs_le.mp (Real.abs_le_sqrt hj)
  exact (measure_mono hsub).trans_lt
    ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top)

/-- **Gaussian mass of a ball (Chernoff).** With precisions `z - lam j ≥ z > 0` whose inverse
sum is at most `N (1 - 2δ)`, the ball `∑ yⱼ² ≤ N (1 - δ)` carries the weight
`exp (½ ∑ lam y²)` at least `(1 - exp (-δ² z N / 16))` times the Gaussian normalisation. -/
theorem bk_gauss_ball_ge {κ : Type*} [Fintype κ] (lam : κ → ℝ) (z N δ : ℝ)
    (hz : 0 < z) (hlam : ∀ j, lam j ≤ 0) (hN : 0 ≤ N) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : ∑ j, (z - lam j)⁻¹ ≤ N * (1 - 2 * δ)) :
    (1 - Real.exp (-(δ ^ 2 * z * N / 16))) * ∏ j, Real.sqrt (2 * π / (z - lam j)) ≤
      ∫ y in bkSqBall κ (N * (1 - δ)), Real.exp ((1 / 2) * ∑ j, lam j * y j ^ 2) := by
  set a : κ → ℝ := fun j => z - lam j with ha_def
  have ha : ∀ j, z ≤ a j := fun j => by simp only [a]; linarith [hlam j]
  have hapos : ∀ j, 0 < a j := fun j => hz.trans_le (ha j)
  set t : ℝ := δ * z / 4 with ht_def
  have ht0 : 0 ≤ t := by positivity
  have hta : ∀ j, t ≤ a j / 2 := fun j => by
    have := ha j; simp only [t]; nlinarith
  have hat : ∀ j, 0 < a j - t := fun j => by linarith [hta j, hapos j]
  set R : ℝ := N * (1 - δ)
  set B := bkSqBall κ R
  have hB := bkSqBall_measurable κ R
  set G : ℝ := ∏ j, Real.sqrt (2 * π / a j)
  have hg := bkGaussW_integrable a hapos
  have hg1 := bkGaussW_integrable (fun j => a j - t) hat
  set M : ℝ := ∑ j, (a j)⁻¹
  -- tail bound
  have hpt : ∀ y ∈ Bᶜ, bkGaussW a y ≤
      Real.exp (-(t * R) / 2) * bkGaussW (fun j => a j - t) y := by
    intro y hy
    simp only [B, bkSqBall, mem_compl_iff, mem_ofPred_eq, not_le] at hy
    rw [bkGaussW, bkGaussW, ← Real.exp_add, Real.exp_le_exp]
    have : ∑ j, (a j - t) * y j ^ 2 = ∑ j, a j * y j ^ 2 - t * ∑ j, y j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    nlinarith
  have htail : ∫ y in Bᶜ, bkGaussW a y ≤
      Real.exp (-(t * R) / 2) * ∏ j, Real.sqrt (2 * π / (a j - t)) := by
    calc ∫ y in Bᶜ, bkGaussW a y
        ≤ ∫ y in Bᶜ, Real.exp (-(t * R) / 2) * bkGaussW (fun j => a j - t) y :=
          setIntegral_mono_on hg.integrableOn (hg1.const_mul _).integrableOn hB.compl hpt
      _ ≤ ∫ y, Real.exp (-(t * R) / 2) * bkGaussW (fun j => a j - t) y :=
          setIntegral_le_integral (hg1.const_mul _)
            (Eventually.of_forall fun y => by unfold bkGaussW; positivity)
      _ = _ := by rw [integral_const_mul, bkGaussW_integral _ hat]
  have hprod : ∏ j, Real.sqrt (2 * π / (a j - t)) ≤
      G * Real.exp ((t * M + 2 * t ^ 2 * (M / z)) / 2) := by
    have h1 : ∏ j, Real.sqrt (2 * π / (a j - t)) ≤
        ∏ j, (Real.sqrt (2 * π / a j) * Real.exp ((t / a j + 2 * (t ^ 2 / a j ^ 2)) / 2)) :=
      Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _)
        fun j _ => bk_sqrt_factor_upper (a j) t (hapos j) ht0 (hta j)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _))
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ zero_le_two
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq : ∑ j, 2 * (t ^ 2 / a j ^ 2) ≤ 2 * t ^ 2 * (M / z) := by
      rw [div_eq_mul_inv M, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hinv : (a j)⁻¹ ≤ z⁻¹ := inv_anti₀ hz (ha j)
      have h0 : 0 ≤ (a j)⁻¹ := (inv_pos.mpr (hapos j)).le
      rw [div_eq_mul_inv, ← inv_pow, sq ((a j)⁻¹)]
      nlinarith [mul_le_mul_of_nonneg_left hinv (mul_nonneg h0 (sq_nonneg t))]
    have hfirst : ∑ j, t / a j = t * M := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => div_eq_mul_inv _ _
    rw [← Finset.mul_sum] at hsq
    linarith
  have hMle : M ≤ N * (1 - 2 * δ) := hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hapos j)).le
  have hexp : Real.exp (-(t * R) / 2) * Real.exp ((t * M + 2 * t ^ 2 * (M / z)) / 2) ≤
      Real.exp (-(δ ^ 2 * z * N / 16)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hMz : 2 * t ^ 2 * (M / z) = t * (δ / 2) * M := by
      simp only [t]; field_simp; ring
    rw [hMz]
    simp only [t, R]
    have hMN : M ≤ N := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ δ * z),
      mul_le_mul_of_nonneg_left hMN (by positivity : (0 : ℝ) ≤ δ ^ 2 * z)]
  have hcompl : ∫ y in Bᶜ, bkGaussW a y ≤ Real.exp (-(δ ^ 2 * z * N / 16)) * G := by
    refine htail.trans ?_
    calc Real.exp (-(t * R) / 2) * ∏ j, Real.sqrt (2 * π / (a j - t))
        ≤ Real.exp (-(t * R) / 2) * (G * Real.exp ((t * M + 2 * t ^ 2 * (M / z)) / 2)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = (Real.exp (-(t * R) / 2) * Real.exp ((t * M + 2 * t ^ 2 * (M / z)) / 2)) * G := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp
          (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
  have hsplit := integral_add_compl hB hg
  rw [bkGaussW_integral a hapos] at hsplit
  have hball : (1 - Real.exp (-(δ ^ 2 * z * N / 16))) * G ≤ ∫ y in B, bkGaussW a y := by
    simp only [G] at hcompl ⊢; linarith
  -- the weight dominates the Gaussian
  have hW : IntegrableOn (fun y : κ → ℝ => Real.exp ((1 / 2) * ∑ j, lam j * y j ^ 2)) B := by
    refine Measure.integrableOn_of_bounded (M := 1) (bkSqBall_measure_lt_top κ R).ne
      (by fun_prop : Continuous fun y : κ → ℝ =>
        Real.exp ((1 / 2) * ∑ j, lam j * y j ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : ∑ j, lam j * y j ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hlam j) (sq_nonneg _)
    linarith
  refine hball.trans (setIntegral_mono_on hg.integrableOn hW hB fun y _ => ?_)
  rw [bkGaussW, Real.exp_le_exp]
  have : ∑ j, a j * y j ^ 2 = z * ∑ j, y j ^ 2 - ∑ j, lam j * y j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [a]; ring
  rw [this]
  have : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

end CondensedFinite

section Slice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-dimensional slice of the shell: for `0 ≤ r ≤ N(1-δ)` the set of `t` with
`N(1-δ) ≤ r + t² ≤ N(1+δ)` has length at least `δ √N / 2`. -/
private lemma bk_slice_volume (N δ r : ℝ) (hN : 0 < N) (hδ0 : 0 < δ) (hr0 : 0 ≤ r)
    (hr : r ≤ N * (1 - δ)) :
    ENNReal.ofReal (δ * √N / 2) ≤
      volume {t : ℝ | N * (1 - δ) ≤ r + t ^ 2 ∧ r + t ^ 2 ≤ N * (1 + δ)} := by
  set A := N * (1 - δ) - r with hAdef
  set B := N * (1 + δ) - r with hBdef
  have hA : 0 ≤ A := by linarith
  have hAB : A ≤ B := by simp only [A, B]; nlinarith
  have hsub : Icc (√A) (√B) ⊆
      {t : ℝ | N * (1 - δ) ≤ r + t ^ 2 ∧ r + t ^ 2 ≤ N * (1 + δ)} := by
    intro t ht
    have h0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht.1
    have h1 : A ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht.1 2
      rwa [Real.sq_sqrt hA] at this
    have h2 : t ^ 2 ≤ B := by
      have := pow_le_pow_left₀ h0 ht.2 2
      rwa [Real.sq_sqrt (hA.trans hAB)] at this
    exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ √A := Real.sqrt_nonneg _
  have hpq : √A ≤ √B := Real.sqrt_le_sqrt hAB
  have hp2 : √A ^ 2 = A := Real.sq_sqrt hA
  have hq2 : √B ^ 2 = B := Real.sq_sqrt (hA.trans hAB)
  have hs := Real.sqrt_nonneg N
  have hs2 : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hspos : 0 < √N := Real.sqrt_pos.mpr hN
  have hqN : √B ≤ 2 * √N := by
    by_contra hcon
    push Not at hcon
    have : (2 * √N) ^ 2 < √B ^ 2 := by
      exact pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    nlinarith
  have hdiff : (√B - √A) * (√B + √A) = 2 * N * δ := by
    have : (√B - √A) * (√B + √A) = √B ^ 2 - √A ^ 2 := by ring
    rw [this, hp2, hq2]; simp only [A, B]; ring
  have hsum : √B + √A ≤ 4 * √N := by linarith
  have hnn : 0 ≤ √B - √A := by linarith
  have key : 2 * N * δ ≤ (√B - √A) * (4 * √N) := by
    rw [← hdiff]; exact mul_le_mul_of_nonneg_left hsum hnn
  rw [← hs2] at key
  nlinarith

/-- The zero-mode complement `{i // ¬ i ≠ i0}` has exactly one element. -/
@[instance_reducible] private def bkZeroModeUnique (i0 : ι) : Unique {i // ¬ i ≠ i0} where
  default := ⟨i0, fun h => h rfl⟩
  uniq j := Subtype.ext (not_not.mp j.2)

private lemma bk_sum_split (i0 : ι) (f : ι → ℝ → ℝ) (y : {i // i ≠ i0} → ℝ)
    (w : {i // ¬ i ≠ i0} → ℝ) :
    ∑ i, f i ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ≠ i0)).symm
        (y, w) i) = ∑ j : {i // i ≠ i0}, f j (y j) + f i0 (w ⟨i0, fun h => h rfl⟩) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ i0)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.piEquivPiSubtypeProd, j.2]
  · letI := bkZeroModeUnique i0
    rw [Fintype.sum_unique]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [dif_neg (show ¬ (((default : {i // ¬ i ≠ i0}) : ι) ≠ i0) from not_not.mpr rfl)]
    rfl

/-- The zero-mode factor is one-dimensional: a condition on the single coordinate has the
Lebesgue measure of its set of values. -/
private lemma bk_zeroMode_volume (i0 : ι) (T1 : Set ℝ) :
    volume {w : {i // ¬ i ≠ i0} → ℝ | w ⟨i0, fun h => h rfl⟩ ∈ T1} = volume T1 := by
  have hset : {w : {i // ¬ i ≠ i0} → ℝ | w ⟨i0, fun h => h rfl⟩ ∈ T1} =
      Set.univ.pi (fun _ => T1) := by
    ext w
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j
      have : j = ⟨i0, fun h => h rfl⟩ := Subtype.ext (not_not.mp j.2)
      rw [this]; exact h
    · intro h; exact h _
  have hcard : Fintype.card {i // ¬ i ≠ i0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i0, fun h => h rfl⟩, fun j => Subtype.ext (not_not.mp j.2)⟩
  rw [hset, volume_pi_pi, Finset.prod_const, Finset.card_univ, hcard, pow_one]

/-- **Slicing off the zero mode.** If the coupling of the mode `i0` vanishes and all couplings
are nonpositive, integrating the zero-mode coordinate first gives
`Z_δ ≥ (δ √N / 2) ∫_{∑ yⱼ² ≤ N(1-δ)} exp (½ ∑_{j ≠ i0} λⱼ yⱼ²) dy`. -/
theorem berlinKacShellPartition_ge_slice (lam : ι → ℝ) (i0 : ι) (hlam0 : lam i0 = 0)
    (hlam : ∀ i, lam i ≤ 0) (δ : ℝ) (hδ0 : 0 < δ) :
    δ * √(Fintype.card ι : ℝ) / 2 *
        ∫ y in bkSqBall {i // i ≠ i0} ((Fintype.card ι : ℝ) * (1 - δ)),
          Real.exp ((1 / 2) * ∑ j : {i // i ≠ i0}, lam j * y j ^ 2) ≤
      berlinKacShellPartition lam δ := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i0⟩)
  set c := δ * √N / 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set W : (ι → ℝ) → ℝ := fun s => Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2) with hWdef
  set W' : ({i // i ≠ i0} → ℝ) → ℝ := fun y => Real.exp ((1 / 2) * ∑ j : {i // i ≠ i0}, lam j * y j ^ 2)
    with hW'def
  set S := berlinKacShell ι δ
  have hS := berlinKacShell_measurable ι δ
  set Bb := bkSqBall {i // i ≠ i0} (N * (1 - δ))
  have hBb := bkSqBall_measurable {i // i ≠ i0} (N * (1 - δ))
  have hSsub : S ⊆ bkSqBall ι (N * (1 + δ)) := fun s hs => hs.2
  have hSfin : volume S < ∞ := (measure_mono hSsub).trans_lt (bkSqBall_measure_lt_top _ _)
  have hW1 : ∀ s, W s ≤ 1 := fun s => by
    simp only [W, Real.exp_le_one_iff]
    have : ∑ i, lam i * s i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hlam i) (sq_nonneg _)
    linarith
  have hZ : berlinKacShellPartition lam δ = (∫⁻ s in S, ENNReal.ofReal (W s)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => (Real.exp_pos _).le)
      (by fun_prop : Continuous W).aestronglyMeasurable
  have hY : ∫ y in Bb, W' y = (∫⁻ y in Bb, ENNReal.ofReal (W' y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => (Real.exp_pos _).le)
      (by fun_prop : Continuous W').aestronglyMeasurable
  have hfinS : ∫⁻ s in S, ENNReal.ofReal (W s) ≠ ∞ := by
    refine ne_top_of_le_ne_top hSfin.ne ?_
    calc ∫⁻ s in S, ENNReal.ofReal (W s) ≤ ∫⁻ _s in S, 1 :=
          lintegral_mono fun s => ENNReal.ofReal_le_one.mpr (hW1 s)
      _ = volume S := by rw [setLIntegral_const, one_mul]
  -- the measurable splitting
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ≠ i0)
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ≠ i0)).symm e
  set F : (ι → ℝ) → ℝ≥0∞ := S.indicator fun s => ENNReal.ofReal (W s)
  have hinner : ∀ y, Bb.indicator (fun y => ENNReal.ofReal c * ENNReal.ofReal (W' y)) y ≤
      ∫⁻ w, F (e.symm (y, w)) := by
    intro y
    by_cases hy : y ∈ Bb
    · rw [indicator_of_mem hy]
      set r : ℝ := ∑ j, y j ^ 2
      have hr0 : 0 ≤ r := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hr : r ≤ N * (1 - δ) := hy
      set T1 := {t : ℝ | N * (1 - δ) ≤ r + t ^ 2 ∧ r + t ^ 2 ≤ N * (1 + δ)}
      have hT1 : MeasurableSet T1 :=
        (measurableSet_le measurable_const (measurable_const.add (measurable_id.pow_const 2))).inter
          (measurableSet_le (measurable_const.add (measurable_id.pow_const 2)) measurable_const)
      set T := {w : {i // ¬ i ≠ i0} → ℝ | w ⟨i0, fun h => h rfl⟩ ∈ T1}
      have hT : MeasurableSet T := (measurable_pi_apply _) hT1
      have hvol : volume T = volume T1 := bk_zeroMode_volume i0 T1
      have hpt : ∀ w, T.indicator (fun _ => ENNReal.ofReal (W' y)) w ≤ F (e.symm (y, w)) := by
        intro w
        by_cases hw : w ∈ T
        · rw [indicator_of_mem hw]
          have hw' : N * (1 - δ) ≤ r + w ⟨i0, fun h => h rfl⟩ ^ 2 ∧
              r + w ⟨i0, fun h => h rfl⟩ ^ 2 ≤ N * (1 + δ) := hw
          have hq := bk_sum_split i0 (fun _ x => x ^ 2) y w
          have hl := bk_sum_split i0 (fun i x => lam i * x ^ 2) y w
          beta_reduce at hq hl
          have hmem : e.symm (y, w) ∈ S := by
            show N * (1 - δ) ≤ _ ∧ _ ≤ N * (1 + δ)
            rw [hq]; exact hw'
          simp only [F, indicator_of_mem hmem, W]
          rw [hl, hlam0, zero_mul, add_zero]
        · rw [indicator_of_notMem hw]; exact bot_le
      calc ENNReal.ofReal c * ENNReal.ofReal (W' y)
          = ENNReal.ofReal (W' y) * ENNReal.ofReal c := mul_comm _ _
        _ ≤ ENNReal.ofReal (W' y) * volume T := by
            rw [hvol]; gcongr; exact bk_slice_volume N δ r hN hδ0 hr0 hr
        _ = ∫⁻ w, T.indicator (fun _ => ENNReal.ofReal (W' y)) w :=
            (lintegral_indicator_const hT _).symm
        _ ≤ ∫⁻ w, F (e.symm (y, w)) := lintegral_mono hpt
    · rw [indicator_of_notMem hy]; exact bot_le
  have key : ENNReal.ofReal c * ∫⁻ y in Bb, ENNReal.ofReal (W' y) ≤
      ∫⁻ s in S, ENNReal.ofReal (W s) := by
    calc ENNReal.ofReal c * ∫⁻ y in Bb, ENNReal.ofReal (W' y)
        = ∫⁻ y in Bb, ENNReal.ofReal c * ENNReal.ofReal (W' y) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ y, Bb.indicator (fun y => ENNReal.ofReal c * ENNReal.ofReal (W' y)) y :=
          (lintegral_indicator hBb _).symm
      _ ≤ ∫⁻ y, ∫⁻ w, F (e.symm (y, w)) := lintegral_mono hinner
      _ ≤ ∫⁻ q, F (e.symm q) ∂(volume.prod volume) :=
          (lintegral_prod (fun q => F (e.symm q))
            ((Measurable.indicator ((by fun_prop : Continuous W).measurable.ennreal_ofReal) hS).comp
              e.symm.measurable).aemeasurable).symm.le
      _ = ∫⁻ s, F s := he.lintegral_comp_emb e.symm.measurableEmbedding F
      _ = ∫⁻ s in S, ENNReal.ofReal (W s) := lintegral_indicator hS _
  rw [hZ, hY]
  calc c * (∫⁻ y in Bb, ENNReal.ofReal (W' y)).toReal
      = (ENNReal.ofReal c * ∫⁻ y in Bb, ENNReal.ofReal (W' y)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    _ ≤ _ := ENNReal.toReal_mono hfinS key

end Slice

section HardBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum over the non-zero modes. -/
private lemma bk_sum_ne (i0 : ι) (f : ι → ℝ) :
    ∑ j : {i // i ≠ i0}, f j = ∑ i, f i - f i0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ i0) f]
  have : ∑ j : {i // ¬ i ≠ i0}, f j = f i0 := by
    rw [Fintype.sum_eq_single ⟨i0, fun h => h rfl⟩ fun j hj =>
      absurd (Subtype.ext (not_not.mp j.2)) hj]
  rw [this]; ring

omit [DecidableEq ι] in
/-- Lower bound on `log ρ`, `ρ` the radial factor. -/
private lemma bk_log_radial_ge [Nonempty ι] (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN2 : 2 ≤ Fintype.card ι) :
    0 < berlinKacRadialFactor ι δ ∧
      Real.log (2 * δ) + (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) -
        Real.log (Fintype.card ι) ≤ Real.log (berlinKacRadialFactor ι δ) := by
  obtain ⟨hlo, _⟩ := berlinKacRadialFactor_bounds (ι := ι) δ hδ0.le hδ1.le hN2
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < 2 * δ * √N ^ Fintype.card ι / N := by positivity
  refine ⟨hpos.trans_le hlo, ?_⟩
  have := Real.log_le_log hpos hlo
  rw [Real.log_div (by positivity) hNpos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_sqrt hNpos.le] at this
  linarith

omit [DecidableEq ι] in
/-- Upper bound on `log ρ`. -/
private lemma bk_log_radial_le [Nonempty ι] (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN2 : 2 ≤ Fintype.card ι) :
    Real.log (berlinKacRadialFactor ι δ) ≤
      (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) +
        (Fintype.card ι : ℝ) * δ / 2 - Real.log (Fintype.card ι) := by
  obtain ⟨hρ, _⟩ := bk_log_radial_ge (ι := ι) δ hδ0 hδ1 hN2
  obtain ⟨_, hup⟩ := berlinKacRadialFactor_bounds (ι := ι) δ hδ0.le hδ1.le hN2
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < √(N * (1 + δ)) := Real.sqrt_pos.mpr (by nlinarith)
  have := Real.log_le_log hρ hup
  rw [Real.log_div (by positivity) hNpos.ne', Real.log_pow,
    Real.log_sqrt (by nlinarith), Real.log_mul hNpos.ne' (by linarith)] at this
  have hl : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ); linarith
  nlinarith

omit [DecidableEq ι] in
/-- **Upper bound for every multiplier (no saddle needed).** For any `z` above every
coupling, `log Z_hard + (N/2) log N ≤ Φ(z) + (|z| + Λ) N δ / 2 + log N - log (2δ)`. -/
theorem berlinKacHard_log_le_action [Nonempty ι] (lam : ι → ℝ) (Λ δ z : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hz : ∀ i, lam i < z) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN2 : 2 ≤ Fintype.card ι) (hZ : 0 < berlinKacHardPartition lam) :
    Real.log (berlinKacHardPartition lam) +
        (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) ≤
      berlinKacGaussianAction lam z + (|z| + Λ) * (Fintype.card ι : ℝ) * δ / 2 +
        Real.log (Fintype.card ι) - Real.log (2 * δ) := by
  obtain ⟨hlo, _⟩ := berlinKacShell_hard_bounds lam Λ δ hΛ hδ0 hδ1
  have hup := berlinKacShellPartition_le lam δ z hz
  obtain ⟨hρ, hlogρ⟩ := bk_log_radial_ge (ι := ι) δ hδ0 hδ1 hN2
  set N : ℝ := (Fintype.card ι : ℝ)
  have hpos : 0 < Real.exp (-(Λ * N * δ / 2)) *
      (berlinKacHardPartition lam * berlinKacRadialFactor ι δ) := by positivity
  have h := Real.log_le_log hpos (hlo.trans hup)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul hZ.ne' hρ.ne', Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h
  nlinarith

/-- **Condensed-phase lower bound.** If the mode `i0` has zero coupling, all couplings are
nonpositive with `|λᵢ| ≤ Λ`, and some `z > 0` gives non-zero-mode resolvent
`∑_{i ≠ i0} (z - λᵢ)⁻¹ ≤ N (1 - 2δ)` and `2 exp (-δ² z N / 16) ≤ 1`, then `Z_hard > 0` and
`log Z_hard + (N/2) log N` is at least the Gaussian action of the non-zero modes,
`∑_{i ≠ i0} log (2π/(z - λᵢ))/2`, minus `(Λ + 1) N δ / 2` and an `O(log (N/δ))` term. -/
theorem berlinKacHard_log_ge_condensed (lam : ι → ℝ) (i0 : ι) (Λ δ z : ℝ)
    (hlam0 : lam i0 = 0) (hlam : ∀ i, lam i ≤ 0) (hΛ : ∀ i, |lam i| ≤ Λ) (hz : 0 < z)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card ι)
    (hM : ∑ i, (z - lam i)⁻¹ - z⁻¹ ≤ (Fintype.card ι : ℝ) * (1 - 2 * δ))
    (hlarge : 2 * Real.exp (-(δ ^ 2 * z * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition lam ∧
      (∑ i, Real.log (2 * π / (z - lam i)) / 2 - Real.log (2 * π / z) / 2) +
          Real.log (δ * √(Fintype.card ι : ℝ) / 2) - Real.log 2 -
          (Λ + 1) * (Fintype.card ι : ℝ) * δ / 2 + Real.log (Fintype.card ι) ≤
        Real.log (berlinKacHardPartition lam) +
          (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) := by
  have : Nonempty ι := ⟨i0⟩
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM' : ∑ j : {i // i ≠ i0}, (z - lam j)⁻¹ ≤ N * (1 - 2 * δ) := by
    rw [bk_sum_ne i0 (fun i => (z - lam i)⁻¹)]; simpa [hlam0] using hM
  have hball := bk_gauss_ball_ge (fun j : {i // i ≠ i0} => lam j) z N δ hz
    (fun j => hlam j) hNpos.le hδ0 hδ1.le hM'
  have hslice := berlinKacShellPartition_ge_slice lam i0 hlam0 hlam δ hδ0
  set G : ℝ := ∏ j : {i // i ≠ i0}, Real.sqrt (2 * π / (z - lam j))
  have hG : 0 < G := Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
    (div_pos (by positivity) (by linarith [hlam j]))
  set e := Real.exp (-(δ ^ 2 * z * N / 16))
  set c := δ * √N / 2
  have hc : 0 < c := by positivity
  have hZs : c * ((1 / 2) * G) ≤ berlinKacShellPartition lam δ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hslice
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hG.le) hball
  obtain ⟨_, hup⟩ := berlinKacShell_hard_bounds lam Λ δ hΛ hδ0 hδ1
  have hρlo := bk_log_radial_ge (ι := ι) δ hδ0 hδ1 hN2
  have hρup := bk_log_radial_le (ι := ι) δ hδ0 hδ1 hN2
  have hpos1 : 0 < c * ((1 / 2) * G) := by positivity
  have hZρ : 0 < berlinKacHardPartition lam * berlinKacRadialFactor ι δ := by
    have := hpos1.trans_le (hZs.trans hup)
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have hZ : 0 < berlinKacHardPartition lam := pos_of_mul_pos_left hZρ hρlo.1.le
  refine ⟨hZ, ?_⟩
  have h := Real.log_le_log hpos1 (hZs.trans hup)
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (by norm_num) hG.ne',
    Real.log_mul (Real.exp_pos _).ne' hZρ.ne', Real.log_exp,
    Real.log_mul hZ.ne' hρlo.1.ne'] at h
  have hlogG : Real.log G = ∑ i, Real.log (2 * π / (z - lam i)) / 2 -
      Real.log (2 * π / z) / 2 := by
    rw [Real.log_prod (fun j _ => (Real.sqrt_pos.mpr
      (div_pos (by positivity) (by linarith [hlam j]))).ne')]
    rw [Finset.sum_congr rfl fun (j : {i // i ≠ i0}) _ => Real.log_sqrt (div_pos (by positivity)
      (by linarith [hlam j]) : (0 : ℝ) < 2 * π / (z - lam j)).le]
    rw [bk_sum_ne i0 (fun i => Real.log (2 * π / (z - lam i)) / 2), hlam0, sub_zero]
  have hhalf : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlogG, hhalf] at h
  nlinarith [hρup]

end HardBounds

section TorusCondensed

variable (d : ℕ)

private lemma bk_cube_integral_inv_le {u : ℝ} (hu : 0 < u) :
    ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ ≤ u⁻¹ := by
  calc ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ ≤ ∫ _x in bkCube d, u⁻¹ :=
        integral_mono (bk_cube_integrable_inv d hu) (bk_integrableOn_cube continuous_const)
          fun x => inv_anti₀ hu (by linarith [bkCubeGap_nonneg x])
    _ = u⁻¹ := bk_cube_integral_const d _

/-- **Torus upper bound at a fixed mass `u > 0`** (any phase): the per-site hard-sphere free
energy is at most `F(u)/2 + log (2π/β)/2` plus the mesh, shell-width and `log N / N` errors. -/
theorem berlinKac_torus_hard_upper (L : ℕ) (β u δ : ℝ) (hβ : 0 < β) (hu : 0 < u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)))
    (hZ : 0 < berlinKacHardPartition
      (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) :
    (Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≤
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u / 2 +
        Real.log (2 * π / β) / 2 + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 +
        (β * u + 2 * d * β) * δ / 2 +
        (Real.log (Fintype.card (Fin d → Fin (L + 1))) - Real.log (2 * δ)) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  set N : ℝ := (Fintype.card (Fin d → Fin (L + 1)) : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ := (d : ℝ) * (2 * π / (L + 1 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hH := berlinKacHard_log_le_action (fun k => -(β * berlinKacTorusGap d L k))
    (2 * d * β) δ (β * u)
    (fun k => by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hβ.le (berlinKacTorusGap_nonneg d L k))]
      nlinarith [berlinKacTorusGap_le d L k])
    (fun k => by nlinarith [berlinKacTorusGap_nonneg d L k, mul_pos hβ hu]) hδ0 hδ1 hN2 hZ
  rw [berlinKac_gaussianAction_scaled (berlinKacTorusGap d L) β u hβ
    (fun k => add_pos_of_pos_of_nonneg hu (berlinKacTorusGap_nonneg d L k)),
    abs_of_pos (mul_pos hβ hu)] at hH
  have hA := berlinKac_cells_action_le (μ := volume.restrict (bkCube d)) bkCubeGap
    (berlinKacTorusGap d L) (bkCell L) β u ε (bk_uniform_cells d L)
    (Eventually.of_forall bkCubeGap_nonneg) hu hε0 (berlinKacTorusGap_nonneg d L)
    (bk_cube_integrable_log d hu) (bk_cube_mesh_error d L)
  rw [← hN, div_le_iff₀ hNpos] at hA
  rw [div_le_iff₀ hNpos]
  have e1 : (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u / 2 +
        Real.log (2 * π / β) / 2 + ε / u / 2 + (β * u + 2 * d * β) * δ / 2 +
        (Real.log N - Real.log (2 * δ)) / N) * N =
      (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u + ε / u) * N / 2 +
        N / 2 * Real.log (2 * π / β) + (β * u + 2 * d * β) * N * δ / 2 +
        (Real.log N - Real.log (2 * δ)) := by
    field_simp; ring
  rw [e1]
  linarith

/-- **Torus lower bound in the condensed regime.** If the resolvent of the limiting symbol at
mass `u > 0` plus the mesh error leaves room, `∫ (u + g)⁻¹ + ε/u² ≤ β (1 - 2δ)`, and
`2 exp (-δ² β u N / 16) ≤ 1`, then `Z_hard > 0` and the per-site hard-sphere free energy is at
least `(log (2π/β) - ∫ log (u + g))/2` minus the mesh and shell-width errors and an `O(1/N)`
term. The zero mode carries the condensate; no saddle and no gap are assumed. -/
theorem berlinKac_torus_hard_lower_condensed (L : ℕ) (β u δ : ℝ) (hβ : 0 < β) (hu : 0 < u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)))
    (hR : (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u ^ 2 ≤
      β * (1 - 2 * δ))
    (hlarge : 2 * Real.exp (-(δ ^ 2 * (β * u) *
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition
        (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) ∧
      (Real.log (2 * π / β) - ∫ x in bkCube d, Real.log (u + bkCubeGap x)) / 2 -
          (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 - (2 * d * β + 1) * δ / 2 +
          (Real.log (δ / 4) - Real.log (2 * π / (β * u)) / 2) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≤
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  set N : ℝ := (Fintype.card (Fin d → Fin (L + 1)) : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast (show 1 ≤ 2 by norm_num).trans hN2
  set ε : ℝ := (d : ℝ) * (2 * π / (L + 1 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  set gap := berlinKacTorusGap d L
  set μ := volume.restrict (bkCube d)
  have cells := bk_uniform_cells d L
  have hmesh := bk_cube_mesh_error d L
  have hgap0 : gap (fun _ => 0) = 0 := by simp [gap, berlinKacTorusGap]
  -- resolvent of the cells
  have hsumInv : ∑ k, (u + gap k)⁻¹ = N * ∫ x, (u + gap (bkCell L x))⁻¹ ∂μ := by
    rw [cells.average (fun k => (u + gap k)⁻¹), mul_div_cancel₀ _ hNpos.ne']
  have hcellInv : ∫ x, (u + gap (bkCell L x))⁻¹ ∂μ ≤
      (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) + ε / u ^ 2 := by
    rw [← bk_cube_integral_const d (ε / u ^ 2), ← integral_add (bk_cube_integrable_inv d hu)
      (bk_integrableOn_cube continuous_const)]
    refine integral_mono_ae (cells.integrable (fun k => (u + gap k)⁻¹))
      ((bk_cube_integrable_inv d hu).add (bk_integrableOn_cube continuous_const)) ?_
    filter_upwards [hmesh] with x hx
    have ha := berlinKacTorusGap_nonneg d L (bkCell L x)
    have hb := bkCubeGap_nonneg x
    have h1 : 0 < u + gap (bkCell L x) := by linarith
    have h2 : 0 < u + bkCubeGap x := by linarith
    have hdiff : (u + gap (bkCell L x))⁻¹ - (u + bkCubeGap x)⁻¹ =
        (bkCubeGap x - gap (bkCell L x)) / ((u + gap (bkCell L x)) * (u + bkCubeGap x)) := by
      field_simp; ring
    have hden : u ^ 2 ≤ (u + gap (bkCell L x)) * (u + bkCubeGap x) := by nlinarith
    have hnum : bkCubeGap x - gap (bkCell L x) ≤ ε := by linarith [(abs_le.mp hx).1]
    have : (bkCubeGap x - gap (bkCell L x)) / ((u + gap (bkCell L x)) * (u + bkCubeGap x)) ≤
        ε / u ^ 2 := by
      rcases le_or_gt (bkCubeGap x - gap (bkCell L x)) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
      · exact div_le_div₀ hε0 hnum (by positivity) hden
    show _ ≤ _ + _
    linarith
  have hM : ∑ k, (β * u - -(β * gap k))⁻¹ - (β * u)⁻¹ ≤ N * (1 - 2 * δ) := by
    have e : ∀ k, (β * u - -(β * gap k))⁻¹ = β⁻¹ * (u + gap k)⁻¹ := fun k => by
      rw [show β * u - -(β * gap k) = β * (u + gap k) by ring, mul_inv]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, hsumInv]
    have hβu : 0 ≤ (β * u)⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcellInv hNpos.le
    have h2 : N * ((∫ x in bkCube d, (u + bkCubeGap x)⁻¹) + ε / u ^ 2) ≤ N * (β * (1 - 2 * δ)) :=
      mul_le_mul_of_nonneg_left hR hNpos.le
    have h3 : β⁻¹ * (N * (β * (1 - 2 * δ))) = N * (1 - 2 * δ) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hβ.le)
    linarith
  obtain ⟨hZ, hlow⟩ := berlinKacHard_log_ge_condensed (fun k => -(β * gap k)) (fun _ => 0)
    (2 * d * β) δ (β * u) (by simp [hgap0])
    (fun k => neg_nonpos.mpr (mul_nonneg hβ.le (berlinKacTorusGap_nonneg d L k)))
    (fun k => by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hβ.le (berlinKacTorusGap_nonneg d L k))]
      nlinarith [berlinKacTorusGap_le d L k])
    (mul_pos hβ hu) hδ0 hδ1 hN2 hM hlarge
  refine ⟨hZ, ?_⟩
  -- the Gaussian sum
  have hlogsum : ∑ k, Real.log (2 * π / (β * u - -(β * gap k))) / 2 =
      N / 2 * Real.log (2 * π / β) - (∑ k, Real.log (u + gap k)) / 2 := by
    have e : ∀ k, Real.log (2 * π / (β * u - -(β * gap k))) / 2 =
        Real.log (2 * π / β) / 2 - Real.log (u + gap k) / 2 := fun k => by
      have hk : 0 < u + gap k := add_pos_of_pos_of_nonneg hu (berlinKacTorusGap_nonneg d L k)
      rw [show β * u - -(β * gap k) = β * (u + gap k) by ring, ← div_div,
        Real.log_div (by positivity) hk.ne']
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
    ring
  have hsumLog : ∑ k, Real.log (u + gap k) = N * ∫ x, Real.log (u + gap (bkCell L x)) ∂μ := by
    rw [cells.average (fun k => Real.log (u + gap k)), mul_div_cancel₀ _ hNpos.ne']
  have htan := berlinKac_integrated_tangent (μ := μ) (fun x => u + gap (bkCell L x))
    (fun x => u + bkCubeGap x) ε
    (Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hu (berlinKacTorusGap_nonneg d L _))
    (Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hu (bkCubeGap_nonneg x))
    (by filter_upwards [hmesh] with x hx; linarith [(abs_le.mp hx).2])
    (cells.integrable (fun k => Real.log (u + gap k))) (bk_cube_integrable_log d hu)
    (bk_cube_integrable_inv d hu)
  have htan' : ∫ x, Real.log (u + gap (bkCell L x)) ∂μ ≤
      (∫ x in bkCube d, Real.log (u + bkCubeGap x)) + ε / u := by
    have := mul_le_mul_of_nonneg_left (bk_cube_integral_inv_le d hu) hε0
    rw [div_eq_mul_inv]; linarith
  have hlogc : Real.log (δ / 4) ≤ Real.log (δ * √N / 2) - Real.log 2 + Real.log N := by
    have hs : 1 ≤ √N := Real.one_le_sqrt.mpr hN1
    have h1 : Real.log (δ / 2) ≤ Real.log (δ * √N / 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log (δ / 4) = Real.log (δ / 2) - Real.log 2 := by
      rw [← Real.log_div (by positivity) (by norm_num)]; ring_nf
    have h3 : 0 ≤ Real.log N := Real.log_nonneg hN1
    linarith
  rw [hlogsum, hsumLog] at hlow
  rw [le_div_iff₀ hNpos]
  have e2 : ((Real.log (2 * π / β) - ∫ x in bkCube d, Real.log (u + bkCubeGap x)) / 2 -
        ε / u / 2 - (2 * d * β + 1) * δ / 2 +
        (Real.log (δ / 4) - Real.log (2 * π / (β * u)) / 2) / N) * N =
      N / 2 * Real.log (2 * π / β) -
        N * ((∫ x in bkCube d, Real.log (u + bkCubeGap x)) + ε / u) / 2 -
        (2 * d * β + 1) * N * δ / 2 + (Real.log (δ / 4) - Real.log (2 * π / (β * u)) / 2) := by
    field_simp; ring
  rw [e2]
  have h5 := mul_le_mul_of_nonneg_left htan' hNpos.le
  nlinarith

end TorusCondensed

section CondensedLimit

variable (d : ℕ)

/-- For `d ≥ 3` and `u > 0`: `∫ log g ≤ ∫ log (u + g) ≤ ∫ log g + u β_c`. -/
private lemma bk_log_shift_bounds (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) :
    ∫ x in bkCube d, Real.log (bkCubeGap x) ≤ ∫ x in bkCube d, Real.log (u + bkCubeGap x) ∧
      ∫ x in bkCube d, Real.log (u + bkCubeGap x) ≤
        (∫ x in bkCube d, Real.log (bkCubeGap x)) + u * (berlinKacCriticalBeta d).toReal := by
  have hpos := berlinKac_cube_gap_pos_ae d hd
  constructor
  · refine integral_mono_ae (berlinKac_cube_integrable_log_gap d hd)
      (bk_cube_integrable_log d hu) ?_
    filter_upwards [hpos] with x hx
    exact Real.log_le_log hx (by linarith)
  · have ht := berlinKac_integrated_tangent (μ := volume.restrict (bkCube d))
      (fun x => u + bkCubeGap x) (fun x => bkCubeGap x) u
      (Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hu (bkCubeGap_nonneg x)) hpos
      (Eventually.of_forall fun x => by simp) (bk_cube_integrable_log d hu)
      (berlinKac_cube_integrable_log_gap d hd) (berlinKac_cube_integrable_inv_gap d hd)
    rw [berlinKac_cube_integral_inv_gap d hd] at ht
    linarith

/-- For `d ≥ 3` and `u > 0`: `∫ (u + g)⁻¹ < β_c`. -/
private lemma bk_cube_resolvent_lt_criticalBeta (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) :
    ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ < (berlinKacCriticalBeta d).toReal := by
  have hlt := berlinKac_cube_resolvent_strictAntiOn d
    (show u / 2 ∈ Ioi (0 : ℝ) from half_pos hu) (show u ∈ Ioi (0 : ℝ) from hu)
    (half_lt_self hu)
  refine hlt.trans_le ?_
  rw [← berlinKac_cube_integral_inv_gap d hd]
  refine integral_mono_ae (bk_cube_integrable_inv d (half_pos hu))
    (berlinKac_cube_integrable_inv_gap d hd) ?_
  filter_upwards [berlinKac_cube_gap_pos_ae d hd] with x hx
  exact inv_anti₀ hx (by linarith)

private lemma bk_torus_limits (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ => (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop atTop ∧
      Tendsto (fun L : ℕ => (d : ℝ) * (2 * π / (L + 1 : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ => Real.log (Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 0) := by
  have hNval : ∀ L : ℕ, (Fintype.card (Fin d → Fin (L + 1)) : ℝ) = ((L : ℝ) + 1) ^ d := by
    intro L; rw [bk_card_torus]; push_cast; ring
  have hLinf : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hNge : ∀ L : ℕ, (L : ℝ) + 1 ≤ (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
    intro L; rw [hNval]
    exact le_self_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) (by omega)
  have hNinf : Tendsto (fun L : ℕ => (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop atTop :=
    tendsto_atTop_mono hNge hLinf
  refine ⟨hNinf, ?_, ?_⟩
  · simpa only [mul_one_div, mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * Real.pi)).const_mul (d : ℝ)
  · have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hNinf
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using this

/-- **Eventual lower bound in the condensed phase.** For `d ≥ 3`, `β ≥ β_c` and `η > 0`,
eventually `Z_hard,L > 0` and the per-site hard-sphere free energy exceeds
`-∫ log g / 2 + log (2π/β)/2 - η`. -/
theorem berlinKac_torus_condensed_lower_eventually (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop,
      0 < berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) ∧
        (-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2 - η <
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  have hBc : 0 < (berlinKacCriticalBeta d).toReal := berlinKacCriticalBeta_toReal_pos d hd
  have hβ : 0 < β := hBc.trans_le hβc
  set Bc := (berlinKacCriticalBeta d).toReal
  set I0 := ∫ x in bkCube d, Real.log (bkCubeGap x)
  set u : ℝ := η / (5 * (Bc + 1)) with hudef
  have hu : 0 < u := by positivity
  have huBc : u * Bc ≤ η / 5 := by
    rw [hudef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hRu := bk_cube_resolvent_lt_criticalBeta d hd hu
  set r := β - ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ with hrdef
  have hr : 0 < r := by linarith
  set δ : ℝ := min (1 / 4) (min (r / (4 * β)) (η / (5 * (2 * d * β + 1)))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδr : 2 * β * δ ≤ r / 2 := by
    have : δ ≤ r / (4 * β) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hδη : (2 * d * β + 1) * δ / 2 ≤ η / 10 := by
    have : δ ≤ η / (5 * (2 * d * β + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨hNinf, hε, -⟩ := bk_torus_limits d (by omega)
  set K : ℝ := Real.log (δ / 4) - Real.log (2 * π / (β * u)) / 2
  have hK : Tendsto (fun L : ℕ => K / (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNinf
  have ev1 := (tendsto_order.1 hε).2 (u ^ 2 * (r / 2)) (by positivity)
  have ev2 := (tendsto_order.1 hε).2 (u * (2 * (η / 5))) (by positivity)
  have ev3 := hNinf.eventually_ge_atTop 2
  have ev4 := hNinf.eventually_ge_atTop (16 * Real.log 2 / (δ ^ 2 * (β * u)))
  have ev5 := (tendsto_order.1 hK).1 (-(η / 5)) (by linarith)
  filter_upwards [ev1, ev2, ev3, ev4, ev5] with L h1 h2 h3 h4 h5
  have hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)) := by exact_mod_cast h3
  have hR : (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u ^ 2 ≤
      β * (1 - 2 * δ) := by
    have : (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u ^ 2 ≤ r / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hlarge : 2 * Real.exp (-(δ ^ 2 * (β * u) *
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16)) ≤ 1 := by
    have hpos : 0 < δ ^ 2 * (β * u) := by positivity
    rw [div_le_iff₀ hpos] at h4
    have : Real.log 2 ≤ δ ^ 2 * (β * u) * (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16 := by
      linarith
    calc 2 * Real.exp (-(δ ^ 2 * (β * u) * (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16))
        ≤ 2 * Real.exp (-Real.log 2) := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  obtain ⟨hZ, hlow⟩ := berlinKac_torus_hard_lower_condensed d L β u δ hβ hu hδ0 hδ1 hN2 hR
    hlarge
  refine ⟨hZ, lt_of_lt_of_le ?_ hlow⟩
  have hε2 : (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 ≤ η / 5 := by
    rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have hlog := (bk_log_shift_bounds d hd hu).2
  have h5' : -(η / 5) < K / (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := h5
  nlinarith

/-- **Eventual upper bound in the condensed phase.** -/
theorem berlinKac_torus_condensed_upper_eventually (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) <
        (-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2 + η := by
  have hBc : 0 < (berlinKacCriticalBeta d).toReal := berlinKacCriticalBeta_toReal_pos d hd
  have hβ : 0 < β := hBc.trans_le hβc
  set u : ℝ := η / (5 * β) with hudef
  have hu : 0 < u := by positivity
  have hβu : β * u = η / 5 := by rw [hudef]; field_simp
  set Q : ℝ := β * u + 2 * d * β
  have hQ : 0 ≤ Q := by positivity
  set δ : ℝ := min (1 / 2) (η / (5 * Q + 5)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδη : Q * δ / 2 ≤ η / 10 := by
    have : δ ≤ η / (5 * Q + 5) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨hNinf, hε, hlogN⟩ := bk_torus_limits d (by omega)
  have hC : Tendsto (fun L : ℕ => (Real.log (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      Real.log (2 * δ)) / (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 0) := by
    have := hlogN.sub (tendsto_const_nhds (x := Real.log (2 * δ)) |>.div_atTop hNinf)
    simpa only [sub_div, sub_zero] using this
  have ev1 := (tendsto_order.1 hε).2 (u * (2 * (η / 5))) (by positivity)
  have ev2 := (tendsto_order.1 hC).2 (η / 5) (by positivity)
  have ev3 := hNinf.eventually_ge_atTop 2
  have ev4 := berlinKac_torus_condensed_lower_eventually d hd β hβc 1 one_pos
  filter_upwards [ev1, ev2, ev3, ev4] with L h1 h2 h3 h4
  have hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)) := by exact_mod_cast h3
  have hup := berlinKac_torus_hard_upper d L β u δ hβ hu hδ0 hδ1 hN2 h4.1
  refine lt_of_le_of_lt hup ?_
  have hε2 : (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 ≤ η / 5 := by
    rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have hF : berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u ≤
      η / 5 - ∫ x in bkCube d, Real.log (bkCubeGap x) := by
    have := (bk_log_shift_bounds d hd hu).1
    simp only [berlinKacLimitAction]; linarith
  have hQ' : (β * u + 2 * d * β) * δ / 2 ≤ η / 10 := hδη
  linarith

/-- **CP-19, condensed phase.** For `d ≥ 3` and `β ≥ β_c = ∫ g⁻¹`, the per-site hard-sphere
log-partition function on the periodic hypercube converges to `-∫ log g / 2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_limit_condensed (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 ((-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [berlinKac_torus_condensed_lower_eventually d hd β hβc _ (sub_pos.mpr ha)]
      with L h
    linarith [h.2]
  · filter_upwards [berlinKac_torus_condensed_upper_eventually d hd β hβc _ (sub_pos.mpr ha)]
      with L h
    linarith

/-- **CP-19, both phases (`d ≥ 3`).** For every `β > 0` the per-site hard-sphere
log-partition function on the periodic hypercube converges to `ψ_d(β)/2 + log (2π/β)/2`,
with `ψ_d(β) = inf_{u ≥ 0} (β u - ∫ log (u + g))` the Berlin–Kac variational free energy. -/
theorem berlinKac_torus_freeEnergy_limit_all (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  rcases lt_or_ge β (berlinKacCriticalBeta d).toReal with h | h
  · exact berlinKac_torus_freeEnergy_limit_variational d hd β hβ h
  · rw [berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le d hd h]
    exact berlinKac_torus_freeEnergy_limit_condensed d hd β h

/-- **CP-19, non-analyticity of the physical free energy (`d ≥ 3`).** If `F β` is the
thermodynamic limit of the per-site hard-sphere log-partition function for every `β > 0`,
then the free energy per site `-F(β)/β` has no analytic germ at `β_c`. -/
theorem berlinKac_physicalFreeEnergy_not_analyticAt (hd : 3 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal] fun β => -F β / β := by
  rintro ⟨f, hf, hfeq⟩
  refine berlinKac_freeEnergyDensity_not_analyticAt d hd ⟨f, hf, ?_⟩
  have hpos : ∀ᶠ β in 𝓝 (berlinKacCriticalBeta d).toReal, 0 < β :=
    Ioi_mem_nhds (berlinKacCriticalBeta_toReal_pos d hd)
  filter_upwards [hfeq, hpos] with β h1 h2
  rw [h1, tendsto_nhds_unique (hF β h2) (berlinKac_torus_freeEnergy_limit_all d hd β h2)]

end CondensedLimit

section RealSpace

open scoped Matrix

variable {d L : ℕ}

/-- The residue map `Fin (L+1) → ZMod (L+1)`. -/
private def bkZ (m : Fin (L + 1)) : ZMod (L + 1) := (m.val : ZMod (L + 1))

private lemma bkZ_add (a b : Fin (L + 1)) : bkZ (a + b) = bkZ a + bkZ b := by
  unfold bkZ; rw [Fin.val_add, ZMod.natCast_mod]; push_cast; rfl

private lemma bkZ_sub (a b : Fin (L + 1)) : bkZ (a - b) = bkZ a - bkZ b := by
  have := bkZ_add (a - b) b; rw [sub_add_cancel] at this; rw [this]; ring

private lemma bkZ_one : bkZ (1 : Fin (L + 1)) = 1 := by
  unfold bkZ; rw [Fin.val_one', ZMod.natCast_mod]; simp

private lemma bkZ_zero : bkZ (0 : Fin (L + 1)) = 0 := by simp [bkZ]

private lemma bkZ_injective : Function.Injective (bkZ (L := L)) := by
  intro a b h
  have h' := congrArg ZMod.val h
  simp only [bkZ, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
  exact Fin.ext h'

private lemma bkZ_bijective : Function.Bijective (bkZ (L := L)) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨bkZ_injective, by simp⟩

private lemma bkZ_single (x : Fin d → Fin (L + 1)) (j i : Fin d) :
    bkZ ((x + Pi.single j 1 : Fin d → Fin (L + 1)) i) = bkZ (x i) + if i = j then 1 else 0 := by
  rw [Pi.add_apply, bkZ_add]
  by_cases h : i = j
  · subst h; simp [bkZ_one]
  · simp [h, bkZ_zero]

private lemma bkZ_single_sub (x : Fin d → Fin (L + 1)) (j i : Fin d) :
    bkZ ((x - Pi.single j 1 : Fin d → Fin (L + 1)) i) = bkZ (x i) - if i = j then 1 else 0 := by
  rw [Pi.sub_apply, bkZ_sub]
  by_cases h : i = j
  · subst h; simp [bkZ_one]
  · simp [h, bkZ_zero]

/-- The Fourier character `χₖ(x) = exp (2πi k·x/(L+1))`. -/
private noncomputable def bkChi (k x : Fin d → Fin (L + 1)) : ℂ :=
  ZMod.stdAddChar (N := L + 1) (∑ i, bkZ (k i) * bkZ (x i))

private lemma bkChi_shift_add (k x : Fin d → Fin (L + 1)) (j : Fin d) :
    bkChi k (x + Pi.single j 1) = bkChi k x * ZMod.stdAddChar (N := L + 1) (bkZ (k j)) := by
  unfold bkChi
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp_rw [bkZ_single, mul_add, Finset.sum_add_distrib]
  simp

private lemma bkChi_shift_sub (k x : Fin d → Fin (L + 1)) (j : Fin d) :
    bkChi k (x - Pi.single j 1) = bkChi k x * ZMod.stdAddChar (N := L + 1) (-bkZ (k j)) := by
  unfold bkChi
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp_rw [bkZ_single_sub, mul_sub, Finset.sum_sub_distrib]
  simp [sub_eq_add_neg]

private lemma bk_stdAddChar_cos (m : Fin (L + 1)) :
    ZMod.stdAddChar (N := L + 1) (bkZ m) + ZMod.stdAddChar (N := L + 1) (-bkZ m) =
      ((2 * Real.cos (2 * π * m.val / (L + 1 : ℝ)) : ℝ) : ℂ) := by
  have h1 : bkZ m = ((m.val : ℤ) : ZMod (L + 1)) := by simp [bkZ]
  rw [h1, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  set θ : ℂ := ((2 * π * m.val / (L + 1 : ℝ) : ℝ) : ℂ) with hθ
  have e1 : 2 * (π : ℂ) * Complex.I * (((m.val : ℤ)) : ℂ) / ((L + 1 : ℕ) : ℂ) =
      θ * Complex.I := by rw [hθ]; push_cast; ring
  have e2 : 2 * (π : ℂ) * Complex.I * ((Int.cast (-(m.val : ℤ)) : ℂ)) / ((L + 1 : ℕ) : ℂ) =
      -θ * Complex.I := by rw [hθ]; push_cast; ring
  rw [e1, e2, ← Complex.two_cos, hθ]
  push_cast; rfl

/-- Fourier eigenvalue of `K` at the mode `k`: `2 ∑ⱼ cos (2π kⱼ/(L+1)) = 2 (d - g_L(k))`. -/
private noncomputable def bkNNEig (d L : ℕ) (k : Fin d → Fin (L + 1)) : ℝ :=
  ∑ j, 2 * Real.cos (2 * π * (k j).val / (L + 1 : ℝ))

private lemma bkNNEig_eq (k : Fin d → Fin (L + 1)) :
    bkNNEig d L k = 2 * d - 2 * berlinKacTorusGap d L k := by
  simp only [bkNNEig, berlinKacTorusGap, Finset.mul_sum, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The nearest-neighbour matrix over any commutative ring. -/
private def bkNNMat (R : Type*) [CommRing R] (d L : ℕ) :
    Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) R :=
  fun x y => ∑ j : Fin d, ((if y = x + Pi.single j 1 then (1 : R) else 0) +
    (if y = x - Pi.single j 1 then 1 else 0))

private lemma bk_nn_mulVec {R : Type*} [CommRing R] (v : (Fin d → Fin (L + 1)) → R)
    (x : Fin d → Fin (L + 1)) :
    (bkNNMat R d L *ᵥ v) x = ∑ j, (v (x + Pi.single j 1) + v (x - Pi.single j 1)) := by
  simp only [Matrix.mulVec, dotProduct, bkNNMat, Finset.sum_mul, add_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]
  simp

private lemma bkNN_mulVec_apply (v : (Fin d → Fin (L + 1)) → ℂ) (x : Fin d → Fin (L + 1)) :
    ((berlinKacTorusNN d L).map (Complex.ofRealHom) *ᵥ v) x =
      ∑ j, (v (x + Pi.single j 1) + v (x - Pi.single j 1)) := by
  have hmap : (berlinKacTorusNN d L).map Complex.ofRealHom = bkNNMat ℂ d L := by
    ext a b
    simp only [Matrix.map_apply, berlinKacTorusNN, bkNNMat, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Complex.ofReal_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hmap, bk_nn_mulVec]

private noncomputable def bkF (d L : ℕ) :
    Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℂ :=
  fun x k => bkChi k x

private noncomputable def bkG (d L : ℕ) :
    Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℂ :=
  fun k y => ZMod.stdAddChar (N := L + 1) (-∑ i, bkZ (k i) * bkZ (y i))

private lemma bkNN_mul_F :
    (berlinKacTorusNN d L).map (Complex.ofRealHom) * bkF d L =
      bkF d L * (Matrix.diagonal (bkNNEig d L)).map (Complex.ofRealHom) := by
  ext x k
  change ((berlinKacTorusNN d L).map Complex.ofRealHom *ᵥ fun y => bkChi k y) x = _
  rw [bkNN_mulVec_apply, Matrix.diagonal_map (by simp), Matrix.mul_diagonal]
  simp only [bkF]
  simp_rw [bkChi_shift_add, bkChi_shift_sub, ← mul_add, ← Finset.mul_sum]
  congr 1
  simp only [bkNNEig, Complex.ofRealHom_eq_coe]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have := bk_stdAddChar_cos (k j)
  push_cast at this
  exact this

private lemma bk_char_map_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod (L + 1)) :
    ZMod.stdAddChar (N := L + 1) (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (N := L + 1) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma bk_char_sum_ZMod (c : ZMod (L + 1)) :
    ∑ m : Fin (L + 1), ZMod.stdAddChar (N := L + 1) (bkZ m * c) =
      if c = 0 then ((L + 1 : ℕ) : ℂ) else 0 := by
  rw [Fintype.sum_bijective bkZ bkZ_bijective _
    (fun a => (ZMod.stdAddChar (N := L + 1)).mulShift c a) (fun m => by
      rw [AddChar.mulShift_apply, mul_comm])]
  classical
  rw [AddChar.sum_eq_ite]
  by_cases hc : c = 0
  · subst hc
    have h0 : (ZMod.stdAddChar (N := L + 1)).mulShift 0 = 0 := by
      ext a; simp
    simp [h0, ZMod.card]
  · have hne : (ZMod.stdAddChar (N := L + 1)).mulShift c ≠ 0 := by
      intro h0
      have := DFunLike.congr_fun h0 1
      rw [AddChar.mulShift_apply, mul_one, AddChar.zero_apply,
        ← (ZMod.stdAddChar (N := L + 1)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff] at this
      exact hc this
    simp [hc, hne]

private lemma bkF_mul_G :
    bkF d L * bkG d L =
      ((Fintype.card (Fin d → Fin (L + 1)) : ℂ)) • (1 : Matrix _ _ ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, bkF, bkG, bkChi, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← mul_sub,
    bk_char_map_sum]
  rw [← Fintype.prod_sum (fun i m => ZMod.stdAddChar (N := L + 1)
    (bkZ m * (bkZ (x i) - bkZ (y i))))]
  simp_rw [bk_char_sum_ZMod, sub_eq_zero, bkZ_injective.eq_iff]
  by_cases hxy : x = y
  · subst hxy; simp [Fintype.card_pi]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma bkF_det_ne_zero : (bkF d L).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (bkF_mul_G (d := d) (L := L))
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) this.symm

private lemma bkNN_charpoly (β : ℝ) :
    (β • berlinKacTorusNN d L).charpoly =
      (Matrix.diagonal (fun k => β * bkNNEig d L k)).charpoly := by
  have hmul : (β • berlinKacTorusNN d L).map Complex.ofRealHom * bkF d L =
      bkF d L * (Matrix.diagonal (fun k => β * bkNNEig d L k)).map Complex.ofRealHom := by
    have e1 : (β • berlinKacTorusNN d L).map Complex.ofRealHom =
        (β : ℂ) • (berlinKacTorusNN d L).map Complex.ofRealHom := by
      ext a b; simp
    have e2 : (Matrix.diagonal (fun k => β * bkNNEig d L k)).map Complex.ofRealHom =
        (β : ℂ) • (Matrix.diagonal (bkNNEig d L)).map Complex.ofRealHom := by
      ext a b; by_cases h : a = b <;> simp [h]
    rw [e1, e2, Matrix.smul_mul, Matrix.mul_smul, bkNN_mul_F]
  have h := Matrix.C_det_mul_charpoly_of_mul_eq_mul hmul
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at h
  have hC : Polynomial.C (bkF d L).det ≠ 0 := Polynomial.C_ne_zero.2 bkF_det_ne_zero
  exact Polynomial.map_injective _ Complex.ofReal_injective (mul_left_cancel₀ hC h)

lemma berlinKacTorusNN_isHermitian : (berlinKacTorusNN d L).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [berlinKacTorusNN, star_trivial]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (x = y + Pi.single j 1) ↔ (y = x - Pi.single j 1) := by
    constructor <;> intro h <;> subst h <;> simp
  have h2 : (x = y - Pi.single j 1) ↔ (y = x + Pi.single j 1) := by
    constructor <;> intro h <;> subst h <;> simp
  simp only [h1, h2]; ring

private lemma bk_quad_nn (ω : (Fin d → Fin (L + 1)) → ℝ) :
    ω ⬝ᵥ (berlinKacTorusNN d L *ᵥ ω) = 2 * ∑ x, ∑ j, ω x * ω (x + Pi.single j 1) := by
  have hmv : ∀ x, (berlinKacTorusNN d L *ᵥ ω) x =
      ∑ j, (ω (x + Pi.single j 1) + ω (x - Pi.single j 1)) := fun x => bk_nn_mulVec (R := ℝ) ω x
  have hS : ∑ x, ∑ j, ω x * ω (x - Pi.single j 1) =
      ∑ x, ∑ j, ω x * ω (x + Pi.single j 1) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight (Pi.single j 1 : Fin d → Fin (L + 1))) _ _
      (fun x => by simp [mul_comm])
  have hL : ω ⬝ᵥ (berlinKacTorusNN d L *ᵥ ω) = (∑ x, ∑ j, ω x * ω (x + Pi.single j 1)) +
      ∑ x, ∑ j, ω x * ω (x - Pi.single j 1) := by
    simp only [dotProduct, hmv, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [hL, hS]; ring

private lemma bk_unit_sum_sq {ι' : Type*} [Fintype ι'] (ω : sphere (0 : EuclideanSpace ℝ ι') 1) :
    ∑ i, (ω : EuclideanSpace ℝ ι') i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (ω : EuclideanSpace ℝ ι')
  rw [norm_eq_of_mem_sphere ω, one_pow] at h
  exact h.symm

private lemma bkHard_shift {ι' : Type*} [Fintype ι'] (lam : ι' → ℝ) (c : ℝ) :
    berlinKacHardPartition (fun i => c + lam i) =
      Real.exp ((Fintype.card ι' : ℝ) / 2 * c) * berlinKacHardPartition lam := by
  unfold berlinKacHardPartition
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [berlinKacQuad, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    bk_unit_sum_sq ω, mul_one, mul_add, Real.exp_add]

/-- **CP-19, real-space nearest-neighbour form on the torus.** On the periodic torus
`(ℤ/(L+1))^d` with `N = (L+1)^d` sites, the hard spherical-constraint integral with the
nearest-neighbour coupling `N β ∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}` (that is `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` with
`s = √N ω` on `∑ sₓ² = N`) equals `exp (N β d)` times the Fourier-diagonal integral with
couplings `-2β g_L(k)`. -/
theorem berlinKac_torus_nn_partition_eq (d L : ℕ) (β : ℝ) :
    berlinKacTorusNNPartition d L β =
      Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β * d) *
        berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(2 * β * berlinKacTorusGap d L k)) := by
  have hA : (β • berlinKacTorusNN d L).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, berlinKacTorusNN_isHermitian.eq, star_trivial]
  have hD : (Matrix.diagonal (fun k => β * bkNNEig d L k)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext k; simp
  unfold berlinKacTorusNNPartition
  have hcp := bkNN_charpoly (d := d) (L := L) β
  have hev := (hA.eigenvalues_eq_eigenvalues_iff hD).2 hcp
  have hAint := berlinKacHard_matrix_eq _ hA
  have hDint := berlinKacHard_matrix_eq _ hD
  rw [← hev, ← hAint] at hDint
  have hDq : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
      WithLp.ofLp (ω : EuclideanSpace ℝ _) ⬝ᵥ
        (Matrix.diagonal (fun k => β * bkNNEig d L k) *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ _)) =
      berlinKacQuad (fun k => β * bkNNEig d L k) ω := by
    intro ω
    simp [dotProduct, Matrix.mulVec_diagonal, berlinKacQuad, sq, mul_left_comm]
  calc _ = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
          Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 * (WithLp.ofLp (ω : EuclideanSpace ℝ _) ⬝ᵥ
            ((β • berlinKacTorusNN d L) *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ _))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        rw [Matrix.smul_mulVec, dotProduct_smul, bk_quad_nn, smul_eq_mul]
        congr 1; ring
    _ = berlinKacHardPartition (fun k => β * bkNNEig d L k) := by
        rw [← hDint]
        unfold berlinKacHardPartition
        exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [hDq])
    _ = berlinKacHardPartition (fun k : Fin d → Fin (L + 1) =>
          2 * β * d + -(2 * β * berlinKacTorusGap d L k)) := by
        congr 1; funext k; rw [bkNNEig_eq]; ring
    _ = _ := by rw [bkHard_shift]; congr 2; ring

private lemma bkHard_pos {ι' : Type*} [Fintype ι'] [Nonempty ι'] (lam : ι' → ℝ) :
    0 < berlinKacHardPartition lam := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι'›
  have : Nontrivial (EuclideanSpace ℝ ι') := by
    refine nontrivial_of_ne (EuclideanSpace.single i (1 : ℝ)) 0 fun h => ?_
    have := congrArg (fun v : EuclideanSpace ℝ ι' => v i) h
    simp at this
  have : NeZero ((volume : Measure (EuclideanSpace ℝ ι')).toSphere) :=
    ⟨Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ ι')))⟩
  unfold berlinKacHardPartition
  refine integral_exp_pos ?_
  exact (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_berlinKacQuad lam).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **CP-19, real-space free energy (`d ≥ 3`).** For the real-space nearest-neighbour model on
the torus, the per-site log-partition function (with the surface-measure normalization
`(N/2) log N`) converges for every `β > 0` to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`; the
coupling `β ∑_{⟨xy⟩} sₓ s_y` corresponds to the Fourier couplings `-2β g_L(k)`. -/
theorem berlinKac_torus_nn_freeEnergy_limit (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  have h := (berlinKac_torus_freeEnergy_limit_all d hd (2 * β) (by positivity)).const_add (β * d)
  refine h.congr' (Eventually.of_forall fun L => ?_)
  have hN : (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only
  rw [berlinKac_torus_nn_partition_eq, Real.log_mul (Real.exp_pos _).ne' (bkHard_pos _).ne',
    Real.log_exp]
  field_simp
  ring

end RealSpace


section LowDimAnalytic

variable (d : ℕ)

private lemma bk_cube_integrable_complex {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (bkCube d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ => Ico_subset_Icc_self)

private lemma bk_re_pos_of_closedBall {z₀ z : ℂ} (hz : z ∈ closedBall z₀ (z₀.re / 2)) :
    z₀.re / 2 ≤ z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (abs_le.1 ((Complex.abs_re_le_norm (z - z₀)).trans hz)).1
  rw [Complex.sub_re] at h
  linarith

/-- Differentiation under the integral sign for `z ↦ ∫_{cube} φ (z + g)` on `Re z > 0`. -/
private lemma bk_cube_hasDerivAt {φ φ' : ℂ → ℂ}
    (hφ : ∀ w : ℂ, 0 < w.re → HasDerivAt φ (φ' w) w) (hφ' : ContinuousOn φ' {w | 0 < w.re})
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (fun z => ∫ x in bkCube d, φ (z + bkCubeGap x))
      (∫ x in bkCube d, φ' (z₀ + bkCubeGap x)) z₀ := by
  set ε := z₀.re / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hφc : ContinuousOn φ {w | 0 < w.re} := fun w hw =>
    (hφ w hw).continuousAt.continuousWithinAt
  have hre : ∀ z ∈ closedBall z₀ ε, ∀ x : Fin d → ℝ, 0 < (z + (bkCubeGap x : ℂ)).re := by
    intro z hz x
    have := bk_re_pos_of_closedBall hz
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [bkCubeGap_nonneg x]
  set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) '' (closedBall z₀ ε ×ˢ Icc (0 : ℝ) (2 * (d : ℝ)))
  have hK : IsCompact K :=
    (isCompact_closedBall z₀ ε |>.prod isCompact_Icc).image
      (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))
  have hKsub : K ⊆ {w | 0 < w.re} := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have := bk_re_pos_of_closedBall hz
    simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
    linarith [ht.1]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hφ'.mono hKsub)
  have hmemK : ∀ z ∈ closedBall z₀ ε, ∀ x : Fin d → ℝ, z + (bkCubeGap x : ℂ) ∈ K :=
    fun z hz x => ⟨(z, bkCubeGap x), ⟨hz, bkCubeGap_nonneg x, bkCubeGap_le x⟩, rfl⟩
  have hcont : ∀ {ψ : ℂ → ℂ}, ContinuousOn ψ {w | 0 < w.re} → ∀ z ∈ closedBall z₀ ε,
      Continuous fun x : Fin d → ℝ => ψ (z + bkCubeGap x) := by
    intro ψ hψ z hz
    exact hψ.comp_continuous (continuous_const.add
      (Complex.continuous_ofReal.comp (continuous_bkCubeGap d))) (hre z hz)
  have hz₀mem : z₀ ∈ closedBall z₀ ε := mem_closedBall_self hεpos.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (bkCube d)) (F := fun z x => φ (z + bkCubeGap x))
    (F' := fun z x => φ' (z + bkCubeGap x)) (bound := fun _ => C)
    (ball_mem_nhds z₀ hεpos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact eventually_of_mem (ball_mem_nhds z₀ hεpos) fun z hz =>
      (hcont hφc z (ball_subset_closedBall hz)).aestronglyMeasurable
  · exact bk_cube_integrable_complex d (hcont hφc z₀ hz₀mem)
  · exact (hcont hφ' z₀ hz₀mem).aestronglyMeasurable
  · exact Eventually.of_forall fun x z hz => hC _ (hmemK z (ball_subset_closedBall hz) x)
  · exact bk_integrableOn_cube continuous_const
  · exact Eventually.of_forall fun x z hz =>
      (hφ _ (hre z (ball_subset_closedBall hz) x)).comp_add_const z _

private lemma bk_cube_analyticAt_complex {φ φ' : ℂ → ℂ}
    (hφ : ∀ w : ℂ, 0 < w.re → HasDerivAt φ (φ' w) w) (hφ' : ContinuousOn φ' {w | 0 < w.re})
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    AnalyticAt ℂ (fun z => ∫ x in bkCube d, φ (z + bkCubeGap x)) z₀ :=
  DifferentiableOn.analyticAt (s := {w | 0 < w.re})
    (fun _ hz => (bk_cube_hasDerivAt d hφ hφ' hz).differentiableAt.differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀)

private lemma bk_cube_complex_eq_real {φ : ℂ → ℂ} {ρ : ℝ → ℝ}
    (hρ : ∀ t : ℝ, 0 < t → φ (t : ℂ) = (ρ t : ℂ)) {u : ℝ} (hu : 0 < u) :
    (∫ x in bkCube d, φ ((u : ℂ) + bkCubeGap x)) = ((∫ x in bkCube d, ρ (u + bkCubeGap x) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← hρ _ (by linarith [bkCubeGap_nonneg x]), Complex.ofReal_add]

/-- Real analyticity and the derivative of `u ↦ ∫_{cube} ρ (u + g)` on `u > 0`, for `ρ` the
restriction of a function holomorphic on `Re w > 0`. -/
private lemma bk_cube_real_analytic {φ φ' : ℂ → ℂ} {ρ ρ' : ℝ → ℝ}
    (hφ : ∀ w : ℂ, 0 < w.re → HasDerivAt φ (φ' w) w) (hφ' : ContinuousOn φ' {w | 0 < w.re})
    (hρ : ∀ t : ℝ, 0 < t → φ (t : ℂ) = (ρ t : ℂ)) (hρ' : ∀ t : ℝ, 0 < t → φ' (t : ℂ) = (ρ' t : ℂ))
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    AnalyticAt ℝ (fun u => ∫ x in bkCube d, ρ (u + bkCubeGap x)) u₀ ∧
      HasDerivAt (fun u => ∫ x in bkCube d, ρ (u + bkCubeGap x))
        (∫ x in bkCube d, ρ' (u₀ + bkCubeGap x)) u₀ := by
  have hz₀ : 0 < (u₀ : ℂ).re := by simpa using hu₀
  have heq : (fun u : ℝ => (∫ x in bkCube d, φ ((u : ℂ) + bkCubeGap x)).re) =ᶠ[𝓝 u₀]
      fun u => ∫ x in bkCube d, ρ (u + bkCubeGap x) := by
    filter_upwards [Ioi_mem_nhds hu₀] with u hu
    rw [bk_cube_complex_eq_real d hρ hu, Complex.ofReal_re]
  constructor
  · have hc := (bk_cube_analyticAt_complex d hφ hφ' hz₀).restrictScalars (𝕜 := ℝ)
    have h1 : AnalyticAt ℝ (fun u : ℝ => (u : ℂ)) u₀ := Complex.ofRealCLM.analyticAt u₀
    have h2 : AnalyticAt ℝ (fun u : ℝ => (∫ x in bkCube d, φ ((u : ℂ) + bkCubeGap x))) u₀ :=
      hc.comp h1
    exact ((Complex.reCLM.analyticAt _).comp h2).congr heq
  · have h := (bk_cube_hasDerivAt d hφ hφ' hz₀).real_of_complex
    rw [bk_cube_complex_eq_real d hρ' hu₀, Complex.ofReal_re] at h
    exact h.congr_of_eventuallyEq heq.symm

private lemma bk_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := by
  rintro rfl; simp at hw

private lemma bk_resolvent_real :
    ∀ {u₀ : ℝ}, 0 < u₀ →
      AnalyticAt ℝ (fun u => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹) u₀ ∧
      HasDerivAt (fun u => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹)
        (∫ x in bkCube d, -((u₀ + bkCubeGap x) ^ 2)⁻¹) u₀ := fun hu₀ =>
  bk_cube_real_analytic d (φ := fun w => w⁻¹) (φ' := fun w => -(w ^ 2)⁻¹)
    (ρ := fun t => t⁻¹) (ρ' := fun t => -(t ^ 2)⁻¹)
    (fun w hw => hasDerivAt_inv (bk_ne_zero_of_re_pos hw))
    ((continuousOn_id.pow 2).inv₀ (fun w hw => pow_ne_zero _ (bk_ne_zero_of_re_pos hw))).neg
    (fun t _ => by push_cast; rfl) (fun t _ => by push_cast; rfl) hu₀

private lemma bk_logIntegral_real :
    ∀ {u₀ : ℝ}, 0 < u₀ →
      AnalyticAt ℝ (fun u => ∫ x in bkCube d, Real.log (u + bkCubeGap x)) u₀ := fun hu₀ =>
  (bk_cube_real_analytic d (φ := Complex.log) (φ' := fun w => w⁻¹)
    (ρ := Real.log) (ρ' := fun t => t⁻¹)
    (fun w hw => Complex.hasDerivAt_log (Or.inl hw))
    (continuousOn_inv₀.mono fun w hw => bk_ne_zero_of_re_pos hw)
    (fun t ht => (Complex.ofReal_log ht.le).symm) (fun t _ => by push_cast; rfl) hu₀).1

/-- **CP-19, analyticity for `d ≤ 2`.** In dimensions `d = 1, 2` let `F β` be the thermodynamic
limit of the per-site hard-sphere log-partition function on the torus for every `β > 0` (it
exists by CP-58/CP-59.8). Then `F` and the physical free energy per site `-F β / β` are
real-analytic at every `β > 0`: no phase transition at any positive temperature. -/
theorem berlinKac_freeEnergy_analyticAt_lowDim (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (F : ℝ → ℝ)
    (hF : ∀ β, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β)))
    {β : ℝ} (hβ : 0 < β) :
    AnalyticAt ℝ F β ∧ AnalyticAt ℝ (fun b => -F b / b) β := by
  set R : ℝ → ℝ := fun u => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ with hR
  set Λ : ℝ → ℝ := fun u => ∫ x in bkCube d, Real.log (u + bkCubeGap x) with hΛ
  obtain ⟨u₀, hu₀, hRu₀⟩ := berlinKac_cube_mass_exists_lowDim d hd2 hβ
  have hRpos : ∀ u, 0 < u → 0 < R u := fun u hu =>
    lt_of_lt_of_le (by positivity) (berlinKac_cube_resolvent_ge d hu)
  obtain ⟨hRa, hRd⟩ := bk_resolvent_real d hu₀
  have hΛa : AnalyticAt ℝ Λ u₀ := bk_logIntegral_real d hu₀
  have hderiv : deriv R u₀ ≠ 0 := by
    rw [hRd.deriv, integral_neg, neg_ne_zero]
    refine (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((u₀ + 2 * d) ^ 2)⁻¹) ?_).ne'
    calc ((u₀ + 2 * d) ^ 2)⁻¹ = ∫ _x in bkCube d, ((u₀ + 2 * d) ^ 2)⁻¹ :=
          (bk_cube_integral_const d _).symm
      _ ≤ ∫ x in bkCube d, ((u₀ + bkCubeGap x) ^ 2)⁻¹ :=
          setIntegral_mono (bk_integrableOn_cube continuous_const)
            (bk_integrableOn_cube (((continuous_const.add (continuous_bkCubeGap d)).pow 2).inv₀
              fun x => pow_ne_zero _ (add_pos_of_pos_of_nonneg hu₀ (bkCubeGap_nonneg x)).ne'))
            fun x => inv_anti₀ (pow_pos (by linarith [bkCubeGap_nonneg x]) 2)
              (pow_le_pow_left₀ (by linarith [bkCubeGap_nonneg x])
                (by linarith [bkCubeGap_le x]) 2)
  have hH : AnalyticAt ℝ (fun u => (R u * u - Λ u) / 2 + Real.log (2 * π / R u) / 2) u₀ := by
    have hlog : AnalyticAt ℝ (fun u => Real.log (2 * π / R u)) u₀ :=
      (analyticAt_const.div hRa (hRpos u₀ hu₀).ne').log
        (div_pos (by positivity) (hRpos u₀ hu₀))
    exact (((hRa.mul analyticAt_id).sub hΛa).div analyticAt_const two_ne_zero).add
      (hlog.div analyticAt_const two_ne_zero)
  have heq : (F ∘ R) =ᶠ[𝓝 u₀]
      fun u => (R u * u - Λ u) / 2 + Real.log (2 * π / R u) / 2 := by
    filter_upwards [Ioi_mem_nhds hu₀] with u hu
    obtain ⟨ms, hms, hI, hT⟩ :=
      berlinKac_torus_freeEnergy_limit_lowDim d hd1 hd2 (R u) (hRpos u hu)
    obtain rfl : ms = u := berlinKac_cube_mass_unique d hms hu hI rfl
    rw [Function.comp_apply, tendsto_nhds_unique (hF (R ms) (hRpos ms hu)) hT]
    rfl
  have hFa : AnalyticAt ℝ F β := by
    have := (analyticAt_comp_iff_of_deriv_ne_zero hRa hderiv).1 (hH.congr heq.symm)
    rwa [hRu₀] at this
  exact ⟨hFa, hFa.neg.div analyticAt_id hβ.ne'⟩

end LowDimAnalytic

end Coelestis.CriticalPhenomena
