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

**Not covered.** The thermodynamic limit of the hard-constraint free energy in the condensed
phase `β ≥ β_c`, so non-analyticity is proved for the limiting variational free energy and
transfers to the physical free energy only through the uncondensed-phase identification; the
order of the transition and critical exponents; analyticity of `ψ_d` for `d ≤ 2`; the
real-space matrix form. `ψ_d` uses Lean's `Real.log 0 = 0` on the null set `{g = 0}`.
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

end Coelestis.CriticalPhenomena
