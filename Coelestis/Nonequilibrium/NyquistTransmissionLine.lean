import Mathlib
import Stoodfast.Fields.Electromagnetism.Emission

/-!
# Nyquist's transmission-line derivation of Johnson noise (NE-06)

Nyquist (1928) obtains the noise relation `S = 4 R ε(f)` by joining two resistors `R` with a
lossless transmission line of characteristic impedance `R` and phase speed `v`.

Setting and assumptions.
* Shorting both ends of a line of length `ℓ` leaves the standing-wave modes with frequencies
  `f_n = n v / (2ℓ)` (`lineModeFreq`). In thermal equilibrium the mode of frequency `f` holds the
  mean energy `ε f`, a given function continuous on `f > 0`. The energy in the band `(f₁, f₂]` is
  the sum over the modes in that band (`lineBandEnergy`).
* A resistor is a source of open-circuit emf with spectral density `S` and internal resistance
  `R`. Connected to a matched load `R` it delivers `S R / (R + R)²` per unit bandwidth
  (`matchedLoadPower`), the power `I² R` of the current `V / (R + R)`.
* Detailed balance (`hBalance`, an explicit physical hypothesis): in every band the power one
  resistor sends into the line equals the power the line carries towards it. Half of the band
  energy travels each way at speed `v`, so that power is `v / 2` times the band energy per unit
  length, taken in the long-line limit `ℓ → ∞`.

Derived here.
* `tendsto_mul_sum_floor_Ioc`: the Riemann-sum lemma `h Σ_{a < n h ≤ b} g(n h) → ∫_a^b g` as
  `h → 0⁺`, for `g` continuous on `(0, ∞)` and `0 < a < b`.
* `lineBandEnergy_div_tendsto`: mode counting, the band energy per unit length tends to
  `(2 / v) ∫_{f₁}^{f₂} ε`.
* `nyquist_of_line_equilibrium`: Nyquist's relation `S f = 4 R ε(f)` for every `f > 0`.
* `johnson_nyquist_of_line_equilibrium`: with the Planck mode energy this is the quantum
  Johnson–Nyquist spectrum (upstream `johnson_derived`), and `S f → 4 k T R` as `f → 0⁺`
  (upstream `johnson_classical`).

Proof sketch: uniform continuity on a compact interval bounds each cell of the Riemann sum; the
limits of the two sides of `hBalance` give equal band integrals for all bands, and differentiating
the band integrals in the upper end gives the pointwise relation.

Not covered: the telegrapher's equations of the line and its standing-wave spectrum (taken as the
mode frequencies), the reflectionless termination of a matched line, the transport of half the
energy in each direction, and the thermodynamic argument behind detailed balance; all of these
are inputs through the definitions and `hBalance`.

Catalogue id: NE-06 (local extension of the imported entry). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set MeasureTheory

namespace Coelestis.Nonequilibrium

/-- Frequency `n v / (2ℓ)` of the `n`-th standing-wave mode of a lossless line of length `ℓ` and
phase speed `v`, shorted at both ends. -/
noncomputable def lineModeFreq (v ℓ : ℝ) (n : ℕ) : ℝ := n * v / (2 * ℓ)

/-- Indices of the standing-wave modes with frequency in `(f₁, f₂]`
(see `mem_lineBandModes_iff`). -/
noncomputable def lineBandModes (v ℓ f₁ f₂ : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊f₁ * (2 * ℓ) / v⌋₊ ⌊f₂ * (2 * ℓ) / v⌋₊

/-- Energy of the line modes in the band `(f₁, f₂]` when the mode of frequency `f` holds the
mean energy `ε f`. -/
noncomputable def lineBandEnergy (ε : ℝ → ℝ) (v ℓ f₁ f₂ : ℝ) : ℝ :=
  ∑ n ∈ lineBandModes v ℓ f₁ f₂, ε (lineModeFreq v ℓ n)

/-- Power per unit bandwidth delivered to a load `R` by a source of open-circuit emf spectral
density `S` and internal resistance `R`: current `V / (R + R)`, power `I² R`. -/
noncomputable def matchedLoadPower (S R : ℝ) : ℝ := S * R / (R + R) ^ 2

/-- The band index set consists exactly of the modes with frequency in `(f₁, f₂]`. -/
theorem mem_lineBandModes_iff {v ℓ f₁ f₂ : ℝ} (hv : 0 < v) (hℓ : 0 < ℓ) (hf₁ : 0 ≤ f₁)
    (hf₁₂ : f₁ ≤ f₂) (n : ℕ) :
    n ∈ lineBandModes v ℓ f₁ f₂ ↔ f₁ < lineModeFreq v ℓ n ∧ lineModeFreq v ℓ n ≤ f₂ := by
  have h2ℓ : (0 : ℝ) < 2 * ℓ := by positivity
  have hx₁ : 0 ≤ f₁ * (2 * ℓ) / v := by positivity
  have hx₂ : 0 ≤ f₂ * (2 * ℓ) / v := div_nonneg (mul_nonneg (hf₁.trans hf₁₂) h2ℓ.le) hv.le
  rw [lineBandModes, Finset.mem_Ioc, Nat.floor_lt hx₁, Nat.le_floor_iff hx₂, lineModeFreq,
    div_lt_iff₀ hv, lt_div_iff₀ h2ℓ, le_div_iff₀ hv, div_le_iff₀ h2ℓ]

/-- The power delivered to a matched load is `S / (4 R)`. -/
theorem matchedLoadPower_eq (S : ℝ) {R : ℝ} (hR : R ≠ 0) : matchedLoadPower S R = S / (4 * R) := by
  rw [matchedLoadPower]
  field_simp
  ring

/-- Riemann-sum lemma: for `g` continuous on `(0, ∞)` and `0 < a < b`,
`h Σ_{a < n h ≤ b} g(n h) → ∫_a^b g` as `h → 0⁺`. -/
theorem tendsto_mul_sum_floor_Ioc (g : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Ioi 0)) :
    Tendsto (fun h : ℝ => h * ∑ n ∈ Finset.Ioc ⌊a / h⌋₊ ⌊b / h⌋₊, g (n * h))
      (𝓝[>] 0) (𝓝 (∫ x in a..b, g x)) := by
  set K : Set ℝ := Icc (a / 2) (b + 1) with hK
  have hKpos : K ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le (by linarith : (0 : ℝ) < a / 2) hx.1
  have hgK : ContinuousOn g K := hg.mono hKpos
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hgK
  have hUC := (isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous hgK
  rw [Metric.uniformContinuousOn_iff] at hUC
  have hint : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable g volume x y := by
    intro x y hx hy
    apply ContinuousOn.intervalIntegrable
    apply hg.mono
    intro z hz
    rcases Set.mem_uIcc.1 hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact lt_of_lt_of_le hx h1
    · exact lt_of_lt_of_le hy h1
  have hMK : ∀ u w : ℝ, a / 2 ≤ u → u ≤ b + 1 → a / 2 ≤ w → w ≤ b + 1 →
      ‖∫ x in u..w, g x‖ ≤ M * |w - u| := by
    intro u w hu₁ hu₂ hw₁ hw₂
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    apply hM
    rcases Set.mem_uIoc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (a / 2) ⟨le_rfl, by linarith⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hba : (0 : ℝ) < b - a + 1 := by linarith
  set η := ε / (2 * (b - a + 1)) with hη
  have hηpos : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁g⟩ := hUC η hηpos
  have hM1 : (0 : ℝ) < 4 * (M + 1) := by linarith
  refine ⟨min δ₁ (min (a / 2) (min 1 (ε / (4 * (M + 1))))),
    lt_min hδ₁ (lt_min (by linarith) (lt_min one_pos (div_pos hε hM1))), ?_⟩
  intro h hh hdist
  have hh0 : 0 < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  have hhδ : h < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hha : h < a / 2 :=
    lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hh1 : h < 1 :=
    lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhM : h < ε / (4 * (M + 1)) :=
    lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh4 : h * (4 * (M + 1)) < ε := (lt_div_iff₀ hM1).1 hhM
  set p := ⌊a / h⌋₊ with hp
  set q := ⌊b / h⌋₊ with hq
  have hp1 : (p : ℝ) * h ≤ a := (le_div_iff₀ hh0).1 (Nat.floor_le (div_nonneg ha.le hh0.le))
  have hp2 : a < ((p : ℝ) + 1) * h := (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one (a / h))
  have hq1 : (q : ℝ) * h ≤ b :=
    (le_div_iff₀ hh0).1 (Nat.floor_le (div_nonneg (ha.trans hab).le hh0.le))
  have hq2 : b < ((q : ℝ) + 1) * h := (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one (b / h))
  have hpq : p ≤ q := Nat.floor_mono (div_le_div_of_nonneg_right hab.le hh0.le)
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hph : a / 2 ≤ (p : ℝ) * h := by nlinarith
  have hqh : a / 2 ≤ (q : ℝ) * h := le_trans hph (mul_le_mul_of_nonneg_right hpq' hh0.le)
  -- reindex the Riemann sum over the cells `[(p + k) h, (p + k + 1) h]`
  have hsum : h * ∑ n ∈ Finset.Ioc p q, g (n * h) =
      ∑ k ∈ Finset.range (q - p), h * g (((p : ℝ) + (k + 1)) * h) := by
    rw [Finset.mul_sum, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_add_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 3
    push_cast
    ring
  have hnode : ∀ k : ℕ, a / 2 ≤ ((p : ℝ) + k) * h := fun k => by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh0.le]
  have hpart : ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x =
      ∑ k ∈ Finset.range (q - p), ∫ x in ((p : ℝ) + k) * h..((p : ℝ) + (k + 1)) * h, g x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun k : ℕ => ((p : ℝ) + k) * h) (n := q - p)
      (fun k _ => hint _ _ (lt_of_lt_of_le (by linarith) (hnode k))
        (lt_of_lt_of_le (by linarith) (hnode (k + 1))))
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, Nat.cast_sub hpq] at hadj
    rw [show (p : ℝ) + ((q : ℝ) - p) = q by ring] at hadj
    exact hadj.symm
  have hpiece : ∀ k ∈ Finset.range (q - p),
      ‖h * g (((p : ℝ) + (k + 1)) * h) -
        ∫ x in ((p : ℝ) + k) * h..((p : ℝ) + (k + 1)) * h, g x‖ ≤ η * h := by
    intro k hk
    have hk' : k < q - p := Finset.mem_range.1 hk
    have hkq : (p : ℝ) + (k + 1) ≤ q := by
      have : p + (k + 1) ≤ q := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh0.le
    set lo := ((p : ℝ) + k) * h with hlo
    set hi := ((p : ℝ) + (k + 1)) * h with hhi
    have hdiff : hi - lo = h := by rw [hlo, hhi]; ring
    have hlo₁ : (p : ℝ) * h ≤ lo := by rw [hlo]; nlinarith
    have hhi₁ : hi ≤ b := le_trans (mul_le_mul_of_nonneg_right hkq hh0.le) hq1
    have hcell : h * g hi - ∫ x in lo..hi, g x = ∫ x in lo..hi, (g hi - g x) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hint lo hi (by linarith) (by linarith)), intervalIntegral.integral_const, smul_eq_mul,
        hdiff]
    rw [hcell]
    have hbound : ‖∫ x in lo..hi, (g hi - g x)‖ ≤ η * |hi - lo| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hxK : x ∈ K := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hhiK : hi ∈ K := ⟨by linarith, by linarith⟩
      have hd : dist hi x < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      rw [← dist_eq_norm]
      exact (hδ₁g hi hhiK x hxK hd).le
    rwa [hdiff, abs_of_pos hh0] at hbound
  have hE1 : |h * ∑ n ∈ Finset.Ioc p q, g (n * h) - ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x|
      ≤ ε / 2 := by
    rw [hsum, hpart, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    have hqp : ((q : ℝ) - p) * h ≤ b - a + 1 := by
      have : ((q : ℝ) - p) * h = q * h - p * h := by ring
      rw [this]
      nlinarith
    calc ‖∑ k ∈ Finset.range (q - p), (h * g (((p : ℝ) + (k + 1)) * h) -
          ∫ x in ((p : ℝ) + k) * h..((p : ℝ) + (k + 1)) * h, g x)‖
        ≤ ∑ k ∈ Finset.range (q - p), ‖h * g (((p : ℝ) + (k + 1)) * h) -
          ∫ x in ((p : ℝ) + k) * h..((p : ℝ) + (k + 1)) * h, g x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (q - p), η * h := Finset.sum_le_sum hpiece
      _ = η * (((q : ℝ) - p) * h) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hpq]
        ring
      _ ≤ η * (b - a + 1) := mul_le_mul_of_nonneg_left hqp hηpos.le
      _ = ε / 2 := by rw [hη]; field_simp
  have hsplit : ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x =
      (∫ x in (p : ℝ) * h..a, g x) + (∫ x in a..b, g x) + ∫ x in b..(q : ℝ) * h, g x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint _ _ (by linarith) ha) (hint _ _ ha (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
        (hint _ _ (by linarith) (by linarith)) (hint _ _ (by linarith) (by linarith))]
  have hA : |∫ x in (p : ℝ) * h..a, g x| ≤ M * h := by
    rw [← Real.norm_eq_abs]
    refine (hMK _ _ hph (by linarith) (by linarith) (by linarith)).trans ?_
    rw [abs_of_nonneg (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hM0
    nlinarith
  have hC : |∫ x in b..(q : ℝ) * h, g x| ≤ M * h := by
    rw [← Real.norm_eq_abs]
    refine (hMK _ _ (by linarith) (by linarith) hqh (by linarith)).trans ?_
    rw [abs_of_nonpos (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hM0
    nlinarith
  rw [Real.dist_eq]
  have e : h * ∑ n ∈ Finset.Ioc p q, g (n * h) - ∫ x in a..b, g x =
      (h * ∑ n ∈ Finset.Ioc p q, g (n * h) - ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x) +
        ((∫ x in (p : ℝ) * h..a, g x) + ∫ x in b..(q : ℝ) * h, g x) := by
    rw [hsplit]; ring
  rw [e]
  calc |(h * ∑ n ∈ Finset.Ioc p q, g (n * h) - ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x) +
        ((∫ x in (p : ℝ) * h..a, g x) + ∫ x in b..(q : ℝ) * h, g x)|
      ≤ |h * ∑ n ∈ Finset.Ioc p q, g (n * h) - ∫ x in (p : ℝ) * h..(q : ℝ) * h, g x| +
        (|∫ x in (p : ℝ) * h..a, g x| + |∫ x in b..(q : ℝ) * h, g x|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < ε := by nlinarith

/-- Mode counting on a long line: the band energy per unit length tends to
`(2 / v) ∫_{f₁}^{f₂} ε` as `ℓ → ∞`. -/
theorem lineBandEnergy_div_tendsto (ε : ℝ → ℝ) {v f₁ f₂ : ℝ} (hv : 0 < v) (hf₁ : 0 < f₁)
    (hf : f₁ < f₂) (hε : ContinuousOn ε (Ioi 0)) :
    Tendsto (fun ℓ => lineBandEnergy ε v ℓ f₁ f₂ / ℓ) atTop
      (𝓝 (2 / v * ∫ f in f₁..f₂, ε f)) := by
  have hR := tendsto_mul_sum_floor_Ioc ε hf₁ hf hε
  have hh : Tendsto (fun ℓ : ℝ => v / (2 * ℓ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Tendsto.div_atTop tendsto_const_nhds (tendsto_id.const_mul_atTop two_pos)
    · filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      show 0 < v / (2 * ℓ)
      exact div_pos hv (by linarith)
  have hlim := (hR.comp hh).const_mul (2 / v)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  have e1 : ∀ f : ℝ, f / (v / (2 * ℓ)) = f * (2 * ℓ) / v := fun f => div_div_eq_mul_div f v _
  have e2 : ∀ n : ℕ, (n : ℝ) * (v / (2 * ℓ)) = n * v / (2 * ℓ) :=
    fun n => (mul_div_assoc _ _ _).symm
  simp only [Function.comp, lineBandEnergy, lineBandModes, lineModeFreq, e1, e2]
  field_simp

/-- **Nyquist's relation from the transmission line.** If, in every band, the power a resistor
delivers to a matched line equals `v / 2` times the line's band energy per unit length in the
long-line limit, then the emf spectral density is `S f = 4 R ε(f)` for every `f > 0`. -/
theorem nyquist_of_line_equilibrium (S ε : ℝ → ℝ) {R v : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hS : ContinuousOn S (Ioi 0)) (hε : ContinuousOn ε (Ioi 0))
    (hBalance : ∀ f₁ f₂ : ℝ, 0 < f₁ → f₁ < f₂ →
      Tendsto (fun ℓ => v / 2 * (lineBandEnergy ε v ℓ f₁ f₂ / ℓ)) atTop
        (𝓝 (∫ f in f₁..f₂, matchedLoadPower (S f) R))) :
    ∀ f, 0 < f → S f = 4 * R * ε f := by
  have hband : ∀ f₁ f₂ : ℝ, 0 < f₁ → f₁ < f₂ →
      ∫ f in f₁..f₂, S f / (4 * R) = ∫ f in f₁..f₂, ε f := by
    intro f₁ f₂ hf₁ hf
    have h1 := (lineBandEnergy_div_tendsto ε hv hf₁ hf hε).const_mul (v / 2)
    have h2 := tendsto_nhds_unique (hBalance f₁ f₂ hf₁ hf) h1
    have h3 : v / 2 * (2 / v * ∫ f in f₁..f₂, ε f) = ∫ f in f₁..f₂, ε f := by
      field_simp
    rw [← h3, ← h2]
    refine intervalIntegral.integral_congr fun f _ => ?_
    exact (matchedLoadPower_eq (S f) hR.ne').symm
  intro f hf
  have hf2 : 0 < f / 2 := by positivity
  have hS' : ContinuousOn (fun t => S t / (4 * R)) (Ioi 0) := hS.div_const _
  have hint : ∀ (u : ℝ → ℝ), ContinuousOn u (Ioi 0) →
      HasDerivAt (fun x => ∫ t in f / 2..x, u t) (u f) f := by
    intro u hu
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hu.mono
      intro z hz
      rw [Set.uIcc_of_le (by linarith)] at hz
      exact lt_of_lt_of_le hf2 hz.1
    · exact hu.stronglyMeasurableAtFilter isOpen_Ioi f hf
    · exact hu.continuousAt (Ioi_mem_nhds hf)
  have hDS := hint _ hS'
  have hDε := hint ε hε
  have heq : (fun x => ∫ t in f / 2..x, S t / (4 * R)) =ᶠ[𝓝 f]
      (fun x => ∫ t in f / 2..x, ε t) := by
    filter_upwards [Ioi_mem_nhds (by linarith : f / 2 < f)] with x hx
    exact hband (f / 2) x hf2 hx
  have huniq := hDS.unique (hDε.congr_of_eventuallyEq heq)
  have h4R : (4 * R) ≠ 0 := by positivity
  field_simp at huniq
  linarith

/-- **Johnson–Nyquist noise from the transmission line.** With the Planck mean energy
`h f / (e^{h f / (k T)} - 1)` per mode, the transmission-line balance gives the quantum
Johnson–Nyquist spectrum for every `f > 0`, and its classical limit `S f → 4 k T R` as
`f → 0⁺`. -/
theorem johnson_nyquist_of_line_equilibrium (S : ℝ → ℝ) {R v h k T : ℝ} (hR : 0 < R)
    (hv : 0 < v) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) (hS : ContinuousOn S (Ioi 0))
    (hBalance : ∀ f₁ f₂ : ℝ, 0 < f₁ → f₁ < f₂ →
      Tendsto (fun ℓ => v / 2 *
          (lineBandEnergy (fun f => Stoodfast.Physics.StatMech.Planck.thermalEnergy h k f T)
            v ℓ f₁ f₂ / ℓ)) atTop
        (𝓝 (∫ f in f₁..f₂, matchedLoadPower (S f) R))) :
    (∀ f, 0 < f → S f = Stoodfast.Fields.EM.Emission.johnsonNoise R h f k T) ∧
      Tendsto S (𝓝[>] 0) (𝓝 (4 * k * T * R)) := by
  have hεc : ContinuousOn (fun f => Stoodfast.Physics.StatMech.Planck.thermalEnergy h k f T)
      (Ioi 0) := by
    have hc : ContinuousOn (fun f : ℝ => h * f / (Real.exp (h * f / (k * T)) - 1)) (Ioi 0) := by
      apply ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)).sub
          continuous_const).continuousOn
      intro f hf
      show Real.exp (h * f / (k * T)) - 1 ≠ 0
      have : 0 < h * f / (k * T) := by
        have hf' : (0 : ℝ) < f := hf
        positivity
      linarith [Real.add_one_lt_exp this.ne']
    refine hc.congr fun f hf => ?_
    exact Stoodfast.Physics.StatMech.Planck.thermalEnergy_eq hh hk hf hT
  have hN := nyquist_of_line_equilibrium S _ hR hv hS hεc hBalance
  have hJ : ∀ f, 0 < f → S f = Stoodfast.Fields.EM.Emission.johnsonNoise R h f k T := by
    intro f hf
    rw [hN f hf]
    exact Stoodfast.Fields.EM.Emission.johnson_derived hh hk hf hT
  refine ⟨hJ, ?_⟩
  refine (Stoodfast.Fields.EM.Emission.johnson_classical (R := R) hh hk hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f hf
  exact (hJ f hf).symm

end Coelestis.Nonequilibrium
