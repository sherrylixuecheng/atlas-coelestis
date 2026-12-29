import Coelestis.QuantumFieldTheory.SchwingerSwitchedEnergyFrame
import Coelestis.QuantumFieldTheory.SchwingerSwitchedVacuumComparison

/-!
# Switched Schwinger interior crossing modes in a growing longitudinal box

The pulse runs from time zero to T. A retained mode crosses at time
s = 2πj/(bL) in (r, T-r], where L is the longitudinal box length and
r is a time margin. The incoming constant-sweep solution is evaluated
at -s and, for the reflected outgoing frame, at s-T. Thus the same
centered incoming mode controls all retained longitudinal modes at a
fixed transverse mass M > 0. The natural floor count controls the
number of retained modes per unit length and duration. The endpoint
leakage budget goes to zero and the retained independent-mode
log-persistence density tends to the constant-field contribution of
one transverse channel. The endpoint energy eigenvectors and the
corresponding phase choices are supplied. The estimates exclude
noncrossing modes, the omitted endpoint strips and the transverse
continuum limit.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Longitudinal mode indices with crossing times in the trimmed pulse. -/
noncomputable def schwingerInteriorBins (b L T r : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊b * L / (2 * Real.pi) * r⌋₊ ⌊b * L / (2 * Real.pi) * (T - r)⌋₊

/-- The time of vanishing kinetic momentum in a mode of momentum -2πj/L. -/
noncomputable def schwingerCrossingTime (b L : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / (b * L / (2 * Real.pi))

/-- Normalized endpoint vectors in the negative-energy eigenspaces.
The displayed row is sufficient for the energy-frame error estimate. -/
def IsSchwingerInteriorEndpoints (b M s T : ℝ) (X₀ X₁ : ℂ × ℂ) : Prop :=
  Complex.normSq X₀.1 + Complex.normSq X₀.2 = 1 ∧
    Complex.normSq X₁.1 + Complex.normSq X₁.2 = 1 ∧
    (M : ℂ) * X₀.1 - (-(b * s) : ℝ) * X₀.2 =
      -(Real.sqrt ((-(b * s)) ^ 2 + M ^ 2) : ℂ) * X₀.2 ∧
    (↑(b * (T - s)) : ℂ) * X₁.1 + (M : ℂ) * X₁.2 =
      -(Real.sqrt ((b * (T - s)) ^ 2 + M ^ 2) : ℂ) * X₁.1

/-- The retained indices are exactly the crossings in the trimmed interval. -/
theorem schwinger_interior_bins_mem (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L)
    (hr : 0 ≤ r) (hT : 2 * r ≤ T) (j : ℕ) :
    j ∈ schwingerInteriorBins b L T r ↔
      r < schwingerCrossingTime b L j ∧ schwingerCrossingTime b L j ≤ T - r := by
  have hScale : 0 < b * L / (2 * Real.pi) := by positivity
  have hLower : 0 ≤ b * L / (2 * Real.pi) * r := by positivity
  have hUpper : 0 ≤ b * L / (2 * Real.pi) * (T - r) :=
    mul_nonneg hScale.le (by linarith)
  simp only [schwingerInteriorBins, Finset.mem_Ioc, schwingerCrossingTime,
    Nat.floor_lt hLower, Nat.le_floor_iff hUpper, lt_div_iff₀ hScale, div_le_iff₀ hScale]
  rw [mul_comm r, mul_comm (T - r)]

/-- The floor error in the trimmed crossing count is at most one mode. -/
theorem schwinger_interior_count_error (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L)
    (hr : 0 ≤ r) (hT : 2 * r ≤ T) :
    |((schwingerInteriorBins b L T r).card : ℝ) -
      (b * L / (2 * Real.pi)) * (T - 2 * r)| ≤ 1 := by
  let q := b * L / (2 * Real.pi)
  have hq : 0 ≤ q := by positivity
  have hlo : 0 ≤ q * r := mul_nonneg hq hr
  have hhi : 0 ≤ q * (T - r) := mul_nonneg hq (by linarith)
  have hmon : ⌊q * r⌋₊ ≤ ⌊q * (T - r)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hq)
  change |((Finset.Ioc ⌊q * r⌋₊ ⌊q * (T - r)⌋₊).card : ℝ) -
    q * (T - 2 * r)| ≤ 1
  rw [Nat.card_Ioc, Nat.cast_sub hmon, abs_le]
  have h₀ := Nat.floor_le hlo
  have h₁ := Nat.floor_le hhi
  have h₂ := Nat.lt_floor_add_one (q * r)
  have h₃ := Nat.lt_floor_add_one (q * (T - r))
  constructor <;> nlinarith

/-- The pulse with crossing time s uses the centered solution translated
by s. Its reflected outgoing frame samples the centered solution at s-T,
and its switch-to-switch vacuum amplitude has the same scattering
coefficients as the centered solution. -/
theorem schwinger_switched_translated_crossing_amplitude (b M s T : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b 0 M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) (a c : ℂ) :
    let k := -(b * s)
    let U := fun t : ℝ => u (t - s)
    let V := fun t : ℝ => v (t - s)
    let A := schwingerPairGate (schwingerEndpointFirst a) a
    let C := schwingerPairGate (schwingerEndpointFirst c) c
    IsSchwingerDiracMode b k M U V ∧
    schwingerDiracReflectTime b k T - s = s - T ∧
    (Cᴴ * schwingerDiracFramedPairTransfer b k U V 0 T * A) 0 0 =
      schwingerEndpointAmplitude (schwingerDiracRelativeAlpha b 0 u v)
        (schwingerDiracRelativeBeta b 0 u v) a c := by
  dsimp only
  let k := -(b * s)
  let U (t : ℝ) := u (t - s)
  let V (t : ℝ) := v (t - s)
  have hK : k / b = -s := by dsimp [k]; field_simp [hb.ne']
  have hCenter : -k / b - s = 0 := by rw [neg_div, hK]; ring
  have hShifted : IsSchwingerDiracMode b k M U V := by
    intro t
    have hd : HasDerivAt (fun w : ℝ => w - s) 1 t := (hasDerivAt_id t).sub_const s
    have hp : (0 : ℝ) + b * (t - s) = k + b * t := by dsimp [k]; ring
    obtain ⟨hu, hv⟩ := hMode (t - s)
    exact ⟨by simpa only [U, V, Function.comp_def, one_smul, hp] using hu.scomp t hd,
      by simpa only [U, V, Function.comp_def, one_smul, hp] using hv.scomp t hd⟩
  have hLeft : Tendsto (fun t : ℝ => t - s) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atBot_add_const_right atBot (-s) tendsto_id
  have hAmplitude := schwinger_switched_pair_amplitude b k M 0 T hb U V hShifted
    (by simpa only [U, V, hCenter] using hNorm) (hIncoming.comp hLeft) a c
  refine ⟨hShifted, ?_, ?_⟩
  · change schwingerDiracReflectTime b k T - s = s - T
    rw [schwingerDiracReflectTime, hK]
    ring
  · simpa only [schwingerDiracRelativeAlpha, schwingerDiracRelativeBeta, U, V,
      hCenter, neg_zero, zero_div] using hAmplitude

/-- The normalized aggregate of the two endpoint leakage norms vanishes
with a growing margin. This yields the switched log-persistence density
for the retained modes when the margin is also negligible relative to
the duration and the longitudinal spacetime volume grows. -/
theorem schwinger_switched_interior_box_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b 0 M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0))
    (X₀ X₁ : ℕ → ℕ → ℂ × ℂ) (a c : ℕ → ℕ → ℂ)
    (hEndpoints : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerInteriorEndpoints b M (schwingerCrossingTime b (L n) j) (T n) (X₀ n j) (X₁ n j))
    (hPhase : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      let s := schwingerCrossingTime b (L n) j
      ‖a n j‖ = ‖v (-s) * (X₀ n j).1 - u (-s) * (X₀ n j).2‖ ∧
      ‖c n j‖ = ‖star (u (s - T n)) * (X₁ n j).1 - star (v (s - T n)) * (X₁ n j).2‖) :
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (‖a n j‖ + ‖c n j‖) / (L n * T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (Complex.normSq (schwingerEndpointAmplitude
        (schwingerDiracRelativeAlpha b 0 u v) (schwingerDiracRelativeBeta b 0 u v)
        (a n j) (c n j)))) / (L n * T n)) atTop
      (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  classical
  let bins n := schwingerInteriorBins b (L n) (T n) (r n)
  let volume n := L n * T n
  let density := b / (2 * Real.pi)
  let count n := ((bins n).card : ℝ) / volume n
  have hTime (n : ℕ) : 0 < T n := by linarith [hr n, hT n]
  have hVol (n : ℕ) : 0 < volume n := mul_pos (hL n) (hTime n)
  have hFloorError : Tendsto (fun n =>
      count n - density * (1 - 2 * (r n / T n))) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n => (volume n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hVolume
    apply squeeze_zero_norm _ hInv
    intro n
    have hd : density * (1 - 2 * (r n / T n)) =
        (b * L n / (2 * Real.pi) * (T n - 2 * r n)) / volume n := by
      dsimp [density, volume]
      field_simp [(hTime n).ne', (hL n).ne', Real.pi_ne_zero]
      <;> ring
    rw [Real.norm_eq_abs, hd, show count n = ((bins n).card : ℝ) / volume n from rfl,
      ← sub_div, abs_div, abs_of_pos (hVol n), inv_eq_one_div]
    exact div_le_div_of_nonneg_right
      (schwinger_interior_count_error b (L n) (T n) (r n) hb (hL n) (hr n).le (hT n))
      (hVol n).le
  have hCount : Tendsto count atTop (𝓝 density) := by
    have hWindow : Tendsto (fun n => density * (1 - 2 * (r n / T n))) atTop (𝓝 density) := by
      simpa only [mul_zero, sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hRelative.const_mul (2 : ℝ))).const_mul density
    simpa only [sub_add_cancel, zero_add] using hFloorError.add hWindow
  have hLZ : Coelestis.ExcitedStates.IsLandauZenerSolution 1 (2 * b) M u v := by
    intro t
    have hMomentum : (↑(2 * b) : ℂ) * (t : ℂ) / 2 = (↑(b * t) : ℂ) := by
      push_cast
      ring
    simpa only [zero_add, hMomentum, Complex.ofReal_one, div_one] using hMode t
  have hUnit (t : ℝ) : Complex.normSq (u t) + Complex.normSq (v t) = 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hNorm ⊢
    exact (Coelestis.ExcitedStates.landauZener_norm_conserved hLZ 0 t).trans hNorm
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ j ∈ bins n, ‖a n j‖ + ‖c n j‖ ≤ ε := by
    have hTailLimit : Tendsto (fun t => ‖v t‖) atBot (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hIncoming
    obtain ⟨w, hw⟩ := eventually_atBot.mp
      ((tendsto_order.1 hTailLimit).2 (ε / 4) (by positivity))
    have hField : Tendsto (fun n => b * r n) atTop atTop := hMargin.const_mul_atTop hb
    have hTerm : Tendsto (fun n => |M| / (b * r n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hField
    filter_upwards [hMargin.eventually_gt_atTop (-w),
      (tendsto_order.1 hTerm).2 (ε / 4) (by positivity)] with n hn hMass j hj
    let s := schwingerCrossingTime b (L n) j
    obtain ⟨hs, hEnd⟩ := (schwinger_interior_bins_mem b (L n) (T n) (r n)
      hb (hL n) (hr n).le (hT n) j).mp hj
    change r n < s at hs
    change s ≤ T n - r n at hEnd
    obtain ⟨hN₀, hN₁, hE₀, hE₁⟩ := hEndpoints n j hj
    have hStartPos : 0 < b * s := mul_pos hb ((hr n).trans hs)
    have hEndPos : 0 < b * (T n - s) := mul_pos hb (by linarith [hr n])
    obtain ⟨hLeak₀, hLeak₁⟩ := schwinger_switched_energy_frame_leakage
      (-(b * s)) (b * (T n - s)) M (neg_neg_of_pos hStartPos) hEndPos
      (X₀ n j).1 (X₀ n j).2 (X₁ n j).1 (X₁ n j).2
      (u (-s)) (v (-s)) (u (s - T n)) (v (s - T n))
      hN₀ hN₁ (hUnit _) (hUnit _) hE₀ hE₁
    obtain ⟨ha, hc⟩ := hPhase n j hj
    change ‖a n j‖ = ‖v (-s) * (X₀ n j).1 - u (-s) * (X₀ n j).2‖ at ha
    change ‖c n j‖ = ‖star (u (s - T n)) * (X₁ n j).1 -
      star (v (s - T n)) * (X₁ n j).2‖ at hc
    rw [← ha, neg_neg] at hLeak₀
    rw [← hc] at hLeak₁
    have hMass₀ := div_le_div_of_nonneg_left (abs_nonneg M) (mul_pos hb (hr n))
      (mul_le_mul_of_nonneg_left hs.le hb.le)
    have hMass₁ := div_le_div_of_nonneg_left (abs_nonneg M) (mul_pos hb (hr n))
      (mul_le_mul_of_nonneg_left (show r n ≤ T n - s by linarith) hb.le)
    linarith [hw (-s) (by linarith), hw (s - T n) (by linarith)]
  let budget (n : ℕ) := ∑ j ∈ bins n, (‖a n j‖ + ‖c n j‖) / volume n
  have hBudget : Tendsto budget atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro q hq
      exact Eventually.of_forall fun n => hq.trans_le
        (Finset.sum_nonneg fun _ _ => div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hVol n).le)
    · intro q hq
      have hd : 0 < density + 1 := by dsimp [density]; positivity
      have he : 0 < q / (density + 1) := div_pos hq hd
      filter_upwards [hUniform (q / (density + 1)) he,
        (tendsto_order.1 hCount).2 (density + 1) (by linarith)] with n hLeak hCountBound
      calc
        budget n ≤ count n * (q / (density + 1)) := by
          calc
            budget n ≤ ∑ j ∈ bins n, (q / (density + 1)) / volume n :=
              Finset.sum_le_sum fun j hj => div_le_div_of_nonneg_right (hLeak j hj) (hVol n).le
            _ = _ := by simp [count, div_eq_mul_inv]; ring
        _ < q := by
          convert mul_lt_mul_of_pos_right hCountBound he using 1
          field_simp [hd.ne']
  refine ⟨hBudget, ?_⟩
  let α := schwingerDiracRelativeAlpha b 0 u v
  let β := schwingerDiracRelativeBeta b 0 u v
  obtain ⟨hS, hBeta⟩ := (schwinger_dirac_relative_scattering_amplitudes b 0 M hb u v hMode
    (by simpa using hNorm) hIncoming).2.2.2.2.2
  change Complex.normSq α + Complex.normSq β = 1 at hS
  change Complex.normSq β = Real.exp (-Real.pi * M ^ 2 / b) at hBeta
  have hAlpha : Complex.normSq α = 1 - Real.exp (-Real.pi * M ^ 2 / b) := by linarith
  have hAlphaPos : 0 < Complex.normSq α := by
    rw [hAlpha, sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by positivity)) hb
  let δ := Complex.normSq α / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let good (n : ℕ) := ∀ j ∈ bins n, ‖a n j‖ + ‖c n j‖ ≤ min 1 (δ / 24)
  let safe (n : ℕ) := if good n then bins n else ∅
  have hGood : ∀ᶠ n in atTop, good n := hUniform _ (lt_min zero_lt_one (by positivity))
  have hSafe : safe =ᶠ[atTop] bins := hGood.mono fun n hn => ite_eq_left hn
  have hPoint (n j : ℕ) (hj : j ∈ safe n) : ‖a n j‖ + ‖c n j‖ ≤ min 1 (δ / 24) := by
    by_cases hn : good n
    · exact hn j (by simpa [safe, hn] using hj)
    · simp [safe, hn] at hj
  let w (n : ℕ) (_j : ℕ) := (volume n)⁻¹
  have hSafeBudget : Tendsto (fun n => ∑ j ∈ safe n, w n j * (‖a n j‖ + ‖c n j‖))
      atTop (𝓝 0) := hBudget.congr' (hSafe.mono fun n hn => by
    simp [budget, hn, w, div_eq_mul_inv, mul_comm])
  have hRef : Tendsto (fun n => ∑ j ∈ safe n, w n j * (-Real.log (Complex.normSq α)))
      atTop (𝓝 (density * (-Real.log (Complex.normSq α)))) := by
    apply (hCount.mul_const (-Real.log (Complex.normSq α))).congr'
    exact hSafe.mono fun n hn => by simp [w, hn, count, div_eq_mul_inv, mul_assoc]
  have hRate := schwinger_switched_logRate_tendsto safe w (fun _ _ => α) (fun _ _ => β)
    a c δ (density * (-Real.log (Complex.normSq α))) hδ
    (fun n _ _ => inv_nonneg.mpr (hVol n).le) (fun _ _ _ => hS)
    (fun n j hj => by linarith [(hPoint n j hj).trans (min_le_left _ _), norm_nonneg (c n j)])
    (fun n j hj => by linarith [(hPoint n j hj).trans (min_le_left _ _), norm_nonneg (a n j)])
    (fun _ _ _ => by dsimp [δ]; ring_nf; rfl)
    (fun n j hj => by linarith [(hPoint n j hj).trans (min_le_right _ _)])
    hSafeBudget hRef
  rw [hAlpha] at hRate
  apply hRate.congr'
  exact hSafe.mono fun n hn => by
    simp only [hn, w, bins, volume, α, β, div_eq_mul_inv, mul_comm (L n * T n)⁻¹]

end Coelestis.QuantumFieldTheory
