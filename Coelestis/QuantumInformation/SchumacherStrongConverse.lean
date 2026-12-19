import Mathlib
import Coelestis.QuantumInformation.SchumacherKrausConverse
import Coelestis.QuantumInformation.IIDSpectralTypicality

/-!
# QI-29 · Strong converse for memoryless spectra and general Kraus codes

Use the support as the one-letter alphabet, with strictly positive weights.
The retained high-eigenvalue tail is a subset of the spectral atypical set.
Below entropy its complement contributes exponentially little, regardless
of the encoding/decoding Kraus families. Rates use natural logs.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace Coelestis.QuantumInformation

/-- Product eigenvalue mass agrees with the product law on every finite set. -/
theorem schumacher_weight_sum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) {n : ℕ} (s : Finset (Fin n → ι)) :
    (∑ x ∈ s, ∏ j, (p (x j)).toReal) =
      (Measure.pi (fun _ : Fin n => p.toMeasure)).real (s : Set (Fin n → ι)) := by
  let μ : Measure (Fin n → ι) := Measure.pi (fun _ : Fin n => p.toMeasure)
  have hSingleton (x : Fin n → ι) : μ {x} = ∏ j, p (x j) := by
    simp only [μ, Measure.pi_singleton, PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _)]
  have hMass : (∑ x ∈ s, ∏ j, p (x j)) = μ (s : Set (Fin n → ι)) := by
    simpa only [hSingleton] using (sum_measure_singleton (μ := μ) (s := s))
  have hFinite (x : Fin n → ι) : (∏ j, p (x j)) ≠ ∞ := by
    rw [← hSingleton x]
    exact measure_ne_top _ _
  calc
    _ = (∑ x ∈ s, ∏ j, p (x j)).toReal := by
      rw [ENNReal.toReal_sum (fun x _ => hFinite x)]
      simp only [ENNReal.toReal_prod]
    _ = _ := congrArg ENNReal.toReal hMass

/-- Any subset of atypical eigenwords inherits the variance bound. -/
theorem schumacher_bad_weight {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    {n : ℕ} (hn : 0 < n) (ε : ℝ) (he : 0 < ε) (s : Finset (Fin n → ι))
    (hs : ∀ x ∈ s, (n : ℝ) * ε ≤
      |-Real.log (∏ j, (p (x j)).toReal) - n * iidSpectralEntropy p|) :
    (∑ x ∈ s, ∏ j, (p (x j)).toReal) ≤
      variance (iidSpectralInfo p) p.toMeasure / ((n : ℝ) * ε^2) := by
  let μ : Measure (Fin n → ι) := Measure.pi (fun _ : Fin n => p.toMeasure)
  let atypical : Set (Fin n → ι) := {x | (n : ℝ) * ε ≤
    |-Real.log (∏ j, (p (x j)).toReal) - n * iidSpectralEntropy p|}
  let bound := variance (iidSpectralInfo p) p.toMeasure / ((n : ℝ) * ε ^ 2)
  have hInclusion : (s : Set (Fin n → ι)) ⊆ atypical := fun x hx => hs x hx
  have hBound : 0 ≤ bound := div_nonneg (variance_nonneg _ _) (by positivity)
  have hAtypical : μ atypical ≤ ENNReal.ofReal bound :=
    iid_spectral_atypical_mass_le p hp n hn ε he
  calc
    _ = μ.real (s : Set (Fin n → ι)) := schumacher_weight_sum p s
    _ ≤ μ.real atypical := measureReal_mono hInclusion
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal hBound hAtypical

/-- A strict rate deficit forces fidelity to zero for every sequence of
finite trace-preserving Kraus encoders and decoders. -/
theorem schumacher_strong_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : R < iidSpectralEntropy p)
    {J A B : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (E : ∀ n, A n → Matrix (J n) (Fin n → ι) ℂ)
    (D : ∀ n, B n → Matrix (Fin n → ι) (J n) ℂ)
    (he : ∀ n, ∑ a, (E n a)ᴴ * E n a = 1)
    (hd : ∀ n, ∑ b, (D n b)ᴴ * D n b = 1)
    (hsize : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ Real.exp (n * R)) :
    Tendsto (fun n => ∑ a, ∑ b, ‖∑ x : Fin n → ι,
      ((∏ j, (p (x j)).toReal : ℝ) : ℂ) * (D n b * E n a) x x‖ ^ 2) atTop (𝓝 0) := by
  classical
  let H := iidSpectralEntropy p
  let rate := (R + H) / 2
  let gap := rate - R
  have hgap : 0 < gap := by dsimp [gap, rate, H]; linarith
  have hWindow : H - rate = gap := by dsimp only [gap, rate]; ring
  let w (n : ℕ) (x : Fin n → ι) := ∏ j, (p (x j)).toReal
  let fidelity (n : ℕ) := ∑ a, ∑ b, ‖∑ x : Fin n → ι,
    (w n x : ℂ) * (D n b * E n a) x x‖ ^ 2
  let v := variance (iidSpectralInfo p) p.toMeasure
  change Tendsto fidelity atTop (𝓝 0)
  have hEstimate : ∀ᶠ n in atTop,
      fidelity n ≤ v / ((n : ℝ) * gap ^ 2) + Real.exp (-(n : ℝ) * gap) := by
    filter_upwards [hsize, eventually_gt_atTop 0] with n hcard hn
    have hw (x : Fin n → ι) : 0 < w n x := Finset.prod_pos fun j _ => hp (x j)
    have hTotal : ∑ x, w n x = 1 := by
      simpa only [w, Finset.coe_univ, Measure.real, measure_univ, ENNReal.toReal_one] using
        schumacher_weight_sum p (n := n) Finset.univ
    let cutoff := Real.exp (-(n : ℝ) * rate)
    let high := Finset.univ.filter (fun x : Fin n → ι => cutoff < w n x)
    have htail : (∑ x ∈ high, w n x) ≤ v / ((n : ℝ) * gap ^ 2) := by
      apply schumacher_bad_weight p hp hn gap hgap high
      intro x hx
      have hxHigh : cutoff < w n x := (Finset.mem_filter.mp hx).2
      have hLog : -(n : ℝ) * rate < Real.log (w n x) :=
        (Real.lt_log_iff_exp_lt (hw x)).2 hxHigh
      change (n : ℝ) * gap ≤ |-Real.log (w n x) - n * H|
      calc
        _ = (n : ℝ) * (H - rate) := by rw [hWindow]
        _ ≤ -(-Real.log (w n x) - n * H) := by linarith only [hLog]
        _ ≤ _ := neg_le_abs _
    have hDim : cutoff * Fintype.card (J n) ≤ Real.exp (-(n : ℝ) * gap) := by
      calc
        _ ≤ cutoff * Real.exp (n * R) := mul_le_mul_of_nonneg_left hcard (Real.exp_nonneg _)
        _ = _ := by
          dsimp only [cutoff, gap]
          rw [← Real.exp_add]
          apply congrArg Real.exp
          ring
    have hCode := schumacher_arbitrary_code_converse (E n) (D n) (he n) (hd n) (w n)
      (fun x => (hw x).le) hTotal cutoff (Real.exp_nonneg _)
    calc
      fidelity n ≤ (∑ x ∈ high, w n x) + cutoff * Fintype.card (J n) := by
        simpa only [fidelity, high, Finset.sum_filter] using hCode
      _ ≤ _ := add_le_add htail hDim
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNat
  have hVar : Tendsto (fun n : ℕ => v / ((n : ℝ) * gap ^ 2)) atTop (𝓝 0) := by
    have hFactor (n : ℕ) : v / ((n : ℝ) * gap ^ 2) =
        (v / gap ^ 2) * ((n : ℝ))⁻¹ := by
      rw [mul_comm (n : ℝ), div_mul_eq_div_mul_one_div, one_div]
    simpa only [hFactor, mul_zero] using hInv.const_mul (v / gap ^ 2)
  have hExponent : Tendsto (fun n : ℕ => -(n : ℝ) * gap) atTop atBot := by
    simpa only [neg_mul, mul_comm gap] using
      (hNat.const_mul_atTop_of_neg (neg_neg_of_pos hgap))
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * gap)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hExponent
  exact squeeze_zero' (Eventually.of_forall (fun n => by dsimp only [fidelity]; positivity))
    hEstimate (by simpa only [zero_add] using hVar.add hExp)

end Coelestis.QuantumInformation
