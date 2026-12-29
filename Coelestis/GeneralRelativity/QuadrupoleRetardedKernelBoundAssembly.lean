import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# GR-09 · Quantitative retarded stress-source approximations

For an observer at radius `r` in a unit direction and sources in a compact
spatial set of Euclidean radius at most `R < r`, compare the exact flat
retarded kernel with two leading approximations. A uniform source amplitude
bound controls geometric dilution. A uniform time Lipschitz bound controls
the time-argument error, of size at most `R` for the common retarded time and
`R² / (2(r − R))` when the directional delay is retained.

The volume is coordinate Lebesgue measure and the observation distance is
Euclidean. The field equation and radiative flux law are outside this kernel
estimate. For the leading-term expansion see David Tong, *General Relativity*,
§5.3.1, (5.240)–(5.241).
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Coelestis.GeneralRelativity

/-- Exact source-to-observer distance in the flat retarded kernel. -/
noncomputable def quadrupoleRetardedDistance (n : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ‖r • n - WithLp.toLp 2 x‖

/-- The directional delay obtained by keeping the linear source offset. -/
noncomputable def quadrupoleDirectionalDelay (n : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  r - ⟪n, WithLp.toLp 2 x⟫_ℝ

private lemma distance_sub_radius_abs_le (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (x : Fin 3 → ℝ) :
    |quadrupoleRetardedDistance n r x - r| ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ := by
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  have hNorm : ‖r • n‖ = r := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  have hSub : (r • n - y) - r • n = -y := by abel
  have h := abs_norm_sub_norm_le (r • n - y) (r • n)
  rw [hNorm, hSub, norm_neg] at h
  exact h

private lemma directional_delay_abs_le (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r : ℝ) (hr : R < r) (hR : 0 ≤ R) (x : Fin 3 → ℝ)
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R) :
    |quadrupoleRetardedDistance n r x - quadrupoleDirectionalDelay n r x| ≤
      R ^ 2 / (2 * (r - R)) := by
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let d := quadrupoleRetardedDistance n r x
  let p := quadrupoleDirectionalDelay n r x
  let a := ⟪n, y⟫_ℝ
  have hr₀ : 0 ≤ r := hR.trans hr.le
  have hNorm : ‖r • n‖ = r := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg hr₀, mul_one]
  have hClose : |d - r| ≤ R := (distance_sub_radius_abs_le n hn r hr₀ x).trans hx
  have hd : r - R ≤ d := by linarith [(abs_le.mp hClose).1]
  have ha : |a| ≤ ‖y‖ := by simpa only [a, hn, one_mul] using abs_real_inner_le_norm n y
  have hp : r - R ≤ p := by
    change r - R ≤ r - a
    exact sub_le_sub_left ((le_abs_self a).trans (ha.trans hx)) r
  have hSq : d ^ 2 - p ^ 2 = ‖y‖ ^ 2 - a ^ 2 := by
    change ‖r • n - y‖ ^ 2 - (r - a) ^ 2 = _
    rw [norm_sub_sq_real, hNorm, real_inner_smul_left]
    change r ^ 2 - 2 * (r * a) + ‖y‖ ^ 2 - (r - a) ^ 2 = _
    ring
  have haSq : a ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← sq_abs a]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 ha
  have hDiff : 0 ≤ d - p := by
    apply sub_nonneg.mpr
    apply (sq_le_sq₀ (by linarith) (by linarith)).1
    linarith
  have hBound : (d - p) * (2 * (r - R)) ≤ R ^ 2 := calc
    _ ≤ (d - p) * (d + p) := mul_le_mul_of_nonneg_left (by linarith) hDiff
    _ = ‖y‖ ^ 2 - a ^ 2 := by linarith [show (d - p) * (d + p) = d ^ 2 - p ^ 2 by ring]
    _ ≤ R ^ 2 := by
      have hYSq : ‖y‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).2 hx
      linarith [sq_nonneg a]
  change |d - p| ≤ _
  rw [abs_of_nonneg hDiff]
  exact (le_div_iff₀ (by linarith : 0 < 2 * (r - R))).2 hBound

private lemma retarded_kernel_bound_of_delay
    (S : ℝ → (Fin 3 → ℝ) → ℝ) (hS : Continuous (Function.uncurry S))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r B t δ : ℝ) (L : ℝ≥0) (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ x ∈ K, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    (hAmplitude : ∀ s x, x ∈ K → |S s x| ≤ B)
    (hTime : ∀ x ∈ K, LipschitzWith L (fun s => S s x))
    (q : (Fin 3 → ℝ) → ℝ) (hq : Continuous q)
    (hDelay : ∀ x ∈ K, |quadrupoleRetardedDistance n r x - q x| ≤ δ) :
    |r * (∫ x in K, S (t - quadrupoleRetardedDistance n r x) x /
      quadrupoleRetardedDistance n r x) - ∫ x in K, S (t - q x) x| ≤
      (volume K).toReal * (B * R / (r - R) + (L : ℝ) * δ) := by
  let d := quadrupoleRetardedDistance n r
  have hClose (x : Fin 3 → ℝ) (hx : x ∈ K) : |d x - r| ≤ R :=
    (distance_sub_radius_abs_le n hn r (hR.trans hr.le) x).trans (hRadius x hx)
  have hSep (x : Fin 3 → ℝ) (hx : x ∈ K) : r - R ≤ d x := by
    linarith [(abs_le.mp (hClose x hx)).1]
  have hDPos (x : Fin 3 → ℝ) (hx : x ∈ K) : 0 < d x := (sub_pos.mpr hr).trans_le (hSep x hx)
  have hd : Continuous d := (continuous_const.sub (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))).norm
  have hA : IntegrableOn (fun x => S (t - d x) x / d x) K :=
    ((hS.comp ((continuous_const.sub hd).prodMk continuous_id)).continuousOn.div
      hd.continuousOn (fun x hx => (hDPos x hx).ne')).integrableOn_compact hK
  have hQ : IntegrableOn (fun x => S (t - q x) x) K :=
    (hS.comp ((continuous_const.sub hq).prodMk continuous_id)).continuousOn.integrableOn_compact hK
  have hPoint (x : Fin 3 → ℝ) (hx : x ∈ K) :
      ‖r * (S (t - d x) x / d x) - S (t - q x) x‖ ≤ B * R / (r - R) + (L : ℝ) * δ := by
    let a := S (t - d x) x
    let b := S (t - q x) x
    have hRatio : |r / d x - 1| ≤ R / (r - R) := by
      rw [div_sub_one (hDPos x hx).ne', abs_div, abs_of_pos (hDPos x hx), abs_sub_comm]
      exact (div_le_div_of_nonneg_right (hClose x hx) (hDPos x hx).le).trans
        (div_le_div_of_nonneg_left hR (sub_pos.mpr hr) (hSep x hx))
    have hGeom : |(r / d x - 1) * a| ≤ B * R / (r - R) := by
      rw [abs_mul]
      calc
        _ ≤ |r / d x - 1| * B := mul_le_mul_of_nonneg_left (hAmplitude _ x hx) (abs_nonneg _)
        _ ≤ (R / (r - R)) * B := mul_le_mul_of_nonneg_right hRatio hB
        _ = _ := by ring
    have hVariation : |a - b| ≤ (L : ℝ) * δ := by
      have h := (hTime x hx).dist_le_mul (t - d x) (t - q x)
      rw [Real.dist_eq, Real.dist_eq, show (t - d x) - (t - q x) = q x - d x by ring,
        abs_sub_comm (q x) (d x)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hDelay x hx) L.coe_nonneg)
    change |r * (a / d x) - b| ≤ _
    rw [show r * (a / d x) - b = (r / d x - 1) * a + (a - b) by ring]
    exact (abs_add_le _ _).trans (add_le_add hGeom hVariation)
  change |r * (∫ x in K, S (t - d x) x / d x) - ∫ x in K, S (t - q x) x| ≤ _
  rw [← integral_const_mul, ← integral_sub (hA.const_mul r) hQ, mul_comm (volume K).toReal]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hPoint

/-- Error of the common-time approximation to one component of the retarded
stress source, with independent geometric and time-variation terms. -/
theorem quadrupole_retarded_kernel_common_time_bound
    (S : ℝ → (Fin 3 → ℝ) → ℝ) (hS : Continuous (Function.uncurry S))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r B t : ℝ) (L : ℝ≥0) (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ x ∈ K, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    (hAmplitude : ∀ s x, x ∈ K → |S s x| ≤ B)
    (hTime : ∀ x ∈ K, LipschitzWith L (fun s => S s x)) :
    |r * (∫ x in K, S (t - quadrupoleRetardedDistance n r x) x /
      quadrupoleRetardedDistance n r x) - ∫ x in K, S (t - r) x| ≤
      (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R) := by
  exact retarded_kernel_bound_of_delay S hS K hK n hn R r B t R L hR hr hB hRadius
    hAmplitude hTime (fun _ => r) continuous_const
    (fun x hx => (distance_sub_radius_abs_le n hn r (hR.trans hr.le) x).trans (hRadius x hx))

/-- Keeping the directional delay gives a time-argument error that decays
with distance, under the same amplitude and uniform time Lipschitz bounds. -/
theorem quadrupole_retarded_kernel_directional_bound
    (S : ℝ → (Fin 3 → ℝ) → ℝ) (hS : Continuous (Function.uncurry S))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r B t : ℝ) (L : ℝ≥0) (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ x ∈ K, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    (hAmplitude : ∀ s x, x ∈ K → |S s x| ≤ B)
    (hTime : ∀ x ∈ K, LipschitzWith L (fun s => S s x)) :
    |r * (∫ x in K, S (t - quadrupoleRetardedDistance n r x) x /
      quadrupoleRetardedDistance n r x) - ∫ x in K, S (t - quadrupoleDirectionalDelay n r x) x| ≤
      (volume K).toReal * (B * R / (r - R) + (L : ℝ) * (R ^ 2 / (2 * (r - R)))) := by
  have hq : Continuous (quadrupoleDirectionalDelay n r) :=
    continuous_const.sub (continuous_const.inner (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
  exact retarded_kernel_bound_of_delay S hS K hK n hn R r B t (R ^ 2 / (2 * (r - R))) L
    hR hr hB hRadius hAmplitude hTime (quadrupoleDirectionalDelay n r) hq
    (fun x hx => directional_delay_abs_le n hn R r hr hR x (hRadius x hx))

end Coelestis.GeneralRelativity
