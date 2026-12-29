import Coelestis.QuantumFieldTheory.SchwingerSwitchedEdgeBands
import Coelestis.QuantumFieldTheory.SchwingerSwitchedTransverseAssembly
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Large transverse gaps in a switched Dirac mode

For the constant sweep between the preparation and measurement times,
write `q` for the positive-band occupation and `Y` for twice the imaginary
off-diagonal spin coherence. The Dirac equation gives
`q' = -g Y'` with `g = b M /(4 E³)`. Comparing the corrected occupation
`q + g Y` on either side of the kinetic-momentum zero bounds the maximum
occupation, including intervals that contain that zero. The estimate
is uniform in pulse duration and longitudinal momentum. It improves
for modes that stay away from the crossing.

The switched constant-field setting is that of Gavrilov and Gitman,
Phys. Rev. D 53, 7162 (1996), Sec. III A, arXiv:hep-th/9603152.
The bound concerns the actual normalized two-component Dirac solution
with exact negative-band preparation. Its inverse fourth power in the
transverse mass is integrable in two transverse dimensions. The
longitudinal sum then has a uniform integrable majorant on the
transverse cells. Compact simultaneous convergence is separate.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

private theorem schwinger_switched_gap_jet (b k M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let p := fun x => k + b * x
    let E := fun x => Real.sqrt (p x ^ 2 + M ^ 2)
    let q := fun x => schwingerPositiveEnergyWeight (p x) M (u x) (v x)
    let Y := fun x => 2 * (starRingEnd ℂ (u x) * v x).im
    let G := fun x => b * M / (4 * E x ^ 3)
    let g' := -3 * b ^ 2 * M * p t / (4 * E t ^ 5)
    HasDerivAt G g' t ∧
      HasDerivAt (fun x => q x + G x * Y x) (g' * Y t) t ∧
      (Y t) ^ 2 ≤ 4 * q t * (1 - q t) := by
  dsimp only
  let p (x : ℝ) := k + b * x
  let E (x : ℝ) := Real.sqrt (p x ^ 2 + M ^ 2)
  let A (x : ℝ) := Complex.normSq (u x)
  let B (x : ℝ) := Complex.normSq (v x)
  let D (x : ℝ) := A x - B x
  let C (x : ℝ) := (starRingEnd ℂ (u x) * v x).re
  let W := (starRingEnd ℂ (u t) * v t).im
  let Y (x : ℝ) := 2 * (starRingEnd ℂ (u x) * v x).im
  let G (x : ℝ) := b * M / (4 * E x ^ 3)
  let J := p t * D t + 2 * M * C t
  let K := M * D t - 2 * p t * C t
  let q (x : ℝ) := schwingerPositiveEnergyWeight (p x) M (u x) (v x)
  have hrad (x : ℝ) : 0 < p x ^ 2 + M ^ 2 := by positivity
  have hE (x : ℝ) : 0 < E x := Real.sqrt_pos.2 (hrad x)
  have hE2 (x : ℝ) : E x ^ 2 = p x ^ 2 + M ^ 2 := Real.sq_sqrt (hrad x).le
  have hp : HasDerivAt p b t := by
    simpa [p] using ((hasDerivAt_id' t).const_mul b).const_add k
  have hEd : HasDerivAt E (b * p t / E t) t := by
    have hd := ((hp.pow 2).add_const (M ^ 2)).sqrt (hrad t).ne'
    refine hd.congr_deriv ?_
    change 2 * p t ^ (2 - 1) * b / (2 * E t) = _
    field_simp [(hE t).ne']
    simp
  obtain ⟨hu, hv⟩ := hMode t
  have hur : HasDerivAt (fun x => (u x).re) (p t * (u t).im + M * (v t).im) t := by
    simpa [Function.comp_def, p, Complex.mul_re, Complex.mul_im] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hui : HasDerivAt (fun x => (u x).im) (-(p t * (u t).re + M * (v t).re)) t := by
    simpa [Function.comp_def, p, Complex.mul_re, Complex.mul_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hvr : HasDerivAt (fun x => (v x).re) (M * (u t).im - p t * (v t).im) t := by
    simpa [Function.comp_def, p, Complex.mul_re, Complex.mul_im, Complex.sub_im] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hvi : HasDerivAt (fun x => (v x).im) (-(M * (u t).re - p t * (v t).re)) t := by
    simpa [Function.comp_def, p, Complex.mul_re, Complex.mul_im, Complex.sub_re] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hDd : HasDerivAt D (4 * M * W) t := by
    convert ((hur.pow 2).add (hui.pow 2)).sub ((hvr.pow 2).add (hvi.pow 2)) using 1
    · ext x
      simp only [D, A, B, Complex.normSq_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
      ring
    · simp only [W, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hCd : HasDerivAt C (-2 * p t * W) t := by
    convert (hur.mul hvr).add (hui.mul hvi) using 1
    · ext x
      simp [C, Complex.mul_re]
    · simp only [W, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hqFormula (x : ℝ) : q x = (1 + (p x * D x + 2 * M * C x) / E x) / 2 := by
    change ((1 + p x / E x) * A x + (1 - p x / E x) * B x) / 2 + M / E x * C x = _
    have hAB : A x + B x = 1 := hNorm x
    simp only [D]
    linear_combination hAB / 2
  have hqD : HasDerivAt q (b * M * K / (2 * E t ^ 3)) t := by
    have hJet := ((((hp.mul hDd).add (hCd.const_mul (2 * M))).div hEd (hE t).ne').const_add 1).div_const 2
    convert hJet using 1
    · ext x
      exact hqFormula x
    · dsimp [K]
      field_simp [(hE t).ne']
      linear_combination (-b * D t) * (hE2 t)
  have hYd : HasDerivAt Y (-2 * K) t := by
    convert (((hur.mul hvi).sub (hui.mul hvr)).const_mul 2) using 1
    · funext x
      simp only [Y, Complex.mul_im, Complex.conj_re, Complex.conj_im, Pi.mul_apply, Pi.sub_apply]
      ring
    · simp only [K, D, A, B, C, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
  have hGd : HasDerivAt G (-3 * b ^ 2 * M * p t / (4 * E t ^ 5)) t := by
    have hJet := (hasDerivAt_const t (b * M)).div
      ((hEd.pow 3).const_mul 4) (by positivity : 4 * E t ^ 3 ≠ 0)
    refine hJet.congr_deriv ?_
    norm_num
    field_simp [(hE t).ne'] <;> ring
  have hCorrected : HasDerivAt (fun x => q x + G x * Y x)
      ((-3 * b ^ 2 * M * p t / (4 * E t ^ 5)) * Y t) t := by
    refine (hqD.add (hGd.mul hYd)).congr_deriv ?_
    dsimp only [G]
    field_simp [(hE t).ne'] <;> ring
  have hBloch : D t ^ 2 + 4 * C t ^ 2 + Y t ^ 2 = 1 := by
    calc
      _ = (A t + B t) ^ 2 := by
        simp only [D, A, B, C, Y, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      _ = 1 := by rw [show A t + B t = 1 from hNorm t, one_pow]
  have hRot : (J / E t) ^ 2 + (K / E t) ^ 2 + Y t ^ 2 = 1 := by
    calc
      _ = (p t ^ 2 + M ^ 2) / E t ^ 2 * (D t ^ 2 + 4 * C t ^ 2) + Y t ^ 2 := by
        rw [div_pow, div_pow, ← add_div]
        congr 1
        dsimp only [J, K]
        ring
      _ = 1 := by rw [← hE2 t, div_self (pow_ne_zero _ (hE t).ne'), one_mul, hBloch]
  refine ⟨hGd, hCorrected, ?_⟩
  change Y t ^ 2 ≤ 4 * q t * (1 - q t)
  rw [hqFormula]
  change Y t ^ 2 ≤ 4 * ((1 + J / E t) / 2) * (1 - (1 + J / E t) / 2)
  nlinarith only [hRot, sq_nonneg (K / E t)]

/-- A lower bound `d` on the absolute kinetic momentum sharpens the
large-gap occupation bound uniformly in the length of the pulse. -/
theorem schwinger_switched_gap_occupation_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 0 ≤ d)
    (hDistance : ∀ x ∈ Set.Icc s t, d ≤ |k + b * x|)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) ≤
      b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 := by
  let p (x : ℝ) := k + b * x
  let E (x : ℝ) := Real.sqrt (p x ^ 2 + M ^ 2)
  let q (x : ℝ) := schwingerPositiveEnergyWeight (p x) M (u x) (v x)
  let Y (x : ℝ) := 2 * (starRingEnd ℂ (u x) * v x).im
  let G (x : ℝ) := b * M / (4 * E x ^ 3)
  let g' (x : ℝ) := -3 * b ^ 2 * M * p x / (4 * E x ^ 5)
  let F (x : ℝ) := q x + G x * Y x
  have hE0 (x : ℝ) : 0 < p x ^ 2 + M ^ 2 := by positivity
  have hE (x : ℝ) : 0 < E x := Real.sqrt_pos.2 (hE0 x)
  have hE2 (x : ℝ) : E x ^ 2 = p x ^ 2 + M ^ 2 := Real.sq_sqrt (hE0 x).le
  have hGpos (x : ℝ) : 0 < G x := by dsimp only [G]; positivity
  have hJet (x : ℝ) : HasDerivAt G (g' x) x ∧ HasDerivAt F (g' x * Y x) x ∧
      Y x ^ 2 ≤ 4 * q x * (1 - q x) :=
    schwinger_switched_gap_jet b k M hb hM u v hMode hNorm x
  have hqData (x : ℝ) : DifferentiableAt ℝ q x ∧ q x ∈ Set.Icc (0 : ℝ) 1 := by
    have h := schwinger_energy_weight_angular_deriv_bound b k M hb hM u v hMode hNorm x
    exact ⟨h.1, h.2.1⟩
  have hqCont : Continuous q := continuous_iff_continuousAt.mpr
    (fun x => (hqData x).1.continuousAt)
  obtain ⟨τ, hτ, hMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s, le_rfl, hst⟩ hqCont.continuousOn
  let S := Real.sqrt (q τ)
  let B := 2 * S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = q τ := Real.sq_sqrt (hqData τ).2.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hY (x : ℝ) (hx : x ∈ Set.Icc s t) : |Y x| ≤ B := by
    apply (sq_le_sq₀ (abs_nonneg _) hB).mp
    rw [sq_abs, show B ^ 2 = 4 * q τ by dsimp only [B]; rw [mul_pow, hS2]; norm_num]
    have hqx : q x ≤ q τ := hMax hx
    exact (hJet x).2.2.trans (by nlinarith only [hqx, sq_nonneg (q x)])
  let c := max s (min τ (-k / b))
  have hsc : s ≤ c := le_max_left _ _
  have hcτ : c ≤ τ := max_le hτ.1 (min_le_left _ _)
  have hc : c ∈ Set.Icc s t := ⟨hsc, hcτ.trans hτ.2⟩
  have hpMono : Monotone p := by
    intro x y hxy
    simpa only [p, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hxy hb.le) k
  have hpZero : p (-k / b) = 0 := by
    dsimp only [p]
    field_simp [hb.ne'] <;> ring
  have hLeft : MonotoneOn (fun x => B * G x - F x) (Set.Icc s c) := by
    have hDiff (x : ℝ) : HasDerivAt (fun z => B * G z - F z) (g' x * (B - Y x)) x :=
      (((hJet x).1.const_mul B).sub (hJet x).2.1).congr_deriv (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hDiff x).continuousAt.continuousWithinAt
    · exact fun x _ => (hDiff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hCross : x ≤ -k / b := by
        by_contra! h
        exact (not_lt_of_ge hx.2.le)
          (max_lt hx.1 ((min_le_right τ (-k / b)).trans_lt h))
      have hpx : p x ≤ 0 := (hpMono hCross).trans_eq hpZero
      have hg : 0 ≤ g' x := by
        dsimp only [g']
        have hCoeff : -3 * b ^ 2 * M ≤ 0 := by
          nlinarith only [mul_nonneg (by positivity : 0 ≤ b ^ 2) hM.le]
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hCoeff hpx) (by positivity)
      have hxy := abs_le.mp (hY x ⟨hx.1.le, hx.2.le.trans hc.2⟩)
      rw [(hDiff x).deriv]
      exact mul_nonneg hg (sub_nonneg.mpr hxy.2)
  have hRight : MonotoneOn (fun x => -B * G x - F x) (Set.Icc c τ) := by
    have hDiff (x : ℝ) : HasDerivAt (fun z => -B * G z - F z) (-g' x * (B + Y x)) x :=
      (((hJet x).1.const_mul (-B)).sub (hJet x).2.1).congr_deriv (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hDiff x).continuousAt.continuousWithinAt
    · exact fun x _ => (hDiff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hCross : -k / b ≤ x := by
        by_contra! h
        exact (not_lt_of_ge hx.1.le) ((lt_min hx.2 h).trans_le (le_max_right _ _))
      have hpx : 0 ≤ p x := hpZero ▸ hpMono hCross
      have hg : 0 ≤ -g' x := by
        dsimp only [g']
        rw [show -(-3 * b ^ 2 * M * p x / (4 * E x ^ 5)) =
          3 * b ^ 2 * M * p x / (4 * E x ^ 5) by ring]
        positivity
      have hxy := abs_le.mp (hY x ⟨hsc.trans hx.1.le, hx.2.le.trans hτ.2⟩)
      rw [(hDiff x).deriv]
      exact mul_nonneg hg (by linarith only [hxy.1])
  have hStart : F s ≤ B * G s := by
    change q s + G s * Y s ≤ B * G s
    rw [show q s = 0 from hPrepare, zero_add, mul_comm B]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hY s ⟨le_rfl, hst⟩)).2 (hGpos s).le
  have hStepL := hLeft (show s ∈ Set.Icc s c from ⟨le_rfl, hsc⟩)
    (show c ∈ Set.Icc s c from ⟨hsc, le_rfl⟩) hsc
  have hStepR := hRight (show c ∈ Set.Icc c τ from ⟨le_rfl, hcτ⟩)
    (show τ ∈ Set.Icc c τ from ⟨hcτ, le_rfl⟩) hcτ
  have hEnd : -B * G τ ≤ G τ * Y τ := by
    rw [mul_comm (-B)]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hY τ hτ)).1 (hGpos τ).le
  have hMaxBound : q τ ≤ 2 * B * G c := by
    change B * G s - F s ≤ B * G c - F c at hStepL
    change -B * G c - F c ≤ -B * G τ - F τ at hStepR
    change -B * G c - F c ≤ -B * G τ - (q τ + G τ * Y τ) at hStepR
    linarith only [hStart, hStepL, hStepR, hEnd]
  have hRoot : S ≤ 4 * G c := by
    by_contra! h
    have hSpos := (show 0 < 4 * G c by positivity).trans h
    have hBad := mul_pos hSpos (sub_pos.mpr h)
    dsimp only [B] at hMaxBound
    nlinarith only [hBad, hMaxBound, hS2]
  have hOccupation : q τ ≤ (4 * G c) ^ 2 := by
    rw [← hS2]
    exact (sq_le_sq₀ hS (by positivity)).mpr hRoot
  change q t ≤ _
  calc
    q t ≤ q τ := hMax ⟨hst, le_rfl⟩
    _ ≤ (4 * G c) ^ 2 := hOccupation
    _ = b ^ 2 * M ^ 2 / (p c ^ 2 + M ^ 2) ^ 3 := by
      calc
        _ = (b * M) ^ 2 / (E c ^ 2) ^ 3 := by
          dsimp only [G]
          field_simp [(hE c).ne'] <;> ring
        _ = _ := by rw [hE2 c, mul_pow]
    _ ≤ b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hD2 : d ^ 2 ≤ p c ^ 2 := by
        rw [← sq_abs (p c)]
        exact (sq_le_sq₀ hd (abs_nonneg _)).mpr (hDistance c hc)
      gcongr

/-- In the large-gap regime the same integrable envelope, multiplied
by two, bounds the no-pair logarithm. -/
theorem schwinger_switched_gap_log_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 0 ≤ d)
    (hDistance : ∀ x ∈ Set.Icc s t, d ≤ |k + b * x|)
    (hLarge : b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 ≤ 1 / 2)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    0 ≤ -Real.log (1 - q) ∧
      -Real.log (1 - q) ≤ 2 * (b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3) := by
  let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
  let B := b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3
  have hq0 : 0 ≤ q :=
    (schwinger_energy_weight_angular_deriv_bound b k M hb hM u v hMode hNorm t).2.1.1
  have hqB : q ≤ B :=
    schwinger_switched_gap_occupation_bound b k M s t d hb hM hst hd hDistance u v hMode hNorm hPrepare
  have hFloor : (1 / 2 : ℝ) ≤ 1 - q := by linarith only [hqB.trans hLarge]
  have hPos : 0 < 1 - q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hFloor
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hPos.le (by linarith only [hq0])), ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
  rw [Real.log_inv] at h
  calc
    -Real.log (1 - q) ≤ (1 - q)⁻¹ - 1 := h
    _ = q / (1 - q) := by field_simp [hPos.ne'] <;> ring
    _ ≤ q / (1 / 2 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hFloor
    _ ≤ 2 * B := by linarith only [hqB]

/-- The physical periodic longitudinal sum at fixed transverse mass has
a cutoff-independent bound. The crossing block costs order `M⁻⁴`,
and both noncrossing tails together cost order `M⁻³ / T`. -/
theorem schwinger_switched_longitudinal_gap_majorant (b M L T : ℝ) (bins : Finset ℤ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T)
    (hLarge : b ^ 2 / M ^ 4 ≤ 1 / 2) (u v : ℤ → ℝ → ℂ)
    (hMode : ∀ j ∈ bins, IsSchwingerDiracMode b ((2 * Real.pi / L) * (j : ℝ)) M (u j) (v j))
    (hNorm : ∀ j ∈ bins, ∀ x, Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j ∈ bins,
      schwingerPositiveEnergyWeight ((2 * Real.pi / L) * (j : ℝ)) M (u j 0) (v j 0) = 0) :
    let q := fun j : ℤ => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L) * (j : ℝ) + b * T) M (u j T) (v j T)
    (∑ j ∈ bins, -Real.log (1 - q j)) / (L * T) ≤
      (2 * b ^ 2 / M ^ 4) * (b / (2 * Real.pi) + 1 / (L * T)) +
      (8 * b ^ 2 / M ^ 2) * (1 / (M ^ 2 * (L * T)) + 1 / (2 * Real.pi * M * T)) := by
  dsimp only
  classical
  let Δ := 2 * Real.pi / L
  let p (j : ℤ) := Δ * (j : ℝ)
  let lo : ℤ := ⌈(-b * T) / Δ⌉
  let loss (j : ℤ) := -Real.log (1 - schwingerPositiveEnergyWeight (p j + b * T) M (u j T) (v j T))
  let A := bins.filter (fun j => 0 < j)
  let rest := bins.filter (fun j => ¬ 0 < j)
  let B := rest.filter (fun j => j < lo)
  let C := rest.filter (fun j => ¬ j < lo)
  let P (i : ℕ) := M + Δ * (i : ℝ)
  let first := 2 * b ^ 2 / M ^ 4
  let tail := 4 * b ^ 2 / M ^ 2
  let weight (i : ℕ) := 1 / (P i) ^ 2
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hP0 (i : ℕ) : M ≤ P i := le_add_of_nonneg_right (by positivity)
  have hP (i : ℕ) : 0 < P i := hM.trans_le (hP0 i)
  have hFirst : 0 ≤ first := by dsimp only [first]; positivity
  have hTail : 0 ≤ tail := by dsimp only [tail]; positivity
  have hLattice (j : ℤ) (hj : j ∈ bins) (d : ℝ) (hd : 0 ≤ d)
      (hD : ∀ x ∈ Set.Icc (0 : ℝ) T, d ≤ |p j + b * x|) :
      loss j ≤ 2 * (b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3) := by
    have hSmall : b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 ≤ b ^ 2 / M ^ 4 := by
      have hPow : M ^ 6 ≤ (d ^ 2 + M ^ 2) ^ 3 := by
        rw [show M ^ 6 = (M ^ 2) ^ 3 by ring]
        exact pow_le_pow_left₀ (sq_nonneg M) (le_add_of_nonneg_left (sq_nonneg d)) 3
      calc
        _ ≤ b ^ 2 * M ^ 2 / M ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
        _ = _ := by field_simp [hM.ne'] <;> ring
    exact (schwinger_switched_gap_log_bound b (p j) M 0 T d hb hM hT.le hd hD
      (hSmall.trans hLarge) (u j) (v j) (hMode j hj) (hNorm j hj)
      (by simpa only [mul_zero, add_zero] using hPrepare j hj)).2
  have hTailMode (j : ℤ) (hj : j ∈ bins) (i : ℕ)
      (hD : ∀ x ∈ Set.Icc (0 : ℝ) T, Δ * (i : ℝ) ≤ |p j + b * x|) :
      loss j ≤ tail * weight i := by
    let d := Δ * (i : ℝ)
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    have hD0 : 0 < d ^ 2 + M ^ 2 := by positivity
    have hSquare : (d + M) ^ 2 ≤ 2 * (d ^ 2 + M ^ 2) := by nlinarith only [sq_nonneg (d - M)]
    have hPow : M ^ 4 ≤ (d ^ 2 + M ^ 2) ^ 2 := by
      rw [show M ^ 4 = (M ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg M) (le_add_of_nonneg_left (sq_nonneg d)) 2
    have hDen : M ^ 4 * (d + M) ^ 2 ≤ 2 * (d ^ 2 + M ^ 2) ^ 3 := by
      calc
        _ ≤ (d ^ 2 + M ^ 2) ^ 2 * (2 * (d ^ 2 + M ^ 2)) :=
          mul_le_mul hPow hSquare (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ 2 * (b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3) :=
        hLattice j hj d hd hD
      _ = 4 * b ^ 2 * M ^ 2 / (2 * (d ^ 2 + M ^ 2) ^ 3) := by
        field_simp [hD0.ne'] <;> ring
      _ ≤ 4 * b ^ 2 * M ^ 2 / (M ^ 4 * (d + M) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
      _ = tail * weight i := by
        change _ = (4 * b ^ 2 / M ^ 2) * (1 / (M + d) ^ 2)
        rw [add_comm M d]
        field_simp [hM.ne', (add_pos_of_nonneg_of_pos hd hM).ne'] <;> ring
  have hWeight (I : Finset ℕ) : (∑ i ∈ I, weight i) ≤ 1 / M ^ 2 + 1 / (M * Δ) := by
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range I
    have hStep (i : ℕ) : P (i + 1) = P i + Δ := by
      simp [P, Nat.cast_add, mul_add, add_assoc]
    have hTel (n : ℕ) :
        (∑ i ∈ Finset.range n, (1 / P i - 1 / P (i + 1))) = 1 / M - 1 / P n := by
      induction n with
      | zero => simp [P]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hTerm (i : ℕ) :
        weight i ≤ ((M + Δ) / (M * Δ)) * (1 / P i - 1 / P (i + 1)) := by
      rw [hStep, show (M + Δ) / (M * Δ) * (1 / P i - 1 / (P i + Δ)) =
        (M + Δ) / (M * P i * (P i + Δ)) by
          field_simp [hM.ne', hΔ.ne', (hP i).ne', (add_pos (hP i) hΔ).ne'] <;> ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (mul_nonneg (hP i).le hΔ.le)
        (sub_nonneg.mpr (hP0 i))]
    calc
      _ ≤ ∑ i ∈ Finset.range N, weight i :=
        Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => by dsimp only [weight]; positivity)
      _ ≤ ((M + Δ) / (M * Δ)) * (1 / M - 1 / P N) := by
        rw [← hTel, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hTerm i
      _ ≤ ((M + Δ) / (M * Δ)) * (1 / M) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by field_simp [hM.ne', hΔ.ne'] <;> ring
  have hSumTail (J : Finset ℤ) (f : ℤ → ℕ)
      (hInj : ∀ x ∈ J, ∀ y ∈ J, f x = f y → x = y)
      (hLoss : ∀ j ∈ J, loss j ≤ tail * weight (f j)) :
      (∑ j ∈ J, loss j) ≤ tail * (1 / M ^ 2 + 1 / (M * Δ)) := by
    calc
      _ ≤ ∑ j ∈ J, tail * weight (f j) := Finset.sum_le_sum hLoss
      _ = tail * ∑ i ∈ J.image f, weight i := by
        rw [Finset.mul_sum, Finset.sum_image hInj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight _) hTail
  have hA : (∑ j ∈ A, loss j) ≤ tail * (1 / M ^ 2 + 1 / (M * Δ)) := by
    have hNat (j : ℤ) (hj : j ∈ A) : (j.toNat : ℤ) = j :=
      Int.toNat_of_nonneg (Finset.mem_filter.mp hj).2.le
    apply hSumTail A Int.toNat
    · intro x hx y hy h
      exact (hNat x hx).symm.trans ((congrArg Int.ofNat h).trans (hNat y hy))
    · intro j hj
      have hCast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hNat j hj
      apply hTailMode j (Finset.mem_filter.mp hj).1 j.toNat
      intro x hx
      rw [hCast]
      exact (le_add_of_nonneg_right (mul_nonneg hb.le hx.1)).trans (le_abs_self _)
  have hlo : Δ * ((lo : ℝ) - 1) + b * T ≤ 0 := by
    have hceil := Int.ceil_lt_add_one ((-b * T) / Δ)
    have h := (lt_div_iff₀ hΔ).mp
      (show (lo : ℝ) - 1 < (-b * T) / Δ by dsimp only [lo]; linarith only [hceil])
    nlinarith only [h]
  have hB : (∑ j ∈ B, loss j) ≤ tail * (1 / M ^ 2 + 1 / (M * Δ)) := by
    let f (j : ℤ) := (lo - 1 - j).toNat
    have hNat (j : ℤ) (hj : j ∈ B) : (f j : ℤ) = lo - 1 - j := by
      have hlt := (Finset.mem_filter.mp hj).2
      exact Int.toNat_of_nonneg (by omega)
    apply hSumTail B f
    · intro x hx y hy h
      have he : (f x : ℤ) = (f y : ℤ) := by exact_mod_cast h
      rw [hNat x hx, hNat y hy] at he
      omega
    · intro j hj
      have hCast : (f j : ℝ) = (lo : ℝ) - 1 - (j : ℝ) := by exact_mod_cast hNat j hj
      apply hTailMode j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 (f j)
      intro x hx
      rw [hCast]
      refine le_trans ?_ (neg_le_abs _)
      have hxT := mul_le_mul_of_nonneg_left hx.2 hb.le
      dsimp only [p]
      nlinarith only [hlo, hxT]
  have hC : (∑ j ∈ C, loss j) ≤ first * (b * T / Δ + 1) := by
    have hCsub : C ⊆ Finset.Icc lo 0 := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨le_of_not_gt (Finset.mem_filter.mp hj).2,
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
    have hlo0 : lo ≤ 0 := Int.ceil_le.mpr (by
      simpa using div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hb hT]) hΔ.le)
    have hcardFull : ((Finset.Icc lo 0).card : ℝ) = 1 - (lo : ℝ) := by
      have h := Int.card_Icc_of_le lo 0 (show lo ≤ 0 + 1 by omega)
      simpa using (show ((Finset.Icc lo 0).card : ℝ) = (0 : ℝ) + 1 - (lo : ℝ) by
        exact_mod_cast h)
    have hcard : (C.card : ℝ) ≤ b * T / Δ + 1 := by
      have h₀ : (C.card : ℝ) ≤ ((Finset.Icc lo 0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hCsub
      rw [hcardFull] at h₀
      have hceil : (-b * T) / Δ ≤ (lo : ℝ) := Int.le_ceil _
      rw [neg_mul, neg_div] at hceil
      linarith only [h₀, hceil]
    calc
      _ ≤ ∑ j ∈ C, first := Finset.sum_le_sum fun j hj => by
        have hj' := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        have h := hLattice j hj' 0 le_rfl (fun x _ => abs_nonneg (p j + b * x))
        exact h.trans (le_of_eq (by dsimp only [first]; field_simp [hM.ne'] <;> ring))
      _ = first * (C.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard hFirst
  have hSplit : (∑ j ∈ bins, loss j) =
      (∑ j ∈ A, loss j) + (∑ j ∈ B, loss j) + (∑ j ∈ C, loss j) := by
    have h₁ := Finset.sum_filter_add_sum_filter_not bins (fun j : ℤ => 0 < j) loss
    have h₂ := Finset.sum_filter_add_sum_filter_not rest (fun j : ℤ => j < lo) loss
    change (∑ j ∈ A, loss j) + (∑ j ∈ rest, loss j) = _ at h₁
    change (∑ j ∈ B, loss j) + (∑ j ∈ C, loss j) = _ at h₂
    rw [← h₁, ← h₂]
    ring
  change (∑ j ∈ bins, loss j) / (L * T) ≤ _
  calc
    _ ≤ (2 * tail * (1 / M ^ 2 + 1 / (M * Δ)) + first * (b * T / Δ + 1)) / (L * T) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hL.le hT.le)
      rw [hSplit]
      linarith only [hA, hB, hC]
    _ = _ := by
      dsimp only [Δ, tail, first]
      field_simp [hM.ne', hL.ne', hT.ne', Real.pi_ne_zero] <;> ring

private theorem schwinger_switched_grid_error_unit (n : ℕ) (z : ℝ) :
    |z - schwingerGridPoint n z| ≤ 1 := by
  let D := (n : ℝ) + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hu : schwingerGridPoint n z ≤ z := by
    apply (div_le_iff₀ hD).mpr
    simpa [D, mul_comm] using Int.floor_le (D * z)
  have hl : z - schwingerGridPoint n z ≤ 1 / D := by
    have hh : D * z < (⌊D * z⌋ : ℝ) + 1 := Int.lt_floor_add_one (D * z)
    have hh' : z < ((⌊D * z⌋ : ℝ) + 1) / D :=
      (lt_div_iff₀ hD).mpr (by linarith only [hh])
    change z - (⌊D * z⌋ : ℝ) / D ≤ 1 / D
    rw [add_div] at hh'
    linarith only [hh']
  exact (by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; exact hl :
    |z - schwingerGridPoint n z| ≤ 1 / D).trans ((div_le_one hD).mpr hD1)

/-- A single integrable transverse majorant controls the physical
longitudinal sum on every sufficiently large-gap transverse cell.
The bound is uniform in the transverse resolution, longitudinal box,
pulse duration, and the choice of retained longitudinal momenta. -/
theorem schwinger_switched_transverse_cell_majorant (b m L T : ℝ) (n : ℕ)
    (hb : 0 < b) (hm : 0 < m) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    let C := 27 * b ^ 2 * (b / Real.pi + 10 + 4 / Real.pi)
    Integrable (fun x : ℝ × ℝ => C / (1 + ‖x‖) ^ 3) ∧
    ∀ (x : ℝ × ℝ) (bins : Finset ℤ) (u v : ℤ → ℝ → ℂ),
      let M := Real.sqrt (m ^ 2 + (schwingerGridPoint n x.1) ^ 2 +
        (schwingerGridPoint n x.2) ^ 2)
      let p := fun j : ℤ => (2 * Real.pi / L) * (j : ℝ)
      1 ≤ M → b ^ 2 / M ^ 4 ≤ 1 / 2 →
      (∀ j ∈ bins, IsSchwingerDiracMode b (p j) M (u j) (v j)) →
      (∀ j ∈ bins, ∀ t, Complex.normSq (u j t) + Complex.normSq (v j t) = 1) →
      (∀ j ∈ bins, schwingerPositiveEnergyWeight (p j) M (u j 0) (v j 0) = 0) →
      (∑ j ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight (p j + b * T) M (u j T) (v j T))) /
        (L * T) ≤ C / (1 + ‖x‖) ^ 3 := by
  let C₀ := b ^ 2 * (b / Real.pi + 10 + 4 / Real.pi)
  have hC : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hDim : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  have hInt : Integrable (fun x : ℝ × ℝ => (1 + ‖x‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm hDim
  have hInt' : Integrable (fun x : ℝ × ℝ => (27 * C₀) / (1 + ‖x‖) ^ 3) := by
    convert hInt.const_mul (27 * C₀) using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    ring
  dsimp only
  have hCoeff : 27 * b ^ 2 * (b / Real.pi + 10 + 4 / Real.pi) = 27 * C₀ := by
    dsimp only [C₀]
    ring
  rw [hCoeff]
  refine ⟨hInt', ?_⟩
  intro x bins u v
  intro hMone hLarge hMode hNorm hPrep
  let y := (schwingerGridPoint n x.1, schwingerGridPoint n x.2)
  let M := Real.sqrt (m ^ 2 + y.1 ^ 2 + y.2 ^ 2)
  have hM : 0 < M := zero_lt_one.trans_le hMone
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hLT : 1 ≤ L * T := by nlinarith only [hL, hT, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hT)]
  have hInv : 1 / (L * T) ≤ 1 := (div_le_one (mul_pos hL0 hT0)).mpr hLT
  have hInvT : 1 / T ≤ 1 := (div_le_one hT0).mpr hT
  have hMpow : M ^ 3 ≤ M ^ 4 := by
    calc
      _ ≤ M ^ 3 * M := le_mul_of_one_le_right (by positivity) hMone
      _ = _ := (pow_succ M 3).symm
  have hInvM : 1 / M ^ 4 ≤ 1 / M ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hMpow
  have hGrowth : (2 * b ^ 2 / M ^ 4) * (b / (2 * Real.pi) + 1 / (L * T)) +
      (8 * b ^ 2 / M ^ 2) * (1 / (M ^ 2 * (L * T)) + 1 / (2 * Real.pi * M * T)) ≤
      C₀ / M ^ 3 := by
    have hFactored :
        (2 * b ^ 2 / M ^ 4) * (b / (2 * Real.pi) + 1 / (L * T)) +
          (8 * b ^ 2 / M ^ 2) * (1 / (M ^ 2 * (L * T)) + 1 / (2 * Real.pi * M * T)) =
        (b ^ 2 / M ^ 4) * (b / Real.pi + 10 * (1 / (L * T))) +
          (b ^ 2 / M ^ 3) * ((4 / Real.pi) * (1 / T)) := by
      field_simp [hM.ne', hL0.ne', hT0.ne', Real.pi_ne_zero] <;> ring
    rw [hFactored]
    calc
      _ ≤ (b ^ 2 / M ^ 3) * (b / Real.pi + 10) +
          (b ^ 2 / M ^ 3) * (4 / Real.pi) := by
        apply add_le_add
        · apply mul_le_mul
          · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hInvM (sq_nonneg b)
          · linarith only [hInv]
          · positivity
          · positivity
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hInvT (by positivity : 0 ≤ 4 / Real.pi)
      _ = _ := by dsimp only [C₀]; ring
  have hM2 : M ^ 2 = m ^ 2 + y.1 ^ 2 + y.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hy : ‖y‖ ≤ M := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · apply (sq_le_sq₀ (abs_nonneg _) hM.le).mp
      rw [sq_abs, hM2]
      nlinarith only [sq_nonneg m, sq_nonneg y.2]
    · apply (sq_le_sq₀ (abs_nonneg _) hM.le).mp
      rw [sq_abs, hM2]
      nlinarith only [sq_nonneg m, sq_nonneg y.1]
  have hDist : ‖x - y‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨schwinger_switched_grid_error_unit n x.1, schwinger_switched_grid_error_unit n x.2⟩
  have hNormx : ‖x‖ ≤ 1 + M := by
    calc
      _ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hDist hy
  have hScaled : C₀ / M ^ 3 ≤ (27 * C₀) / (1 + ‖x‖) ^ 3 := by
    calc
      _ = (27 * C₀) / (3 * M) ^ 3 := by field_simp [hM.ne'] <;> ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hNormx, hMone]) 3
  exact (schwinger_switched_longitudinal_gap_majorant b M L T bins hb hM hL0 hT0 hLarge
    u v hMode hNorm hPrep).trans (hGrowth.trans hScaled)

/-- The normalized two-spin logarithmic loss is constant on a transverse
cell and zero when the transverse cutoff omits that cell. -/
noncomputable def schwingerSwitchedCellLoss (b m L T : ℝ) (n : ℕ) (cells : Finset (ℤ × ℤ))
    (bins : Finset ℤ) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) (x : ℝ × ℝ) : ℝ :=
  let D := (n : ℝ) + 1
  let j := (⌊D * x.1⌋, ⌊D * x.2⌋)
  if j ∈ cells then
    let p := schwingerTransverseCellPoint n j
    let M := Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)
    (2 / (2 * Real.pi) ^ 2) *
      ((∑ k ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight
        ((2 * Real.pi / L) * (k : ℝ) + b * T) M (u j k T) (v j k T))) / (L * T))
  else 0

/-- The physical transverse-cell loss has uniformly small integrated
tails. The radius is independent of all finite mode cutoffs and the
mesh resolution and positive physical mass. The box length and pulse
duration are at least one in the chosen units. -/
theorem schwinger_switched_transverse_tail (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ R : ℕ, b + 2 ≤ (R : ℝ) ∧
      ∀ R' : ℕ, R ≤ R' →
      ∀ (m L T : ℝ) (n : ℕ) (cells : Finset (ℤ × ℤ)) (bins : Finset ℤ)
        (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ),
        0 < m → 1 ≤ L → 1 ≤ T →
        (∀ j ∈ cells, ∀ k ∈ bins,
          let p := fun i : ℤ => (2 * Real.pi / L) * (i : ℝ)
          let M := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
            (schwingerTransverseCellPoint n j).2 ^ 2)
          IsSchwingerDiracMode b (p k) M (u j k) (v j k) ∧
          (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
          schwingerPositiveEnergyWeight (p k) M (u j k 0) (v j k 0) = 0) →
        let S := {x : ℝ × ℝ | (R' : ℝ) ≤ ‖x‖}
        let loss := schwingerSwitchedCellLoss b m L T n cells bins u v
        IntegrableOn loss S ∧ (∫ x in S, loss x) < ε := by
  let C := 27 * b ^ 2 * (b / Real.pi + 10 + 4 / Real.pi)
  let F (x : ℝ × ℝ) := C / (1 + ‖x‖) ^ 3
  let S (R : ℕ) := {x : ℝ × ℝ | (R : ℝ) ≤ ‖x‖}
  have hF : Integrable F :=
    (schwinger_switched_transverse_cell_majorant b 1 1 1 0 hb zero_lt_one le_rfl le_rfl).1
  have hS (R : ℕ) : MeasurableSet (S R) :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hEmpty : (⋂ R, S R) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact (not_le_of_gt hR) (mem_iInter.mp hx R)
  have hLimit : Tendsto (fun R : ℕ => ∫ x in S R, F x) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (f := F) hS
      (show Antitone S from fun a b hab x hx => by
        change (b : ℝ) ≤ ‖x‖ at hx
        change (a : ℝ) ≤ ‖x‖
        exact (Nat.cast_le.mpr hab).trans hx)
      ⟨0, hF.integrableOn⟩
    simpa only [hEmpty, setIntegral_empty] using h
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hLimit.eventually_lt_const hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (b + 2)
  let R := max K N
  have hR : b + 2 ≤ (R : ℝ) := hN.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨R, hR, ?_⟩
  intro R' hRR m L T n cells bins u v hm hL hT hPhysical
  have hR' : b + 2 ≤ (R' : ℝ) := hR.trans (Nat.cast_le.mpr hRR)
  let loss := schwingerSwitchedCellLoss b m L T n cells bins u v
  let J (x : ℝ × ℝ) : ℤ × ℤ :=
    (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
  have hJ : Measurable J :=
    (Int.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
      (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
  have hMeas : Measurable loss := by
    let g (j : ℤ × ℤ) := if j ∈ cells then
      let p := schwingerTransverseCellPoint n j
      let M := Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)
      (2 / (2 * Real.pi) ^ 2) *
        ((∑ k ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight
          ((2 * Real.pi / L) * (k : ℝ) + b * T) M (u j k T) (v j k T))) / (L * T))
      else 0
    exact (measurable_of_countable g).comp hJ
  have hPoint (x : ℝ × ℝ) (hx : x ∈ S R') : 0 ≤ loss x ∧ loss x ≤ F x := by
    let j := J x
    let p := schwingerTransverseCellPoint n j
    let M := Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)
    change 0 ≤ (if j ∈ cells then _ else 0) ∧ (if j ∈ cells then _ else 0) ≤ F x
    by_cases hj : j ∈ cells
    · simp only [if_pos hj]
      have hEq : p = (schwingerGridPoint n x.1, schwingerGridPoint n x.2) := rfl
      have hNormx : ‖x‖ ≤ 1 + M := by
        have hDist : ‖x - p‖ ≤ 1 := by
          rw [hEq, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
          exact ⟨schwinger_switched_grid_error_unit n x.1, schwinger_switched_grid_error_unit n x.2⟩
        have hp : ‖p‖ ≤ M := by
          rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
          have hM0 : 0 ≤ M := Real.sqrt_nonneg _
          have hSq : M ^ 2 = m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
          constructor
          · apply (sq_le_sq₀ (abs_nonneg _) hM0).mp
            rw [sq_abs, hSq]
            nlinarith only [sq_nonneg m, sq_nonneg p.2]
          · apply (sq_le_sq₀ (abs_nonneg _) hM0).mp
            rw [sq_abs, hSq]
            nlinarith only [sq_nonneg m, sq_nonneg p.1]
        calc
          _ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
          _ ≤ _ := add_le_add hDist hp
      have hMbig : b + 1 ≤ M := by
        change (R' : ℝ) ≤ ‖x‖ at hx
        linarith only [hR', hx, hNormx]
      have hM1 : 1 ≤ M := by linarith only [hMbig, hb]
      have hM0 : 0 < M := zero_lt_one.trans_le hM1
      have hGap : b ^ 2 / M ^ 4 ≤ 1 / 2 := by
        have hSq : (b + 1) ^ 2 ≤ M ^ 2 := (sq_le_sq₀ (by positivity) hM0.le).mpr hMbig
        have hMb : 2 * b ≤ M ^ 2 := by nlinarith only [hSq, sq_nonneg b]
        have hMb2 := (sq_le_sq₀ (show 0 ≤ 2 * b by positivity) (sq_nonneg M)).mpr hMb
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [hMb2, sq_nonneg b]
      have hMode (k : ℤ) (hk : k ∈ bins) := (hPhysical j hj k hk).1
      have hUnit (k : ℤ) (hk : k ∈ bins) := (hPhysical j hj k hk).2.1
      have hPrep (k : ℤ) (hk : k ∈ bins) := (hPhysical j hj k hk).2.2
      have hFactor : 0 ≤ (2 : ℝ) / (2 * Real.pi) ^ 2 := by positivity
      have hFactor1 : (2 : ℝ) / (2 * Real.pi) ^ 2 ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
      have hSum0 : 0 ≤ (∑ k ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight
          ((2 * Real.pi / L) * (k : ℝ) + b * T) M (u j k T) (v j k T))) / (L * T) := by
        apply div_nonneg _ (by positivity)
        refine Finset.sum_nonneg fun k hk => ?_
        have hGap0 : b ^ 2 * M ^ 2 / ((0 : ℝ) ^ 2 + M ^ 2) ^ 3 = b ^ 2 / M ^ 4 := by
          field_simp [hM0.ne'] <;> ring
        have h := schwinger_switched_gap_log_bound b ((2 * Real.pi / L) * (k : ℝ))
          M 0 T 0 hb hM0 (zero_le_one.trans hT) le_rfl (fun _ _ => abs_nonneg _)
          (hGap0.symm ▸ hGap)
          (u j k) (v j k) (hMode k hk) (hUnit k hk)
          (by simpa only [mul_zero, add_zero] using hPrep k hk)
        exact h.1
      have hMaj := (schwinger_switched_transverse_cell_majorant b m L T n hb hm hL hT).2 x bins
        (u j) (v j) hM1 hGap hMode hUnit hPrep
      exact ⟨mul_nonneg hFactor hSum0, (mul_le_of_le_one_left hSum0 hFactor1).trans hMaj⟩
    · simp only [hj, if_false, le_refl, true_and]
      dsimp only [F, C]
      positivity
  have hInt : IntegrableOn loss (S R') := hF.integrableOn.mono'
    hMeas.aestronglyMeasurable ((ae_restrict_mem (hS R')).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hPoint x hx).1]
      exact (hPoint x hx).2)
  exact ⟨hInt, (setIntegral_mono_on hInt hF.integrableOn (hS R')
    (fun x hx => (hPoint x hx).2)).trans_lt (hK R' ((le_max_left _ _).trans hRR))⟩

end Coelestis.QuantumFieldTheory
