import Coelestis.QuantumFieldTheory.SchwingerDiracScattering
import Coelestis.QuantumFieldTheory.SchwingerSwitchedEdgeBands

/-!
# Far noncrossing modes in a switched Schwinger pulse (QF-25)

The positive-energy weight q of a normalized Dirac solution is
measured in the instantaneous energy basis. Its derivative is due
entirely to the changing energy basis. If a prepared negative-energy
mode remains on one side of the avoided crossing, a comparison using
the endpoint momenta bounds its final positive-energy weight.
When the closest endpoint momentum is at least twice the transverse
mass, the no-pair probability has a uniform positive lower bound. In a
periodic box the resulting inverse-square estimates sum to a bound
independent of the number of retained far noncrossing modes.
The analysis concerns one transverse channel and a homogeneous
constant-sweep pulse, with preparation and measurement at its endpoints.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- A uniform instantaneous-energy change bound for a normalized
constant-sweep Dirac mode. -/
theorem schwinger_energy_weight_deriv_bound (b k M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ 0 ≤ q t ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) * Real.sqrt (q t) := by
  dsimp only
  let p (x : ℝ) := k + b * x
  let E (x : ℝ) := Real.sqrt (p x ^ 2 + M ^ 2)
  let A (x : ℝ) := Complex.normSq (u x)
  let B (x : ℝ) := Complex.normSq (v x)
  let D (x : ℝ) := A x - B x
  let C (x : ℝ) := (starRingEnd ℂ (u x) * v x).re
  let W := (starRingEnd ℂ (u t) * v t).im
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
  have hBloch : D t ^ 2 + 4 * C t ^ 2 ≤ 1 := by
    calc
      _ = (A t + B t) ^ 2 - 4 * W ^ 2 := by
        simp only [D, A, B, C, W, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      _ ≤ 1 := by
        have hAB : A t + B t = 1 := hNorm t
        rw [hAB]
        nlinarith
  have hJK : J ^ 2 + K ^ 2 ≤ E t ^ 2 := by
    calc
      _ = (p t ^ 2 + M ^ 2) * (D t ^ 2 + 4 * C t ^ 2) := by dsimp [J, K]; ring
      _ ≤ _ := by rw [hE2]; simpa using mul_le_mul_of_nonneg_left hBloch (hrad t).le
  have hScaled : (J / E t) ^ 2 + (K / E t) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity : 0 < E t ^ 2), one_mul]
    exact hJK
  have hqEq : q t = (1 + J / E t) / 2 := hqFormula t
  have hq0 : 0 ≤ q t := by nlinarith [sq_nonneg (K / E t)]
  have hKbound : |K / E t| ≤ 2 * Real.sqrt (q t) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hq0]
    nlinarith [sq_nonneg (1 + J / E t)]
  have hcoef : 0 ≤ b * M / (2 * E t ^ 2) := by positivity
  refine ⟨hqD.differentiableAt, hq0, ?_⟩
  change |deriv q t| ≤ (b * M / (p t ^ 2 + M ^ 2)) * Real.sqrt (q t)
  rw [hqD.deriv]
  calc
    _ = (b * M / (2 * E t ^ 2)) * |K / E t| := by
      rw [show b * M * K / (2 * E t ^ 3) = (b * M / (2 * E t ^ 2)) * (K / E t) by
        field_simp [(hE t).ne'], abs_mul, abs_of_nonneg hcoef]
    _ ≤ (b * M / (2 * E t ^ 2)) * (2 * Real.sqrt (q t)) :=
      mul_le_mul_of_nonneg_left hKbound hcoef
    _ = _ := by rw [← hE2]; ring

/-- The energy weight of any normalized Dirac solution changes by at most
the inverse-momentum variation on an interval without a crossing. -/
theorem schwinger_noncrossing_weight_drift (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (hSide : 0 < k + b * s ∨ k + b * t < 0)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    |schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) -
      schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s)| ≤
      M / (k + b * s) - M / (k + b * t) := by
  let p (x : ℝ) := k + b * x
  let q (x : ℝ) := schwingerPositiveEnergyWeight (p x) M (u x) (v x)
  let F (x : ℝ) := -(M / p x)
  have hp : Monotone p := fun _ _ hxy => by
    simpa only [p, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hxy hb.le) k
  have hp0 (x : ℝ) (hx : x ∈ Set.Icc s t) : p x ≠ 0 := by
    rcases hSide with h | h
    · exact (h.trans_le (hp hx.1)).ne'
    · exact ((hp hx.2).trans_lt h).ne
  have hQ (x : ℝ) :=
    schwinger_energy_weight_angular_deriv_bound b k M hb hM u v hMode hNorm x
  have hBound (x : ℝ) (hx : x ∈ Set.Icc s t) :
      |deriv q x| ≤ b * M / p x ^ 2 := by
    have hqx := (hQ x).2.1
    have hRoot : Real.sqrt (q x * (1 - q x)) ≤ 1 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      rw [Real.sq_sqrt (mul_nonneg hqx.1 (sub_nonneg.mpr hqx.2)), one_pow]
      nlinarith only [sq_nonneg (q x), hqx.2]
    calc
      _ ≤ (b * M / (p x ^ 2 + M ^ 2)) * Real.sqrt (q x * (1 - q x)) := (hQ x).2.2
      _ ≤ b * M / (p x ^ 2 + M ^ 2) := mul_le_of_le_one_right (by positivity) hRoot
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero (hp0 x hx))
        (le_add_of_nonneg_right (sq_nonneg M))
  have hFd (x : ℝ) (hx : x ∈ Set.Icc s t) : HasDerivAt F (b * M / p x ^ 2) x := by
    have hd : HasDerivAt p b x := by simpa [p] using ((hasDerivAt_id' x).const_mul b).const_add k
    exact (((hasDerivAt_const x M).div hd (hp0 x hx)).neg).congr_deriv (by ring)
  have hMinus : MonotoneOn (fun x => F x - q x) (Set.Icc s t) := by
    have hd (x : ℝ) (hx : x ∈ Set.Icc s t) :
        HasDerivAt (fun y => F y - q y) (b * M / p x ^ 2 - deriv q x) x :=
      (hFd x hx).sub (hQ x).1.hasDerivAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr ((le_abs_self _).trans (hBound x (interior_subset hx)))
  have hPlus : MonotoneOn (fun x => F x + q x) (Set.Icc s t) := by
    have hd (x : ℝ) (hx : x ∈ Set.Icc s t) :
        HasDerivAt (fun y => F y + q y) (b * M / p x ^ 2 + deriv q x) x :=
      (hFd x hx).add (hQ x).1.hasDerivAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      have h := (neg_le_abs (deriv q x)).trans (hBound x (interior_subset hx))
      linarith only [h]
  have hs : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  have hp' := hPlus hs ht hst
  have hm' := hMinus hs ht hst
  change |q t - q s| ≤ M / p s - M / p t
  dsimp only [F] at hp' hm'
  exact abs_le.mpr ⟨by linarith only [hp'], by linarith only [hm']⟩

/-- For a mode prepared at zero positive-energy weight, an interval
without a crossing bounds the final weight by the squared inverse
momentum variation. The sign hypotheses require one endpoint on
the positive side or the other endpoint on the negative side. -/
theorem schwinger_noncrossing_energy_weight_bound (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (hSide : 0 < k + b * s ∨ k + b * t < 0)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) ≤
      (M / (k + b * s) - M / (k + b * t)) ^ 2 := by
  let p (x : ℝ) := k + b * x
  let q (x : ℝ) := schwingerPositiveEnergyWeight (p x) M (u x) (v x)
  have hQ (x : ℝ) := schwinger_energy_weight_deriv_bound b k M hb hM u v hMode hNorm x
  have hp : Monotone p := fun x y hxy => add_le_add_right (mul_le_mul_of_nonneg_left hxy hb.le) k
  have hp0 (x : ℝ) (hx : x ∈ Set.Icc s t) : p x ≠ 0 := by
    rcases hSide with h | h
    · exact (h.trans_le (hp hx.1)).ne'
    · exact ((hp hx.2).trans_lt h).ne
  obtain ⟨r, hr, hMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s, le_rfl, hst⟩ (fun x _ => (hQ x).1.continuousAt.continuousWithinAt)
  let Q := Real.sqrt (q r)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ2 : Q ^ 2 = q r := Real.sq_sqrt (hQ r).2.1
  let F (x : ℝ) := -(M / p x) * Q - q x
  have hFd (x : ℝ) (hx : x ∈ Set.Icc s t) :
      HasDerivAt F ((b * M / p x ^ 2) * Q - deriv q x) x := by
    have hd : HasDerivAt p b x := by simpa [p] using ((hasDerivAt_id' x).const_mul b).const_add k
    have hq := (hQ x).1.hasDerivAt
    refine ((((hasDerivAt_const x M).div hd (hp0 x hx)).neg.mul_const Q).sub hq).congr_deriv ?_
    ring
  have hF : MonotoneOn F (Set.Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hFd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hFd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hFd x hx').deriv]
      apply sub_nonneg.mpr
      have hroot : Real.sqrt (q x) ≤ Q := Real.sqrt_le_sqrt (hMax hx')
      calc
        _ ≤ |deriv q x| := le_abs_self _
        _ ≤ (b * M / (p x ^ 2 + M ^ 2)) * Real.sqrt (q x) := (hQ x).2.2
        _ ≤ (b * M / p x ^ 2) * Q :=
          mul_le_mul
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero (hp0 x hx')) (le_add_of_nonneg_right (sq_nonneg M)))
            hroot (Real.sqrt_nonneg _) (by positivity)
  have hPos (x y : ℝ) (hx : x ∈ Set.Icc s t) (hy : y ∈ Set.Icc s t) (hxy : x ≤ y) :
      0 ≤ M / p x - M / p y := by
    have hprod : 0 < p x * p y := by
      rcases hSide with h | h
      · exact mul_pos (h.trans_le (hp hx.1)) (h.trans_le (hp hy.1))
      · exact mul_pos_of_neg_of_neg ((hp hx.2).trans_lt h) ((hp hy.2).trans_lt h)
    rw [div_sub_div _ _ (hp0 x hx) (hp0 y hy)]
    exact div_nonneg (by
      rw [mul_comm (p x) M, ← mul_sub]
      exact mul_nonneg hM.le (sub_nonneg.mpr (hp hxy))) hprod.le
  have hs : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  have hStart : q s = 0 := hPrepare
  have hMaxBound : q r ≤ (M / p s - M / p t) * Q := by
    calc
      _ ≤ (M / p s - M / p r) * Q := by
        have hh := hF hs hr hr.1
        dsimp only [F] at hh
        rw [hStart] at hh
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hPos r t hr ht hr.2]) hQ0
  have hTotal : 0 ≤ M / p s - M / p t := hPos s t hs ht hst
  have hQbound : Q ≤ M / p s - M / p t := by
    by_contra! h
    have hpos : 0 < Q := hTotal.trans_lt h
    exact (not_lt_of_ge hMaxBound) (by rw [← hQ2, pow_two]; exact mul_lt_mul_of_pos_right h hpos)
  change q t ≤ (M / p s - M / p t) ^ 2
  calc
    q t ≤ q r := hMax ht
    _ = Q ^ 2 := hQ2.symm
    _ ≤ _ := (sq_le_sq₀ hQ0 hTotal).mpr hQbound

/-- Far noncrossing modes have positive no-pair weight and a logarithmic
loss bounded by inverse squared distance from the crossing. -/
theorem schwinger_noncrossing_log_loss_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 2 * M ≤ d)
    (hSide : d ≤ k + b * s ∨ k + b * t ≤ -d)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    3 / 4 ≤ 1 - q ∧ 0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ 2 * (M / d) ^ 2 := by
  dsimp only
  let p (x : ℝ) := k + b * x
  let q := schwingerPositiveEnergyWeight (p t) M (u t) (v t)
  have hd0 : 0 < d := (by positivity : 0 < 2 * M).trans_le hd
  have hpOrd : p s ≤ p t := add_le_add_right (mul_le_mul_of_nonneg_left hst hb.le) k
  have hSide' : 0 < p s ∨ p t < 0 :=
    hSide.imp (hd0.trans_le ·) (fun hh => hh.trans_lt (neg_lt_zero.mpr hd0))
  have hBound := schwinger_noncrossing_energy_weight_bound b k M s t hb hM hst hSide' u v hMode hNorm hPrepare
  have hDiff (hp₀ : d ≤ p s ∨ p t ≤ -d) : |M / p s - M / p t| ≤ M / d := by
    rcases hp₀ with h | h
    · have hps := hd0.trans_le h
      have hpt := hps.trans_le hpOrd
      have hOrd := div_le_div_of_nonneg_left hM.le hps hpOrd
      rw [abs_of_nonneg (sub_nonneg.mpr hOrd)]
      exact (sub_le_self _ (div_nonneg hM.le hpt.le)).trans (div_le_div_of_nonneg_left hM.le hd0 h)
    · have hpt : 0 < -p t := by linarith
      have hps : 0 < -p s := by linarith
      have hdt : d ≤ -p t := by linarith
      have hOrder : -p t ≤ -p s := neg_le_neg hpOrd
      have hOrd := div_le_div_of_nonneg_left hM.le hpt hOrder
      rw [show M / p s - M / p t = M / (-p t) - M / (-p s) by simp [div_neg, sub_eq_add_neg, add_comm],
        abs_of_nonneg (sub_nonneg.mpr hOrd)]
      exact (sub_le_self _ (div_nonneg hM.le hps.le)).trans (div_le_div_of_nonneg_left hM.le hd0 hdt)
  have hq : q ≤ (M / d) ^ 2 := hBound.trans (by
    rw [← sq_abs (M / p s - M / p t)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hDiff hSide))
  have hq0 : 0 ≤ q := (schwinger_energy_weight_deriv_bound b k M hb hM u v hMode hNorm t).2.1
  have hHalf : M / d ≤ 1 / 2 := (div_le_iff₀ hd0).mpr (by linarith)
  have hQuarter : q ≤ 1 / 4 := hq.trans (by
    convert (sq_le_sq₀ (by positivity : 0 ≤ M / d) (by norm_num : 0 ≤ (1 / 2 : ℝ))).mpr hHalf using 1
    norm_num)
  have hp0 : 0 < 1 - q := by linarith
  change 3 / 4 ≤ 1 - q ∧ 0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ _
  refine ⟨by linarith, neg_nonneg.mpr (Real.log_nonpos hp0.le (by linarith)), ?_⟩
  have hInv : 0 < (1 - q)⁻¹ := inv_pos.mpr hp0
  calc
    _ = Real.log ((1 - q)⁻¹) := (Real.log_inv _).symm
    _ ≤ (1 - q)⁻¹ - 1 := Real.log_le_sub_one_of_pos hInv
    _ = q / (1 - q) := by field_simp [hp0.ne']; ring
    _ ≤ 2 * q := by
      apply (div_le_iff₀ hp0).mpr
      nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - 2 * q by linarith)]
    _ ≤ _ := by linarith

/-- A finite set of successively spaced longitudinal modes in either far
noncrossing tail has a normalized logarithmic loss bounded independently
of the number of retained modes. In a periodic box the spacing is 2π/L.
The bound vanishes as both duration and longitudinal spacetime volume grow. -/
theorem schwinger_noncrossing_box_log_loss_bound (b M L T d : ℝ) (N : ℕ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T) (hd : 2 * M ≤ d)
    (k : ℕ → ℝ) (u v : ℕ → ℝ → ℂ)
    (hSide : (∀ j < N, d + 2 * Real.pi / L * (j : ℝ) ≤ k j) ∨
      (∀ j < N, k j + b * T ≤ -(d + 2 * Real.pi / L * (j : ℝ))))
    (hMode : ∀ j < N, IsSchwingerDiracMode b (k j) M (u j) (v j))
    (hNorm : ∀ j < N, ∀ x, Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j < N, schwingerPositiveEnergyWeight (k j) M (u j 0) (v j 0) = 0) :
    let q := fun j => schwingerPositiveEnergyWeight (k j + b * T) M (u j T) (v j T)
    0 ≤ (∑ j ∈ Finset.range N, -Real.log (1 - q j)) / (L * T) ∧
    (∑ j ∈ Finset.range N, -Real.log (1 - q j)) / (L * T) ≤
      2 * M ^ 2 * (1 / (d ^ 2 * (L * T)) + 1 / (2 * Real.pi * d * T)) := by
  dsimp only
  let Δ := 2 * Real.pi / L
  let P (j : ℕ) := d + Δ * (j : ℝ)
  let loss (j : ℕ) := -Real.log (1 - schwingerPositiveEnergyWeight (k j + b * T) M (u j T) (v j T))
  have hd0 : 0 < d := (by positivity : 0 < 2 * M).trans_le hd
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hPd (j : ℕ) : d ≤ P j := le_add_of_nonneg_right (by positivity)
  have hP (j : ℕ) : 0 < P j := hd0.trans_le (hPd j)
  have hStep (j : ℕ) : P (j + 1) = P j + Δ := by
    simp [P, Nat.cast_add, mul_add, add_assoc]
  have hLoss (j : ℕ) (hj : j < N) : 0 ≤ loss j ∧ loss j ≤ 2 * (M / P j) ^ 2 := by
    have hSide' : P j ≤ k j + b * 0 ∨ k j + b * T ≤ -P j :=
      hSide.imp (fun h => by simpa using h j hj) (fun h => h j hj)
    exact (schwinger_noncrossing_log_loss_bound b (k j) M 0 T (P j) hb hM hT.le
      (hd.trans (hPd j)) hSide' (u j) (v j) (hMode j hj) (hNorm j hj)
      (by simpa using hPrepare j hj)).2
  refine ⟨div_nonneg (Finset.sum_nonneg fun j hj => (hLoss j (Finset.mem_range.mp hj)).1)
    (mul_nonneg hL.le hT.le), ?_⟩
  have hTel (n : ℕ) :
      (∑ j ∈ Finset.range n, (1 / P j - 1 / P (j + 1))) = 1 / d - 1 / P n := by
    induction n with
    | zero => simp [P]
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hWeight (j : ℕ) :
      1 / P j ^ 2 ≤ ((d + Δ) / (d * Δ)) * (1 / P j - 1 / P (j + 1)) := by
    rw [hStep, show (d + Δ) / (d * Δ) * (1 / P j - 1 / (P j + Δ)) =
      (d + Δ) / (d * P j * (P j + Δ)) by
      field_simp [hd0.ne', hΔ.ne', (hP j).ne', (add_pos (hP j) hΔ).ne']
      ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg (hP j).le hΔ.le) (sub_nonneg.mpr (hPd j))]
  have hMass : 0 ≤ 2 * M ^ 2 := by positivity
  have hScale : 0 ≤ (d + Δ) / (d * Δ) := by positivity
  have hSum : (∑ j ∈ Finset.range N, loss j) ≤ 2 * M ^ 2 * ((d + Δ) / (d * Δ) * (1 / d)) := by
    calc
      _ ≤ 2 * M ^ 2 * ((d + Δ) / (d * Δ) * (1 / d - 1 / P N)) := by
        rw [← hTel, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => (hLoss j (Finset.mem_range.mp hj)).2.trans ?_
        calc
          2 * (M / P j) ^ 2 = (2 * M ^ 2) * (1 / P j ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight j) hMass
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hScale) hMass
  calc
    _ ≤ (2 * M ^ 2 * ((d + Δ) / (d * Δ) * (1 / d))) / (L * T) :=
      div_le_div_of_nonneg_right hSum (mul_nonneg hL.le hT.le)
    _ = _ := by
      dsimp [Δ]
      field_simp [hL.ne', hT.ne', hd0.ne', Real.pi_ne_zero]
      <;> ring

end Coelestis.QuantumFieldTheory
