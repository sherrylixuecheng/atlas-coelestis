import Coelestis.QuantumFieldTheory.SchwingerDiracScattering

/-!
# Survival in the switching bands of a finite Schwinger pulse (QF-25)

For one normalized Dirac mode with linear kinetic momentum p(t) and
positive transverse mass M, write q for its instantaneous positive-energy
weight. The Dirac terms in q' cancel. Resolving the remaining Bloch-vector
component perpendicular to the Hamiltonian gives the factor √(q(1−q)).
The inequality is integrated in the angle arcsin(2q−1), regularized at
the endpoints. A mode prepared in the negative-energy state has a
quantitative no-pair floor whenever at least one switching endpoint is
on the stated bounded side of the crossing. Integer lattice counts then
bound the total logarithmic loss in the two fixed-width switching bands.

The finite constant pulse has the switch-on and switch-off convention of
Gavrilov and Gitman, Phys. Rev. D 53, 7162 (1996), Sec. III A,
arXiv:hep-th/9603152. The angle estimate here is a direct consequence
of the two-level Dirac equation.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The instantaneous positive-energy weight changes at most at the
rotation rate of the energy basis times √(q(1−q)). -/
theorem schwinger_energy_weight_angular_deriv_bound_nonneg (b k M : ℝ) (hb : 0 ≤ b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ q t ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) *
        Real.sqrt (q t * (1 - q t)) := by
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
    field_simp [(hE t).ne'] <;> ring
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
  have hq1 : q t ≤ 1 := by nlinarith [sq_nonneg (K / E t)]
  have hprod : 0 ≤ q t * (1 - q t) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hKbound : |K / E t| ≤ 2 * Real.sqrt (q t * (1 - q t)) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hprod, hqEq]
    nlinarith only [hScaled]
  have hcoef : 0 ≤ b * M / (2 * E t ^ 2) := by positivity
  refine ⟨hqD.differentiableAt, ⟨hq0, hq1⟩, ?_⟩
  change |deriv q t| ≤ (b * M / (p t ^ 2 + M ^ 2)) * Real.sqrt (q t * (1 - q t))
  rw [hqD.deriv]
  calc
    _ = (b * M / (2 * E t ^ 2)) * |K / E t| := by
      rw [show b * M * K / (2 * E t ^ 3) = (b * M / (2 * E t ^ 2)) * (K / E t) by
        field_simp [(hE t).ne'], abs_mul, abs_of_nonneg hcoef]
    _ ≤ (b * M / (2 * E t ^ 2)) * (2 * Real.sqrt (q t * (1 - q t))) :=
      mul_le_mul_of_nonneg_left hKbound hcoef
    _ = _ := by rw [← hE2]; ring

/-- The angular derivative estimate for a positive slope. -/
theorem schwinger_energy_weight_angular_deriv_bound (b k M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ q t ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) *
        Real.sqrt (q t * (1 - q t)) := by
  exact schwinger_energy_weight_angular_deriv_bound_nonneg b k M hb.le hM u v hMode hNorm t

/-- The integrated angle of the occupation is bounded by the change
of the energy-frame angle, including initial or final pure states. -/
theorem schwinger_energy_weight_angle_bound_nonneg (b k M s t : ℝ)
    (hb : 0 ≤ b) (hM : 0 < M) (hst : s ≤ t)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    Real.arcsin (2 * q t - 1) - Real.arcsin (2 * q s - 1) ≤
      Real.arctan ((k + b * t) / M) - Real.arctan ((k + b * s) / M) := by
  dsimp only
  let p (x : ℝ) := k + b * x
  let q (x : ℝ) := schwingerPositiveEnergyWeight (p x) M (u x) (v x)
  let F (x : ℝ) := Real.arctan (p x / M)
  let w (x : ℝ) := b * M / (p x ^ 2 + M ^ 2)
  have hQ (x : ℝ) :=
    schwinger_energy_weight_angular_deriv_bound_nonneg b k M hb hM u v hMode hNorm x
  have hF (x : ℝ) : HasDerivAt F (w x) x := by
    have hp : HasDerivAt p b x := by
      simpa [p] using ((hasDerivAt_id' x).const_mul b).const_add k
    refine (hp.div_const M).arctan.congr_deriv ?_
    change 1 / (1 + (p x / M) ^ 2) * (b / M) = _
    have hpM : 0 < p x ^ 2 + M ^ 2 := by positivity
    dsimp only [w]
    rw [show 1 + (p x / M) ^ 2 = (p x ^ 2 + M ^ 2) / M ^ 2 by
      field_simp [hM.ne'] <;> ring]
    field_simp [hM.ne', hpM.ne'] <;> ring
  have hRegularized (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      Real.arcsin ((2 * q t - 1) * ρ) - Real.arcsin ((2 * q s - 1) * ρ) ≤ F t - F s := by
    let z (x : ℝ) := (2 * q x - 1) * ρ
    let G (x : ℝ) := F x - Real.arcsin (z x)
    have hZ (x : ℝ) : |z x| < 1 := by
      have hq : q x ∈ Set.Icc (0 : ℝ) 1 := (hQ x).2.1
      have hAbs : |2 * q x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      rw [show z x = (2 * q x - 1) * ρ from rfl, abs_mul, abs_of_pos hρ]
      exact ((mul_le_mul_of_nonneg_right hAbs hρ.le).trans_eq (one_mul ρ)).trans_lt hρ₁
    have hGd (x : ℝ) : HasDerivAt G
        (w x - (1 / Real.sqrt (1 - z x ^ 2)) * ((2 * deriv q x) * ρ)) x := by
      have hzd : HasDerivAt z ((2 * deriv q x) * ρ) x :=
        ((((hQ x).1.hasDerivAt).const_mul 2).sub_const 1).mul_const ρ
      have hz := abs_lt.mp (hZ x)
      exact (hF x).sub ((Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne).comp x hzd)
    have hGmono : MonotoneOn G (Set.Icc s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hGd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hGd x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hGd x).deriv]
        apply sub_nonneg.mpr
        let S := Real.sqrt (q x * (1 - q x))
        let R := Real.sqrt (1 - z x ^ 2)
        have hz := abs_lt.mp (hZ x)
        have hNeg : 0 < 1 - z x := by linarith only [hz.2]
        have hPos : 0 < 1 + z x := by linarith only [hz.1]
        have hRad : 0 < 1 - z x ^ 2 := by nlinarith only [mul_pos hNeg hPos]
        have hR : 0 < R := Real.sqrt_pos.2 hRad
        have hq : q x ∈ Set.Icc (0 : ℝ) 1 := (hQ x).2.1
        have hS2 : S ^ 2 = q x * (1 - q x) :=
          Real.sq_sqrt (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))
        have hAngleSq : (2 * S * ρ) ^ 2 + z x ^ 2 = ρ ^ 2 := by
          dsimp only [z]
          rw [mul_pow, mul_pow, mul_pow, hS2]
          ring
        have hNum : 2 * S * ρ ≤ R := by
          apply (sq_le_sq₀ (by dsimp [S]; positivity) hR.le).mp
          rw [show R ^ 2 = 1 - z x ^ 2 from Real.sq_sqrt hRad.le]
          nlinarith [mul_nonneg (sub_nonneg.mpr hρ₁.le) (add_nonneg one_pos.le hρ.le)]
        have hd : deriv q x ≤ w x * S := (le_abs_self _).trans (hQ x).2.2
        change (1 / R) * ((2 * deriv q x) * ρ) ≤ w x
        calc
          _ ≤ (1 / R) * ((2 * (w x * S)) * ρ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hρ.le)
              (by positivity)
          _ = w x * ((2 * S * ρ) / R) := by ring
          _ ≤ w x := mul_le_of_le_one_right (by dsimp [w]; positivity) ((div_le_one hR).2 hNum)
    have hMono := hGmono (show s ∈ Set.Icc s t from ⟨le_rfl, hst⟩)
      (show t ∈ Set.Icc s t from ⟨hst, le_rfl⟩) hst
    dsimp only [G, z] at hMono
    linarith
  let ρ (n : ℕ) := 1 - ((n : ℝ) + 2)⁻¹
  have hρ (n : ℕ) : 0 < ρ n ∧ ρ n < 1 := by
    have hn : 0 < (n : ℝ) + 2 := by positivity
    have hv : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one hn]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_pos.2 hv, sub_lt_self _ (inv_pos.mpr hn)⟩
  have hρLim : Tendsto ρ atTop (𝓝 1) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    simpa only [ρ, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hNat)
  have hlim : Tendsto (fun n => Real.arcsin ((2 * q t - 1) * ρ n) -
        Real.arcsin ((2 * q s - 1) * ρ n)) atTop
      (𝓝 (Real.arcsin (2 * q t - 1) - Real.arcsin (2 * q s - 1))) := by
    simpa only [mul_one] using
      (hρLim.const_mul (2 * q t - 1)).arcsin.sub (hρLim.const_mul (2 * q s - 1)).arcsin
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hRegularized (ρ n) (hρ n).1 (hρ n).2)

/-- The integrated angle estimate for a positive slope. -/
theorem schwinger_energy_weight_angle_bound (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    Real.arcsin (2 * q t - 1) - Real.arcsin (2 * q s - 1) ≤
      Real.arctan ((k + b * t) / M) - Real.arctan ((k + b * s) / M) := by
  exact schwinger_energy_weight_angle_bound_nonneg b k M s t hb.le hM hst u v hMode hNorm

/-- One bounded endpoint suffices for a positive no-pair floor and
a finite logarithmic loss after negative-energy preparation. -/
theorem schwinger_switch_edge_log_loss_bound (b k M s t P : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hP : 0 ≤ P)
    (hEdge : -P ≤ k + b * s ∨ k + b * t ≤ P)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    let δ := (1 - Real.sin (Real.arctan (P / M))) / 2
    0 < δ ∧ δ ≤ 1 - q ∧ 0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ -Real.log δ := by
  dsimp only
  let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
  let θ := Real.arctan (P / M)
  let δ := (1 - Real.sin θ) / 2
  have hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hθlt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    (schwinger_energy_weight_angular_deriv_bound b k M hb hM u v hMode hNorm t).2.1
  have hArc := schwinger_energy_weight_angle_bound b k M s t hb hM hst u v hMode hNorm
  dsimp only at hArc
  rw [hPrepare, mul_zero, zero_sub, Real.arcsin_neg_one] at hArc
  change Real.arcsin (2 * q - 1) - -(Real.pi / 2) ≤ _ at hArc
  have hRange : Real.arctan ((k + b * t) / M) - Real.arctan ((k + b * s) / M) ≤
      Real.pi / 2 + θ := by
    rcases hEdge with hStart | hEnd
    · have hh := Real.arctan_mono (div_le_div_of_nonneg_right hStart hM.le)
      rw [neg_div, Real.arctan_neg] at hh
      linarith [Real.arctan_lt_pi_div_two ((k + b * t) / M)]
    · have hh := Real.arctan_mono (div_le_div_of_nonneg_right hEnd hM.le)
      linarith [Real.neg_pi_div_two_lt_arctan ((k + b * s) / M)]
  have hθBound : Real.arcsin (2 * q - 1) ≤ θ := by linarith
  have hSin := Real.strictMonoOn_sin.monotoneOn
    (show Real.arcsin (2 * q - 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩) hθ hθBound
  rw [Real.sin_arcsin (by linarith [hq.1]) (by linarith [hq.2])] at hSin
  have hδq : δ ≤ 1 - q := by dsimp [δ]; linarith
  have hδ : 0 < δ := by
    have hh := Real.strictMonoOn_sin hθ
      (show Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], le_rfl⟩) hθlt
    rw [Real.sin_pi_div_two] at hh
    dsimp [δ]
    linarith
  have hqPos : 0 < 1 - q := hδ.trans_le hδq
  refine ⟨hδ, hδq, neg_nonneg.mpr (Real.log_nonpos hqPos.le (by linarith [hq.1])), ?_⟩
  exact neg_le_neg (Real.strictMonoOn_log.monotoneOn hδ hqPos hδq)

/-- Periodic longitudinal box modes whose kinetic momentum at one
of the switches is in the closed band of radius P about zero. -/
noncomputable def schwingerSwitchEdgeBins (b L T P : ℝ) : Finset ℤ :=
  let Δ := 2 * Real.pi / L
  Finset.Icc ⌈(-P) / Δ⌉ ⌊P / Δ⌋ ∪
    Finset.Icc ⌈(-P - b * T) / Δ⌉ ⌊(P - b * T) / Δ⌋

/-- The fixed-width switching bands together have at most their total
momentum length divided by the lattice spacing plus two modes. -/
theorem schwinger_switch_edge_count (b L T P : ℝ) (hL : 0 < L) (hP : 0 ≤ P) :
    ((schwingerSwitchEdgeBins b L T P).card : ℝ) ≤ 2 * (P * L / Real.pi + 1) := by
  classical
  let Δ := 2 * Real.pi / L
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hOne (a c : ℝ) (hac : a ≤ c) :
      ((Finset.Icc ⌈a / Δ⌉ ⌊c / Δ⌋).card : ℝ) ≤ (c - a) / Δ + 1 := by
    let l : ℤ := ⌈a / Δ⌉
    let u : ℤ := ⌊c / Δ⌋
    change ((Finset.Icc l u).card : ℝ) ≤ _
    by_cases h : l ≤ u + 1
    · have hcard : ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
        exact_mod_cast Int.card_Icc_of_le l u h
      rw [hcard, sub_div]
      linarith [Int.floor_le (c / Δ), Int.le_ceil (a / Δ)]
    · have hu : u < l := by omega
      have hempty : Finset.Icc l u = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact (not_lt_of_ge (hj'.1.trans hj'.2)) hu
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg (div_nonneg (sub_nonneg.mpr hac) hΔ.le) one_pos.le
  let start := Finset.Icc ⌈(-P) / Δ⌉ ⌊P / Δ⌋
  let stop := Finset.Icc ⌈(-P - b * T) / Δ⌉ ⌊(P - b * T) / Δ⌋
  have hstart := hOne (-P) P (by linarith)
  have hstop := hOne (-P - b * T) (P - b * T) (by linarith)
  have hArithmetic (x : ℝ) : (P - x - (-P - x)) / Δ + 1 = P * L / Real.pi + 1 := by
    dsimp [Δ]
    field_simp [hL.ne', Real.pi_ne_zero]
    <;> ring
  have hs : (start.card : ℝ) ≤ P * L / Real.pi + 1 := by
    change (start.card : ℝ) ≤ _ at hstart
    rw [← hArithmetic 0]
    simpa only [sub_zero] using hstart
  have ht : (stop.card : ℝ) ≤ P * L / Real.pi + 1 := by
    simpa only [stop, hArithmetic] using hstop
  have hu : ((start ∪ stop).card : ℝ) ≤ (start.card : ℝ) + (stop.card : ℝ) := by
    exact_mod_cast Finset.card_union_le start stop
  change ((start ∪ stop).card : ℝ) ≤ _
  linarith

/-- The two fixed-width switching bands have bounded total physical
logarithmic loss per unit longitudinal length and pulse duration. -/
theorem schwinger_switch_edge_box_log_loss_bound (b M L T P : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T) (hP : 0 ≤ P)
    (u v : ℤ → ℝ → ℂ)
    (hMode : ∀ j ∈ schwingerSwitchEdgeBins b L T P,
      IsSchwingerDiracMode b ((2 * Real.pi / L) * (j : ℝ)) M (u j) (v j))
    (hNorm : ∀ j ∈ schwingerSwitchEdgeBins b L T P, ∀ x,
      Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j ∈ schwingerSwitchEdgeBins b L T P,
      schwingerPositiveEnergyWeight ((2 * Real.pi / L) * (j : ℝ)) M (u j 0) (v j 0) = 0) :
    let q := fun j : ℤ => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L) * (j : ℝ) + b * T) M (u j T) (v j T)
    0 ≤ (∑ j ∈ schwingerSwitchEdgeBins b L T P, -Real.log (1 - q j)) / (L * T) ∧
    (∑ j ∈ schwingerSwitchEdgeBins b L T P, -Real.log (1 - q j)) / (L * T) ≤
      2 * (P * L / Real.pi + 1) * (3 + 2 * P / M) / (L * T) := by
  dsimp only
  classical
  let Δ := 2 * Real.pi / L
  let bins := schwingerSwitchEdgeBins b L T P
  let q (j : ℤ) := schwingerPositiveEnergyWeight (Δ * (j : ℝ) + b * T) M (u j T) (v j T)
  let x := P / M
  let R := Real.sqrt (1 + x ^ 2)
  let δ := (1 - Real.sin (Real.arctan x)) / 2
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hx : 0 ≤ x := div_nonneg hP hM.le
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hROrder : R ≤ 1 + x := by
    apply (sq_le_sq₀ hR.le (by positivity)).mp
    nlinarith
  have hδEq : δ = (2 * R * (R + x))⁻¹ := by
    dsimp only [δ]
    rw [Real.sin_arctan]
    change (1 - x / R) / 2 = _
    have hsum : 0 < R + x := add_pos_of_pos_of_nonneg hR hx
    have hProd : (R - x) * (R + x) = 1 := by nlinarith only [hR2]
    calc
      _ = (R - x) / (2 * R) := by field_simp [hR.ne']
      _ = ((R - x) * (R + x)) / (2 * R * (R + x)) := by
        field_simp [hR.ne', hsum.ne']
      _ = _ := by rw [hProd, one_div]
  have hInv : 0 < 2 * R * (R + x) := by positivity
  have hLogBound : -Real.log δ ≤ 3 + 2 * x := by
    rw [hδEq, Real.log_inv, neg_neg]
    have hRR : 2 * R * (R + x) ≤ 4 * (1 + x) ^ 2 := calc
      _ ≤ (2 * (1 + x)) * (2 * (1 + x)) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
    have hLog : Real.log (2 * R * (R + x)) ≤ Real.log (4 * (1 + x) ^ 2) :=
      Real.strictMonoOn_log.monotoneOn (show 2 * R * (R + x) ∈ Set.Ioi 0 from hInv)
        (show 4 * (1 + x) ^ 2 ∈ Set.Ioi 0 from by exact Set.mem_Ioi.mpr (by positivity)) hRR
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_pow] at hLog
    have hFour : Real.log (4 : ℝ) ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at h ⊢
      exact h
    have hOne : Real.log (1 + x) ≤ x := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)
      linarith only [h]
    norm_num at hLog
    linarith only [hLog, hFour, hOne]
  have hEach (j : ℤ) (hj : j ∈ bins) :
      0 ≤ -Real.log (1 - q j) ∧ -Real.log (1 - q j) ≤ 3 + 2 * x := by
    have hedge : -P ≤ Δ * (j : ℝ) + b * 0 ∨ Δ * (j : ℝ) + b * T ≤ P := by
      change j ∈ Finset.Icc ⌈(-P) / Δ⌉ ⌊P / Δ⌋ ∪
        Finset.Icc ⌈(-P - b * T) / Δ⌉ ⌊(P - b * T) / Δ⌋ at hj
      rcases Finset.mem_union.mp hj with hs | ht
      · have hs' := Int.ceil_le.mp (Finset.mem_Icc.mp hs).1
        have hh := (div_le_iff₀ hΔ).mp hs'
        exact Or.inl (by simpa [mul_comm] using hh)
      · have ht' := Int.le_floor.mp (Finset.mem_Icc.mp ht).2
        have hh := (le_div_iff₀ hΔ).mp ht'
        rw [mul_comm (j : ℝ)] at hh
        exact Or.inr (by linarith)
    have hh := schwinger_switch_edge_log_loss_bound b (Δ * (j : ℝ)) M 0 T P
      hb hM hT.le hP hedge (u j) (v j) (hMode j hj) (hNorm j hj) (by simpa using hPrepare j hj)
    exact ⟨hh.2.2.1, hh.2.2.2.trans hLogBound⟩
  have hUpper : (∑ j ∈ bins, -Real.log (1 - q j)) ≤ 2 * (P * L / Real.pi + 1) * (3 + 2 * x) := by
    calc
      _ ≤ ∑ _j ∈ bins, (3 + 2 * x) := Finset.sum_le_sum fun j hj => (hEach j hj).2
      _ = (bins.card : ℝ) * (3 + 2 * x) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (schwinger_switch_edge_count b L T P hL hP) (by positivity)
  refine ⟨div_nonneg (Finset.sum_nonneg fun j hj => (hEach j hj).1) (by positivity), ?_⟩
  simpa only [x, bins, q, Δ, mul_div_assoc] using div_le_div_of_nonneg_right hUpper
    (show 0 ≤ L * T from by positivity)

/-- The switched-band loss vanishes even when the momentum radius
grows, provided its square is negligible relative to pulse duration. -/
theorem schwinger_switch_edge_box_log_loss_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T P : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hT : ∀ n, 0 < T n) (hP : ∀ n, 0 ≤ P n)
    (hGrowL : Tendsto L atTop atTop) (hGrowP : Tendsto P atTop atTop)
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (hThin : Tendsto (fun n => P n ^ 2 / T n) atTop (𝓝 0))
    (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) →
      schwingerPositiveEnergyWeight
        ((2 * Real.pi / L n) * (j : ℝ)) M (u n j 0) (v n j 0) = 0) :
    Tendsto (fun n => (∑ j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n),
      -Real.log (1 - schwingerPositiveEnergyWeight
        ((2 * Real.pi / L n) * (j : ℝ) + b * T n) M (u n j (T n)) (v n j (T n)))) /
      (L n * T n)) atTop (𝓝 0) := by
  have hPT : Tendsto (fun n => P n / T n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hThin
    filter_upwards [hGrowP.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hP n) (hT n).le)]
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (hP n) (sub_nonneg.mpr hn)]) (hT n).le
  have hPV : Tendsto (fun n => P n / (L n * T n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hPT
    filter_upwards [hGrowL.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hP n) (mul_nonneg (hL n).le (hT n).le))]
    exact div_le_div_of_nonneg_left (hP n) (hT n)
      (le_mul_of_one_le_left (hT n).le hn)
  have hInv : Tendsto (fun n => (L n * T n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hVolume
  have hBound : Tendsto (fun n => 2 * (P n * L n / Real.pi + 1) *
      (3 + 2 * P n / M) / (L n * T n)) atTop (𝓝 0) := by
    have hSum := (((hPT.const_mul (6 / Real.pi)).add
      (hThin.const_mul (4 / (Real.pi * M)))).add (hInv.const_mul (6 : ℝ))).add
      (hPV.const_mul (4 / M))
    simp only [mul_zero, add_zero] at hSum
    apply hSum.congr (fun n => ?_)
    field_simp [(hL n).ne', (hT n).ne', hM.ne', Real.pi_ne_zero]
    <;> ring
  refine squeeze_zero_norm (fun n => ?_) hBound
  obtain ⟨hNonneg, hUpper⟩ := schwinger_switch_edge_box_log_loss_bound
    b M (L n) (T n) (P n) hb hM (hL n) (hT n) (hP n) (u n) (v n)
    (hMode n) (hNorm n) (hPrepare n)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hNonneg] using hUpper

end Coelestis.QuantumFieldTheory
