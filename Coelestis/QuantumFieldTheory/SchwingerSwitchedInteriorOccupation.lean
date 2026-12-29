import Coelestis.QuantumFieldTheory.SchwingerSwitchedInteriorBox
import Coelestis.QuantumFieldTheory.SchwingerSwitchedNoncrossing

/-!
# Physical occupation of the interior crossing modes of a switched pulse (QF-25)

The state is prepared with zero positive-energy weight at switch-on,
then propagated by the normalized Dirac mode equation and measured
against the instantaneous positive-energy projector at switch-off.
A centered incoming solution supplies a comparison solution for every
longitudinal momentum by time translation. The determinant of two
solutions of the same trace-zero Dirac equation stays constant. It
bounds the difference of their diabatic occupations and supplies a
phase-independent estimate directly on the measured switched weight.

The finite-pulse and asymptotic negative-energy preparations are used
in the sense of Cohen and McGady, Phys. Rev. D 78, 036008 (2008),
Sec. II, arXiv:0807.1117. This result concerns one fixed transverse mass.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

private theorem schwinger_prepared_weight_swap (p M : ℝ) (u v : ℂ) :
    schwingerPositiveEnergyWeight (-p) M v u = schwingerPositiveEnergyWeight p M u v := by
  unfold schwingerPositiveEnergyWeight
  dsimp only
  simp only [neg_sq, neg_div, sub_neg_eq_add, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]
  ring

private theorem schwinger_determinant_occupation_error (U V u v : ℂ)
    (hRef : Complex.normSq U + Complex.normSq V = 1)
    (hMode : Complex.normSq u + Complex.normSq v = 1) :
    |Complex.normSq u - Complex.normSq U| ≤ 3 * ‖V * u - U * v‖ := by
  let A := star U * u + star V * v
  let B := V * u - U * v
  have hAB : Complex.normSq A + Complex.normSq B = 1 := by
    calc
      _ = (Complex.normSq U + Complex.normSq V) * (Complex.normSq u + Complex.normSq v) := by
        simp only [A, B, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      _ = _ := by simp [hRef, hMode]
  have hu : ‖u‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hMode
    nlinarith [norm_nonneg u, sq_nonneg ‖v‖]
  have hU : ‖U‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hRef
    nlinarith [norm_nonneg U, sq_nonneg ‖V‖]
  have hV : ‖V‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hRef
    nlinarith [norm_nonneg V, sq_nonneg ‖U‖]
  have hA : ‖A‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hAB
    nlinarith [norm_nonneg A, sq_nonneg ‖B‖]
  have hB : ‖B‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hAB
    nlinarith [norm_nonneg B, sq_nonneg ‖A‖]
  have hExpand : u - U * A = star V * B := by
    calc
      _ = u - ((Complex.normSq U : ℂ) + (Complex.normSq V : ℂ)) * u + star V * B := by
        simp only [A, B, ← Complex.mul_conj, Complex.star_def]
        ring
      _ = _ := by rw [← Complex.ofReal_add, hRef, Complex.ofReal_one]; ring
  have hUA : ‖U * A‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg U) hA).trans hU
  have hMix : |Complex.normSq u - Complex.normSq (U * A)| ≤ 2 * ‖B‖ := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, sq_sub_sq, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖U * A‖)]
    have hDiff : |‖u‖ - ‖U * A‖| ≤ ‖B‖ := calc
      _ ≤ ‖u - U * A‖ := abs_norm_sub_norm_le _ _
      _ ≤ _ := by
        rw [hExpand, norm_mul, Complex.star_def, Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg B) hV
    exact mul_le_mul (by linarith) hDiff (by positivity) (by norm_num)
  have hDiag : |Complex.normSq (U * A) - Complex.normSq U| ≤ ‖B‖ := by
    rw [Complex.normSq_mul]
    have hEq : Complex.normSq U * Complex.normSq A - Complex.normSq U =
        -(Complex.normSq U * Complex.normSq B) := by linear_combination Complex.normSq U * hAB
    rw [hEq, abs_neg, abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
      ← Complex.sq_norm, ← Complex.sq_norm]
    calc
      _ ≤ 1 * ‖B‖ ^ 2 := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (norm_nonneg U) (sub_nonneg.mpr hU)]) (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg B) (sub_nonneg.mpr hB)]
  calc
    _ = |(Complex.normSq u - Complex.normSq (U * A)) +
      (Complex.normSq (U * A) - Complex.normSq U)| := by rw [sub_add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The interior occupation converges uniformly for all positive
transverse masses bounded by `Mmax`. The reference asymptotics are
used at each mass separately. Inverse-momentum bounds determine a
single switch margin for all those masses. -/
theorem schwinger_switched_interior_occupation_mass_uniform (b Mmax : ℝ)
    (hb : 0 < b) (hMmax : 0 < Mmax) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (M k T : ℝ) (u v : ℝ → ℂ),
      0 < M → M ≤ Mmax → k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      |schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T) -
        Real.exp (-Real.pi * M ^ 2 / b)| ≤ ε := by
  let η := min 1 (ε / 12)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 12 := min_le_right _ _
  let R := 1 + (2 * Mmax) / (b * η ^ 2)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hMassR : 2 * Mmax / (b * R) ≤ η ^ 2 := by
    apply (div_le_iff₀ (mul_pos hb hR)).mpr
    have hle : 2 * Mmax / (b * η ^ 2) ≤ R :=
      le_add_of_nonneg_left one_pos.le
    have hh := (div_le_iff₀ (by positivity : 0 < b * η ^ 2)).mp hle
    convert hh using 1 <;> ring
  refine ⟨R, hR, ?_⟩
  intro M k T u v hM hMle hStart hEnd hMode hNorm hPrepare
  obtain ⟨U, V, hRef, hRef0, hIncoming⟩ := schwinger_dirac_exists_incoming b 0 M hb
  have hRefLZ : Coelestis.ExcitedStates.IsLandauZenerSolution 1 (2 * b) M U V := by
    intro x
    have hp : (↑(2 * b) : ℂ) * (x : ℂ) / 2 = (↑(b * x) : ℂ) := by
      push_cast
      ring
    simpa only [zero_add, hp, Complex.ofReal_one, div_one] using hRef x
  have hRefNorm (x : ℝ) : Complex.normSq (U x) + Complex.normSq (V x) = 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hRef0 ⊢
    exact (Coelestis.ExcitedStates.landauZener_norm_conserved hRefLZ 0 x).trans hRef0
  let Q (x : ℝ) := schwingerPositiveEnergyWeight (b * x) M (U x) (V x)
  let occ := Real.exp (-Real.pi * M ^ 2 / b)
  have hIn : Tendsto Q atBot (𝓝 0) := by
    simpa only [zero_add] using hIncoming
  have hOut : Tendsto Q atTop (𝓝 occ) := by
    simpa only [zero_add] using schwinger_dirac_scattering_occupation b 0 M hb
      U V hRef hRef0 hIncoming
  have hInBound (x : ℝ) (hx : x < 0) : Q x ≤ M / (-(b * x)) := by
    have hLim : Tendsto (fun y => |Q x - Q y|) atBot (𝓝 |Q x|) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hIn).abs
    refine (le_abs_self _).trans (le_of_tendsto hLim ?_)
    filter_upwards [eventually_le_atBot x] with y hy
    have h := schwinger_noncrossing_weight_drift b 0 M y x hb hM hy
      (Or.inr (by simpa only [zero_add] using mul_neg_of_pos_of_neg hb hx)) U V hRef hRefNorm
    simp only [zero_add] at h
    exact h.trans (by
      rw [div_neg, ← zero_sub (M / (b * x))]
      exact sub_le_sub_right (div_nonpos_of_nonneg_of_nonpos hM.le
        (mul_nonpos_of_nonneg_of_nonpos hb.le (hy.trans hx.le))) _)
  have hOutBound (x : ℝ) (hx : 0 < x) : |Q x - occ| ≤ M / (b * x) := by
    have hLim : Tendsto (fun y => |Q x - Q y|) atTop (𝓝 |Q x - occ|) :=
      (tendsto_const_nhds.sub hOut).abs
    apply le_of_tendsto hLim
    filter_upwards [eventually_ge_atTop x] with y hy
    have h := schwinger_noncrossing_weight_drift b 0 M x y hb hM hy
      (Or.inl (by simpa only [zero_add] using mul_pos hb hx)) U V hRef hRefNorm
    simp only [zero_add] at h
    rw [abs_sub_comm] at h
    exact h.trans (sub_le_self _ (div_nonneg hM.le (mul_nonneg hb.le (hx.le.trans hy))))
  let U' (x : ℝ) := U (x + k / b)
  let V' (x : ℝ) := V (x + k / b)
  have hRefShift : IsSchwingerDiracMode b k M U' V' := by
    intro x
    have hd : HasDerivAt (fun y : ℝ => y + k / b) 1 x := (hasDerivAt_id x).add_const _
    have hp : (0 : ℝ) + b * (x + k / b) = k + b * x := by field_simp [hb.ne']; ring
    obtain ⟨hu, hv⟩ := hRef (x + k / b)
    exact ⟨by simpa only [U', V', Function.comp_def, one_smul, hp] using hu.scomp x hd,
      by simpa only [U', V', Function.comp_def, one_smul, hp] using hv.scomp x hd⟩
  have hRefUnit (x : ℝ) : Complex.normSq (U' x) + Complex.normSq (V' x) = 1 := hRefNorm _
  have hMom (x : ℝ) : b * (x + k / b) = k + b * x := by field_simp [hb.ne']; ring
  have hbR : 0 < b * R := mul_pos hb hR
  have hk : 0 < -k := hbR.trans_le (by linarith)
  have hpT : 0 < k + b * T := hbR.trans_le hEnd
  have hKinLeft : 2 * M / (-k) ≤ η ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) hbR (by linarith)).trans <|
      (div_le_div_of_nonneg_right (by linarith only [hMle]) hbR.le).trans hMassR
  have hKinRight : 2 * M / (k + b * T) ≤ η ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) hbR hEnd).trans <|
      (div_le_div_of_nonneg_right (by linarith only [hMle]) hbR.le).trans hMassR
  have hNegError (x y : ℂ) (hUnit : Complex.normSq x + Complex.normSq y = 1) :
      |schwingerPositiveEnergyWeight k M x y - Complex.normSq y| ≤ η ^ 2 := by
    have hh := schwinger_positive_energy_weight_error (-k) M hk y x (by linarith)
    rw [schwinger_prepared_weight_swap, abs_of_pos hM] at hh
    exact hh.trans hKinLeft
  have hv₀ : ‖v 0‖ ≤ η := by
    have hh := hNegError (u 0) (v 0) (hNorm 0)
    rw [hPrepare, zero_sub, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _),
      ← Complex.sq_norm] at hh
    exact (sq_le_sq₀ (norm_nonneg _) hη.le).mp hh
  have hV₀ : ‖V' 0‖ ≤ 2 * η := by
    have hh := hNegError (U' 0) (V' 0) (hRefUnit 0)
    have hQ0 : Q (0 + k / b) = schwingerPositiveEnergyWeight k M (U' 0) (V' 0) := by
      simp only [Q, hMom, mul_zero, add_zero, U', V']
    rw [← hQ0, ← Complex.sq_norm] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hRefSmall : Q (0 + k / b) ≤ η ^ 2 := by
      have hNeg : 0 + k / b < 0 := by
        rw [zero_add]
        exact div_neg_of_neg_of_pos (neg_pos.mp hk) hb
      have h := hInBound (0 + k / b) hNeg
      have hP0 : b * (0 + k / b) = k := by simpa only [mul_zero, add_zero] using hMom 0
      rw [hP0] at h
      exact (h.trans (div_le_div_of_nonneg_right (by linarith only [hM]) hk.le)).trans hKinLeft
    nlinarith only [(abs_le.mp hh).1, hRefSmall, sq_nonneg η]
  have hUnitBound (x y : ℂ) (hn : Complex.normSq x + Complex.normSq y = 1) : ‖x‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at hn
    nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
  let det (x : ℝ) := V' x * u x - U' x * v x
  have hDetD (x : ℝ) : HasDerivAt det 0 x := by
    obtain ⟨hU, hV⟩ := hRefShift x
    obtain ⟨hu, hv⟩ := hMode x
    exact ((hV.mul hu).sub (hU.mul hv)).congr_deriv (by ring)
  have hDet : det T = det 0 := is_const_of_deriv_eq_zero
    (fun x => (hDetD x).differentiableAt) (fun x => (hDetD x).deriv) T 0
  have hDetBound : ‖det T‖ ≤ 3 * η := by
    rw [hDet]
    calc
      _ ≤ ‖V' 0 * u 0‖ + ‖U' 0 * v 0‖ := norm_sub_le _ _
      _ ≤ ‖V' 0‖ + ‖v 0‖ := by
        simp only [norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hUnitBound _ _ (hNorm 0)))
          (mul_le_of_le_one_left (norm_nonneg _) (hUnitBound _ _ (hRefUnit 0)))
      _ ≤ _ := by linarith
  have hOccupationErr : |Complex.normSq (u T) - Complex.normSq (U' T)| ≤ 9 * η :=
    (schwinger_determinant_occupation_error _ _ _ _ (hRefUnit T) (hNorm T)).trans
      (by dsimp [det] at hDetBound; linarith)
  have hPosError (x y : ℂ) (hUnit : Complex.normSq x + Complex.normSq y = 1) :
      |schwingerPositiveEnergyWeight (k + b * T) M x y - Complex.normSq x| ≤ η ^ 2 := by
    have hh := schwinger_positive_energy_weight_error (k + b * T) M hpT x y hUnit
    rw [abs_of_pos hM] at hh
    exact hh.trans hKinRight
  have hQout : Q (T + k / b) = schwingerPositiveEnergyWeight (k + b * T) M (U' T) (V' T) := by
    simp only [Q, hMom, U', V']
  let q := schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T)
  change |q - occ| ≤ ε
  calc
    _ = |((q - Complex.normSq (u T)) + (Complex.normSq (u T) - Complex.normSq (U' T))) +
        ((Complex.normSq (U' T) - Q (T + k / b)) + (Q (T + k / b) - occ))| := by
      congr 1
      ring
    _ ≤ (|q - Complex.normSq (u T)| + |Complex.normSq (u T) - Complex.normSq (U' T)|) +
        (|Complex.normSq (U' T) - Q (T + k / b)| + |Q (T + k / b) - occ|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ ε := by
      have hh := hPosError (U' T) (V' T) (hRefUnit T)
      rw [← hQout, abs_sub_comm] at hh
      have hRefSmall : |Q (T + k / b) - occ| ≤ η ^ 2 := by
        have hPos : 0 < T + k / b := by
          have h : 0 < b * (T + k / b) := (hMom T).symm ▸ hpT
          exact pos_of_mul_pos_right h hb.le
        exact ((hOutBound _ hPos).trans (by
          rw [hMom T]
          exact div_le_div_of_nonneg_right (by linarith only [hM]) hpT.le)).trans hKinRight
      nlinarith [hPosError (u T) (v T) (hNorm T), hOccupationErr, hh, hRefSmall,
        mul_nonneg hη.le (sub_nonneg.mpr hη₁)]

/-- The positive-energy probability measured after a switched pulse
approaches the constant-field occupation uniformly as the crossing
moves farther from both switches. -/
theorem schwinger_switched_interior_occupation_uniform (b M : ℝ)
    (hb : 0 < b) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (k T : ℝ) (u v : ℝ → ℂ),
      k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      |schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T) -
        Real.exp (-Real.pi * M ^ 2 / b)| ≤ ε := by
  obtain ⟨R, hR, h⟩ := schwinger_switched_interior_occupation_mass_uniform b M hb hM ε hε
  exact ⟨R, hR, fun k T u v => h M k T u v hM le_rfl⟩

private theorem schwinger_interior_abs_log_sub_le (δ x y : ℝ) (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : δ ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have key (x y : ℝ) (hx : δ ≤ x) (hy : δ ≤ y) (hxy : y ≤ x) :
      Real.log x - Real.log y ≤ (x - y) / δ := by
    have hx0 := hδ.trans_le hx
    have hy0 := hδ.trans_le hy
    calc
      _ = Real.log (x / y) := (Real.log_div hx0.ne' hy0.ne').symm
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      _ = (x - y) / y := by rw [sub_div, div_self hy0.ne']
      _ ≤ (x - y) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hδ hy
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (hδ.trans_le hy))
        (Set.mem_Ioi.mpr (hδ.trans_le hx)) h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y hx hy h
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr
      (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (hδ.trans_le hx))
        (Set.mem_Ioi.mpr (hδ.trans_le hy)) h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x hy hx h

/-- A positive lower transverse mass gives one survival floor and a
uniform logarithmic error for the interior modes on the whole compact
mass interval. -/
theorem schwinger_switched_interior_log_mass_uniform (b m Mmax : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hRange : m ≤ Mmax) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (M k T : ℝ) (u v : ℝ → ℂ),
      m ≤ M → M ≤ Mmax → k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      let q := schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T)
      let q₀ := Real.exp (-Real.pi * M ^ 2 / b)
      (1 - Real.exp (-Real.pi * m ^ 2 / b)) / 2 ≤ 1 - q ∧
      |(-Real.log (1 - q)) - (-Real.log (1 - q₀))| ≤ ε := by
  let qMinMass := Real.exp (-Real.pi * m ^ 2 / b)
  let δ := (1 - qMinMass) / 2
  have hqMinMass : qMinMass < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_pos hm)) hb)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hqMinMass) two_pos
  let η := min δ (ε * δ)
  have hη : 0 < η := lt_min hδ (mul_pos hε hδ)
  obtain ⟨R, hR, hBound⟩ :=
    schwinger_switched_interior_occupation_mass_uniform b Mmax hb (hm.trans_le hRange) η hη
  refine ⟨R, hR, ?_⟩
  intro M k T u v hM₁ hM₂ hStart hEnd hMode hNorm hPrepare
  let q := schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T)
  let q₀ := Real.exp (-Real.pi * M ^ 2 / b)
  have hAbs : |q - q₀| ≤ η :=
    hBound M k T u v (hm.trans_le hM₁) hM₂ hStart hEnd hMode hNorm hPrepare
  have hOcc : q₀ ≤ qMinMass := by
    apply Real.exp_le_exp.mpr
    have hsq := (sq_le_sq₀ hm.le (hm.trans_le hM₁).le).mpr hM₁
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr Real.pi_pos.le)) hb.le
  have hRef : δ ≤ 1 - q₀ := by dsimp only [δ]; linarith only [hOcc, hqMinMass]
  have hActual : δ ≤ 1 - q := by
    have h := (abs_le.mp (hAbs.trans (min_le_left _ _))).2
    dsimp only [δ] at h ⊢
    linarith only [h, hOcc]
  change δ ≤ 1 - q ∧ |(-Real.log (1 - q)) - (-Real.log (1 - q₀))| ≤ ε
  refine ⟨hActual, ?_⟩
  rw [neg_sub_neg, abs_sub_comm (Real.log (1 - q₀))]
  have hLog := schwinger_interior_abs_log_sub_le δ (1 - q) (1 - q₀) hδ hActual hRef
  have he : |(1 - q) - (1 - q₀)| = |q - q₀| := by
    rw [show (1 - q) - (1 - q₀) = q₀ - q by ring, abs_sub_comm]
  rw [he] at hLog
  exact hLog.trans ((div_le_iff₀ hδ).mpr (hAbs.trans (min_le_right _ _)))

/-- On compact transverse mass intervals the normalized interior loss
tracks its mass-dependent reference value, even with a varying mass. -/
theorem schwinger_switched_interior_mass_family_box_tendsto (b m Mmax : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hRange : m ≤ Mmax) (M : ℕ → ℝ)
    (hM : ∀ n, m ≤ M n ∧ M n ≤ Mmax)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℕ → ℕ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerDiracMode b (-(b * schwingerCrossingTime b (L n) j)) (M n) (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      schwingerPositiveEnergyWeight (-(b * schwingerCrossingTime b (L n) j)) (M n)
        (u n j 0) (v n j 0) = 0) :
    let q := fun n j => schwingerPositiveEnergyWeight
      ((-(b * schwingerCrossingTime b (L n) j)) + b * T n) (M n) (u n j (T n)) (v n j (T n))
    (∀ᶠ n in atTop, ∀ j ∈ schwingerInteriorBins b (L n) (T n) (r n), q n j < 1) ∧
    Tendsto (fun n => (∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (1 - q n j)) / (L n * T n)) -
      (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n) ^ 2 / b))))
      atTop (𝓝 0) := by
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
  let occ (n : ℕ) := Real.exp (-Real.pi * (M n) ^ 2 / b)
  let occMax := Real.exp (-Real.pi * m ^ 2 / b)
  let loss (x : ℝ) := -Real.log (1 - x)
  let q (n j : ℕ) := schwingerPositiveEnergyWeight
    (-(b * schwingerCrossingTime b (L n) j) + b * T n) (M n) (u n j (T n)) (v n j (T n))
  have hOccMax : occMax < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (sq_pos_of_pos hm)) hb
  have hRef (n : ℕ) : 0 ≤ loss (occ n) ∧ loss (occ n) ≤ loss occMax := by
    have hq : occ n ≤ occMax := by
      apply Real.exp_le_exp.mpr
      have hSq := (sq_le_sq₀ hm.le (hm.trans_le (hM n).1).le).mpr (hM n).1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr Real.pi_pos.le)) hb.le
    have hy : 0 < 1 - occMax := sub_pos.mpr hOccMax
    have hx : 0 < 1 - occ n := hy.trans_le (by linarith only [hq])
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hx.le (by
      dsimp only [occ]
      linarith only [Real.exp_pos (-Real.pi * (M n) ^ 2 / b)])), ?_⟩
    exact neg_le_neg (Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr hx) (sub_le_sub_left hq 1))
  have hLogs (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ j ∈ bins n,
        (1 - occMax) / 2 ≤ 1 - q n j ∧ |loss (q n j) - loss (occ n)| ≤ ε := by
    obtain ⟨R, hR, hBound⟩ :=
      schwinger_switched_interior_log_mass_uniform b m Mmax hb hm hRange ε hε
    filter_upwards [hMargin.eventually_ge_atTop R] with n hn j hj
    obtain ⟨hStart, hEnd⟩ := (schwinger_interior_bins_mem b (L n) (T n) (r n)
      hb (hL n) (hr n).le (hT n) j).mp hj
    let s := schwingerCrossingTime b (L n) j
    change r n < s at hStart
    change s ≤ T n - r n at hEnd
    exact hBound (M n) (-(b * s)) (T n) (u n j) (v n j) (hM n).1 (hM n).2
      (neg_le_neg (mul_le_mul_of_nonneg_left (hn.trans hStart.le) hb.le))
      (by have hh := mul_le_mul_of_nonneg_left (show R ≤ T n - s by linarith) hb.le; linarith)
      (hMode n j hj) (hNorm n j hj) (hPrepare n j hj)
  have hSafe : ∀ᶠ n in atTop, ∀ j ∈ bins n, q n j < 1 := by
    filter_upwards [hLogs 1 zero_lt_one] with n hn j hj
    exact sub_pos.mp ((div_pos (sub_pos.mpr hOccMax) two_pos).trans_le (hn j hj).1)
  refine ⟨hSafe, ?_⟩
  let error (n : ℕ) := ∑ j ∈ bins n, (loss (q n j) - loss (occ n)) / volume n
  have hError : Tendsto error atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hD : 0 < density + 1 := by dsimp [density]; positivity
    let δ := ε / (density + 1)
    have hδ : 0 < δ := div_pos hε hD
    filter_upwards [hLogs δ hδ, (tendsto_order.1 hCount).2 (density + 1) (by linarith)]
      with n hNear hCard
    rw [Real.dist_eq, sub_zero]
    calc
      |error n| ≤ ∑ j ∈ bins n, |(loss (q n j) - loss (occ n)) / volume n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ bins n, δ / volume n := Finset.sum_le_sum fun j hj => by
        rw [abs_div, abs_of_pos (hVol n)]
        exact div_le_div_of_nonneg_right (hNear j hj).2 (hVol n).le
      _ = count n * δ := by simp [count, div_eq_mul_inv]; ring
      _ < ε := by
        have hh := mul_lt_mul_of_pos_right hCard hδ
        convert hh using 1
        dsimp [δ]
        field_simp [hD.ne']
  have hCountError : Tendsto (fun n => count n - density) atTop (𝓝 0) := by
    simpa only [sub_self] using hCount.sub (tendsto_const_nhds (x := density))
  have hScale : Tendsto (fun n => (count n - density) * loss (occ n)) atTop (𝓝 0) := by
    have hUpper := hCountError.norm.mul_const (loss occMax)
    simp only [norm_zero, zero_mul] at hUpper
    refine squeeze_zero_norm (fun n => ?_) hUpper
    rw [norm_mul, Real.norm_of_nonneg (hRef n).1]
    exact mul_le_mul_of_nonneg_left (hRef n).2 (norm_nonneg _)
  have hLim := hError.add hScale
  simp only [add_zero] at hLim
  refine hLim.congr fun n => ?_
  have hSumConst : (∑ _j ∈ bins n, loss (occ n) / volume n) = count n * loss (occ n) := by
    simp [count, div_eq_mul_inv]
    ring
  change error n + (count n - density) * loss (occ n) =
    (∑ j ∈ bins n, loss (q n j) / volume n) - density * loss (occ n)
  rw [sub_mul, ← add_sub_assoc, ← hSumConst, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The logarithmic rate of the physically prepared and measured
interior modes converges in the growing longitudinal box. -/
theorem schwinger_switched_interior_physical_box_tendsto (b M : ℝ)
    (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℕ → ℕ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerDiracMode b (-(b * schwingerCrossingTime b (L n) j)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      schwingerPositiveEnergyWeight (-(b * schwingerCrossingTime b (L n) j)) M
        (u n j 0) (v n j 0) = 0) :
    let q := fun n j => schwingerPositiveEnergyWeight
      ((-(b * schwingerCrossingTime b (L n) j)) + b * T n) M (u n j (T n)) (v n j (T n))
    (∀ᶠ n in atTop, ∀ j ∈ schwingerInteriorBins b (L n) (T n) (r n), q n j < 1) ∧
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (1 - q n j)) / (L n * T n)) atTop
      (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  obtain ⟨hSafe, hError⟩ := schwinger_switched_interior_mass_family_box_tendsto b M M
    hb hM le_rfl (fun _ => M) (fun _ => ⟨le_rfl, le_rfl⟩) L T r hL hr hT
      hMargin hRelative hVolume u v hMode hNorm hPrepare
  refine ⟨hSafe, ?_⟩
  have h := hError.add (tendsto_const_nhds (x := (b / (2 * Real.pi)) *
    (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b)))))
  simp only [zero_add] at h
  refine h.congr fun n => ?_
  dsimp only
  ring

end Coelestis.QuantumFieldTheory
