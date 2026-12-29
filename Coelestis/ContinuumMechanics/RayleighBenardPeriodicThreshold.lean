import Coelestis.ContinuumMechanics.RayleighBenardOnset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# FL-20 · Periodic horizontal mode selection at free-free onset

With one periodic horizontal coordinate, the allowed positive wavenumbers
are integer multiples of a given spacing. The fundamental vertical neutral
curve decreases to its continuous minimum at pi/sqrt(2) and increases
afterward. The discrete threshold is therefore the smaller neutral value at
the two neighbouring allowed wavenumbers, with the lower index clipped at
one. Higher vertical sine modes cannot lower the threshold. The resulting
threshold decides existence of a nondecaying mode of the given dispersion
relation, and the critical horizontal mode realizes actual free-free
vertical sine profiles.

The horizontal wavenumber quantization is a supplied input. The statement
does not derive a nonlinear instability or treat several horizontal
periods. For the free-free neutral curve see Rayleigh (1916),
DOI 10.1080/14786441608635602.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

/-- The fundamental free-free neutral value at a positive horizontal wavenumber. -/
noncomputable def rayleighPeriodicFundamental (k : ℝ) : ℝ :=
  (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2

/-- Candidate neutral threshold on the positive wavenumber lattice. -/
noncomputable def rayleighPeriodicThreshold (step : ℝ) : ℝ :=
  let n := ⌊(Real.pi / Real.sqrt 2) / step⌋₊
  min (rayleighPeriodicFundamental ((max 1 n : ℕ) * step))
    (rayleighPeriodicFundamental ((n + 1 : ℕ) * step))

private theorem rayleigh_neutral_squared_deriv (b x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun a : ℝ => (a + b) ^ 3 / a)
      ((x + b) ^ 2 * (2 * x - b) / x ^ 2) x := by
  apply ((((hasDerivAt_id' x).add_const b).fun_pow 3).div (hasDerivAt_id' x) hx.ne').congr_deriv
  norm_num <;> field_simp [hx.ne'] <;> ring

private theorem rayleigh_neutral_squared_mono (b : ℝ) (hb : 0 < b) :
    AntitoneOn (fun a : ℝ => (a + b) ^ 3 / a) (Ioc 0 (b / 2)) ∧
    MonotoneOn (fun a : ℝ => (a + b) ^ 3 / a) (Ici (b / 2)) := by
  constructor
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 (b / 2))
      (fun a ha => (rayleigh_neutral_squared_deriv b a ha.1).continuousAt.continuousWithinAt)
      (fun a ha => (rayleigh_neutral_squared_deriv b a (interior_subset ha).1).hasDerivWithinAt)
      (fun a ha => ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [(interior_subset ha).2]))
      (sq_nonneg _)
  · have hPos (a : ℝ) (ha : a ∈ Ici (b / 2)) : 0 < a :=
      (half_pos hb).trans_le ha
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (b / 2))
      (fun a ha => (rayleigh_neutral_squared_deriv b a (hPos a ha)).continuousAt.continuousWithinAt)
      (fun a ha => (rayleigh_neutral_squared_deriv b a (hPos a (interior_subset ha))).hasDerivWithinAt)
      (fun a ha => ?_)
    have hLeft : b / 2 ≤ a := interior_subset ha
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)

/-- The two adjacent candidates minimize the fundamental neutral curve
over every positive allowed horizontal wavenumber. -/
theorem rayleigh_periodic_threshold_lower (step : ℝ) (hStep : 0 < step)
    (j : ℕ) (hj : 0 < j) :
    rayleighPeriodicThreshold step ≤ rayleighPeriodicFundamental ((j : ℝ) * step) := by
  let kc := Real.pi / Real.sqrt 2
  let n := ⌊kc / step⌋₊
  have hkc : 0 < kc := by dsimp only [kc]; positivity
  have hkcSq : kc ^ 2 = Real.pi ^ 2 / 2 := by
    dsimp only [kc]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hBelow : (n : ℝ) * step ≤ kc :=
    (le_div_iff₀ hStep).mp (Nat.floor_le (div_nonneg hkc.le hStep.le))
  have hAbove : kc < ((n + 1 : ℕ) : ℝ) * step := by
    apply (div_lt_iff₀ hStep).mp
    push_cast
    exact Nat.lt_floor_add_one (kc / step)
  have hJ : 0 < (j : ℝ) * step := mul_pos (by exact_mod_cast hj) hStep
  obtain ⟨hAnti, hMono⟩ := rayleigh_neutral_squared_mono (Real.pi ^ 2) (sq_pos_of_pos Real.pi_pos)
  change min (rayleighPeriodicFundamental ((max 1 n : ℕ) * step))
    (rayleighPeriodicFundamental ((n + 1 : ℕ) * step)) ≤ _
  rcases le_or_gt j n with hjn | hjn
  · have hn : 1 ≤ n := (Nat.succ_le_of_lt hj).trans hjn
    have hJN : (j : ℝ) * step ≤ (n : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hStep.le
    have hN : 0 < (n : ℝ) * step := hJ.trans_le hJN
    have hNSq : ((n : ℝ) * step) ^ 2 ≤ Real.pi ^ 2 / 2 := by
      rw [← hkcSq]
      exact pow_le_pow_left₀ hN.le hBelow 2
    have hJNSq := pow_le_pow_left₀ hJ.le hJN 2
    have hCmp := hAnti
      (show ((j : ℝ) * step) ^ 2 ∈ Ioc 0 (Real.pi ^ 2 / 2) from
        ⟨sq_pos_of_pos hJ, hJNSq.trans hNSq⟩)
      (show ((n : ℝ) * step) ^ 2 ∈ Ioc 0 (Real.pi ^ 2 / 2) from ⟨sq_pos_of_pos hN, hNSq⟩)
      hJNSq
    rw [max_eq_right hn]
    exact (min_le_left _ _).trans hCmp
  · have hNJ : ((n + 1 : ℕ) : ℝ) * step ≤ (j : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjn) hStep.le
    have hN : 0 < ((n + 1 : ℕ) : ℝ) * step := hkc.trans hAbove
    have hNSq : Real.pi ^ 2 / 2 ≤ (((n + 1 : ℕ) : ℝ) * step) ^ 2 := by
      rw [← hkcSq]
      exact pow_le_pow_left₀ hkc.le hAbove.le 2
    have hNJSq := pow_le_pow_left₀ hN.le hNJ 2
    have hCmp := hMono
      (show (((n + 1 : ℕ) : ℝ) * step) ^ 2 ∈ Ici (Real.pi ^ 2 / 2) from hNSq)
      (show ((j : ℝ) * step) ^ 2 ∈ Ici (Real.pi ^ 2 / 2) from hNSq.trans hNJSq) hNJSq
    exact (min_le_right _ _).trans hCmp

/-- The discrete threshold is attained at a positive integer index. -/
theorem rayleigh_periodic_threshold_attained (step : ℝ) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) =
      rayleighPeriodicThreshold step := by
  let n := ⌊(Real.pi / Real.sqrt 2) / step⌋₊
  change ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) =
    min (rayleighPeriodicFundamental ((max 1 n : ℕ) * step))
      (rayleighPeriodicFundamental ((n + 1 : ℕ) * step))
  rcases le_total (rayleighPeriodicFundamental ((max 1 n : ℕ) * step))
    (rayleighPeriodicFundamental ((n + 1 : ℕ) * step)) with h | h
  · exact ⟨max 1 n, (by omega), (min_eq_left h).symm⟩
  · exact ⟨n + 1, by omega, (min_eq_right h).symm⟩

/-- Exact threshold for nondecaying roots of the periodic free-free
dispersion relation with positive vertical and horizontal indices. -/
theorem rayleigh_periodic_dispersion_onset (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr) :
    (∃ j n : ℕ, 0 < j ∧ 0 < n ∧ ∃ σ : ℂ, 0 ≤ σ.re ∧
      let a := ((j : ℝ) * step) ^ 2
      let q := a + ((n : ℝ) * Real.pi) ^ 2
      (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
        ((Pr * Ra * a : ℝ) : ℂ)) ↔ rayleighPeriodicThreshold step ≤ Ra := by
  constructor
  · rintro ⟨j, n, hj, hn, σ, hσ, hdisp⟩
    let k := (j : ℝ) * step
    have hk : 0 < k := mul_pos (by exact_mod_cast hj) hStep
    have hnπ : Real.pi ≤ (n : ℝ) * Real.pi := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hnR Real.pi_pos.le
    have hq : 0 < k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 := by positivity
    have hNeutral := (rayleigh_benard_nondamped_mode_real hq (sq_pos_of_pos hk) hPr hσ hdisp).2
    refine (rayleigh_periodic_threshold_lower step hStep j hj).trans ?_
    apply le_trans _ hNeutral
    apply div_le_div_of_nonneg_right _ (sq_nonneg k)
    have hBase : k ^ 2 + Real.pi ^ 2 ≤ k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 :=
      add_le_add le_rfl (pow_le_pow_left₀ Real.pi_pos.le hnπ 2)
    exact pow_le_pow_left₀ (by positivity) hBase 3
  · intro hRa
    obtain ⟨j, hj, hJ⟩ := rayleigh_periodic_threshold_attained step
    let k := (j : ℝ) * step
    have hk : 0 < k := mul_pos (by exact_mod_cast hj) hStep
    have hNeutral : (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2 ≤ Ra := hJ.le.trans hRa
    obtain ⟨σ, hσ, hDisp⟩ :=
      rayleigh_benard_nondamped_mode_exists (by positivity) (sq_pos_of_pos hk) hPr hNeutral
    refine ⟨j, 1, hj, by decide, (σ : ℂ), by simpa using hσ, ?_⟩
    simpa [k] using congrArg (fun x : ℝ => (x : ℂ)) hDisp

/-- A minimizing wavenumber also supports a free-free nondecaying vertical
sine mode for each Rayleigh number above or equal to the periodic threshold. -/
theorem rayleigh_periodic_nondamped_sine_profile (step Pr Ra : ℝ)
    (hStep : 0 < step) (hPr : 0 < Pr) (hRa : rayleighPeriodicThreshold step ≤ Ra) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) = rayleighPeriodicThreshold step ∧
      ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
        RayleighBenardNondecayingMode ((j : ℝ) * step) Pr Ra (σ : ℂ) w θ := by
  obtain ⟨j, hj, hJ⟩ := rayleigh_periodic_threshold_attained step
  let k := (j : ℝ) * step
  have hk : 0 < k := mul_pos (by exact_mod_cast hj) hStep
  have hNeutral : (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2 ≤ Ra := hJ.le.trans hRa
  obtain ⟨σ, hσ, hDisp⟩ :=
    rayleigh_benard_nondamped_mode_exists (by positivity) (sq_pos_of_pos hk) hPr hNeutral
  exact ⟨j, hj, hJ, σ, hσ, _, _, rayleigh_benard_growing_sine_mode k Pr Ra σ hσ hDisp⟩

end Coelestis.ContinuumMechanics
