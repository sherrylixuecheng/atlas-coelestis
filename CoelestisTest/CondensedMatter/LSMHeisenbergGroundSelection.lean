import Coelestis.CondensedMatter.LSMHeisenbergGroundSelection

/-!
# Tests for CD-09 · half filling of a simple Heisenberg ground state

The two-site ring (`n = 1`, `J = 1`) is solved by hand in the occupation basis (`true` = down
spin). The energy form reduces to
`E(χ) = (|χ↓↓|² + |χ↑↑|²)/2 − (|χ↓↑|² + |χ↑↓|²)/2 + 2 Re(χ̄↓↑ χ↑↓)`, so
`E(χ) + (3/2)‖χ‖² = 2(|χ↓↓|² + |χ↑↑|²) + |χ↓↑ + χ↑↓|² ≥ 0`.

**Witness.** The normalized singlet `(|↓↑⟩ − |↑↓⟩)/√2` has energy `−3/2`, minimizes the form
(`hGround`) and is the only minimizer up to a scalar (`hSimple`); the theorem
`lsm_heisenberg_simple_ground_sector` then gives half filling and translation-invariant
probabilities.

**Known answers.** The singlet energy is `−3/2`; `lsmOccupationProjection` keeps the
one-down-spin amplitude in sector `k = 1` and removes it in sector `k = 0`, and kills the
two-down-spin configuration in sector `k = 1`.
-/

open Coelestis.CondensedMatter
open scoped BigOperators

namespace Coelestis.CondensedMatter.LSMHeisenbergGroundSelectionTest

private def cTT : LSMSiteConfig 1 := ![true, true]
private def cTF : LSMSiteConfig 1 := ![true, false]
private def cFT : LSMSiteConfig 1 := ![false, true]
private def cFF : LSMSiteConfig 1 := ![false, false]

private lemma univ_two : (Finset.univ : Finset (LSMSiteConfig 1)) = {cTT, cTF, cFT, cFF} := by decide

private lemma sum_two {R : Type*} [AddCommMonoid R] (f : LSMSiteConfig 1 → R) :
    ∑ σ, f σ = f cTT + f cTF + f cFT + f cFF := by
  rw [univ_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  abel

private lemma swap0 : lsmBondSwap (0 : Fin 2) cTF = cFT := by decide
private lemma swap1 : lsmBondSwap (1 : Fin 2) cFT = cTF := by decide
private lemma down0 : lsmBondDownUp (0 : Fin 2) = {cTF} := by decide
private lemma down1 : lsmBondDownUp (1 : Fin 2) = {cFT} := by decide

private lemma energy_two (J : ℝ) (χ : LSMSiteConfig 1 → ℂ) :
    lsmHeisenbergRingEnergy J χ = J * ((‖χ cTT‖ ^ 2 + ‖χ cFF‖ ^ 2) / 2
      - (‖χ cTF‖ ^ 2 + ‖χ cFT‖ ^ 2) / 2 + 2 * (star (χ cTF) * χ cFT).re) := by
  have e : ∀ σ : LSMSiteConfig 1, (∑ i : Fin (1 + 1),
      (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4) =
      if σ 0 = σ 1 then 1 / 2 else -1 / 2 := by
    intro σ
    rw [Fin.sum_univ_two]
    have hn0 : lsmSiteNext (n := 1) 0 = 1 := by decide
    have hn1 : lsmSiteNext (n := 1) 1 = 0 := by decide
    rw [hn0, hn1]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> norm_num
  unfold lsmHeisenbergRingEnergy lsmOrientedHopping
  simp only [e]
  rw [Fin.sum_univ_two, down0, down1, Finset.sum_singleton, Finset.sum_singleton, swap0, swap1,
    sum_two]
  simp only [cTT, cTF, cFT, cFF]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  left; ring

/-- The normalized singlet `(|↑↓⟩ − |↓↑⟩)/√2` (`true` = down spin). -/
private noncomputable def singlet : LSMSiteConfig 1 → ℂ := fun σ =>
  if σ = cTF then 1 / (Real.sqrt 2 : ℂ) else if σ = cFT then -1 / (Real.sqrt 2 : ℂ) else 0

private lemma singlet_vals : singlet cTT = 0 ∧ singlet cTF = 1 / (Real.sqrt 2 : ℂ) ∧
    singlet cFT = -1 / (Real.sqrt 2 : ℂ) ∧ singlet cFF = 0 := by
  have a1 : cTT ≠ cTF := by decide
  have a2 : cTT ≠ cFT := by decide
  have a3 : cFT ≠ cTF := by decide
  have a4 : cFF ≠ cTF := by decide
  have a5 : cFF ≠ cFT := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [singlet, a1, a2, a3, a4, a5]

private lemma norm_half : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 / 2 ∧ ‖(-1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 / 2 := by
  have h : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor <;> rw [norm_div, h] <;> simp

private lemma singlet_norm : ∑ σ, ‖singlet σ‖ ^ 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := singlet_vals
  rw [sum_two, h1, h2, h3, h4, norm_half.1, norm_half.2]; norm_num

private lemma singlet_energy : lsmHeisenbergRingEnergy 1 singlet = -3 / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := singlet_vals
  rw [energy_two, h1, h2, h3, h4, norm_half.1, norm_half.2]
  have : (star (1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ))).re = -1 / 2 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have : star (1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) =
        -1 / ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
      simp [Complex.conj_ofReal]; ring
    rw [this, hs]; norm_num
  rw [this]; norm_num

private lemma pair_sq (x y : ℂ) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (star x * y).re = (x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re]; ring

/-- Energy above the singlet level, as a sum of squares. -/
private lemma excess (χ : LSMSiteConfig 1 → ℂ) :
    lsmHeisenbergRingEnergy 1 χ - lsmHeisenbergRingEnergy 1 singlet * (∑ σ, ‖χ σ‖ ^ 2) =
      2 * (‖χ cTT‖ ^ 2 + ‖χ cFF‖ ^ 2) + ((χ cTF).re + (χ cFT).re) ^ 2
        + ((χ cTF).im + (χ cFT).im) ^ 2 := by
  rw [singlet_energy, energy_two, sum_two]; linear_combination pair_sq (χ cTF) (χ cFT)

private lemma singlet_ground : ∀ χ : LSMSiteConfig 1 → ℂ,
    lsmHeisenbergRingEnergy 1 singlet * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy 1 χ := by
  intro χ
  have h := excess χ
  have : 0 ≤ 2 * (‖χ cTT‖ ^ 2 + ‖χ cFF‖ ^ 2) + ((χ cTF).re + (χ cFT).re) ^ 2
        + ((χ cTF).im + (χ cFT).im) ^ 2 := by positivity
  linarith

private lemma singlet_simple : ∀ χ : LSMSiteConfig 1 → ℂ,
    lsmHeisenbergRingEnergy 1 χ = lsmHeisenbergRingEnergy 1 singlet * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • singlet := by
  intro χ hEq
  have h := excess χ
  rw [hEq, sub_self] at h
  have p1 : 0 ≤ ‖χ cTT‖ ^ 2 := by positivity
  have p2 : 0 ≤ ‖χ cFF‖ ^ 2 := by positivity
  have p3 : 0 ≤ ((χ cTF).re + (χ cFT).re) ^ 2 := by positivity
  have p4 : 0 ≤ ((χ cTF).im + (χ cFT).im) ^ 2 := by positivity
  have hT : ‖χ cTT‖ ^ 2 = 0 := by linarith
  have hF : ‖χ cFF‖ ^ 2 = 0 := by linarith
  have hR : ((χ cTF).re + (χ cFT).re) ^ 2 = 0 := by linarith
  have hI : ((χ cTF).im + (χ cFT).im) ^ 2 = 0 := by linarith
  have hTT : χ cTT = 0 := by simpa using hT
  have hFF : χ cFF = 0 := by simpa using hF
  have hFT : χ cFT = -χ cTF := by
    have hR' : (χ cTF).re + (χ cFT).re = 0 := (pow_eq_zero_iff two_ne_zero).mp hR
    have hI' : (χ cTF).im + (χ cFT).im = 0 := (pow_eq_zero_iff two_ne_zero).mp hI
    apply Complex.ext <;> simp <;> linarith
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨(Real.sqrt 2 : ℂ) * χ cTF, ?_⟩
  obtain ⟨v1, v2, v3, v4⟩ := singlet_vals
  funext σ
  have hσ : σ ∈ (Finset.univ : Finset (LSMSiteConfig 1)) := Finset.mem_univ σ
  rw [univ_two] at hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · simp [v1, hTT]
  · simp only [Pi.smul_apply, smul_eq_mul, v2]; field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, v3, hFT]; field_simp
  · simp [v4, hFF]

/-- **Witness.** The singlet satisfies `hNorm`, `hGround` and `hSimple`; the theorem gives half
filling (here: one down spin out of two) on its support and translation-invariant weights. -/
example : 2 * lsmOccupation cTF = 1 + 1 ∧ ‖singlet (lsmShift cTF)‖ = ‖singlet cTF‖ := by
  obtain ⟨hHalf, hShift⟩ := lsm_heisenberg_simple_ground_sector 1 singlet singlet_norm
    singlet_ground singlet_simple
  refine ⟨hHalf cTF ?_, hShift cTF⟩
  rw [singlet_vals.2.1]
  simp

/-- **Known answer.** The two-site singlet energy is `−3J/2` at `J = 1`. -/
example : lsmHeisenbergRingEnergy 1 singlet = -3 / 2 := singlet_energy

/-- **Known answer.** Sector projections of the singlet on concrete configurations. -/
example : lsmOccupationProjection (n := 1) 1 singlet cTF = 1 / (Real.sqrt 2 : ℂ) ∧
    lsmOccupationProjection (n := 1) 0 singlet cTF = 0 ∧
    lsmOccupationProjection (n := 1) 1 (fun _ => (1 : ℂ)) cTT = 0 := by
  have o1 : lsmOccupation cTF = 1 := by decide
  have o2 : lsmOccupation cTT = 2 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [lsmOccupationProjection, o1, o2, singlet_vals.2.1]

end Coelestis.CondensedMatter.LSMHeisenbergGroundSelectionTest
