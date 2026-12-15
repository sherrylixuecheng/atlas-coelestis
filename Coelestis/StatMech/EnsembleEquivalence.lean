import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# SM-15 · Entropy and free energy on a finite set of energy shells

Each shell `i` carries an energy density `E i` and a real entropy density `s i`. In units
with Boltzmann's constant one, the dimensionless canonical free energy is
`φ(β) = minᵢ (β E i - s i)`. An affine upper support of slope `β` at a shell gives exact
entropy recovery there. Every affine upper bound obtained in this way also lies above each
chord of the entropy data. See Touchette (2015), §III, Proposition 2 and Eq. (24).

For exponential weights with positive scale `n`, the normalized negative log-partition
function differs from the finite minimum by at most `log(card)/n`. The entropy and energy
densities are inputs on a fixed finite shell set. The thermodynamic limit of microscopic
ensembles and their macrostate or measure equivalence are outside this scope.
-/

namespace Coelestis.StatMech

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Concave Legendre–Fenchel transform of entropy data on finitely many shells. -/
noncomputable def shellVariationalFreeEnergy (E s : ι → ℝ) (β : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => β * E i - s i)

/-- Entropy reconstructed from the canonical variational free energy over all real slopes. -/
noncomputable def shellReconstructedEntropy (E s : ι → ℝ) (i : ι) : ℝ :=
  ⨅ β : ℝ, β * E i - shellVariationalFreeEnergy E s β

/-- The positive-scale canonical negative log-partition function per unit scale. -/
noncomputable def shellLogFreeEnergy (E s : ι → ℝ) (β n : ℝ) : ℝ :=
  -Real.log (∑ i, Real.exp (n * (s i - β * E i))) / n

private theorem shellEntropy_le (E s : ι → ℝ) (i : ι) (β : ℝ) :
    s i ≤ β * E i - shellVariationalFreeEnergy E s β := by
  have h : shellVariationalFreeEnergy E s β ≤ β * E i - s i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  linarith

/-- At a fixed slope, entropy recovery is equivalent to global affine support at the shell. -/
theorem shell_entropy_eq_iff_supports (E s : ι → ℝ) (i : ι) (β : ℝ) :
    s i = β * E i - shellVariationalFreeEnergy E s β ↔
      ∀ j, s j ≤ s i + β * (E j - E i) := by
  constructor
  · intro h j
    have hj := shellEntropy_le E s j β
    rw [mul_sub]
    linarith
  · intro h
    have hmin : β * E i - s i ≤ shellVariationalFreeEnergy E s β := by
      apply Finset.le_inf'
      intro j _
      have hj := h j
      rw [mul_sub] at hj
      linarith
    have hi := shellEntropy_le E s i β
    linarith

/-- A supporting line yields equality with the concave biconjugate at its contact shell. -/
theorem shell_reconstructedEntropy_eq_of_supports (E s : ι → ℝ) (i : ι) (β : ℝ)
    (h : ∀ j, s j ≤ s i + β * (E j - E i)) :
    shellReconstructedEntropy E s i = s i := by
  have hreconstruct := (shell_entropy_eq_iff_supports E s i β).2 h
  have hlower : ∀ b : ℝ, s i ≤ b * E i - shellVariationalFreeEnergy E s b := shellEntropy_le E s i
  apply le_antisymm _ (le_ciInf hlower)
  rw [hreconstruct]
  exact ciInf_le ⟨s i, by rintro _ ⟨b, rfl⟩; exact hlower b⟩ β

/-- A chord above the shell entropy certifies a strict loss under canonical reconstruction. -/
theorem shell_entropy_lt_reconstructed_of_chord (E s : ι → ℝ) (i a b : ι) (w : ℝ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hE : E i = (1 - w) * E a + w * E b)
    (hs : s i < (1 - w) * s a + w * s b) :
    s i < shellReconstructedEntropy E s i := by
  refine hs.trans_le (le_ciInf fun β => ?_)
  have hleft := mul_le_mul_of_nonneg_left (shellEntropy_le E s a β) (sub_nonneg.mpr hw1)
  have hright := mul_le_mul_of_nonneg_left (shellEntropy_le E s b β) hw
  calc
    (1 - w) * s a + w * s b ≤
        (1 - w) * (β * E a - shellVariationalFreeEnergy E s β) +
          w * (β * E b - shellVariationalFreeEnergy E s β) := add_le_add hleft hright
    _ = β * E i - shellVariationalFreeEnergy E s β := by rw [hE]; ring

/-- On finitely many shells, biconjugate equality holds exactly at points with affine support. -/
theorem shell_reconstructedEntropy_eq_iff_support (E s : ι → ℝ) (i : ι) :
    shellReconstructedEntropy E s i = s i ↔
      ∃ β : ℝ, ∀ j, s j ≤ s i + β * (E j - E i) := by
  classical
  refine ⟨?_, fun ⟨β, hβ⟩ => shell_reconstructedEntropy_eq_of_supports E s i β hβ⟩
  intro h
  let higher := Finset.univ.filter (fun j => E i < E j)
  let lower := Finset.univ.filter (fun j => E j < E i)
  let slope (j : ι) := (s j - s i) / (E j - E i)
  -- If a higher-energy shell forces a slope above an upper bound coming from a
  -- lower-energy shell, the chord through those two shells lies above the contact point.
  have compatible {a b : ι} (ha : a ∈ lower) (hb : b ∈ higher) : slope b ≤ slope a := by
    have haE := (Finset.mem_filter.mp ha).2
    have hbE := (Finset.mem_filter.mp hb).2
    have hd : 0 < E b - E a := sub_pos.mpr (haE.trans hbE)
    have haSlope : slope a = (s i - s a) / (E i - E a) := by
      dsimp [slope]
      rw [← neg_sub (s a) (s i), ← neg_sub (E a) (E i), neg_div_neg_eq]
    by_contra! hcross
    rw [haSlope] at hcross
    have hmul := (div_lt_div_iff₀ (sub_pos.mpr haE) (sub_pos.mpr hbE)).1 hcross
    let w := (E i - E a) / (E b - E a)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr haE.le) hd.le
    have hw1 : w ≤ 1 := (div_le_one hd).2 (by linarith)
    have hwprod : w * (E b - E a) = E i - E a := div_mul_cancel₀ _ hd.ne'
    have hE : E i = (1 - w) * E a + w * E b := by linarith only [hwprod]
    have hs : s i < (1 - w) * s a + w * s b := by
      apply lt_of_mul_lt_mul_right _ hd.le
      calc
        s i * (E b - E a) < (E b - E i) * s a + (E i - E a) * s b := by linarith only [hmul]
        _ = ((1 - w) * s a + w * s b) * (E b - E a) := by
          rw [← hwprod, show E b - E i = (1 - w) * (E b - E a) by linarith only [hwprod]]
          ring
    exact (lt_irrefl _ (h ▸ shell_entropy_lt_reconstructed_of_chord E s i a b w hw hw1 hE hs))
  suffices ∃ β : ℝ, (∀ j ∈ higher, slope j ≤ β) ∧ (∀ j ∈ lower, β ≤ slope j) by
    obtain ⟨β, hupper, hlower⟩ := this
    refine ⟨β, fun j => ?_⟩
    rcases lt_trichotomy (E j) (E i) with hj | hj | hj
    · have hβ := hlower j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      exact sub_le_iff_le_add'.mp ((le_div_iff_of_neg (sub_neg.mpr hj)).mp hβ)
    · by_contra! hs
      have hEq : E i = (1 - (0 : ℝ)) * E j + 0 * E j := by simpa using hj.symm
      have hStrict : s i < (1 - (0 : ℝ)) * s j + 0 * s j := by simpa [hj] using hs
      exact (lt_irrefl _ (h ▸ shell_entropy_lt_reconstructed_of_chord E s i j j 0
        (by simp) (by simp) hEq hStrict))
    · have hβ := hupper j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      exact sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr hj)).mp hβ)
  by_cases hHigher : higher.Nonempty
  · exact ⟨higher.sup' hHigher slope, fun j hj => Finset.le_sup' slope hj,
      fun _ ha => Finset.sup'_le _ _ (fun _ hb => compatible ha hb)⟩
  · have hnone (j : ι) (hj : j ∈ higher) : False := hHigher ⟨j, hj⟩
    by_cases hLower : lower.Nonempty
    · exact ⟨lower.inf' hLower slope, fun j hj => (hnone j hj).elim,
        fun _ hj => Finset.inf'_le _ hj⟩
    · exact ⟨0, fun j hj => (hnone j hj).elim, fun j hj => (hLower ⟨j, hj⟩).elim⟩

/-- The finite Laplace bound for the canonical negative log-partition function. -/
theorem shell_logFreeEnergy_bounds (E s : ι → ℝ) (β n : ℝ) (hn : 0 < n) :
    shellVariationalFreeEnergy E s β - Real.log (Fintype.card ι : ℝ) / n ≤ shellLogFreeEnergy E s β n ∧
      shellLogFreeEnergy E s β n ≤ shellVariationalFreeEnergy E s β := by
  let Z := ∑ i, Real.exp (n * (s i - β * E i))
  have hterm (i : ι) : Real.exp (n * (s i - β * E i)) ≤ Z :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos (n * (s j - β * E j))).le) (Finset.mem_univ i)
  change shellVariationalFreeEnergy E s β - Real.log (Fintype.card ι : ℝ) / n ≤ -Real.log Z / n ∧
    -Real.log Z / n ≤ shellVariationalFreeEnergy E s β
  constructor
  · have hZ : Z ≤ (Fintype.card ι : ℝ) * Real.exp (-(n * shellVariationalFreeEnergy E s β)) := by
      calc
        Z ≤ ∑ _ : ι, Real.exp (-(n * shellVariationalFreeEnergy E s β)) := by
          refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
          have hi := shellEntropy_le E s i β
          nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hi)]
        _ = _ := by simp [nsmul_eq_mul]
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hZpos := (Real.exp_pos (n * (s i - β * E i))).trans_le (hterm i)
    have hlog := Real.log_le_log hZpos hZ
    rw [Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Real.exp_ne_zero _),
      Real.log_exp] at hlog
    apply (le_div_iff₀ hn).2
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  · apply Finset.le_inf'
    intro i _
    have hlog := Real.log_le_log (Real.exp_pos _) (hterm i)
    rw [Real.log_exp] at hlog
    apply (div_le_iff₀ hn).2
    convert neg_le_neg hlog using 1
    ring

end Coelestis.StatMech
