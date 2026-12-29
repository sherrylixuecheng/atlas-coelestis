import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates

/-!
# SP-06 · Native harmonic-oscillator spectral Thomas–Reiche–Kuhn sum

For the actual Physlib anisotropic oscillator, the position operator along any
Cartesian coordinate maps a normalized Hermite eigenstate to the two explicit
adjacent states in that coordinate. This is a Schwartz-vector identity, and
hence a Hilbert-space vector identity. The signed oscillator strengths, using
the exact energy gaps, are nᵢ+1 upward and −nᵢ downward. At the lower endpoint
nᵢ=0 the lowering amplitude vanishes.

The two exact neighboring terms sum to one for each reference eigenstate. The
vector identity accounts for the entire position-applied state, even when the
energies are degenerate. No independent completeness statement for the oscillator
spectrum or continuum contribution of other Hamiltonians is used.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDHilbertSpace Constants MeasureTheory

namespace Coelestis.Spectroscopy

/-- Raise the selected Cartesian occupation by one. -/
def harmonicTRKUp {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  Function.update n i (n i + 1)

/-- Lower the selected occupation by one, using the natural-number predecessor at zero. -/
def harmonicTRKDown {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  Function.update n i (n i - 1)

/-- The real coefficient multiplying a neighboring oscillator state for a given ladder weight. -/
def harmonicTRKLadderCoefficient {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d) (a : ℝ) : ℝ :=
  Q.ξ i / Real.sqrt 2 * Real.sqrt a

/-- The native position-applied oscillator eigenstate in its actual Hilbert space. -/
def harmonicTRKPositionState {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) : Q.HS :=
  schwartzIncl volume (positionCLM i (Q.eigenfunction n))

/-- Signed dimensionless oscillator strength from the native Hilbert-space matrix element. -/
def harmonicTRKStrength {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n k : Fin d → ℕ) : ℝ :=
  2 * Q.m / (ℏ : ℝ) ^ 2 * (Q.eigenEnergy k - Q.eigenEnergy n) *
    ‖inner ℂ (Q.eigenstate k : Q.HS) (harmonicTRKPositionState Q i n)‖ ^ 2


/-- The actual Schwartz position image and its Hilbert-space image have exactly the same
two-neighbor decomposition. -/
theorem harmonic_trk_position_neighbors {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) :
    positionCLM i (Q.eigenfunction n) =
      (harmonicTRKLadderCoefficient Q i (n i) : ℂ) • Q.eigenfunction (harmonicTRKDown i n) +
      (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) •
        Q.eigenfunction (harmonicTRKUp i n) ∧
    harmonicTRKPositionState Q i n =
      (harmonicTRKLadderCoefficient Q i (n i) : ℂ) • (Q.eigenstate (harmonicTRKDown i n) : Q.HS) +
      (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) •
        (Q.eigenstate (harmonicTRKUp i n) : Q.HS) := by
  have hSchwartz : positionCLM i (Q.eigenfunction n) =
      (harmonicTRKLadderCoefficient Q i (n i) : ℂ) • Q.eigenfunction (harmonicTRKDown i n) +
      (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) •
        Q.eigenfunction (harmonicTRKUp i n) := by
    rw [Q.position_eq_lowering_add_raising i, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, Q.lowering_eigenfunction, Q.raising_eigenfunction,
      smul_add, smul_smul, smul_smul]
    simp only [harmonicTRKLadderCoefficient, Complex.ofReal_mul, Complex.ofReal_div,
      harmonicTRKDown, harmonicTRKUp]
  have hIncl (k : Fin d → ℕ) :
      schwartzIncl (volume : Measure (Space d)) (Q.eigenfunction k) =
        (Q.eigenstate k : Q.HS) := by
    rw [Q.eigenstate_eq]
    exact (SchwartzSubmodule.schwartzEquiv_apply_coe (Q.eigenfunction k)).symm
  refine ⟨hSchwartz, ?_⟩
  simp only [harmonicTRKPositionState, hSchwartz, map_add, map_smul, hIncl]

private theorem harmonic_trk_update_gap {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) (k : ℕ) :
    Q.eigenEnergy (Function.update n i k) - Q.eigenEnergy n =
      (ℏ : ℝ) * Q.ω i * ((k : ℝ) - n i) := by
  let f (j : Fin d) := (ℏ : ℝ) * Q.ω j * ((Function.update n i k j : ℝ) + 1 / 2)
  let g (j : Fin d) := (ℏ : ℝ) * Q.ω j * ((n j : ℝ) + 1 / 2)
  have hSame : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, g, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Q.eigenEnergy_eq, Q.eigenEnergy_eq]
  change (∑ j, f j) - (∑ j, g j) = _
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ g (Finset.mem_univ i), hSame]
  simp only [f, g, Function.update_self]
  ring

private theorem harmonic_trk_neighbors_ne {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
    harmonicTRKUp i n ≠ harmonicTRKDown i n := by
  intro h
  have hi := congrArg (fun k : Fin d → ℕ => k i) h
  simp only [harmonicTRKUp, harmonicTRKDown, Function.update_self] at hi
  omega

private theorem harmonic_trk_coefficient_norm_sq {d : ℕ} (Q : HarmonicOscillator d)
    (i : Fin d) (a : ℝ) (ha : 0 ≤ a) :
    ‖(harmonicTRKLadderCoefficient Q i a : ℂ)‖ ^ 2 =
      ((ℏ : ℝ) / (Q.m * Q.ω i)) / 2 * a := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, harmonicTRKLadderCoefficient,
    mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt ha, Q.ξ_sq]

private theorem harmonic_trk_normalization {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (a : ℝ) (ha : 0 ≤ a) :
    2 * Q.m / (ℏ : ℝ) ^ 2 * ((ℏ : ℝ) * Q.ω i) *
      ‖(harmonicTRKLadderCoefficient Q i a : ℂ)‖ ^ 2 = a := by
  rw [harmonic_trk_coefficient_norm_sq Q i a ha]
  field_simp [Q.m_ne_zero, Q.ω_ne_zero i, ℏ_ne_zero]
  <;> ring

private theorem harmonic_trk_matrix_element {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n k : Fin d → ℕ) :
    inner ℂ (Q.eigenstate k : Q.HS) (harmonicTRKPositionState Q i n) =
      (if k = harmonicTRKDown i n then (harmonicTRKLadderCoefficient Q i (n i) : ℂ) else 0) +
      (if k = harmonicTRKUp i n then (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ)
        else 0) := by
  classical
  rw [(harmonic_trk_position_neighbors Q i n).2, inner_add_right,
    inner_smul_right, inner_smul_right, Q.eigenstates_orthonormal, Q.eigenstates_orthonormal]
  by_cases hD : k = harmonicTRKDown i n <;> by_cases hU : k = harmonicTRKUp i n <;>
    simp [KroneckerDelta.kroneckerDelta, hD, hU]

/-- The two native matrix elements carry the exact signed oscillator strengths.
All other native matrix elements vanish. At nᵢ=0 the downward matrix element is zero. -/
theorem harmonic_trk_signed_strengths {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) :
    harmonicTRKStrength Q i n (harmonicTRKUp i n) = (n i : ℝ) + 1 ∧
    harmonicTRKStrength Q i n (harmonicTRKDown i n) = -(n i : ℝ) ∧
    (∀ k : Fin d → ℕ, k ≠ harmonicTRKUp i n → k ≠ harmonicTRKDown i n →
      inner ℂ (Q.eigenstate k : Q.HS) (harmonicTRKPositionState Q i n) = 0) ∧
    (n i = 0 →
      inner ℂ (Q.eigenstate (harmonicTRKDown i n) : Q.HS) (harmonicTRKPositionState Q i n) = 0) := by
  classical
  have hDistinct := harmonic_trk_neighbors_ne i n
  have hUpMatrix :
      inner ℂ (Q.eigenstate (harmonicTRKUp i n) : Q.HS) (harmonicTRKPositionState Q i n) =
        (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) := by
    rw [harmonic_trk_matrix_element]
    simp [hDistinct]
  have hDownMatrix :
      inner ℂ (Q.eigenstate (harmonicTRKDown i n) : Q.HS) (harmonicTRKPositionState Q i n) =
        (harmonicTRKLadderCoefficient Q i (n i) : ℂ) := by
    rw [harmonic_trk_matrix_element]
    simp [hDistinct.symm]
  have hUpGap : Q.eigenEnergy (harmonicTRKUp i n) - Q.eigenEnergy n = (ℏ : ℝ) * Q.ω i := by
    rw [harmonicTRKUp, harmonic_trk_update_gap]
    push_cast
    ring
  have hDownZero (hn : n i = 0) :
      inner ℂ (Q.eigenstate (harmonicTRKDown i n) : Q.HS) (harmonicTRKPositionState Q i n) = 0 := by
    rw [hDownMatrix]
    simp [harmonicTRKLadderCoefficient, hn]
  refine ⟨?_, ?_, ?_, hDownZero⟩
  · rw [harmonicTRKStrength, hUpGap, hUpMatrix]
    exact harmonic_trk_normalization Q i ((n i : ℝ) + 1) (by positivity)
  · rcases Nat.eq_zero_or_pos (n i) with hn | hn
    · simp [harmonicTRKStrength, hDownZero hn, hn]
    · have hDownGap : Q.eigenEnergy (harmonicTRKDown i n) - Q.eigenEnergy n =
          -((ℏ : ℝ) * Q.ω i) := by
        rw [harmonicTRKDown, harmonic_trk_update_gap, Nat.cast_sub (by omega : 1 ≤ n i)]
        simp only [Nat.cast_one]
        ring
      rw [harmonicTRKStrength, hDownGap, hDownMatrix, mul_neg, neg_mul,
        harmonic_trk_normalization Q i _ (by positivity)]
  · intro k hkU hkD
    rw [harmonic_trk_matrix_element]
    simp [hkD, hkU]

/-- The signed oscillator-strength series for an arbitrary native Cartesian oscillator
eigenstate has sum one along each Cartesian coordinate. -/
theorem harmonic_trk_spectral_sum {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) : HasSum (fun k => harmonicTRKStrength Q i n k) 1 := by
  classical
  have hStrength := harmonic_trk_signed_strengths Q i n
  let up := harmonicTRKUp i n
  let down := harmonicTRKDown i n
  have hDistinct : up ≠ down := harmonic_trk_neighbors_ne i n
  have hFn : (fun k => harmonicTRKStrength Q i n k) = fun k =>
      (if k = up then (n i : ℝ) + 1 else 0) + (if k = down then -(n i : ℝ) else 0) := by
    funext k
    by_cases hk : k = up
    · subst k
      rw [if_pos rfl, if_neg hDistinct, add_zero]
      exact hStrength.1
    · by_cases hl : k = down
      · subst k
        rw [if_neg hk, if_pos rfl, zero_add]
        exact hStrength.2.1
      · have hZero := hStrength.2.2.1 k hk hl
        simp [hk, hl, harmonicTRKStrength, hZero]
  have hValue : ((n i : ℝ) + 1) + -(n i : ℝ) = 1 := by ring
  rw [hFn]
  simpa only [hValue] using
    ((hasSum_ite_eq up ((n i : ℝ) + 1)).add (hasSum_ite_eq down (-(n i : ℝ))))

end Coelestis.Spectroscopy
