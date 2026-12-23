import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# AM-18 · AC Stark shift and Autler–Townes splitting of a driven transition (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/AutlerTownes.lean`, under the same
names and with the same definitions.

Proof sketch:
1. `H = [[0, Ω/2], [Ω/2, -Δ]]` has trace `-Δ` and determinant `-Ω²/4`, so
   `det(λ - H) = λ² + Δλ - Ω²/4 = (λ - λ₊)(λ - λ₋)` with `λ± = (-Δ ± s)/2`,
   `s = √(Δ² + Ω²)`, because `λ₊ + λ₋ = -Δ` and `λ₊λ₋ = (Δ² - s²)/4 = -Ω²/4`.
2. With `z = Δ + iΩ`, `‖z‖ = s` and `2θ = arg z`, Mathlib's `Complex.cos_arg` and
   `Complex.sin_arg` give `cos 2θ = Δ/s`, `sin 2θ = Ω/s` when `s > 0`. Substituting
   `Δ = s(cos²θ - sin²θ)` and `Ω = 2s sin θ cos θ`, the eigenvector equations reduce to multiples of
   `sin²θ + cos²θ = 1`. For `s = 0` the matrix is zero.
3. Light shift, `Δ > 0`: `λ₊ = (s - Δ)/2 = Ω²/(2(s + Δ))` and
   `Ω²/(4Δ) - λ₊ = Ω⁴/(4Δ(s + Δ)²) ∈ [0, Ω⁴/(16Δ³)]` because `s + Δ ≥ 2Δ`. The case `Δ < 0` follows
   by the symmetry `Δ ↦ -Δ`, which exchanges `λ₊` and `-λ₋`.
4. Probe lines: rows 1 and 2 of `H v = (0 + ω) v` give, with `x = ω - ω₀`,
   `(x² + Δx - Ω²/4) v₁ = 0`, so `v₁ ≠ 0` forces `x = λ±`. Conversely `v = (0, Ω/2, x)` is an
   eigenvector with `v₁ = Ω/2 ≠ 0`.

Catalogue id AM-18 (propositions AM-18.1–AM-18.8).
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- The rotating-wave Hamiltonian of a two-level atom driven by a classical monochromatic field,
in the frame rotating at the drive frequency, `ħ = 1`, basis `0 = |g⟩`, `1 = |e⟩`:
`H = [[0, Ω/2], [Ω/2, -Δ]]` with detuning `Δ = ω_L - ω₀` and real Rabi frequency `Ω`. -/
noncomputable def drivenHamiltonian (Δ Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Ω / 2; Ω / 2, -Δ]

/-- The generalized Rabi frequency `s = √(Δ² + Ω²)`. -/
noncomputable def generalizedRabi (Δ Ω : ℝ) : ℝ := √(Δ ^ 2 + Ω ^ 2)

/-- The upper dressed energy `λ₊ = (-Δ + √(Δ² + Ω²))/2`. -/
noncomputable def dressedPlus (Δ Ω : ℝ) : ℝ := (-Δ + generalizedRabi Δ Ω) / 2

/-- The lower dressed energy `λ₋ = (-Δ - √(Δ² + Ω²))/2`. -/
noncomputable def dressedMinus (Δ Ω : ℝ) : ℝ := (-Δ - generalizedRabi Δ Ω) / 2

/-- The dressed-state mixing angle `θ = ½ arg(Δ + iΩ)`. -/
noncomputable def drivenMixingAngle (Δ Ω : ℝ) : ℝ := Complex.arg ⟨Δ, Ω⟩ / 2

/-- The AC Stark (light) shift of the ground state: for `Δ ≠ 0` the dressed energy that tends to
the bare ground energy `0` as `Ω → 0`, namely `λ₊` for `Δ > 0` and `λ₋` for `Δ < 0`. At `Δ = 0`
and nonzero drive the states are equal mixtures and the choice `λ₊` is a convention. -/
noncomputable def lightShift (Δ Ω : ℝ) : ℝ :=
  if 0 ≤ Δ then dressedPlus Δ Ω else dressedMinus Δ Ω

/-- The three-level Autler–Townes Hamiltonian (ladder), `ħ = 1`, basis `0 = |a⟩` (probe lower level,
energy `0`), `1 = |b⟩` (probed level, energy `ω₀`), `2 = |c⟩` (coupled to `|b⟩` by the strong field,
in the frame rotating at the coupling frequency, energy `ω₀ - Δ`), coupling `Ω/2` between
`|b⟩` and `|c⟩`; the weak probe is not part of `H`. -/
noncomputable def autlerTownesHamiltonian (ω₀ Δ Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, ω₀, Ω / 2; 0, Ω / 2, ω₀ - Δ]

/-- A weak probe coupling `|0⟩ ↔ |1⟩` has a line at signed energy difference `ω` from
`|0⟩` (energy `H 0 0`) when some eigenvector `v` of `H` has energy `H 0 0 + ω` and a
nonzero probe matrix element `v 1`. For absorption at positive frequency require `ω > 0`;
the first-order line weight for a normalized vector is proportional to `|v 1|²`. -/
def IsProbeLine (H : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ) : Prop :=
  ∃ v : Fin 3 → ℝ, H *ᵥ v = (H 0 0 + ω) • v ∧ v 1 ≠ 0

/-! ### Auxiliary lemmas -/

private lemma rabi_sq (Δ Ω : ℝ) : generalizedRabi Δ Ω ^ 2 = Δ ^ 2 + Ω ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma rabi_nonneg (Δ Ω : ℝ) : 0 ≤ generalizedRabi Δ Ω := Real.sqrt_nonneg _

private lemma norm_z (Δ Ω : ℝ) : ‖(⟨Δ, Ω⟩ : ℂ)‖ = generalizedRabi Δ Ω := by
  rw [Complex.norm_def, Complex.normSq_apply, generalizedRabi]
  congr 1; ring

private lemma dressed_quadratic (Δ Ω x : ℝ) :
    x ^ 2 + Δ * x - Ω ^ 2 / 4 = (x - dressedPlus Δ Ω) * (x - dressedMinus Δ Ω) := by
  have hs := rabi_sq Δ Ω
  unfold dressedPlus dressedMinus
  linear_combination (1 / 4 : ℝ) * hs

/-- Light-shift bound for positive detuning, as a statement about any `s ≥ 0` with
`s² = Δ² + Ω²`. -/
private lemma shift_bound_pos (Δ Ω s : ℝ) (hΔ : 0 < Δ) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = Δ ^ 2 + Ω ^ 2) :
    |(-Δ + s) / 2 - Ω ^ 2 / (4 * Δ)| ≤ Ω ^ 4 / (16 * Δ ^ 3) ∧
      |(-Δ + s) / 2| ≤ Ω ^ 2 / (4 * Δ) := by
  have hsΔ : Δ ≤ s := by nlinarith [sq_nonneg Ω]
  have hpos : 0 < s + Δ := by linarith
  have hΩ4 : Ω ^ 4 = (s - Δ) ^ 2 * (s + Δ) ^ 2 := by
    have hΩ2 : Ω ^ 2 = s ^ 2 - Δ ^ 2 := by linarith
    rw [show Ω ^ 4 = (Ω ^ 2) ^ 2 by ring, hΩ2]; ring
  have key : Ω ^ 2 / (4 * Δ) - (-Δ + s) / 2 = (s - Δ) ^ 2 / (4 * Δ) := by
    field_simp
    linear_combination (-2 : ℝ) * hs2
  have hk0 : 0 ≤ (s - Δ) ^ 2 / (4 * Δ) := by positivity
  have hk1 : (s - Δ) ^ 2 / (4 * Δ) ≤ Ω ^ 4 / (16 * Δ ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hΩ4]
    have h := mul_nonneg (mul_nonneg (sq_nonneg (s - Δ)) hΔ.le)
      (mul_nonneg (sub_nonneg.2 hsΔ) (by linarith : (0 : ℝ) ≤ s + 3 * Δ))
    nlinarith [h]
  refine ⟨?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-! ### Results -/

/-- AM-18.1. Dressed energies: `det(λ·1 - H) = (λ - λ₊)(λ - λ₋)` with
`λ± = (-Δ ± √(Δ² + Ω²))/2`; their sum is `-Δ`, their product `-Ω²/4` and their difference
the generalized Rabi frequency `√(Δ² + Ω²)`. -/
theorem drivenHamiltonian_det_sub (Δ Ω l : ℝ) :
    Matrix.det (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - drivenHamiltonian Δ Ω) =
        (l - dressedPlus Δ Ω) * (l - dressedMinus Δ Ω) ∧
      dressedPlus Δ Ω + dressedMinus Δ Ω = -Δ ∧
      dressedPlus Δ Ω * dressedMinus Δ Ω = -(Ω ^ 2 / 4) ∧
      dressedPlus Δ Ω - dressedMinus Δ Ω = generalizedRabi Δ Ω := by
  have hs := rabi_sq Δ Ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← dressed_quadratic, Matrix.det_fin_two]
    simp [drivenHamiltonian]; ring
  · unfold dressedPlus dressedMinus; ring
  · unfold dressedPlus dressedMinus; linear_combination (-(1 : ℝ) / 4) * hs
  · unfold dressedPlus dressedMinus; ring

/-- AM-18.2. The mixing angle: for `(Δ, Ω) ≠ 0`, `cos 2θ = Δ/s`, `sin 2θ = Ω/s`, and the bare-state
populations of the upper dressed state are `cos²θ = (1 + Δ/s)/2` (ground) and
`sin²θ = (1 - Δ/s)/2` (excited), `s = √(Δ² + Ω²)`. -/
theorem drivenMixingAngle_cos_sin (Δ Ω : ℝ) (hNonzero : 0 < Δ ^ 2 + Ω ^ 2) :
    Real.cos (2 * drivenMixingAngle Δ Ω) = Δ / generalizedRabi Δ Ω ∧
      Real.sin (2 * drivenMixingAngle Δ Ω) = Ω / generalizedRabi Δ Ω ∧
      Real.cos (drivenMixingAngle Δ Ω) ^ 2 = (1 + Δ / generalizedRabi Δ Ω) / 2 ∧
      Real.sin (drivenMixingAngle Δ Ω) ^ 2 = (1 - Δ / generalizedRabi Δ Ω) / 2 := by
  have hz : (⟨Δ, Ω⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hNonzero; norm_num at hNonzero
  have h2 : 2 * drivenMixingAngle Δ Ω = Complex.arg ⟨Δ, Ω⟩ := by
    unfold drivenMixingAngle; ring
  have hc : Real.cos (2 * drivenMixingAngle Δ Ω) = Δ / generalizedRabi Δ Ω := by
    rw [h2, Complex.cos_arg hz, norm_z]
  have hs : Real.sin (2 * drivenMixingAngle Δ Ω) = Ω / generalizedRabi Δ Ω := by
    rw [h2, Complex.sin_arg, norm_z]
  refine ⟨hc, hs, ?_, ?_⟩
  · rw [← hc, Real.cos_two_mul]; ring
  · rw [← hc, Real.cos_two_mul, Real.sin_sq]; ring

/-- AM-18.3. Dressed eigenvectors: `|+⟩ = cos θ |g⟩ + sin θ |e⟩` and `|-⟩ = -sin θ |g⟩ + cos θ |e⟩`,
with `θ = ½ arg(Δ + iΩ)`, are eigenvectors of `H` with energies `λ₊` and `λ₋`. -/
theorem drivenHamiltonian_mulVec_eigen (Δ Ω : ℝ) :
    drivenHamiltonian Δ Ω *ᵥ
        ![Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] =
      dressedPlus Δ Ω •
        ![Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] ∧
    drivenHamiltonian Δ Ω *ᵥ
        ![-Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] =
      dressedMinus Δ Ω •
        ![-Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] := by
  rcases (add_nonneg (sq_nonneg Δ) (sq_nonneg Ω)).lt_or_eq with hpos | hzero
  · obtain ⟨hc, hs, -, -⟩ := drivenMixingAngle_cos_sin Δ Ω hpos
    have hS : generalizedRabi Δ Ω ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold dressedPlus dressedMinus
    set θ := drivenMixingAngle Δ Ω
    set s := generalizedRabi Δ Ω
    clear_value θ s
    have hΔ : Δ = s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
      rw [← Real.cos_two_mul', hc]; field_simp
    have hΩ : Ω = s * (2 * Real.sin θ * Real.cos θ) := by
      rw [← Real.sin_two_mul, hs]; field_simp
    have hpy := Real.sin_sq_add_cos_sq θ
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [drivenHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      rw [hΔ, hΩ]
    · linear_combination (s * Real.cos θ / 2) * hpy
    · linear_combination (s * Real.sin θ / 2) * hpy
    · linear_combination (s * Real.sin θ / 2) * hpy
    · linear_combination (-(s * Real.cos θ / 2)) * hpy
  · have hΔ : Δ = 0 := by nlinarith [sq_nonneg Δ, sq_nonneg Ω]
    have hΩ : Ω = 0 := by nlinarith [sq_nonneg Δ, sq_nonneg Ω]
    subst hΔ hΩ
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [drivenHamiltonian, dressedPlus, dressedMinus, generalizedRabi, Matrix.mulVec,
        dotProduct]

/-- AM-18.4. Resonance `Δ = 0`: the dressed energies are `±|Ω|/2`, the splitting is `|Ω|`, and for
`Ω > 0` the mixing angle is `π/4` (equal superpositions). Off resonance the splitting
`√(Δ² + Ω²)` is never smaller than `|Ω|`, with equality only at `Δ = 0`. -/
theorem driven_resonance (Δ Ω : ℝ) :
    dressedPlus 0 Ω = |Ω| / 2 ∧ dressedMinus 0 Ω = -(|Ω| / 2) ∧ generalizedRabi 0 Ω = |Ω| ∧
      (0 < Ω → drivenMixingAngle 0 Ω = Real.pi / 4) ∧
      |Ω| ≤ generalizedRabi Δ Ω ∧ (generalizedRabi Δ Ω = |Ω| ↔ Δ = 0) := by
  have h0 : generalizedRabi 0 Ω = |Ω| := by
    simp [generalizedRabi, Real.sqrt_sq_eq_abs]
  refine ⟨?_, ?_, h0, ?_, ?_, ?_⟩
  · simp [dressedPlus, h0]
  · simp [dressedMinus, h0]; ring
  · intro hΩ
    unfold drivenMixingAngle
    have : (⟨0, Ω⟩ : ℂ) = (Ω : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_ofReal_mul hΩ, Complex.arg_I]; ring
  · rw [generalizedRabi, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Δ])
  · rw [generalizedRabi, ← Real.sqrt_sq_eq_abs]
    constructor
    · intro h
      have := congrArg (· ^ 2) h
      simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Δ ^ 2 + Ω ^ 2),
        Real.sq_sqrt (sq_nonneg Ω)] at this
      nlinarith [sq_nonneg Δ]
    · rintro rfl; simp

/-- AM-18.5. The ground-state light shift is a dressed energy, the one closer to the bare ground
energy `0`; the excited level is shifted by the opposite amount, its dressed energy being
`-Δ - lightShift`. -/
theorem lightShift_dressed (Δ Ω : ℝ) :
    Matrix.det (lightShift Δ Ω • (1 : Matrix (Fin 2) (Fin 2) ℝ) - drivenHamiltonian Δ Ω) = 0 ∧
      Matrix.det ((-Δ - lightShift Δ Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        drivenHamiltonian Δ Ω) = 0 ∧
      |lightShift Δ Ω| ≤ |-Δ - lightShift Δ Ω| := by
  have hs0 := rabi_nonneg Δ Ω
  have hs := rabi_sq Δ Ω
  have hsabs : |Δ| ≤ generalizedRabi Δ Ω := by
    rw [← abs_of_nonneg hs0]; exact sq_le_sq.mp (by nlinarith [sq_nonneg Ω])
  obtain ⟨hl, hr⟩ := abs_le.mp hsabs
  obtain ⟨-, hsum, -, -⟩ := drivenHamiltonian_det_sub Δ Ω 0
  unfold lightShift
  split_ifs with hΔ
  · have hother : -Δ - dressedPlus Δ Ω = dressedMinus Δ Ω := by linarith
    rw [hother, (drivenHamiltonian_det_sub Δ Ω _).1, (drivenHamiltonian_det_sub Δ Ω _).1]
    refine ⟨by ring, by ring, ?_⟩
    unfold dressedPlus dressedMinus
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have hother : -Δ - dressedMinus Δ Ω = dressedPlus Δ Ω := by linarith
    rw [hother, (drivenHamiltonian_det_sub Δ Ω _).1, (drivenHamiltonian_det_sub Δ Ω _).1]
    refine ⟨by ring, by ring, ?_⟩
    unfold dressedPlus dressedMinus
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- AM-18.6. AC Stark shift with an explicit error bound: for every `Δ ≠ 0` and every `Ω`,
`|lightShift - Ω²/(4Δ)| ≤ Ω⁴/(16|Δ|³)` and `|lightShift| ≤ Ω²/(4|Δ|)`. Hence the light shift is
`Ω²/(4Δ)` to leading order in `Ω/Δ` (positive for blue detuning `Δ > 0`, negative for red). -/
theorem lightShift_approx (Δ Ω : ℝ) (hΔ : Δ ≠ 0) :
    |lightShift Δ Ω - Ω ^ 2 / (4 * Δ)| ≤ Ω ^ 4 / (16 * |Δ| ^ 3) ∧
      |lightShift Δ Ω| ≤ Ω ^ 2 / (4 * |Δ|) := by
  have hs0 := rabi_nonneg Δ Ω
  have hs := rabi_sq Δ Ω
  unfold lightShift dressedPlus dressedMinus
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · simp only [show ¬(0 ≤ Δ) from not_le.mpr hneg, ↓reduceIte]
    rw [abs_of_neg hneg]
    obtain ⟨h1, h2⟩ := shift_bound_pos (-Δ) Ω (generalizedRabi Δ Ω) (by linarith) hs0
      (by rw [hs]; ring)
    refine ⟨?_, ?_⟩
    · rw [show (-Δ - generalizedRabi Δ Ω) / 2 - Ω ^ 2 / (4 * Δ) =
          -((- -Δ + generalizedRabi Δ Ω) / 2 - Ω ^ 2 / (4 * -Δ)) by
            field_simp; ring, abs_neg]
      exact h1
    · rw [show (-Δ - generalizedRabi Δ Ω) / 2 = -((- -Δ + generalizedRabi Δ Ω) / 2) by ring,
        abs_neg]
      exact h2
  · simp only [hpos.le, ↓reduceIte]
    rw [abs_of_pos hpos]
    exact shift_bound_pos Δ Ω (generalizedRabi Δ Ω) hpos hs0 hs

/-- AM-18.7. With `Ω ≠ 0`, the weak probe has lines at signed energy differences
`ω₀ + λ₊` and `ω₀ + λ₋` (`λ± = (-Δ ± √(Δ² + Ω²))/2`). Positive-frequency absorption requires
the corresponding difference to be positive. The splitting is `√(Δ² + Ω²)`, equal to `|Ω|` on
resonance. The probe level `|a⟩` is an eigenstate of energy `0`. -/
theorem autlerTownes_probeLine_iff (ω₀ Δ Ω : ℝ) (hΩ : Ω ≠ 0) (ω : ℝ) :
    (autlerTownesHamiltonian ω₀ Δ Ω *ᵥ Pi.single 0 1 = 0) ∧
      (IsProbeLine (autlerTownesHamiltonian ω₀ Δ Ω) ω ↔
        ω = ω₀ + dressedPlus Δ Ω ∨ ω = ω₀ + dressedMinus Δ Ω) ∧
      (ω₀ + dressedPlus Δ Ω) - (ω₀ + dressedMinus Δ Ω) = generalizedRabi Δ Ω := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · ext i; fin_cases i <;>
      simp [autlerTownesHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rintro ⟨v, hv, hv1⟩
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp [autlerTownesHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e1 e2
    have hq : ((ω - ω₀) ^ 2 + Δ * (ω - ω₀) - Ω ^ 2 / 4) * v 1 = 0 := by
      linear_combination (-(ω - ω₀ + Δ)) * e1 + (-(Ω / 2)) * e2
    rw [dressed_quadratic] at hq
    rcases mul_eq_zero.mp hq with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · left; linarith
      · right; linarith
    · exact absurd h hv1
  · intro hω
    have hx : (ω - ω₀) ^ 2 + Δ * (ω - ω₀) - Ω ^ 2 / 4 = 0 := by
      rw [dressed_quadratic]
      rcases hω with h | h <;> rw [h] <;> ring
    refine ⟨![0, Ω / 2, ω - ω₀], ?_, by simpa using hΩ⟩
    ext i; fin_cases i <;>
      simp [autlerTownesHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · linear_combination (-1 : ℝ) * hx
  · exact (drivenHamiltonian_det_sub Δ Ω 0).2.2.2 ▸ by ring

/-- AM-18.8. Line strengths of the doublet: `(0, cos θ, sin θ)` and `(0, -sin θ, cos θ)` are
normalized eigenvectors of the Autler–Townes Hamiltonian with energies `ω₀ + λ₊` and `ω₀ + λ₋`;
their probe matrix elements are `cos θ` and `-sin θ`, so the two lines have relative weights
`cos²θ = (1 + Δ/s)/2` and `sin²θ = (1 - Δ/s)/2` when `(Δ, Ω) ≠ 0`. -/
theorem autlerTownes_mulVec_eigen (ω₀ Δ Ω : ℝ) :
    autlerTownesHamiltonian ω₀ Δ Ω *ᵥ
        ![0, Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] =
      (ω₀ + dressedPlus Δ Ω) •
        ![0, Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] ∧
    autlerTownesHamiltonian ω₀ Δ Ω *ᵥ
        ![0, -Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] =
      (ω₀ + dressedMinus Δ Ω) •
        ![0, -Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] := by
  obtain ⟨hp, hm⟩ := drivenHamiltonian_mulVec_eigen Δ Ω
  have p0 := congrFun hp 0
  have p1 := congrFun hp 1
  have m0 := congrFun hm 0
  have m1 := congrFun hm 1
  simp [drivenHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at p0 p1 m0 m1
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [autlerTownesHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination p0
  · linear_combination p1
  · linear_combination m0
  · linear_combination m1

end Coelestis.AMOPhysics
