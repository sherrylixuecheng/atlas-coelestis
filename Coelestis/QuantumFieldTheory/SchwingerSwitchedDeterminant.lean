import Coelestis.QuantumFieldTheory.SchwingerProperTimeContour
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Finite Dirac in–out determinant for switched Schwinger modes

Project the evolved in-state onto a normalized negative-energy out-state
in each two-component Dirac block. The two-spin vacuum amplitude is the
determinant of this diagonal negative-band overlap block. The finite
trace-log action exponentiates to that amplitude. Any action with the
same exponential has the same imaginary part, and phases in the
endpoint spin frames also leave this imaginary part unchanged.

This is the finite in–out formulation of Kim, Lee and Yoon,
arXiv:0807.2696, Sec. II.B, applied to the finite switched model.
The imaginary density equals the switched log-persistence density
and therefore has its causal proper-time limit on the cofinal diagonal.
The equality is for the imaginary density. An operator determinant
of the continuum spacetime Dirac operator and the real part of the
renormalized effective action require separate constructions.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Negative-band survival amplitude at output kinetic momentum `p`.
The chosen real unit eigenvector is proportional to
`(M, −(sqrt(p²+M²)+p))` for positive transverse mass `M`. -/
noncomputable def schwingerNegativeBandAmplitude (p M : ℝ) (u v : ℂ) : ℂ :=
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  let d := Real.sqrt (M ^ 2 + (E + p) ^ 2)
  (↑(M / d) : ℂ) * u + (↑(-(E + p) / d) : ℂ) * v

/-- Independent overlap channels, with both spin copies of each mode. -/
noncomputable def schwingerTwoSpinOverlap {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℂ) :
    Matrix (↥(s : Set ι) × Fin 2) (↥(s : Set ι) × Fin 2) ℂ :=
  Matrix.diagonal (fun i => α i.1.val)

/-- Finite in–out action obtained by the trace of the entrywise principal
logs of the negative-band overlap eigenvalues. -/
noncomputable def schwingerTwoSpinTraceLog {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℂ) : ℂ :=
  -Complex.I * Matrix.trace
    (Matrix.diagonal (fun i : ↥(s : Set ι) × Fin 2 => Complex.log (α i.1.val)))

/-- The two-spin trace-log action for the actual modes on the switched mesh. -/
noncomputable def schwingerSwitchedMeshAction (b m L T r : ℝ) (Npos Nneg : ℕ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℂ :=
  let bins := cells.product (schwingerSwitchedLongitudinalBins b L T r Npos Nneg)
  schwingerTwoSpinTraceLog bins fun i =>
    let M := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n i.1).1 ^ 2 +
      (schwingerTransverseCellPoint n i.1).2 ^ 2)
    schwingerNegativeBandAmplitude ((2 * Real.pi / L) * (i.2 : ℝ) + b * T) M
      (u i.1 i.2 T) (v i.1 i.2 T)

/-- The survival amplitude is the negative-band overlap and its squared
modulus complements the positive-band occupation. -/
theorem schwinger_negative_band_amplitude_normSq (p M : ℝ) (hM : 0 < M) (u v : ℂ)
    (hNorm : Complex.normSq u + Complex.normSq v = 1) :
    Complex.normSq (schwingerNegativeBandAmplitude p M u v) =
      1 - schwingerPositiveEnergyWeight p M u v := by
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  let d := Real.sqrt (M ^ 2 + (E + p) ^ 2)
  let x := M / d
  let y := -(E + p) / d
  have hE0 : 0 < p ^ 2 + M ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg p) (sq_pos_of_pos hM)
  have hd0 : 0 < M ^ 2 + (E + p) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hM) (sq_nonneg _)
  have hE : 0 < E := Real.sqrt_pos.2 hE0
  have hd : 0 < d := Real.sqrt_pos.2 hd0
  have hEsq : E ^ 2 = p ^ 2 + M ^ 2 := Real.sq_sqrt hE0.le
  have hdsq : d ^ 2 = M ^ 2 + (E + p) ^ 2 := Real.sq_sqrt hd0.le
  have hDform : d ^ 2 = 2 * E * (E + p) := by nlinarith only [hEsq, hdsq]
  have hEp : E + p ≠ 0 := by
    intro h
    rw [h, mul_zero] at hDform
    exact (pow_ne_zero _ hd.ne') hDform
  have hFactor : (E - p) * (E + p) = M ^ 2 := by nlinarith only [hEsq]
  have hx : x ^ 2 = (1 - p / E) / 2 := by
    dsimp only [x]
    rw [div_pow, hDform, ← hFactor]
    field_simp [hE.ne', hEp] <;> ring
  have hy : y ^ 2 = (1 + p / E) / 2 := by
    dsimp only [y]
    rw [div_pow, neg_sq, hDform]
    field_simp [hE.ne', hEp] <;> ring
  have hxy : 2 * x * y = -(M / E) := by
    calc
      _ = -(2 * M * (E + p)) / d ^ 2 := by
        dsimp only [x, y]
        field_simp [hd.ne'] <;> ring
      _ = _ := by rw [hDform]; field_simp [hE.ne', hEp] <;> ring
  have hOverlap : Complex.normSq ((x : ℂ) * u + (y : ℂ) * v) =
      x ^ 2 * Complex.normSq u + y ^ 2 * Complex.normSq v +
      (2 * x * y) * (starRingEnd ℂ u * v).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  change Complex.normSq ((x : ℂ) * u + (y : ℂ) * v) =
    1 - (((1 + p / E) * Complex.normSq u + (1 - p / E) * Complex.normSq v) / 2 +
      M / E * (starRingEnd ℂ u * v).re)
  rw [hOverlap, hx, hy, hxy]
  linear_combination hNorm

/-- The determinant is the finite tensor vacuum amplitude and its
squared modulus is the two-spin no-pair product. -/
theorem schwinger_two_spin_overlap_determinant {ι : Type*} [DecidableEq ι] (s : Finset ι) (α β : ι → ℂ) :
    let a := fun i : ↥(s : Set ι) × Fin 2 => α i.1.val
    let c := fun i : ↥(s : Set ι) × Fin 2 => β i.1.val
    (schwingerTwoSpinOverlap s α).det =
      schwingerFockGate a c (fun _ => 0) (fun _ => 0) ∧
    Complex.normSq (schwingerTwoSpinOverlap s α).det =
      ∏ i ∈ s, Complex.normSq (α i) ^ 2 := by
  dsimp only
  have hD (γ : ι → ℂ) : (schwingerTwoSpinOverlap s γ).det =
      ∏ i : ↥(s : Set ι) × Fin 2, γ i.1.val := Matrix.det_diagonal
  constructor
  · rw [hD]
    rfl
  · rw [hD, map_prod, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, ← pow_two]
    exact Finset.prod_finset_coe (fun i => Complex.normSq (α i) ^ 2) s

private theorem schwinger_trace_log_exponent {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℂ) (hNonzero : ∀ i ∈ s, α i ≠ 0) :
    Complex.exp (Complex.I * schwingerTwoSpinTraceLog s α) =
      (schwingerTwoSpinOverlap s α).det := by
  have hCancel (z : ℂ) : Complex.I * (-Complex.I * z) = z := by
    calc
      _ = -(Complex.I * Complex.I) * z := by ring
      _ = z := by simp [Complex.I_mul_I]
  simp only [schwingerTwoSpinTraceLog, schwingerTwoSpinOverlap,
    Matrix.trace_diagonal, Matrix.det_diagonal, hCancel, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Complex.exp_log (hNonzero i.1.val i.1.property)

private theorem schwinger_imaginary_action_of_amplitude (A D : ℂ)
    (hExp : Complex.exp (Complex.I * A) = D) :
    2 * A.im = -Real.log (Complex.normSq D) := by
  have hNorm := congrArg (fun z : ℂ => ‖z‖) hExp
  simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub] at hNorm
  rw [← Complex.sq_norm, Real.log_pow, ← hNorm, Real.log_exp]
  ring

/-- The trace-log exponentiates to the determinant when the channels
have nonzero survival. Every logarithm branch gives the same imaginary
action. Unit phase changes leave the imaginary action invariant. -/
theorem schwinger_two_spin_trace_log {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℂ) (hNonzero : ∀ i ∈ s, α i ≠ 0) :
    let D := (schwingerTwoSpinOverlap s α).det
    Complex.exp (Complex.I * schwingerTwoSpinTraceLog s α) = D ∧
    (∀ A : ℂ, Complex.exp (Complex.I * A) = D →
      2 * A.im = -Real.log (Complex.normSq D)) ∧
    (∀ phase : ι → ℂ, (∀ i ∈ s, Complex.normSq (phase i) = 1) →
      (schwingerTwoSpinTraceLog s (fun i => phase i * α i)).im =
        (schwingerTwoSpinTraceLog s α).im) := by
  dsimp only
  have hTrace := schwinger_trace_log_exponent s α hNonzero
  refine ⟨hTrace, fun A hA => schwinger_imaginary_action_of_amplitude A _ hA, ?_⟩
  intro phase hPhase
  let α' := fun i => phase i * α i
  have hNonzero' (i : ι) (hi : i ∈ s) : α' i ≠ 0 := by
    apply mul_ne_zero _ (hNonzero i hi)
    intro hz
    simpa [hz] using hPhase i hi
  have hTrace' := schwinger_trace_log_exponent s α' hNonzero'
  have hNorm :
      Complex.normSq (schwingerTwoSpinOverlap s α').det =
        Complex.normSq (schwingerTwoSpinOverlap s α).det := by
    rw [(schwinger_two_spin_overlap_determinant s α' (fun _ => 0)).2,
      (schwinger_two_spin_overlap_determinant s α (fun _ => 0)).2]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [α', Complex.normSq_mul, hPhase i hi, one_mul]
  have hLeft := schwinger_imaginary_action_of_amplitude _ _ hTrace'
  have hRight := schwinger_imaginary_action_of_amplitude _ _ hTrace
  rw [hNorm] at hLeft
  change (schwingerTwoSpinTraceLog s α').im = _
  linarith only [hLeft, hRight]

/-- The imaginary trace-log density is the normalized finite log loss
for the Dirac initial-value solutions prepared in the negative band. -/
theorem schwinger_switched_mesh_action_imaginary (b m L T r : ℝ) (hb : 0 < b)
    (hm : 0 < m) (hT : 0 ≤ T) (Npos Nneg : ℕ) (n : ℕ) (cells : Finset (ℤ × ℤ))
    (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    let bins := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
    (∀ j ∈ cells, ∀ k ∈ bins, IsSchwingerDiracMode b (p k) (M j) (u j k) (v j k) ∧
      (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (u j k 0) (v j k 0) = 0) →
    2 * (schwingerSwitchedMeshAction b m L T r Npos Nneg n cells u v).im /
        (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2) =
      schwingerSwitchedMeshRate b m L T r Npos Nneg n cells u v := by
  dsimp only
  intro hPhysical
  let M (j : ℤ × ℤ) := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (k : ℤ) := (2 * Real.pi / L) * (k : ℝ)
  let longitudinal := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
  let bins := cells.product longitudinal
  let α (i : (ℤ × ℤ) × ℤ) := schwingerNegativeBandAmplitude (p i.2 + b * T) (M i.1)
    (u i.1 i.2 T) (v i.1 i.2 T)
  let q (i : (ℤ × ℤ) × ℤ) := schwingerPositiveEnergyWeight (p i.2 + b * T) (M i.1)
    (u i.1 i.2 T) (v i.1 i.2 T)
  have hMass (j : ℤ × ℤ) : 0 < M j := by dsimp only [M]; positivity
  have hSurvive (i : (ℤ × ℤ) × ℤ) (hi : i ∈ bins) : Complex.normSq (α i) = 1 - q i := by
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hi
    exact schwinger_negative_band_amplitude_normSq _ _ (hMass i.1) _ _
      ((hPhysical i.1 hj i.2 hk).2.1 T)
  have hNonzero (i : (ℤ × ℤ) × ℤ) (hi : i ∈ bins) : α i ≠ 0 := by
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hi
    obtain ⟨hMode, hNorm, hPrepare⟩ := hPhysical i.1 hj i.2 hk
    have hEdge : -|p i.2| ≤ p i.2 + b * 0 ∨ p i.2 + b * T ≤ |p i.2| :=
      Or.inl (by simpa only [mul_zero, add_zero] using neg_abs_le (p i.2))
    have h := schwinger_switch_edge_log_loss_bound b (p i.2) (M i.1) 0 T |p i.2|
      hb (hMass i.1) hT (abs_nonneg _) hEdge (u i.1 i.2) (v i.1 i.2) hMode hNorm
      (by simpa only [mul_zero, add_zero] using hPrepare)
    have hQ : 0 < 1 - q i := h.1.trans_le h.2.1
    exact Complex.normSq_pos.mp ((hSurvive i hi).symm ▸ hQ)
  have hAction := schwinger_two_spin_trace_log bins α hNonzero
  have hIm := hAction.2.1 (schwingerTwoSpinTraceLog bins α) hAction.1
  have hVac : Complex.normSq (schwingerTwoSpinOverlap bins α).det =
      spinorVacuumProduct bins (fun _ => 2) q := by
    rw [(schwinger_two_spin_overlap_determinant bins α (fun _ => 0)).2, spinorVacuumProduct]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hSurvive i hi]
  rw [hVac] at hIm
  change 2 * (schwingerTwoSpinTraceLog bins α).im / _ =
    -Real.log (spinorVacuumProduct bins (fun _ => 2) q) / _
  rw [hIm]

/-- The normalized imaginary density from finite Dirac overlap
determinants converges along the cofinal switched diagonal to the
causal proper-time imaginary density. -/
theorem schwinger_switched_determinant_proper_time (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (mesh : ℕ → Finset (ℤ × ℤ)) (L T r : ℕ → ℕ → ℝ) (Npos Nneg : ℕ → ℕ → ℕ)
    (hL : ∀ n s, 0 < L n s) (hT : ∀ n s, 0 < T n s)
    (hr : ∀ n s, 0 < r n s) (hWidth : ∀ n s, 2 * r n s ≤ T n s)
    (hSchedules : ∀ n, Tendsto (L n) atTop atTop ∧ Tendsto (T n) atTop atTop ∧
      Tendsto (r n) atTop atTop ∧ Tendsto (fun s => r n s / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => (b * r n s) ^ 2 / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => L n s * T n s) atTop atTop)
    (hMesh : Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
        Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2))) :
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n s (k : ℤ) => (2 * Real.pi / L n s) * (k : ℝ)
    (∀ n s j, j ∈ mesh n → 2 * M n j ≤ b * r n s) →
    ∃ (u v : ℕ → ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) (stage : ℕ → ℕ),
      (∀ n s j k, IsSchwingerDiracMode b (p n s k) (M n j) (u n s j k) (v n s j k) ∧
        (∀ t, Complex.normSq (u n s j k t) + Complex.normSq (v n s j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n s k) (M n j) (u n s j k 0) (v n s j k 0) = 0) ∧
      Tendsto stage atTop atTop ∧
      Tendsto (fun n => L n (stage n)) atTop atTop ∧
      Tendsto (fun n => T n (stage n)) atTop atTop ∧
      Tendsto (fun n => r n (stage n)) atTop atTop ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedMeshAction b m (L n (stage n)) (T n (stage n)) (r n (stage n))
          (Npos n (stage n)) (Nneg n (stage n)) n (mesh n) (u n (stage n)) (v n (stage n))).im /
          (L n (stage n) * T n (stage n) * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
        (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  dsimp only
  intro hGap
  obtain ⟨u, v, stage, hMode, hs, hLs, hTs, hrs, hLimit⟩ :=
    schwinger_switched_transverse_proper_time b m δ hb hm mesh L T r Npos Nneg
      hL hT hr hWidth hSchedules hMesh hGap
  refine ⟨u, v, stage, hMode, hs, hLs, hTs, hrs, ?_⟩
  apply hLimit.congr'
  exact Filter.Eventually.of_forall fun n =>
    (schwinger_switched_mesh_action_imaginary b m (L n (stage n)) (T n (stage n))
      (r n (stage n)) hb hm (hT n (stage n)).le (Npos n (stage n)) (Nneg n (stage n))
      n (mesh n) (u n (stage n)) (v n (stage n))
      (fun j _ k _ => hMode n (stage n) j k)).symm

/-- There is a cofinal switched approximation without a supplied mesh
or pulse schedule. The mesh contains an expanding square at every
resolution. Its total transverse mass controls the switch margin,
and the pulse duration grows cubically in that margin. -/
theorem schwinger_switched_determinant_exists_cofinal (b m δ : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hδ : 0 < δ ∧ δ ≤ Real.pi / (2 * b)) :
    ∃ mesh : ℕ → Finset (ℤ × ℤ),
      (∀ n : ℕ, let K := ((n : ℤ) + 1) ^ 2
        (Finset.Icc (-K) K).product (Finset.Icc (-K) K) ⊆ mesh n) ∧
      let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
        (schwingerTransverseCellPoint n j).2 ^ 2)
      let R := fun n (s : ℕ) => (s : ℝ) + (1 + 2 / b * ∑ j ∈ mesh n, M n j)
      let T := fun n s => 2 * (R n s) ^ 3
      let p := fun n s (k : ℤ) => (2 * Real.pi / R n s) * (k : ℝ)
      ∃ (u v : ℕ → ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) (stage : ℕ → ℕ),
        (∀ n s j k, IsSchwingerDiracMode b (p n s k) (M n j) (u n s j k) (v n s j k) ∧
          (∀ t, Complex.normSq (u n s j k t) + Complex.normSq (v n s j k t) = 1) ∧
          schwingerPositiveEnergyWeight (p n s k) (M n j) (u n s j k 0) (v n s j k 0) = 0) ∧
        Tendsto stage atTop atTop ∧
        Tendsto (fun n => R n (stage n)) atTop atTop ∧
        Tendsto (fun n => T n (stage n)) atTop atTop ∧
        Tendsto (fun n =>
          2 * (schwingerSwitchedMeshAction b m (R n (stage n)) (T n (stage n))
            (R n (stage n)) (stage n) (stage n) n (mesh n)
            (u n (stage n)) (v n (stage n))).im /
            (R n (stage n) * T n (stage n) * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
          (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  obtain ⟨mesh, hSquare, hMesh⟩ := schwinger_finite_transverse_mesh_exists b m hb hm
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 +
    (schwingerTransverseCellPoint n j).1 ^ 2 + (schwingerTransverseCellPoint n j).2 ^ 2)
  let total (n : ℕ) := ∑ j ∈ mesh n, M n j
  let R (n s : ℕ) := (s : ℝ) + (1 + 2 / b * total n)
  let T (n s : ℕ) := 2 * (R n s) ^ 3
  have hMass (n : ℕ) (j : ℤ × ℤ) : 0 ≤ M n j := Real.sqrt_nonneg _
  have hTotal (n : ℕ) : 0 ≤ total n := Finset.sum_nonneg fun j _ => hMass n j
  have hRone (n s : ℕ) : 1 ≤ R n s := by
    have hTime : 0 ≤ (s : ℝ) := by positivity
    have hExtra := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb.le) (hTotal n)
    dsimp only [R]
    linarith
  have hRpos (n s : ℕ) : 0 < R n s := zero_lt_one.trans_le (hRone n s)
  have hTpos (n s : ℕ) : 0 < T n s := by
    dsimp only [T]
    exact mul_pos two_pos (pow_pos (hRpos n s) 3)
  have hWidth (n s : ℕ) : 2 * R n s ≤ T n s := by
    have hSq : (1 : ℝ) ≤ (R n s) ^ 2 := one_le_pow₀ (hRone n s)
    calc
      2 * R n s = (2 * R n s) * 1 := (mul_one _).symm
      _ ≤ (2 * R n s) * (R n s) ^ 2 :=
        mul_le_mul_of_nonneg_left hSq (mul_nonneg two_pos.le (hRpos n s).le)
      _ = T n s := by dsimp only [T]; ring
  have hGap (n s j) (hj : j ∈ mesh n) : 2 * M n j ≤ b * R n s := by
    have hBound : M n j ≤ total n :=
      Finset.single_le_sum (fun i _ => hMass n i) hj
    have hScale : b * R n s = b * (s : ℝ) + b + 2 * total n := by
      dsimp only [R]
      field_simp [hb.ne'] <;> ring
    rw [hScale]
    linarith only [hBound, hb, mul_nonneg hb.le (show (0 : ℝ) ≤ (s : ℝ) by positivity)]
  have hSchedules (n : ℕ) :
      Tendsto (R n) atTop atTop ∧ Tendsto (T n) atTop atTop ∧
      Tendsto (R n) atTop atTop ∧ Tendsto (fun s => R n s / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => (b * R n s) ^ 2 / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => R n s * T n s) atTop atTop := by
    have hRgrow : Tendsto (R n) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
    have hSq : Tendsto (fun s => (R n s) ^ 2) atTop atTop := by
      simpa only [pow_two] using hRgrow.atTop_mul_atTop₀ hRgrow
    have hCube : Tendsto (fun s => (R n s) ^ 3) atTop atTop := by
      simpa only [pow_succ] using hSq.atTop_mul_atTop₀ hRgrow
    have hTgrow : Tendsto (T n) atTop atTop := hCube.const_mul_atTop two_pos
    have hRelative : Tendsto (fun s => R n s / T n s) atTop (𝓝 0) := by
      have hD : Tendsto (fun s => 2 * (R n s) ^ 2) atTop atTop :=
        hSq.const_mul_atTop two_pos
      have h : Tendsto (fun s => 1 / (2 * (R n s) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hD
      apply h.congr'
      exact Filter.Eventually.of_forall fun s => by
        dsimp only [T]
        field_simp [(hRpos n s).ne'] <;> ring
    have hThin : Tendsto (fun s => (b * R n s) ^ 2 / T n s) atTop (𝓝 0) := by
      have h : Tendsto (fun s => (b ^ 2 / 2) / R n s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hRgrow
      apply h.congr'
      exact Filter.Eventually.of_forall fun s => by
        dsimp only [T]
        field_simp [(hRpos n s).ne'] <;> ring
    exact ⟨hRgrow, hTgrow, hRgrow, hRelative, hThin,
      hRgrow.atTop_mul_atTop₀ hTgrow⟩
  obtain ⟨u, v, stage, hMode, hStage, hL, hT, _, hLimit⟩ :=
    schwinger_switched_determinant_proper_time b m δ hb hm mesh R T R
      (fun _ s => s) (fun _ s => s) hRpos hTpos hRpos hWidth hSchedules hMesh hGap
  exact ⟨mesh, hSquare, u, v, stage, hMode, hStage, hL, hT, hLimit⟩

end Coelestis.QuantumFieldTheory
