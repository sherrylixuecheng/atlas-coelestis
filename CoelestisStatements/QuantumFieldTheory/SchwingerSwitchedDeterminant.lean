import CoelestisStatements.QuantumFieldTheory.SchwingerProperTimeContour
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
  sorry

/-- The determinant is the finite tensor vacuum amplitude and its
squared modulus is the two-spin no-pair product. -/
theorem schwinger_two_spin_overlap_determinant {ι : Type*} [DecidableEq ι] (s : Finset ι) (α β : ι → ℂ) :
    let a := fun i : ↥(s : Set ι) × Fin 2 => α i.1.val
    let c := fun i : ↥(s : Set ι) × Fin 2 => β i.1.val
    (schwingerTwoSpinOverlap s α).det =
      schwingerFockGate a c (fun _ => 0) (fun _ => 0) ∧
    Complex.normSq (schwingerTwoSpinOverlap s α).det =
      ∏ i ∈ s, Complex.normSq (α i) ^ 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
