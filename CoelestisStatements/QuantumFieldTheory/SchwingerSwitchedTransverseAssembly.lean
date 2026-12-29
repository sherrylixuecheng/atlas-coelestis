import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedLongitudinalAssembly
import CoelestisStatements.QuantumFieldTheory.SchwingerTransverseGrid

/-!
# Finite transverse meshes and a diagonal limit for switched Schwinger rates

The transverse reference law is integrated on the infinite square mesh
by summing its cell contributions. Finite selections containing an
expanding square approximate that sum at each mesh resolution. At a
fixed finite selection of transverse modes, the individual longitudinal
switched rate limits can be summed, and a cofinal diagonal is
chosen to approximate the limiting finite mesh rate.

The spin factor is two and the transverse phase-space measure is
d²p/(2π)². The diagonal takes longitudinal limits at each fixed finite
mesh before refining it. It gives no uniform assertion for arbitrary
simultaneous longitudinal and transverse cutoffs. Identification with a
renormalized effective action is separate.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Lower-left transverse momentum at a square mesh index. -/
noncomputable def schwingerTransverseCellPoint (n : ℕ) (j : ℤ × ℤ) : ℝ × ℝ :=
  ((j.1 : ℝ) / ((n : ℝ) + 1), (j.2 : ℝ) / ((n : ℝ) + 1))

/-- The transverse reference log loss summed over finitely many cells,
with cell area and the two-spin phase-space normalization. -/
noncomputable def schwingerTransverseMeshReference (b m : ℝ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) : ℝ :=
  (2 * b / (2 * Real.pi) ^ 3) * ∑ j ∈ cells,
    (((n : ℝ) + 1) ^ 2)⁻¹ * (-Real.log (1 - schwingerModeOccupation b m
      (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2))

/-- The fully regulated two-spin rate is the normalized logarithm of
the joint finite product over periodic longitudinal and transverse labels. -/
noncomputable def schwingerSwitchedMeshRate (b M₀ L T r : ℝ) (Npos Nneg : ℕ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℝ :=
  let longitudinal := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
  let M := fun j => Real.sqrt (M₀ ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let q := fun i : (ℤ × ℤ) × ℤ =>
    schwingerPositiveEnergyWeight ((2 * Real.pi / L) * (i.2 : ℝ) + b * T) (M i.1)
      (u i.1 i.2 T) (v i.1 i.2 T)
  show ℝ from -Real.log (spinorVacuumProduct (cells.product longitudinal) (fun _ => 2) q) /
    (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)

/-- Finite transverse meshes with an expanding square of included
cells can approximate the integrated reference rate. -/
theorem schwinger_finite_transverse_mesh_exists (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    ∃ mesh : ℕ → Finset (ℤ × ℤ),
      (∀ n : ℕ, let K := ((n : ℤ) + 1) ^ 2
        (Finset.Icc (-K) K).product (Finset.Icc (-K) K) ⊆ mesh n) ∧
      Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
        (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
          Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2)) := by
  sorry

/-- On any finite transverse meshes with the reference limit, the
physical modewise longitudinal limits imply the existence of a
diagonal limit for the actual joint vacuum-persistence products. -/
theorem schwinger_switched_transverse_product_diagonal (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (mesh : ℕ → Finset (ℤ × ℤ)) (L T r : ℕ → ℕ → ℝ) (Npos Nneg : ℕ → ℕ → ℕ)
    (u v : ℕ → ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ)
    (hL : ∀ n s, 0 < L n s) (hT : ∀ n s, 0 < T n s)
    (hr : ∀ n s, 0 < r n s) (hWidth : ∀ n s, 2 * r n s ≤ T n s)
    (hSchedules : ∀ n, Tendsto (L n) atTop atTop ∧ Tendsto (T n) atTop atTop ∧
      Tendsto (r n) atTop atTop ∧ Tendsto (fun s => r n s / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => (b * r n s) ^ 2 / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => L n s * T n s) atTop atTop)
    (hMesh : Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
        Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2))) :
    let bins := fun n s => schwingerSwitchedLongitudinalBins b (L n s) (T n s) (r n s) (Npos n s) (Nneg n s)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    (∀ n j, j ∈ mesh n → (∀ s, 2 * M n j ≤ b * r n s) ∧
      (∀ s k, k ∈ bins n s → IsSchwingerDiracMode b ((2 * Real.pi / L n s) * (k : ℝ))
        (M n j) (u n s j k) (v n s j k)) ∧
      (∀ s k, k ∈ bins n s → ∀ x,
        Complex.normSq (u n s j k x) + Complex.normSq (v n s j k x) = 1) ∧
      (∀ s k, k ∈ bins n s → schwingerPositiveEnergyWeight ((2 * Real.pi / L n s) * (k : ℝ))
        (M n j) (u n s j k 0) (v n s j k 0) = 0)) →
    ∃ stage : ℕ → ℕ, Tendsto stage atTop atTop ∧
      Tendsto (fun n => L n (stage n)) atTop atTop ∧
      Tendsto (fun n => T n (stage n)) atTop atTop ∧
      Tendsto (fun n => r n (stage n)) atTop atTop ∧
      Tendsto (fun n => schwingerSwitchedMeshRate b m (L n (stage n)) (T n (stage n)) (r n (stage n))
        (Npos n (stage n)) (Nneg n (stage n)) n (mesh n) (u n (stage n)) (v n (stage n))) atTop
        (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
          Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2)) := by
  sorry

end Coelestis.QuantumFieldTheory
