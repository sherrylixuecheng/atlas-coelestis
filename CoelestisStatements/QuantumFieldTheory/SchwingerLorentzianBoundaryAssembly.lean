import CoelestisStatements.QuantumFieldTheory.SchwingerClockwiseDeterminantAssembly
import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianBoundaryGreen
import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianGreenPatching

/-!
# Joint switched limit of the vacuum-relative boundary determinant

On each independently prepared spinor block, divide the finite-time
mixed-boundary determinant by its zero-field reference. The imaginary
part of the resulting logarithmic action is unchanged because the
reference has unit modulus. Summing the two spin copies on each
retained channel gives the same joint limit as the absolutely
integrable, renormalized clockwise proper-time prescription.

The boundary-relative determinants act on the finite-time mode data.
A spectral determinant for the entire Lorentzian spacetime operator
requires separate analysis. Catalogue parent QF-25.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The regulated two-spin logarithmic action from the vacuum-relative
Dirac boundary operators. -/
noncomputable def schwingerSwitchedBoundaryAction (b m L T r : ℝ) (Npos Nneg : ℕ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) (u v u₀ v₀ : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℂ :=
  let bins := cells.product (schwingerSwitchedLongitudinalBins b L T r Npos Nneg)
  schwingerTwoSpinTraceLog bins fun i =>
    let M := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n i.1).1 ^ 2 +
      (schwingerTransverseCellPoint n i.1).2 ^ 2)
    let p := (2 * Real.pi / L) * (i.2 : ℝ)
    schwingerDiracBoundaryRatioDet (p + b * T) p M T
      (u i.1 i.2) (v i.1 i.2) (u₀ i.1 i.2) (v₀ i.1 i.2)

/-- Prepared switched and zero-field Dirac modes realize the joint
vacuum-relative boundary determinant limit. -/
theorem schwinger_switched_joint_boundary_full_clockwise_limit (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ u v u₀ v₀ : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ,
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) ∧
      (∀ n j k, IsSchwingerDiracMode 0 (p n k) (M n j) (u₀ n j k) (v₀ n j k) ∧
        (∀ t, Complex.normSq (u₀ n j k t) + Complex.normSq (v₀ n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u₀ n j k 0) (v₀ n j k 0) = 0 ∧
        Function.Bijective (schwingerDiracMixedBoundaryUpdate (p n k) (M n j) (T n)
          (u₀ n j k) (v₀ n j k))) ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedBoundaryAction b m (L n) (T n) (r n) (Npos n) (Nneg n)
          n (cells n) (u n) (v n) (u₀ n) (v₀ n)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (limUnder (𝓝[>] (0 : ℝ))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  sorry

/-- The finite spinor channels can be realized by bulk Green
determinants and a vacuum boundary correction before taking the
joint limit. Each channel uses genuine time-L² operators and its
own admissible coupling partition. -/
theorem schwinger_switched_joint_bulk_full_clockwise_limit (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ (u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℝ → ℂ) (D : ℕ → (ℤ × ℤ) → ℤ → ℂ),
      (∀ n j k z, IsSchwingerDiracMode z (p n k) (M n j) (u n j k z) (v n j k z) ∧
        (∀ t, Complex.normSq (u n j k z t) + Complex.normSq (v n j k z t) = 1) ∧
        u n j k z 0 = u n j k 0 0 ∧ v n j k z 0 = v n j k 0 0 ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k z 0) (v n j k z 0) = 0) ∧
      (∀ n j k, ∃ (N : ℕ) (A : ℕ → SchwingerDiracTimeOperator (T n))
          (hSquare : ∀ i, (A i * A i).IsTraceClass),
        let w := fun i : ℕ => (i : ℝ) * b / N
        let pOut := p n k + b * T n
        0 < N ∧
        (∀ i < N, (A i).IsHilbertSchmidt ∧
          IsSchwingerFixedRowBulkBase pOut (M n j) (T n)
            (u n j k (w i)) (v n j k (w i)) (A i) ∧
          0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) ∧
        D n j k =
          schwingerFixedRowBulkProduct pOut (M n j) (T n)
            (u n j k) (v n j k) N w A hSquare *
          schwingerDiracBoundaryRatioDet pOut (p n k) (M n j) (T n)
            (u n j k 0) (v n j k 0) (u n j k 0) (v n j k 0)) ∧
      Tendsto (fun n =>
        2 * (schwingerTwoSpinTraceLog ((cells n).product (bins n))
          (fun i => D n i.1 i.2)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (limUnder (𝓝[>] (0 : ℝ))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  sorry

end Coelestis.QuantumFieldTheory
