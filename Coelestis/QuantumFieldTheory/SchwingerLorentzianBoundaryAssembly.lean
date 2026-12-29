import Coelestis.QuantumFieldTheory.SchwingerClockwiseDeterminantAssembly
import Coelestis.QuantumFieldTheory.SchwingerLorentzianBoundaryGreen
import Coelestis.QuantumFieldTheory.SchwingerLorentzianGreenPatching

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

private theorem schwinger_boundary_trace_log_im_congr {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α β : ι → ℂ)
    (h : ∀ i ∈ s, (Complex.log (α i)).re = (Complex.log (β i)).re) :
    (schwingerTwoSpinTraceLog s α).im = (schwingerTwoSpinTraceLog s β).im := by
  unfold schwingerTwoSpinTraceLog
  simp only [Matrix.trace_diagonal, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => h i.1.val i.1.property)

set_option maxHeartbeats 400000 in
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
  dsimp only
  intro hCover
  obtain ⟨u, v, huv, hLimit⟩ :=
    schwinger_switched_joint_determinant_full_clockwise_limit b m hb hm L T r hL hr hWidth
      hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells hCover
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n : ℕ) (k : ℤ) := (2 * Real.pi / L n) * (k : ℝ)
  have hVac (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwinger_dirac_boundary_vacuum_normalization b (p n k) (M n j) (T n)
      (by dsimp only [M]; positivity) (u n j k) (v n j k)
  choose u₀ v₀ h₀ using hVac
  refine ⟨u, v, u₀, v₀, huv, fun n j k => ⟨(h₀ n j k).1, (h₀ n j k).2.1,
    (h₀ n j k).2.2.1, (h₀ n j k).2.2.2.1⟩, ?_⟩
  apply hLimit.congr
  intro n
  let s := (cells n).product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n))
  let α (i : (ℤ × ℤ) × ℤ) := schwingerNegativeBandAmplitude (p n i.2 + b * T n) (M n i.1)
    (u n i.1 i.2 (T n)) (v n i.1 i.2 (T n))
  let β (i : (ℤ × ℤ) × ℤ) := schwingerDiracBoundaryRatioDet (p n i.2 + b * T n) (p n i.2)
    (M n i.1) (T n) (u n i.1 i.2) (v n i.1 i.2) (u₀ n i.1 i.2) (v₀ n i.1 i.2)
  have hIm : (schwingerTwoSpinTraceLog s α).im = (schwingerTwoSpinTraceLog s β).im :=
    schwinger_boundary_trace_log_im_congr s α β fun i _ => by
      have h : (-I * Complex.log (β i)).im = (-I * Complex.log (α i)).im :=
        (h₀ n i.1 i.2).2.2.2.2.2
      simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] at h
      exact (neg_injective h).symm
  exact congrArg (fun x : ℝ => 2 * x / (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) hIm

set_option maxHeartbeats 400000 in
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
  dsimp only
  intro hCover
  classical
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n : ℕ) (k : ℤ) := (2 * Real.pi / L n) * (k : ℝ)
  let pOut (n : ℕ) (k : ℤ) := p n k + b * T n
  let bins (n : ℕ) := schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
  have hT (n : ℕ) : 0 < T n := (mul_pos two_pos (hr n)).trans_le (hWidth n)
  have hM (n : ℕ) (j : ℤ × ℤ) : 0 < M n j := by dsimp only [M]; positivity
  have hFamily (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwinger_prepared_dirac_parameter_family 0 (p n k) (M n j) (hM n j)
  choose u v hMode hNorm hInit hPrep using hFamily
  have hMode' (n : ℕ) (j : ℤ × ℤ) (k : ℤ) (z : ℝ) :
      IsSchwingerDiracMode z (p n k) (M n j) (u n j k z) (v n j k z) := by
    simpa only [zero_add] using hMode n j k z
  have hProducts (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwinger_prepared_bulk_vacuum_product (p n k) (M n j) (T n) b (hM n j)
      (hT n) hb (u n j k) (v n j k) (hMode' n j k) (hNorm n j k)
        (hInit n j k) (hPrep n j k)
  choose N A hSquare hWitness using hProducts
  let D (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwingerFixedRowBulkProduct (pOut n k) (M n j) (T n)
      (u n j k) (v n j k) (N n j k) (fun i => (i : ℝ) * b / (N n j k))
      (A n j k) (hSquare n j k) *
      schwingerDiracBoundaryRatioDet (pOut n k) (p n k) (M n j) (T n)
        (u n j k 0) (v n j k 0) (u n j k 0) (v n j k 0)
  refine ⟨u, v, D, fun n j k z => ⟨hMode' n j k z, hNorm n j k z,
    (hInit n j k z).1, (hInit n j k z).2, hPrep n j k z⟩, ?_, ?_⟩
  · intro n j k
    exact ⟨N n j k, A n j k, hSquare n j k,
      (hWitness n j k).1, (hWitness n j k).2.1, rfl⟩
  let U (n : ℕ) (j : ℤ × ℤ) (k : ℤ) := u n j k b
  let V (n : ℕ) (j : ℤ × ℤ) (k : ℤ) := v n j k b
  have hVac (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :
      ‖schwingerNegativeBandAmplitude (p n k) (M n j)
        (u n j k 0 (T n)) (v n j k 0 (T n))‖ = 1 :=
    schwinger_prepared_zero_slope_unit_modulus (p n k) (M n j) (T n)
      (hM n j) (hT n).le (u n j k 0) (v n j k 0) (hMode' n j k 0)
        (hNorm n j k 0) (hPrep n j k 0)
  have hMod (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :
      ‖D n j k‖ =
        ‖schwingerNegativeBandAmplitude (pOut n k) (M n j)
          (U n j k (T n)) (V n j k (T n))‖ := by
    have hne : schwingerNegativeBandAmplitude (p n k) (M n j)
        (u n j k 0 (T n)) (v n j k 0 (T n)) ≠ 0 :=
      norm_pos_iff.mp (by rw [hVac n j k]; exact zero_lt_one)
    have hEq : D n j k = schwingerDiracBoundaryRatioDet (pOut n k) (p n k) (M n j) (T n)
        (u n j k b) (v n j k b) (u n j k 0) (v n j k 0) := (hWitness n j k).2.2
    rw [hEq, schwinger_dirac_boundary_ratio_det _ _ _ _ _ _ _ _ hne, norm_div, hVac n j k, div_one] <;> rfl
  rw [(schwinger_clockwise_full_decay b m hb hm).limUnder_eq]
  apply (schwinger_switched_joint_cell_integral_tendsto b m 0 hb hm L T r hL hr hWidth
    hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells U V hCover
      (fun n j k _ => ⟨hMode' n j k b, hNorm n j k b, hPrep n j k b⟩)).congr
  intro n
  rw [schwinger_switched_cell_integral_eq_determinant b m (L n) (T n) (r n) hb hm (hT n).le
    (Npos n) (Nneg n) n (cells n) (U n) (V n)
    (fun j _ k _ => ⟨hMode' n j k b, hNorm n j k b, hPrep n j k b⟩)]
  let s := (cells n).product (bins n)
  let α (i : (ℤ × ℤ) × ℤ) := schwingerNegativeBandAmplitude (pOut n i.2) (M n i.1)
    (U n i.1 i.2 (T n)) (V n i.1 i.2 (T n))
  have hIm : (schwingerTwoSpinTraceLog s α).im =
      (schwingerTwoSpinTraceLog s (fun i => D n i.1 i.2)).im :=
    schwinger_boundary_trace_log_im_congr s α (fun i => D n i.1 i.2) (fun i _ => by
      rw [Complex.log_re, Complex.log_re]
      exact congrArg Real.log (hMod n i.1 i.2).symm)
  exact congrArg (fun x : ℝ => 2 * x / (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) hIm

end Coelestis.QuantumFieldTheory
