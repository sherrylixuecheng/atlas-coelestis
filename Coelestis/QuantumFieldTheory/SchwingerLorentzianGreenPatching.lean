import Coelestis.QuantumFieldTheory.SchwingerLorentzianGreenCoupling
import Coelestis.QuantumFieldTheory.SchwingerSwitchedEdgeBands

/-!
# Finite products of locally regularized Dirac determinants

For one fixed outgoing row and an invertible compact coupling path,
a positive minimum of the terminal coefficient controls each Green
inverse. A sufficiently fine mesh therefore puts every step inside
its own Neumann disk. The local operator determinants multiply to
the normalized boundary determinant. Changing the outgoing row at
the terminal coupling contributes a separate boundary factor.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped BigOperators Interval Matrix

namespace Coelestis.QuantumFieldTheory

abbrev SchwingerDiracTimeOperator (T : ℝ) :=
  Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T)

/-- The operator at this node is the mixed Green kernel composed
with the unit-slope perturbation. Clamping extends the multiplier
outside the support of the restricted time measure. -/
def IsSchwingerFixedRowBulkBase (p M T : ℝ) (u v : ℝ → ℂ)
    (A : SchwingerDiracTimeOperator T) : Prop :=
  let μ := schwingerDiracTimeMeasure T
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let Q := fun t : ℝ => schwingerDiracSlopePerturbation 1 (max 0 (min T t))
  let K := schwingerDiracMixedPerturbationKernel u v α β Q
  ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
    fun x => ∫ y, K (x, y) * f y ∂μ

/-- Local trace-series determinant with its unit-slope diagonal
counterterm at the left endpoint of the step. -/
noncomputable def schwingerFixedRowBulkStep (p M T r : ℝ) (u v : ℝ → ℂ)
    (A : SchwingerDiracTimeOperator T) (hSquare : (A * A).IsTraceClass) : ℂ :=
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let c := -(∫ t in 0..T, Matrix.trace
    (schwingerDiracGreenCoincidence u v α β t * schwingerDiracSlopePerturbation 1 t))
  schwingerLocalRegularizedDet A hSquare c (r : ℂ)

/-- The product depends on the actual kernel operators and diagonal
counterterms at the partition nodes. -/
noncomputable def schwingerFixedRowBulkProduct (p M T : ℝ) (u v : ℝ → ℝ → ℂ)
    (n : ℕ) (w : ℕ → ℝ) (A : ℕ → SchwingerDiracTimeOperator T)
    (hSquare : ∀ i, (A i * A i).IsTraceClass) : ℂ :=
  ∏ i ∈ Finset.range n,
    schwingerFixedRowBulkStep p M T (w (i + 1) - w i) (u (w i)) (v (w i))
      (A i) (hSquare i)

/-- One uniform operator bound suffices at every invertible node on
the compact coupling interval. -/
theorem schwinger_fixed_row_bulk_uniform_baseline
    (b k M p T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) r,
      ∃ A : SchwingerDiracTimeOperator T, A.IsHilbertSchmidt ∧
        ‖A‖ ≤ C ∧ IsSchwingerFixedRowBulkBase p M T (u z) (v z) A := by
  classical
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  let τ : Measure (Fin 2) := Measure.count
  let μ := ν.prod τ
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure μ := Measure.prod.instIsFiniteMeasure ν τ
  let α (z : ℝ) := schwingerNegativeBandAmplitude p M (u z T) (v z T)
  let β (z : ℝ) := schwingerNegativeBandAmplitude p M (-star (v z T)) (star (u z T))
  have hCont : Continuous α := continuous_iff_continuousAt.mpr fun z => by
    obtain ⟨_, _, _, hD⟩ := schwinger_prepared_terminal_parameter_derivative b k M p T z
      hT.le u v hMode hNorm
        (fun w => ⟨(hInit w).1.trans (hInit z).1.symm, (hInit w).2.trans (hInit z).2.symm⟩)
    exact hD.continuousAt
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) r).Nonempty from ⟨0, le_rfl, hr.le⟩) hCont.norm.continuousOn
  let d := ‖α z₀‖
  have hd : 0 < d := norm_pos_iff.mpr (hInv z₀ hz₀)
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  let D := Real.sqrt (M ^ 2 + (E + p) ^ 2)
  let B := ‖((M / D : ℝ) : ℂ)‖ + ‖((-(E + p) / D : ℝ) : ℂ)‖
  have hB : 0 ≤ B := by positivity
  have hβ (z : ℝ) : ‖β z‖ ≤ B := by
    have h := hNorm z T
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    have hu : ‖u z T‖ ≤ 1 := by
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖v z T‖])
    have hv : ‖v z T‖ ≤ 1 := by
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖u z T‖])
    unfold β schwingerNegativeBandAmplitude
    change ‖((M / D : ℝ) : ℂ) * -star (v z T) +
      ((-(E + p) / D : ℝ) : ℂ) * star (u z T)‖ ≤ B
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_star, norm_star]
    exact add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) hv)
      (mul_le_of_le_one_right (norm_nonneg _) hu)
  let Q (r : ℝ) := schwingerDiracSlopePerturbation 1 (max 0 (min T r))
  have hQ (i j : Fin 2) : Measurable (fun r => Q r i j) := by
    have hcont : Continuous (fun r : ℝ => ((1 * max 0 (min T r) : ℝ) : ℂ)) := by fun_prop
    fin_cases i <;> fin_cases j
    · exact measurable_const.mul hcont.measurable
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul hcont.measurable
  have hQB (r : ℝ) (i j : Fin 2) : ‖Q r i j‖ ≤ T := by
    have hm : 0 ≤ max 0 (min T r) := le_max_left _ _
    have hM : max 0 (min T r) ≤ T := max_le hT.le (min_le_left _ _)
    have hR : ‖((max 0 (min T r) : ℝ) : ℂ)‖ ≤ T := by
      rw [Complex.norm_of_nonneg hm]
      exact hM
    fin_cases i <;> fin_cases j
    · change ‖-I * ((1 * max 0 (min T r) : ℝ) : ℂ)‖ ≤ T
      simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using hR
    · change ‖(0 : ℂ)‖ ≤ T
      simpa only [norm_zero] using hT.le
    · change ‖(0 : ℂ)‖ ≤ T
      simpa only [norm_zero] using hT.le
    · change ‖I * ((1 * max 0 (min T r) : ℝ) : ℂ)‖ ≤ T
      simpa only [norm_mul, Complex.norm_I, one_mul] using hR
  let C := 2 * (3 + B / d) * T
  have hC : 0 ≤ C := by positivity
  refine ⟨C * μ.real Set.univ, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro z hz
  have hα := norm_pos_iff.mpr (hInv z hz)
  have hdz : d ≤ ‖α z‖ := isMinOn_iff.mp hmin z hz
  have hFrac : ‖β z‖ / ‖α z‖ ≤ B / d :=
    (div_le_div_of_nonneg_right (hβ z) hα.le).trans
      (div_le_div_of_nonneg_left hB hd hdz)
  have hcoef : (‖α z‖ + ‖β z‖) / ‖α z‖ ≤ 1 + B / d := by
    rw [add_div, div_self hα.ne']
    exact add_le_add_right hFrac 1
  have hu := continuous_iff_continuousAt.mpr fun t => (hMode z t).1.continuousAt
  have hv := continuous_iff_continuousAt.mpr fun t => (hMode z t).2.continuousAt
  obtain ⟨hK, hKB⟩ := schwinger_fixed_row_green_kernel_bound (u z) (v z) hu hv
    (hNorm z) (α z) (β z) Q hQ T hT.le hQB
  have hUniform (x y : ℝ × Fin 2) :
      ‖schwingerDiracMixedPerturbationKernel (u z) (v z) (α z) (β z) Q (x, y)‖ ≤ C := by
    refine (hKB x y).trans ?_
    dsimp only [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hcoef]) (by norm_num)) hT.le
  obtain ⟨A, hA, hRep, _, hOp⟩ :=
    schwinger_bounded_kernel_hilbert_schmidt_norm μ _ hK C hC hUniform
  exact ⟨A, hA, hOp, hRep⟩

/-- Any partition with invertible nodes, invertible step intervals,
and the local Neumann bounds gives the same normalized product.
The terminal spectral row may be changed by a mixed-boundary
determinant at fixed final bulk operator. -/
theorem schwinger_fixed_row_bulk_product_eq_boundary_ratio
    (b k M p pOut T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0)
    (n : ℕ) (w : ℕ → ℝ) (hw₀ : w 0 = 0) (hwr : w n = r)
    (hNodes : ∀ i ≤ n, w i ∈ Icc (0 : ℝ) r)
    (A : ℕ → SchwingerDiracTimeOperator T)
    (hSquare : ∀ i, (A i * A i).IsTraceClass)
    (hBase : ∀ i < n, IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i))
    (hStep : ∀ i < n, 0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) :
    schwingerFixedRowBulkProduct p M T u v n w A hSquare =
      schwingerDiracBoundaryRatioDet p p M T (u r) (v r) (u 0) (v 0) ∧
    schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u r) (v r) *
      schwingerFixedRowBulkProduct p M T u v n w A hSquare =
      schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u 0) (v 0) := by
  classical
  let α (z : ℝ) := schwingerNegativeBandAmplitude p M (u z T) (v z T)
  have hα₀ : α 0 ≠ 0 := hInv 0 ⟨le_rfl, hr.le⟩
  have hα₁ : α r ≠ 0 := hInv r ⟨hr.le, le_rfl⟩
  have hLocal (i : ℕ) (hi : i < n) :
      schwingerFixedRowBulkStep p M T (w (i + 1) - w i) (u (w i)) (v (w i))
        (A i) (hSquare i) = α (w (i + 1)) / α (w i) := by
    let x := w i
    let δ := w (i + 1) - w i
    let u' (q : ℝ) := u (x + q)
    let v' (q : ℝ) := v (x + q)
    have hMode' (q : ℝ) : IsSchwingerDiracMode ((b + x) + q) k M (u' q) (v' q) := by
      simpa only [add_assoc] using hMode (x + q)
    have hNorm' (q t : ℝ) : Complex.normSq (u' q t) + Complex.normSq (v' q t) = 1 :=
      hNorm (x + q) t
    have hInit' (q : ℝ) : u' q 0 = u' 0 0 ∧ v' q 0 = v' 0 0 :=
      ⟨(hInit (x + q)).1.trans (hInit (x + 0)).1.symm,
        (hInit (x + q)).2.trans (hInit (x + 0)).2.symm⟩
    have hInv' (q : ℝ) (hq : q ∈ Icc 0 δ) :
        schwingerNegativeBandAmplitude p M (u' q T) (v' q T) ≠ 0 := by
      apply hInv (x + q)
      refine ⟨add_nonneg (hNodes i hi.le).1 hq.1, ?_⟩
      have he := (hNodes (i + 1) hi).2
      dsimp only [x, δ] at *
      linarith [hq.2]
    have hBase' : IsSchwingerFixedRowBulkBase p M T (u' 0) (v' 0) (A i) := by
      simpa only [u', v', x, add_zero] using hBase i hi
    have h := (schwinger_fixed_row_bulk_det_eq_boundary_ratio (b + x) k M p T δ
      hT (hStep i hi).1 u' v' hMode' hNorm' hInit' (A i) (hSquare i) (hStep i hi).2
        hInv' hBase' δ ⟨(hStep i hi).1.le, le_rfl⟩).1
    have he : x + δ = w (i + 1) := by dsimp only [x, δ]; ring
    simp only [u', v', he, add_zero] at h
    exact h
  have hProd (m : ℕ) (hm : m ≤ n) :
      schwingerFixedRowBulkProduct p M T u v m w A hSquare = α (w m) / α 0 := by
    induction m with
    | zero => simp [schwingerFixedRowBulkProduct, hw₀, hα₀]
    | succ i ih =>
      have hi : i < n := hm
      have hαi : α (w i) ≠ 0 := hInv _ (hNodes i hi.le)
      rw [schwingerFixedRowBulkProduct, Finset.prod_range_succ]
      change schwingerFixedRowBulkProduct p M T u v i w A hSquare *
        schwingerFixedRowBulkStep p M T (w (i + 1) - w i) (u (w i)) (v (w i))
          (A i) (hSquare i) = _
      rw [ih hi.le, hLocal i hi]
      field_simp [hα₀, hαi] <;> ring
  have hEnd := hProd n le_rfl
  rw [hwr] at hEnd
  constructor
  · rw [schwinger_dirac_boundary_ratio_det p p M T (u r) (v r) (u 0) (v 0) hα₀]
    exact hEnd
  · rw [schwinger_dirac_boundary_ratio_det pOut p M T (u r) (v r) (u r) (v r) hα₁,
      hEnd, schwinger_dirac_boundary_ratio_det pOut p M T (u r) (v r) (u 0) (v 0) hα₀]
    change (_ / α r) * (α r / α 0) = _ / α 0
    field_simp [hα₀, hα₁] <;> ring

/-- A compact invertible coupling path admits a uniform partition
with actual Hilbert–Schmidt Green operators and admissible steps.
In the zero-slope vacuum setup the physical terminal row is
`pOut = k + r * T`. -/
theorem schwinger_fixed_row_bulk_product_exists
    (b k M p pOut T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i, (A i * A i).IsTraceClass),
      let w := fun i : ℕ => (i : ℝ) * r / n
      0 < n ∧
      (∀ i < n, (A i).IsHilbertSchmidt ∧
        IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i) ∧
        0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) ∧
      schwingerFixedRowBulkProduct p M T u v n w A hSquare =
        schwingerDiracBoundaryRatioDet p p M T (u r) (v r) (u 0) (v 0) ∧
      schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u r) (v r) *
        schwingerFixedRowBulkProduct p M T u v n w A hSquare =
        schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u 0) (v 0) := by
  classical
  obtain ⟨C, hC, hUniform⟩ := schwinger_fixed_row_bulk_uniform_baseline b k M p T r
    hT hr u v hMode hNorm hInit hInv
  obtain ⟨n, hn⟩ := exists_nat_gt (r * (1 + C))
  have hnR : 0 < (n : ℝ) := (by positivity : 0 < r * (1 + C)).trans hn
  have hnN : 0 < n := by exact_mod_cast hnR
  let w (i : ℕ) : ℝ := (i : ℝ) * r / n
  have hNodes (i : ℕ) (hi : i ≤ n) : w i ∈ Icc (0 : ℝ) r :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le) hnR.le, by
      apply (div_le_iff₀ hnR).mpr
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr.le⟩
  have hAll (i : ℕ) : ∃ A : SchwingerDiracTimeOperator T, A.IsHilbertSchmidt ∧
      ‖A‖ ≤ C ∧ IsSchwingerFixedRowBulkBase p M T
        (u (w (min i n))) (v (w (min i n))) A :=
    hUniform _ (hNodes _ (min_le_right _ _))
  choose A hHS hNormA hBase using hAll
  let hSquare (i : ℕ) := schwinger_hilbert_schmidt_square_trace_class (A i) (hHS i)
  have hBase' (i : ℕ) (hi : i < n) :
      IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i) := by
    simpa only [min_eq_left hi.le] using hBase i
  have hDiff (i : ℕ) : w (i + 1) - w i = r / (n : ℝ) := by
    dsimp only [w]
    rw [Nat.cast_add, Nat.cast_one, ← sub_div]
    ring
  have hStep (i : ℕ) (_hi : i < n) :
      0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖) := by
    rw [hDiff]
    have hMesh : r / (n : ℝ) < 1 / (1 + C) := by
      apply (div_lt_div_iff₀ hnR (by positivity)).mpr
      rwa [one_mul]
    exact ⟨div_pos hr hnR, hMesh.trans_le
      (one_div_le_one_div_of_le (by positivity) (add_le_add_right (hNormA i) 1))⟩
  have hw₀ : w 0 = 0 := by simp [w]
  have hwr : w n = r := by
    dsimp only [w]
    field_simp [hnR.ne'] <;> ring
  exact ⟨n, A, hSquare, hnN,
    fun i hi => ⟨hHS i, hBase' i hi, hStep i hi⟩,
    schwinger_fixed_row_bulk_product_eq_boundary_ratio b k M p pOut T r
      hT hr u v hMode hNorm hInit hInv n w hw₀ hwr hNodes A hSquare hBase' hStep⟩

/-- If a normalized state has zero negative-band coefficient in the
reference row, its positive-band Bloch vector is that of the row.
Its weight in another row is the cosine of the change in frame angle,
scaled to a probability. -/
theorem schwinger_fixed_row_null_weight_angle
    (p pRef M : ℝ) (hM : 0 < M) (u v : ℂ)
    (hNorm : Complex.normSq u + Complex.normSq v = 1)
    (hNull : schwingerNegativeBandAmplitude pRef M u v = 0) :
    2 * schwingerPositiveEnergyWeight p M u v - 1 =
      Real.cos (Real.arctan (pRef / M) - Real.arctan (p / M)) := by
  let θ (x : ℝ) := Real.arctan (x / M)
  let E (x : ℝ) := Real.sqrt (x ^ 2 + M ^ 2)
  let D := Complex.normSq u - Complex.normSq v
  let C := 2 * (starRingEnd ℂ u * v).re
  have hTrig (x : ℝ) : Real.sin (θ x) = x / E x ∧ Real.cos (θ x) = M / E x := by
    have hArg : 1 + (x / M) ^ 2 = (x ^ 2 + M ^ 2) / M ^ 2 := by
      field_simp [hM.ne'] <;> ring
    have hSqrt : Real.sqrt (1 + (x / M) ^ 2) = E x / M := by
      change Real.sqrt (1 + (x / M) ^ 2) = Real.sqrt (x ^ 2 + M ^ 2) / M
      rw [hArg, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hM]
    have hE : 0 < E x := Real.sqrt_pos.mpr (by positivity)
    constructor
    · change Real.sin (Real.arctan (x / M)) = x / E x
      rw [Real.sin_arctan, hSqrt]
      field_simp [hM.ne', hE.ne'] <;> ring
    · change Real.cos (Real.arctan (x / M)) = M / E x
      rw [Real.cos_arctan, hSqrt]
      field_simp [hM.ne', hE.ne'] <;> ring
  have hWeight (x : ℝ) :
      2 * schwingerPositiveEnergyWeight x M u v - 1 =
        Real.sin (θ x) * D + Real.cos (θ x) * C := by
    rw [(hTrig x).1, (hTrig x).2]
    unfold schwingerPositiveEnergyWeight
    dsimp only [D, C, E]
    linear_combination hNorm
  have hDisk : D ^ 2 + C ^ 2 ≤ 1 := by
    calc
      _ = (Complex.normSq u + Complex.normSq v) ^ 2 -
        4 * (starRingEnd ℂ u * v).im ^ 2 := by
        simp only [D, C, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      _ ≤ 1 := by rw [hNorm]; nlinarith [sq_nonneg (starRingEnd ℂ u * v).im]
  have hRef := schwinger_negative_band_amplitude_normSq pRef M hM u v hNorm
  rw [hNull, map_zero] at hRef
  have hDot : Real.sin (θ pRef) * D + Real.cos (θ pRef) * C = 1 := by
    linarith only [hRef, hWeight pRef]
  have hUnit := Real.sin_sq_add_cos_sq (θ pRef)
  have hD : D = Real.sin (θ pRef) := sub_eq_zero.mp <|
    (_root_.sq_nonpos_iff _).mp (by
      nlinarith only [hDisk, hDot, hUnit, sq_nonneg (C - Real.cos (θ pRef))])
  have hC : C = Real.cos (θ pRef) := sub_eq_zero.mp <|
    (_root_.sq_nonpos_iff _).mp (by
      nlinarith only [hDisk, hDot, hUnit, sq_nonneg (D - Real.sin (θ pRef))])
  change _ = Real.cos (θ pRef - θ p)
  rw [hWeight, hD, hC, Real.cos_sub]
  ring

/-- Holding the spectral row at any momentum above the actual
terminal momentum gives a nonzero coefficient throughout a
nondecreasing, negatively prepared Dirac sweep. -/
theorem schwinger_fixed_upper_row_nonzero
    (b k M T pRef : ℝ) (hb : 0 ≤ b) (hM : 0 < M) (hT : 0 ≤ T)
    (hUpper : k + b * T ≤ pRef) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0) :
    schwingerNegativeBandAmplitude pRef M (u T) (v T) ≠ 0 := by
  intro hNull
  let θ (x : ℝ) := Real.arctan (x / M)
  let p := k + b * T
  have hLe : θ p ≤ θ pRef := Real.arctan_mono (div_le_div_of_nonneg_right hUpper hM.le)
  have hLow (x : ℝ) : -(Real.pi / 2) < θ x := Real.neg_pi_div_two_lt_arctan _
  have hHigh (x : ℝ) : θ x < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hAngle := schwinger_energy_weight_angle_bound_nonneg b k M 0 T hb hM hT
    u v hMode hNorm
  dsimp only at hAngle
  rw [mul_zero, add_zero, hPrep, mul_zero, zero_sub, Real.arcsin_neg_one] at hAngle
  change Real.arcsin (2 * schwingerPositiveEnergyWeight p M (u T) (v T) - 1) -
    -(Real.pi / 2) ≤ θ p - θ k at hAngle
  rw [schwinger_fixed_row_null_weight_angle p pRef M hM (u T) (v T) (hNorm T) hNull,
    ← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith only [hHigh pRef, hLow p])
      (by linarith only [hLe])] at hAngle
  linarith only [hAngle, hHigh pRef, hLow k]

/-- The vacuum at zero slope has unit survival modulus at its own row. -/
theorem schwinger_prepared_zero_slope_unit_modulus
    (k M T : ℝ) (hM : 0 < M) (hT : 0 ≤ T) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode 0 k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0) :
    ‖schwingerNegativeBandAmplitude k M (u T) (v T)‖ = 1 := by
  let q := schwingerPositiveEnergyWeight k M (u T) (v T)
  have hq : q ∈ Icc (0 : ℝ) 1 := by
    simpa only [zero_mul, add_zero] using
      (schwinger_energy_weight_angular_deriv_bound_nonneg 0 k M le_rfl hM u v hMode hNorm T).2.1
  have h := schwinger_energy_weight_angle_bound_nonneg 0 k M 0 T le_rfl hM hT u v hMode hNorm
  dsimp only at h
  simp only [zero_mul, add_zero, hPrep, mul_zero, zero_sub, Real.arcsin_neg_one, sub_self] at h
  have ha : Real.arcsin (2 * q - 1) = -(Real.pi / 2) :=
    le_antisymm (by dsimp only [q]; linarith only [h]) (Real.neg_pi_div_two_le_arcsin _)
  have hS := congrArg Real.sin ha
  rw [Real.sin_arcsin (by linarith only [hq.1]) (by linarith only [hq.2]),
    Real.sin_neg, Real.sin_pi_div_two] at hS
  have hq0 : q = 0 := by linarith only [hS]
  have hSq := schwinger_negative_band_amplitude_normSq k M hM (u T) (v T) (hNorm T)
  change Complex.normSq _ = 1 - q at hSq
  rw [Complex.normSq_eq_norm_sq, hq0, sub_zero] at hSq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hSq.trans (by norm_num))

/-- The physical finite-time mode has a vacuum-relative bulk product
for every positive terminal slope. The largest terminal momentum
is the fixed row during coupling, and the initial factor corrects
the zero-field operator to the vacuum's own row. -/
theorem schwinger_prepared_bulk_vacuum_product
    (k M T r : ℝ) (hM : 0 < M) (hT : 0 < T) (hr : 0 < r)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode z k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hPrep : ∀ z, schwingerPositiveEnergyWeight k M (u z 0) (v z 0) = 0) :
    ∃ (n : ℕ) (A : ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i, (A i * A i).IsTraceClass),
      let p := k + r * T
      let w := fun i : ℕ => (i : ℝ) * r / n
      0 < n ∧
      (∀ i < n, (A i).IsHilbertSchmidt ∧
        IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i) ∧
        0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) ∧
      schwingerFixedRowBulkProduct p M T u v n w A hSquare *
        schwingerDiracBoundaryRatioDet p k M T (u 0) (v 0) (u 0) (v 0) =
        schwingerDiracBoundaryRatioDet p k M T (u r) (v r) (u 0) (v 0) := by
  let p := k + r * T
  have hInv (z : ℝ) (hz : z ∈ Icc (0 : ℝ) r) :
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0 :=
    schwinger_fixed_upper_row_nonzero z k M T p hz.1 hM hT.le
      (add_le_add_right (mul_le_mul_of_nonneg_right hz.2 hT.le) k)
      (u z) (v z) (hMode z) (hNorm z) (hPrep z)
  have hRef : schwingerNegativeBandAmplitude k M (u 0 T) (v 0 T) ≠ 0 :=
    schwinger_fixed_upper_row_nonzero 0 k M T k le_rfl hM hT.le
      (by simp) (u 0) (v 0) (hMode 0) (hNorm 0) (hPrep 0)
  have hStart := hInv 0 ⟨le_rfl, hr.le⟩
  obtain ⟨n, A, hSq, hn, hLocal, hBulk, _⟩ :=
    schwinger_fixed_row_bulk_product_exists 0 k M p p T r hT hr u v
      (fun z => by simpa only [zero_add] using hMode z) hNorm hInit hInv
  refine ⟨n, A, hSq, hn, hLocal, ?_⟩
  rw [hBulk, schwinger_dirac_boundary_ratio_det p p M T (u r) (v r) (u 0) (v 0) hStart,
    schwinger_dirac_boundary_ratio_det p k M T (u 0) (v 0) (u 0) (v 0) hRef,
    schwinger_dirac_boundary_ratio_det p k M T (u r) (v r) (u 0) (v 0) hRef]
  field_simp [hStart, hRef] <;> ring

end Coelestis.QuantumFieldTheory
