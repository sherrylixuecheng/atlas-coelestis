import Coelestis.QuantumFieldTheory.SchwingerSwitchedLongitudinalAssembly
import Coelestis.QuantumFieldTheory.SchwingerTransverseGrid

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

private theorem schwinger_transverse_reference_cells (b m : ℝ) (hb : 0 < b) (hm : 0 < m) (n : ℕ) :
    HasSum (fun j : ℤ × ℤ => (((n : ℝ) + 1) ^ 2)⁻¹ *
      (-Real.log (1 - schwingerModeOccupation b m
        (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2)))
      (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m
        (schwingerGridPoint n p.1) (schwingerGridPoint n p.2))) := by
  let D := (n : ℝ) + 1
  let a := Real.pi / b
  let q := Real.exp (-a * m ^ 2)
  let F (p : ℝ × ℝ) := -Real.log (1 - schwingerModeOccupation b m
    (schwingerGridPoint n p.1) (schwingerGridPoint n p.2))
  let S (j : ℤ × ℤ) : Set (ℝ × ℝ) :=
    Set.Ico ((j.1 : ℝ) / D) (((j.1 : ℝ) + 1) / D) ×ˢ
      Set.Ico ((j.2 : ℝ) / D) (((j.2 : ℝ) + 1) / D)
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 < a := div_pos Real.pi_pos hb
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sq_pos_of_pos hm))
  have hOcc (x y : ℝ) : 0 < schwingerModeOccupation b m x y ∧
      schwingerModeOccupation b m x y ≤ q := by
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    change -Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) / b ≤ -a * m ^ 2
    rw [show -Real.pi * (m ^ 2 + x ^ 2 + y ^ 2) / b =
      -a * (m ^ 2 + x ^ 2 + y ^ 2) by dsimp [a]; ring]
    nlinarith [mul_nonneg ha.le (sq_nonneg x), mul_nonneg ha.le (sq_nonneg y)]
  have hLog (u : ℝ) (hu : 0 ≤ u) (huq : u ≤ q) : ‖-Real.log (1 - u)‖ ≤ u / (1 - q) := by
    have hpos : 0 < 1 - u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith)))]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
    rw [hid] at h
    exact h.trans (div_le_div_of_nonneg_left hu (sub_pos.mpr hq) (by linarith))
  have hSq (x : ℝ) : x ^ 2 / 2 - 1 ≤ (schwingerGridPoint n x) ^ 2 := by
    have hlo : x - 1 / D ≤ schwingerGridPoint n x := by
      change x - 1 / D ≤ (⌊D * x⌋ : ℝ) / D
      apply (le_div_iff₀ hD).mpr
      rw [sub_mul, div_mul_cancel₀ 1 hD.ne']
      linarith only [Int.lt_floor_add_one (D * x)]
    have hhi : schwingerGridPoint n x ≤ x := by
      change (⌊D * x⌋ : ℝ) / D ≤ x
      exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using Int.floor_le (D * x))
    have hOne : 1 / D ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have he : |schwingerGridPoint n x - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := (sq_le_one_iff_abs_le_one _).mpr he
    nlinarith only [hs, sq_nonneg (2 * schwingerGridPoint n x - x)]
  let C := Real.exp (-a * (m ^ 2 - 2)) / (1 - q)
  let bound (p : ℝ × ℝ) := C * (Real.exp (-(a / 2) * p.1 ^ 2) * Real.exp (-(a / 2) * p.2 ^ 2))
  have hGaussian := integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)
  have hBound : Integrable bound := by
    rw [Measure.volume_eq_prod]
    exact (hGaussian.mul_prod hGaussian).const_mul C
  have hMeas : Measurable F := by
    have hg : Measurable (schwingerGridPoint n) := by
      unfold schwingerGridPoint
      exact ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
        (Int.measurable_floor.comp (by fun_prop))).div_const _
    have hArg : Measurable (fun p : ℝ × ℝ =>
        1 - schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)) := by
      unfold schwingerModeOccupation
      fun_prop
    exact (Real.measurable_log.comp hArg).neg
  have hInt : Integrable F := by
    refine hBound.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards with p
    let x := schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)
    have hx := hOcc (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)
    refine (hLog x hx.1.le hx.2).trans ?_
    have hExp : -a * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) ≤
        -a * (m ^ 2 - 2) + (-(a / 2) * p.1 ^ 2 + -(a / 2) * p.2 ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left (hSq p.1) ha.le,
        mul_le_mul_of_nonneg_left (hSq p.2) ha.le]
    dsimp [bound, C, x, schwingerModeOccupation]
    rw [show -Real.pi * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) / b =
        -a * (m ^ 2 + schwingerGridPoint n p.1 ^ 2 + schwingerGridPoint n p.2 ^ 2) by
      dsimp [a]; ring,
      ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hExp) (sub_pos.mpr hq).le
  have hTile (j : ℤ × ℤ) (p : ℝ × ℝ) :
      p ∈ S j ↔ (⌊D * p.1⌋, ⌊D * p.2⌋) = j := by
    have hOne (j : ℤ) (x : ℝ) :
        x ∈ Set.Ico ((j : ℝ) / D) (((j : ℝ) + 1) / D) ↔ ⌊D * x⌋ = j := by
      rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hD, lt_div_iff₀ hD, mul_comm x D]
    rcases j with ⟨j₁, j₂⟩
    simp only [S, Set.mem_prod, hOne, Prod.mk.injEq]
  have hMeasS (j : ℤ × ℤ) : MeasurableSet (S j) := measurableSet_Ico.prod measurableSet_Ico
  have hCover : (⋃ j, S j) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(⌊D * p.1⌋, ⌊D * p.2⌋), (hTile _ p).2 rfl⟩
  have hSep : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun p hi hj => hij ?_
    exact ((hTile i p).1 hi).symm.trans ((hTile j p).1 hj)
  have hVolumeS (j : ℤ × ℤ) : (volume : Measure (ℝ × ℝ)).real (S j) = (D ^ 2)⁻¹ := by
    rw [measureReal_def, Measure.volume_eq_prod]
    dsimp only [S]
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_mul]
    have hx (k : ℤ) : ((k : ℝ) + 1) / D - (k : ℝ) / D = 1 / D := by ring
    simp only [hx, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ) / D)]
    ring
  have hIntegral (j : ℤ × ℤ) :
      (∫ p in S j, F p) = (D ^ 2)⁻¹ * (-Real.log (1 - schwingerModeOccupation b m
        (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2)) := by
    let c := -Real.log (1 - schwingerModeOccupation b m
      (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2)
    have hConst : Set.EqOn F (fun _ => c) (S j) := by
      intro p hp
      have hPair := (hTile j p).1 hp
      have hp₁ : ⌊D * p.1⌋ = j.1 := congrArg Prod.fst hPair
      have hp₂ : ⌊D * p.2⌋ = j.2 := congrArg Prod.snd hPair
      change -Real.log (1 - schwingerModeOccupation b m
        ((↑(⌊D * p.1⌋ : ℤ) : ℝ) / D) ((↑(⌊D * p.2⌋ : ℤ) : ℝ) / D)) = c
      rw [hp₁, hp₂]
      rfl
    rw [setIntegral_congr_fun (hMeasS j) hConst, setIntegral_const, hVolumeS, smul_eq_mul]
  have hh := hasSum_integral_iUnion hMeasS hSep
    (show IntegrableOn F (⋃ j, S j) from hInt.integrableOn)
  simp only [hIntegral, hCover, Measure.restrict_univ] at hh
  exact hh

/-- Finite transverse meshes with an expanding square of included
cells can approximate the integrated reference rate. -/
theorem schwinger_finite_transverse_mesh_exists (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    ∃ mesh : ℕ → Finset (ℤ × ℤ),
      (∀ n : ℕ, let K := ((n : ℤ) + 1) ^ 2
        (Finset.Icc (-K) K).product (Finset.Icc (-K) K) ⊆ mesh n) ∧
      Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
        (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
          Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2)) := by
  classical
  let D (n : ℕ) := (n : ℝ) + 1
  let F (n : ℕ) (p : ℝ × ℝ) := -Real.log (1 - schwingerModeOccupation b m
    (schwingerGridPoint n p.1) (schwingerGridPoint n p.2))
  let f (n : ℕ) (j : ℤ × ℤ) := ((D n) ^ 2)⁻¹ *
    (-Real.log (1 - schwingerModeOccupation b m
      (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2))
  have hApprox (n : ℕ) : ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
      |(∑ j ∈ t, f n j) - ∫ p, F n p| < 1 / D n := by
    have hs : Tendsto (fun t : Finset (ℤ × ℤ) => ∑ j ∈ t, f n j) atTop
        (𝓝 (∫ p, F n p)) := schwinger_transverse_reference_cells b m hb hm n
    apply eventually_atTop.mp
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.1 hs (1 / D n) (by dsimp [D]; positivity)
  choose chosen hChosen using hApprox
  let target (n : ℕ) : Finset (ℤ × ℤ) :=
    let K := ((n : ℤ) + 1) ^ 2
    (Finset.Icc (-K) K).product (Finset.Icc (-K) K)
  let mesh (n : ℕ) := chosen n ∪ target n
  refine ⟨mesh, fun n => Finset.subset_union_right, ?_⟩
  have hErr : Tendsto (fun n => (∑ j ∈ mesh n, f n j) - ∫ p, F n p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (hChosen n (mesh n) Finset.subset_union_left).le
  have hRef := schwinger_transverse_grid_limit b m hb hm
  have hRaw := hErr.add hRef
  simp only [zero_add] at hRaw
  have hRaw' : Tendsto (fun n => ∑ j ∈ mesh n, f n j) atTop
      (𝓝 (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m p.1 p.2))) := by
    refine hRaw.congr fun n => ?_
    change ((∑ j ∈ mesh n, f n j) - ∫ p, F n p) + (∫ p, F n p) = _
    exact sub_add_cancel _ _
  rw [← schwinger_vacuum_decay_series b m hb hm]
  exact hRaw'.const_mul (2 * b / (2 * Real.pi) ^ 3)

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
  dsimp only
  intro hPhysical
  let D (n : ℕ) := (n : ℝ) + 1
  let bins (n s : ℕ) := schwingerSwitchedLongitudinalBins b (L n s) (T n s) (r n s) (Npos n s) (Nneg n s)
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let q (n s : ℕ) (j : ℤ × ℤ) (k : ℤ) := schwingerPositiveEnergyWeight
    ((2 * Real.pi / L n s) * (k : ℝ) + b * T n s) (M n j) (u n s j k (T n s)) (v n s j k (T n s))
  let localRate (n s : ℕ) (j : ℤ × ℤ) :=
    -Real.log (spinorVacuumProduct (bins n s) (fun _ => 1) (q n s j)) / (L n s * T n s)
  let actual (n s : ℕ) := schwingerSwitchedMeshRate b m (L n s) (T n s) (r n s)
    (Npos n s) (Nneg n s) n (mesh n) (u n s) (v n s)
  let reference (n : ℕ) := schwingerTransverseMeshReference b m n (mesh n)
  let scale (n : ℕ) := 2 / ((2 * Real.pi) ^ 2 * D n ^ 2)
  have hD (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hLong (n : ℕ) (j : ℤ × ℤ) (hj : j ∈ mesh n) :
      (∀ s k, k ∈ bins n s → q n s j k < 1) ∧
        Tendsto (fun s => localRate n s j) atTop
          (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n j) ^ 2 / b))))) := by
    obtain ⟨hGrowL, hGrowT, hMargin, hRelative, hThin, hVolume⟩ := hSchedules n
    obtain ⟨hFar, hMode, hNorm, hPrepare⟩ := hPhysical n j hj
    have hMj : 0 < M n j := Real.sqrt_pos.2 (by positivity)
    exact schwinger_switched_longitudinal_product_tendsto b (M n j) hb hMj
      (L n) (T n) (r n) (hL n) (hr n) (hWidth n) hFar hGrowL hGrowT hMargin
      hRelative hThin hVolume (Npos n) (Nneg n) (fun s => u n s j) (fun s => v n s j)
      hMode hNorm hPrepare
  have hEq (n s : ℕ) : actual n s = scale n * ∑ j ∈ mesh n, localRate n s j := by
    let V := L n s * T n s * (2 * Real.pi) ^ 2 * D n ^ 2
    let Q (i : (ℤ × ℤ) × ℤ) := q n s i.1 i.2
    have hSafe (i : (ℤ × ℤ) × ℤ) (hi : i ∈ (mesh n).product (bins n s)) : Q i < 1 := by
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hi
      exact (hLong n i.1 hj).1 s i.2 hk
    have hProduct := spinorVacuumProduct_rate ((mesh n).product (bins n s)) (fun _ => 2)
      Q V hSafe
    change -Real.log (spinorVacuumProduct ((mesh n).product (bins n s)) (fun _ => 2) Q) / V = _
    rw [hProduct]
    have hSplit := Finset.sum_product (mesh n) (bins n s)
      (fun i => (2 : ℝ) / V * -Real.log (1 - Q i))
    change (∑ i ∈ (mesh n).product (bins n s), (2 : ℝ) / V * -Real.log (1 - Q i)) =
      scale n * ∑ j ∈ mesh n, localRate n s j
    rw [show (∑ i ∈ (mesh n).product (bins n s), (2 : ℝ) / V * -Real.log (1 - Q i)) =
      ∑ j ∈ mesh n, ∑ k ∈ bins n s, (2 : ℝ) / V * -Real.log (1 - Q (j, k)) from hSplit,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hLocal := spinorVacuumProduct_rate (bins n s) (fun _ => 1) (q n s j)
      (L n s * T n s) ((hLong n j hj).1 s)
    change _ = scale n * (-Real.log (spinorVacuumProduct (bins n s) (fun _ => 1) (q n s j)) /
      (L n s * T n s))
    rw [hLocal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [Q, V, scale]
    field_simp [(hL n s).ne', (hT n s).ne', (hD n).ne', Real.pi_ne_zero]
    <;> ring
  have hFin (n : ℕ) : Tendsto (actual n) atTop (𝓝 (reference n)) := by
    have hOne (j : ℤ × ℤ) (hj : j ∈ mesh n) :
        Tendsto (fun s => localRate n s j) atTop (𝓝 ((b / (2 * Real.pi)) *
          (-Real.log (1 - schwingerModeOccupation b m
            (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2)))) := by
      have hSq : (M n j) ^ 2 =
          m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
            (schwingerTransverseCellPoint n j).2 ^ 2 := Real.sq_sqrt (by positivity)
      simpa only [hSq, schwingerModeOccupation] using (hLong n j hj).2
    have hh := (tendsto_finsetSum (mesh n) hOne).const_mul (scale n)
    have hRefEq : scale n * (∑ j ∈ mesh n, (b / (2 * Real.pi)) *
          (-Real.log (1 - schwingerModeOccupation b m
            (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2))) =
        reference n := by
      simp only [reference, schwingerTransverseMeshReference, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [scale, D]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, Real.pi_ne_zero]
      <;> ring
    rw [hRefEq] at hh
    exact hh.congr (fun s => (hEq n s).symm)
  have hApprox (n : ℕ) : ∃ s : ℕ, ∀ t ≥ s,
      |actual n t - reference n| < 1 / D n ∧
        (n : ℝ) ≤ L n t ∧ (n : ℝ) ≤ T n t ∧ (n : ℝ) ≤ r n t := by
    apply eventually_atTop.mp
    have hh : ∀ᶠ s in atTop, |actual n s - reference n| < 1 / D n := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (hFin n) (1 / D n) (by positivity)
    obtain ⟨hGrowL, hGrowT, hGrowR, _, _, _⟩ := hSchedules n
    filter_upwards [hh, hGrowL.eventually_ge_atTop (n : ℝ),
      hGrowT.eventually_ge_atTop (n : ℝ), hGrowR.eventually_ge_atTop (n : ℝ)] with s hs hl ht hr
    exact ⟨hs, hl, ht, hr⟩
  choose required hRequired using hApprox
  let stage (n : ℕ) := max n (required n)
  have hStage (n : ℕ) := hRequired n (stage n) (le_max_right _ _)
  refine ⟨stage, tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_id,
    tendsto_atTop_mono (fun n => (hStage n).2.1) tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun n => (hStage n).2.2.1) tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun n => (hStage n).2.2.2) tendsto_natCast_atTop_atTop, ?_⟩
  have hClose : Tendsto (fun n => actual n (stage n) - reference n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (hStage n).1.le
  have h := hClose.add hMesh
  simp only [zero_add] at h
  refine h.congr fun n => ?_
  change actual n (stage n) - reference n + reference n = actual n (stage n)
  exact sub_add_cancel _ _

end Coelestis.QuantumFieldTheory
