import Coelestis.Plasma.WoltjerTorusCoulombLimit

/-!
# Equality in the periodic Woltjer energy bound (PL-12)

The magnetic field is real, mean-zero, Fourier-solenoidal and Haar L² on
the unit three-torus. The supplied L² potential has the field as its weak
curl. The energy is one half the integrated squared field in units of
permeability one. Equality in the sharp energy bound is equivalent to a
smooth periodic first-shell Fourier representative with curl eigenvalue
(2π) for nonnegative helicity and (-2π) for negative helicity. The proof
takes the signed modal deficits through the nested Galerkin cutoffs. The
zero field is included by allowing an empty first-shell expansion.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))
local notation "CellL2" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 cellMeasure)

private theorem synthesis_contDiff {ι : Type*} [Fintype ι]
    (k : ι → Point) (p : ι → Point × Point) :
    ContDiff ℝ 1 (woltjerSynthesis k p) := by
  refine contDiff_pi.2 fun i => ?_
  unfold woltjerSynthesis
  apply ContDiff.sum
  intro j _
  have hPhase : ContDiff ℝ 1 (fun x : Point => k j ⬝ᵥ x) := by
    unfold dotProduct
    apply ContDiff.sum
    intro l _
    exact contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).contDiff
  fun_prop

private theorem continuous_memLp_cell {F : Point → Point} (hF : Continuous F) :
    MemLp (fun x => asVector (F x)) 2 cellMeasure := by
  have h : Continuous (fun x => asVector (F x)) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp hF
  have hCell : IsCompact (Icc (0 : Point) 1) := isCompact_Icc
  let : IsFiniteMeasure cellMeasure := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hCell.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hCell.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

private theorem l2_inner_eq_pairing
    {F G : Point → Point}
    (hF : MemLp (fun x => asVector (F x)) 2 cellMeasure)
    (hG : MemLp (fun x => asVector (G x)) 2 cellMeasure) :
    inner ℝ (hF.toLp _) (hG.toLp _) = torusIntegral (fun x => F x ⬝ᵥ G x) := by
  rw [MeasureTheory.L2.inner_def, torusIntegral]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

private theorem partial_coordinates_eq (F : Point → Point)
    (hF : ContDiff ℝ 1 F) (x : Point) (j i : Fin 3) :
    torusPartial j (fun y => F y i) x = woltjerPartial F x j i := by
  let e : Point := Pi.single j 1
  have hLine : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hScalar (s : ℝ) : s • e = Pi.single j s := by
    ext l
    simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split <;> simp_all
  have hLine' : HasDerivAt (fun s : ℝ => x + Pi.single j s) e 0 := by
    simpa only [hScalar] using hLine
  have hOuter := ((contDiff_pi.1 hF i).differentiable one_ne_zero x).hasFDerivAt
  exact (hOuter.comp_hasDerivAt_of_eq (0 : ℝ) hLine' (by simp)).deriv.symm

private theorem pairings_tendsto {A B : Point → Point} {Aₙ Bₙ : ℕ → Point → Point}
    {hA : MemLp (fun x => asVector (A x)) 2 cellMeasure}
    {hB : MemLp (fun x => asVector (B x)) 2 cellMeasure}
    {hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure}
    {hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure}
    (hLimitA : Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)))
    (hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _))) :
    Tendsto (fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ Bₙ n x))
      atTop (𝓝 (torusIntegral (fun x => A x ⬝ᵥ B x))) := by
  simpa only [l2_inner_eq_pairing] using (hLimitA.inner (𝕜 := ℝ) hLimitB)

private noncomputable def cellSeries (s : Finset Frequency) (p : Frequency → Point × Point) :
    Point → Point :=
  woltjerSynthesis (fun m : {m // m ∈ s} => woltjerWaveVector m.1) (fun m => p m.1)

private theorem cellSeries_apply (s : Finset Frequency) (p : Frequency → Point × Point)
    (x : Point) (i : Fin 3) :
    cellSeries s p x i = ∑ m ∈ s,
      ((p m).1 i * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
        (p m).2 i * Real.sin (woltjerWaveVector m ⬝ᵥ x)) := by
  rw [cellSeries, woltjerSynthesis, Finset.univ_eq_attach]
  exact Finset.sum_attach s (fun m =>
    (p m).1 i * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
      (p m).2 i * Real.sin (woltjerWaveVector m ⬝ᵥ x))

private theorem cellSeries_memLp (s : Finset Frequency) (p : Frequency → Point × Point) :
    MemLp (fun x => asVector (cellSeries s p x)) 2 cellMeasure :=
  continuous_memLp_cell (synthesis_contDiff _ _).continuous

private noncomputable def cellSeriesL2 (s : Finset Frequency) (p : Frequency → Point × Point) :
    CellL2 :=
  (cellSeries_memLp s p).toLp _

private theorem waveVector_nonzero_of_frequency (m : Frequency) (hm : m ≠ 0) :
    (2 * Real.pi) ^ 2 ≤ woltjerWaveVector m ⬝ᵥ woltjerWaveVector m := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hall
    exact hm (funext hall)
  have hInt : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hSingle : (2 * Real.pi) ≤ |woltjerWaveVector m i| := by
    rw [woltjerWaveVector, abs_mul, abs_of_pos hπ]
    exact le_mul_of_one_le_left hπ.le hInt
  calc
    _ ≤ |woltjerWaveVector m i| ^ 2 := pow_le_pow_left₀ hπ.le hSingle _
    _ = woltjerWaveVector m i * woltjerWaveVector m i := by rw [sq_abs, pow_two]
    _ ≤ _ := Finset.single_le_sum (f := fun j => woltjerWaveVector m j * woltjerWaveVector m j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem mode_self_nonneg (p : Point × Point) : 0 ≤ woltjerModeInner p p := by
  unfold woltjerModeInner dotProduct
  exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem mode_eq_zero {p : Point × Point} (hp : woltjerModeInner p p ≤ 0) : p = 0 := by
  have h₁ : 0 ≤ p.1 ⬝ᵥ p.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ p.2 ⬝ᵥ p.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold woltjerModeInner at hp
  exact Prod.ext (dotProduct_self_eq_zero.mp (by linarith)) (dotProduct_self_eq_zero.mp (by linarith))

private theorem modal_gap
    (m : Frequency) (hm : m ≠ 0) (p : Point × Point)
    (ha : woltjerWaveVector m ⬝ᵥ p.1 = 0) (hb : woltjerWaveVector m ⬝ᵥ p.2 = 0)
    (σ : ℝ) (hσ : σ = 2 * Real.pi ∨ σ = -(2 * Real.pi)) :
    let k := woltjerWaveVector m
    let a := woltjerModePotential k p
    let gap := woltjerModeInner p p - σ * woltjerModeInner a p
    0 ≤ gap ∧ (gap = 0 → p = σ • a ∧ (p ≠ 0 → k ⬝ᵥ k = (2 * Real.pi) ^ 2)) := by
  let k := woltjerWaveVector m
  let a := woltjerModePotential k p
  let L := 2 * Real.pi
  have hL : 0 < L := mul_pos two_pos Real.pi_pos
  have hLow : L ^ 2 ≤ k ⬝ᵥ k := waveVector_nonzero_of_frequency m hm
  have hk : 0 < k ⬝ᵥ k := (sq_pos_of_pos hL).trans_le hLow
  have hσsq : σ ^ 2 = L ^ 2 := by rcases hσ with h | h <;> simp [h, L]
  have hE : 0 ≤ woltjerModeInner p p := mode_self_nonneg p
  have hRatio : woltjerModeInner a a = woltjerModeInner p p / (k ⬝ᵥ k) :=
    woltjer_mode_potential_sq_eq k p hk.ne' ha hb
  have hScaled : σ ^ 2 * woltjerModeInner a a ≤ woltjerModeInner p p := by
    rw [hσsq, hRatio]
    calc
      _ ≤ (k ⬝ᵥ k) * (woltjerModeInner p p / (k ⬝ᵥ k)) :=
        mul_le_mul_of_nonneg_right hLow (div_nonneg hE hk.le)
      _ = _ := by field_simp
  have hSquare :
      woltjerModeInner (p - σ • a) (p - σ • a) =
        woltjerModeInner p p + σ ^ 2 * woltjerModeInner a a -
          2 * (σ * woltjerModeInner a p) := by
    have hFst : (σ • a).1 = σ • a.1 := rfl
    have hSnd : (σ • a).2 = σ • a.2 := rfl
    simp only [woltjerModeInner, Prod.fst_sub, Prod.snd_sub, hFst,
      hSnd, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm p.1 a.1, dotProduct_comm p.2 a.2]
    ring
  have hNorm := mode_self_nonneg (p - σ • a)
  change 0 ≤ woltjerModeInner p p - σ * woltjerModeInner a p ∧ _
  constructor
  · linarith only [hSquare, hNorm, hScaled]
  · intro hGap
    have hZero : woltjerModeInner (p - σ • a) (p - σ • a) ≤ 0 := by
      linarith only [hSquare, hScaled, hGap]
    refine ⟨sub_eq_zero.mp (mode_eq_zero hZero), ?_⟩
    intro hp
    have hPos : 0 < woltjerModeInner p p :=
      lt_of_le_of_ne hE (fun h => hp (mode_eq_zero h.ge))
    have hEqual : σ ^ 2 * woltjerModeInner a a = woltjerModeInner p p := by
      linarith only [hSquare, hNorm, hScaled, hGap]
    rw [hσsq, hRatio] at hEqual
    have hProd : L ^ 2 * woltjerModeInner p p = (k ⬝ᵥ k) * woltjerModeInner p p := by
      have h := (div_eq_iff hk.ne').mp (show
        L ^ 2 * woltjerModeInner p p / (k ⬝ᵥ k) = woltjerModeInner p p by
          rwa [← mul_div_assoc] at hEqual)
      linarith only [h, mul_comm (woltjerModeInner p p) (k ⬝ᵥ k)]
    exact (mul_right_cancel₀ hPos.ne' hProd).symm

private theorem first_wave_in_box (m : Frequency)
    (hm : woltjerWaveVector m ⬝ᵥ woltjerWaveVector m = (2 * Real.pi) ^ 2) :
    m ∈ fourierBox 1 := by
  have hL : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  simp only [fourierBox, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_one]
  intro i
  have hOne : |(m i : ℝ)| ≤ 1 := by
    have hCoord := Finset.single_le_sum (f := fun j => woltjerWaveVector m j * woltjerWaveVector m j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    change woltjerWaveVector m i * woltjerWaveVector m i ≤
      woltjerWaveVector m ⬝ᵥ woltjerWaveVector m at hCoord
    rw [hm, ← pow_two] at hCoord
    have hAbs : |woltjerWaveVector m i| ≤ 2 * Real.pi :=
      (sq_le_sq₀ (abs_nonneg _) hL.le).mp (by simpa only [sq_abs] using hCoord)
    rw [woltjerWaveVector, abs_mul, abs_of_pos hL] at hAbs
    exact (le_of_mul_le_mul_right (show |(m i : ℝ)| * (2 * Real.pi) ≤ 1 * (2 * Real.pi) by
      simpa only [one_mul] using hAbs) hL)
  exact_mod_cast abs_le.mp hOne

private theorem series_pairing (s : Finset Frequency) (p q : Frequency → Point × Point)
    (hOpp : ∀ m l, m ∈ s → l ∈ s → m ≠ -l) :
    torusIntegral (fun x => cellSeries s p x ⬝ᵥ cellSeries s q x) =
      (∑ m ∈ s, woltjerModeInner (p m) (q m)) / 2 := by
  have h := woltjer_torus_polynomial_parseval (fun m : {m // m ∈ s} => m.1)
    Subtype.val_injective (fun m l => hOpp m.1 l.1 m.2 l.2)
    (fun m => p m.1) (fun m => q m.1)
  dsimp only at h
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun m => woltjerModeInner (p m) (q m))] at h
  exact h

private theorem series_smul (s : Finset Frequency) (p : Frequency → Point × Point) (σ : ℝ) :
    cellSeries s (fun m => σ • p m) = fun x => σ • cellSeries s p x := by
  funext x i
  simp only [cellSeries_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (σ * (p m).1 i) * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
      (σ * (p m).2 i) * Real.sin (woltjerWaveVector m ⬝ᵥ x) = _
  ring

private theorem curl_const_smul (A : Point → Point) (hA : ContDiff ℝ 1 A) (σ : ℝ) (x : Point) :
    torusCurl (fun y => σ • A y) x = σ • torusCurl A x := by
  have hPartial (j i : Fin 3) :
      torusPartial j (fun y => σ * A y i) x = σ * torusPartial j (fun y => A y i) x := by
    change torusPartial j (fun y => (σ • A y) i) x = _
    simp only [torusPartial, Pi.smul_apply]
    rw [fderiv_fun_const_smul ((contDiff_pi.1 hA i).differentiable one_ne_zero x),
      smul_apply, smul_eq_mul]
  funext i
  fin_cases i <;> simp [torusCurl, hPartial, mul_sub]

set_option maxHeartbeats 1200000 in
/-- Equality holds precisely when the physical field has a smooth first-shell
Fourier representative with the curl sign selected by its helicity. -/
theorem woltjer_torus_l2_equality_iff_first_shell (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0)
    (D : Point → Point) (hD : MemLp (fun x => asVector (D x)) 2 cellMeasure)
    (hWeakCurl : ∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
      torusIntegral (fun x => (fun i => u (quotientMap x) i) ⬝ᵥ C x) =
        torusIntegral (fun x => D x ⬝ᵥ torusCurl C x)) :
    let B : Point → Point := fun x i => u (quotientMap x) i
    let H := torusIntegral (fun x => D x ⬝ᵥ B x)
    let E := torusIntegral (fun x => B x ⬝ᵥ B x)
    let σ := if H < 0 then -(2 * Real.pi) else 2 * Real.pi
    (2 * Real.pi) * |H| ≤ E ∧
      (E = (2 * Real.pi) * |H| ↔
        ∃ (s : Finset Frequency) (p : Frequency → Point × Point),
          (∀ m l, m ∈ s → l ∈ s → m ≠ -l) ∧
          (∀ m ∈ s, woltjerWaveVector m ⬝ᵥ woltjerWaveVector m = (2 * Real.pi) ^ 2) ∧
          let P := woltjerSynthesis (fun m : {m // m ∈ s} => woltjerWaveVector m.1)
            (fun m => p m.1)
          ContDiff ℝ 1 P ∧ TorusPeriodic P ∧ B =ᵐ[cellMeasure] P ∧
            ∀ x, torusCurl P x = σ • P x) := by
  classical
  obtain ⟨hMeasure, s, p, A, hNested, hOpp, hTrans, hA, hAₙ, hBₙ, hProj, hLimitA, _, _, hBound⟩ :=
    woltjer_torus_galerkin_coulomb_limit u hDiv hMean
  let B : Point → Point := fun x i => u (quotientMap x) i
  let H := torusIntegral (fun x => D x ⬝ᵥ B x)
  let E := torusIntegral (fun x => B x ⬝ᵥ B x)
  let L := 2 * Real.pi
  let σ := if H < 0 then -L else L
  let a := fun m => woltjerModePotential (woltjerWaveVector m) (p m)
  let Aₙ := fun n => cellSeries (s n) a
  let Bₙ := fun n => cellSeries (s n) p
  let v : CellL2 := Lp.compMeasurePreserving quotientMap hMeasure u
  have hRep : v =ᵐ[cellMeasure] fun x => asVector (B x) :=
    Lp.coeFn_compMeasurePreserving u hMeasure
  have hB : MemLp (fun x => asVector (B x)) 2 cellMeasure :=
    (memLp_congr_ae hRep).mp (Lp.memLp v)
  have hv : hB.toLp _ = v := Lp.ext (hB.coeFn_toLp.trans hRep.symm)
  have hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) := by
    have hProj' (n : ℕ) : (hBₙ n).toLp _ =
        Lp.compMeasurePreserving quotientMap hMeasure (velocityProjection_n n u) := hProj n
    simp_rw [hv, hProj']
    exact ((Lp.isometry_compMeasurePreserving hMeasure).continuous.tendsto u).comp
      (velocityProjection_n_tendsto u)
  have hNZ (n : ℕ) (m : Frequency) (hm : m ∈ s n) : m ≠ 0 :=
    fun hz => hOpp n m m hm hm (by simp [hz])
  have hPotential (t : Finset Frequency) (hnz : ∀ m ∈ t, m ≠ 0) :
      TorusPeriodic (cellSeries t a) ∧
        ∀ x, torusCurl (cellSeries t a) x = cellSeries t p x := by
    have hK (m : {m // m ∈ t}) :
        woltjerWaveVector m.1 ⬝ᵥ woltjerWaveVector m.1 ≠ 0 :=
      (lt_of_lt_of_le (by positivity) (waveVector_nonzero_of_frequency m.1 (hnz m.1 m.2))).ne'
    have hPoly := woltjer_torus_polynomial_potential
      (fun m : {m // m ∈ t} => m.1) (fun m => p m.1) hK
      (fun m => (hTrans m.1).1) (fun m => (hTrans m.1).2)
    have hSmooth : ContDiff ℝ 1 (cellSeries t a) := synthesis_contDiff _ _
    refine ⟨fun i x => hPoly.1 x i, fun x => ?_⟩
    rw [show torusCurl (cellSeries t a) x = woltjerCurl (cellSeries t a) x by
      simp only [torusCurl, woltjerCurl, partial_coordinates_eq _ hSmooth x]]
    exact hPoly.2.1 x
  have hCompare : H = torusIntegral (fun x => A x ⬝ᵥ B x) := by
    have hLeft : Tendsto (fun n => torusIntegral (fun x => D x ⬝ᵥ Bₙ n x)) atTop (𝓝 H) :=
      pairings_tendsto (tendsto_const_nhds (x := hD.toLp _)) hLimitB
    have hRight : Tendsto (fun n => torusIntegral (fun x => B x ⬝ᵥ Aₙ n x)) atTop
        (𝓝 (torusIntegral (fun x => B x ⬝ᵥ A x))) :=
      pairings_tendsto (tendsto_const_nhds (x := hB.toLp _)) hLimitA
    have hFinite (n : ℕ) : torusIntegral (fun x => D x ⬝ᵥ Bₙ n x) =
        torusIntegral (fun x => B x ⬝ᵥ Aₙ n x) := by
      have hTest := hWeakCurl (Aₙ n) (synthesis_contDiff _ _)
        (hPotential (s n) (hNZ n)).1
      have hCurl (x : Point) : torusCurl (Aₙ n) x = Bₙ n x :=
        (hPotential (s n) (hNZ n)).2 x
      simpa only [hCurl] using hTest.symm
    rw [show (fun n => torusIntegral (fun x => D x ⬝ᵥ Bₙ n x)) =
      (fun n => torusIntegral (fun x => B x ⬝ᵥ Aₙ n x)) from funext hFinite] at hLeft
    rw [show (fun x => A x ⬝ᵥ B x) = fun x => B x ⬝ᵥ A x from
      funext fun x => dotProduct_comm _ _]
    exact tendsto_nhds_unique hLeft hRight
  have hσ : σ = L ∨ σ = -L := by by_cases hH : H < 0 <;> simp [σ, hH]
  have hσH : σ * H = L * |H| := by
    by_cases hH : H < 0
    · simp [σ, hH, abs_of_neg hH]
    · simp [σ, hH, abs_of_nonneg (le_of_not_gt hH)]
  change L * |H| ≤ E ∧ (E = L * |H| ↔ _)
  refine ⟨by simpa only [hCompare] using hBound, ?_⟩
  constructor
  · intro hEq
    let gap (m : Frequency) := woltjerModeInner (p m) (p m) -
      σ * woltjerModeInner (a m) (p m)
    let deficit (n : ℕ) := torusIntegral (fun x => Bₙ n x ⬝ᵥ Bₙ n x) -
      σ * torusIntegral (fun x => Aₙ n x ⬝ᵥ Bₙ n x)
    have hDlim : Tendsto deficit atTop (𝓝 0) := by
      have hBL : Tendsto (fun n => torusIntegral (fun x => Bₙ n x ⬝ᵥ Bₙ n x)) atTop
          (𝓝 E) := pairings_tendsto hLimitB hLimitB
      have hAB : Tendsto (fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ Bₙ n x)) atTop
          (𝓝 (torusIntegral (fun x => A x ⬝ᵥ B x))) := pairings_tendsto hLimitA hLimitB
      rw [← hCompare] at hAB
      have hLim := hBL.sub ((tendsto_const_nhds (x := σ)).mul hAB)
      have hLim' : Tendsto deficit atTop (𝓝 (E - σ * H)) := hLim
      rwa [hEq, hσH, sub_self] at hLim'
    have hSplit (n : ℕ) : deficit n = (∑ m ∈ s n, gap m) / 2 := by
      dsimp only [deficit, Aₙ, Bₙ]
      rw [series_pairing _ _ _ (hOpp n), series_pairing _ _ _ (hOpp n)]
      simp only [gap, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hModal (n : ℕ) (m : Frequency) (hm : m ∈ s n) :
        0 ≤ gap m ∧ (gap m = 0 → p m = σ • a m ∧
          (p m ≠ 0 → woltjerWaveVector m ⬝ᵥ woltjerWaveVector m = L ^ 2)) :=
      modal_gap m (hNZ n m hm) (p m) (hTrans m).1 (hTrans m).2 σ hσ
    have hGapZero (n : ℕ) (m : Frequency) (hm : m ∈ s n) : gap m = 0 := by
      have hLower : ∀ᶠ l : ℕ in atTop, gap m / 2 ≤ deficit l := by
        refine (eventually_ge_atTop n).mono fun l hnl => ?_
        rw [hSplit]
        exact div_le_div_of_nonneg_right
          (Finset.single_le_sum (fun j hj => (hModal l j hj).1) (hNested hnl hm)) (by norm_num)
      have hLe := ge_of_tendsto hDlim hLower
      linarith only [hLe, (hModal n m hm).1]
    have hModeEq (n : ℕ) (m : Frequency) (hm : m ∈ s n) :
        p m = σ • a m ∧ (p m ≠ 0 →
          woltjerWaveVector m ⬝ᵥ woltjerWaveVector m = L ^ 2) :=
      (hModal n m hm).2 (hGapZero n m hm)
    let t := (fourierBox 1).filter (fun m => ∃ n, m ∈ s n ∧ p m ≠ 0)
    have hMem (m : Frequency) : m ∈ t ↔ ∃ n, m ∈ s n ∧ p m ≠ 0 := by
      constructor
      · exact fun hm => (Finset.mem_filter.mp hm).2
      · rintro ⟨n, hm, hp⟩
        exact Finset.mem_filter.mpr ⟨first_wave_in_box m ((hModeEq n m hm).2 hp), ⟨n, hm, hp⟩⟩
    have hChoice (m : {m // m ∈ t}) : ∃ n, m.1 ∈ s n ∧ p m.1 ≠ 0 :=
      (hMem m.1).mp m.2
    choose index hIndex using hChoice
    let N := t.attach.sup index
    have hIncluded : t ⊆ s N := by
      intro m hm
      have hLe : index ⟨m, hm⟩ ≤ N := Finset.le_sup (f := index) (Finset.mem_attach _ _)
      exact hNested hLe (hIndex ⟨m, hm⟩).1
    have hZeroOff (n : ℕ) (m : Frequency) (hm : m ∈ s n) (ht : m ∉ t) : p m = 0 := by
      by_contra hp
      exact ht ((hMem m).mpr ⟨n, hm, hp⟩)
    let P := cellSeries t p
    let Q := cellSeries t a
    have hStable (n : ℕ) (hn : N ≤ n) : Bₙ n = P := by
      funext x i
      simp only [Bₙ, P, cellSeries_apply]
      symm
      refine Finset.sum_subset (hIncluded.trans (hNested hn)) fun m hm ht => ?_
      simp [hZeroOff n m hm ht]
    have hpL2 : MemLp (fun x => asVector (P x)) 2 cellMeasure := cellSeries_memLp _ _
    have hSameLp : hB.toLp _ = hpL2.toLp _ := by
      apply tendsto_nhds_unique hLimitB
      refine Tendsto.congr' ?_ tendsto_const_nhds
      refine (eventually_ge_atTop N).mono fun n hn => ?_
      apply Lp.ext
      filter_upwards [(hBₙ n).coeFn_toLp, hpL2.coeFn_toLp] with x hx hy
      change (hpL2.toLp _) x = ((hBₙ n).toLp _) x
      rw [hy, hx]
      exact congrArg (fun f : Point → Point => asVector (f x)) (hStable n hn).symm
    have hAE : B =ᵐ[cellMeasure] P := by
      have hAE' := hB.coeFn_toLp
      rw [hSameLp] at hAE'
      filter_upwards [hAE', hpL2.coeFn_toLp] with x hx hy
      exact WithLp.toLp_injective 2 (hx.symm.trans hy)
    have hPol : P = fun x => σ • Q x := by
      calc
        _ = cellSeries t (fun m => σ • a m) := by
          funext x i
          simp only [P, cellSeries_apply]
          apply Finset.sum_congr rfl
          intro m hm
          rw [(hModeEq N m (hIncluded hm)).1]
        _ = _ := series_smul t a σ
    have hQ : TorusPeriodic Q ∧ ∀ x, torusCurl Q x = P x :=
      hPotential t (fun m hm => hNZ N m (hIncluded hm))
    refine ⟨t, p, (fun m l hm hl => hOpp N m l (hIncluded hm) (hIncluded hl)), ?_,
      synthesis_contDiff _ _, ?_, hAE, ?_⟩
    · intro m hm
      exact (hModeEq N m (hIncluded hm)).2 (hIndex ⟨m, hm⟩).2
    · rw [show woltjerSynthesis (fun m : {m // m ∈ t} => woltjerWaveVector m.1)
          (fun m => p m.1) = P from rfl, hPol]
      exact fun i x => by simp only [hQ.1 i x]
    · intro x
      change torusCurl P x = σ • P x
      conv_lhs => rw [hPol]
      rw [curl_const_smul Q (synthesis_contDiff _ _) σ x, hQ.2 x]
  · rintro ⟨s', p', _, _, hP, hPer, hAE, hCurl⟩
    let P := cellSeries s' p'
    have hTest := hWeakCurl P hP hPer
    have hLeft : torusIntegral (fun x => B x ⬝ᵥ P x) = E := by
      apply integral_congr_ae
      filter_upwards [hAE] with x hx
      change B x = P x at hx
      change B x ⬝ᵥ P x = B x ⬝ᵥ B x
      rw [← hx]
    have hRight : torusIntegral (fun x => D x ⬝ᵥ torusCurl P x) = σ * H := by
      change (∫ x, D x ⬝ᵥ torusCurl P x ∂cellMeasure) =
        σ * (∫ x, D x ⬝ᵥ B x ∂cellMeasure)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hAE] with x hx
      change B x = P x at hx
      change D x ⬝ᵥ torusCurl P x = σ * (D x ⬝ᵥ B x)
      have hCurl' : torusCurl P x = σ • P x := hCurl x
      rw [hCurl', dotProduct_smul, smul_eq_mul, hx]
    rw [← hσH, ← hRight, ← hLeft]
    exact hTest

end Coelestis.Plasma
