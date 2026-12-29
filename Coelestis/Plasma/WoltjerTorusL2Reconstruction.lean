import Coelestis.Plasma.WoltjerTorusL2Limit

/-!
# Reconstruction of periodic magnetic fields and Coulomb potentials in L² (PL-12)

Real transverse magnetic modes are indexed by distinct nonzero integer frequencies
with at most one frequency from each opposite pair. The magnetic coefficients and
the corresponding modal Coulomb-potential coefficients have summable squared
amplitudes. Finite Parseval and Hilbert-space completeness give strong L²
limits of the magnetic and potential cutoffs. The weak curl equation passes
to the limits by periodic integration by parts. The fixed-helicity energy
bound then follows from the strong-limit inequality.

The data specify a sequence of modes. Arbitrary solenoidal input fields,
boundary conditions on other domains, and dynamical relaxation are separate.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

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
  letI : IsFiniteMeasure cellMeasure := ⟨by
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

private theorem torusCurl_eq_woltjerCurl_limit (F : Point → Point)
    (hF : ContDiff ℝ 1 F) (x : Point) : torusCurl F x = woltjerCurl F x := by
  have hPartial (j i : Fin 3) :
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
  simp only [torusCurl, woltjerCurl, hPartial]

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

private noncomputable def singleMode (m : Fin 3 → ℤ) (p : Point × Point) : Point → Point :=
  woltjerSynthesis (fun _ : Unit => woltjerWaveVector m) (fun _ => p)

private theorem singleMode_memLp (m : Fin 3 → ℤ) (p : Point × Point) :
    MemLp (fun x => asVector (singleMode m p x)) 2 cellMeasure :=
  continuous_memLp_cell (synthesis_contDiff _ _).continuous

private noncomputable def singleModeL2 (m : Fin 3 → ℤ) (p : Point × Point) : CellL2 :=
  (singleMode_memLp m p).toLp _

private theorem singleModeL2_norm_sq (m : Fin 3 → ℤ) (h : m ≠ -m) (p : Point × Point) :
    ‖singleModeL2 m p‖ ^ 2 = woltjerModeInner p p / 2 := by
  rw [← real_inner_self_eq_norm_sq, singleModeL2, l2_inner_eq_pairing]
  simpa [singleMode] using
    woltjer_torus_polynomial_parseval (fun _ : Unit => m)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => h) (fun _ => p) (fun _ => p)

private theorem distinctModes_orthogonal (m l : Fin 3 → ℤ) (hm : m ≠ l)
    (hOpp : m ≠ -l) (hhOpp : l ≠ -m) (hmSelf : m ≠ -m) (hlSelf : l ≠ -l)
    (p q : Point × Point) :
    inner ℝ (singleModeL2 m p) (singleModeL2 l q) = 0 := by
  rw [singleModeL2, singleModeL2, l2_inner_eq_pairing]
  let fs : Fin 2 → Fin 3 → ℤ := ![m, l]
  have hInj : Function.Injective fs := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [fs]
  have hNoOpp (i j : Fin 2) : fs i ≠ -fs j := by
    fin_cases i <;> fin_cases j <;> simp_all [fs]
  have hP : woltjerSynthesis (fun j => woltjerWaveVector (fs j)) ![p, 0] =
      singleMode m p := by
    funext x i
    simp [fs, singleMode, woltjerSynthesis, Fin.sum_univ_two]
  have hQ : woltjerSynthesis (fun j => woltjerWaveVector (fs j)) ![0, q] =
      singleMode l q := by
    funext x i
    simp [fs, singleMode, woltjerSynthesis, Fin.sum_univ_two]
  have h := woltjer_torus_polynomial_parseval fs hInj hNoOpp ![p, 0] ![0, q]
  dsimp only at h
  rw [hP, hQ] at h
  simpa [Fin.sum_univ_two, woltjerModeInner] using h

private theorem modal_series_summable
    (m : ℕ → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l) (p : ℕ → Point × Point)
    (hSq : Summable (fun j => woltjerModeInner (p j) (p j))) :
    Summable (fun j => singleModeL2 (m j) (p j)) := by
  let f := fun j => singleModeL2 (m j) (p j)
  let V : ℕ → Submodule ℝ CellL2 := fun j => ℝ ∙ f j
  have hOrth : OrthogonalFamily ℝ (fun j => V j) (fun j => (V j).subtypeₗᵢ) := by
    intro j l hjl v w
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp w.property
    change inner ℝ (v : CellL2) (w : CellL2) = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right]
    rw [distinctModes_orthogonal _ _ (hInj.ne hjl) (hOpp j l) (hOpp l j) (hOpp j j) (hOpp l l)]
    simp
  let v : ∀ j, V j := fun j => ⟨f j, Submodule.mem_span_singleton_self (f j)⟩
  change Summable (fun j => (V j).subtypeₗᵢ (v j))
  apply (hOrth.summable_iff_norm_sq_summable v).2
  convert hSq.div_const 2 using 1
  funext j
  exact singleModeL2_norm_sq _ (hOpp j j) _

private theorem prefix_l2_eq_sum (m : ℕ → Fin 3 → ℤ) (p : ℕ → Point × Point) (n : ℕ)
    (h : MemLp (fun x => asVector
      (woltjerSynthesis (fun j : Fin n => woltjerWaveVector (m j)) (fun j => p j) x))
      2 cellMeasure) :
    h.toLp _ = ∑ j ∈ Finset.range n, singleModeL2 (m j) (p j) := by
  apply Lp.ext
  have hModes : ∀ᵐ x ∂cellMeasure, ∀ j, (singleModeL2 (m j) (p j)) x =
      asVector (singleMode (m j) (p j) x) :=
    ae_all_iff.mpr fun j => (singleMode_memLp (m j) (p j)).coeFn_toLp
  filter_upwards [h.coeFn_toLp, Lp.coeFn_fun_finsetSum (Finset.range n)
    (fun j => singleModeL2 (m j) (p j)), hModes] with x hx hs hm
  rw [hx, hs]
  simp_rw [hm]
  change _ = ∑ j ∈ Finset.range n,
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (singleMode (m j) (p j) x)
  rw [← map_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  ext i
  simp [woltjerSynthesis, singleMode]

/-- Square-summable transverse modes and modal potentials reconstruct a magnetic
field, its weak curl potential and the sharp unit-cell helicity bound. -/
theorem woltjer_torus_l2_reconstruct
    (m : ℕ → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (coeff : ℕ → Point × Point)
    (hCos : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).1 = 0)
    (hSin : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).2 = 0)
    (hFieldSq : Summable (fun j => woltjerModeInner (coeff j) (coeff j)))
    (hPotentialSq : Summable (fun j =>
      let a := woltjerModePotential (woltjerWaveVector (m j)) (coeff j)
      woltjerModeInner a a)) :
    let k := fun j => woltjerWaveVector (m j)
    let a := fun j => woltjerModePotential (k j) (coeff j)
    let Aₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => a j)
    let Bₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => coeff j)
    ∃ A B : Point → Point,
      ∃ (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
        (hB : MemLp (fun x => asVector (B x)) 2 cellMeasure)
        (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
        (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure),
        Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) ∧
        Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) ∧
        (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
          torusIntegral (fun x => B x ⬝ᵥ C x) =
            torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
        (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
          torusIntegral (fun x => B x ⬝ᵥ B x) := by
  let k := fun j => woltjerWaveVector (m j)
  let a := fun j => woltjerModePotential (k j) (coeff j)
  let Aₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => a j)
  let Bₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => coeff j)
  have hAₙ (n : ℕ) : MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure :=
    continuous_memLp_cell (synthesis_contDiff _ _).continuous
  have hBₙ (n : ℕ) : MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure :=
    continuous_memLp_cell (synthesis_contDiff _ _).continuous
  let Au : CellL2 := ∑' j, singleModeL2 (m j) (a j)
  let Bu : CellL2 := ∑' j, singleModeL2 (m j) (coeff j)
  let A : Point → Point := fun x => WithLp.ofLp (Au x)
  let B : Point → Point := fun x => WithLp.ofLp (Bu x)
  have hA : MemLp (fun x => asVector (A x)) 2 cellMeasure := Lp.memLp Au
  have hB : MemLp (fun x => asVector (B x)) 2 cellMeasure := Lp.memLp Bu
  have hLimitA : Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) := by
    have hCut (n : ℕ) : (hAₙ n).toLp _ = ∑ j ∈ Finset.range n, singleModeL2 (m j) (a j) :=
      prefix_l2_eq_sum m a n (hAₙ n)
    have hAu : hA.toLp _ = Au := Lp.toLp_coeFn Au hA
    simp_rw [hCut, hAu]
    exact (modal_series_summable m hInj hOpp a hPotentialSq).hasSum.tendsto_sum_nat
  have hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) := by
    have hCut (n : ℕ) : (hBₙ n).toLp _ =
        ∑ j ∈ Finset.range n, singleModeL2 (m j) (coeff j) :=
      prefix_l2_eq_sum m coeff n (hBₙ n)
    have hBu : hB.toLp _ = Bu := Lp.toLp_coeFn Bu hB
    simp_rw [hCut, hBu]
    exact (modal_series_summable m hInj hOpp coeff hFieldSq).hasSum.tendsto_sum_nat
  refine ⟨A, B, hA, hB, hAₙ, hBₙ, hLimitA, hLimitB, ?_, ?_⟩
  · intro C hC hCPer
    have hCmem := continuous_memLp_cell hC.continuous
    have hCurlCmem := continuous_memLp_cell (continuous_torusCurl hC)
    have hLeft := pairings_tendsto hLimitB
      (tendsto_const_nhds (x := hCmem.toLp _) (f := atTop))
    have hRight := pairings_tendsto hLimitA
      (tendsto_const_nhds (x := hCurlCmem.toLp _) (f := atTop))
    have hFinite (n : ℕ) : torusIntegral (fun x => Bₙ n x ⬝ᵥ C x) =
        torusIntegral (fun x => Aₙ n x ⬝ᵥ torusCurl C x) := by
      have hNZ (j : ℕ) : k j ⬝ᵥ k j ≠ 0 := by
        intro hz
        have hVec := dotProduct_self_eq_zero.mp hz
        have hm : m j = 0 := by
          funext i
          have hi := congrFun hVec i
          change (m j i : ℝ) * (2 * Real.pi) = 0 at hi
          change m j i = 0
          exact_mod_cast (mul_eq_zero.mp hi).resolve_right (by positivity : 2 * Real.pi ≠ 0)
        exact hOpp j j (by simp [hm])
      have hPot := woltjer_torus_polynomial_potential (fun j : Fin n => m j)
        (fun j => coeff j) (fun j => hNZ j) (fun j => hCos j) (fun j => hSin j)
      have hSmooth : ContDiff ℝ 1 (Aₙ n) := synthesis_contDiff _ _
      have hPer : TorusPeriodic (Aₙ n) := fun i x => hPot.1 x i
      have hCurl (x : Point) : torusCurl (Aₙ n) x = Bₙ n x :=
        (torusCurl_eq_woltjerCurl_limit _ hSmooth x).trans (hPot.2.1 x)
      simpa only [hCurl] using torusIntegral_curl_dot_eq _ _ hSmooth hC hPer hCPer
    exact tendsto_nhds_unique hLeft (by simpa only [hFinite] using hRight)
  · exact woltjer_torus_l2_limit_helicity_bound (ι := Fin)
      (fun n (j : Fin n) => m j) (fun _ => hInj.comp Fin.val_injective)
      (fun _ j l => hOpp j l) (fun _ j => coeff j) (fun _ j => hCos j) (fun _ j => hSin j)
      A B Aₙ Bₙ (fun _ => rfl) (fun _ => rfl) hA hB hAₙ hBₙ hLimitA hLimitB

end Coelestis.Plasma
