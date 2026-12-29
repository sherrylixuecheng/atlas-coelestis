import Coelestis.Plasma.WoltjerTorusContinuumEquality

/-!
# Attainment of the continuum unit-torus Woltjer minimum (PL-12)

For each signed helicity, the sharp squared-field bound is attained among
mean-zero, Fourier-solenoidal real Haar-L² fields on the unit three-torus
with an L² weak vector potential. At permeability one the magnetic
energy is half the squared-field integral. The construction lifts a real first
Fourier mode to the Haar space and uses its periodic inverse-curl potential.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))

local notation "Frequency" => (Fin 3 → ℤ)

private theorem cube_measure_preserving :
    MeasurePreserving quotientMap cellMeasure haarTorus3 := by
  have h := measurePreserving_pi
    (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioc 0 1))
    (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle))
    (fun _ => by simpa using UnitAddCircle.measurePreserving_mk 0)
  have hRestrict :
      Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioc 0 1)) =
        cellMeasure := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    exact Measure.restrict_congr_set
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ)))
  rw [hRestrict] at h
  rw [← volume_torus3_eq_haarTorus3, volume_pi]
  exact h

private theorem projComponentC_ae (i : Fin 3) (u : L2VF) :
    L2VF_projComponentC i u =ᵐ[haarTorus3] fun t => (u t i : ℂ) := by
  unfold L2VF_projComponentC L2VF_projComponent
  change ((RCLike.ofRealCLM (K := ℂ)).compLpL 2 haarTorus3)
        (((EuclideanSpace.proj i (𝕜 := ℝ)).compLpL 2 haarTorus3) u)
    =ᵐ[haarTorus3] _
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := haarTorus3)
      (RCLike.ofRealCLM (K := ℂ)) (((EuclideanSpace.proj i (𝕜 := ℝ)).compLpL 2 haarTorus3) u),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := haarTorus3)
      (EuclideanSpace.proj i (𝕜 := ℝ)) u] with t ht hu
  rw [ht, hu]
  rfl

private theorem basis_ae (m : Frequency) :
    torus3_mFourierBasis m =ᵐ[haarTorus3] UnitAddTorus.mFourier m := by
  have h : torus3_mFourierBasis m = UnitAddTorus.mFourierLp 2 m :=
    congrFun (UnitAddTorus.coe_mFourierBasis (d := Fin 3)) m
  rw [h]
  exact UnitAddTorus.coeFn_mFourierLp 2 m

private theorem character_on_cell (m : Frequency) (x : Point) :
    UnitAddTorus.mFourier m (quotientMap x) =
      Complex.exp (((woltjerWaveVector m ⬝ᵥ x : ℝ) : ℂ) * Complex.I) := by
  rw [ForMathlib.mFourier_apply_coe]
  congr 1
  simp only [woltjerWaveVector, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem single_axial_mode_lift (p : Point × Point)
    (hCos : p.1 0 = 0) (hSin : p.2 0 = 0) :
    let m : Frequency := ![1, 0, 0]
    ∃ u : L2VF, DivFreeL2 u ∧
      (∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) ∧
      (fun x i => u (quotientMap x) i) =ᵐ[cellMeasure]
        woltjerSynthesis (fun _ : Unit => woltjerWaveVector m) (fun _ => p) := by
  classical
  let m : Frequency := ![1, 0, 0]
  let F (t : Torus3) : Point := fun i =>
    p.1 i * (UnitAddTorus.mFourier m t).re + p.2 i * (UnitAddTorus.mFourier m t).im
  let V (t : Torus3) := asVector (F t)
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    exact (continuous_const.mul (Complex.continuous_re.comp (UnitAddTorus.mFourier m).continuous)).add
      (continuous_const.mul (Complex.continuous_im.comp (UnitAddTorus.mFourier m).continuous))
  have hV : Continuous V :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp hF
  let : IsFiniteMeasure haarTorus3 := by
    rw [← volume_torus3_eq_haarTorus3]
    infer_instance
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  have hLp : MemLp V 2 haarTorus3 :=
    MemLp.of_bound hV.aestronglyMeasurable M (Eventually.of_forall fun t => hM t (mem_univ t))
  let u : L2VF := hLp.toLp V
  let c (i : Fin 3) : ℂ := ((p.1 i : ℂ) - (p.2 i : ℂ) * Complex.I) / 2
  let d (i : Fin 3) : ℂ := ((p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I) / 2
  have hComponents (i : Fin 3) : L2VF_projComponentC i u =
      c i • torus3_mFourierBasis m + d i • torus3_mFourierBasis (-m) := by
    apply Lp.ext
    filter_upwards [projComponentC_ae i u, hLp.coeFn_toLp, basis_ae m, basis_ae (-m),
      Lp.coeFn_add (c i • torus3_mFourierBasis m) (d i • torus3_mFourierBasis (-m)),
      Lp.coeFn_smul (c i) (torus3_mFourierBasis m), Lp.coeFn_smul (d i) (torus3_mFourierBasis (-m))]
      with t hProj hu hm hn hAdd hC hD
    rw [hProj, show u t = V t from hu, hAdd]
    simp only [Pi.add_apply, hC, hD, Pi.smul_apply, smul_eq_mul]
    change ((F t i : ℝ) : ℂ) =
      c i * torus3_mFourierBasis m t + d i * torus3_mFourierBasis (-m) t
    rw [hm, hn, UnitAddTorus.mFourier_neg]
    dsimp only [F]
    generalize UnitAddTorus.mFourier m t = z
    apply Complex.ext <;> simp [c, d, Complex.mul_re, Complex.mul_im] <;> ring
  have hCoeff (i : Fin 3) (q : Frequency) :
      mFourierCoeff3 (L2VF_projComponentC i u) q =
        c i * (if q = m then 1 else 0) + d i * (if q = -m then 1 else 0) := by
    rw [hComponents]
    simp only [mFourierCoeff3, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply, smul_eq_mul]
  have hm0 : m ≠ 0 := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [m] at h0
  refine ⟨u, ?_, ?_, ?_⟩
  · intro q
    have h0 : mFourierCoeff3 (L2VF_projComponentC 0 u) q = 0 := by
      rw [hCoeff]
      simp [c, d, hCos, hSin]
    rw [Fin.sum_univ_three, h0]
    by_cases hp : q = m
    · subst q
      norm_num [m]
    by_cases hn : q = -m
    · subst q
      norm_num [m]
    simp [hCoeff, hp, hn]
  · intro i
    rw [hCoeff]
    simp [hm0, Ne.symm hm0]
  · have hAE := cube_measure_preserving.quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp
    filter_upwards [hAE] with x hx
    funext i
    change u (quotientMap x) i = _
    rw [show u (quotientMap x) = V (quotientMap x) from hx]
    change F (quotientMap x) i = _
    simp [F, m, woltjerSynthesis, character_on_cell, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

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

private theorem torusCurl_eq_woltjerCurl (A : Point → Point)
    (hA : ContDiff ℝ 1 A) (x : Point) : torusCurl A x = woltjerCurl A x := by
  have hPartial (j i : Fin 3) :
      torusPartial j (fun y => A y i) x = woltjerPartial A x j i := by
    let e : Point := Pi.single j 1
    have hLine : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hScalar (s : ℝ) : s • e = Pi.single j s := by
      ext l
      simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split <;> simp_all
    have hLine' : HasDerivAt (fun s : ℝ => x + Pi.single j s) e 0 := by
      simpa only [hScalar] using hLine
    have hOuter := ((contDiff_pi.1 hA i).differentiable one_ne_zero x).hasFDerivAt
    exact (hOuter.comp_hasDerivAt_of_eq (0 : ℝ) hLine' (by simp)).deriv.symm
  simp only [torusCurl, woltjerCurl, hPartial]

/-- The least squared-field integral at prescribed signed magnetic helicity
is attained and equals 2π times the absolute helicity. -/
theorem woltjer_torus_l2_fixed_helicity_minimum (H : ℝ) :
    let B (u : L2VF) : Point → Point := fun x i => u (quotientMap x) i
    let helicity (u : L2VF) (A : Point → Point) := torusIntegral (fun x => A x ⬝ᵥ B u x)
    let squaredField (u : L2VF) := torusIntegral (fun x => B u x ⬝ᵥ B u x)
    let admissible (u : L2VF) (A : Point → Point) :=
      DivFreeL2 u ∧
      (∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) ∧
      MemLp (fun x => asVector (A x)) 2 cellMeasure ∧
      (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
        torusIntegral (fun x => B u x ⬝ᵥ C x) = torusIntegral (fun x => A x ⬝ᵥ torusCurl C x))
    (∃ u A, admissible u A ∧ helicity u A = H ∧ squaredField u = (2 * Real.pi) * |H|) ∧
      ∀ u A, admissible u A → helicity u A = H → (2 * Real.pi) * |H| ≤ squaredField u := by
  dsimp only
  constructor
  · let m : Unit → Frequency := fun _ => ![1, 0, 0]
    let k := fun j => woltjerWaveVector (m j)
    obtain ⟨p, hTrans, hH, hE, _⟩ := woltjer_torus_first_mode_prescribed_helicity H
    let P := woltjerSynthesis k p
    let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (p j))
    have hK (j : Unit) : k j = ![2 * Real.pi, 0, 0] := by
      funext i
      fin_cases i <;> norm_num [k, m, woltjerWaveVector]
    have hNonzero (j : Unit) : k j ⬝ᵥ k j ≠ 0 := by
      rw [hK j]
      simp
    have hAxial (v : Point) (hv : k () ⬝ᵥ v = 0) : v 0 = 0 := by
      rw [hK (), vec3_dotProduct] at hv
      change (2 * Real.pi) * v 0 + 0 * v 1 + 0 * v 2 = 0 at hv
      simp only [zero_mul, add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left (by positivity)
    obtain ⟨u, hDiv, hMean, hRep⟩ := single_axial_mode_lift (p ())
      (hAxial _ (hTrans ()).1) (hAxial _ (hTrans ()).2)
    have hP : (fun x i => u (quotientMap x) i) =ᵐ[cellMeasure] P := by
      have hConst : (fun _ : Unit => p ()) = p := funext fun j => by cases j; rfl
      simpa only [hConst] using hRep
    have hPotential := woltjer_torus_polynomial_potential m p hNonzero
      (fun j => (hTrans j).1) (fun j => (hTrans j).2)
    have hA : ContDiff ℝ 1 A := synthesis_contDiff _ _
    have hAPer : TorusPeriodic A := fun i x => hPotential.1 x i
    have hCurl (x : Point) : torusCurl A x = P x := by
      rw [torusCurl_eq_woltjerCurl A hA]
      exact hPotential.2.1 x
    have hAV : Continuous (fun x => asVector (A x)) :=
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp hA.continuous
    have hCell : IsCompact (Icc (0 : Point) 1) := isCompact_Icc
    let : IsFiniteMeasure cellMeasure := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hCell.measure_lt_top⟩
    obtain ⟨M, hM⟩ := hCell.exists_bound_of_continuousOn hAV.continuousOn
    have hALp : MemLp (fun x => asVector (A x)) 2 cellMeasure :=
      MemLp.of_bound hAV.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_Icc hM)
    refine ⟨u, A, ⟨hDiv, hMean, hALp, ?_⟩, ?_, ?_⟩
    · intro C hC hPer
      rw [← torusIntegral_curl_dot_eq A C hA hC hAPer hPer]
      apply integral_congr_ae
      filter_upwards [hP] with x hx
      rw [hCurl x]
      exact congrArg (fun v : Point => v ⬝ᵥ C x) hx
    · refine (integral_congr_ae ?_).trans hH
      filter_upwards [hP] with x hx
      exact congrArg (fun v : Point => A x ⬝ᵥ v) hx
    · refine (integral_congr_ae ?_).trans hE
      filter_upwards [hP] with x hx
      exact congrArg (fun v : Point => v ⬝ᵥ v) hx
  · rintro u A ⟨hDiv, hMean, hA, hCurl⟩ hH
    rw [← hH]
    exact (woltjer_torus_l2_equality_iff_first_shell u hDiv hMean A hA hCurl).1

end Coelestis.Plasma
