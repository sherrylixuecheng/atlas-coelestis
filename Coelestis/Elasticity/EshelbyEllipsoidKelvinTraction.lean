import Coelestis.Elasticity.EshelbyEllipsoidKelvinLocalStress
import Coelestis.Elasticity.EshelbyLocalStressScaling
import Coelestis.Elasticity.EshelbyEllipsoidStressBlowup
import Coelestis.Elasticity.EshelbyHalfspaceFlux
import Coelestis.Elasticity.EshelbyCartesianNormalFrame
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# EA-14 · Classical traction transmission for the actual Kelvin ellipsoid

At every interface point the actual interior and exterior Kelvin
displacements have classical smooth continuations. Rescale their weak
stress balance about that point. The two constant halfspace limits
inherit weak balance and therefore have equal normal flux. The
interior stress includes subtraction of the uniform eigenstress. The
normal used here is the outward ellipsoid conormal, a strictly positive
multiple of the unit normal.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- Lamé stress computed from the Cartesian Fréchet gradient of a displacement branch. -/
noncomputable def eshelbyLameStressOfBranch (lam μ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  lam * (if i = j then 1 else 0) *
      (∑ k, fderiv ℝ (fun z => u z k) y (Pi.single k 1)) +
    μ * (fderiv ℝ (fun z => u z i) y (Pi.single j 1) +
      fderiv ℝ (fun z => u z j) y (Pi.single i 1))

private abbrev X := Fin 3 → ℝ

private theorem stress_continuousAt (U : Set X) (hU : IsOpen U)
    (u : X → X) (hu : ContDiffOn ℝ 2 u U) (x : X) (hx : x ∈ U)
    (lam μ : ℝ) (i : Fin 3) :
    ContinuousAt (fun y j => eshelbyLameStressOfBranch lam μ u y i j) x := by
  have hG (r j : Fin 3) : ContinuousAt (fun y => fderiv ℝ (fun z => u z r) y (Pi.single j 1)) x := by
    have h := (contDiffOn_pi.mp hu r).continuousOn_fderiv_of_isOpen hU (by simp)
    exact (h.clm_apply continuousOn_const).continuousAt (hU.mem_nhds hx)
  apply continuousAt_pi.mpr
  intro j
  unfold eshelbyLameStressOfBranch
  have hTrace : ContinuousAt (fun y => ∑ k, fderiv ℝ (fun z => u z k) y (Pi.single k 1)) x :=
    tendsto_finsetSum _ fun k _ => hG k k
  exact (continuousAt_const.mul hTrace).add
    (continuousAt_const.mul ((hG i j).add (hG j i)))

private theorem stress_measurable (u : X → X) (lam μ : ℝ) (i : Fin 3) :
    Measurable (fun y j => eshelbyLameStressOfBranch lam μ u y i j) := by
  have hG (r j : Fin 3) : Measurable (fun y => fderiv ℝ (fun z => u z r) y (Pi.single j 1)) :=
    measurable_fderiv_apply_const ℝ _ _
  apply Measurable.of_eval
  intro j
  unfold eshelbyLameStressOfBranch
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ => hG k k)).add
    (measurable_const.mul ((hG i j).add (hG j i)))

private theorem eval_clm_eq_sum (L : X →L[ℝ] ℝ) (v : X) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  have h : (∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : X)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  calc
    L v = L (∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : X)) := congrArg L h.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

set_option maxHeartbeats 1400000 in
/-- The actual interior and exterior Kelvin displacements give the same classical traction at the ellipsoid interface. -/
theorem eshelby_ellipsoid_kelvin_classical_traction (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ um up : (Fin 3 → ℝ) → (Fin 3 → ℝ),
        ContDiffOn ℝ 2 um U ∧ ContDiffOn ℝ 2 up U ∧
        (∀ y ∈ U, eshelbyConfocalLevel a y 0 < 1 →
          um y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) ∧
        (∀ y ∈ U, 1 < eshelbyConfocalLevel a y 0 →
          up y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) ∧
        ∀ i : Fin 3,
          (∑ j, eshelbyEllipsoidConormal a x j *
            (eshelbyLameStressOfBranch lam μ um x i j - eshelbyIsotropicEigenstress lam μ E i j)) =
          ∑ j, eshelbyEllipsoidConormal a x j * eshelbyLameStressOfBranch lam μ up x i j := by
  classical
  obtain ⟨U, hU, hxU, um, up, hUm, hUp, hIn, hOut, hW⟩ :=
    eshelby_ellipsoid_kelvin_local_stress_equilibrium a x ha hx lam μ ν hμ hν hLam hLong E
  let n := eshelbyEllipsoidConormal a x
  obtain ⟨P, hP, c, hc, hNormal⟩ :=
    eshelby_cartesian_normal_frame n (eshelby_ellipsoid_conormal_ne_zero a x ha hx)
  refine ⟨U, hU, hxU, um, up, hUm, hUp, hIn, hOut, fun i => ?_⟩
  let Fm (y : X) (j : Fin 3) := eshelbyLameStressOfBranch lam μ um y i j -
    eshelbyIsotropicEigenstress lam μ E i j
  let Fp (y : X) (j : Fin 3) := eshelbyLameStressOfBranch lam μ up y i j
  let F (y : X) := if eshelbyConfocalLevel a y 0 ≤ 1 then Fm y else Fp y
  have hm : Measurable Fm := (stress_measurable um lam μ i).sub measurable_const
  have hp : Measurable Fp := stress_measurable up lam μ i
  have hmx : ContinuousAt Fm x := (stress_continuousAt U hU um hUm x hxU lam μ i).sub continuousAt_const
  have hpx : ContinuousAt Fp x := stress_continuousAt U hU up hUp x hxU lam μ i
  have hWeak (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
      (∫ y : X, ∑ j : Fin 3, F y j * fderiv ℝ φ y (Pi.single j 1)) = 0 := by
    let K : Set X := {y | eshelbyConfocalLevel a y 0 ≤ 1}
    let Gm (r j : Fin 3) (y : X) := fderiv ℝ (fun z => um z r) y (Pi.single j 1)
    let Gp (r j : Fin 3) (y : X) := fderiv ℝ (fun z => up z r) y (Pi.single j 1)
    let G (r j : Fin 3) (y : X) := if y ∈ K then Gm r j y else Gp r j y
    let D (j : Fin 3) (y : X) := fderiv ℝ φ y (Pi.single j 1)
    have hPDE := hW φ hφ hφc hφU i
    have hF (j : Fin 3) (y : X) :
        F y j = lam * (if i = j then 1 else 0) * (∑ k, G k k y) +
          μ * (G i j y + G j i y) - K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y := by
      by_cases h : y ∈ K
      · have h' : eshelbyConfocalLevel a y 0 ≤ 1 := h
        simp [F, Fm, eshelbyLameStressOfBranch, G, Gm, h, h']
      · have h' : ¬ eshelbyConfocalLevel a y 0 ≤ 1 := h
        simp [F, Fp, eshelbyLameStressOfBranch, G, Gp, h, h']
    have hJ (j : Fin 3) : Integrable (fun y : X => F y j * D j y) := by
      have hDc : HasCompactSupport (D j) := HasCompactSupport.fderiv_apply ℝ hφc _
      have hD : Continuous (D j) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hDU : tsupport (D j) ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hφU
      have hC (v : X → ℝ) (hv : ContinuousOn v U) : Integrable (fun y => v y * D j y) := by
        rw [← show (tsupport (D j)).indicator (fun y => v y * D j y) = fun y => v y * D j y from
          funext fun y => by
            by_cases hy : y ∈ tsupport (D j)
            · exact indicator_of_mem hy _
            · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero]]
        exact (integrable_indicator_iff (isClosed_tsupport _).measurableSet).2
          (((hv.mono hDU).mul hD.continuousOn).integrableOn_compact hDc)
      have hBranch (u : X → X) (hu : ContDiffOn ℝ 2 u U) :
          ContinuousOn (fun y => eshelbyLameStressOfBranch lam μ u y i j) U := by
        intro y hy
        exact (continuousAt_pi.mp (stress_continuousAt U hU u hu y hy lam μ i) j).continuousWithinAt
      have hFm : Integrable (fun y => Fm y j * D j y) :=
        hC _ ((hBranch um hUm).sub continuousOn_const)
      have hFp : Integrable (fun y => Fp y j * D j y) := hC _ (hBranch up hUp)
      have hLevel : Continuous (fun y : X => eshelbyConfocalLevel a y 0) := by
        unfold eshelbyConfocalLevel
        exact continuous_finsetSum _ fun k _ => ((continuous_apply k).pow 2).div_const _
      have hK : MeasurableSet K := (isClosed_le hLevel continuous_const).measurableSet
      have hEq : (fun y => F y j * D j y) =
          K.indicator (fun y => Fm y j * D j y) + Kᶜ.indicator (fun y => Fp y j * D j y) := by
        funext y
        by_cases hy : y ∈ K
        · have hy' : eshelbyConfocalLevel a y 0 ≤ 1 := hy
          simp [F, hy, hy']
        · have hy' : ¬ eshelbyConfocalLevel a y 0 ≤ 1 := hy
          simp [F, hy, hy']
      rw [hEq]
      exact (hFm.indicator hK).add (hFp.indicator hK.compl)
    change (∫ y : X, ∑ j, F y j * D j y) = 0
    rw [integral_finsetSum Finset.univ (fun j _ => hJ j)]
    simp_rw [hF]
    exact hPDE
  have hHalf (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ z, fderiv ℝ φ z (if (P z).2 ≤ 0 then Fm x else Fp x)) = 0 := by
    have hLimit := eshelby_ellipsoid_stress_halfspace_limit a x ha hx Fm Fp hm hp hmx hpx φ
      (hφ.of_le (by simp)) hφc
    have hZero := eshelby_local_stress_scaling U hU x hxU F hWeak φ hφ hφc
    have hApply (y : X) (j : Fin 3) : F y j =
        (if eshelbyConfocalLevel a y 0 ≤ 1 then Fm y j else Fp y j) := by
      by_cases hy : eshelbyConfocalLevel a y 0 ≤ 1 <;> simp [F, hy]
    have hZeroEq : (fun ε : ℝ => ∫ z : X,
        ∑ j : Fin 3, (if eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 then Fm (x + ε • z) j
          else Fp (x + ε • z) j) * fderiv ℝ φ z (Pi.single j 1)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [hZero] with ε hε
      simpa only [hApply] using hε
    have hLimitZero : (∫ z : X, ∑ j : Fin 3,
        (if (∑ k, n k * z k) ≤ 0 then Fm x j else Fp x j) * fderiv ℝ φ z (Pi.single j 1)) = 0 :=
      tendsto_nhds_unique hLimit (tendsto_const_nhds.congr' hZeroEq.symm)
    have hSign (z : X) : (P z).2 ≤ 0 ↔ (∑ j, n j * z j) ≤ 0 := by
      rw [hNormal]
      simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left hc (b := ∑ j, n j * z j) (c := 0))
    have hEq (z : X) :
        fderiv ℝ φ z (if (P z).2 ≤ 0 then Fm x else Fp x) =
          ∑ j : Fin 3, (if (∑ k, n k * z k) ≤ 0 then Fm x j else Fp x j) *
            fderiv ℝ φ z (Pi.single j 1) := by
      by_cases hz : (∑ j, n j * z j) ≤ 0
      · simpa only [if_pos hz, if_pos ((hSign z).2 hz)] using eval_clm_eq_sum (fderiv ℝ φ z) (Fm x)
      · simpa only [if_neg hz, if_neg (mt (hSign z).1 hz)] using eval_clm_eq_sum (fderiv ℝ φ z) (Fp x)
    simp_rw [hEq]
    exact hLimitZero
  have hFlux := eshelby_halfspace_flux_match P hP (Fm x) (Fp x) hHalf
  simp_rw [hNormal] at hFlux
  exact mul_left_cancel₀ hc.ne' hFlux

end Coelestis.Elasticity
