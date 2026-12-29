import Coelestis.Elasticity.EshelbyEllipsoidKelvinWeakStress
import Coelestis.Elasticity.EshelbyEllipsoidKelvinInteriorContinuation
import Coelestis.Elasticity.EshelbyEllipsoidKelvinExteriorTrace

/-!
# EA-14 · Weak balance of the actual interior and exterior Lamé stresses

The actual Kelvin field has smooth continuations from each side of the
ellipsoid. On a small open neighborhood of any interface point, take
their classical gradient fields and subtract the uniform eigenstress
only on the interior side. This piecewise physical stress has zero
weak divergence for compactly supported smooth tests in that
neighborhood. See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

noncomputable section
open scoped Classical

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ

private theorem coordinate_line_deriv (j : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (j.insertNth s q : X)) (Pi.single j 1) t := by
  have hEq (s : ℝ) : (j.insertNth s q : X) = j.insertNth 0 q + s • Pi.single j 1 := by
    rw [funext_iff, j.forall_iff_succAbove]
    exact ⟨by simp, fun k => by simp⟩
  rw [show (fun s => (j.insertNth s q : X)) = fun s => j.insertNth 0 q + s • Pi.single j 1 from funext hEq]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ) : X)).const_add (j.insertNth 0 q)

private theorem continuous_on_test_integrable {U : Set X} {f φ : X → ℝ} (hf : ContinuousOn f U)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hSub : tsupport φ ⊆ U) :
    Integrable (fun y => f y * φ y) := by
  have hEq : ((tsupport φ).indicator (fun y => f y * φ y)) = fun y => f y * φ y := by
    funext y
    by_cases hy : y ∈ tsupport φ
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [← hEq]
  exact (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
    (((hf.mono hSub).mul hφ.continuousOn).integrableOn_compact hφc)

set_option maxHeartbeats 850000 in
/-- The phase-wise actual Lamé stress, including the interior eigenstress, is weakly divergence-free near each interface point. -/
theorem eshelby_ellipsoid_kelvin_local_stress_equilibrium (a x : Fin 3 → ℝ)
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
        ∀ (φ : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∀ i : Fin 3,
          let K := {y | eshelbyConfocalLevel a y 0 ≤ 1}
          let G (r j : Fin 3) (y : Fin 3 → ℝ) :=
            if y ∈ K then fderiv ℝ (fun z => um z r) y (Pi.single j 1)
            else fderiv ℝ (fun z => up z r) y (Pi.single j 1)
          (∑ j : Fin 3, ∫ y,
            (lam * (if i = j then 1 else 0) * (∑ k : Fin 3, G k k y) +
                μ * (G i j y + G j i y) - K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y) *
              fderiv ℝ φ y (Pi.single j 1)) = 0 := by
  classical
  let u (y : X) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)
  obtain ⟨um, hUm, hIn⟩ :=
    eshelby_ellipsoid_kelvin_interior_continuation a ha lam μ ν hμ hν hLam hLong E
  obtain ⟨up, hUp, hOut⟩ :=
    eshelby_ellipsoid_kelvin_exterior_continuation a x ha hx lam μ ν hμ hν hLam hLong E
  obtain ⟨V, hV, hCV⟩ := hUp.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  obtain ⟨P, hP, hOpenP, hxP⟩ := mem_nhds_iff.mp hOut
  let U := O ∩ P
  have hU : IsOpen U := hO.inter hOpenP
  have hCuM : ContDiffOn ℝ 2 um U := (hUm.of_le (by simp)).contDiffOn
  have hCuP : ContDiffOn ℝ 2 up U := hCV.mono (inter_subset_left.trans hOV)
  have hIn' (y : X) (_ : y ∈ U) (hy : eshelbyConfocalLevel a y 0 < 1) : um y = u y := hIn y hy
  have hOut' (y : X) (hy : y ∈ U) (hy' : 1 < eshelbyConfocalLevel a y 0) : up y = u y := hP hy.2 hy'
  refine ⟨U, hU, ⟨hxO, hxP⟩, um, up, hCuM, hCuP, hIn', hOut', ?_⟩
  intro φ hφ hφc hφU i
  let K : Set X := {y | eshelbyConfocalLevel a y 0 ≤ 1}
  let Gm (r j : Fin 3) (y : X) := fderiv ℝ (fun z => um z r) y (Pi.single j 1)
  let Gp (r j : Fin 3) (y : X) := fderiv ℝ (fun z => up z r) y (Pi.single j 1)
  let G (r j : Fin 3) (y : X) := if y ∈ K then Gm r j y else Gp r j y
  let Dφ (k : Fin 3) (y : X) := fderiv ℝ φ y (Pi.single k 1)
  let σ (j : Fin 3) (y : X) :=
    lam * (if i = j then 1 else 0) * (∑ k, G k k y) + μ * (G i j y + G j i y)
  have hLevel : Continuous (fun y : X => eshelbyConfocalLevel a y 0) := by
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun k _ => ((continuous_apply k).pow 2).div_const _
  have hK : MeasurableSet K := (isClosed_le hLevel continuous_const).measurableSet
  have hUmD (r : Fin 3) : ContDiffOn ℝ 2 (fun y => um y r) U := contDiffOn_pi.mp hCuM r
  have hUpD (r : Fin 3) : ContDiffOn ℝ 2 (fun y => up y r) U := contDiffOn_pi.mp hCuP r
  have hDm (r j : Fin 3) : ContinuousOn (Gm r j) U :=
    ((hUmD r).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hDp (r j : Fin 3) : ContinuousOn (Gp r j) U :=
    ((hUpD r).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hDφ (k : Fin 3) : Continuous (Dφ k) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφc (k : Fin 3) : HasCompactSupport (Dφ k) := HasCompactSupport.fderiv_apply ℝ hφc _
  have hDφU (k : Fin 3) : tsupport (Dφ k) ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hφU
  have hG (r j k : Fin 3) : Integrable (fun y => G r j y * Dφ k y) := by
    have hm := continuous_on_test_integrable (hDm r j) (hDφ k) (hDφc k) (hDφU k)
    have hp := continuous_on_test_integrable (hDp r j) (hDφ k) (hDφc k) (hDφU k)
    have hEq : (fun y => G r j y * Dφ k y) =
        K.indicator (fun y => Gm r j y * Dφ k y) + Kᶜ.indicator (fun y => Gp r j y * Dφ k y) := by
      funext y
      by_cases hy : y ∈ K <;> simp [G, hy]
    rw [hEq]
    exact (hm.indicator hK).add (hp.indicator hK.compl)
  have hDer (r j : Fin 3) (q : Fin 2 → ℝ) (t : ℝ)
      (hSupport : (j.insertNth t q : X) ∈ tsupport φ)
      (ht : eshelbyConfocalLevel a (j.insertNth t q) 0 ≠ 1) :
      HasDerivAt (fun s => u (j.insertNth s q) r) (G r j (j.insertNth t q)) t := by
    let y : X := j.insertNth t q
    change HasDerivAt (fun s => u (j.insertNth s q) r) (G r j y) t
    have hyU : y ∈ U := hφU hSupport
    have hLine := coordinate_line_deriv j q t
    rcases lt_or_gt_of_ne ht with hm | hp
    · have hyn : y ∈ K := hm.le
      have hNear : U ∩ {z | eshelbyConfocalLevel a z 0 < 1} ∈ 𝓝 y :=
        (hU.inter (isOpen_lt hLevel continuous_const)).mem_nhds ⟨hyU, hm⟩
      have hEq : (fun s => u (j.insertNth s q) r) =ᶠ[𝓝 t]
          fun s => um (j.insertNth s q) r :=
        (hLine.continuousAt.eventually hNear).mono fun _ hs => (congrFun (hIn' _ hs.1 hs.2) r).symm
      have hF : DifferentiableAt ℝ (fun z : X => um z r) y :=
        ((hUmD r).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
      have hBase : y = j.insertNth t q := rfl
      have hD₀ := hF.hasFDerivAt.comp_hasDerivAt_of_eq t hLine hBase
      have hD : HasDerivAt (fun s => um (j.insertNth s q) r) (Gm r j y) t := by
        simpa only [Function.comp_def, Gm] using hD₀
      rw [show G r j y = Gm r j y from ite_eq_left hyn]
      exact hD.congr_of_eventuallyEq hEq
    · have hyn : y ∉ K := hp.not_ge
      have hNear : U ∩ {z | 1 < eshelbyConfocalLevel a z 0} ∈ 𝓝 y :=
        (hU.inter (isOpen_lt continuous_const hLevel)).mem_nhds ⟨hyU, hp⟩
      have hEq : (fun s => u (j.insertNth s q) r) =ᶠ[𝓝 t]
          fun s => up (j.insertNth s q) r :=
        (hLine.continuousAt.eventually hNear).mono fun _ hs => (congrFun (hOut' _ hs.1 hs.2) r).symm
      have hF : DifferentiableAt ℝ (fun z : X => up z r) y :=
        ((hUpD r).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
      have hBase : y = j.insertNth t q := rfl
      have hD₀ := hF.hasFDerivAt.comp_hasDerivAt_of_eq t hLine hBase
      have hD : HasDerivAt (fun s => up (j.insertNth s q) r) (Gp r j y) t := by
        simpa only [Function.comp_def, Gp] using hD₀
      rw [show G r j y = Gp r j y from ite_eq_right hyn]
      exact hD.congr_of_eventuallyEq hEq
  have hBalance := eshelby_ellipsoid_kelvin_weak_stress_pairing a ha lam μ ν hμ hν hLam hLong E i
    φ hφ hφc G hG hDer
  have hI (j : Fin 3) : Integrable (fun y => σ j y * Dφ j y) := by
    have hTrace := (integrable_finsetSum Finset.univ (fun k _ => hG k k j)).const_mul
      (lam * (if i = j then 1 else 0))
    have hShear := ((hG i j j).add (hG j i j)).const_mul μ
    have hEq (y : X) :
        σ j y * Dφ j y =
          (lam * (if i = j then 1 else 0)) * (∑ k, G k k y * Dφ j y) +
            μ * (G i j y * Dφ j y + G j i y * Dφ j y) := by
      unfold σ
      rw [← Finset.sum_mul]
      ring
    exact (hTrace.add hShear).congr (Eventually.of_forall fun y => (hEq y).symm)
  have hEigen (j : Fin 3) :
      Integrable (fun y => K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y * Dφ j y) := by
    have hEq : (fun y => K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y * Dφ j y) =
        K.indicator (fun y => eshelbyIsotropicEigenstress lam μ E i j * Dφ j y) := by
      funext y
      by_cases hy : y ∈ K <;> simp [hy]
    rw [hEq]
    exact (((hDφ j).integrable_of_hasCompactSupport (hDφc j)).const_mul _).indicator hK
  have hSubtract (j : Fin 3) :
      (∫ y, (σ j y - K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y) * Dφ j y) =
        (∫ y, σ j y * Dφ j y) -
          eshelbyIsotropicEigenstress lam μ E i j * (∫ y in K, Dφ j y) := by
    simp_rw [sub_mul]
    rw [integral_sub (hI j) (hEigen j)]
    congr 1
    have hEq (y : X) :
        K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y * Dφ j y =
          K.indicator (fun y => eshelbyIsotropicEigenstress lam μ E i j * Dφ j y) y := by
      by_cases hy : y ∈ K <;> simp [hy]
    simp_rw [hEq]
    rw [integral_indicator hK, integral_const_mul]
  change (∑ j, ∫ y, (σ j y - K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y) * Dφ j y) = 0
  simp_rw [hSubtract]
  have hBalance' : (∑ j, ∫ y, σ j y * Dφ j y) =
      ∑ j, eshelbyIsotropicEigenstress lam μ E i j * (∫ y in K, Dφ j y) := hBalance
  rw [Finset.sum_sub_distrib, hBalance', sub_self]

end Coelestis.Elasticity
