import Coelestis.Elasticity.EshelbyKelvinVolumeKernel
import Coelestis.Elasticity.EshelbyCenteredBallDerivativeExchange
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EA-14 · Smooth exterior Kelvin volume displacement

Outside the compact ellipsoid, every source point stays away from the
evaluation pole locally. The smooth Kelvin Green kernel of Thomson
(DOI 10.1017/CBO9780511996009.038) and all its coordinate derivatives
can be integrated on that region. The actual eigenstress-contracted
Kelvin dipole volume displacement is smooth there. This is the
off-pole exterior step for the equal-modulus ellipsoidal inclusion of
Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ
private noncomputable abbrev V := eshelbyScalarVolumeIntegral

private theorem kelvin_line_zero (x : Cartesian) (i : Fin 3) :
    kelvinTranslate x i 0 = x := by
  funext l
  simp [kelvinTranslate]

private theorem kelvin_line_derivative (x : Cartesian) (i : Fin 3) :
    HasDerivAt (kelvinTranslate x i) (Pi.single i (1 : ℝ)) 0 := by
  have hEq : kelvinTranslate x i = fun t : ℝ => x + t • Pi.single i (1 : ℝ) := by
    funext t l
    simp [kelvinTranslate, Pi.single_apply, smul_eq_mul]
  rw [hEq]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Cartesian)).const_add x

private theorem kelvin_partial_eq_fderiv (f : Cartesian → ℝ) (x : Cartesian) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) : kelvinPartial f i x = fderiv ℝ f x (Pi.single i 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (kelvin_line_derivative x i) (kelvin_line_zero x i).symm).deriv

/-- Cartesian partial differentiation preserves smoothness on an open set. -/
theorem eshelby_kelvin_partial_contDiffOn {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (kelvinPartial f i) U := by
  have hF := (contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf
  refine (hF.2.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Cartesian => Pi.single i (1 : ℝ)) U)).congr ?_
  intro x hx
  exact kelvin_partial_eq_fderiv f x i ((hF.1 x hx).differentiableAt (hU.mem_nhds hx))

private theorem kelvin_square_sum_pos (x : Cartesian) (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

/-- The actual isotropic Kelvin point-force displacement is smooth off its pole. -/
theorem eshelby_kelvin_kernel_smooth (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => kelvinDisplacement μ ν F x i) ({0}ᶜ : Set (Fin 3 → ℝ)) := by
  let S : Set Cartesian := {0}ᶜ
  have hc (l : Fin 3) : ContDiff ℝ ∞ (fun x : Cartesian => x l) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) l
  have hs : ContDiff ℝ ∞ (fun x : Cartesian => ∑ l, x l ^ 2) :=
    ContDiff.sum fun l _ => (hc l).pow 2
  have hPos (x : Cartesian) (hx : x ∈ S) : 0 < ∑ l, x l ^ 2 := kelvin_square_sum_pos x hx
  have hw : ContDiffOn ℝ ∞ kelvinInvRadius S :=
    (hs.contDiffOn.sqrt fun x hx => (hPos x hx).ne').inv
      (fun x hx => (Real.sqrt_pos.mpr (hPos x hx)).ne')
  have hd : ContDiff ℝ ∞ (fun x : Cartesian => ∑ l, x l * F l) :=
    ContDiff.sum fun l _ => (hc l).mul contDiff_const
  simp only [kelvinDisplacement, div_eq_mul_inv]
  exact (((contDiffOn_const.mul hw).add
    (((hc i).contDiffOn.mul hd.contDiffOn).mul (hw.pow 3))).mul contDiffOn_const)

/-- Integrating a smooth off-pole kernel over a compact source preserves smoothness off that source. -/
theorem eshelby_compact_volume_smooth_off_source (K : Set Position) (hK : IsCompact K)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (Fin 3 → ℝ))) :
    ContDiffOn ℝ ∞ (eshelbyScalarVolumeIntegral K f) {x | (toLp 2 x : Position) ∉ K} := by
  let U : Set Cartesian := {x | (toLp 2 x : Position) ∉ K}
  let e : Position ≃L[ℝ] Cartesian :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hU : IsOpen U := hK.isClosed.isOpen_compl.preimage (PiLp.continuous_toLp 2 _)
  have hOff (q : Cartesian × Position) (hq : q ∈ U ×ˢ K) : q.1 - e q.2 ∈ ({0}ᶜ : Set Cartesian) := by
    intro h
    have hEq : q.1 = e q.2 := sub_eq_zero.mp h
    have hLift := congrArg (WithLp.toLp 2) hEq
    have hin : (toLp 2 q.1 : Position) ∈ K := by
      rw [show (toLp 2 q.1 : Position) = q.2 from hLift]
      exact hq.2
    exact hq.1 hin
  rw [contDiffOn_infty]
  intro n
  have hF : ContDiffOn ℝ n (Function.uncurry fun (x : Cartesian) (y : Position) => f (x - ofLp y))
      (U ×ˢ K) :=
    (hf.of_le (by simp)).comp (contDiff_fst.sub (e.contDiff.comp contDiff_snd)).contDiffOn hOff
  exact hF.parametric_integral hU hK (Subset.refl K) hK.measure_ne_top

/-- Outside a compact source, a Kelvin coordinate derivative passes through its volume integral. -/
theorem eshelby_compact_volume_partial_off_source (K : Set Position) (hK : IsCompact K)
    (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (Fin 3 → ℝ)))
    (x : Fin 3 → ℝ) (hx : (toLp 2 x : Position) ∉ K) (i : Fin 3) :
    kelvinPartial (eshelbyScalarVolumeIntegral K f) i x =
      eshelbyScalarVolumeIntegral K (kelvinPartial f i) x := by
  let e : Position ≃L[ℝ] Cartesian :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let b : Position := toLp 2 (Pi.single i (1 : ℝ))
  let g := kelvinPartial f i
  have hOff (z : Position) (hz : z ≠ 0) : e z ≠ 0 := by
    intro h
    exact hz (e.injective (h.trans e.map_zero.symm))
  have hPath (z : Position) (t : ℝ) : e (z + t • b) = kelvinTranslate (e z) i t := by
    funext l
    change ofLp (z + t • b) l = _
    simp [b, e, kelvinTranslate, smul_eq_mul]
  have hD (z : Position) (hz : z ≠ 0) : HasDerivAt (fun t : ℝ => f (e (z + t • b))) (g (e z)) 0 := by
    have hSmooth : ContDiffAt ℝ ∞ f (e z) :=
      hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hOff z hz))
    have hDer := (hSmooth.differentiableAt (by simp)).hasFDerivAt
    have hAlong := hDer.comp_hasDerivAt_of_eq (0 : ℝ) (kelvin_line_derivative (e z) i)
      (kelvin_line_zero (e z) i).symm
    rw [show g (e z) = fderiv ℝ f (e z) (Pi.single i 1) from
      kelvin_partial_eq_fderiv f (e z) i (hSmooth.differentiableAt (by simp))]
    simpa only [hPath, Function.comp_def] using hAlong
  have hg := eshelby_kelvin_partial_contDiffOn isClosed_singleton.isOpen_compl hf i
  have h := eshelby_off_pole_volume_hasDerivAt K hK (f ∘ e) (g ∘ e)
    (hf.continuousOn.comp e.continuous.continuousOn fun z hz => hOff z hz)
    (hg.continuousOn.comp e.continuous.continuousOn fun z hz => hOff z hz) (toLp 2 x) b hx hD
  have hF : (fun t : ℝ => ∫ y in K, (f ∘ e) (toLp 2 x + t • b - y)) =
      fun t => V K f (kelvinTranslate x i t) := by
    funext t
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change f (e (toLp 2 x + t • b - y)) = f (kelvinTranslate x i t - ofLp y)
      rw [e.map_sub, hPath]
      rfl
  have hG : (∫ y in K, (g ∘ e) (toLp 2 x - y)) = V K g x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change g (e (toLp 2 x - y)) = g (x - ofLp y)
      rw [e.map_sub]
      rfl
  rw [hF, hG] at h
  exact h.deriv

/-- The true Kelvin dipole volume displacement is smooth on the ellipsoid's open exterior. -/
theorem eshelby_ellipsoid_kelvin_volume_smooth_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (E : Fin 3 → Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x))
      {x | 1 < eshelbyConfocalLevel a x 0} := by
  let K := eshelbyEllipsoidRegion a
  let U : Set Cartesian := {x | (toLp 2 x : Position) ∉ K}
  let W (i : Fin 3) (z : Cartesian) :=
    ∑ j : Fin 3, ∑ k : Fin 3, eshelbyIsotropicEigenstress lam μ E j k *
      kelvinPartial (fun q => kelvinDisplacement μ ν (Pi.single j 1) q i) k z
  apply contDiffOn_pi.mpr
  intro i
  have hW : ContDiffOn ℝ ∞ (W i) ({0}ᶜ : Set Cartesian) := by
    unfold W
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul (eshelby_kelvin_partial_contDiffOn isClosed_singleton.isOpen_compl
        (eshelby_kelvin_kernel_smooth μ ν _ i) k)
  have hV := (eshelby_compact_volume_smooth_off_source K (isCompact_eshelby_ellipsoid_region a ha) (W i) hW).neg
  refine (hV.mono ?_).congr ?_
  · intro x hx
    change (toLp 2 x : Position) ∉ K
    intro h
    change eshelbyConfocalLevel a x 0 ≤ 1 at h
    exact hx.not_ge h
  · intro x hx
    simp only [eshelbyEllipsoidKelvinVolumeDisplacement, eshelbyScalarVolumeIntegral, W, K, ofLp_sub]

end Coelestis.Elasticity
