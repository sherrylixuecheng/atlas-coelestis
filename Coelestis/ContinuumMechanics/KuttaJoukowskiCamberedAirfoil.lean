import Coelestis.ContinuumMechanics.KuttaJoukowskiSharpAirfoil
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# FL-12 · Physical inverse and exact lift coefficient for a cambered Joukowski airfoil

The closed cylinder exterior is separated from the map pole. The Joukowski map grows
at infinity on that exterior and is a proper embedding. Its inverse on the physical
image is continuous, and on the open exterior image it is analytic. This permits the
sharp-airfoil velocity limit and the circulation selection to be stated on the actual
physical plane, including the approach to the tip.

For scale a > 0, thickness ε > 0, and any camber δ, the cylinder center is
c = −a ε + i a δ. The reference chord is the displacement between the mapped points
a and 2c−a, which are diametrically opposite in the cylinder plane. It is an endpoint
chord between these two mapped surface points. Bernoulli pressure
on the actual mapped contour supplies the lift in the free-stream frame. Dividing by
half the density times the squared speed and the endpoint chord gives the full
finite-thickness and finite-camber formula of Stoodfast. No small-angle expansion
or small-camber hypothesis is used.

Catalogue id: FL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Asymptotics Bornology Topology
open scoped ComplexConjugate

namespace Coelestis.ContinuumMechanics

/-- The actual mapped closed cylinder exterior in the physical plane. -/
def camberedAirfoilClosedImage (a : ℝ) (c : ℂ) : Set ℂ :=
  sharpAirfoilMap a '' sharpAirfoilClosedExterior a c

/-- The actual mapped open cylinder exterior in the physical plane. -/
def camberedAirfoilExterior (a : ℝ) (c : ℂ) : Set ℂ :=
  sharpAirfoilMap a '' sharpAirfoilExterior a c

/-- The inverse on the mapped closed exterior, where the preimage is unique. -/
def camberedAirfoilInverse (a : ℝ) (c : ℂ) (w : ℂ) : ℂ :=
  Function.invFunOn (sharpAirfoilMap a) (sharpAirfoilClosedExterior a c) w

/-- The physical conjugate velocity for a trial circulation on the open mapped exterior. -/
def camberedAirfoilTrialVelocity (a : ℝ) (c Q : ℂ) (Γ : ℝ) (w : ℂ) : ℂ :=
  sharpAirfoilQuotientVelocity a c Q Γ (camberedAirfoilInverse a c w)

/-- The displaced preimage circle with positive thickness and signed camber. -/
def camberedAirfoilCenter (a ε δ : ℝ) : ℂ := ((-a * ε : ℝ) : ℂ) + (a * δ : ℝ) * I

/-- The selected pressure lift in the free-stream frame. -/
def camberedAirfoilLift (a ε δ U α ρ pInf : ℝ) : ℝ :=
  let Q := sharpAirfoilIncidence U α
  (sharpAirfoilForce a (camberedAirfoilCenter a ε δ) Q ρ pInf * Q).im / U

/-- The lift coefficient based on the endpoint chord. -/
def camberedAirfoilLiftCoefficient (a ε δ U α ρ pInf : ℝ) : ℝ :=
  camberedAirfoilLift a ε δ U α ρ pInf /
    (ρ / 2 * U ^ 2 * sharpAirfoilChord a (camberedAirfoilCenter a ε δ))

private theorem cambered_closed_exterior (a : ℝ) (c : ℂ) :
    IsClosed (sharpAirfoilClosedExterior a c) :=
  isClosed_le continuous_const (continuous_id.sub continuous_const).norm

private theorem cambered_open_exterior (a : ℝ) (c : ℂ) :
    IsOpen (sharpAirfoilExterior a c) :=
  isOpen_lt continuous_const (continuous_id.sub continuous_const).norm

private theorem cambered_open_le_closed (a : ℝ) (c : ℂ) :
    sharpAirfoilExterior a c ⊆ sharpAirfoilClosedExterior a c := fun _ hz =>
    le_of_lt (show sharpAirfoilRadius a c < ‖_ - c‖ from hz)

private theorem cambered_radius_gt_center (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    ‖c‖ < sharpAirfoilRadius a c := by
  unfold sharpAirfoilRadius
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sq_nonneg a, mul_neg_of_pos_of_neg ha hc]

private theorem cambered_map_norm_growth (a : ℝ) (c z : ℂ) (ha : 0 < a) (hc : c.re < 0)
    (hz : z ∈ sharpAirfoilClosedExterior a c) :
    ‖z‖ ≤ ‖sharpAirfoilMap a z‖ + a ^ 2 / (sharpAirfoilRadius a c - ‖c‖) := by
  let m := sharpAirfoilRadius a c - ‖c‖
  have hm : 0 < m := sub_pos.mpr (cambered_radius_gt_center a c ha hc)
  have hTri : ‖z - c‖ ≤ ‖z‖ + ‖c‖ := norm_sub_le z c
  have hLow : m ≤ ‖z‖ := by
    have hR : sharpAirfoilRadius a c ≤ ‖z - c‖ := hz
    dsimp [m]
    linarith
  calc
    ‖z‖ = ‖sharpAirfoilMap a z - (a : ℂ) ^ 2 / z‖ := by simp [sharpAirfoilMap]
    _ ≤ ‖sharpAirfoilMap a z‖ + ‖(a : ℂ) ^ 2 / z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hm hLow) _

/-- Actual closed-exterior properness, homeomorphism onto the physical image, and
continuous inverse given by the selected preimage function. -/
theorem cambered_airfoil_closed_inverse (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    IsProperMap (fun z : sharpAirfoilClosedExterior a c => sharpAirfoilMap a z) ∧
    ContinuousOn (camberedAirfoilInverse a c) (camberedAirfoilClosedImage a c) ∧
    Set.LeftInvOn (camberedAirfoilInverse a c) (sharpAirfoilMap a)
      (sharpAirfoilClosedExterior a c) ∧
    Set.RightInvOn (camberedAirfoilInverse a c) (sharpAirfoilMap a)
      (camberedAirfoilClosedImage a c) ∧
    (∃ h : sharpAirfoilClosedExterior a c ≃ₜ camberedAirfoilClosedImage a c,
      ∀ z, (h z : ℂ) = sharpAirfoilMap a z) := by
  let D := sharpAirfoilClosedExterior a c
  let J := sharpAirfoilMap a
  let f : D → ℂ := fun z => J z
  let inv := camberedAirfoilInverse a c
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hJc : ContinuousOn J D := fun z hz =>
    (hGeom.2.2.2.2.2.1 z hz).1.continuousAt.continuousWithinAt
  have hF : Continuous f := continuousOn_iff_continuous_domRestrict.mp hJc
  have hI : Function.Injective f := fun z w h =>
    Subtype.ext (hGeom.2.2.2.2.1 z.property w.property h)
  have hLeft : Set.LeftInvOn inv J D := hGeom.2.2.2.2.1.leftInvOn_invFunOn
  have hRight : Set.RightInvOn inv J (camberedAirfoilClosedImage a c) := by
    rintro _ ⟨z, hz, rfl⟩
    exact congrArg J (hLeft hz)
  have hProper : IsProperMap f := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hF, ?_⟩
    intro K hK
    obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    apply (isCompact_closedBall (0 : ℂ) (L + a ^ 2 / (sharpAirfoilRadius a c - ‖c‖))).of_isClosed_subset
    · exact (cambered_closed_exterior a c).isClosedEmbedding_subtypeVal.isClosedMap _
        (hK.isClosed.preimage hF)
    · rintro z ⟨u, hu, rfl⟩
      have hfK : f u ∈ K := hu
      have hFBound : ‖f u‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hL hfK
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (cambered_map_norm_growth a c u ha hc u.property).trans
        (add_le_add_left hFBound _)
  have hEmbed : Topology.IsClosedEmbedding f :=
    .of_continuous_injective_isClosedMap hF hI hProper.isClosedMap
  have hRange : range f = camberedAirfoilClosedImage a c := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let H : D ≃ₜ camberedAirfoilClosedImage a c :=
    hEmbed.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
  have hH (z : D) : (H z : ℂ) = J z := rfl
  refine ⟨hProper, ?_, hLeft, hRight, ⟨H, hH⟩⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hInverse (w : camberedAirfoilClosedImage a c) : inv w = (H.symm w : ℂ) := by
    have hW := congrArg Subtype.val (H.apply_symm_apply w)
    change J (H.symm w : ℂ) = (w : ℂ) at hW
    exact hW ▸ hLeft (H.symm w).property
  have hContinuous : Continuous (fun w : camberedAirfoilClosedImage a c => (H.symm w : ℂ)) :=
    continuous_subtypeVal.comp H.symm.continuous
  exact hContinuous.congr fun w => (hInverse w).symm

private theorem cambered_map_analytic (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (sharpAirfoilMap a) z := by
  have hId : AnalyticAt ℂ (fun x : ℂ => x) z := analyticAt_id
  have hConst : AnalyticAt ℂ (fun _ : ℂ => (a : ℂ) ^ 2) z := analyticAt_const
  exact hId.add (hConst.div hId hz)

/-- The actual open mapped exterior is open and there the inverse is complex analytic. -/
theorem cambered_airfoil_analytic_inverse (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    IsOpen (camberedAirfoilExterior a c) ∧
    AnalyticOnNhd ℂ (camberedAirfoilInverse a c) (camberedAirfoilExterior a c) := by
  let E := sharpAirfoilExterior a c
  let J := sharpAirfoilMap a
  let inv := camberedAirfoilInverse a c
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hLeft := (cambered_airfoil_closed_inverse a c ha hc).2.2.1
  have hLocal (z : ℂ) (hz : z ∈ E) :
      AnalyticAt ℂ J z ∧ deriv J z ≠ 0 := by
    have hClosed := cambered_open_le_closed a c hz
    have hz0 : z ≠ 0 := fun h => hGeom.2.2.2.1 (h ▸ hClosed)
    have hDeriv := hGeom.2.2.2.2.2.1 z hClosed
    refine ⟨cambered_map_analytic a hz0, ?_⟩
    rw [hDeriv.1.deriv]
    intro h
    have he := hDeriv.2.1 h
    subst z
    exact (lt_irrefl _) (show sharpAirfoilRadius a c < ‖(a : ℂ) - c‖ from hz)
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hAna, hD⟩ := hLocal z hz
    have hMap : Filter.map J (𝓝 z) = 𝓝 (J z) := hAna.hasStrictDerivAt.map_nhds_eq hD
    change J '' E ∈ 𝓝 (J z)
    rw [← hMap]
    have hE : ∀ᶠ u in 𝓝 z, u ∈ E := (cambered_open_exterior a c).mem_nhds hz
    exact Filter.mem_map.2 (hE.mono fun u hu => mem_image_of_mem _ hu)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hAna, hD⟩ := hLocal z hz
    apply (analyticAt_comp_iff_of_deriv_ne_zero hAna hD).mp
    have hId : AnalyticAt ℂ (id : ℂ → ℂ) z := analyticAt_id
    apply hId.congr
    filter_upwards [(cambered_open_exterior a c).mem_nhds hz] with u hu
    exact (hLeft (cambered_open_le_closed a c hu)).symm

private theorem cambered_map_tip (a : ℝ) (ha : 0 < a) :
    sharpAirfoilMap a a = 2 * (a : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold sharpAirfoilMap
  field_simp
  <;> ring

private theorem cambered_regular_continuous (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    ContinuousOn (sharpAirfoilRegularVelocity a c Q) (sharpAirfoilClosedExterior a c) := by
  let D := sharpAirfoilClosedExterior a c
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hSub : ContinuousOn (fun z : ℂ => z - c) D := (continuous_id.sub continuous_const).continuousOn
  have hAdd : ContinuousOn (fun z : ℂ => z + a) D := (continuous_id.add continuous_const).continuousOn
  have hX : ContinuousOn (fun z : ℂ => z) D := continuous_id.continuousOn
  have hLinear : ContinuousOn (fun z : ℂ => Q * (z - c) + conj (Q * ((a : ℂ) - c))) D :=
    (continuousOn_const.mul hSub).add continuousOn_const
  have hDen (z : ℂ) (hz : z ∈ D) : (z - c) ^ 2 * (z + a) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ?_)) ?_
    · intro h
      subst z
      have h0 : sharpAirfoilRadius a c ≤ ‖c - c‖ := hz
      rw [sub_self, norm_zero] at h0
      exact (not_le_of_gt hGeom.1) h0
    · intro h
      exact hGeom.2.2.1 (eq_neg_of_add_eq_zero_left h ▸ hz)
  exact (((hX.pow 2).mul hLinear).div ((hSub.pow 2).mul hAdd) hDen)

private theorem cambered_velocity_continuous (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    ContinuousOn (sharpAirfoilVelocity a c Q) (camberedAirfoilClosedImage a c) := by
  apply (cambered_regular_continuous a c Q ha hc).comp
    (cambered_airfoil_closed_inverse a c ha hc).2.1
  rintro _ ⟨z, hz, rfl⟩
  exact Function.invFunOn_apply_mem hz

private theorem cambered_inverse_tip (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    camberedAirfoilInverse a c (2 * (a : ℂ)) = a := by
  rw [← cambered_map_tip a ha]
  exact (cambered_airfoil_closed_inverse a c ha hc).2.2.1
    (sharp_airfoil_geometry a c ha hc).2.1

/-- Local boundedness of the physical-plane trial velocity selects the same circulation.
The selected physical velocity has a finite tip limit and extends continuously to the
closed mapped exterior. -/
theorem cambered_airfoil_physical_kutta (a : ℝ) (c Q : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (∀ Γ : ℝ, ((camberedAirfoilTrialVelocity a c Q Γ) =O[
        𝓝[camberedAirfoilExterior a c] (2 * (a : ℂ))] fun _ => (1 : ℂ)) ↔
      Γ = sharpAirfoilKuttaCirculation a c Q) ∧
    (∀ w ∈ camberedAirfoilExterior a c,
      camberedAirfoilTrialVelocity a c Q (sharpAirfoilKuttaCirculation a c Q) w =
        sharpAirfoilVelocity a c Q w) ∧
    ContinuousOn (sharpAirfoilVelocity a c Q) (camberedAirfoilClosedImage a c) ∧
    Tendsto (sharpAirfoilVelocity a c Q)
      (𝓝[camberedAirfoilExterior a c] (2 * (a : ℂ)))
      (𝓝 (((a * (Q * ((a : ℂ) - c)).re : ℝ) : ℂ) / ((a : ℂ) - c) ^ 2)) := by
  let E := sharpAirfoilExterior a c
  let D := sharpAirfoilClosedExterior a c
  let J := sharpAirfoilMap a
  let inv := camberedAirfoilInverse a c
  let GE := camberedAirfoilExterior a c
  let GD := camberedAirfoilClosedImage a c
  let G := sharpAirfoilKuttaCirculation a c Q
  let wtip := 2 * (a : ℂ)
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hBase := sharp_airfoil_kutta_selection a c Q ha hc
  have hLeft := (cambered_airfoil_closed_inverse a c ha hc).2.2.1
  have hTip : J a = wtip := cambered_map_tip a ha
  have hTipMem : wtip ∈ GD := ⟨a, hGeom.2.1, hTip⟩
  have hIncl : GE ⊆ GD := image_mono (cambered_open_le_closed a c)
  have hPreInv (w : ℂ) (hw : w ∈ GE) : inv w ∈ E := by
    obtain ⟨z, hz, rfl⟩ := hw
    have h := hLeft (cambered_open_le_closed a c hz)
    change inv (J z) = z at h
    rwa [h]
  have hPush : Tendsto J (𝓝[E] (a : ℂ)) (𝓝[GE] wtip) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hTip]
      exact ((hGeom.2.2.2.2.2.1 a hGeom.2.1).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem J hz
  have hPull : Tendsto inv (𝓝[GE] wtip) (𝓝[E] (a : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := ((cambered_airfoil_closed_inverse a c ha hc).2.1 wtip hTipMem).mono hIncl
      simpa only [inv, wtip, cambered_inverse_tip a c ha hc] using h.tendsto
    · exact eventually_nhdsWithin_of_forall hPreInv
  have hSelected (w : ℂ) (hw : w ∈ GE) :
      camberedAirfoilTrialVelocity a c Q G w = sharpAirfoilVelocity a c Q w :=
    hBase.2.1 (inv w) (hPreInv w hw)
  refine ⟨?_, hSelected, cambered_velocity_continuous a c Q ha hc, ?_⟩
  · intro Γ
    constructor
    · intro h
      apply (hBase.1 Γ).1
      refine (h.comp_tendsto hPush).congr' ?_ Filter.EventuallyEq.rfl
      apply eventually_nhdsWithin_of_forall
      intro z hz
      change sharpAirfoilQuotientVelocity a c Q Γ (inv (J z)) =
        sharpAirfoilQuotientVelocity a c Q Γ z
      exact congrArg (sharpAirfoilQuotientVelocity a c Q Γ) (hLeft (cambered_open_le_closed a c hz))
    · intro h
      exact ((hBase.1 Γ).2 h).comp_tendsto hPull
  · refine (hBase.2.2.comp hPull).congr' ?_
    exact eventually_nhdsWithin_of_forall hSelected

/-- Both reference endpoints lie on the actual cylinder, and the physical chord has
the exact norm of their mapped difference and the equivalent factorized length. -/
theorem cambered_airfoil_mapped_chord (a : ℝ) (c : ℂ) (ha : 0 < a) (hc : c.re < 0) :
    (a : ℂ) ∈ Metric.sphere c (sharpAirfoilRadius a c) ∧
    2 * c - (a : ℂ) ∈ Metric.sphere c (sharpAirfoilRadius a c) ∧
    0 < sharpAirfoilChord a c ∧
    sharpAirfoilChord a c = 4 * ‖(a : ℂ) - c‖ ^ 2 / ‖2 * c - (a : ℂ)‖ := by
  let z := 2 * c - (a : ℂ)
  let A := (a : ℂ) - c
  have hGeom := sharp_airfoil_geometry a c ha hc
  have hzA : z - c = -A := by dsimp [z, A]; ring
  have hz : z ∈ Metric.sphere c (sharpAirfoilRadius a c) := by
    rw [Metric.mem_sphere, dist_eq_norm, hzA, norm_neg]
    rfl
  have hzClosed : z ∈ sharpAirfoilClosedExterior a c := by
    change sharpAirfoilRadius a c ≤ ‖z - c‖
    rw [hzA, norm_neg]
    exact le_rfl
  have hz0 : z ≠ 0 := fun h => hGeom.2.2.2.1 (h ▸ hzClosed)
  have hDiff : sharpAirfoilMap a a - sharpAirfoilMap a z = -((z - a) ^ 2 / z) := by
    rw [cambered_map_tip a ha, sharpAirfoilMap]
    field_simp
    <;> ring
  have hLen : sharpAirfoilChord a c = 4 * ‖A‖ ^ 2 / ‖z‖ := by
    change ‖sharpAirfoilMap a a - sharpAirfoilMap a z‖ = _
    rw [hDiff, norm_neg, norm_div, norm_pow, show z - (a : ℂ) = -2 * A by dsimp [z, A]; ring,
      norm_mul, norm_neg]
    norm_num [mul_pow]
  refine ⟨by rw [Metric.mem_sphere, dist_eq_norm]; rfl, hz, ?_, hLen⟩
  rw [hLen]
  exact div_pos (mul_pos (by norm_num) (pow_pos hGeom.1 _)) (norm_pos_iff.mpr hz0)

private def camberedChordFactor (ε δ : ℝ) : ℝ :=
  Real.sqrt ((2 + (1 + 2 * ε) * (1 + 1 / ((1 + 2 * ε) ^ 2 + 4 * δ ^ 2))) ^ 2 +
    4 * δ ^ 2 * (1 - 1 / ((1 + 2 * ε) ^ 2 + 4 * δ ^ 2)) ^ 2)

private theorem cambered_chord_factor (a ε δ : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    sharpAirfoilChord a (camberedAirfoilCenter a ε δ) = a * camberedChordFactor ε δ := by
  let k := 1 + 2 * ε
  let Z : ℂ := -(k : ℂ) + (2 * δ : ℝ) * I
  let q := (1 + 2 * ε) ^ 2 + 4 * δ ^ 2
  have hZre : Z.re = -k := by simp [Z, Complex.mul_re]
  have hZim : Z.im = 2 * δ := by simp [Z, Complex.mul_im]
  have hk : 0 < k := by dsimp [k]; positivity
  have hZ : Z ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hZre
    linarith
  have hNormSq : Complex.normSq Z = q := by
    rw [Complex.normSq_apply, hZre, hZim]
    dsimp [k, q]
    ring
  have hPoint : 2 * camberedAirfoilCenter a ε δ - (a : ℂ) = (a : ℂ) * Z := by
    dsimp [camberedAirfoilCenter, Z, k]
    push_cast
    ring
  have hDiff : sharpAirfoilMap a a - sharpAirfoilMap a ((a : ℂ) * Z) =
      (a : ℂ) * (2 - Z - Z⁻¹) := by
    rw [cambered_map_tip a ha, sharpAirfoilMap]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne', hZ]
    <;> ring
  have hInvRe : (Z⁻¹).re = -k / q := by
    rw [Complex.inv_re, hZre, hNormSq]
  have hInvIm : (Z⁻¹).im = -(2 * δ) / q := by
    rw [Complex.inv_im, hZim, hNormSq]
  rw [sharpAirfoilChord, hPoint, hDiff, norm_mul, Complex.norm_of_nonneg ha.le]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
    hZre, hZim, hInvRe, hInvIm, camberedChordFactor]
  congr 1
  dsimp [k, q]
  ring

private theorem cambered_angle_resolve (p δ α : ℝ) (hp : 0 < p) :
    Real.sqrt (p ^ 2 + δ ^ 2) * Real.sin (α + Real.arctan (δ / p)) =
      p * Real.sin α + δ * Real.cos α := by
  have hS : 0 < Real.sqrt (p ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hArg : 1 + (δ / p) ^ 2 = (p ^ 2 + δ ^ 2) / p ^ 2 := by
    field_simp
    <;> ring
  rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan, hArg,
    Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  field_simp [hp.ne', hS.ne']
  <;> ring

private theorem cambered_kutta_gamma (a ε δ U α : ℝ) :
    sharpAirfoilKuttaCirculation a (camberedAirfoilCenter a ε δ) (sharpAirfoilIncidence U α) =
      -4 * Real.pi * a * U * ((1 + ε) * Real.sin α + δ * Real.cos α) := by
  have hr : (Complex.exp (-(α : ℂ) * I)).re = Real.cos α := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hi : (Complex.exp (-(α : ℂ) * I)).im = -Real.sin α := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hQr : (sharpAirfoilIncidence U α).re = U * Real.cos α := by
    simp only [sharpAirfoilIncidence, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hr]
  have hQi : (sharpAirfoilIncidence U α).im = -U * Real.sin α := by
    simp only [sharpAirfoilIncidence, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, zero_mul, hi]
    ring
  simp only [sharpAirfoilKuttaCirculation, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, hQr, hQi, camberedAirfoilCenter, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- The true pressure force gives the full finite-thickness and camber lift coefficient
for the endpoint chord, with the sign fixed by the stated incidence convention. -/
theorem cambered_airfoil_lift_coeff (a ε δ U α ρ pInf : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (hU : 0 < U) (hρ : 0 < ρ) :
    let c := camberedAirfoilCenter a ε δ
    let Q := sharpAirfoilIncidence U α
    (sharpAirfoilForce a c Q ρ pInf * Q).re = 0 ∧
    camberedAirfoilLift a ε δ U α ρ pInf =
      4 * Real.pi * ρ * U ^ 2 * a * ((1 + ε) * Real.sin α + δ * Real.cos α) ∧
    camberedAirfoilLiftCoefficient a ε δ U α ρ pInf =
      Stoodfast.Fields.Fluids.Airfoil.liftCoeff α ε δ := by
  let c := camberedAirfoilCenter a ε δ
  let Q := sharpAirfoilIncidence U α
  let F := sharpAirfoilForce a c Q ρ pInf
  have hc : c.re < 0 := by
    simpa [c, camberedAirfoilCenter, Complex.mul_re] using
      mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hε
  have hQ : ‖Q‖ = U := by
    dsimp only [Q]
    rw [sharpAirfoilIncidence, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hQ2 : conj Q * Q = (U : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hQ, Complex.ofReal_pow]
  have hRot : F * Q = -I * (ρ * sharpAirfoilKuttaCirculation a c Q * U ^ 2 : ℝ) := by
    dsimp only [F]
    rw [(sharp_airfoil_pressure_force a c Q ρ pInf ha hc).2]
    calc
      _ = -I * (ρ : ℂ) * sharpAirfoilKuttaCirculation a c Q * (conj Q * Q) := by ring
      _ = _ := by rw [hQ2]; push_cast; ring
  have hLift : camberedAirfoilLift a ε δ U α ρ pInf =
      4 * Real.pi * ρ * U ^ 2 * a * ((1 + ε) * Real.sin α + δ * Real.cos α) := by
    change (F * Q).im / U = _
    rw [hRot]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, neg_one_mul, c, Q,
      cambered_kutta_gamma]
    field_simp [hU.ne']
    <;> ring
  change (F * Q).re = 0 ∧ _ ∧ _
  refine ⟨by rw [hRot]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self],
    hLift, ?_⟩
  have hChord := cambered_chord_factor a ε δ ha hε
  have hN : 0 < camberedChordFactor ε δ := by
    have hPos := (cambered_airfoil_mapped_chord a c ha hc).2.2.1
    change 0 < sharpAirfoilChord a (camberedAirfoilCenter a ε δ) at hPos
    rw [hChord] at hPos
    exact pos_of_mul_pos_right hPos ha.le
  rw [camberedAirfoilLiftCoefficient, hLift, hChord]
  unfold Stoodfast.Fields.Fluids.Airfoil.liftCoeff
  change _ = 8 * Real.pi * Real.sqrt ((1 + ε) ^ 2 + δ ^ 2) *
    Real.sin (α + Real.arctan (δ / (1 + ε))) / camberedChordFactor ε δ
  have hNumerator : 8 * Real.pi * Real.sqrt ((1 + ε) ^ 2 + δ ^ 2) *
      Real.sin (α + Real.arctan (δ / (1 + ε))) =
      8 * Real.pi * ((1 + ε) * Real.sin α + δ * Real.cos α) := by
    rw [mul_assoc, cambered_angle_resolve (1 + ε) δ α (by positivity)]
  rw [hNumerator]
  field_simp [hU.ne', hρ.ne', ha.ne', hN.ne']
  <;> ring

end Coelestis.ContinuumMechanics
