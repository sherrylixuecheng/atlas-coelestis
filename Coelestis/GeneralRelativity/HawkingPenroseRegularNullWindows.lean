import Coelestis.GeneralRelativity.HawkingPenroseIntrinsicScreen
import Coelestis.GeneralRelativity.HawkingPenroseTransverse

/-!
# GR-14 · Closed-piece focusing witnesses on actual Lorentzian windows

Zero extension preserves the regularity of the explicit trapezoid-plus-bump
screen witness, admitting the two endpoints as additional breaks. On a
geodesic defined on all of `ℝ`, translate one parallel frame and its actual
tidal matrix to each window. The resulting witness has negative screen
index and meets the closed-piece regularity required for the fixed-endpoint
proper-time variation.

The global geodesic and parallel frame are inputs. Continuity, symmetry,
trace convergence and nonzero curvature somewhere are stated for the
actual tidal coefficients. The theorem establishes the strict-deficit
premise of compact-window extraction for such a candidate. Construction
of a compact family of candidates and of finite-window maximizers remains
an independent geometric step.

Written by GPT-6.2 Sol medium, using the GR-45 focusing estimate by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Matrix
open scoped Manifold ContDiff ENNReal Interval Topology

namespace Coelestis.GeneralRelativity

private theorem closed_pieces_extend_zero {a a₀ c₀ c : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f a₀ c₀)
    (ha : f a₀ = 0) (hc : f c₀ = 0) :
    IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => if t ∈ Ioo a₀ c₀ then f t else 0) a c := by
  have hLeft : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => if t ∈ Ioo a₀ c₀ then f t else 0) a a₀ :=
    (isPiecewiseContMDiffOn_const (0 : ℝ)).congr fun t ht => by
      rw [if_neg fun h => (not_lt_of_ge ht.2) h.1]
  have hMiddle : IsPiecewiseContMDiffOn 𝓘(ℝ) 1
      (fun t => if t ∈ Ioo a₀ c₀ then f t else 0) a₀ c₀ :=
    hf.congr fun t ht => by
      rcases ht.1.eq_or_lt with he | hlt
      · subst t
        simp [ha]
      rcases ht.2.eq_or_lt with he | hrt
      · subst t
        simp [hc]
      · rw [if_pos (show t ∈ Ioo a₀ c₀ from ⟨hlt, hrt⟩)]
  have hRight : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => if t ∈ Ioo a₀ c₀ then f t else 0) c₀ c :=
    (isPiecewiseContMDiffOn_const (0 : ℝ)).congr fun t ht => by
      rw [if_neg fun h => (not_lt_of_ge ht.1) h.2]
  exact (hLeft.union hMiddle).union hRight

/-- Every sufficiently long window carries a negative-index variation with
scalar components `C¹` on the closed pieces. -/
theorem vec_indexForm_neg_of_generic_long_closed_pieces
    {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hK : Continuous K) (hSymm : ∀ t, (K t)ᵀ = K t)
    (hConvergence : ∀ t, 0 ≤ trace (K t)) (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a₀ c₀, a₀ < c₀ ∧ ∀ a c, a ≤ a₀ → c₀ ≤ c → ∃ η η' : ℝ → Fin d → ℝ,
      VecAdmissibleVariation a c η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η t i) a c) ∧
      vecIndexForm K a c η η' < 0 := by
  classical
  obtain ⟨a₀, c₀, hOrder, η, η', hAdmissible, hClosedPieces, hNegative⟩ :=
    vec_indexForm_neg_of_generic_closed_pieces hK hSymm hConvergence hGeneric
  refine ⟨a₀, c₀, hOrder, fun a c ha hc => ?_⟩
  obtain ⟨hExtended, hIndex⟩ := vecIndexForm_extend (K := K) ha hc hOrder hAdmissible
  refine ⟨_, _, hExtended, fun i => ?_, hIndex ▸ hNegative⟩
  have hRegular := closed_pieces_extend_zero (a := a) (c := c) (hClosedPieces i)
    (hAdmissible i).2.1 (hAdmissible i).2.2.1
  convert hRegular using 1
  funext t
  split_ifs <;> rfl

private theorem jacobi_admissible_shift_to_zero {a c : ℝ} {f f' : ℝ → ℝ}
    (h : JacobiAdmissibleVariation a c f f') :
    JacobiAdmissibleVariation 0 (c - a) (fun t => f (t + a)) (fun t => f' (t + a)) := by
  classical
  obtain ⟨hContin, hStart, hEnd, ⟨B, hDerivative⟩, bound, hBound⟩ := h
  have hEndTime : c - a + a = c := by ring
  have hMap : MapsTo (fun t : ℝ => t + a) (Icc 0 (c - a)) (Icc a c) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hContin.comp ((continuous_id.add continuous_const).continuousOn) hMap,
    by simpa only [zero_add] using hStart, by simpa only [hEndTime] using hEnd,
    ⟨B.image (fun t => t - a), fun t ht hBreak => ?_⟩,
    bound, fun t ht => hBound _ (hMap ht)⟩
  have hOldInterior : t + a ∈ Ioo a c := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hOldBreak : t + a ∉ B := fun hMem => hBreak
    (Finset.mem_image.mpr ⟨t + a, hMem, by ring⟩)
  obtain ⟨hDiff, hCont⟩ := hDerivative (t + a) hOldInterior hOldBreak
  have hShift : HasDerivAt (fun r : ℝ ↦ r + a) 1 t := (hasDerivAt_id t).add_const a
  have hShiftCont : ContinuousAt (fun r : ℝ ↦ r + a) t := hShift.continuousAt
  refine ⟨?_, ContinuousAt.comp' (f := fun r : ℝ ↦ r + a) hCont hShiftCont⟩
  simpa only [Function.comp_def, one_smul] using hDiff.scomp t hShift

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {d : ℕ}

variable (γ : ℝ → M) (Y : Fin d → ∀ t, TangentSpace I (γ t))

local notation "tidal" => (fun t : ℝ ↦ (fun i j ↦
  -pseudoInner ℝ (cov.tidalMap (γ t) (TotalSpace.snd (velocity I γ t)) (Y j t)) (Y i t) :
  Matrix (Fin d) (Fin d) ℝ))

/-- A single global parallel frame gives the intrinsic time-separation
obstruction on all sufficiently long windows of the geodesic. -/
theorem hawking_penrose_eventually_length_lt_timeSeparation_of_parallel_screen
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : cov.IsGeodesicOn γ univ) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ univ (Y i))
    (hGram : ∀ t i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    (hScreen : ∀ t i, pseudoInner ℝ (Y i t) (velocity I γ t).2 = 0)
    (hK : Continuous tidal) (hSymm : ∀ t, (tidal t)ᵀ = tidal t)
    (hConvergence : ∀ t, 0 ≤ trace (tidal t)) (hGeneric : ∃ t₀, tidal t₀ ≠ 0)
    (lo hi : ℕ → ℝ) (hLo : Tendsto lo atTop atBot) (hHi : Tendsto hi atTop atTop) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ γ (lo j + t)) 0 (hi j - lo j)) <
        o.timeSeparation (γ (lo j)) (γ (hi j)) := by
  obtain ⟨a₀, c₀, hac₀, hLong⟩ :=
    vec_indexForm_neg_of_generic_long_closed_pieces hK hSymm hConvergence hGeneric
  filter_upwards [hLo.eventually (eventually_le_atBot a₀),
    hHi.eventually (eventually_ge_atTop c₀)] with j hjLo hjHi
  have hOrder : lo j < hi j := hjLo.trans_lt (hac₀.trans_le hjHi)
  obtain ⟨η, η', hAdmissible, hRegular, hNegative⟩ := hLong (lo j) (hi j) hjLo hjHi
  let L := hi j - lo j
  let φ (t : ℝ) := t + lo j
  let δ := γ ∘ φ
  let Z (i : Fin d) (t : ℝ) : TangentSpace I (δ t) := Y i (φ t)
  let ζ (t : ℝ) := η (φ t)
  let ζ' (t : ℝ) := η' (φ t)
  have hL : 0 < L := sub_pos.mpr hOrder
  have hEndTime : L + lo j = hi j := by dsimp [L]; ring
  have hGeoUniv : cov.IsGeodesicOn δ univ := by
    simpa only [δ, φ, Function.comp_def, preimage_univ] using hg.comp_add (lo j)
  have hGeo : cov.IsGeodesicOn δ (Icc 0 L) :=
    hGeoUniv.mono (subset_univ _) (uniqueDiffOn_Icc hL)
  have hVelocity (t : ℝ) (ht : t ∈ Icc 0 L) :
      (velocityWithin I δ (Icc 0 L) t).2 = (velocity I γ (φ t)).2 := by
    have hγDiff := (hg.mdifferentiableWithinAt (mem_univ (φ t))).mdifferentiableAt
      (univ_mem : (univ : Set ℝ) ∈ 𝓝 (φ t))
    have hShift : HasDerivAt φ 1 t := (hasDerivAt_id t).add_const (lo j)
    have hDt : mfderiv 𝓘(ℝ) 𝓘(ℝ) φ t (1 : ℝ) = 1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ φ t 1 = 1
      rw [fderiv_apply_one_eq_deriv, hShift.deriv]
    have hAffine : velocityWithin I δ univ t = ⟨γ (φ t), (velocity I γ (φ t)).2⟩ := by
      rw [velocityWithin_univ]
      change (⟨γ (φ t), mfderiv 𝓘(ℝ) I (γ ∘ φ) t (1 : ℝ)⟩ : TangentBundle I M) = _
      rw [mfderiv_comp t hγDiff hShift.hasFDerivAt.hasMFDerivAt.mdifferentiableAt]
      exact congrArg (fun v : ℝ ↦
        (⟨γ (φ t), mfderiv 𝓘(ℝ) I γ (φ t) v⟩ : TangentBundle I M)) hDt
    exact TotalSpace.mk_inj.mp ((velocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hL t ht)
      (hGeoUniv.mdifferentiableWithinAt (mem_univ t))).trans hAffine)
  have hParameter : Differentiable ℝ φ := by unfold φ; fun_prop
  have hParallelShift : ∀ i, cov.IsParallelOn δ (Icc 0 L) (Z i) := fun i =>
    (hParallel i).comp_right (φ := φ) hParameter.differentiableOn (fun _ _ ↦ mem_univ _)
  have hAdmissibleShift : VecAdmissibleVariation 0 L ζ ζ' := fun i =>
    jacobi_admissible_shift_to_zero (hAdmissible i)
  have hRegularShift (i : Fin d) : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => ζ t i) 0 L := by
    have hInput : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η t i)
        (1 * 0 + lo j) (1 * L + lo j) := by
      simpa only [mul_zero, zero_add, one_mul, hEndTime] using hRegular i
    simpa only [ζ, φ, one_mul] using hInput.comp_mul_add (zero_lt_one : (0 : ℝ) < 1)
  have hTidalShift (t : ℝ) (ht : t ∈ Icc 0 L) :
      hawkingPenroseScreenTidal cov δ 0 L Z t = tidal (φ t) := by
    ext i k
    simp only [hawkingPenroseScreenTidal, hVelocity t ht, Z, δ, Function.comp_apply]
  have hIndexShift : vecIndexForm (hawkingPenroseScreenTidal cov δ 0 L Z) 0 L ζ ζ' =
      vecIndexForm tidal (lo j) (hi j) η η' := by
    calc
      _ = vecIndexForm (fun t => tidal (φ t)) 0 L ζ ζ' := by
        unfold vecIndexForm
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hL.le]
        intro t ht
        change (ζ' t ⬝ᵥ ζ' t - (hawkingPenroseScreenTidal cov δ 0 L Z t *ᵥ ζ t) ⬝ᵥ ζ t) =
          (ζ' t ⬝ᵥ ζ' t - (tidal (φ t) *ᵥ ζ t) ⬝ᵥ ζ t)
        rw [hTidalShift t ht]
      _ = _ := by
        let density (t : ℝ) := η' t ⬝ᵥ η' t - (tidal t *ᵥ η t) ⬝ᵥ η t
        change (∫ t in (0 : ℝ)..L, density (t + lo j)) =
          ∫ t in lo j..hi j, density t
        rw [intervalIntegral.integral_comp_add_right, zero_add, hEndTime]
  have hInitial : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hFutureShift : (velocityWithin I δ (Icc 0 L) 0).2 ∈ o.coneStructure.cone (δ 0) := by
    rw [hVelocity 0 hInitial]
    exact hFuture (φ 0)
  have hScreenShift (i : Fin d) :
      pseudoInner ℝ (Z i 0) (velocityWithin I δ (Icc 0 L) 0).2 = 0 := by
    rw [hVelocity 0 hInitial]
    exact hScreen (φ 0) i
  have hStrict := hawking_penrose_length_lt_timeSeparation_of_parallel_screen hL hcov
    (fun t _ => hint (φ t)) hGeo hFutureShift Z hParallelShift (hGram (φ 0)) hScreenShift
    hAdmissibleShift hRegularShift (hIndexShift ▸ hNegative)
  have hAligned : ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ γ (t + lo j)) 0 L) <
      o.timeSeparation (γ (lo j)) (γ (hi j)) := by
    simpa only [δ, φ, Function.comp_apply, zero_add, hEndTime] using hStrict
  simpa only [L, add_comm] using hAligned

end Lorentzian

end Coelestis.GeneralRelativity
