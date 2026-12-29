import Coelestis.SoftMatter.TubeRangeErasure

/-!
# PS-11 · Bead centroid in a fixed-tube lattice with annealed end extension

The window contains `N` friction-carrying segments between `N+1` bead
coordinates. The occupied tube retains the bonds it overlaps after a
hop. At each advancing end, a newly exposed bond is independent of the
past and has the equilibrium Gaussian law. The biased rates are used
only to calibrate the unbiased clock. At zero force the sign of the hop
is independently fair. The bead centroid moves by the signed sum of all
occupied bonds and the fresh bond divided by the number of beads.

A hop changes a single end of the occupied tube and does not redraw the
whole tube on disengagement. The independent end-extension law also
applies on return to a previously vacated section. The lattice model
does not identify this annealed law with a quenched obstacle realization.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- The bead coordinates after rigid curvilinear translation by one site.
The new end-to-end segment has oriented coordinate component `fresh`. -/
def tubeHopBeads (right : Bool) (fresh : ℝ) (beads : List ℝ) : List ℝ :=
  if right then beads.tail ++ [beads.getLastD 0 + fresh]
  else (beads.headD 0 - fresh) :: beads.dropLast

/-- The centroid of the current list of bead coordinates. -/
noncomputable def tubeBeadCentroid (beads : List ℝ) : ℝ :=
  beads.sum / (beads.length : ℝ)

/-- Only the removed and inserted ends affect the centroid change. -/
theorem tube_bead_centroid_hop (right : Bool) (fresh : ℝ)
    (beads : List ℝ) (h : beads ≠ []) :
    tubeBeadCentroid (tubeHopBeads right fresh beads) - tubeBeadCentroid beads =
      (if right then 1 else -1) * (beads.getLastD 0 - beads.headD 0 + fresh) /
        (beads.length : ℝ) := by
  have hLength : 0 < beads.length := List.length_pos_of_ne_nil h
  have hHead : beads.headD 0 = beads.head h := by cases beads <;> simp_all
  have hLast : beads.getLastD 0 = beads.getLast h := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
    rfl
  have hTail : (beads.head h) + beads.tail.sum = beads.sum := by
    simpa only [List.sum_cons] using congrArg List.sum (List.cons_head_tail h)
  have hDrop : beads.dropLast.sum + beads.getLast h = beads.sum := by
    simpa only [List.sum_append, List.sum_singleton] using
      congrArg List.sum (List.dropLast_concat_getLast h)
  cases right
  · have hNewLength : (tubeHopBeads false fresh beads).length = beads.length := by
      simp [tubeHopBeads]
      omega
    unfold tubeBeadCentroid
    rw [hNewLength]
    simp only [tubeHopBeads, Bool.false_eq_true, ↓reduceIte, List.sum_cons, hHead, hLast]
    rw [← sub_div]
    congr 1
    linarith
  · have hNewLength : (tubeHopBeads true fresh beads).length = beads.length := by
      simp [tubeHopBeads]
      omega
    unfold tubeBeadCentroid
    rw [hNewLength]
    simp only [tubeHopBeads, ↓reduceIte, List.sum_append, List.sum_singleton, one_mul, hHead, hLast]
    rw [← sub_div]
    congr 1
    linarith

/-- The ordered labels of bonds in the occupied window after `k` hops.
Label `N + k` names the previously unused bond supplied for hop `k`. -/
def tubeWindowBonds (N : ℕ) (signs : ℕ → Bool) : ℕ → List ℕ
  | 0 => List.range N
  | k + 1 =>
    let labels := tubeWindowBonds N signs k
    if signs k then labels.tail ++ [N + k]
    else (N + k) :: labels.dropLast

/-- The signed displacement of the actual bead centroid at hop `k`.
The coordinate span between the two ends is the sum of the current bonds. -/
noncomputable def tubeAnnealedHop (N k : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : ℝ :=
  (if state.1 k then 1 else -1) *
    (((tubeWindowBonds N state.1 k).map state.2).sum + state.2 (N + k)) / ((N : ℝ) + 1)

/-- The product law of fair hop directions and independent Gaussian bond coordinates. -/
noncomputable def tubeAnnealedStateLaw (b : ℝ) : Measure ((ℕ → Bool) × (ℕ → ℝ)) :=
  tubeCoinPathMeasure.prod
    (tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3))))

/-- The actual coordinate displacement of the bead centroid after `n` hops. -/
noncomputable def tubeAnnealedDisplacement (N n : ℕ)
    (state : (ℕ → Bool) × (ℕ → ℝ)) : ℝ :=
  ∑ k ∈ Finset.range n, tubeAnnealedHop N k state

/-- The coordinate of the left end of the occupied tube. -/
noncomputable def tubeAnnealedAnchor (N : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let origin := tubeAnnealedAnchor N state k
    let bonds := (tubeWindowBonds N state.1 k).map state.2
    if state.1 k then origin + bonds.headD 0 else origin - state.2 (N + k)

/-- The actual `N+1` bead coordinates along the retained and newly
inserted tube segments. The first bead is at the current anchor. -/
noncomputable def tubeAnnealedBeads (N k : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : List ℝ :=
  ((tubeWindowBonds N state.1 k).map state.2).scanl (· + ·) (tubeAnnealedAnchor N state k)

private theorem tubeWindowBonds_spec (N : ℕ) (hN : 0 < N) (signs : ℕ → Bool) (k : ℕ) :
    (tubeWindowBonds N signs k).length = N ∧ (tubeWindowBonds N signs k).Nodup ∧
      ∀ i ∈ tubeWindowBonds N signs k, i < N + k := by
  induction k with
  | zero => simp [tubeWindowBonds, List.nodup_range]
  | succ k ih =>
    obtain ⟨hLength, hNodup, hBound⟩ := ih
    let l := tubeWindowBonds N signs k
    have hFreshTail : N + k ∉ l.tail := fun h =>
      (Nat.lt_irrefl _) (hBound _ (List.mem_of_mem_tail h))
    have hFreshDrop : N + k ∉ l.dropLast := fun h =>
      (Nat.lt_irrefl _) (hBound _ (List.mem_of_mem_dropLast h))
    cases hs : signs k with
    | false =>
      simp only [tubeWindowBonds, hs, Bool.false_eq_true, ↓reduceIte]
      change ((N + k) :: l.dropLast).length = N ∧
        ((N + k) :: l.dropLast).Nodup ∧ _
      refine ⟨?_, List.nodup_cons.mpr ⟨hFreshDrop, hNodup.sublist (List.dropLast_sublist l)⟩, ?_⟩
      · simp [l, hLength]; omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact (hBound i (List.mem_of_mem_dropLast hi)).trans (by omega)
    | true =>
      simp only [tubeWindowBonds, hs, ↓reduceIte]
      change (l.tail ++ [N + k]).length = N ∧ (l.tail ++ [N + k]).Nodup ∧ _
      refine ⟨?_, hNodup.tail.append (by simp) (List.disjoint_singleton.2 hFreshTail), ?_⟩
      · simp [l, hLength]; omega
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact (hBound i (List.mem_of_mem_tail hi)).trans (by omega)
        · rcases List.mem_singleton.mp hi with rfl
          omega

private theorem tubeFoldBondSum (bonds : List ℝ) (base : ℝ) :
    bonds.foldl (· + ·) base = base + bonds.sum := by
  induction bonds generalizing base with
  | nil => simp
  | cons g bonds ih => simp [ih, add_assoc]

private theorem tubeScanDropLast (bonds : List ℝ) (h : bonds ≠ []) (base : ℝ) :
    (bonds.scanl (· + ·) base).dropLast = bonds.dropLast.scanl (· + ·) base := by
  conv_lhs => rw [← List.dropLast_concat_getLast h]
  simp [List.scanl_append, List.scanl_cons]

private theorem tubeAnnealedBeads_succ (N k : ℕ) (hN : 0 < N)
    (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedBeads N (k + 1) state =
      tubeHopBeads (state.1 k) (state.2 (N + k)) (tubeAnnealedBeads N k state) := by
  let bonds := (tubeWindowBonds N state.1 k).map state.2
  let base := tubeAnnealedAnchor N state k
  let fresh := state.2 (N + k)
  have hLength : bonds.length = N := by simp [bonds, (tubeWindowBonds_spec N hN state.1 k).1]
  have hNonempty : bonds ≠ [] := by intro h; simp [h] at hLength; omega
  have hScanHead : (bonds.scanl (· + ·) base).headD 0 = base := by
    cases h : bonds <;> simp [List.scanl_cons]
  have hScanLast : (bonds.scanl (· + ·) base).getLastD 0 = bonds.foldl (· + ·) base := by
    rw [List.getLastD_eq_getLast?, List.getLast?_scanl]
    rfl
  cases hp : state.1 k with
  | false =>
    simp only [tubeAnnealedBeads, tubeWindowBonds, tubeAnnealedAnchor, tubeHopBeads, hp,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_dropLast]
    change (fresh :: bonds.dropLast).scanl (· + ·) (base - fresh) =
      ((bonds.scanl (· + ·) base).headD 0 - fresh) :: (bonds.scanl (· + ·) base).dropLast
    rw [hScanHead, tubeScanDropLast bonds hNonempty base, List.scanl_cons]
    simp
  | true =>
    simp only [tubeAnnealedBeads, tubeWindowBonds, tubeAnnealedAnchor, tubeHopBeads, hp,
      ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.map_tail]
    change (bonds.tail ++ [fresh]).scanl (· + ·) (base + bonds.headD 0) =
      (bonds.scanl (· + ·) base).tail ++ [(bonds.scanl (· + ·) base).getLastD 0 + fresh]
    rw [hScanLast]
    cases hb : bonds with
    | nil => exact (hNonempty hb).elim
    | cons g rest =>
      simp [List.scanl_cons, List.scanl_append]

private theorem tubeAnnealedHop_eq_centroid (N k : ℕ) (hN : 0 < N)
    (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedHop N k state =
      tubeBeadCentroid (tubeAnnealedBeads N (k + 1) state) -
        tubeBeadCentroid (tubeAnnealedBeads N k state) := by
  have hNonempty : tubeAnnealedBeads N k state ≠ [] := List.scanl_ne_nil
  rw [tubeAnnealedBeads_succ N k hN state, tube_bead_centroid_hop _ _ _ hNonempty]
  let bonds := (tubeWindowBonds N state.1 k).map state.2
  let base := tubeAnnealedAnchor N state k
  have hLength : bonds.length = N := by simp [bonds, (tubeWindowBonds_spec N hN state.1 k).1]
  have hLast : (bonds.scanl (· + ·) base).getLastD 0 = base + bonds.sum := by
    rw [List.getLastD_eq_getLast?, List.getLast?_scanl, tubeFoldBondSum]
    rfl
  have hHead : (bonds.scanl (· + ·) base).headD 0 = base := by
    cases bonds <;> simp [List.scanl_cons]
  change (if state.1 k then 1 else -1) * (bonds.sum + state.2 (N + k)) / ((N : ℝ) + 1) =
    (if state.1 k then 1 else -1) *
      ((bonds.scanl (· + ·) base).getLastD 0 - (bonds.scanl (· + ·) base).headD 0 +
        state.2 (N + k)) / ((bonds.scanl (· + ·) base).length : ℝ)
  rw [hLast, hHead, List.length_scanl, hLength, Nat.cast_add, Nat.cast_one]
  ring

/-- The accumulated signed hops are the difference of physical bead
centroids under the actual overlap-preserving dynamics. -/
theorem tube_annealed_displacement_is_centroid (N n : ℕ) (hN : 0 < N)
    (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedDisplacement N n state =
      tubeBeadCentroid (tubeAnnealedBeads N n state) -
        tubeBeadCentroid (tubeAnnealedBeads N 0 state) := by
  induction n with
  | zero => simp [tubeAnnealedDisplacement]
  | succ n ih =>
    simp only [tubeAnnealedDisplacement, Finset.sum_range_succ] at ih ⊢
    rw [ih, tubeAnnealedHop_eq_centroid N n hN state]
    ring

private theorem tubeWindowBonds_congr (N k : ℕ) {p q : ℕ → Bool}
    (h : ∀ i < k, p i = q i) : tubeWindowBonds N p k = tubeWindowBonds N q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tubeWindowBonds, h k (Nat.lt_succ_self k),
      ih (fun i hi => h i (hi.trans (Nat.lt_succ_self k)))]

private theorem tubeAnnealedHop_measurable (N k : ℕ) : Measurable (tubeAnnealedHop N k) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have hList (k : ℕ) : Measurable (fun p => tubeWindowBonds N p k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [tubeWindowBonds]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
        ((measurable_of_countable (fun l : List ℕ => l.tail ++ [N + k])).comp ih)
        ((measurable_of_countable (fun l : List ℕ => (N + k) :: l.dropLast)).comp ih)
  have hEval : Measurable (fun z : List ℕ × (ℕ → ℝ) => (z.1.map z.2).sum) := by
    apply measurable_from_prod_countable_right
    intro labels
    induction labels with
    | nil => exact measurable_const
    | cons i labels ih => exact (measurable_pi_apply i).add ih
  have hSign : Measurable (fun p : ℕ → Bool => if p k then (1 : ℝ) else -1) :=
    (measurable_of_countable (fun side : Bool => if side then (1 : ℝ) else -1)).comp
      (measurable_pi_apply k)
  unfold tubeAnnealedHop
  exact ((hSign.comp measurable_fst).mul
    ((hEval.comp (((hList k).comp measurable_fst).prodMk measurable_snd)).add
      ((measurable_pi_apply (N + k)).comp measurable_snd))).div_const _

private theorem tubeGaussianBond_sum {b : ℝ} (s : Finset ℕ) :
    let κ := tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3)))
    MemLp (fun ω : ℕ → ℝ => ∑ i ∈ s, ω i) 2 κ ∧
    (∫ ω : ℕ → ℝ, (∑ i ∈ s, ω i) ^ 2 ∂κ) = (s.card : ℝ) * (b ^ 2 / 3) := by
  let v := Real.toNNReal (b ^ 2 / 3)
  let g := gaussianReal 0 v
  let κ := tubeResetStepMeasure g
  let X (i : ℕ) (ω : ℕ → ℝ) := ω i
  let S : (ℕ → ℝ) → ℝ := ∑ i ∈ s, X i
  have hSApply (ω : ℕ → ℝ) : S ω = ∑ i ∈ s, X i ω := Finset.sum_apply ..
  let _ : IsProbabilityMeasure κ := by unfold κ tubeResetStepMeasure; infer_instance
  have hEval (i : ℕ) : MeasurePreserving (X i) κ g :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => g) i
  have hX (i : ℕ) : MemLp (X i) 2 κ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hEval i)
  have hXLp : MemLp S 2 κ := memLp_finsetSum' _ (fun i _ => hX i)
  have hMean (i : ℕ) : (∫ ω, X i ω ∂κ) = 0 :=
    (hEval i).hasLaw.integral_eq.trans integral_id_gaussianReal
  have hVar (i : ℕ) : variance (X i) κ = v :=
    (hEval i).hasLaw.variance_eq.trans variance_id_gaussianReal
  have hSumMean : (∫ ω, S ω ∂κ) = 0 := by
    simp_rw [hSApply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [hMean]
  have hIndep : iIndepFun X κ :=
    iIndepFun_infinitePi (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hVariance := IndepFun.variance_sum (s := s)
    (fun i _ => hX i) (fun _ _ _ _ hij => hIndep.indepFun hij)
  have hvReal : (v : ℝ) = b ^ 2 / 3 := Real.coe_toNNReal _ (by positivity)
  have hSumVar : variance S κ = (s.card : ℝ) * (b ^ 2 / 3) := by
    simpa only [S, hVar, Finset.sum_const, nsmul_eq_mul, hvReal, Finset.sum_apply] using hVariance
  have hSquare := (variance_of_integral_eq_zero hXLp.aemeasurable hSumMean).symm.trans hSumVar
  have hSFun : S = fun ω => ∑ i ∈ s, ω i := funext hSApply
  rw [hSFun] at hXLp hSquare
  exact ⟨hXLp, hSquare⟩

private theorem tubeAnnealedHop_moments (N : ℕ) (hN : 0 < N) (b : ℝ) (k : ℕ) :
    MemLp (tubeAnnealedHop N k) 2 (tubeAnnealedStateLaw b) ∧
    (∫ state, tubeAnnealedHop N k state ^ 2 ∂tubeAnnealedStateLaw b) =
      b ^ 2 / (3 * ((N : ℝ) + 1)) := by
  let κ := tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3)))
  let H := tubeAnnealedHop N k
  let v := b ^ 2 / (3 * ((N : ℝ) + 1))
  let _ : IsProbabilityMeasure tubeCoinPathMeasure := by unfold tubeCoinPathMeasure; infer_instance
  let _ : IsProbabilityMeasure κ := by unfold κ tubeResetStepMeasure; infer_instance
  have hInner (p : ℕ → Bool) :
      Integrable (fun ω => H (p, ω) ^ 2) κ ∧ (∫ ω, H (p, ω) ^ 2 ∂κ) = v := by
    let l := tubeWindowBonds N p k
    let s := ((N + k) :: l).toFinset
    obtain ⟨hLength, hNodup, hOld⟩ := tubeWindowBonds_spec N hN p k
    have hFresh : N + k ∉ l := fun h => (Nat.lt_irrefl _) (hOld _ h)
    have hFull : ((N + k) :: l).Nodup := List.nodup_cons.mpr ⟨hFresh, hNodup⟩
    have hCard : s.card = N + 1 := by
      rw [List.toFinset_card_of_nodup hFull]
      simp [l, hLength]
    obtain ⟨hLp, hSecond⟩ := tubeGaussianBond_sum (b := b) s
    change MemLp (fun ω : ℕ → ℝ => ∑ i ∈ s, ω i) 2 κ at hLp
    change (∫ ω : ℕ → ℝ, (∑ i ∈ s, ω i) ^ 2 ∂κ) = _ at hSecond
    have hH (ω : ℕ → ℝ) :
        H (p, ω) ^ 2 = (((N : ℝ) + 1) ^ 2)⁻¹ * (∑ i ∈ s, ω i) ^ 2 := by
      have hSum : (∑ i ∈ s, ω i) = (l.map ω).sum + ω (N + k) := by
        rw [List.sum_toFinset _ hFull]
        simp [add_comm]
      rw [hSum]
      cases hp : p k <;>
        (simp only [H, tubeAnnealedHop, hp, Bool.false_eq_true, ↓reduceIte, one_mul, l,
          div_eq_mul_inv];
         field_simp [show (N : ℝ) + 1 ≠ 0 by positivity])
    refine ⟨(hLp.integrable_sq.const_mul _).congr (.of_forall fun ω => (hH ω).symm), ?_⟩
    simp_rw [hH]
    rw [integral_const_mul, hSecond, hCard]
    dsimp only [v]
    push_cast
    field_simp
  have hMeas := tubeAnnealedHop_measurable N k
  have hNorm (p : ℕ → Bool) : (∫ ω, ‖H (p, ω) ^ 2‖ ∂κ) = v := by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hInner p).2
  have hInt : Integrable (fun state => H state ^ 2) (tubeAnnealedStateLaw b) :=
    (integrable_prod_iff (hMeas.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall fun p => (hInner p).1, (integrable_const v).congr (.of_forall fun p => (hNorm p).symm)⟩
  refine ⟨(memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).2 hInt, ?_⟩
  change (∫ state, H state ^ 2 ∂tubeCoinPathMeasure.prod κ) = v
  rw [integral_prod _ hInt]
  calc
    _ = ∫ _p, v ∂tubeCoinPathMeasure := integral_congr_ae (.of_forall fun p => (hInner p).2)
    _ = v := by simp

private def tubeFlipBool : Bool ≃ᵐ Bool :=
  ⟨⟨Bool.not, Bool.not, by decide, by decide⟩,
    measurable_of_countable _, measurable_of_countable _⟩

private def tubeFlipCoin (k : ℕ) : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
  MeasurableEquiv.piCongrRight (fun i => if i = k then tubeFlipBool else MeasurableEquiv.refl Bool)

private theorem tubeFlipCoin_apply (k i : ℕ) (p : ℕ → Bool) :
    tubeFlipCoin k p i = if i = k then !(p i) else p i := by
  change (if i = k then tubeFlipBool else MeasurableEquiv.refl Bool) (p i) = _
  by_cases hi : i = k <;> simp [tubeFlipBool, hi]

private theorem tubeFlipCoin_preserves (k : ℕ) :
    MeasurePreserving (tubeFlipCoin k) tubeCoinPathMeasure tubeCoinPathMeasure := by
  let p : unitInterval := Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)
  let g := bernoulliMeasure true false p
  have hHalf : unitInterval.symm p = p := by
    apply Subtype.ext
    change 1 - (p : ℝ) = (p : ℝ)
    change 1 - max 0 (min 1 (1 / 2 : ℝ)) = max 0 (min 1 (1 / 2 : ℝ))
    norm_num
  have hNeg : g.map Bool.not = g := by
    dsimp [g]
    rw [map_bernoulliMeasure' true false (measurable_of_countable Bool.not)]
    change bernoulliMeasure false true p = bernoulliMeasure true false p
    simp [bernoulliMeasure, hHalf, add_comm]
  refine ⟨(tubeFlipCoin k).measurable, ?_⟩
  change (Measure.infinitePi (fun _ : ℕ => g)).map (tubeFlipCoin k) = _
  rw [show (tubeFlipCoin k : (ℕ → Bool) → ℕ → Bool) =
      (fun z i => (if i = k then tubeFlipBool else MeasurableEquiv.refl Bool) (z i)) from rfl,
    Measure.infinitePi_map_pi (fun _ : ℕ => g) (fun i => (if i = k then tubeFlipBool else
      MeasurableEquiv.refl Bool).measurable)]
  change Measure.infinitePi _ = Measure.infinitePi (fun _ : ℕ => g)
  congr 1
  funext i
  by_cases hi : i = k
  · rw [ite_eq_left hi]
    exact hNeg
  · rw [ite_eq_right hi]
    exact Measure.map_id

private theorem tubeAnnealedHop_invariant (N i k : ℕ) (hik : i < k)
    (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedHop N i (tubeFlipCoin k state.1, state.2) = tubeAnnealedHop N i state := by
  have hWindow := tubeWindowBonds_congr N i (p := tubeFlipCoin k state.1) (q := state.1)
    (fun j hj => by simp [tubeFlipCoin_apply, show j ≠ k by omega])
  simp [tubeAnnealedHop, hWindow, tubeFlipCoin_apply, hik.ne]

private theorem tubeAnnealedHop_flip (N k : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedHop N k (tubeFlipCoin k state.1, state.2) = -tubeAnnealedHop N k state := by
  have hWindow := tubeWindowBonds_congr N k (p := tubeFlipCoin k state.1) (q := state.1)
    (fun j hj => by simp [tubeFlipCoin_apply, hj.ne])
  cases hp : state.1 k <;>
    (simp only [tubeAnnealedHop, hWindow, tubeFlipCoin_apply, hp, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, div_eq_mul_inv]; ring)

private theorem tubeAnnealedFlip_integral (b : ℝ) (k : ℕ)
    (F : ((ℕ → Bool) × (ℕ → ℝ)) → ℝ) :
    (∫ state, F (tubeFlipCoin k state.1, state.2) ∂tubeAnnealedStateLaw b) =
      ∫ state, F state ∂tubeAnnealedStateLaw b := by
  let κ := tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3)))
  let _ : IsProbabilityMeasure tubeCoinPathMeasure := by unfold tubeCoinPathMeasure; infer_instance
  let _ : IsProbabilityMeasure κ := by unfold κ tubeResetStepMeasure; infer_instance
  have hFlip : MeasurePreserving
      ((tubeFlipCoin k).prodCongr (MeasurableEquiv.refl (ℕ → ℝ)))
      (tubeAnnealedStateLaw b) (tubeAnnealedStateLaw b) :=
    (tubeFlipCoin_preserves k).prod (MeasurePreserving.id κ)
  exact hFlip.integral_comp' F

/-- Averaging the bead centroid displacement over fair directions and
independent fresh bonds gives its exact mean-square growth per hop. -/
theorem tube_annealed_centroid_msd (N n : ℕ) (hN : 0 < N) (b : ℝ) :
    Integrable (fun state => tubeAnnealedDisplacement N n state ^ 2) (tubeAnnealedStateLaw b) ∧
    (∫ state, tubeAnnealedDisplacement N n state ^ 2 ∂tubeAnnealedStateLaw b) =
      (n : ℝ) * (b ^ 2 / (3 * ((N : ℝ) + 1))) := by
  let μ := tubeAnnealedStateLaw b
  let H := tubeAnnealedHop N
  let v := b ^ 2 / (3 * ((N : ℝ) + 1))
  let _ : IsProbabilityMeasure μ := by
    unfold μ tubeAnnealedStateLaw tubeCoinPathMeasure tubeResetStepMeasure
    infer_instance
  have hMoment (k : ℕ) := tubeAnnealedHop_moments N hN b k
  have hLp (k : ℕ) : MemLp (H k) 2 μ := (hMoment k).1
  have hMean (k : ℕ) : (∫ state, H k state ∂μ) = 0 := by
    have hFlip := tubeAnnealedFlip_integral b k (H k)
    simp only [H, tubeAnnealedHop_flip, integral_neg] at hFlip
    change -(∫ state, H k state ∂μ) = ∫ state, H k state ∂μ at hFlip
    linarith
  have hCross (i k : ℕ) (hik : i < k) :
      (∫ state, H i state * H k state ∂μ) = 0 := by
    have hFlip := tubeAnnealedFlip_integral b k (fun state => H i state * H k state)
    simp only [H, tubeAnnealedHop_invariant N i k hik, tubeAnnealedHop_flip, mul_neg,
      integral_neg] at hFlip
    change -(∫ state, H i state * H k state ∂μ) = ∫ state, H i state * H k state ∂μ at hFlip
    linarith
  have hCov (i j : ℕ) (hij : i ≠ j) : covariance (H i) (H j) μ = 0 := by
    rw [covariance_eq_sub (hLp i) (hLp j), hMean i, zero_mul, sub_zero]
    change (∫ state, H i state * H j state ∂μ) = 0
    rcases lt_or_gt_of_ne hij with h | h
    · exact hCross i j h
    · simpa only [mul_comm] using hCross j i h
  let S : ((ℕ → Bool) × (ℕ → ℝ)) → ℝ := ∑ k ∈ Finset.range n, H k
  have hS : MemLp S 2 μ := memLp_finsetSum' _ (fun i _ => hLp i)
  have hSMean : (∫ state, S state ∂μ) = 0 := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp [hMean]
  have hSVar : variance S μ = (n : ℝ) * v := by
    rw [variance_sum' (s := Finset.range n) (fun i _ => hLp i)]
    have hDiag (i : ℕ) (hi : i ∈ Finset.range n) :
        (∑ j ∈ Finset.range n, covariance (H i) (H j) μ) = v := by
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => hCov i j hj.symm,
        covariance_self (hLp i).aemeasurable,
        variance_of_integral_eq_zero (hLp i).aemeasurable (hMean i)]
      exact (hMoment i).2
    calc
      _ = ∑ _i ∈ Finset.range n, v := Finset.sum_congr rfl hDiag
      _ = _ := by simp [nsmul_eq_mul]
  have hDisp : tubeAnnealedDisplacement N n = S := by
    funext state
    simp [tubeAnnealedDisplacement, S, H, Finset.sum_apply]
  rw [hDisp]
  exact ⟨hS.integrable_sq,
    (variance_of_integral_eq_zero hS.aemeasurable hSMean).symm.trans hSVar⟩

private theorem tubeAnnealedProductMSD {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [SFinite μ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (P : Ω → ℕ) (X : ℕ → Ξ → ℝ)
    (v : ℝ) (hP : Measurable P) (hCount : Integrable (fun ω => (P ω : ℝ)) μ)
    (hX : ∀ n, Measurable (X n))
    (hMoment : ∀ n, Integrable (fun x => X n x ^ 2) Q ∧
      (∫ x, X n x ^ 2 ∂Q) = (n : ℝ) * v) :
    Integrable (fun z : Ω × Ξ => X (P z.1) z.2 ^ 2) (μ.prod Q) ∧
      (∫ z : Ω × Ξ, X (P z.1) z.2 ^ 2 ∂μ.prod Q) =
        (∫ ω : Ω, (P ω : ℝ) ∂μ) * v := by
  let F (z : Ω × Ξ) := X (P z.1) z.2 ^ 2
  have hFixed : Measurable (fun z : ℕ × Ξ => X z.1 z.2) :=
    measurable_from_prod_countable_right hX
  have hArgs : Measurable (fun z : Ω × Ξ => (P z.1, z.2)) :=
    (hP.comp measurable_fst).prodMk measurable_snd
  have hMeas : Measurable F := (hFixed.comp hArgs).pow_const 2
  have hAbs (ω : Ω) : (∫ z : Ξ, ‖F (ω, z)‖ ∂Q) = (P ω : ℝ) * v := by
    dsimp only [F]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hMoment (P ω)).2
  have hInt : Integrable F (μ.prod Q) :=
    (integrable_prod_iff hMeas.aestronglyMeasurable).2
      ⟨.of_forall fun ω => (hMoment (P ω)).1,
        (hCount.mul_const v).congr (.of_forall fun ω => (hAbs ω).symm)⟩
  refine ⟨hInt, ?_⟩
  change (∫ z : Ω × Ξ, F z ∂μ.prod Q) = _
  rw [integral_prod F hInt]
  calc
    _ = ∫ ω : Ω, (P ω : ℝ) * v ∂μ :=
      integral_congr_ae (.of_forall fun ω => (hMoment (P ω)).2)
    _ = _ := integral_mul_const (μ := μ) v (fun ω : Ω => (P ω : ℝ))

set_option maxHeartbeats 400000 in
/-- With the beadwise Rouse response and local detailed balance, the
actual time-changed centroid of the annealed window has inverse-square
diffusivity asymptotically in the number of segments. -/
theorem tube_rouse_annealed_diffusion
    (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := Measure.infinitePi (fun _ : ℕ => ν)
    let Q := tubeAnnealedStateLaw b
    let D (k : ℕ) (holds : ℕ → ℝ≥0∞) := (holds k).toReal
    ∃ P : ℝ → (ℕ → ℝ≥0∞) → ℕ, (∀ t, Measurable (P t)) ∧
      (∀ᵐ holds ∂μ, ∀ t : ℝ, 0 ≤ t →
        tubeRenewalEpoch D (P t holds) holds ≤ t ∧ t < tubeRenewalEpoch D (P t holds + 1) holds) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable
        (fun z => tubeAnnealedDisplacement N (P t z.1) z.2 ^ 2) (μ.prod Q)) ∧
      Tendsto (fun t : ℝ => (∫ z, tubeAnnealedDisplacement N (P t z.1) z.2 ^ 2 ∂μ.prod Q) / (2 * t))
        atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / ((N : ℝ) * ((N : ℝ) + 1)))) := by
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  let Q := tubeAnnealedStateLaw b
  let D (k : ℕ) (holds : ℕ → ℝ≥0∞) := (holds k).toReal
  let v := b ^ 2 / (3 * ((N : ℝ) + 1))
  let m := a ^ 2 * ζ * (N : ℝ) / (2 * θ)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hForward, hBackward⟩ :=
    tube_rouse_unbiased_rate hN a ζ θ ha hζ hθ forward backward hBack hBalance hDrag
  have hRate : 0 < forward 0 + backward 0 := by
    rw [hBackward, hForward]
    positivity
  have hWait := tube_exponential_hop_mean (forward 0 + backward 0) hRate
  rw [← hHoldLaw] at hWait
  have hWaitFinite : (∫⁻ s, s ∂ν) ≠ ∞ := hWait.trans_ne ENNReal.ofReal_ne_top
  have hWaitMean : (∫ s : ℝ≥0∞, s.toReal ∂ν) = m := by
    have hReal := integral_toReal (f := fun s : ℝ≥0∞ => s) measurable_id.aemeasurable
      (ae_lt_top' measurable_id.aemeasurable hWaitFinite)
    rw [hReal, hWait, ENNReal.toReal_ofReal (by positivity), hBackward, hForward]
    dsimp only [m]
    field_simp [ha.ne', hζ.ne', hθ.ne', hNreal.ne']; ring
  have hEval (k : ℕ) : MeasurePreserving (Function.eval k) μ ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
  have hDm (k : ℕ) : Measurable (D k) := ENNReal.measurable_toReal.comp (hEval k).measurable
  have hDi : iIndepFun D μ :=
    iIndepFun_infinitePi (X := fun _ : ℕ => ENNReal.toReal) (fun _ => ENNReal.measurable_toReal)
  have hDid (k : ℕ) : IdentDistrib (D k) (D 0) μ μ := by
    have h : IdentDistrib (Function.eval k : (ℕ → ℝ≥0∞) → ℝ≥0∞) (Function.eval 0) μ μ :=
      ⟨(hEval k).measurable.aemeasurable, (hEval 0).measurable.aemeasurable,
        (hEval k).map_eq.trans (hEval 0).map_eq.symm⟩
    exact h.comp ENNReal.measurable_toReal
  have hD : Integrable (D 0) μ :=
    (hEval 0).integrable_comp_of_integrable
      (integrable_toReal_of_lintegral_ne_top measurable_id.aemeasurable hWaitFinite)
  have hMean : (∫ holds, D 0 holds ∂μ) = m := by
    have hMeas : AEStronglyMeasurable ENNReal.toReal (μ.map (Function.eval 0)) := by
      rw [(hEval 0).map_eq]
      exact ENNReal.measurable_toReal.aestronglyMeasurable
    calc
      _ = ∫ s, ENNReal.toReal s ∂μ.map (Function.eval 0) :=
        (integral_map (hEval 0).measurable.aemeasurable hMeas).symm
      _ = m := by rw [(hEval 0).map_eq, hWaitMean]
  have hPos : 0 < ∫ holds, D 0 holds ∂μ := by rw [hMean]; dsimp [m]; positivity
  have hNonneg : ∀ᵐ holds ∂μ, ∀ i, 0 ≤ D i holds := .of_forall fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨P, hP, hClock⟩ := exists_tube_renewal_count_finite_mean D hDm hDi hDid hD hPos hNonneg
  obtain ⟨hCount, hRateCount⟩ :=
    tube_mean_renewal_count_finite_mean D P hDm hDi hDid hD hPos hP hClock
  let _ : IsProbabilityMeasure Q := by
    unfold Q tubeAnnealedStateLaw tubeCoinPathMeasure tubeResetStepMeasure
    infer_instance
  have hSpatial (n : ℕ) : Measurable (tubeAnnealedDisplacement N n) :=
    Finset.measurable_fun_sum (Finset.range n) (fun k _ => tubeAnnealedHop_measurable N k)
  have hMSD (t : ℝ) (ht : 0 ≤ t) :=
    tubeAnnealedProductMSD μ Q (P t) (tubeAnnealedDisplacement N) v (hP t) (hCount t ht)
      hSpatial (fun n => tube_annealed_centroid_msd N n hN b)
  refine ⟨P, hP, hClock.mono (fun _ hω => hω.2), fun t ht => (hMSD t ht).1, ?_⟩
  rw [hMean] at hRateCount
  have hConst : (1 / m) * (v / 2) =
      (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / ((N : ℝ) * ((N : ℝ) + 1)) := by
    dsimp only [m, v]
    field_simp [ha.ne', hζ.ne', hθ.ne', hNreal.ne']
  have hLim := hRateCount.mul_const (v / 2)
  rw [hConst] at hLim
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(hMSD t ht).2]
  change ((∫ holds, (P t holds : ℝ) ∂μ) / t) * (v / 2) =
    ((∫ holds, (P t holds : ℝ) ∂μ) * v) / (2 * t)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The marginal of the annealed dynamics on the direction and duration
paths is exactly the fixed-tube coin clock used for original-tube erasure. -/
theorem tube_annealed_coin_clock_law (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (b : ℝ) :
    MeasurePreserving
      (fun z : (ℕ → ℝ≥0∞) × ((ℕ → Bool) × (ℕ → ℝ)) => (z.2.1, z.1))
      ((Measure.infinitePi (fun _ : ℕ => ν)).prod (tubeAnnealedStateLaw b))
      (tubeCoinClockMeasure ν) := by
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  let κ := tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3)))
  let _ : IsProbabilityMeasure tubeCoinPathMeasure := by unfold tubeCoinPathMeasure; infer_instance
  let _ : IsProbabilityMeasure κ := by unfold κ tubeResetStepMeasure; infer_instance
  have hCoin : MeasurePreserving Prod.fst (tubeAnnealedStateLaw b) tubeCoinPathMeasure :=
    measurePreserving_fst (μ := tubeCoinPathMeasure) (ν := κ)
  let _ : IsProbabilityMeasure (tubeAnnealedStateLaw b) := by
    unfold tubeAnnealedStateLaw
    infer_instance
  exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id μ).prod hCoin)

private theorem tubeRangeErasureWait_measurable (N : ℕ) : Measurable (tubeRangeErasureWait N) := by
  have hSigned (k : ℕ) : Measurable (tubeSignedContour k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hShift : Measurable (fun p : ℕ → Bool => fun j => p (j + 1)) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply (j + 1)
      exact ((measurable_of_countable (fun b : Bool => if b then (1 : ℤ) else -1)).comp
        (measurable_pi_apply 0)).add (ih.comp hShift)
  let admissible (k : ℕ) (p : ℕ → Bool) :=
    ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i p - tubeSignedContour j p < (N : ℤ)
  have hAd (k : ℕ) : MeasurableSet {p | admissible k p} := by
    rw [show {p | admissible k p} =
        ⋂ (i : ℕ), ⋂ (_ : i ≤ k), ⋂ (j : ℕ), ⋂ (_ : j ≤ k),
          {p | tubeSignedContour i p - tubeSignedContour j p < (N : ℤ)} by
      ext p
      simp [admissible]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((hSigned i).sub (hSigned j)) measurable_const
  unfold tubeRangeErasureWait
  apply Measurable.iSup
  intro n
  simp_rw [Finset.sum_filter]
  exact Finset.measurable_fun_sum _ fun k _ =>
    Measurable.ite (measurable_fst (hAd k)) ((measurable_pi_apply k).comp measurable_snd) measurable_const


/-- The erasure clock on the same joint law as the bead centroid dynamics
has two-sided cubic mean bounds. -/
theorem tube_rouse_annealed_erasure_mean (N : ℕ) (hN : 0 < N)
    (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := (Measure.infinitePi (fun _ : ℕ => ν)).prod (tubeAnnealedStateLaw b)
    let τ := ∫⁻ z, tubeRangeErasureWait N (z.2.1, z.1) ∂μ
    ENNReal.ofReal ((a ^ 2 * ζ / (8 * θ)) * (N : ℝ) ^ 3) ≤ τ ∧
      τ ≤ ENNReal.ofReal ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3) := by
  let joint := (Measure.infinitePi (fun _ : ℕ => ν)).prod (tubeAnnealedStateLaw b)
  let project (z : (ℕ → ℝ≥0∞) × ((ℕ → Bool) × (ℕ → ℝ))) := (z.2.1, z.1)
  have hPres := tube_annealed_coin_clock_law ν b
  have hEq : (∫⁻ z, tubeRangeErasureWait N (project z) ∂joint) =
      ∫⁻ state, tubeRangeErasureWait N state ∂tubeCoinClockMeasure ν := by
    rw [← lintegral_map (tubeRangeErasureWait_measurable N) hPres.measurable, hPres.map_eq]
  change _ ≤ (∫⁻ z, tubeRangeErasureWait N (project z) ∂joint) ∧ _
  rw [hEq]
  exact tube_rouse_mean_range_erasure N hN a ζ θ ha hζ hθ forward backward hBack hBalance hDrag ν hHoldLaw

end Coelestis.SoftMatter
