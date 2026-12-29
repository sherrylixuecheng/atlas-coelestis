import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# GR-14 · Half-line parameters for timelike rays with no endpoint

A ray on an order-connected nonnegative interval containing zero, with
no future endpoint, has an increasing order isomorphism from the full
nonnegative half-line. Interpolation between cofinal times by increasing
affine maps preserves timelikeness. The order isomorphism preserves the
endpoint filter, so the reparametrized ray has no future endpoint either.
Reflection gives the past version. This allows maximal integral curves
to be used in development definitions even when their field parameter
has a finite endpoint.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. The integer-interval interpolation
uses the pattern of the vendor timelike-chain theorem. Written by GPT-6.2
Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {C : ConeStructure I M}

private theorem cofinal_increasing_times {s : Set ℝ} (hOrd : s.OrdConnected)
    (hZero : (0 : ℝ) ∈ s) (hLarger : ∀ a ∈ s, ∃ b ∈ s, a < b) :
    ∃ u : ℕ → ℝ, u 0 = 0 ∧ StrictMono u ∧ (∀ n, u n ∈ s) ∧ ∀ a ∈ s, ∃ n, a ≤ u n := by
  classical
  by_cases hBdd : BddAbove s
  · let L := sSup s
    obtain ⟨b, hb, hBp⟩ := hLarger 0 hZero
    have hPos : 0 < L := hBp.trans_le (le_csSup hBdd hb)
    let u (n : ℕ) : ℝ := L - L / ((n : ℝ) + 1)
    have hZeroU : u 0 = 0 := by simp [u]
    have hMono : StrictMono u := by
      intro m n hmn
      apply sub_lt_sub_left
      exact div_lt_div_of_pos_left hPos (by positivity)
        (add_lt_add_left (by exact_mod_cast hmn) 1)
    have hLt (n : ℕ) : u n < L := sub_lt_self _ (div_pos hPos (by positivity))
    refine ⟨u, hZeroU, hMono, fun n ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hux⟩ := exists_lt_of_lt_csSup ⟨0, hZero⟩ (hLt n)
      have hu0 := hMono.monotone (Nat.zero_le n)
      rw [hZeroU] at hu0
      exact hOrd.out hZero hx ⟨hu0, hux.le⟩
    · intro a ha
      obtain ⟨x, hx, hax⟩ := hLarger a ha
      have hAL : a < L := hax.trans_le (le_csSup hBdd hx)
      have hLim : Tendsto u atTop (𝓝 L) := by
        have hSmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
        simpa only [u, mul_one_div, mul_zero, sub_zero] using
          (tendsto_const_nhds (x := L)).sub hSmall
      obtain ⟨n, hn⟩ := (hLim.eventually (Ioi_mem_nhds hAL)).exists
      exact ⟨n, (mem_Ioi.1 hn).le⟩
  · refine ⟨fun n ↦ (n : ℝ), Nat.cast_zero, Nat.strictMono_cast, fun n ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hnx⟩ := not_bddAbove_iff.1 hBdd (n : ℝ)
      exact hOrd.out hZero hx ⟨Nat.cast_nonneg n, hnx.le⟩
    · intro a _
      exact exists_nat_ge a

/-- An interval of a future-inextendible timelike ray can be reparametrized by the full
    positive half-line through an increasing order isomorphism. -/
theorem hawking_penrose_reparametrize_future_timelike_ray
    {s : Set ℝ} (hNonneg : s ⊆ Ici 0) (hZero : (0 : ℝ) ∈ s)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ s) (hInext : IsFutureInextendibleOn γ s) :
    ∃ (e : Ici (0 : ℝ) ≃o s) (η : ℝ → M),
      η 0 = γ 0 ∧ C.IsTimelikeCurveOn η (Ici 0) ∧ IsFutureInextendibleOn η (Ici 0) ∧
        (∀ t : Ici (0 : ℝ), η t = γ (e t)) ∧ Continuous e ∧ Continuous e.symm := by
  classical
  have hLarger (a : ℝ) (ha : a ∈ s) : ∃ b ∈ s, a < b := by
    by_contra hNo
    have hGreatest : IsGreatest s a :=
      ⟨ha, fun b hb ↦ le_of_not_gt fun h ↦ hNo ⟨b, hb, h⟩⟩
    exact not_isFutureInextendibleIn_of_isGreatest hGreatest (mem_univ (γ a)) hInext
  have hOrd := hγ.isCausalCurveOn.ordConnected
  obtain ⟨u, huZero, huMono, huMem, huCofinal⟩ :=
    cofinal_increasing_times hOrd hZero hLarger
  let width (n : ℕ) := u (n + 1) - u n
  have hWidth (n : ℕ) : 0 < width n := sub_pos.2 (huMono (Nat.lt_succ_self n))
  let line (n : ℕ) (t : ℝ) := width n * t + (u n - width n * (n : ℝ))
  let clock (t : ℝ) := u ⌊t⌋₊ + width ⌊t⌋₊ * (t - (⌊t⌋₊ : ℝ))
  have hClockNat (n : ℕ) : clock n = u n := by
    simp only [clock, Nat.floor_natCast, sub_self, mul_zero, add_zero]
  have hLineLeft (n : ℕ) : line n n = u n := by dsimp [line]; ring
  have hLineRight (n : ℕ) : line n ((n : ℝ) + 1) = u (n + 1) := by dsimp [line, width]; ring
  have hLineMono (n : ℕ) : StrictMono (line n) := by
    intro a b hab
    exact add_lt_add_left (mul_lt_mul_of_pos_left hab (hWidth n)) _
  have hPiece (n : ℕ) : EqOn clock (line n) (Icc (n : ℝ) (n + 1)) := by
    intro t ht
    rcases ht.2.eq_or_lt with hEq | hLt
    · rw [hEq, hLineRight, ← Nat.cast_succ, hClockNat]
    · have hFloor : ⌊t⌋₊ = n :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).2 ⟨ht.1, hLt⟩
      simp only [clock, hFloor, line]
      ring
  have hClockMem (t : ℝ) (ht : 0 ≤ t) : clock t ∈ s := by
    let n := ⌊t⌋₊
    have hWindow : t ∈ Icc (n : ℝ) (n + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    rw [hPiece n hWindow]
    apply hOrd.out (huMem n) (huMem (n + 1))
    exact ⟨(hLineLeft n) ▸ (hLineMono n).monotone hWindow.1,
      (hLineRight n) ▸ (hLineMono n).monotone hWindow.2⟩
  have hClockMono : StrictMonoOn clock (Ici 0) := by
    intro x hx y hy hxy
    let n := ⌊x⌋₊
    let m := ⌊y⌋₊
    have hn : x ∈ Icc (n : ℝ) (n + 1) := ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
    have hm : y ∈ Icc (m : ℝ) (m + 1) := ⟨Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩
    rcases (Nat.floor_mono hxy.le).eq_or_lt with heq | hlt
    · have hnm : n = m := heq
      rw [hPiece n hn, hPiece m hm, hnm]
      exact hLineMono m hxy
    · have hUpper : clock x < u (n + 1) := by
        rw [hPiece n hn, ← hLineRight n]
        exact hLineMono n (Nat.lt_floor_add_one x)
      have hLower : u m ≤ clock y := by
        rw [hPiece m hm, ← hLineLeft m]
        exact (hLineMono m).monotone hm.1
      exact hUpper.trans_le ((huMono.monotone (Nat.succ_le_of_lt hlt)).trans hLower)
  let parameter (t : Ici (0 : ℝ)) : s := ⟨clock t, hClockMem t t.2⟩
  have hParameterMono : StrictMono parameter := fun x y h ↦ hClockMono x.2 y.2 h
  have hParameterSurj : Function.Surjective parameter := by
    intro y
    have hex : ∃ n : ℕ, (y : ℝ) ≤ u n := huCofinal y y.2
    have hn := Nat.find_spec hex
    cases hIndex : Nat.find hex with
    | zero =>
      rw [hIndex, huZero] at hn
      have hyZero : (y : ℝ) = 0 := le_antisymm hn (hNonneg y.2)
      refine ⟨⟨0, self_mem_Ici⟩, Subtype.ext ?_⟩
      change clock 0 = y
      rw [hyZero]
      exact (by simpa only [Nat.cast_zero] using (hClockNat 0).trans huZero)
    | succ n =>
      rw [hIndex] at hn
      have hLow : u n < (y : ℝ) := lt_of_not_ge (Nat.find_min hex (by omega : n < Nat.find hex))
      let t := (n : ℝ) + ((y : ℝ) - u n) / width n
      have hDiv : ((y : ℝ) - u n) / width n ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 hLow.le) (hWidth n).le, ?_⟩
        rw [div_le_iff₀ (hWidth n), one_mul]
        exact sub_le_sub_right hn _
      have ht : t ∈ Icc (n : ℝ) (n + 1) :=
        ⟨le_add_of_nonneg_right hDiv.1, add_le_add_right hDiv.2 _⟩
      refine ⟨⟨t, (Nat.cast_nonneg n).trans ht.1⟩, Subtype.ext ?_⟩
      change clock t = y
      rw [hPiece n ht]
      dsimp [line, t]
      field_simp [(hWidth n).ne']
      <;> ring
  let e := StrictMono.orderIsoOfSurjective parameter hParameterMono hParameterSurj
  have he (t : Ici (0 : ℝ)) : e t = parameter t := by
    exact congrFun (StrictMono.coe_orderIsoOfSurjective parameter hParameterMono hParameterSurj) t
  let η (t : ℝ) := γ (clock t)
  have hη : C.IsTimelikeCurveOn η (Ici 0) := by
    apply ConeStructure.IsTimelikeCurveOn.of_forall_nat
    intro n
    have hSegment : C.IsTimelikeCurveOn γ (Icc (u n) (u (n + 1))) :=
      hγ.mono (hOrd.out (huMem n) (huMem (n + 1))) ordConnected_Icc
    have hR := hSegment.comp_mul_add_of_pos (hWidth n) (u n - width n * n)
    have hPreimage : (fun t : ℝ ↦ line n t) ⁻¹' Icc (u n) (u (n + 1)) =
        Icc (n : ℝ) (n + 1) := by
      ext t
      change (u n ≤ line n t ∧ line n t ≤ u (n + 1)) ↔ (n ≤ t ∧ t ≤ (n : ℝ) + 1)
      rw [← hLineLeft n, ← hLineRight n]
      exact and_congr (hLineMono n).le_iff_le (hLineMono n).le_iff_le
    change C.IsTimelikeCurveOn (fun t ↦ γ (line n t))
      ((fun t : ℝ ↦ line n t) ⁻¹' Icc (u n) (u (n + 1))) at hR
    rw [hPreimage] at hR
    exact hR.congr fun t ht ↦ congrArg γ (hPiece n ht).symm
  have hTrack (t : Ici (0 : ℝ)) : η t = γ (e t) := by rw [he]
  have hInf : IsFutureInextendibleOn η (Ici 0) := by
    intro p hp hLimit
    have hBack : Tendsto e.symm atTop atTop :=
      tendsto_atTop_atTop_of_monotone e.symm.monotone fun x ↦ ⟨e x, by simp⟩
    apply hInext p hp
    refine (hLimit.comp hBack).congr fun t ↦ ?_
    simp only [Function.comp_apply, hTrack, OrderIso.apply_symm_apply]
  letI : s.OrdConnected := hOrd
  refine ⟨e, η, ?_, hη, hInf, hTrack, e.continuous, e.symm.continuous⟩
  change γ (clock 0) = γ 0
  have hClock0 : clock 0 = 0 := by simpa only [Nat.cast_zero] using (hClockNat 0).trans huZero
  rw [hClock0]

/-- An interval of a past-inextendible timelike ray can be reparametrized by the full
    negative half-line through an increasing order isomorphism. -/
theorem hawking_penrose_reparametrize_past_timelike_ray
    {s : Set ℝ} (hNonpos : s ⊆ Iic 0) (hZero : (0 : ℝ) ∈ s)
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ s) (hInext : IsPastInextendibleOn γ s) :
    ∃ (e : Iic (0 : ℝ) ≃o s) (η : ℝ → M),
      η 0 = γ 0 ∧ C.IsTimelikeCurveOn η (Iic 0) ∧ IsPastInextendibleOn η (Iic 0) ∧
        (∀ t : Iic (0 : ℝ), η t = γ (e t)) ∧ Continuous e ∧ Continuous e.symm := by
  classical
  let reflected := Neg.neg ⁻¹' s
  have hRef : reflected ⊆ Ici (0 : ℝ) := fun t ht ↦
    mem_Ici.2 (neg_nonpos.1 (mem_Iic.1 (hNonpos ht)))
  have hAtZero : (0 : ℝ) ∈ reflected := by simpa only [reflected, mem_preimage, neg_zero] using hZero
  obtain ⟨e, ρ, hAt, hρ, hInf, hTrack, _, _⟩ :=
    hawking_penrose_reparametrize_future_timelike_ray hRef hAtZero hγ.comp_neg
      (isFutureInextendibleIn_comp_neg_iff.2 hInext)
  let flip (t : Iic (0 : ℝ)) : Ici (0 : ℝ) := ⟨-t, mem_Ici.2 (neg_nonneg.mpr (mem_Iic.1 t.2))⟩
  let clock (t : Iic (0 : ℝ)) : s := ⟨-((e (flip t) : reflected) : ℝ), (e (flip t)).2⟩
  have hClockMono : StrictMono clock := by
    intro a b hab
    have hFlipOrder : flip b < flip a := by
      change -(b : ℝ) < -(a : ℝ)
      exact neg_lt_neg hab
    change -((e (flip a) : reflected) : ℝ) < -((e (flip b) : reflected) : ℝ)
    exact neg_lt_neg (e.strictMono hFlipOrder)
  have hClockSurj : Function.Surjective clock := by
    intro y
    let z : reflected := ⟨-(y : ℝ), by simpa only [reflected, mem_preimage, neg_neg] using y.2⟩
    obtain ⟨r, hr⟩ := e.surjective z
    let a : Iic (0 : ℝ) := ⟨-r, mem_Iic.2 (neg_nonpos.mpr (mem_Ici.1 r.2))⟩
    have hFlip : flip a = r := Subtype.ext (neg_neg _)
    refine ⟨a, Subtype.ext ?_⟩
    change -((e (flip a) : reflected) : ℝ) = y
    rw [hFlip, hr]
    exact neg_neg _
  let ePast := StrictMono.orderIsoOfSurjective clock hClockMono hClockSurj
  have he (t : Iic (0 : ℝ)) : ePast t = clock t :=
    congrFun (StrictMono.coe_orderIsoOfSurjective clock hClockMono hClockSurj) t
  have hPreimage : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext t; simp
  have hη := hρ.comp_neg
  rw [ConeStructure.reverse_reverse, hPreimage] at hη
  have hηInf := isPastInextendibleIn_comp_neg_iff.2 hInf
  rw [hPreimage] at hηInf
  letI : s.OrdConnected := hγ.isCausalCurveOn.ordConnected
  refine ⟨ePast, fun t ↦ ρ (-t), by simpa only [neg_zero] using hAt, hη, hηInf, ?_,
    ePast.continuous, ePast.symm.continuous⟩
  intro t
  rw [he]
  exact hTrack (flip t)

end Coelestis.GeneralRelativity
