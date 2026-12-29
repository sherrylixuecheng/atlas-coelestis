import Coelestis.SolidElectronic.WannierCircleSeed
import Coelestis.SolidElectronic.WannierFourierApproximation
import Coelestis.SolidElectronic.WannierProjectorCylinderLocalization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# BS-15 · Finite projection transport of a smooth periodic cylinder seed

For a smooth, vertically periodic family of idempotent operators, begin
with a smooth nonzero periodic edge section. Heine--Cantor on a compact
square and vertical periodicity give a uniformly small change at each step
of a horizontal subdivision. Projection of a fixed vector through a change
of operator norm less than one cannot annihilate it. The finite sequence
of projections, evaluated at scaled horizontal coordinates, is smooth
and periodic. A smooth cutoff of the horizontal coordinate makes this
construction nonzero on the full real plane and preserves the cylinder.

This is a finite-projection alternative to parallel transport along one
coordinate (compare Cornean, Monaco and Teufel, §3,
https://arxiv.org/abs/1603.06752). The transport also works at higher rank. For a line, the circle projector
constructs the left seed and Fourier approximation makes it smooth before
the horizontal transport and normalization.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A nonzero smooth periodic section at the left edge extends to the
cylinder by a finite sequence of sufficiently close projections. -/
theorem wannier_cylinder_projector_transport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (Q : ℝ × ℝ → E →L[ℂ] E) (hQ : ContDiff ℝ 2 Q)
    (hPer : ∀ x : ℝ, Function.Periodic (fun y => Q (x, y)) 1)
    (hIdem : ∀ p v, Q p (Q p v) = Q p v)
    (b : ℝ → E) (hb : ContDiff ℝ 2 b) (hbPer : Function.Periodic b 1)
    (hbFix : ∀ y, Q (0, y) (b y) = b y) (hbNonzero : ∀ y, b y ≠ 0) :
    ∃ u : ℝ × ℝ → E, ContDiff ℝ 2 u ∧
      (∀ x : ℝ, Function.Periodic (fun y => u (x, y)) 1) ∧
      (∀ p, u p ≠ 0) ∧ (∀ y, u (0, y) = b y) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Q p (u p) = u p := by
  let C : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hQ.continuous.continuousOn) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  let D : ℝ := (N : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hWidth : 2 / D < δ := by
    change 1 / D < δ / 2 at hN
    linarith [show 2 / D = 2 * (1 / D) by ring]
  let cutoff : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := by norm_num }
  let clip (x : ℝ) : ℝ := cutoff x * x
  have hClipSmooth : ContDiff ℝ 2 clip := cutoff.contDiff.mul contDiff_id
  have hClipBound (x : ℝ) : |clip x| ≤ 2 := by
    by_cases hx : |x| ≤ 2
    · have hCut : |cutoff x| ≤ 1 := by
        rw [abs_of_nonneg cutoff.nonneg]
        exact cutoff.le_one
      rw [show clip x = cutoff x * x from rfl, abs_mul]
      calc
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hCut (abs_nonneg x)
        _ ≤ 2 := by simpa only [one_mul] using hx
    · have hz : cutoff x = 0 := cutoff.zero_of_le_dist
        (by simpa [cutoff, Real.dist_eq] using (not_le.mp hx).le)
      simp [clip, hz]
  have hClipEq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
    have h := cutoff.one_of_mem_closedBall (x := x)
      (by simpa [cutoff, Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hx.1] using hx.2)
    simp [clip, h]
  let r (n : ℕ) (x : ℝ) : ℝ := n / D * clip x
  have hR0 (x : ℝ) : r 0 x = 0 := by simp [r]
  have hRFinal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : r (N + 1) x = x := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    change D / D * clip x = x
    rw [div_self hD.ne', one_mul, hClipEq x hx]
  have hRBound (n : ℕ) (hn : n ≤ N + 1) (x : ℝ) : r n x ∈ Icc (-2 : ℝ) 2 := by
    apply abs_le.mp
    have hRatio : (n : ℝ) / D ≤ 1 := by
      apply (div_le_one hD).2
      change (n : ℝ) ≤ (N : ℝ) + 1
      exact_mod_cast hn
    rw [show r n x = (n : ℝ) / D * clip x from rfl, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le)]
    calc
      _ ≤ 1 * |clip x| := mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)
      _ ≤ 2 := by simpa only [one_mul] using hClipBound x
  have hRStep (n : ℕ) (x : ℝ) : dist (r (n + 1) x) (r n x) ≤ 2 / D := by
    have hDiff : r (n + 1) x - r n x = clip x / D := by
      simp only [r, Nat.cast_add, Nat.cast_one]
      ring
    rw [Real.dist_eq, hDiff, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hClipBound x) hD.le
  have hOperatorStep (n : ℕ) (hn : n + 1 ≤ N + 1) (x y : ℝ) :
      ‖Q (r (n + 1) x, y) - Q (r n x, y)‖ < 1 := by
    let y₀ := Int.fract y
    have hy₀ : y₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hPeriod (t : ℝ) : Q (t, y₀) = Q (t, y) := by
      simpa only [y₀, Int.fract, zsmul_eq_mul, mul_one] using ((hPer t).zsmul ⌊y⌋).sub_eq y
    have hm : (r (n + 1) x, y₀) ∈ C := ⟨hRBound _ hn x, hy₀⟩
    have hl : (r n x, y₀) ∈ C := ⟨hRBound _ (by omega) x, hy₀⟩
    have hdist : dist ((r (n + 1) x, y₀) : ℝ × ℝ) (r n x, y₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist (r (n + 1) x) (r n x))]
      exact (hRStep n x).trans_lt hWidth
    have hh := hClose _ hm _ hl hdist
    rwa [hPeriod, hPeriod, dist_eq_norm] at hh
  let S : ℕ → ℝ × ℝ → E := fun n => Nat.rec (fun p => b p.2)
    (fun n f p => Q (r (n + 1) p.1, p.2) (f p)) n
  have hSC (n : ℕ) : ContDiff ℝ 2 (S n) := by
    induction n with
    | zero => exact hb.comp contDiff_snd
    | succ n ih =>
        have hr : ContDiff ℝ 2 (fun p : ℝ × ℝ => (r (n + 1) p.1, p.2)) :=
          ((contDiff_const.mul hClipSmooth).comp contDiff_fst).prodMk contDiff_snd
        let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
        exact (L.contDiff.comp (hQ.comp hr)).clm_apply ih
  have hSPer (n : ℕ) (x : ℝ) : Function.Periodic (fun y => S n (x, y)) 1 := by
    induction n with
    | zero => exact hbPer
    | succ n ih =>
        intro y
        change Q (r (n + 1) x, y + 1) (S n (x, y + 1)) =
          Q (r (n + 1) x, y) (S n (x, y))
        exact congrArg₂ (fun (A : E →L[ℂ] E) (v : E) => A v)
          (hPer (r (n + 1) x) y) (ih y)
  have hSFix (n : ℕ) (p : ℝ × ℝ) : Q (r n p.1, p.2) (S n p) = S n p := by
    cases n with
    | zero =>
        change Q (r 0 p.1, p.2) (b p.2) = b p.2
        rw [hR0]
        exact hbFix p.2
    | succ n => exact hIdem _ _
  have hSNonzero (n : ℕ) (hn : n ≤ N + 1) (p : ℝ × ℝ) : S n p ≠ 0 := by
    induction n with
    | zero => exact hbNonzero p.2
    | succ n ih =>
        have hv := ih (by omega)
        intro hz
        let A := Q (r (n + 1) p.1, p.2)
        let B := Q (r n p.1, p.2)
        have hStep : ‖B - A‖ < 1 := by
          rw [norm_sub_rev]
          exact hOperatorStep n hn p.1 p.2
        have ha : A (S n p) = 0 := hz
        have he : (B - A) (S n p) = S n p := by
          change B (S n p) - A (S n p) = S n p
          rw [ha, sub_zero]
          exact hSFix n p
        have hh := (B - A).le_opNorm (S n p)
        rw [he] at hh
        exact (not_lt_of_ge hh)
          (by simpa only [one_mul] using mul_lt_mul_of_pos_right hStep (norm_pos_iff.mpr hv))
  have hSLeft (n : ℕ) (y : ℝ) : S n (0, y) = b y := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change Q (r (n + 1) 0, y) (S n (0, y)) = b y
        rw [ih, show r (n + 1) 0 = 0 by simp [r, clip]]
        exact hbFix y
  refine ⟨S (N + 1), hSC (N + 1), hSPer (N + 1), hSNonzero (N + 1) le_rfl, hSLeft (N + 1), ?_⟩
  intro p hp
  have h := hSFix (N + 1) p
  rw [hRFinal p.1 hp] at h
  exact h


/-- A smooth periodic family with a complex line as fixed space along its left
edge has a smooth normalized cylinder section, with no supplied edge section. -/
theorem wannier_rank_one_cylinder_projector_section {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → (ι → ℂ) →L[ℂ] (ι → ℂ)) (hQ : ContDiff ℝ 2 Q)
    (hPer : ∀ x : ℝ, Function.Periodic (fun y => Q (x, y)) 1)
    (hIdem : ∀ p v, Q p (Q p v) = Q p v)
    (hNonzero : ∀ y : ℝ, ∃ v, Q (0, y) v ≠ 0)
    (hLine : ∀ (y : ℝ) (v w : ι → ℂ), Q (0, y) v = v → Q (0, y) w = w →
      v ≠ 0 → ∃ a : ℂ, w = a • v) :
    ∃ u : ι → ℝ × ℝ → ℂ, (∀ i, ContDiff ℝ 2 (u i)) ∧
      (∀ i x, u i (x, 1) = u i (x, 0)) ∧
      (∀ p, ∑ i, conj (u i p) * u i p = 1) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Q p (fun i => u i p) = fun i => u i p := by
  classical
  let D : UnitAddCircle → (ι → ℂ) →L[ℂ] (ι → ℂ) := (hPer 0).lift
  have hLift (y : ℝ) : D (y : UnitAddCircle) = Q (0, y) :=
    (hPer 0).lift_coe y
  have hD : Continuous D := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact hQ.continuous.comp (continuous_const.prodMk continuous_id)
  have hDprops (t : UnitAddCircle) :
      (∀ v, D t (D t v) = D t v) ∧ (∃ v, D t v ≠ 0) ∧
        (∀ v w, D t v = v → D t w = w → v ≠ 0 → ∃ a : ℂ, w = a • v) := by
    induction t using QuotientAddGroup.induction_on with
    | H y =>
        change (∀ v, D (y : UnitAddCircle) (D (y : UnitAddCircle) v) = D (y : UnitAddCircle) v) ∧ _
        simp only [hLift]
        exact ⟨hIdem (0, y), hNonzero y, hLine y⟩
  obtain ⟨v, hv⟩ := wannier_circle_projector_unit_section 1 zero_lt_one D hD
    (fun t => (hDprops t).1) (fun t => (hDprops t).2.1) (fun t => (hDprops t).2.2)
  obtain ⟨M, hM⟩ := (isCompact_univ (X := UnitAddCircle)).bddAbove_image hD.norm.continuousOn
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (y : ℝ) : ‖Q (0, y)‖ ≤ B := by
    rw [← hLift y]
    exact (hM (mem_image_of_mem (fun t => ‖D t‖) (mem_univ _))).trans (le_max_right _ _)
  let ε := 1 / (2 * B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let sample (i : ι) : C(UnitAddTorus (Fin 1), ℂ) :=
    ⟨fun q => v (q 0) i, (continuous_apply i).comp (v.continuous.comp (continuous_apply 0))⟩
  choose c hc using fun i => wannier_entire_fourier_approximation (sample i) hε
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let a (y : ℝ) (i : ι) : ℂ := wannierEntireFourier (c i) (fun _ => (T * y : ℝ))
  have hASmooth : ContDiff ℝ 2 a := by
    apply contDiff_pi.mpr
    intro i
    unfold a wannierEntireFourier
    apply ContDiff.sum
    intro n _
    refine contDiff_const.mul (ContDiff.cexp ?_)
    simp only [Fin.sum_univ_one]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have hAPer : Function.Periodic a 1 := by
    intro y
    funext i
    have he : (fun _ : Fin 1 => ((T * (y + 1) : ℝ) : ℂ)) =
        Function.update (fun _ : Fin 1 => ((T * y : ℝ) : ℂ)) 0
          (((T * y : ℝ) : ℂ) + 2 * Real.pi) := by
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp only [Function.update_self, mul_add, mul_one, Complex.ofReal_add, hTC]
    change wannierEntireFourier (c i) (fun _ : Fin 1 => ((T * (y + 1) : ℝ) : ℂ)) = _
    rw [he]
    exact wannier_entire_fourier_periodic (c i) 0 _
  have hAError (y : ℝ) : ‖a y - v (y : UnitAddCircle)‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε.le).2
    intro i
    change ‖a y i - v (y : UnitAddCircle) i‖ ≤ ε
    have he : wannierAngularTorus (fun _ : Fin 1 => T * y) 0 = (y : UnitAddCircle) := by
      change ((T * y / T : ℝ) : UnitAddCircle) = _
      rw [mul_div_cancel_left₀ y hT.ne']
    simpa only [a, sample, ContinuousMap.coe_mk, he] using (hc i (fun _ => T * y)).le
  let b (y : ℝ) := Q (0, y) (a y)
  let L := ContinuousLinearMap.restrictScalarsL ℂ (ι → ℂ) (ι → ℂ) ℝ ℝ
  have hb : ContDiff ℝ 2 b :=
    (L.contDiff.comp (hQ.comp (contDiff_const.prodMk contDiff_id))).clm_apply hASmooth
  have hbPer : Function.Periodic b 1 := fun y => by simp only [b, hPer 0 y, hAPer y]
  have hbFix (y : ℝ) : Q (0, y) (b y) = b y := hIdem _ _
  have hbNonzero (y : ℝ) : b y ≠ 0 := by
    intro hz
    have hvFix : Q (0, y) (v (y : UnitAddCircle)) = v (y : UnitAddCircle) := by
      rw [← hLift]
      exact (hv _).1
    have hTest := (Q (0, y)).le_opNorm (a y - v (y : UnitAddCircle))
    change Q (0, y) (a y) = 0 at hz
    rw [map_sub, hz, hvFix, zero_sub, norm_neg, (hv _).2] at hTest
    have hSmall : ‖Q (0, y)‖ * ‖a y - v (y : UnitAddCircle)‖ ≤ B * ε :=
      mul_le_mul (hBound y) (hAError y) (norm_nonneg _) hB.le
    have hHalf : B * ε = 1 / 2 := by dsimp [ε]; field_simp [hB.ne']
    linarith [hTest.trans hSmall]
  obtain ⟨w, hw, hwPer, hwNZ, _, hwFix⟩ :=
    wannier_cylinder_projector_transport Q hQ hPer hIdem b hb hbPer hbFix hbNonzero
  let norm2 (p : ℝ × ℝ) : ℝ := ∑ i, ‖w p i‖ ^ 2
  have hPower (i : ι) : ContDiff ℝ 2 (fun p => ‖w p i‖ ^ 2) :=
    (contDiff_norm_sq ℂ).comp ((contDiff_pi.mp hw) i)
  have hNormC : ContDiff ℝ 2 norm2 := by
    unfold norm2
    exact ContDiff.sum fun i _ => hPower i
  have hNormPos (p : ℝ × ℝ) : 0 < norm2 p := by
    obtain ⟨i, hi⟩ : ∃ i, w p i ≠ 0 := by
      by_contra! hn
      exact hwNZ p (funext hn)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖w p j‖) (Finset.mem_univ i))
  let scale (p : ℝ × ℝ) : ℝ := (Real.sqrt (norm2 p))⁻¹
  have hScale : ContDiff ℝ 2 scale :=
    (hNormC.sqrt (fun p => (hNormPos p).ne')).inv (fun p => (Real.sqrt_pos.2 (hNormPos p)).ne')
  let u (i : ι) (p : ℝ × ℝ) : ℂ := (scale p : ℂ) * w p i
  refine ⟨u, fun i => (Complex.ofRealCLM.contDiff.comp hScale).mul (contDiff_pi.mp hw i),
    ?_, ?_, ?_⟩
  · intro i x
    have he : w (x, 1) = w (x, 0) := by simpa only [zero_add] using hwPer x 0
    simp only [u, scale, norm2, he]
  · intro p
    have hSquare : scale p ^ 2 * norm2 p = 1 := by
      rw [show scale p = (Real.sqrt (norm2 p))⁻¹ from rfl, inv_pow,
        Real.sq_sqrt (hNormPos p).le, inv_mul_cancel₀ (hNormPos p).ne']
    calc
      _ = ∑ i, (((scale p ^ 2 : ℝ) : ℂ) * ((‖w p i‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        simp only [u, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      _ = 1 := by
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
        change ((scale p ^ 2 * norm2 p : ℝ) : ℂ) = 1
        rw [hSquare, Complex.ofReal_one]
  · intro p hp
    change Q p ((scale p : ℂ) • w p) = (scale p : ℂ) • w p
    rw [map_smul, hwFix p hp]

/-- A finite-dimensional analytic rank-one periodic orthogonal projector
with zero trace-curvature flux has exponentially localized Wannier coefficients. -/
theorem wannier_rank_one_localization_from_projector_zero_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (wannierUnitCylinderProjector P) (1, 0) (0, 1) k) = 0) :
    ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  classical
  let E := ι → ℂ
  let M := wannierUnitCylinderProjector P
  let asCLM : Matrix ι ι ℂ →L[ℂ] (E →L[ℂ] E) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)
  let Q (p : ℝ × ℝ) : E →L[ℂ] E := asCLM (M p)
  let realPack (p : ℝ × ℝ) : Fin 2 → ℝ := ![2 * Real.pi * p.1, 2 * Real.pi * p.2]
  let pack (p : ℝ × ℝ) : Fin 2 → ℂ := fun j => realPack p j
  have hMPack (p : ℝ × ℝ) : M p = P (pack p) := by
    change P _ = P _
    apply congrArg P
    funext j
    fin_cases j <;> rfl
  have hPack : ContDiff ℝ 2 pack := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hSmooth : ContDiff ℝ 2 M := by
    change ContDiff ℝ 2 (fun p i j => M p i j)
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have ha : AnalyticAt ℂ (fun z => P z i j) (pack p) :=
      hAnalytic i j _ (hReal (realPack p))
    have hr : AnalyticAt ℝ (fun z => P z i j) (pack p) := ha.restrictScalars
    have hc : ContDiffAt ℝ 2 (fun q => P (pack q) i j) p :=
      hr.contDiffAt.comp p hPack.contDiffAt
    simpa only [← hMPack] using hc
  have hQ : ContDiff ℝ 2 Q := (asCLM.restrictScalars ℝ).contDiff.comp hSmooth
  have hQEval (p : ℝ × ℝ) (v : E) : Q p v = M p *ᵥ v := rfl
  have hMRank (p : ℝ × ℝ) : (M p).rank = 1 := by rw [hMPack]; exact hRank (realPack p)
  have hMIdem (p : ℝ × ℝ) : M p * M p = M p := by rw [hMPack]; exact hIdem (realPack p)
  have hQPer (x : ℝ) : Function.Periodic (fun y => Q (x, y)) 1 := by
    intro y
    have he : pack (x, y + 1) = Function.update (pack (x, y)) 1 (pack (x, y) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, realPack, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    change asCLM (M (x, y + 1)) = asCLM (M (x, y))
    rw [hMPack, hMPack, he, hPer]
  have hQIdem (p : ℝ × ℝ) (v : E) : Q p (Q p v) = Q p v := by
    simp only [hQEval, mulVec_mulVec, hMIdem]
  have hQNonzero (y : ℝ) : ∃ v, Q (0, y) v ≠ 0 := by
    by_contra! h
    have hZero : M (0, y) = 0 := by
      ext i j
      have hc := congrFun (h (Pi.single j 1)) i
      change (Q (0, y) (Pi.single j 1)) i = 0 at hc
      simpa only [hQEval, mulVec_single_one, col_apply, Matrix.zero_apply] using hc
    have hR := hMRank (0, y)
    rw [hZero, Matrix.rank_zero] at hR
    exact Nat.zero_ne_one hR
  have hQLine (y : ℝ) (v w : E) (hv : Q (0, y) v = v) (hw : Q (0, y) w = w)
      (hvn : v ≠ 0) : ∃ c : ℂ, w = c • v := by
    have hRange : Submodule.span ℂ {v} = (M (0, y)).mulVecLin.range := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨v, hv⟩
      · rw [finrank_range_mulVecLin, hMRank, finrank_span_singleton hvn]
    have hMem : w ∈ Submodule.span ℂ {v} := by
      rw [hRange]
      exact ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
    exact ⟨c, hc.symm⟩
  obtain ⟨u, hu, huPer, huNorm, hFixed⟩ :=
    wannier_rank_one_cylinder_projector_section Q hQ hQPer hQIdem hQNonzero hQLine
  have hHol (i j : ι) : DifferentiableOn ℂ (fun z => P z i j) s := by
    intro z hz
    exact ((hAnalytic i j) z hz).differentiableAt.differentiableWithinAt
  exact wannier_rank_one_localization_of_projector_flux P s hs hReal hHol hPer hIdem hRank
    hHerm hB hUpper u hu huNorm huPer hFixed hFlux

end Coelestis.SolidElectronic
