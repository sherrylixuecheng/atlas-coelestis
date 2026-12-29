import Coelestis.SolidElectronic.WannierIntrinsicLocalization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-!
# BS-15 · Local spectral contours and the periodic analytic projector

Local Riesz projections for the same real band agree on overlaps of balls
centered at real momenta. The identity theorem is applied on the complex line
from the real part of an overlap point to that point. The glued extension has
the required reciprocal periodicity.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
The real-sector uniqueness argument uses the identity theorem for analytic
functions. Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Metric Set Filter
open scoped Topology

/-- Real occupied projection defined by a finite selected set of orthonormal
eigenvectors. This definition uses only the real eigenspaces. -/
noncomputable def wannierRealOccupiedProjector {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) (C : Finset ι) : E →L[ℂ] E :=
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  W.starProjection

private abbrev RealMomentum := Fin 3 → ℝ
private abbrev ComplexMomentum := Fin 3 → ℂ

private def realMomentumEmbedding (x : RealMomentum) : ComplexMomentum := fun i => x i

private lemma embed_add (x y : RealMomentum) :
    realMomentumEmbedding (x + y) = realMomentumEmbedding x + realMomentumEmbedding y := by
  funext i
  exact Complex.ofReal_add _ _

private lemma embed_sub (x y : RealMomentum) :
    realMomentumEmbedding (x - y) = realMomentumEmbedding x - realMomentumEmbedding y := by
  funext i
  exact Complex.ofReal_sub _ _

private lemma ball_contains_real_part {x : RealMomentum} {r : ℝ} {z : ComplexMomentum}
    (hz : z ∈ ball (realMomentumEmbedding x) r) :
    realMomentumEmbedding (fun j => (z j).re) ∈ ball (realMomentumEmbedding x) r := by
  rw [mem_ball_iff_norm] at hz ⊢
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  refine (pi_norm_lt_iff hr).mpr fun i => ?_
  have hi := (pi_norm_lt_iff hr).mp hz i
  change ‖((z i).re : ℂ) - (x i : ℂ)‖ < r
  rw [← Complex.ofReal_sub, Complex.norm_real]
  have hRe : ‖(z i - (x i : ℂ)).re‖ ≤ ‖z i - (x i : ℂ)‖ :=
    RCLike.norm_re_le_norm (z i - (x i : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hRe
  exact hRe.trans_lt hi

private lemma analytic_agree_real_balls {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f g : ComplexMomentum → F) (x y : RealMomentum) (r s : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball (realMomentumEmbedding x) r))
    (hg : AnalyticOnNhd ℂ g (ball (realMomentumEmbedding y) s))
    (hReal : ∀ u : RealMomentum, realMomentumEmbedding u ∈ ball (realMomentumEmbedding x) r →
      realMomentumEmbedding u ∈ ball (realMomentumEmbedding y) s →
      f (realMomentumEmbedding u) = g (realMomentumEmbedding u)) :
    EqOn f g (ball (realMomentumEmbedding x) r ∩ ball (realMomentumEmbedding y) s) := by
  intro z hz
  let reZ := realMomentumEmbedding (fun i => (z i).re)
  let imZ := realMomentumEmbedding (fun i => (z i).im)
  let L : ℂ →L[ℂ] ComplexMomentum := (1 : ℂ →L[ℂ] ℂ).smulRight imZ
  let line (w : ℂ) := reZ + L w
  let U := line ⁻¹' (ball (realMomentumEmbedding x) r ∩ ball (realMomentumEmbedding y) s)
  have hLine (w : ℂ) : AnalyticAt ℂ line w := analyticAt_const.add (L.analyticAt w)
  have hZeroLine : line 0 = reZ := by simp [line]
  have hILine : line Complex.I = z := by
    funext j
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  have h0 : (0 : ℂ) ∈ U := by
    change line 0 ∈ ball (realMomentumEmbedding x) r ∩ ball (realMomentumEmbedding y) s
    rw [hZeroLine]
    exact ⟨ball_contains_real_part hz.1, ball_contains_real_part hz.2⟩
  have hI : Complex.I ∈ U := by
    change line Complex.I ∈
      ball (realMomentumEmbedding x) r ∩ ball (realMomentumEmbedding y) s
    rwa [hILine]
  have hOpen : IsOpen U :=
    (isOpen_ball.inter isOpen_ball).preimage (continuous_const.add L.continuous)
  have hConvex : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] ComplexMomentum :=
      AffineMap.const ℝ ℂ reZ + (L.restrictScalars ℝ).toLinearMap.toAffineMap
    exact Convex.affine_preimage A ((convex_ball _ _).inter (convex_ball _ _))
  have hF : AnalyticOnNhd ℂ (f ∘ line) U := fun w hw => (hf _ hw.1).comp (hLine w)
  have hG : AnalyticOnNhd ℂ (g ∘ line) U := fun w hw => (hg _ hw.2).comp (hLine w)
  have hRealLine (a : ℝ) :
      line (a : ℂ) = realMomentumEmbedding (fun j => (z j).re + a * (z j).im) := by
    funext j
    change ((z j).re : ℂ) + (a : ℂ) * ((z j).im : ℂ) =
      (((z j).re + a * (z j).im : ℝ) : ℂ)
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hOpen (0 : ℂ) h0
  have hAccum : (0 : ℂ) ∈ closure ({w | (f ∘ line) w = (g ∘ line) w} \ {0}) := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    let a := min ε δ / 2
    have ha : 0 < a := div_pos (lt_min hε hδ) (by norm_num)
    have haε : a < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
    have haδ : a < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
    have hDist : dist (0 : ℂ) (a : ℂ) = a := by
      rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hm : (a : ℂ) ∈ U := hδU (by rw [mem_ball, dist_comm, hDist]; exact haδ)
    refine ⟨(a : ℂ), ⟨?_, ?_⟩, by rw [hDist]; exact haε⟩
    · change f (line (a : ℂ)) = g (line (a : ℂ))
      have hm' : line (a : ℂ) ∈
          ball (realMomentumEmbedding x) r ∩ ball (realMomentumEmbedding y) s := hm
      rw [hRealLine] at hm' ⊢
      exact hReal _ hm'.1 hm'.2
    · simpa only [mem_singleton_iff, Complex.ofReal_eq_zero] using ha.ne'
  have h := hF.eqOn_of_preconnected_of_mem_closure hG hConvex.isPreconnected h0 hAccum hI
  change f (line Complex.I) = g (line Complex.I) at h
  rwa [hILine] at h

private structure RealAnalyticBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : RealMomentum → F) where
  center : RealMomentum
  radius : ℝ
  value : ComplexMomentum → F
  analytic : AnalyticOnNhd ℂ value (ball (realMomentumEmbedding center) radius)
  agrees : ∀ x : RealMomentum, realMomentumEmbedding x ∈ ball (realMomentumEmbedding center) radius →
    value (realMomentumEmbedding x) = p x

private lemma shifted_ball_mem (x t : RealMomentum) (r : ℝ) (z : ComplexMomentum) :
    z + realMomentumEmbedding t ∈ ball (realMomentumEmbedding (x + t)) r ↔
      z ∈ ball (realMomentumEmbedding x) r := by
  rw [embed_add, mem_ball_iff_norm, mem_ball_iff_norm]
  rw [show z + realMomentumEmbedding t - (realMomentumEmbedding x + realMomentumEmbedding t) =
    z - realMomentumEmbedding x by abel]

private def RealAnalyticBall.translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : RealMomentum → F} (C : RealAnalyticBall p) (t : RealMomentum)
    (ht : Function.Periodic p t) : RealAnalyticBall p where
  center := C.center + t
  radius := C.radius
  value := fun z => C.value (z - realMomentumEmbedding t)
  analytic := by
    intro z hz
    have hh := (shifted_ball_mem C.center t C.radius (z - realMomentumEmbedding t)).mp
      (by rwa [sub_add_cancel])
    have hTranslate := (C.analytic _ hh).comp_sub (realMomentumEmbedding t)
    rwa [sub_add_cancel] at hTranslate
  agrees := by
    intro x hx
    have hh := (shifted_ball_mem C.center t C.radius (realMomentumEmbedding x -
      realMomentumEmbedding t)).mp (by rwa [sub_add_cancel])
    rw [← embed_sub] at hh ⊢
    rw [C.agrees _ hh]
    have h := ht (x - t)
    rw [sub_add_cancel] at h
    exact h.symm

/-- Analytic extensions on real-centered balls glue uniquely on overlaps.
If the real family is reciprocal-periodic, the glued family can be chosen
periodic on all complex momenta and analytic on an open neighborhood of the
real slice. -/
theorem wannier_glue_periodic_analytic_real_balls {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : (Fin 3 → ℝ) → F) (a : Fin 3 → (Fin 3 → ℝ))
    (hPeriod : ∀ j, Function.Periodic p (a j))
    (hLocal : ∀ x : Fin 3 → ℝ, ∃ r : ℝ, 0 < r ∧ ∃ f : (Fin 3 → ℂ) → F,
      AnalyticOnNhd ℂ f (ball (fun i => (x i : ℂ)) r) ∧
      ∀ y : Fin 3 → ℝ, (fun i => (y i : ℂ)) ∈ ball (fun i => (x i : ℂ)) r →
        f (fun i => (y i : ℂ)) = p y) :
    ∃ (Q : (Fin 3 → ℂ) → F) (t : Set (Fin 3 → ℂ)), IsOpen t ∧
      (∀ x : Fin 3 → ℝ, (fun i => (x i : ℂ)) ∈ t) ∧
      AnalyticOnNhd ℂ Q t ∧
      (∀ j, Function.Periodic Q (fun i => (a j i : ℂ))) ∧
      (∀ x : Fin 3 → ℝ, Q (fun i => (x i : ℂ)) = p x) := by
  classical
  let s : Set ComplexMomentum := {z | ∃ C : RealAnalyticBall p,
    z ∈ ball (realMomentumEmbedding C.center) C.radius}
  let Q (z : ComplexMomentum) : F := if hz : z ∈ s then (Classical.choose hz).value z else 0
  have hValue (C : RealAnalyticBall p) (z : ComplexMomentum)
      (hz : z ∈ ball (realMomentumEmbedding C.center) C.radius) : Q z = C.value z := by
    have hs : z ∈ s := ⟨C, hz⟩
    rw [show Q z = (Classical.choose hs).value z from dif_pos hs]
    let D := Classical.choose hs
    exact analytic_agree_real_balls D.value C.value D.center C.center D.radius C.radius
      D.analytic C.analytic (fun x hx hy => (D.agrees x hx).trans (C.agrees x hy).symm)
      ⟨Classical.choose_spec hs, hz⟩
  have hOpen : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨C, hz⟩
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => ⟨C, hy⟩
  have hReal (x : RealMomentum) : realMomentumEmbedding x ∈ s := by
    obtain ⟨r, hr, f, hf, hEq⟩ := hLocal x
    exact ⟨⟨x, r, f, hf, hEq⟩, mem_ball_self hr⟩
  refine ⟨Q, s, hOpen, hReal, ?_, ?_, ?_⟩
  · rintro z ⟨C, hz⟩
    apply (C.analytic z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hValue C w hw).symm
  · intro j z
    change Q (z + realMomentumEmbedding (a j)) = Q z
    by_cases hz : z ∈ s
    · obtain ⟨C, hC⟩ := hz
      let D := C.translate (a j) (hPeriod j)
      have hD := (shifted_ball_mem C.center (a j) C.radius z).mpr hC
      rw [hValue D _ hD, hValue C z hC]
      change C.value (z + realMomentumEmbedding (a j) - realMomentumEmbedding (a j)) = _
      rw [add_sub_cancel_right]
    · have hzn : z + realMomentumEmbedding (a j) ∉ s := by
        rintro ⟨D, hD⟩
        have hNeg : Function.Periodic p (-a j) := by
          intro x
          have h := hPeriod j (x + -a j)
          rw [show x + -a j + a j = x by abel] at h
          exact h.symm
        let C := D.translate (-a j) hNeg
        have hh := (shifted_ball_mem D.center (-a j) D.radius
          (z + realMomentumEmbedding (a j))).mpr hD
        have he : z + realMomentumEmbedding (a j) + realMomentumEmbedding (-a j) = z := by
          rw [add_assoc, ← embed_add, add_neg_cancel]
          have hZero : realMomentumEmbedding 0 = 0 := funext fun i => Complex.ofReal_zero
          rw [hZero, add_zero]
        rw [he] at hh
        exact hz ⟨C, hh⟩
      simp only [Q, dif_neg hz, dif_neg hzn]
  · intro x
    obtain ⟨C, hC⟩ := hReal x
    exact (hValue C _ hC).trans (C.agrees x hC)

private lemma riesz_eq_real_occupied {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (C : Finset ι) (hC : ∀ i, i ∈ C ↔ (eig i : ℂ) ∈ ball c R) :
    wannierGraphRiesz J H c R = wannierRealOccupiedProjector b C := by
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let P := wannierGraphRiesz J H c R
  obtain ⟨hPP, hSelf, hRange, _⟩ :=
    wannier_graph_riesz_hilbert_eigencluster J H c hR hRes b u eig hJ hEig C hC
  change P * P = P at hPP
  change IsSelfAdjoint P at hSelf
  change P.toLinearMap.range = W at hRange
  have hCom := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf
  change P = W.starProjection
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hRange]
    exact ⟨v, rfl⟩
  · intro w hw
    rw [← hRange] at hw
    obtain ⟨a, rfl⟩ := hw
    have hFixed : P (P a) = P a := congrArg (fun L : E →L[ℂ] E => L a) hPP
    have h := hCom v (P a)
    change inner ℂ (P v) (P a) = inner ℂ v (P (P a)) at h
    change inner ℂ (v - P v) (P a) = 0
    rw [inner_sub_left, h, hFixed, sub_self]

private lemma conjugation_fiber {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P U : E →L[ℂ] E) (hP : P * P = P) (hHerm : IsSelfAdjoint P)
    (hU : IsUnit U) (hUStar : star U = Ring.inverse U) :
    let Q := U * P * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Module.finrank ℂ Q.toLinearMap.range = Module.finrank ℂ P.toLinearMap.range := by
  intro Q
  let B := Ring.inverse U
  have hBU : B * U = 1 := Ring.inverse_mul_cancel U hU
  have hQ : Q * Q = Q := by
    calc
      _ = U * P * (B * U) * P * B := by dsimp only [Q]; noncomm_ring
      _ = _ := by rw [hBU, mul_one, mul_assoc U P P, hP] <;> rfl
  have hBStar : star B = U := by
    change star (Ring.inverse U) = U
    rw [← hUStar, star_star]
  have hAdj : IsSelfAdjoint Q := by
    change star (U * P * B) = U * P * B
    simpa only [star_mul, hBStar, hHerm.star_eq, hUStar, mul_assoc, B]
  have hBack : (P * B).comp (U * P) = P := by
    change (P * B) * (U * P) = P
    calc
      _ = P * (B * U) * P := by noncomm_ring
      _ = _ := by rw [hBU, mul_one, hP]
  have hForward : (U * P).comp (P * B) = Q := by
    change (U * P) * (P * B) = Q
    calc
      _ = U * (P * P) * B := by noncomm_ring
      _ = _ := by rw [hP] <;> rfl
  exact ⟨hQ, hAdj,
    (wannier_compressed_ranges_finrank_eq P Q (U * P) (P * B) hP hQ hBack hForward).symm⟩

private lemma reciprocal_update_as_add (z : ComplexMomentum) (k : Fin 3) :
    Function.update z k (z k + 2 * Real.pi) =
      z + realMomentumEmbedding (Pi.single k (2 * Real.pi)) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [realMomentumEmbedding]
  · simp [realMomentumEmbedding, Function.update_of_ne hi, Pi.single_eq_of_ne hi]

private lemma graph_invertible_after_transport {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A A' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hA : ∀ v, A' (S v) = T (A v)) (hInv : WannierGraphInvertible A) :
    WannierGraphInvertible A' := by
  obtain ⟨B, hBA, hAB⟩ := hInv
  let B' := T.arrowCongr S B
  refine ⟨B', ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have hv := hA (S.symm v)
    rw [S.apply_symm_apply] at hv
    have hv' : B (A (S.symm v)) = S.symm v :=
      DFunLike.congr_fun hBA (S.symm v)
    change S (B (T.symm (A' v))) = v
    rw [hv, T.symm_apply_apply, hv', S.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro v
    have hv : A (B (T.symm v)) = T.symm v := DFunLike.congr_fun hAB (T.symm v)
    change A' (S (B (T.symm v))) = v
    rw [hA, hv, T.apply_symm_apply]

private lemma eigenvalue_mem_graph_family {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w : ℂ) (hRes : WannierGraphInvertible (w • J - H))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (v : D) (e : ℝ) (hv : J v ≠ 0) (hV : H v = (e : ℂ) • J v) :
    e ∈ range eig := by
  obtain ⟨B, hB, _⟩ := hRes
  let A := w • J - H
  let R := J.comp B
  have hAction (q : D) (d : ℝ) (hq : J q ≠ 0) (hEq : H q = (d : ℂ) • J q) :
      R (J q) = (w - (d : ℂ))⁻¹ • J q := by
    have hAq : A q = (w - (d : ℂ)) • J q := by
      change w • J q - H q = _
      rw [hEq, sub_smul]
    have hInv : B (A q) = q := DFunLike.congr_fun hB q
    have hScalar : w - (d : ℂ) ≠ 0 := by
      intro h
      rw [hAq, h, zero_smul, map_zero] at hInv
      exact hq (by rw [← hInv, map_zero])
    have hBack : R (A q) = J q := congrArg J hInv
    rw [hAq, map_smul] at hBack
    calc
      R (J q) = (w - (d : ℂ))⁻¹ • ((w - (d : ℂ)) • R (J q)) := by
        rw [smul_smul, inv_mul_cancel₀ hScalar, one_smul]
      _ = _ := by rw [hBack]
  have hBAction (i : ι) : R (b i) = (w - (eig i : ℂ))⁻¹ • b i := by
    have hi : J (u i) ≠ 0 := by rw [hJ]; exact b.orthonormal.ne_zero i
    have he : H (u i) = (eig i : ℂ) • J (u i) := by rw [hJ]; exact hEig i
    simpa only [hJ] using hAction (u i) (eig i) hi he
  have hCoefficient : ∃ i, inner ℂ (b i) (J v) ≠ 0 := by
    classical
    by_contra! h
    apply hv
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, map_zero, lp.coeFn_zero]
    exact h i
  obtain ⟨i, hi⟩ := hCoefficient
  let L := innerSL ℂ (b i)
  have hPair : L.comp R = (w - (eig i : ℂ))⁻¹ • L := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨j, rfl⟩
    change L (R (b j)) = (w - (eig i : ℂ))⁻¹ • L (b j)
    rw [hBAction, map_smul]
    by_cases hij : i = j
    · subst j
      rfl
    · have hz : L (b j) = 0 := b.orthonormal.inner_eq_zero hij
      rw [hz, smul_zero, smul_zero]
  have hAt := DFunLike.congr_fun hPair (J v)
  change L (R (J v)) = (w - (eig i : ℂ))⁻¹ * L (J v) at hAt
  rw [hAction v e hv hV, map_smul] at hAt
  change (w - (e : ℂ))⁻¹ * L (J v) = (w - (eig i : ℂ))⁻¹ * L (J v) at hAt
  have hScalar := mul_right_cancel₀ (show L (J v) ≠ 0 from hi) hAt
  have hDiff := inv_injective hScalar
  have hEigComplex : (eig i : ℂ) = (e : ℂ) := by linear_combination hDiff
  exact ⟨i, by exact_mod_cast hEigComplex⟩

/-- Local graph-domain resolvent circles selecting one real spectral cluster
suffice for the intrinsic Wannier localization criterion. A fixed real energy
selection identifies the occupied cluster without matching eigenvector labels.
Graph covariance transports real eigenvalues and the local Riesz projector.
The Bloch trivialization then gives periodicity. Contour centers and radii
may vary. -/
theorem wannier_local_graph_contours_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ z j v,
      H (Function.update z j (z j + 2 * Real.pi)) (S j v) = T j (H z v))
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
      star (U z) = Ring.inverse (U z))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ) (C : (Fin 3 → ℝ) → Finset ι)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (hRank : ∀ x, (C x).card = r + 1)
    (occupiedEnergies : Set ℝ)
    (hSelect : ∀ x i, i ∈ C x ↔ eig x i ∈ occupiedEnergies)
    (hLocal : ∀ x : Fin 3 → ℝ, ∃ (c : ℂ) (R δ : ℝ), 0 < R ∧ 0 < δ ∧
      (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H (fun i => (x i : ℂ)))) ∧
      ∀ y : Fin 3 → ℝ, (fun i => (y i : ℂ)) ∈ ball (fun i => (x i : ℂ)) δ →
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R) :
    let p (x : Fin 3 → ℝ) :=
      let z := fun i => (x i : ℂ)
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    ∃ (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t ∧ Q (fun j => (x j : ℂ)) = p x) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro p
  let a (j : Fin 3) : Fin 3 → ℝ := Pi.single j (2 * Real.pi)
  have hPeriod (j : Fin 3) : Function.Periodic p (a j) := by
    intro x
    let y := x + a j
    let z := realMomentumEmbedding x
    let z' := realMomentumEmbedding y
    have hShift : Function.update z j (z j + 2 * Real.pi) = z' := by
      rw [reciprocal_update_as_add]
      exact (embed_add x (a j)).symm
    obtain ⟨c, R, δ, hR, hδ, hRes, hSelected⟩ := hLocal x
    have hCX := hSelected x (mem_ball_self hδ)
    have hHCov (v : D) : H z' (S j v) = T j (H z v) := by
      rw [← hShift]
      exact hCov z j v
    have hSpectrum (i : ι) : eig y i ∈ range (eig x) := by
      let v := (S j).symm (u y i)
      have hSv : S j v = u y i := (S j).apply_symm_apply _
      have hJv : T j (J v) = b y i := by
        rw [← hInc j v, hSv]
        exact hJ y i
      have hn : J v ≠ 0 := by
        intro hZero
        rw [hZero, map_zero] at hJv
        exact ((b y).orthonormal.ne_zero i) hJv.symm
      have hEigen : H z v = (eig y i : ℂ) • J v := by
        apply (T j).injective
        rw [map_smul, hJv, ← hHCov v, hSv]
        exact hEig y i
      let w := circleMap c R 0
      exact eigenvalue_mem_graph_family J (H z) w (hRes w (circleMap_mem_sphere c hR.le 0))
        (b x) (u x) (eig x) (hJ x) (hEig x) v (eig y i) hn hEigen
    have hCY (i : ι) : i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R := by
      obtain ⟨l, hE⟩ := hSpectrum i
      rw [hSelect, ← hE, ← hSelect x l]
      exact hCX l
    have hRes' (w : ℂ) (hw : w ∈ sphere c R) :
        WannierGraphInvertible (w • J - H z') := by
      apply graph_invertible_after_transport (w • J - H z) (w • J - H z') (S j) (T j)
      · intro v
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          hInc, hHCov, map_sub, map_smul]
      · exact hRes w hw
    have hPX := riesz_eq_real_occupied J (H z) c hR hRes (b x) (u x) (eig x)
      (hJ x) (hEig x) (C x) hCX
    have hPY := riesz_eq_real_occupied J (H z') c hR hRes' (b y) (u y) (eig y)
      (hJ y) (hEig y) (C y) hCY
    let A := (T j).toContinuousLinearMap
    let B := (T j).symm.toContinuousLinearMap
    have hBA : B * A = 1 := by
      apply ContinuousLinearMap.ext
      exact (T j).symm_apply_apply
    have hConj : wannierGraphRiesz J (H z') c R =
        A * wannierGraphRiesz J (H z) c R * B := by
      rw [wannier_graph_riesz_covariance J (H z) (H z') (S j) (T j) (hInc j) hHCov c hR.le] <;> rfl
    have hTwist : U z' * A = U z := by
      rw [← hShift]
      exact hTriv z j
    have hRight : U z' * (A * Ring.inverse (U z)) = 1 := by
      rw [← mul_assoc, hTwist, Ring.mul_inverse_cancel _ (hUnit z)]
    have hInverse : Ring.inverse (U z') = A * Ring.inverse (U z) := by
      have h := congrArg (fun L : E →L[ℂ] E => Ring.inverse (U z') * L) hRight
      rw [← mul_assoc, Ring.inverse_mul_cancel _ (hUnit z'), one_mul, mul_one] at h
      exact h.symm
    change U z' * wannierRealOccupiedProjector (b y) (C y) * Ring.inverse (U z') =
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    rw [← hPX, ← hPY, hConj, hInverse]
    calc
      _ = (U z' * A) * wannierGraphRiesz J (H z) c R * ((B * A) * Ring.inverse (U z)) := by
        noncomm_ring
      _ = _ := by rw [hBA, hTwist, one_mul]
  have hLocal' (x : RealMomentum) : ∃ δ : ℝ, 0 < δ ∧ ∃ f : ComplexMomentum → E →L[ℂ] E,
      AnalyticOnNhd ℂ f (ball (realMomentumEmbedding x) δ) ∧
      ∀ y : RealMomentum, realMomentumEmbedding y ∈ ball (realMomentumEmbedding x) δ →
        f (realMomentumEmbedding y) = p y := by
    obtain ⟨c, R, δ, hR, hδ, hRes, hSelected⟩ := hLocal x
    let V := {K : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - K)}
    let S := H ⁻¹' V
    obtain ⟨hV, hProj⟩ := wannier_graph_riesz_analytic J c hR
    have hS : IsOpen S := hV.preimage (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt)
    obtain ⟨η, hη, hSmall⟩ := Metric.isOpen_iff.mp hS (realMomentumEmbedding x) hRes
    let G (z : ComplexMomentum) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    have hIn (z : ComplexMomentum) (hz : z ∈ ball (realMomentumEmbedding x) (min δ η)) :
        z ∈ S := hSmall ((ball_subset_ball (min_le_right δ η)) hz)
    refine ⟨min δ η, lt_min hδ hη, G, ?_, ?_⟩
    · intro z hz
      have hInv : AnalyticAt ℂ Ring.inverse (U z) := by
        simpa only [IsUnit.unit_spec] using
          (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) (hUnit z).unit)
      exact ((hU z).mul ((hProj (H z) (hIn _ hz)).comp (hH z))).mul (hInv.comp (hU z))
    · intro y hy
      have hEqual := riesz_eq_real_occupied J (H (realMomentumEmbedding y)) c hR (hIn _ hy)
        (b y) (u y) (eig y) (hJ y) (hEig y) (C y)
        (hSelected y ((ball_subset_ball (min_le_left δ η)) hy))
      change U (realMomentumEmbedding y) * wannierGraphRiesz J (H (realMomentumEmbedding y)) c R *
        Ring.inverse (U (realMomentumEmbedding y)) = p y
      rw [hEqual] <;> rfl
  obtain ⟨Q, t, ht, hReal, hQ, hPeriodic, hRealEq⟩ :=
    wannier_glue_periodic_analytic_real_balls p a hPeriod hLocal'
  have hPer (z : ComplexMomentum) (k : Fin 3) :
      Q (Function.update z k (z k + 2 * Real.pi)) = Q z := by
    rw [reciprocal_update_as_add]
    exact hPeriodic k z
  have hFiber (x : Fin 3 → ℝ) : let z := fun i => (x i : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    let z := realMomentumEmbedding x
    obtain ⟨c, R, δ, hR, hδ, hRes, hSelected⟩ := hLocal x
    have hC := hSelected x (mem_ball_self hδ)
    have hSpectral := wannier_graph_riesz_hilbert_eigencluster J (H z) c hR hRes
      (b x) (u x) (eig x) (hJ x) (hEig x) (C x) hC
    have hEq := riesz_eq_real_occupied J (H z) c hR hRes (b x) (u x) (eig x)
      (hJ x) (hEig x) (C x) hC
    obtain ⟨hId, hAdj, hFin⟩ :=
      conjugation_fiber (wannierGraphRiesz J (H z) c R) (U z) hSpectral.1 hSpectral.2.1
        (hUnit z) (hUnitary x)
    change Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1
    have hQEq : Q z = U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z) := by
      rw [hEq]
      exact hRealEq x
    rw [hQEq]
    exact ⟨hId, hAdj, hFin.trans (hSpectral.2.2.2.trans (hRank x))⟩
  exact ⟨Q, t, ht, hQ, hPer, fun x => ⟨hReal x, hRealEq x⟩,
    wannier_hilbert_intrinsic_localization_iff_flux_zero Q t ht hReal hQ hPer hFiber⟩

end Coelestis.SolidElectronic
