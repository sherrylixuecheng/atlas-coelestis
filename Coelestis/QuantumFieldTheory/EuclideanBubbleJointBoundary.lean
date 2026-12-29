import Coelestis.QuantumFieldTheory.EuclideanBubbleOneSidedValues
import Coelestis.QuantumFieldTheory.EuclideanBubbleRegulatorRemoval
import Mathlib.Topology.Order.ProjIcc

/-!
# Fixed-invariant joint regulator removal and bubble boundary limits (QF-32)

At a fixed real invariant, take the Pauli–Villars mass to positive infinity
and the vertical boundary width to zero from above in the product filter.
The zero-momentum-subtracted bubble has both complex boundary values in
this joint limit. Their common real part is the normalized physical log
modulus integral, and their difference is the physical cut coefficient
with the normalization of the four-dimensional Euclidean bubble.

The proof separates the finite-regulator boundary values using a reference
regulator below whose threshold the invariant lies. The uniform regulator
error on bounded invariant sets then gives the product-filter limit. The
mass-sum threshold is included. Varying the real invariant during the
limit and Lorentzian contour rotation are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Common real part after zero-momentum subtraction and regulator removal. -/
noncomputable def euclideanBubblePhysicalBoundaryReal (a b s : ℝ) : ℝ :=
  Real.pi ^ 2 * (bubbleInvariantBoundaryReal a b 0 - bubbleInvariantBoundaryReal a b s)

/-- Upper-minus-lower physical jump with the normalization of the Euclidean bubble. -/
noncomputable def euclideanBubblePhysicalJump (a b s : ℝ) : ℂ :=
  -((Real.pi : ℂ) ^ 2 * unequalBubbleDiscLimit a b s)

private theorem joint_den_re (a b s ε x : ℝ) :
    (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x).re = unequalBubbleDenominator a b s x := by
  simp only [bubbleInvariantDenominator, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold unequalBubbleDenominator
  ring

private theorem joint_log_real (a b s : ℝ)
    (hPos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator a b s x) :
    bubbleInvariantLog a b (s : ℂ) = (bubbleInvariantBoundaryReal a b s : ℂ) := by
  unfold bubbleInvariantLog bubbleInvariantBoundaryReal
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  have hD : bubbleInvariantDenominator a b (s : ℂ) x = (unequalBubbleDenominator a b s x : ℂ) := by
    apply Complex.ext
    · exact joint_den_re a b s 0 x
    · simp [bubbleInvariantDenominator, Complex.mul_im]
  rw [hD, abs_of_pos (hPos x hx), Complex.ofReal_log (hPos x hx).le]

private theorem joint_log_vertical_continuous (a b s : ℝ)
    (hPos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator a b s x) :
    Continuous (fun ε : ℝ ↦ bubbleInvariantLog a b (⟨s, ε⟩ : ℂ)) := by
  let u (x : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one x
  let f (ε x : ℝ) := bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) (u x)
  have hu : Continuous (fun x : ℝ ↦ (u x : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hf : Continuous (Function.uncurry f) := by
    have hz : Continuous (fun p : ℝ × ℝ ↦ (⟨s, p.1⟩ : ℂ)) := by
      have hEq (p : ℝ × ℝ) : (⟨s, p.1⟩ : ℂ) = (s : ℂ) + (p.1 : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      simp_rw [hEq]
      fun_prop
    simp only [f]
    unfold bubbleInvariantDenominator unequalBubbleDenominator
    fun_prop
  have hfLog : Continuous (Function.uncurry fun ε x : ℝ ↦ Complex.log (f ε x)) := by
    apply hf.clog
    intro p
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < (bubbleInvariantDenominator a b (⟨s, p.1⟩ : ℂ) (u p.2)).re
    rw [joint_den_re]
    exact hPos _ (u p.2).property
  have hi := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hfLog (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  convert hi using 1
  funext ε
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hU : (u x : ℝ) = x := by simp [u, projIcc_of_mem zero_le_one hx]
  simp only [f, hU]

private theorem joint_physical_edges (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let R := euclideanBubblePhysicalBoundaryReal a b s
    let J := euclideanBubblePhysicalJump a b s
    Tendsto (fun ε : ℝ ↦ euclideanBubbleZeroSubtracted a b (⟨s, ε⟩ : ℂ))
      (𝓝[>] 0) (𝓝 ((R : ℂ) + J / 2)) ∧
    Tendsto (fun ε : ℝ ↦ euclideanBubbleZeroSubtracted a b (⟨s, -ε⟩ : ℂ))
      (𝓝[>] 0) (𝓝 ((R : ℂ) - J / 2)) := by
  let M := |s| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hBelow : s ≤ (M + M) ^ 2 := by
    dsimp [M]
    nlinarith [sq_nonneg |s|, abs_nonneg s, le_abs_self s]
  have hPos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator M M s x := by
    intro x hx
    have hq₀ : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hq₁ : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hq := (mul_le_mul_of_nonneg_right (le_abs_self s) hq₀).trans
      (mul_le_mul_of_nonneg_left hq₁ (abs_nonneg s))
    unfold unequalBubbleDenominator
    dsimp [M]
    nlinarith [sq_nonneg |s|]
  have hZeroPos (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator m n 0 x := by
    intro x hx
    unfold unequalBubbleDenominator
    rw [mul_zero, sub_zero]
    rcases hx.1.eq_or_lt with hx₀ | hx₀
    · simpa [hx₀.symm] using sq_pos_of_pos hn
    · exact add_pos_of_pos_of_nonneg (mul_pos hx₀ (sq_pos_of_pos hm))
        (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg n))
  have hLog0 : bubbleInvariantLog a b 0 = (bubbleInvariantBoundaryReal a b 0 : ℂ) := by
    simpa only [Complex.ofReal_zero] using joint_log_real a b 0 (hZeroPos a b ha hb)
  have hRegS := joint_log_real M M s hPos
  have hCut : unequalBubbleDiscLimit M M s = 0 := by simp [unequalBubbleDiscLimit, hBelow]
  have hRegUp : Tendsto (fun ε : ℝ ↦ bubbleInvariantLog M M (⟨s, ε⟩ : ℂ))
      (𝓝[>] 0) (𝓝 (bubbleInvariantBoundaryReal M M s : ℂ)) := by
    have h := (joint_log_vertical_continuous M M s hPos).continuousAt (x := (0 : ℝ))
      |>.tendsto |>.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    change Tendsto _ (𝓝[>] 0) (𝓝 (bubbleInvariantLog M M (s : ℂ))) at h
    simpa only [hRegS] using h
  have hRegDown : Tendsto (fun ε : ℝ ↦ bubbleInvariantLog M M (⟨s, -ε⟩ : ℂ))
      (𝓝[>] 0) (𝓝 (bubbleInvariantBoundaryReal M M s : ℂ)) := by
    have h := (joint_log_vertical_continuous M M s hPos).comp continuous_neg
    have h := h.continuousAt (x := (0 : ℝ)) |>.tendsto
      |>.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simp only [Function.comp_def, neg_zero] at h
    change Tendsto _ (𝓝[>] 0) (𝓝 (bubbleInvariantLog M M (s : ℂ))) at h
    simpa only [hRegS] using h
  have hFixed := euclidean_bubble_pv_invariant_edges a b M s ha hb hM
  dsimp only at hFixed ⊢
  rw [hCut] at hFixed
  constructor
  · convert (hFixed.1.sub (hRegUp.const_mul ((Real.pi : ℂ) ^ 2))).add
      (tendsto_const_nhds (x := (Real.pi : ℂ) ^ 2 * bubbleInvariantLog a b 0)) using 1
    · funext ε
      unfold euclideanBubbleZeroSubtracted euclideanBubblePVAnalytic
      ring
    · congr 1
      simp only [euclideanBubblePhysicalBoundaryReal, euclideanBubblePhysicalJump,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, hLog0]
      ring
  · convert (hFixed.2.sub (hRegDown.const_mul ((Real.pi : ℂ) ^ 2))).add
      (tendsto_const_nhds (x := (Real.pi : ℂ) ^ 2 * bubbleInvariantLog a b 0)) using 1
    · funext ε
      unfold euclideanBubbleZeroSubtracted euclideanBubblePVAnalytic
      ring
    · congr 1
      simp only [euclideanBubblePhysicalBoundaryReal, euclideanBubblePhysicalJump,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, hLog0]
      ring

private theorem joint_of_physical_edge (a b : ℝ) (z : ℝ → ℂ) (L : ℂ)
    (hZ : ContinuousAt z 0)
    (hEdge : Tendsto (fun ε : ℝ ↦ euclideanBubbleZeroSubtracted a b (z ε)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (z p.2) -
      euclideanBubblePVAnalytic a b p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 L) := by
  let f : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝[>] 0
  let K := ‖z 0‖ + 1
  have hKNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖z ε‖ < K :=
    (hZ.norm.tendsto.eventually (Iio_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds
  have hPow : Tendsto (fun p : ℝ × ℝ ↦ p.1 ^ 2) f atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_fst
  have hInv : Tendsto (fun p : ℝ × ℝ ↦ (p.1 ^ 2)⁻¹) f (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hPow
  have hBound := hInv.const_mul (Real.pi ^ 2 * (3 / 8) * K)
  rw [mul_zero] at hBound
  let E (p : ℝ × ℝ) :=
    (euclideanBubblePVAnalytic a b p.1 (z p.2) - euclideanBubblePVAnalytic a b p.1 0) -
      euclideanBubbleZeroSubtracted a b (z p.2)
  have hE : Tendsto E f (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hBound
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ)),
      hPow.eventually_ge_atTop (K / 2), tendsto_snd.eventually hKNear] with p hM hM2 hz
    have hCoeff : 0 ≤ Real.pi ^ 2 * (3 / 8) := by positivity
    apply (euclidean_bubble_pv_zero_subtracted_error a b p.1 (z p.2) hM (by linarith)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz.le hCoeff)
      (inv_nonneg.mpr (sq_nonneg _))
  simpa only [E, Function.comp_def, sub_add_cancel, zero_add] using
    hE.add (hEdge.comp tendsto_snd)

set_option maxHeartbeats 600000 in
/-- The actual zero-subtracted regulated bubble has both physical boundary values
as joint limits at fixed real invariant, with no relation between the two rates. -/
theorem euclidean_bubble_pv_joint_edges (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let R := euclideanBubblePhysicalBoundaryReal a b s
    let J := euclideanBubblePhysicalJump a b s
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 ((R : ℂ) + J / 2)) ∧
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, -p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 ((R : ℂ) - J / 2)) := by
  dsimp only
  have hUp : Continuous (fun ε : ℝ ↦ (⟨s, ε⟩ : ℂ)) := by
    have hEq (ε : ℝ) : (⟨s, ε⟩ : ℂ) = (s : ℂ) + (ε : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    simp_rw [hEq]
    fun_prop
  have hDown : Continuous (fun ε : ℝ ↦ (⟨s, -ε⟩ : ℂ)) :=
    hUp.comp continuous_neg
  have hPhys := joint_physical_edges a b s ha hb
  constructor
  · exact joint_of_physical_edge a b (fun ε : ℝ ↦ (⟨s, ε⟩ : ℂ)) _ hUp.continuousAt hPhys.1
  · exact joint_of_physical_edge a b (fun ε : ℝ ↦ (⟨s, -ε⟩ : ℂ)) _ hDown.continuousAt hPhys.2

/-- In the same joint limit, the upper-minus-lower discontinuity is the physical
cut alone. The cut coefficient includes zero at the mass-sum threshold. -/
theorem euclidean_bubble_pv_joint_physical_jump (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 (⟨s, -p.2⟩ : ℂ)) (atTop ×ˢ 𝓝[>] 0)
      (𝓝 (euclideanBubblePhysicalJump a b s)) := by
  have h := euclidean_bubble_pv_joint_edges a b s ha hb
  dsimp only at h
  convert h.1.sub h.2 using 1
  · funext p
    ring
  · congr 1
    ring

end Coelestis.QuantumFieldTheory
