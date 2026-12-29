import Coelestis.QuantumFieldTheory.SchwingerLorentzianGreenHilbertSchmidt

/-!
# Fixed-boundary resolvent identity for the switched Dirac block

Keep the incoming positive row and the outgoing negative row fixed
when changing the bulk slope. In the unperturbed frame, the two
homogeneous branches of a perturbed Green column obey a forced
equation. Their common principal jump yields the resolvent identity
through an explicit integral of the slope perturbation.

This is the local differential ingredient of the semi-separable
Dirac determinant reduction. Gesztesy and Makarov,
arXiv:math/0312267, give the corresponding integral-operator setting.
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Interval Matrix BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- The bounded-time change of the Dirac generator from changing its
slope, on the time interval in which the field acts. -/
def schwingerDiracSlopePerturbation (δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-I * ((δ * t : ℝ) : ℂ), 0; 0, I * ((δ * t : ℝ) : ℂ)]

private theorem schwinger_dirac_piecewise_primitive
    (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (L R dL dR : ℝ → ℂ) (hL : ∀ q, HasDerivAt L (dL q) q)
    (hR : ∀ q, HasDerivAt R (dR q) q)
    (hcL : Continuous dL) (hcR : Continuous dR) :
    let F := fun q => if s ≤ q then dR q else dL q
    IntervalIntegrable F volume 0 t ∧
    (if s ≤ t then R t else L t) =
      L 0 + (if s ≤ t then R s - L s else 0) + ∫ q in 0..t, F q := by
  dsimp only
  let F (q : ℝ) := if s ≤ q then dR q else dL q
  have hFTC₁ (a b : ℝ) : (∫ q in a..b, dL q) = L b - L a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hL q) (hcL.intervalIntegrable _ _)
  have hFTC₂ (a b : ℝ) : (∫ q in a..b, dR q) = R b - R a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hR q) (hcR.intervalIntegrable _ _)
  have hLeft (z : ℝ) (hz : 0 ≤ z) (hzs : z ≤ s) : EqOn dL F (Set.uIoo 0 z) := by
    intro q hq
    rw [Set.uIoo_of_le hz] at hq
    exact (if_neg (not_le.mpr (hq.2.trans_le hzs))).symm
  by_cases h : s ≤ t
  · have hLInt : IntervalIntegrable F volume 0 s :=
      (hcL.intervalIntegrable 0 s).congr_uIoo (hLeft s hs.le le_rfl)
    have hRight : EqOn dR F (Set.uIoo s t) := by
      intro q hq
      rw [Set.uIoo_of_le h] at hq
      exact (if_pos hq.1.le).symm
    have hRInt : IntervalIntegrable F volume s t :=
      (hcR.intervalIntegrable s t).congr_uIoo hRight
    have h₁ := intervalIntegral.integral_congr_uIoo (μ := volume) (hLeft s hs.le le_rfl)
    have h₂ := intervalIntegral.integral_congr_uIoo (μ := volume) hRight
    rw [hFTC₁] at h₁
    rw [hFTC₂] at h₂
    refine ⟨hLInt.trans hRInt, ?_⟩
    simp only [if_pos h]
    rw [← intervalIntegral.integral_add_adjacent_intervals hLInt hRInt, ← h₁, ← h₂]
    abel
  · have hEq := hLeft t ht (le_of_lt (not_le.mp h))
    refine ⟨(hcL.intervalIntegrable 0 t).congr_uIoo hEq, ?_⟩
    simp only [if_neg h, add_zero]
    rw [← intervalIntegral.integral_congr_uIoo (μ := volume) hEq, hFTC₁]
    abel

private theorem schwinger_dirac_mix_frame_derivatives
    (b₀ b₁ k M : ℝ) (u v x y : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u v) (h₁ : IsSchwingerDiracMode b₁ k M x y)
    (t : ℝ) :
    let F := -I * ((((b₁ - b₀) * t : ℝ)) : ℂ) * x t
    let G := I * ((((b₁ - b₀) * t : ℝ)) : ℂ) * y t
    HasDerivAt (fun r => (schwingerDiracFrameCoordinates (u r) (v r) (x r) (y r)).1)
      (schwingerDiracFrameCoordinates (u t) (v t) F G).1 t ∧
    HasDerivAt (fun r => (schwingerDiracFrameCoordinates (u r) (v r) (x r) (y r)).2)
      (schwingerDiracFrameCoordinates (u t) (v t) F G).2 t := by
  obtain ⟨hu, hv⟩ := h₀ t
  obtain ⟨hx, hy⟩ := h₁ t
  refine ⟨((hu.star.mul hx).add (hv.star.mul hy)).congr_deriv ?_,
    ((hv.neg.mul hx).add (hu.mul hy)).congr_deriv ?_⟩
  · simp only [schwingerDiracFrameCoordinates, Complex.star_def, map_neg, map_add,
      map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [schwingerDiracFrameCoordinates, Pi.neg_apply]
    push_cast
    ring

private theorem schwinger_dirac_frame_linear_column (b k M : ℝ) (u v : ℝ → ℂ)
    (h : IsSchwingerDiracMode b k M u v) (a c : ℂ) :
    IsSchwingerDiracMode b k M (fun t => u t * a - star (v t) * c)
      (fun t => v t * a + star (u t) * c) := by
  intro t
  obtain ⟨hu, hv⟩ := h t
  refine ⟨((hu.mul_const a).sub (hv.star.mul_const c)).congr_deriv ?_,
    ((hv.mul_const a).add (hu.star.mul_const c)).congr_deriv ?_⟩ <;>
    simp only [Complex.star_def, map_neg, map_add, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal] <;> ring

private theorem schwinger_dirac_frame_reconstruct
    (u v x y : ℂ) (hNorm : Complex.normSq u + Complex.normSq v = 1) :
    let a := (schwingerDiracFrameCoordinates u v x y).1
    let c := (schwingerDiracFrameCoordinates u v x y).2
    (u * a - star v * c, v * a + star u * c) = (x, y) := by
  have h : star u * u + star v * v = 1 := by
    change (starRingEnd ℂ) u * u + (starRingEnd ℂ) v * v = 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_add, hNorm, Complex.ofReal_one]
  dsimp only [schwingerDiracFrameCoordinates]
  apply Prod.ext
  · change _ = x
    linear_combination x * h
  · change _ = y
    linear_combination y * h

/-- The perturbed impulse response has the unperturbed response's
principal jump. In the unperturbed frame its additional response
is exactly the integral of the slope perturbation, with the
incoming and outgoing rows held fixed. -/
theorem schwinger_fixed_boundary_green_correction
    (b₀ b₁ k M p T t s : ℝ) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioc 0 T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (i j : Fin 2) :
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
    let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
    let A := fun r : ℝ => (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 0 j)
      (I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 1 j)).1
    let B := fun r : ℝ => (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 0 j)
      (I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * G₁ r s 1 j)).2
    IntervalIntegrable A volume 0 t ∧ IntervalIntegrable B volume 0 t ∧
    IntervalIntegrable A volume 0 T ∧ IntervalIntegrable B volume 0 T ∧
    G₁ t s i j - G₀ t s i j =
      schwingerDiracGreenFrame u₀ v₀ t i 0 * ((∫ r in 0..t, A r) -
        (α₀ * (∫ r in 0..T, A r) + β₀ * (∫ r in 0..T, B r)) / α₀) +
      schwingerDiracGreenFrame u₀ v₀ t i 1 * (∫ r in 0..t, B r) := by
  classical
  dsimp only
  let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
  let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
  let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
  let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
  let U₀ := schwingerDiracGreenFrame u₀ v₀
  let W₀ := schwingerDiracGreenFrameAdjoint u₀ v₀
  let W₁ := schwingerDiracGreenFrameAdjoint u₁ v₁
  let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
  let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
  let a₁ := W₁ s 0 j
  let c₁ := W₁ s 1 j
  let η := (α₁ * a₁ + β₁ * c₁) / α₁
  let xL (r : ℝ) := u₁ r * (-η) - star (v₁ r) * 0
  let yL (r : ℝ) := v₁ r * (-η) + star (u₁ r) * 0
  let xR (r : ℝ) := u₁ r * (a₁ - η) - star (v₁ r) * c₁
  let yR (r : ℝ) := v₁ r * (a₁ - η) + star (u₁ r) * c₁
  let P (r : ℝ) (x y : ℂ) := schwingerDiracFrameCoordinates (u₀ r) (v₀ r) x y
  let V (r : ℝ) (x y : ℂ) := P r
    (-I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * x)
    (I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * y)
  let L (r : ℝ) := P r (xL r) (yL r)
  let R (r : ℝ) := P r (xR r) (yR r)
  let VL (r : ℝ) := V r (xL r) (yL r)
  let VR (r : ℝ) := V r (xR r) (yR r)
  let A (r : ℝ) := (V r (G₁ r s 0 j) (G₁ r s 1 j)).1
  let B (r : ℝ) := (V r (G₁ r s 0 j) (G₁ r s 1 j)).2
  let JA (z : ℝ) := ∫ r in 0..z, A r
  let JB (z : ℝ) := ∫ r in 0..z, B r
  let Z (r : ℝ) := P r (G₁ r s 0 j) (G₁ r s 1 j)
  have hT : 0 ≤ T := hs.1.le.trans hs.2
  have hCol (r : ℝ) :
      G₁ r s 0 j = (if s ≤ r then xR r else xL r) ∧
      G₁ r s 1 j = (if s ≤ r then yR r else yL r) := by
    by_cases hr : s ≤ r <;>
      constructor <;>
      simp [G₁, schwingerDiracMixedKernel, Matrix.mul_apply, Fin.sum_univ_two, η,
        schwingerDiracGreenFrame, W₁, a₁, c₁, xL, xR, yL, yR, hr] <;> ring
  have hZ (r : ℝ) : Z r = if s ≤ r then R r else L r := by
    dsimp only [Z, L, R]
    rw [(hCol r).1, (hCol r).2]
    split <;> rfl
  have hVA (r : ℝ) : A r = if s ≤ r then (VR r).1 else (VL r).1 := by
    dsimp only [A, VL, VR]
    rw [(hCol r).1, (hCol r).2]
    split <;> rfl
  have hVB (r : ℝ) : B r = if s ≤ r then (VR r).2 else (VL r).2 := by
    dsimp only [B, VL, VR]
    rw [(hCol r).1, (hCol r).2]
    split <;> rfl
  have hJump : (xR s - xL s, yR s - yL s) = (if j = 0 then 1 else 0, if j = 1 then 1 else 0) := by
    have hh : star (u₁ s) * u₁ s + star (v₁ s) * v₁ s = 1 := by
      change (starRingEnd ℂ) (u₁ s) * u₁ s + (starRingEnd ℂ) (v₁ s) * v₁ s = 1
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_add, hn₁ s, Complex.ofReal_one]
    fin_cases j
    · apply Prod.ext
      · simp [xL, xR, a₁, c₁, W₁, schwingerDiracGreenFrameAdjoint]
        change (starRingEnd ℂ) (u₁ s) * u₁ s + (starRingEnd ℂ) (v₁ s) * v₁ s = 1 at hh
        linear_combination hh
      · simp [yL, yR, a₁, c₁, W₁, schwingerDiracGreenFrameAdjoint]
        ring
    · apply Prod.ext
      · simp [xL, xR, a₁, c₁, W₁, schwingerDiracGreenFrameAdjoint]
        ring
      · simp [yL, yR, a₁, c₁, W₁, schwingerDiracGreenFrameAdjoint]
        change (starRingEnd ℂ) (u₁ s) * u₁ s + (starRingEnd ℂ) (v₁ s) * v₁ s = 1 at hh
        linear_combination hh
  have hJumpX :
      xR s - xL s = if j = 0 then 1 else 0 := congrArg Prod.fst hJump
  have hJumpY :
      yR s - yL s = if j = 1 then 1 else 0 := congrArg Prod.snd hJump
  have hJ₀ : (R s).1 - (L s).1 = W₀ s 0 j := by
    calc
      _ = star (u₀ s) * (xR s - xL s) + star (v₀ s) * (yR s - yL s) := by
        dsimp only [R, L, P, schwingerDiracFrameCoordinates]
        ring
      _ = _ := by
        rw [hJumpX, hJumpY]
        fin_cases j <;> simp [W₀, schwingerDiracGreenFrameAdjoint]
  have hJ₁ : (R s).2 - (L s).2 = W₀ s 1 j := by
    calc
      _ = -v₀ s * (xR s - xL s) + u₀ s * (yR s - yL s) := by
        dsimp only [R, L, P, schwingerDiracFrameCoordinates]
        ring
      _ = _ := by
        rw [hJumpX, hJumpY]
        fin_cases j <;> simp [W₀, schwingerDiracGreenFrameAdjoint]
  have hInit : (L 0).2 = 0 := by
    simp [L, P, schwingerDiracFrameCoordinates, xL, yL, hu, hv]
    ring
  have hLMode : IsSchwingerDiracMode b₁ k M xL yL :=
    schwinger_dirac_frame_linear_column b₁ k M u₁ v₁ h₁ (-η) 0
  have hRMode : IsSchwingerDiracMode b₁ k M xR yR :=
    schwinger_dirac_frame_linear_column b₁ k M u₁ v₁ h₁ (a₁ - η) c₁
  have hDL (r : ℝ) := schwinger_dirac_mix_frame_derivatives b₀ b₁ k M u₀ v₀ xL yL h₀ hLMode r
  have hDR (r : ℝ) := schwinger_dirac_mix_frame_derivatives b₀ b₁ k M u₀ v₀ xR yR h₀ hRMode r
  have hu₀c : Continuous u₀ := continuous_iff_continuousAt.mpr fun r => (h₀ r).1.continuousAt
  have hv₀c : Continuous v₀ := continuous_iff_continuousAt.mpr fun r => (h₀ r).2.continuousAt
  have hxLc : Continuous xL := continuous_iff_continuousAt.mpr fun r => (hLMode r).1.continuousAt
  have hyLc : Continuous yL := continuous_iff_continuousAt.mpr fun r => (hLMode r).2.continuousAt
  have hxRc : Continuous xR := continuous_iff_continuousAt.mpr fun r => (hRMode r).1.continuousAt
  have hyRc : Continuous yR := continuous_iff_continuousAt.mpr fun r => (hRMode r).2.continuousAt
  have hContinuousV (X Y : ℝ → ℂ) (hX : Continuous X) (hY : Continuous Y) :
      Continuous (fun r => (V r (X r) (Y r)).1) ∧
        Continuous (fun r => (V r (X r) (Y r)).2) := by
    have hF : Continuous (fun r : ℝ => -I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * X r) := by fun_prop
    have hG : Continuous (fun r : ℝ => I * ((((b₁ - b₀) * r : ℝ)) : ℂ) * Y r) := by fun_prop
    exact ⟨(hu₀c.star.mul hF).add (hv₀c.star.mul hG), (hv₀c.neg.mul hF).add (hu₀c.mul hG)⟩
  have hCL := hContinuousV xL yL hxLc hyLc
  have hCR := hContinuousV xR yR hxRc hyRc
  have hSplit (z : ℝ) (hz : 0 ≤ z) :
      IntervalIntegrable A volume 0 z ∧ IntervalIntegrable B volume 0 z ∧
      (Z z).1 = (L 0).1 + (if s ≤ z then W₀ s 0 j else 0) + JA z ∧
      (Z z).2 = (if s ≤ z then W₀ s 1 j else 0) + JB z := by
    have hA := schwinger_dirac_piecewise_primitive s z hs.1 hz
      (fun r => (L r).1) (fun r => (R r).1) (fun r => (VL r).1) (fun r => (VR r).1)
      (fun r => (hDL r).1) (fun r => (hDR r).1) hCL.1 hCR.1
    have hB := schwinger_dirac_piecewise_primitive s z hs.1 hz
      (fun r => (L r).2) (fun r => (R r).2) (fun r => (VL r).2) (fun r => (VR r).2)
      (fun r => (hDL r).2) (fun r => (hDR r).2) hCL.2 hCR.2
    simp only at hA hB
    have hEA : A = fun r => if s ≤ r then (VR r).1 else (VL r).1 := funext hVA
    have hEB : B = fun r => if s ≤ r then (VR r).2 else (VL r).2 := funext hVB
    rw [← hEA] at hA
    rw [← hEB] at hB
    exact ⟨hA.1, hB.1, by simpa only [hZ, apply_ite, ← hJ₀, JA] using hA.2,
      by simpa only [hZ, apply_ite, ← hJ₁, hInit, zero_add, JB] using hB.2⟩
  have hOutR : schwingerNegativeBandAmplitude p M (xR T) (yR T) = 0 := by
    have h : schwingerNegativeBandAmplitude p M (xR T) (yR T) =
        α₁ * (a₁ - η) + β₁ * c₁ := by
      unfold α₁ β₁ xR yR schwingerNegativeBandAmplitude
      ring
    rw [h]
    dsimp only [η]
    field_simp [show α₁ ≠ 0 from ha₁] <;> ring
  have hRec (r : ℝ) :
      (G₁ r s 0 j, G₁ r s 1 j) =
        (U₀ r 0 0 * (Z r).1 + U₀ r 0 1 * (Z r).2,
          U₀ r 1 0 * (Z r).1 + U₀ r 1 1 * (Z r).2) := by
    have h := schwinger_dirac_frame_reconstruct (u₀ r) (v₀ r) (G₁ r s 0 j) (G₁ r s 1 j) (hn₀ r)
    change (G₁ r s 0 j, G₁ r s 1 j) =
      (u₀ r * (Z r).1 + -star (v₀ r) * (Z r).2,
        v₀ r * (Z r).1 + star (u₀ r) * (Z r).2)
    simpa only [neg_mul, ← sub_eq_add_neg] using h.symm
  have hOutZ : α₀ * (Z T).1 + β₀ * (Z T).2 = 0 := by
    have hx : G₁ T s 0 j = U₀ T 0 0 * (Z T).1 + U₀ T 0 1 * (Z T).2 :=
      congrArg Prod.fst (hRec T)
    have hy : G₁ T s 1 j = U₀ T 1 0 * (Z T).1 + U₀ T 1 1 * (Z T).2 :=
      congrArg Prod.snd (hRec T)
    have hX : G₁ T s 0 j = xR T := by simpa only [if_pos hs.2] using (hCol T).1
    have hY : G₁ T s 1 j = yR T := by simpa only [if_pos hs.2] using (hCol T).2
    have h := hOutR
    rw [← hX, ← hY, hx, hy] at h
    unfold α₀ β₀ schwingerNegativeBandAmplitude
    change schwingerNegativeBandAmplitude p M
      (u₀ T * (Z T).1 + -star (v₀ T) * (Z T).2)
      (v₀ T * (Z T).1 + star (u₀ T) * (Z T).2) = 0 at h
    unfold schwingerNegativeBandAmplitude at h
    linear_combination h
  obtain ⟨hAt, hBt, hZt₀, hZt₁⟩ := hSplit t ht.1
  obtain ⟨hAT, hBT, hZT₀, hZT₁⟩ := hSplit T hT
  have hInitial :
      (L 0).1 = -(α₀ * W₀ s 0 j + β₀ * W₀ s 1 j) / α₀ -
        (α₀ * JA T + β₀ * JB T) / α₀ := by
    rw [hZT₀, hZT₁, if_pos hs.2, if_pos hs.2] at hOutZ
    field_simp [show α₀ ≠ 0 from ha₀]
    linear_combination hOutZ
  refine ⟨hAt, hBt, hAT, hBT, ?_⟩
  have hRecI : G₁ t s i j = U₀ t i 0 * (Z t).1 + U₀ t i 1 * (Z t).2 := by
    fin_cases i
    · exact congrArg Prod.fst (hRec t)
    · exact congrArg Prod.snd (hRec t)
  change G₁ t s i j - G₀ t s i j =
    U₀ t i 0 * (JA t - (α₀ * JA T + β₀ * JB T) / α₀) + U₀ t i 1 * JB t
  rw [hRecI, hZt₀, hZt₁, hInitial]
  by_cases hr : s ≤ t <;>
    simp only [G₀, schwingerDiracMixedKernel, hr, if_true, if_false, Matrix.mul_apply,
      Fin.sum_univ_two, JA, JB, neg_div] <;>
    change _ = U₀ t i 0 * _ + U₀ t i 1 * _ <;>
    simp only [U₀, W₀, div_eq_mul_inv] <;> ring

/-- The exact fixed-row pointwise mixed Green resolvent identity.
It holds off the initial endpoint for the source variable, with no
small-coupling hypothesis whenever both boundary coefficients are
nonzero. -/
theorem schwinger_fixed_boundary_green_resolvent
    (b₀ b₁ k M p T t s : ℝ) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioc 0 T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (i j : Fin 2) :
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
    let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
    let Q := schwingerDiracSlopePerturbation (b₁ - b₀)
    G₁ t s i j - G₀ t s i j =
      ∫ r in 0..T, ((G₀ t r : Matrix (Fin 2) (Fin 2) ℂ) * Q r *
        (G₁ r s : Matrix (Fin 2) (Fin 2) ℂ)) i j := by

  classical
  dsimp only
  let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
  let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
  let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
  let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
  let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
  let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
  let U := schwingerDiracGreenFrame u₀ v₀
  let W := schwingerDiracGreenFrameAdjoint u₀ v₀
  let d (r : ℝ) : ℂ := ((b₁ - b₀) * r : ℝ)
  let A (r : ℝ) := (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * d r * G₁ r s 0 j) (I * d r * G₁ r s 1 j)).1
  let B (r : ℝ) := (schwingerDiracFrameCoordinates (u₀ r) (v₀ r)
      (-I * d r * G₁ r s 0 j) (I * d r * G₁ r s 1 j)).2
  let F (r : ℝ) := U t i 0 * A r + U t i 1 * B r
  let R (r : ℝ) := U t i 0 * ((α₀ * A r + β₀ * B r) / α₀)
  let Q := schwingerDiracSlopePerturbation (b₁ - b₀)
  obtain ⟨hAt, hBt, hAT, hBT, hEq⟩ :=
    schwinger_fixed_boundary_green_correction b₀ b₁ k M p T t s ht hs u₀ v₀ u₁ v₁
      h₀ h₁ hn₀ hn₁ hu hv ha₀ ha₁ i j
  have hPoint (r : ℝ) :
      ((G₀ t r : Matrix (Fin 2) (Fin 2) ℂ) * Q r * (G₁ r s : Matrix (Fin 2) (Fin 2) ℂ)) i j =
        (Set.Iic t).indicator F r - R r := by
    have hEntry (l : Fin 2) : G₀ t r i l = (if r ≤ t then (U t * W r) i l else 0) -
        U t i 0 * ((α₀ * W r 0 l + β₀ * W r 1 l) / α₀) := rfl
    by_cases hr : r ≤ t <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Q, schwingerDiracSlopePerturbation,
        hEntry, hr, Set.indicator, F, R, A, B, d, schwingerDiracFrameCoordinates, W,
        schwingerDiracGreenFrameAdjoint, div_eq_mul_inv] <;> ring
  have hF : IntervalIntegrable F volume 0 T :=
    (hAT.smul (U t i 0)).add (hBT.smul (U t i 1))
  have hFI : IntervalIntegrable ((Set.Iic t).indicator F) volume 0 T := by
    have hT := ht.1.trans ht.2
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hF).indicator measurableSet_Iic
  have hR : IntervalIntegrable R volume 0 T :=
    (((hAT.smul α₀).add (hBT.smul β₀)).div_const α₀).smul (U t i 0)
  have hFInt : (∫ r in 0..t, F r) =
      U t i 0 * (∫ r in 0..t, A r) + U t i 1 * (∫ r in 0..t, B r) := by
    have h₁ : IntervalIntegrable (fun r => U t i 0 * A r) volume 0 t := hAt.smul (U t i 0)
    have h₂ : IntervalIntegrable (fun r => U t i 1 * B r) volume 0 t := hBt.smul (U t i 1)
    change (∫ r in 0..t, U t i 0 * A r + U t i 1 * B r) = _
    rw [intervalIntegral.integral_add h₁ h₂]
    exact congrArg₂ HAdd.hAdd (intervalIntegral.integral_smul (U t i 0) A)
      (intervalIntegral.integral_smul (U t i 1) B)
  have hRInt : (∫ r in 0..T, R r) =
      U t i 0 * ((α₀ * (∫ r in 0..T, A r) + β₀ * (∫ r in 0..T, B r)) / α₀) := by
    have h₁ : IntervalIntegrable (fun r => α₀ * A r) volume 0 T := hAT.smul α₀
    have h₂ : IntervalIntegrable (fun r => β₀ * B r) volume 0 T := hBT.smul β₀
    change (∫ r in 0..T, U t i 0 • ((α₀ * A r + β₀ * B r) / α₀)) = _
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_div,
      intervalIntegral.integral_add h₁ h₂]
    have hAint : (∫ r in 0..T, α₀ * A r) = α₀ * (∫ r in 0..T, A r) :=
      intervalIntegral.integral_smul α₀ A
    have hBint : (∫ r in 0..T, β₀ * B r) = β₀ * (∫ r in 0..T, B r) :=
      intervalIntegral.integral_smul β₀ B
    rw [hAint, hBint] <;> rfl
  have hInd : (∫ r in 0..T, (Set.Iic t).indicator F r) = ∫ r in 0..t, F r :=
    intervalIntegral.integral_indicator ht
  have hInt : (∫ r in 0..T, ((G₀ t r : Matrix (Fin 2) (Fin 2) ℂ) * Q r *
      (G₁ r s : Matrix (Fin 2) (Fin 2) ℂ)) i j) =
      ∫ r in 0..T, (Set.Iic t).indicator F r - R r :=
    intervalIntegral.integral_congr (fun r _ => hPoint r)
  change G₁ t s i j - G₀ t s i j = _
  rw [hInt, intervalIntegral.integral_sub hFI hR, hInd, hFInt, hRInt]
  change G₁ t s i j - G₀ t s i j = _ at hEq
  rw [hEq]
  change U t i 0 * (_ - _) + U t i 1 * _ = _
  ring

private theorem schwinger_dirac_frame_mul_coordinates (u v : ℝ → ℂ) (r : ℝ)
    (hNorm : Complex.normSq (u r) + Complex.normSq (v r) = 1) :
    schwingerDiracGreenFrame u v r * schwingerDiracGreenFrameAdjoint u v r = 1 := by
  classical
  have h : star (u r) * u r + star (v r) * v r = 1 := by
    change (starRingEnd ℂ) (u r) * u r + (starRingEnd ℂ) (v r) * v r = 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_add, hNorm, Complex.ofReal_one]
  change (starRingEnd ℂ) (u r) * u r + (starRingEnd ℂ) (v r) * v r = 1 at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerDiracGreenFrame, schwingerDiracGreenFrameAdjoint,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | ring

/-- Both first-order Green kernels have identity jump from their
common principal derivative. Their difference is jointly continuous
through the diagonal, including the two-sided coincidence limit. -/
theorem schwinger_dirac_green_difference_continuous
    (u₀ v₀ u₁ v₁ : ℝ → ℂ) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hu₁ : Continuous u₁) (hv₁ : Continuous v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (α₀ β₀ α₁ β₁ : ℂ) (i j : Fin 2) :
    Continuous (fun z : ℝ × ℝ =>
      schwingerDiracMixedKernel u₁ v₁ α₁ β₁ z.1 z.2 i j -
        schwingerDiracMixedKernel u₀ v₀ α₀ β₀ z.1 z.2 i j) := by
  classical
  let C (u v : ℝ → ℂ) (z : ℝ × ℝ) :=
    (schwingerDiracGreenFrame u v z.1 * schwingerDiracGreenFrameAdjoint u v z.2) i j
  let R (u v : ℝ → ℂ) (α β : ℂ) (z : ℝ × ℝ) :=
    schwingerDiracGreenFrame u v z.1 i 0 *
      ((α * schwingerDiracGreenFrameAdjoint u v z.2 0 j +
        β * schwingerDiracGreenFrameAdjoint u v z.2 1 j) / α)
  have hU (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) (i j : Fin 2) :
      Continuous (fun r => schwingerDiracGreenFrame u v r i j) := by
    fin_cases i <;> fin_cases j
    · exact hu
    · exact hv.star.neg
    · exact hv
    · exact hu.star
  have hW (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) (i j : Fin 2) :
      Continuous (fun r => schwingerDiracGreenFrameAdjoint u v r i j) := by
    fin_cases i <;> fin_cases j
    · exact hu.star
    · exact hv.star
    · exact hv.neg
    · exact hu
  have hC (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) : Continuous (C u v) := by
    simp only [C, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((hU u v hu hv i 0).comp continuous_fst).mul
      ((hW u v hu hv 0 j).comp continuous_snd)).add
      (((hU u v hu hv i 1).comp continuous_fst).mul ((hW u v hu hv 1 j).comp continuous_snd))
  have hR (u v : ℝ → ℂ) (α β : ℂ) (hu : Continuous u) (hv : Continuous v) :
      Continuous (R u v α β) := by
    exact ((hU u v hu hv i 0).comp continuous_fst).mul
      (((continuous_const.mul ((hW u v hu hv 0 j).comp continuous_snd)).add
        (continuous_const.mul ((hW u v hu hv 1 j).comp continuous_snd))).div_const α)
  have hJump : Continuous (fun z : ℝ × ℝ =>
      if z.2 ≤ z.1 then C u₁ v₁ z - C u₀ v₀ z else 0) := by
    refine ((hC u₁ v₁ hu₁ hv₁).sub (hC u₀ v₀ hu₀ hv₀)).if_le continuous_const
      continuous_snd continuous_fst ?_
    intro z hz
    simp only [C, Pi.sub_apply]
    rw [hz]
    have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j)
      (schwinger_dirac_frame_mul_coordinates u₁ v₁ z.1 (hn₁ z.1))
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j)
      (schwinger_dirac_frame_mul_coordinates u₀ v₀ z.1 (hn₀ z.1))
    change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j at h₁ h₀
    rw [h₁, h₀, sub_self]
  apply (hJump.sub ((hR u₁ v₁ α₁ β₁ hu₁ hv₁).sub (hR u₀ v₀ α₀ β₀ hu₀ hv₀))).congr
  intro z
  by_cases hz : z.2 ≤ z.1 <;>
    simp only [schwingerDiracMixedKernel, C, R, Pi.sub_apply, hz, if_true, if_false] <;> ring

/-- Composition of bounded integral kernels on the finite time
measure, proved by Bochner Fubini on L² source classes. -/
theorem schwinger_bounded_kernel_comp_apply
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hKB : ∀ x y, ‖K (x, y)‖ ≤ C) (hLB : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hB : ∀ f : Lp ℂ 2 μ, ((B f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, L (x, y) * f y ∂μ)
    (f : Lp ℂ 2 μ) :
    (((A * B) f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x =>
      ∫ y, (∫ r, K (x, r) * L (r, y) ∂μ) * f y ∂μ := by

  have hf : Integrable (fun x => f x) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  change ((A (B f) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] _
  apply (hA (B f)).trans
  refine Eventually.of_forall fun x => ?_
  let H (z : X × X) := K (x, z.1) * L z * f z.2
  have hDom : Integrable (fun z : X × X => (C * D) * ‖f z.2‖) (μ.prod μ) :=
    (hf.norm.comp_snd μ).const_mul (C * D)
  have hInt : Integrable H (μ.prod μ) := by
    apply hDom.mono'
    · exact (((hK.comp (measurable_prodMk_left.comp measurable_fst)).mul hL).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable f).comp_snd
    · exact Eventually.of_forall fun z => by
        simp only [H, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hKB x z.1) (hLB z.1 z.2) (norm_nonneg _) hC) (norm_nonneg _)
  calc
    _ = ∫ r, K (x, r) * (∫ y, L (r, y) * f y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hB f] with r hr
      rw [hr]
    _ = ∫ r, ∫ y, H (r, y) ∂μ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by simp only [H, mul_assoc, integral_const_mul]
    _ = ∫ z, H z ∂(μ.prod μ) := (integral_prod H hInt).symm
    _ = ∫ y, ∫ r, H (r, y) ∂μ ∂μ := integral_prod_symm H hInt
    _ = _ := by simp only [H, integral_mul_const]

/-- The fixed-row Dirac Green perturbations on the actual time-spin
L² space satisfy the resolvent identity. The slope is extended by
clamping the time variable off the physical interval, which does
not affect the measured kernels. -/
theorem schwinger_fixed_boundary_l2_resolvent (b₀ b₁ k M p T : ℝ) (hT : 0 < T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀) (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let Q := fun r : ℝ => schwingerDiracSlopePerturbation (b₁ - b₀) (max 0 (min T r))
    let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀
      (schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T))
      (schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))) Q
    let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁
      (schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T))
      (schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))) Q
    ∃ A₀ A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      A₀.IsHilbertSchmidt ∧ A₁.IsHilbertSchmidt ∧
      (∀ f : Lp ℂ 2 μ, ((A₀ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₀ (x, y) * f y ∂μ) ∧
      (∀ f : Lp ℂ 2 μ, ((A₁ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₁ (x, y) * f y ∂μ) ∧
      (∀ x y : ℝ × Fin 2, x.1 ∈ Set.Ioc 0 T → y.1 ∈ Set.Ioc 0 T →
        K₁ (x, y) - K₀ (x, y) = ∫ z, K₀ (x, z) * K₁ (z, y) ∂μ) ∧
      A₁ - A₀ = A₀ * A₁ := by

  classical
  dsimp only
  let ν := volume.restrict (Set.Ioc (0 : ℝ) T)
  let τ : Measure (Fin 2) := Measure.count
  let μ := ν.prod τ
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure μ := Measure.prod.instIsFiniteMeasure ν τ
  letI : IsFiniteMeasure (schwingerDiracTimeMeasure T) := by
    change IsFiniteMeasure μ
    infer_instance
  let δ := b₁ - b₀
  let q (r : ℝ) (j : Fin 2) : ℂ := (if j = 0 then -I else I) * ((δ * max 0 (min T r) : ℝ) : ℂ)
  let Q (r : ℝ) := schwingerDiracSlopePerturbation δ (max 0 (min T r))
  let P := schwingerDiracSlopePerturbation δ
  let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
  let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
  let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
  let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
  let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
  let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
  let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
  let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁ α₁ β₁ Q
  let B := |δ| * T
  let C₀ := 2 * (2 + (‖α₀‖ + ‖β₀‖) / ‖α₀‖) * B
  let C₁ := 2 * (2 + (‖α₁‖ + ‖β₁‖) / ‖α₁‖) * B
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) hT.le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hq (r : ℝ) : Q r = Matrix.diagonal (q r) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, q, schwingerDiracSlopePerturbation, Matrix.diagonal_apply, neg_mul]
  have hqPhys (r : ℝ) (hr : r ∈ Set.Icc 0 T) : Q r = P r := by
    change schwingerDiracSlopePerturbation δ (max 0 (min T r)) = _
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hQ (i j : Fin 2) : Measurable (fun r => Q r i j) := by
    have hqi : Continuous (fun r => q r i) := by unfold q; fun_prop
    by_cases h : i = j
    · simpa only [hq, Matrix.diagonal_apply, if_pos h] using hqi.measurable
    · simpa only [hq, Matrix.diagonal_apply, if_neg h] using (measurable_const (a := (0 : ℂ)))
  have hqB (r : ℝ) (j : Fin 2) : ‖q r j‖ ≤ B := by
    have hm : 0 ≤ max 0 (min T r) := le_max_left _ _
    have hM : max 0 (min T r) ≤ T := max_le hT.le (min_le_left _ _)
    have hR : ‖((δ * max 0 (min T r) : ℝ) : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    by_cases hj : j = 0 <;> simpa [q, hj, norm_mul] using hR
  have hQB (r : ℝ) (i j : Fin 2) : ‖Q r i j‖ ≤ B := by
    by_cases h : i = j
    · simpa [hq, Matrix.diagonal_apply, h] using hqB r i
    · simpa [hq, Matrix.diagonal_apply, h] using hB
  have hu₀c := continuous_iff_continuousAt.mpr fun r => (h₀ r).1.continuousAt
  have hv₀c := continuous_iff_continuousAt.mpr fun r => (h₀ r).2.continuousAt
  have hu₁c := continuous_iff_continuousAt.mpr fun r => (h₁ r).1.continuousAt
  have hv₁c := continuous_iff_continuousAt.mpr fun r => (h₁ r).2.continuousAt
  obtain ⟨hK₀, hKB₀⟩ :=
    schwinger_fixed_row_green_kernel_bound u₀ v₀ hu₀c hv₀c hn₀ α₀ β₀ Q hQ B hB hQB
  obtain ⟨hK₁, hKB₁⟩ :=
    schwinger_fixed_row_green_kernel_bound u₁ v₁ hu₁c hv₁c hn₁ α₁ β₁ Q hQ B hB hQB
  obtain ⟨A₀, hA₀, hRep₀, _⟩ := schwinger_bounded_kernel_hilbert_schmidt μ K₀ hK₀ C₀ hC₀ hKB₀
  obtain ⟨A₁, hA₁, hRep₁, _⟩ := schwinger_bounded_kernel_hilbert_schmidt μ K₁ hK₁ C₁ hC₁ hKB₁
  have hSupport : ∀ᵐ x : ℝ × Fin 2 ∂μ, x.1 ∈ Set.Ioc 0 T := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Eventually.of_forall fun _ => hr
  have hKf₀ (x y : ℝ × Fin 2) : K₀ (x, y) = G₀ x.1 y.1 x.2 y.2 * q y.1 y.2 := by
    change (((G₀ x.1 y.1 : Matrix (Fin 2) (Fin 2) ℂ) * Q y.1) x.2 y.2) = _
    rw [hq, Matrix.mul_diagonal]
  have hKf₁ (x y : ℝ × Fin 2) : K₁ (x, y) = G₁ x.1 y.1 x.2 y.2 * q y.1 y.2 := by
    change (((G₁ x.1 y.1 : Matrix (Fin 2) (Fin 2) ℂ) * Q y.1) x.2 y.2) = _
    rw [hq, Matrix.mul_diagonal]
  have hPoint (x y : ℝ × Fin 2) (hx : x.1 ∈ Set.Ioc 0 T) (hy : y.1 ∈ Set.Ioc 0 T) :
      K₁ (x, y) - K₀ (x, y) = ∫ z, K₀ (x, z) * K₁ (z, y) ∂μ := by
    let F (r : ℝ) := ((G₀ x.1 r : Matrix (Fin 2) (Fin 2) ℂ) * P r *
      (G₁ r y.1 : Matrix (Fin 2) (Fin 2) ℂ)) x.2 y.2
    let E (z : ℝ × Fin 2) := K₀ (x, z) * K₁ (z, y)
    have hEin : Integrable E μ := by
      apply (integrable_const (C₀ * C₁)).mono'
      · exact (((hK₀.comp measurable_prodMk_left).mul
          (hK₁.comp measurable_prodMk_right)).aestronglyMeasurable)
      · exact Eventually.of_forall fun z => by
          rw [show ‖E z‖ = ‖K₀ (x, z)‖ * ‖K₁ (z, y)‖ from norm_mul _ _]
          exact mul_le_mul (hKB₀ x z) (hKB₁ z y) (norm_nonneg _) hC₀
    rw [hKf₀, hKf₁, ← sub_mul,
      schwinger_fixed_boundary_green_resolvent b₀ b₁ k M p T x.1 y.1 ⟨hx.1.le, hx.2⟩ hy
        u₀ v₀ u₁ v₁ h₀ h₁ hn₀ hn₁ hu hv ha₀ ha₁]
    change (∫ r in 0..T, F r) * q y.1 y.2 = ∫ z, E z ∂μ
    rw [intervalIntegral.integral_of_le hT.le, ← integral_mul_const]
    change (∫ r, F r * q y.1 y.2 ∂ν) = _
    rw [integral_prod E hEin]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [integral_count]
    simp only [E, hKf₀, hKf₁]
    have hr' : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2⟩
    dsimp only [F]
    rw [← hqPhys r hr', hq, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fin.sum_univ_two]
    ring
  refine ⟨A₀, A₁, hA₀, hA₁, hRep₀, hRep₁, hPoint, ?_⟩
  ext f : 1
  apply Lp.ext
  have hComp := schwinger_bounded_kernel_comp_apply μ K₀ K₁ hK₀ hK₁ C₀ C₁ hC₀ hC₁
    hKB₀ hKB₁ A₀ A₁ hRep₀ hRep₁ f
  filter_upwards [hComp, hRep₀ f, hRep₁ f, hSupport, Lp.coeFn_sub (A₁ f) (A₀ f)] with x hxy h₀x h₁x hx hsub
  change ((A₁ f - A₀ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) x = _
  rw [hsub, Pi.sub_apply, h₀x, h₁x]
  refine Eq.trans ?_ hxy.symm
  have hf : Integrable (fun z => f z) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  have hInt (K : (ℝ × Fin 2) × (ℝ × Fin 2) → ℂ) (C : ℝ)
      (hK : Measurable K) (hBound : ∀ a b, ‖K (a, b)‖ ≤ C) :
      Integrable (fun y => K (x, y) * f y) μ := by
    apply (hf.norm.const_mul C).mono'
      (((hK.comp measurable_prodMk_left).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f))
    exact Eventually.of_forall fun y => by
      change ‖K (x, y) * f y‖ ≤ C * ‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound x y) (norm_nonneg _)
  calc
    _ = ∫ y, K₁ (x, y) * f y - K₀ (x, y) * f y ∂μ :=
      (integral_sub (hInt K₁ C₁ hK₁ hKB₁) (hInt K₀ C₀ hK₀ hKB₀)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hSupport] with y hy
      change K₁ (x, y) * f y - K₀ (x, y) * f y = _
      rw [← sub_mul, hPoint x y hx hy] <;> rfl

/-- Taking the difference of midpoint Green values gives the
difference of the forward-side values: the common half-identity
cancels exactly. -/
theorem schwinger_fixed_boundary_green_diagonal_difference
    (u₀ v₀ u₁ v₁ : ℝ → ℂ) (α₀ β₀ α₁ β₁ : ℂ) (r : ℝ)
    (hn₀ : Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1) :
    schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ r -
        schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ r =
      (schwingerDiracMixedKernel u₁ v₁ α₁ β₁ r r : Matrix (Fin 2) (Fin 2) ℂ) -
        (schwingerDiracMixedKernel u₀ v₀ α₀ β₀ r r : Matrix (Fin 2) (Fin 2) ℂ) := by

  classical
  have hHalf (u v : ℝ → ℂ) (α β : ℂ)
      (hN : Complex.normSq (u r) + Complex.normSq (v r) = 1) (i j : Fin 2) :
      schwingerDiracGreenCoincidence u v α β r i j =
        schwingerDiracMixedKernel u v α β r r i j -
          (1 / 2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    unfold schwingerDiracMixedKernel schwingerDiracGreenCoincidence
    rw [if_pos le_rfl, schwinger_dirac_frame_mul_coordinates u v r hN]
    fin_cases i <;> fin_cases j <;>
      simp [schwingerDiracGreenFrame, schwingerDiracGreenFrameAdjoint, Matrix.vecMulVec_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;> ring <;> simp
  ext i j
  change schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ r i j -
      schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ r i j =
    schwingerDiracMixedKernel u₁ v₁ α₁ β₁ r r i j -
      schwingerDiracMixedKernel u₀ v₀ α₀ β₀ r r i j
  rw [hHalf u₁ v₁ α₁ β₁ hn₁ i j, hHalf u₀ v₀ α₀ β₀ hn₀ i j]
  abel

private theorem schwinger_trace_eq_of_operator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.IsTraceClass) (hB : B.IsTraceClass) (h : A = B) :
    hA.trace = hB.trace := by
  cases h
  rfl

set_option maxHeartbeats 400000 in
/-- For the actual fixed-row slope change, the trace-class operator
difference is the integral of the continuous Green-diagonal
difference against that slope perturbation. -/
theorem schwinger_fixed_boundary_l2_trace_difference (b₀ b₁ k M p T : ℝ) (hT : 0 < T)
    (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b₀ k M u₀ v₀) (h₁ : IsSchwingerDiracMode b₁ k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let P := schwingerDiracSlopePerturbation (b₁ - b₀)
    let Q := fun r : ℝ => P (max 0 (min T r))
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
    let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁ α₁ β₁ Q
    ∃ (A₀ A₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hD : (A₁ - A₀).IsTraceClass),
      A₀.IsHilbertSchmidt ∧ A₁.IsHilbertSchmidt ∧ A₁ - A₀ = A₀ * A₁ ∧
      (∀ f : Lp ℂ 2 μ, ((A₀ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₀ (x, y) * f y ∂μ) ∧
      (∀ f : Lp ℂ 2 μ, ((A₁ f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K₁ (x, y) * f y ∂μ) ∧
      hD.trace = ∫ t in 0..T, Matrix.trace
        ((schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ t -
          schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ t) * P t) := by

  classical
  dsimp only
  let ν := volume.restrict (Set.Ioc (0 : ℝ) T)
  let τ : Measure (Fin 2) := Measure.count
  let μ := ν.prod τ
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure μ := Measure.prod.instIsFiniteMeasure ν τ
  let δ := b₁ - b₀
  let P := schwingerDiracSlopePerturbation δ
  let Q (r : ℝ) := P (max 0 (min T r))
  let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
  let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
  let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
  let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
  let G₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₀ v₀ α₀ β₀
  let G₁ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := schwingerDiracMixedKernel u₁ v₁ α₁ β₁
  let K₀ := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
  let K₁ := schwingerDiracMixedPerturbationKernel u₁ v₁ α₁ β₁ Q
  let B := |δ| * T
  let C₀ := 2 * (2 + (‖α₀‖ + ‖β₀‖) / ‖α₀‖) * B
  let C₁ := 2 * (2 + (‖α₁‖ + ‖β₁‖) / ‖α₁‖) * B
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) hT.le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hQ (i j : Fin 2) : Measurable (fun r => Q r i j) := by
    have hcont : Continuous (fun r : ℝ => ((δ * max 0 (min T r) : ℝ) : ℂ)) := by fun_prop
    fin_cases i <;> fin_cases j
    · exact measurable_const.mul hcont.measurable
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul hcont.measurable
  have hQB (r : ℝ) (i j : Fin 2) : ‖Q r i j‖ ≤ B := by
    have hm : 0 ≤ max 0 (min T r) := le_max_left _ _
    have hM : max 0 (min T r) ≤ T := max_le hT.le (min_le_left _ _)
    have hR : ‖((δ * max 0 (min T r) : ℝ) : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    fin_cases i <;> fin_cases j
    · change ‖-I * ((δ * max 0 (min T r) : ℝ) : ℂ)‖ ≤ B
      rwa [norm_mul, norm_neg, Complex.norm_I, one_mul]
    · change ‖(0 : ℂ)‖ ≤ B
      rwa [norm_zero]
    · change ‖(0 : ℂ)‖ ≤ B
      rwa [norm_zero]
    · change ‖I * ((δ * max 0 (min T r) : ℝ) : ℂ)‖ ≤ B
      rwa [norm_mul, Complex.norm_I, one_mul]
  have hu₀c := continuous_iff_continuousAt.mpr fun r => (h₀ r).1.continuousAt
  have hv₀c := continuous_iff_continuousAt.mpr fun r => (h₀ r).2.continuousAt
  have hu₁c := continuous_iff_continuousAt.mpr fun r => (h₁ r).1.continuousAt
  have hv₁c := continuous_iff_continuousAt.mpr fun r => (h₁ r).2.continuousAt
  obtain ⟨hK₀, hKB₀⟩ :=
    schwinger_fixed_row_green_kernel_bound u₀ v₀ hu₀c hv₀c hn₀ α₀ β₀ Q hQ B hB hQB
  obtain ⟨hK₁, hKB₁⟩ :=
    schwinger_fixed_row_green_kernel_bound u₁ v₁ hu₁c hv₁c hn₁ α₁ β₁ Q hQ B hB hQB
  obtain ⟨A₀, A₁, hA₀, hA₁, hRep₀, hRep₁, hPoint, hEq⟩ :=
    schwinger_fixed_boundary_l2_resolvent b₀ b₁ k M p T hT u₀ v₀ u₁ v₁
      h₀ h₁ hn₀ hn₁ hu hv ha₀ ha₁
  obtain ⟨hTraceClass, hTrace⟩ :=
    schwinger_green_kernel_product_trace μ K₀ K₁ hK₀ hK₁ C₀ C₁ hC₀ hC₁ hKB₀ hKB₁
      A₀ A₁ hA₀ hA₁ hRep₀ hRep₁
  have hD : (A₁ - A₀).IsTraceClass := hEq.symm ▸ hTraceClass
  refine ⟨A₀, A₁, hD, hA₀, hA₁, hEq, hRep₀, hRep₁, ?_⟩
  have hTraceEq : hD.trace = hTraceClass.trace := schwinger_trace_eq_of_operator_eq hD hTraceClass hEq
  have hSupport : ∀ᵐ x : ℝ × Fin 2 ∂μ, x.1 ∈ Set.Ioc 0 T := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun _ => ht
  let F (z : ℝ × Fin 2) := K₁ (z, z) - K₀ (z, z)
  have hF : Integrable F μ := by
    apply (integrable_const (C₁ + C₀)).mono'
    · exact ((hK₁.comp (measurable_id.prodMk measurable_id)).sub
        (hK₀.comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun z =>
        (norm_sub_le _ _).trans (add_le_add (hKB₁ z z) (hKB₀ z z))
  rw [hTraceEq, hTrace]
  calc
    _ = ∫ z, F z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hSupport] with z hz
      exact (hPoint z z hz hz).symm
    _ = ∫ t, ∑ i : Fin 2, F (t, i) ∂ν := by
      rw [integral_prod F hF]
      simp only [τ, integral_count]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hT.le]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hQα : Q t = P t := by
        change P (max 0 (min T t)) = P t
        rw [min_eq_right ht.2, max_eq_right ht.1.le]
      have hDiag : schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ t -
          schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ t = G₁ t t - G₀ t t :=
        schwinger_fixed_boundary_green_diagonal_difference u₀ v₀ u₁ v₁
          α₀ β₀ α₁ β₁ t (hn₀ t) (hn₁ t)
      change (∑ i : Fin 2, F (t, i)) = Matrix.trace
        ((schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁ t -
          schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀ t) * P t)
      rw [hDiag, Matrix.sub_mul, Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      change (G₁ t t * Q t : Matrix (Fin 2) (Fin 2) ℂ) i i -
        (G₀ t t * Q t : Matrix (Fin 2) (Fin 2) ℂ) i i = _
      rw [hQα, Matrix.diag_apply, Matrix.sub_apply]

/-- At a nonzero real slope parameter inside the Neumann disk, the
local trace-power logarithm with its fixed-row counterterm has the
negative trace of the physical perturbed Green diagonal as its
complex derivative. The two endpoints have identical spectral rows. -/
theorem schwinger_fixed_row_bulk_log_derivative (b k M p T z : ℝ) (hT : 0 < T)
    (hz₀ : z ≠ 0) (u₀ v₀ u₁ v₁ : ℝ → ℂ)
    (h₀ : IsSchwingerDiracMode b k M u₀ v₀)
    (h₁ : IsSchwingerDiracMode (b + z) k M u₁ v₁)
    (hn₀ : ∀ r, Complex.normSq (u₀ r) + Complex.normSq (v₀ r) = 1)
    (hn₁ : ∀ r, Complex.normSq (u₁ r) + Complex.normSq (v₁ r) = 1)
    (hu : u₀ 0 = u₁ 0) (hv : v₀ 0 = v₁ 0)
    (ha₀ : schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T) ≠ 0)
    (ha₁ : schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T) ≠ 0)
    (A : Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T))
    (hSquare : (A * A).IsTraceClass) (hz : ‖(z : ℂ)‖ < 1 / (1 + ‖A‖)) :
    let μ := schwingerDiracTimeMeasure T
    let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
    let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
    let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
    let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
    let Q := fun r : ℝ => schwingerDiracSlopePerturbation 1 (max 0 (min T r))
    let K := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
    let J₀ := schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀
    let J₁ := schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁
    let c := -(∫ t in 0..T, Matrix.trace (J₀ t * schwingerDiracSlopePerturbation 1 t))
    (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) →
    HasDerivAt (fun w : ℂ => c * w + schwingerLocalModifiedFredholmLog A hSquare w)
      (-(∫ t in 0..T, Matrix.trace (J₁ t * schwingerDiracSlopePerturbation 1 t))) (z : ℂ) := by

  classical
  dsimp only
  intro hRep
  let μ := schwingerDiracTimeMeasure T
  let P := schwingerDiracSlopePerturbation 1
  let Q (r : ℝ) := P (max 0 (min T r))
  let α₀ := schwingerNegativeBandAmplitude p M (u₀ T) (v₀ T)
  let β₀ := schwingerNegativeBandAmplitude p M (-star (v₀ T)) (star (u₀ T))
  let α₁ := schwingerNegativeBandAmplitude p M (u₁ T) (v₁ T)
  let β₁ := schwingerNegativeBandAmplitude p M (-star (v₁ T)) (star (u₁ T))
  let K := schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀ Q
  let J₀ := schwingerDiracGreenCoincidence u₀ v₀ α₀ β₀
  let J₁ := schwingerDiracGreenCoincidence u₁ v₁ α₁ β₁
  let C₀ := ∫ t in 0..T, Matrix.trace (J₀ t * P t)
  let C₁ := ∫ t in 0..T, Matrix.trace (J₁ t * P t)
  let Z := (z : ℂ) • A
  let R := schwingerLocalNeumannResolvent A (z : ℂ)
  have hZ : ‖Z‖ < 1 := by
    rw [show ‖Z‖ = ‖(z : ℂ)‖ * ‖A‖ from norm_smul _ _]
    have hd : 0 < 1 + ‖A‖ := by positivity
    have hl := (le_div_iff₀ hd).mp hz.le
    calc
      _ ≤ (1 / (1 + ‖A‖)) * ‖A‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
      _ < _ := by rw [div_mul_eq_mul_div, one_mul, div_lt_one₀ hd]; linarith
  have hSlope (r : ℝ) : schwingerDiracSlopePerturbation (b + z - b) r =
      (z : ℂ) • P r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, schwingerDiracSlopePerturbation, Matrix.smul_apply, smul_eq_mul] <;>
      push_cast <;> ring
  obtain ⟨A₀, A₁, hDiff, _, _, hEq, hRep₀, _, hTrace⟩ :=
    schwinger_fixed_boundary_l2_trace_difference b (b + z) k M p T hT u₀ v₀ u₁ v₁
      h₀ h₁ hn₀ hn₁ hu hv ha₀ ha₁
  have hK (x y : ℝ × Fin 2) :
      schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀
          (fun r => schwingerDiracSlopePerturbation (b + z - b) (max 0 (min T r))) (x, y) =
        (z : ℂ) * K (x, y) := by
    simp only [K, Q, schwingerDiracMixedPerturbationKernel, hSlope, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    ring
  have hA₀ : A₀ = Z := by
    ext f : 1
    apply Lp.ext
    filter_upwards [hRep₀ f, hRep f, Lp.coeFn_smul (z : ℂ) (A f)] with x h₁x h₂x hx
    change (A₀ f : ℝ × Fin 2 → ℂ) x = ((z : ℂ) • A f : Lp ℂ 2 μ) x
    rw [h₁x, hx, Pi.smul_apply, h₂x, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change schwingerDiracMixedPerturbationKernel u₀ v₀ α₀ β₀
      (fun r => schwingerDiracSlopePerturbation (b + z - b) (max 0 (min T r))) (x, y) * f y =
      (z : ℂ) * (K (x, y) * f y)
    rw [hK, mul_assoc]
  have hRleft : R * (1 - Z) = 1 := geom_series_mul_neg _ hZ
  have hRright : (1 - Z) * R = 1 := mul_neg_geom_series _ hZ
  have hA₁ : A₁ = Z * R := by
    rw [hA₀] at hEq
    have hLeft : (1 - Z) * A₁ = Z := by
      rw [sub_mul, one_mul, ← hEq, sub_sub_cancel]
    have hRight : (1 - Z) * (Z * R) = Z := by
      calc
        _ = Z * ((1 - Z) * R) := by simp only [sub_mul, one_mul, mul_sub, mul_assoc]
        _ = Z := by rw [hRright, mul_one]
    have h := congrArg (fun W => R * W) (hLeft.trans hRight.symm)
    simpa only [← mul_assoc, hRleft, one_mul] using h
  have hDiffEq : A₁ - A₀ = (z : ℂ) ^ 2 • ((A * A) * R) := by
    rw [hA₁, hA₀]
    have haux := congrArg (fun W => Z * W) hRright
    simp only [sub_mul, one_mul, mul_sub, ← mul_assoc, mul_one] at haux
    calc
      Z * R - Z = (Z * Z) * R := (congrArg (fun W => Z * R - W) haux.symm).trans (by abel)
      _ = _ := by simp only [Z, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  let W : ContinuousLinearMap.traceClassSubmodule (H := Lp ℂ 2 μ) :=
    ⟨(A * A) * R, hSquare.comp_right R⟩
  have hTraceAlg : hDiff.trace = (z : ℂ) ^ 2 * hSquare.tracePairing R := by
    have h := congrArg ContinuousLinearMap.traceClassTrace
      (show (⟨A₁ - A₀, hDiff⟩ : ContinuousLinearMap.traceClassSubmodule (H := Lp ℂ 2 μ)) =
        (z : ℂ) ^ 2 • W from Subtype.ext hDiffEq)
    exact h.trans (ContinuousLinearMap.traceClassTrace.map_smul _ _)
  have hCont (u v : ℝ → ℂ) (α β : ℂ) (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun t => Matrix.trace (schwingerDiracGreenCoincidence u v α β t * P t)) := by
    have hG : Continuous (fun t => schwingerDiracGreenCoincidence u v α β t) := by
      unfold schwingerDiracGreenCoincidence
      apply Continuous.sub continuous_const
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have hP : Continuous P := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      fin_cases i <;> fin_cases j <;> simp [P, schwingerDiracSlopePerturbation] <;> fun_prop
    unfold Matrix.trace
    fun_prop
  have hu₀c := continuous_iff_continuousAt.mpr fun t => (h₀ t).1.continuousAt
  have hv₀c := continuous_iff_continuousAt.mpr fun t => (h₀ t).2.continuousAt
  have hu₁c := continuous_iff_continuousAt.mpr fun t => (h₁ t).1.continuousAt
  have hv₁c := continuous_iff_continuousAt.mpr fun t => (h₁ t).2.continuousAt
  have hC₀ : IntervalIntegrable (fun t => Matrix.trace (J₀ t * P t)) volume 0 T :=
    (hCont u₀ v₀ α₀ β₀ hu₀c hv₀c).intervalIntegrable 0 T
  have hC₁ : IntervalIntegrable (fun t => Matrix.trace (J₁ t * P t)) volume 0 T :=
    (hCont u₁ v₁ α₁ β₁ hu₁c hv₁c).intervalIntegrable 0 T
  have hTracePhys : hDiff.trace = (z : ℂ) * (C₁ - C₀) := by
    simp_rw [hSlope, mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at hTrace
    rw [intervalIntegral.integral_const_mul] at hTrace
    change hDiff.trace = (z : ℂ) * (∫ t in 0..T, Matrix.trace ((J₁ t - J₀ t) * P t)) at hTrace
    simp_rw [Matrix.sub_mul, Matrix.trace_sub] at hTrace
    rw [intervalIntegral.integral_sub hC₁ hC₀] at hTrace
    exact hTrace
  have hMatch : C₁ - C₀ = (z : ℂ) * hSquare.tracePairing R := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz₀)
    rw [← hTracePhys, hTraceAlg, pow_two, mul_assoc]
  have hd := ((hasDerivAt_id' (z : ℂ)).const_mul (-C₀)).add
    (schwinger_local_modified_log_resolvent_derivative A hSquare (z : ℂ) hz)
  have hTarget : -C₀ + -(z : ℂ) * hSquare.tracePairing R = -C₁ := by
    rw [neg_mul, ← hMatch]
    ring
  rw [mul_one, hTarget] at hd
  change HasDerivAt ((fun w : ℂ => -C₀ * w) + schwingerLocalModifiedFredholmLog A hSquare)
    (-C₁) (z : ℂ)
  exact hd

end Coelestis.QuantumFieldTheory
