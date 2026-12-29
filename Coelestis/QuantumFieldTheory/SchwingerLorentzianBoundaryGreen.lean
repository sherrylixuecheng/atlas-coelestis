import Coelestis.QuantumFieldTheory.SchwingerSwitchedDeterminant

/-!
# Finite-time Dirac boundary Green operator and relative determinant

Use the residual and independently prescribed initial coordinates to
solve the forced first-order Dirac equation. Replacing its initial
negative coordinate by the outgoing negative-energy coefficient
changes one boundary datum. After Cauchy inversion this is an
identity plus a rank-one map on the space of source and boundary data.

This is a fixed-bulk, relative boundary determinant for a finite-time
Dirac block. Forman, *Functional determinants and geometry*,
doi:10.1007/BF01391828, studies the general elliptic zeta determinant
reduction to boundary data. The construction here uses a finite-rank
relative map, with no spectral-cut or spacetime determinant assertion.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory
open scoped Interval Matrix

namespace Coelestis.QuantumFieldTheory

/-- Data for the forced Dirac equation, followed by negative and
positive boundary coordinates. -/
abbrev SchwingerDiracBoundaryData := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (ℂ × ℂ)

/-- The Dirac differential expression after multiplication by the
constant inverse principal coefficient. -/
def IsSchwingerForcedDiracMode (b k M : ℝ) (f g : C(ℝ, ℂ)) (x y : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (-I * ((↑(k + b * t) : ℂ) * x t + M * y t) + f t) t ∧
    HasDerivAt y (-I * ((M : ℂ) * x t - ↑(k + b * t) * y t) + g t) t

/-- Coordinates in a normalized negative incoming solution and its
charge-conjugate partner. -/
def schwingerDiracFrameCoordinates (u v x y : ℂ) : ℂ × ℂ :=
  (star u * x + star v * y, -v * x + u * y)

/-- The Cauchy Green solution obtained by integrating the source in the
evolving frame and reconstructing the spinor. -/
noncomputable def schwingerDiracCauchyGreen (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) (t : ℝ) : ℂ × ℂ :=
  let a := d.2.1 + ∫ s in 0..t, (schwingerDiracFrameCoordinates (u s) (v s) (d.1.1 s) (d.1.2 s)).1
  let c := d.2.2 + ∫ s in 0..t, (schwingerDiracFrameCoordinates (u s) (v s) (d.1.1 s) (d.1.2 s)).2
  (u t * a - star (v t) * c, v t * a + star (u t) * c)

/-- The second boundary functional replaces the initial negative
coordinate by the final negative-energy coefficient. -/
noncomputable def schwingerDiracMixedBoundaryUpdate (p M T : ℝ) (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) : SchwingerDiracBoundaryData :=
  let U := schwingerDiracCauchyGreen u v d T
  (d.1, (schwingerNegativeBandAmplitude p M U.1 U.2, d.2.2))

/-- The boundary correction changes only this one-dimensional data
space. The finite-rank determinant of the relative operator is its
determinant on that space. -/
noncomputable def schwingerDiracBoundaryRelativeDet (p M T : ℝ) (u v : ℝ → ℂ) : ℂ :=
  Matrix.det (Matrix.diagonal (fun _ : Fin 1 =>
    (schwingerDiracMixedBoundaryUpdate p M T u v (0, (1, 0))).2.1))

/-- Inverse candidate for the relative boundary operator, obtained
by solving for the initial negative coordinate. -/
noncomputable def schwingerDiracBoundaryPullback (p M T : ℝ) (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) : SchwingerDiracBoundaryData :=
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := (schwingerDiracMixedBoundaryUpdate p M T u v (d.1, (0, d.2.2))).2.1
  (d.1, ((d.2.1 - β) / α, d.2.2))

/-- The reference-normalized determinant is the determinant on the
one-dimensional correction space of the composed boundary maps. -/
noncomputable def schwingerDiracBoundaryRatioDet (p p₀ M T : ℝ)
    (u v u₀ v₀ : ℝ → ℂ) : ℂ :=
  Matrix.det (Matrix.diagonal (fun _ : Fin 1 =>
    (schwingerDiracMixedBoundaryUpdate p M T u v
      (schwingerDiracBoundaryPullback p₀ M T u₀ v₀ (0, (1, 0)))).2.1))

/-- Symmetric diagonal value of the mixed Green kernel. The
one-half identity averages the two sides of the Cauchy jump.
The rank-one term enforces the outgoing boundary condition. -/
noncomputable def schwingerDiracGreenCoincidence (u v : ℝ → ℂ) (α β : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1 - Matrix.vecMulVec ![u t, v t]
    ![(α * star (u t) - β * v t) / α, (α * star (v t) + β * u t) / α]

/-- The Cauchy Green map solves the forced differential equation and is
unique for the prescribed initial coordinates. -/
theorem schwinger_dirac_cauchy_green (b k M : ℝ) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (d : SchwingerDiracBoundaryData) :
    let G := schwingerDiracCauchyGreen u v d
    IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 (fun t => (G t).1) (fun t => (G t).2) ∧
    schwingerDiracFrameCoordinates (u 0) (v 0) (G 0).1 (G 0).2 = d.2 ∧
    ∀ x y : ℝ → ℂ, IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 x y →
      schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0) = d.2 →
      ∀ t, (x t, y t) = G t := by
  dsimp only
  let f := d.1.1
  let g := d.1.2
  let A (t : ℝ) := (schwingerDiracFrameCoordinates (u t) (v t) (f t) (g t)).1
  let B (t : ℝ) := (schwingerDiracFrameCoordinates (u t) (v t) (f t) (g t)).2
  let a (t : ℝ) := d.2.1 + ∫ s in 0..t, A s
  let c (t : ℝ) := d.2.2 + ∫ s in 0..t, B s
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hMode t).1.continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hMode t).2.continuousAt
  have hA : Continuous A := (hu.star.mul f.continuous).add (hv.star.mul g.continuous)
  have hB : Continuous B := (hv.neg.mul f.continuous).add (hu.mul g.continuous)
  have ha (t : ℝ) : HasDerivAt a (A t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).const_add d.2.1
  have hc (t : ℝ) : HasDerivAt c (B t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable 0 t)
      hB.aestronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt).const_add d.2.2
  have hUnit (t : ℝ) : star (u t) * u t + star (v t) * v t = 1 := by
    change (starRingEnd ℂ) (u t) * u t + (starRingEnd ℂ) (v t) * v t = 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add, hNorm t, Complex.ofReal_one]
  have hRecover (t : ℝ) (x y : ℂ) :
      let q := schwingerDiracFrameCoordinates (u t) (v t) x y
      (u t * q.1 - star (v t) * q.2, v t * q.1 + star (u t) * q.2) = (x, y) := by
    dsimp only [schwingerDiracFrameCoordinates]
    apply Prod.ext
    · change _ = x
      linear_combination x * hUnit t
    · change _ = y
      linear_combination y * hUnit t
  have hCoords (t : ℝ) (x y : ℂ) :
      schwingerDiracFrameCoordinates (u t) (v t)
        (u t * x - star (v t) * y) (v t * x + star (u t) * y) = (x, y) := by
    apply Prod.ext
    · change _ = x
      unfold schwingerDiracFrameCoordinates
      dsimp only
      linear_combination x * hUnit t
    · change _ = y
      unfold schwingerDiracFrameCoordinates
      dsimp only
      linear_combination y * hUnit t
  have hFrameForce (t : ℝ) :
      (u t * A t - star (v t) * B t, v t * A t + star (u t) * B t) = (f t, g t) :=
    hRecover t (f t) (g t)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    obtain ⟨hU, hV⟩ := hMode t
    constructor
    · exact ((hU.mul (ha t)).sub (hV.star.mul (hc t))).congr_deriv (by
        change _ = -I * ((↑(k + b * t) : ℂ) * (u t * a t - star (v t) * c t) +
          M * (v t * a t + star (u t) * c t)) + f t
        have hF := congrArg Prod.fst (hFrameForce t)
        simp only [Complex.star_def, map_neg, map_add, map_sub, map_mul,
          Complex.conj_I, Complex.conj_ofReal] at hF ⊢
        linear_combination hF)
    · exact ((hV.mul (ha t)).add (hU.star.mul (hc t))).congr_deriv (by
        change _ = -I * ((M : ℂ) * (u t * a t - star (v t) * c t) -
          ↑(k + b * t) * (v t * a t + star (u t) * c t)) + g t
        have hG := congrArg Prod.snd (hFrameForce t)
        simp only [Complex.star_def, map_neg, map_add, map_sub, map_mul,
          Complex.conj_I, Complex.conj_ofReal] at hG ⊢
        linear_combination hG)
  · have h := hCoords 0 (a 0) (c 0)
    simpa only [schwingerDiracCauchyGreen, a, c, A, B, f, g,
      intervalIntegral.integral_same, add_zero] using h
  · intro x y hForced hInit t
    let q (s : ℝ) := schwingerDiracFrameCoordinates (u s) (v s) (x s) (y s)
    have hqA (s : ℝ) : HasDerivAt (fun r => (q r).1) (A s) s := by
      obtain ⟨hU, hV⟩ := hMode s
      obtain ⟨hX, hY⟩ := hForced s
      exact ((hU.star.mul hX).add (hV.star.mul hY)).congr_deriv (by
        simp only [A, f, g, schwingerDiracFrameCoordinates, Complex.star_def, map_neg, map_add,
          map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring)
    have hqB (s : ℝ) : HasDerivAt (fun r => (q r).2) (B s) s := by
      obtain ⟨hU, hV⟩ := hMode s
      obtain ⟨hX, hY⟩ := hForced s
      exact ((hV.neg.mul hX).add (hU.mul hY)).congr_deriv (by
        simp only [B, f, g, schwingerDiracFrameCoordinates, Pi.neg_apply]
        ring)
    have hQA : (q t).1 = a t := by
      have h := is_const_of_deriv_eq_zero (f := fun s => (q s).1 - a s)
        (fun s => ((hqA s).sub (ha s)).differentiableAt)
        (fun s => by
          change deriv ((fun r => (q r).1) - a) s = 0
          rw [((hqA s).sub (ha s)).deriv, sub_self]) t 0
      have h0 : (q 0).1 = d.2.1 := congrArg Prod.fst hInit
      have ha0 : a 0 = d.2.1 := by simp [a]
      rw [h0, ha0, sub_self] at h
      exact sub_eq_zero.mp h
    have hQB : (q t).2 = c t := by
      have h := is_const_of_deriv_eq_zero (f := fun s => (q s).2 - c s)
        (fun s => ((hqB s).sub (hc s)).differentiableAt)
        (fun s => by
          change deriv ((fun r => (q r).2) - c) s = 0
          rw [((hqB s).sub (hc s)).deriv, sub_self]) t 0
      have h0 : (q 0).2 = d.2.2 := congrArg Prod.snd hInit
      have hc0 : c 0 = d.2.2 := by simp [c]
      rw [h0, hc0, sub_self] at h
      exact sub_eq_zero.mp h
    have h := hRecover t (x t) (y t)
    change (u t * (q t).1 - star (v t) * (q t).2,
      v t * (q t).1 + star (u t) * (q t).2) = (x t, y t) at h
    rw [hQA, hQB] at h
    exact h.symm

private noncomputable def schwingerWeightedSourceIntegral
    (w : ℝ → ℂ) (hw : Continuous w) (T : ℝ) : C(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ s in 0..T, w s * f s
  map_add' f g := by
    change (∫ s in 0..T, w s * (f s + g s)) =
      (∫ s in 0..T, w s * f s) + (∫ s in 0..T, w s * g s)
    simp_rw [mul_add]
    exact intervalIntegral.integral_add ((hw.mul f.continuous).intervalIntegrable _ _)
      ((hw.mul g.continuous).intervalIntegrable _ _)
  map_smul' a f := by
    change (∫ s in 0..T, w s * (a * f s)) = a * (∫ s in 0..T, w s * f s)
    simp_rw [mul_left_comm (w _) a]
    exact intervalIntegral.integral_smul a _

private noncomputable def schwingerDiracMixedOutputLinear
    (p M T : ℝ) (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) :
    SchwingerDiracBoundaryData →ₗ[ℂ] ℂ :=
  let F := (LinearMap.fst ℂ C(ℝ, ℂ) C(ℝ, ℂ)).comp
    (LinearMap.fst ℂ (C(ℝ, ℂ) × C(ℝ, ℂ)) (ℂ × ℂ))
  let G := (LinearMap.snd ℂ C(ℝ, ℂ) C(ℝ, ℂ)).comp
    (LinearMap.fst ℂ (C(ℝ, ℂ) × C(ℝ, ℂ)) (ℂ × ℂ))
  let a := (LinearMap.fst ℂ ℂ ℂ).comp
    (LinearMap.snd ℂ (C(ℝ, ℂ) × C(ℝ, ℂ)) (ℂ × ℂ))
  let c := (LinearMap.snd ℂ ℂ ℂ).comp
    (LinearMap.snd ℂ (C(ℝ, ℂ) × C(ℝ, ℂ)) (ℂ × ℂ))
  let A := a + (schwingerWeightedSourceIntegral (fun t => star (u t)) hu.star T).comp F +
    (schwingerWeightedSourceIntegral (fun t => star (v t)) hv.star T).comp G
  let B := c + (schwingerWeightedSourceIntegral (fun t => -v t) hv.neg T).comp F +
    (schwingerWeightedSourceIntegral u hu T).comp G
  schwingerNegativeBandAmplitude p M (u T) (v T) • A +
    schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T)) • B

private theorem schwingerDiracMixedOutputLinear_apply
    (p M T : ℝ) (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v)
    (d : SchwingerDiracBoundaryData) :
    schwingerDiracMixedOutputLinear p M T u v hu hv d =
      (schwingerDiracMixedBoundaryUpdate p M T u v d).2.1 := by
  have hA := intervalIntegral.integral_add (μ := volume)
    ((hu.star.mul d.1.1.continuous).intervalIntegrable 0 T)
    ((hv.star.mul d.1.2.continuous).intervalIntegrable 0 T)
  have hB := intervalIntegral.integral_add (μ := volume)
    ((hv.neg.mul d.1.1.continuous).intervalIntegrable 0 T)
    ((hu.mul d.1.2.continuous).intervalIntegrable 0 T)
  simp only [Pi.mul_apply, Pi.star_apply, Pi.neg_apply] at hA hB
  dsimp only [schwingerDiracMixedBoundaryUpdate, schwingerDiracCauchyGreen,
    schwingerDiracFrameCoordinates]
  rw [hA, hB]
  simp only [schwingerDiracMixedOutputLinear, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    schwingerWeightedSourceIntegral, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  unfold schwingerNegativeBandAmplitude
  ring

/-- The relative mixed-versus-Cauchy map is the identity plus a single
complex-linear boundary correction. Its determinant on the correction
space is the outgoing negative-band coefficient of the incoming mode. -/
theorem schwinger_dirac_boundary_relative_rank_one
    (p M T : ℝ) (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) :
    (∃ ℓ : SchwingerDiracBoundaryData →ₗ[ℂ] ℂ, ∀ d,
      schwingerDiracMixedBoundaryUpdate p M T u v d = d + (0, (ℓ d, 0))) ∧
    schwingerDiracBoundaryRelativeDet p M T u v =
      schwingerNegativeBandAmplitude p M (u T) (v T) := by
  constructor
  · let R := schwingerDiracMixedOutputLinear p M T u v hu hv
    let proj := (LinearMap.fst ℂ ℂ ℂ).comp
      (LinearMap.snd ℂ (C(ℝ, ℂ) × C(ℝ, ℂ)) (ℂ × ℂ))
    refine ⟨R - proj, fun d => ?_⟩
    apply Prod.ext
    · change d.1 = d.1 + 0
      rw [add_zero]
    · apply Prod.ext
      · change (schwingerDiracMixedBoundaryUpdate p M T u v d).2.1 =
          d.2.1 + (R d - d.2.1)
        unfold R
        rw [schwingerDiracMixedOutputLinear_apply]
        abel
      · change d.2.2 = d.2.2 + 0
        rw [add_zero]
  · simp [schwingerDiracBoundaryRelativeDet, Matrix.det_fin_one,
      schwingerDiracMixedBoundaryUpdate, schwingerDiracCauchyGreen, schwingerDiracFrameCoordinates]

private theorem schwinger_dirac_boundary_update_affine
    (p M T : ℝ) (u v : ℝ → ℂ) (d : SchwingerDiracBoundaryData) :
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let D := schwingerDiracMixedBoundaryUpdate p M T u v
    (D d).2.1 = α * d.2.1 + (D (d.1, (0, d.2.2))).2.1 := by
  dsimp only [schwingerDiracMixedBoundaryUpdate, schwingerDiracCauchyGreen]
  simp only [zero_add]
  unfold schwingerNegativeBandAmplitude
  ring

/-- With nonzero relative determinant, the mixed problem has a unique
solution. Its inverse corrects the Cauchy negative
coordinate by the scalar outgoing boundary residual. -/
theorem schwinger_dirac_mixed_green
    (b k M T : ℝ) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hDet : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (d : SchwingerDiracBoundaryData) :
    let p := k + b * T
    let R := schwingerDiracMixedBoundaryUpdate p M T u v
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let d₀ : SchwingerDiracBoundaryData :=
      (d.1, ((d.2.1 - (R (d.1, (0, d.2.2))).2.1) / α, d.2.2))
    let G := schwingerDiracCauchyGreen u v d₀
    IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 (fun t => (G t).1) (fun t => (G t).2) ∧
    (schwingerDiracFrameCoordinates (u 0) (v 0) (G 0).1 (G 0).2).2 = d.2.2 ∧
    schwingerNegativeBandAmplitude p M (G T).1 (G T).2 = d.2.1 ∧
    ∀ x y : ℝ → ℂ, IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 x y →
      (schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0)).2 = d.2.2 →
      schwingerNegativeBandAmplitude p M (x T) (y T) = d.2.1 →
      ∀ t, (x t, y t) = G t := by
  dsimp only
  let p := k + b * T
  let R := schwingerDiracMixedBoundaryUpdate p M T u v
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let B := (R (d.1, (0, d.2.2))).2.1
  let d₀ : SchwingerDiracBoundaryData := (d.1, ((d.2.1 - B) / α, d.2.2))
  let G := schwingerDiracCauchyGreen u v d₀
  obtain ⟨hG, hG0, _⟩ := schwinger_dirac_cauchy_green b k M u v hMode hNorm d₀
  have hGT : schwingerNegativeBandAmplitude p M (G T).1 (G T).2 = d.2.1 := by
    change (R d₀).2.1 = _
    rw [schwinger_dirac_boundary_update_affine]
    change α * ((d.2.1 - B) / α) + B = d.2.1
    have hα : α ≠ 0 := hDet
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hα, sub_add_cancel]
  have hSnd : (schwingerDiracFrameCoordinates (u 0) (v 0) (G 0).1 (G 0).2).2 = d₀.2.2 :=
    congrArg Prod.snd hG0
  refine ⟨hG, hSnd, hGT, ?_⟩
  intro x y hxy hInit hTerm t
  let a := (schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0)).1
  let d₁ : SchwingerDiracBoundaryData := (d.1, (a, d.2.2))
  obtain ⟨_, _, hUniq⟩ := schwinger_dirac_cauchy_green b k M u v hMode hNorm d₁
  have hSol : ∀ s, (x s, y s) = schwingerDiracCauchyGreen u v d₁ s :=
    hUniq x y hxy (Prod.ext rfl hInit)
  have hAtT : (R d₁).2.1 = d.2.1 := by
    change schwingerNegativeBandAmplitude p M (schwingerDiracCauchyGreen u v d₁ T).1
      (schwingerDiracCauchyGreen u v d₁ T).2 = _
    rw [← hSol T]
    exact hTerm
  rw [schwinger_dirac_boundary_update_affine] at hAtT
  change α * a + B = d.2.1 at hAtT
  have ha : a = (d.2.1 - B) / α := by
    apply (eq_div_iff hDet).mpr
    rw [mul_comm a α, ← hAtT, add_sub_cancel_right]
  have hd₁ : d₁ = d₀ := by simp only [d₁, d₀, ha]
  simpa only [hd₁] using hSol t

/-- The two relative boundary maps are inverse when the outgoing
coefficient of the incoming solution is nonzero. -/
theorem schwinger_dirac_boundary_pullback_inverse (p M T : ℝ) (u v : ℝ → ℂ)
    (hα : schwingerNegativeBandAmplitude p M (u T) (v T) ≠ 0) :
    Function.LeftInverse (schwingerDiracBoundaryPullback p M T u v)
      (schwingerDiracMixedBoundaryUpdate p M T u v) ∧
    Function.RightInverse (schwingerDiracBoundaryPullback p M T u v)
      (schwingerDiracMixedBoundaryUpdate p M T u v) := by
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let R := schwingerDiracMixedBoundaryUpdate p M T u v
  let V := schwingerDiracBoundaryPullback p M T u v
  have hα' : α ≠ 0 := hα
  constructor
  · intro d
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change ((R d).2.1 - (R (d.1, (0, d.2.2))).2.1) / α = d.2.1
        rw [schwinger_dirac_boundary_update_affine p M T u v d,
          add_sub_cancel_right, mul_div_cancel_left₀ _ hα']
      · rfl
  · intro d
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change (R (V d)).2.1 = d.2.1
        rw [schwinger_dirac_boundary_update_affine p M T u v (V d)]
        change α * ((d.2.1 - (R (d.1, (0, d.2.2))).2.1) / α) +
          (R (d.1, (0, d.2.2))).2.1 = d.2.1
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hα', sub_add_cancel]
      · rfl

/-- Relative boundary determinants divide when the reference operator
is invertible. The two systems use the same source and boundary-data
space. -/
theorem schwinger_dirac_boundary_ratio_det (p p₀ M T : ℝ) (u v u₀ v₀ : ℝ → ℂ)
    (hα₀ : schwingerNegativeBandAmplitude p₀ M (u₀ T) (v₀ T) ≠ 0) :
    schwingerDiracBoundaryRatioDet p p₀ M T u v u₀ v₀ =
      schwingerNegativeBandAmplitude p M (u T) (v T) /
        schwingerNegativeBandAmplitude p₀ M (u₀ T) (v₀ T) := by
  rw [schwingerDiracBoundaryRatioDet, Matrix.det_fin_one, Matrix.diagonal_apply_eq]
  rw [schwinger_dirac_boundary_update_affine]
  simp [schwingerDiracBoundaryPullback, schwingerDiracMixedBoundaryUpdate,
    schwingerDiracCauchyGreen, schwingerDiracFrameCoordinates, schwingerNegativeBandAmplitude,
    div_eq_mul_inv, mul_assoc]

/-- The zero-field Dirac operator with unchanged spectral endpoint
conditions has a unit-modulus relative boundary determinant. Its
reference inverse therefore exists, and normalization by it preserves
the imaginary part of the switched logarithmic action. -/
theorem schwinger_dirac_boundary_vacuum_normalization (b k M T : ℝ) (hM : 0 < M)
    (u v : ℝ → ℂ) :
    ∃ u₀ v₀ : ℝ → ℂ, IsSchwingerDiracMode 0 k M u₀ v₀ ∧
      (∀ t, Complex.normSq (u₀ t) + Complex.normSq (v₀ t) = 1) ∧
      schwingerPositiveEnergyWeight k M (u₀ 0) (v₀ 0) = 0 ∧
      Function.Bijective (schwingerDiracMixedBoundaryUpdate k M T u₀ v₀) ∧
      ‖schwingerDiracBoundaryRelativeDet k M T u₀ v₀‖ = 1 ∧
      (-I * Complex.log (schwingerDiracBoundaryRatioDet (k + b * T) k M T u v u₀ v₀)).im =
        (-I * Complex.log (schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T))).im := by
  let E := Real.sqrt (k ^ 2 + M ^ 2)
  let d := Real.sqrt (M ^ 2 + (E + k) ^ 2)
  let x := M / d
  let y := -(E + k) / d
  let e (t : ℝ) := Complex.exp (((E * t : ℝ) : ℂ) * I)
  let u₀ (t : ℝ) := e t * (x : ℂ)
  let v₀ (t : ℝ) := e t * (y : ℂ)
  have hE₀ : 0 < k ^ 2 + M ^ 2 := by positivity
  have hd₀ : 0 < M ^ 2 + (E + k) ^ 2 := by positivity
  have hE : 0 < E := Real.sqrt_pos.mpr hE₀
  have hd : 0 < d := Real.sqrt_pos.mpr hd₀
  have hEsq : E ^ 2 = k ^ 2 + M ^ 2 := Real.sq_sqrt hE₀.le
  have hdsq : d ^ 2 = M ^ 2 + (E + k) ^ 2 := Real.sq_sqrt hd₀.le
  have hFactor : (E - k) * (E + k) = M ^ 2 := by nlinarith only [hEsq]
  have hVec : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    rw [div_pow, div_pow, ← add_div, neg_sq, ← hdsq, div_self (pow_ne_zero _ hd.ne')]
  have hRow₁ : k * x + M * y = -E * x := by
    dsimp only [x, y]
    field_simp [hd.ne'] <;> ring
  have hRow₂ : M * x - k * y = -E * y := by
    dsimp only [x, y]
    field_simp [hd.ne']
    nlinarith only [hEsq]
  have hDerivative (t : ℝ) : HasDerivAt e (e t * ((E : ℂ) * I)) t := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa only [e, Complex.ofReal_mul, mul_one] using ((h.const_mul (E : ℂ)).mul_const I).cexp
  have hMode : IsSchwingerDiracMode 0 k M u₀ v₀ := by
    intro t
    have h₁ := congrArg Complex.ofReal hRow₁
    have h₂ := congrArg Complex.ofReal hRow₂
    push_cast at h₁ h₂
    constructor
    · refine ((hDerivative t).mul_const (x : ℂ)).congr_deriv ?_
      simp only [zero_mul, add_zero, u₀, v₀]
      linear_combination I * e t * h₁
    · refine ((hDerivative t).mul_const (y : ℂ)).congr_deriv ?_
      simp only [zero_mul, add_zero, u₀, v₀]
      linear_combination I * e t * h₂
  have hNorm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hUnit (t : ℝ) : Complex.normSq (u₀ t) + Complex.normSq (v₀ t) = 1 := by
    have H : Complex.normSq (e t) = 1 := by rw [Complex.normSq_eq_norm_sq, hNorm]; norm_num
    simpa only [u₀, v₀, map_mul, H, one_mul, Complex.normSq_ofReal, pow_two] using hVec
  have hAmp (t : ℝ) : schwingerNegativeBandAmplitude k M (u₀ t) (v₀ t) = e t := by
    have h := congrArg Complex.ofReal hVec
    push_cast at h
    change (x : ℂ) * (e t * (x : ℂ)) + (y : ℂ) * (e t * (y : ℂ)) = e t
    linear_combination e t * h
  have hPrep : schwingerPositiveEnergyWeight k M (u₀ 0) (v₀ 0) = 0 := by
    have h := schwinger_negative_band_amplitude_normSq k M hM (u₀ 0) (v₀ 0) (hUnit 0)
    rw [hAmp, Complex.normSq_eq_norm_sq, hNorm] at h
    linarith only [h]
  have hn : schwingerNegativeBandAmplitude k M (u₀ T) (v₀ T) ≠ 0 := by
    rw [hAmp]
    exact Complex.exp_ne_zero _
  have hInv := schwinger_dirac_boundary_pullback_inverse k M T u₀ v₀ hn
  have hRel := (schwinger_dirac_boundary_relative_rank_one k M T u₀ v₀
    (continuous_iff_continuousAt.mpr fun t => (hMode t).1.continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hMode t).2.continuousAt)).2
  refine ⟨u₀, v₀, hMode, hUnit, hPrep, ⟨hInv.1.injective, hInv.2.surjective⟩, ?_, ?_⟩
  · rw [hRel, hAmp, hNorm]
  · rw [schwinger_dirac_boundary_ratio_det _ _ _ _ _ _ _ _ hn, hAmp]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.log_re, norm_div, hNorm, div_one]


/-- The outgoing coefficient of a first variation, divided by the
unperturbed coefficient, is the negative Green trace against the
bulk perturbation. For a trace-free perturbation the jump term
drops out. The first variation is given as a solution of the
inhomogeneous equation with zero initial data. -/
theorem schwinger_dirac_fixed_row_green_trace_variation
    (b k M p T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude p M (u T) (v T) ≠ 0) :
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    schwingerNegativeBandAmplitude p M (x T) (y T) / α =
      -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t)) := by
  dsimp only
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let A (t : ℝ) := (schwingerDiracFrameCoordinates (u t) (v t) (f t) (g t)).1
  let B (t : ℝ) := (schwingerDiracFrameCoordinates (u t) (v t) (f t) (g t)).2
  let d : SchwingerDiracBoundaryData := ((f, g), (0, 0))
  have hu := continuous_iff_continuousAt.mpr (fun t => (hMode t).1.continuousAt)
  have hv := continuous_iff_continuousAt.mpr (fun t => (hMode t).2.continuousAt)
  have hA : Continuous A := (hu.star.mul f.continuous).add (hv.star.mul g.continuous)
  have hB : Continuous B := (hv.neg.mul f.continuous).add (hu.mul g.continuous)
  obtain ⟨_, _, hG⟩ := schwinger_dirac_cauchy_green b k M u v hMode hNorm d
  have h0 : schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0) = d.2 := by
    simp [hx0, hy0, schwingerDiracFrameCoordinates, d]
  have hT := hG x y hVariation h0 T
  have hTerm : schwingerNegativeBandAmplitude p M (x T) (y T) =
      α * (∫ t in 0..T, A t) + β * (∫ t in 0..T, B t) := by
    have h₁ := congrArg Prod.fst hT
    have h₂ := congrArg Prod.snd hT
    change x T = _ at h₁
    change y T = _ at h₂
    rw [h₁, h₂]
    dsimp only [schwingerDiracCauchyGreen, d]
    simp only [zero_add]
    change schwingerNegativeBandAmplitude p M
      (u T * (∫ t in 0..T, A t) - star (v T) * (∫ t in 0..T, B t))
      (v T * (∫ t in 0..T, A t) + star (u T) * (∫ t in 0..T, B t)) = _
    unfold α β schwingerNegativeBandAmplitude
    ring
  have hPoint (t : ℝ) : Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t) =
      -(A t + (β / α) * B t) := by
    have hTr := hTrace t
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hTr
    simp only [schwingerDiracGreenCoincidence, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    dsimp only [A, B, schwingerDiracFrameCoordinates]
    rw [(hSource t).1, (hSource t).2]
    have hDiag : Q t 1 1 = -(Q t 0 0) := by linear_combination hTr
    rw [hDiag]
    field_simp [show α ≠ 0 from hα] <;> ring
  have hInt :
      (∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t)) =
        ∫ t in 0..T, -(A t + (β / α) * B t) :=
    intervalIntegral.integral_congr (fun t _ => hPoint t)
  change schwingerNegativeBandAmplitude p M (x T) (y T) / α =
    -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t))
  rw [hInt, intervalIntegral.integral_neg, neg_neg, hTerm]
  have hBc : Continuous (fun t => (β / α) * B t) := continuous_const.mul hB
  rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 T) (hBc.intervalIntegrable 0 T)]
  have hMul : (∫ t in 0..T, (β / α) * B t) = (β / α) * (∫ t in 0..T, B t) :=
    intervalIntegral.integral_smul (β / α) B
  rw [hMul]
  field_simp [show α ≠ 0 from hα] <;> ring

/-- The physical outgoing row is the fixed-row trace variation
evaluated at the pulse's final kinetic momentum. -/
theorem schwinger_dirac_green_trace_variation
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0) :
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    schwingerNegativeBandAmplitude p M (x T) (y T) / α =
      -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t)) := by
  exact schwinger_dirac_fixed_row_green_trace_variation b k M (k + b * T) T u v hMode hNorm
    Q hTrace f g hSource x y hVariation hx0 hy0 hα

end Coelestis.QuantumFieldTheory
