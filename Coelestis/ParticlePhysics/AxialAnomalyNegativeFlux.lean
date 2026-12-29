import Coelestis.ParticlePhysics.AxialAnomalyTorusDirac

/-!
# Smooth Dirac zero modes at negative quantized flux

PP-65. Written by GPT-6.2 Sol medium, reusing the positive-flux theorem
by Claude Opus 5.5 medium. On a rectangular magnetic two-torus of positive periods, a uniform
field of negative quantized flux has an N-dimensional smooth Dirac kernel.
Every zero mode has negative chirality. Reflection of the second coordinate
and exchange of spinor components transport the positive-flux result.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable section

open Complex

private def reflectFunction {K K' Lx Ly : ℝ} (hField : K' = -K) :
    torusSmooth K Lx Ly →ₗ[ℂ] torusSmooth K' Lx Ly where
  toFun ψ := by
    refine ⟨fun x y => ψ.1 x (-y), ?_⟩
    obtain ⟨hSmooth, hPeriodic, hTwist⟩ := ψ.2
    refine ⟨hSmooth.comp (contDiff_fst.prodMk contDiff_snd.neg), ?_, ?_⟩
    · intro x y
      change ψ.1 x (-(y + Ly)) = ψ.1 x (-y)
      have h := hPeriodic x (-(y + Ly))
      rw [show -(y + Ly) + Ly = -y by ring] at h
      exact h.symm
    · intro x y
      change ψ.1 (x + Lx) (-y) = cexp (↑(K' * Lx * y) * I) * ψ.1 x (-y)
      rw [hTwist, hField, show K * Lx * -y = -K * Lx * y by ring]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def reflectSpinor {K K' Lx Ly : ℝ} (hField : K' = -K) :
    TorusSpinor K Lx Ly →ₗ[ℂ] TorusSpinor K' Lx Ly :=
  LinearMap.prod ((reflectFunction hField).comp (LinearMap.snd ℂ _ _))
    ((reflectFunction hField).comp (LinearMap.fst ℂ _ _))

private theorem reflectSpinor_twice {K K' Lx Ly : ℝ} (hField : K' = -K) (hBack : K = -K')
    (ψ : TorusSpinor K Lx Ly) :
    reflectSpinor hBack (reflectSpinor hField ψ) = ψ := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · funext x y
    change ψ.1.1 x (- -y) = ψ.1.1 x y
    rw [neg_neg]
  · funext x y
    change ψ.2.1 x (- -y) = ψ.2.1 x y
    rw [neg_neg]

private theorem reflect_partials {K Lx Ly : ℝ} (ψ : torusSmooth K Lx Ly) (x y : ℝ) :
    partialX (fun u v => ψ.1 u (-v)) x y = partialX ψ.1 x (-y) ∧
      partialY (fun u v => ψ.1 u (-v)) x y = -partialY ψ.1 x (-y) := by
  have hSmooth := (torusSmooth_le ψ.2).1
  have hReflect : ContDiff ℝ 1 (Function.uncurry (fun u v => ψ.1 u (-v))) :=
    hSmooth.comp (contDiff_fst.prodMk contDiff_snd.neg)
  have hOld := (hSmooth.differentiable one_ne_zero).differentiableAt (x := (x, -y))
  have hNew := (hReflect.differentiable one_ne_zero).differentiableAt (x := (x, y))
  refine ⟨(hasDerivAt_partialX hNew).unique (hasDerivAt_partialX hOld), ?_⟩
  have hNeg : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
  have hChain := (hasDerivAt_partialY hOld).scomp y hNeg
  change HasDerivAt (fun t : ℝ => ψ.1 x (-t)) ((-1 : ℝ) • partialY ψ.1 x (-y)) y at hChain
  exact (hasDerivAt_partialY hNew).unique (by simpa only [neg_one_smul] using hChain)

private theorem reflectSpinor_dirac {K K' Lx Ly : ℝ} (hField : K' = -K)
    (ψ : TorusSpinor K Lx Ly) :
    smoothDirac K' Lx Ly (reflectSpinor hField ψ) =
      reflectSpinor hField (smoothDirac K Lx Ly ψ) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · funext x y
    change I * landauRaise K' (fun u v => ψ.1.1 u (-v)) x y =
      -I * landauLower K ψ.1.1 x (-y)
    obtain ⟨hX, hY⟩ := reflect_partials ψ.1 x y
    rw [landauRaise, landauLower, hX, hY, hField]
    push_cast
    ring
  · funext x y
    change -I * landauLower K' (fun u v => ψ.2.1 u (-v)) x y =
      I * landauRaise K ψ.2.1 x (-y)
    obtain ⟨hX, hY⟩ := reflect_partials ψ.2 x y
    rw [landauRaise, landauLower, hX, hY, hField]
    push_cast
    ring

private def reflectKernel {K K' Lx Ly : ℝ} (hField : K' = -K) :
    LinearMap.ker (smoothDirac K Lx Ly) →ₗ[ℂ] LinearMap.ker (smoothDirac K' Lx Ly) where
  toFun ψ := ⟨reflectSpinor hField ψ.1, by
    rw [LinearMap.mem_ker, reflectSpinor_dirac, LinearMap.mem_ker.mp ψ.2, map_zero]⟩
  map_add' ψ φ := Subtype.ext (map_add (reflectSpinor hField) ψ.1 φ.1)
  map_smul' c ψ := Subtype.ext ((reflectSpinor hField).map_smul c ψ.1)

/-- For flux `K Lx Ly = -2πN` with `N > 0`, the smooth kernel has dimension `N`
and every zero mode has chirality `-1`. -/
theorem smoothDirac_negative_flux_ker_finrank {K Lx Ly : ℝ} (hK : K < 0)
    (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = -(2 * Real.pi * N)) :
    FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothDirac K Lx Ly)) = N ∧
      ∀ ψ ∈ LinearMap.ker (smoothDirac K Lx Ly), smoothChirality K Lx Ly ψ = -ψ := by
  have hFluxPositive : (-K) * Lx * Ly = 2 * Real.pi * N := by
    rw [neg_mul, neg_mul, hFlux, neg_neg]
  obtain ⟨hFinite, hDimension, _⟩ :=
    smoothDirac_ker_finrank (neg_pos.mpr hK) hLy N hN hFluxPositive
  let E : LinearMap.ker (smoothDirac K Lx Ly) ≃ₗ[ℂ]
      LinearMap.ker (smoothDirac (-K) Lx Ly) :=
    { reflectKernel (K := K) (K' := -K) rfl with
      invFun := reflectKernel (K := -K) (K' := K) (neg_neg K).symm
      left_inv := fun ψ => Subtype.ext (reflectSpinor_twice rfl (neg_neg K).symm ψ.1)
      right_inv := fun ψ => Subtype.ext (reflectSpinor_twice (neg_neg K).symm rfl ψ.1) }
  have hFiniteNegative : FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) :=
    Module.Finite.equiv E.symm
  refine ⟨hFiniteNegative, E.finrank_eq.trans hDimension, ?_⟩
  intro ψ hψ
  have hPositive : reflectSpinor (K := K) (K' := -K) rfl ψ ∈
      LinearMap.ker (smoothDirac (-K) Lx Ly) :=
    (reflectKernel (K := K) (K' := -K) rfl ⟨ψ, hψ⟩).2
  have hZero := ((smoothDirac_mem_ker (neg_pos.mpr hK) hLy N hN hFluxPositive _).1 hPositive).2
  have hFirst : ψ.1 = 0 := by
    refine Subtype.ext ?_
    funext x y
    have h := congrArg (fun f : torusSmooth (-K) Lx Ly => f.1 x (-y)) hZero
    change ψ.1.1 x (- -y) = 0 at h
    change ψ.1.1 x y = 0
    simpa only [neg_neg] using h
  refine Prod.ext ?_ ?_
  · change ψ.1 = -ψ.1
    simp [hFirst]
  · rfl

/-- Vertical reflection and component exchange give a linear equivalence between the smooth
spinor domains for opposite fields, intertwining their Dirac operators. -/
theorem exists_reflectSpinorEquiv {K K' Lx Ly : ℝ} (hField : K' = -K) :
    ∃ R : TorusSpinor K Lx Ly ≃ₗ[ℂ] TorusSpinor K' Lx Ly,
      (∀ (ψ : TorusSpinor K Lx Ly) (x y : ℝ),
        (R ψ).1.1 x y = ψ.2.1 x (-y) ∧ (R ψ).2.1 x y = ψ.1.1 x (-y)) ∧
      ∀ ψ, smoothDirac K' Lx Ly (R ψ) = R (smoothDirac K Lx Ly ψ) := by
  have hBack : K = -K' := by rw [hField, neg_neg]
  let R : TorusSpinor K Lx Ly ≃ₗ[ℂ] TorusSpinor K' Lx Ly :=
    { reflectSpinor hField with
      invFun := reflectSpinor hBack
      left_inv := reflectSpinor_twice hField hBack
      right_inv := reflectSpinor_twice hBack hField }
  exact ⟨R, fun _ _ _ => ⟨rfl, rfl⟩, reflectSpinor_dirac hField⟩

end

end Coelestis.ParticlePhysics
