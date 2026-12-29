import Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index
import Coelestis.ParticlePhysics.AxialAnomalyNegativeFlux

/-!
# The negative-flux magnetic torus Dirac closure

For a rectangular magnetic two-torus with positive periods and negative quantized flux
of magnitude N, the smooth Dirac operator is essentially self-adjoint in the completion
for the cell inner product. Its closure has exactly the N-dimensional image of the
smooth kernel. Every smooth representative of a closed zero mode has negative chirality.
The proof transports the positive-flux Landau blocks by reflection and spinor exchange.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable section

variable {K Lx Ly : ℝ}

open Complex MeasureTheory

private theorem reflectSpinor_inner {K' : ℝ}
    (R : TorusSpinor K Lx Ly ≃ₗ[ℂ] TorusSpinor K' Lx Ly)
    (hReflect : ∀ (ψ : TorusSpinor K Lx Ly) (x y : ℝ),
      (R ψ).1.1 x y = ψ.2.1 x (-y) ∧ (R ψ).2.1 x y = ψ.1.1 x (-y))
    (hLx : 0 < Lx) (hLy : 0 < Ly) (ψ φ : TorusSpinor K Lx Ly) :
    spinorInner (R ψ) (R φ) = spinorInner ψ φ := by
  unfold spinorInner
  rw [cell_integral_eq_xy hLx.le hLy.le
      (continuous_spinorDensity (R ψ) (R φ)),
    cell_integral_eq_xy hLx.le hLy.le (continuous_spinorDensity
      (K := K) (Lx := Lx) (Ly := Ly) ψ φ)]
  apply intervalIntegral.integral_congr
  intro x _
  let F : ℝ → ℂ := fun y => spinorDensity ψ φ (x, y)
  have hPer (y : ℝ) : F (y + Ly) = F y := by
    simp only [F, spinorDensity, ψ.1.2.2.1, ψ.2.2.2.1, φ.1.2.2.1, φ.2.2.2.1]
  calc
    (∫ y in (0 : ℝ)..Ly, spinorDensity (R ψ) (R φ) (x, y)) =
        ∫ y in (0 : ℝ)..Ly, F (Ly - y) := by
      apply intervalIntegral.integral_congr
      intro y _
      change spinorDensity (R ψ) (R φ) (x, y) = F (Ly - y)
      rw [show Ly - y = -y + Ly by ring, hPer]
      simp only [F, spinorDensity, (hReflect ψ x y).1, (hReflect ψ x y).2,
        (hReflect φ x y).1, (hReflect φ x y).2, add_comm]
    _ = ∫ y in (0 : ℝ)..Ly, F y := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := Ly) F Ly)

private theorem reflectL2_completion_surjective [Fact (0 < Lx)] [Fact (0 < Ly)]
    {K' : ℝ} (R : TorusL2 K Lx Ly ≃ₗᵢ[ℂ] TorusL2 K' Lx Ly) :
    Function.Surjective R.toLinearIsometry.completion := by
  intro z
  change z ∈ Set.range _
  refine UniformSpace.Completion.induction_on z
    R.toLinearIsometry.completion.isometry.isClosedEmbedding.isClosed_range ?_
  intro ψ
  refine ⟨(R.symm ψ : TorusL2 K Lx Ly), ?_⟩
  rw [LinearIsometry.completion_apply_coe]
  exact congrArg ((↑) : TorusL2 K' Lx Ly → UniformSpace.Completion (TorusL2 K' Lx Ly))
    (R.apply_symm_apply ψ)

/-- The self-adjoint closure at negative quantized flux and its smooth zero-mode kernel. -/
theorem torus_l2_zero_modes_negative_flux [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : K < 0)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = -(2 * Real.pi * N)) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = -ψ := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  have hFluxPositive : (-K) * Lx * Ly = 2 * Real.pi * N := by
    rw [neg_mul, neg_mul, hFlux, neg_neg]
  obtain ⟨hFinite, hDim, hChi⟩ := smoothDirac_negative_flux_ker_finrank hK hLy N hN hFlux
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K Lx Ly)) := hFinite
  let w := torusLandauSpinor (Lx := Lx) (Ly := Ly) (neg_pos.mpr hK) N hN hFluxPositive
  obtain ⟨reflection, hComponents, hIntertwine⟩ :=
    exists_reflectSpinorEquiv (Lx := Lx) (Ly := Ly) (neg_neg K).symm
  let isometricReflection : TorusL2 (-K) Lx Ly ≃ₗᵢ[ℂ] TorusL2 K Lx Ly :=
    (show TorusL2 (-K) Lx Ly ≃ₗ[ℂ] TorusL2 K Lx Ly from reflection).isometryOfInner
      (fun ψ φ => reflectSpinor_inner reflection hComponents hLx hLy ψ φ)
  let R := isometricReflection.toLinearIsometry
  let j := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)
  have hOrth : Orthonormal ℂ (R ∘ w) :=
    (torusLandauSpinor_orthonormal (neg_pos.mpr hK) N hN hFluxPositive).comp_linearIsometry R
  have hTotal : (Submodule.span ℂ (Set.range (j ∘ R ∘ w))).topologicalClosure = ⊤ := by
    have hDense := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (torusLandauSpinor_total (neg_pos.mpr hK) N hN hFluxPositive)
    have hSurj : Function.Surjective R.completion :=
      reflectL2_completion_surjective isometricReflection
    have hImage := hSurj.denseRange.dense_image R.completion.continuous hDense
    have hMap := Submodule.map_span R.completion.toLinearMap
      (Set.range fun i => (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly)))
    rw [← Set.range_comp] at hMap
    have hRange : R.completion ∘ (fun i => (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly))) =
        j ∘ R ∘ w := funext fun i => R.completion_apply_coe (w i)
    have hMapped : Dense ((Submodule.span ℂ (Set.range fun i =>
        (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly)))).map
        R.completion.toLinearMap : Set (UniformSpace.Completion (TorusL2 K Lx Ly))) := by
      rw [Submodule.map_coe]
      exact hImage
    rw [hMap] at hMapped
    have hMapped' : Dense (Submodule.span ℂ (Set.range
      (R.completion ∘ fun i => (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly)))) :
        Set (UniformSpace.Completion (TorusL2 K Lx Ly))) := hMapped
    rw [hRange] at hMapped'
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hMapped'
  have hBlock (i : _) : l2Dirac K Lx Ly ((R ∘ w) i) ∈
      Submodule.span ℂ ((R ∘ w) '' ((torusLandauBlock N) ⁻¹' {torusLandauBlock N i})) := by
    have hMem := torusLandauSpinor_dirac_mem (neg_pos.mpr hK) N hN hFluxPositive i
    have hMapped := Submodule.mem_map_of_mem (f := R.toLinearMap) hMem
    rw [Submodule.map_span, Set.image_image] at hMapped
    have hComm : l2Dirac K Lx Ly (R (w i)) = R (l2Dirac (-K) Lx Ly (w i)) := by
      change smoothDirac K Lx Ly (reflection (w i)) = reflection (smoothDirac (-K) Lx Ly (w i))
      exact hIntertwine (w i)
    rw [Function.comp_apply, hComm]
    exact hMapped
  obtain ⟨hESA, hKer, hMapDim⟩ := blocks_esa_zero_modes (l2Dirac K Lx Ly) l2Dirac_isSymmetric
    j (R ∘ w) hOrth hTotal (torusLandauBlock N) (torusLandauBlock_finite N) hBlock
  exact ⟨hESA, hKer, hMapDim.trans hDim, hChi⟩

/-- The planar reflection is isometric in the cell norm, intertwines Dirac, and reverses
chirality. Its extension to the completion is surjective. -/
theorem exists_l2_spinor_reflection [Fact (0 < Lx)] [Fact (0 < Ly)] {K' : ℝ}
    (hField : K' = -K) :
    ∃ R : TorusL2 K Lx Ly ≃ₗᵢ[ℂ] TorusL2 K' Lx Ly,
      Function.Surjective R.toLinearIsometry.completion ∧
      (∀ ψ, l2Dirac K' Lx Ly (R ψ) = R (l2Dirac K Lx Ly ψ)) ∧
      ∀ ψ, l2Chirality K' Lx Ly (R ψ) = -(R (l2Chirality K Lx Ly ψ)) := by
  obtain ⟨reflection, hComponents, hDirac⟩ :=
    exists_reflectSpinorEquiv (Lx := Lx) (Ly := Ly) hField
  let R : TorusL2 K Lx Ly ≃ₗᵢ[ℂ] TorusL2 K' Lx Ly :=
    (show TorusL2 K Lx Ly ≃ₗ[ℂ] TorusL2 K' Lx Ly from reflection).isometryOfInner
      (fun ψ φ => reflectSpinor_inner reflection hComponents Fact.out Fact.out ψ φ)
  refine ⟨R, reflectL2_completion_surjective R, hDirac, ?_⟩
  intro ψ
  change smoothChirality K' Lx Ly (reflection ψ) =
    -(reflection (smoothChirality K Lx Ly ψ))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> funext x y
  · change (reflection ψ).1.1 x y = - (reflection (smoothChirality K Lx Ly ψ)).1.1 x y
    rw [(hComponents ψ x y).1, (hComponents (smoothChirality K Lx Ly ψ) x y).1]
    change ψ.2.1 x (-y) = -(-ψ.2.1 x (-y))
    exact (neg_neg _).symm
  · change -(reflection ψ).2.1 x y = -(reflection (smoothChirality K Lx Ly ψ)).2.1 x y
    rw [(hComponents ψ x y).2, (hComponents (smoothChirality K Lx Ly ψ) x y).2]
    rfl

end

end Coelestis.ParticlePhysics
