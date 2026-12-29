import Coelestis.ParticlePhysics.AxialAnomalySmoothT4Graph
import Coelestis.ParticlePhysics.AxialAnomalyNegativeFluxL2

/-!
# Four-torus Dirac closure for signed planar magnetic flux

On a product of two rectangular magnetic two-tori, each planar constant magnetic flux is a
nonzero integer multiple of the flux quantum. The smooth product restriction of the Dirac
operator is essentially self-adjoint on the four-component cell Hilbert space. Its closed
kernel is the embedded product of the planar smooth kernels and has dimension
`|n₁| |n₂|`. The full jointly smooth twisted-periodic graph has the same closure.
The signs may be independent; zero flux is a separate setting.
-/

set_option autoImplicit false

open MeasureTheory LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

variable {K Lx Ly : ℝ}

private theorem signed_planar_blocks [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hn : n ≠ 0) (hFlux : K * Lx * Ly = 2 * Real.pi * n) :
    FiniteDimensional ℂ (LinearMap.ker (l2Dirac K Lx Ly)) ∧
    Module.finrank ℂ (LinearMap.ker (l2Dirac K Lx Ly)) = n.natAbs ∧
    ∃ w : (Bool × (ℕ × Fin n.natAbs)) → TorusL2 K Lx Ly,
      Orthonormal ℂ w ∧
      (Submodule.span ℂ (Set.range fun i =>
        (w i : UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ ∧
      (∀ i, l2Dirac K Lx Ly (w i) ∈ Submodule.span ℂ
        (w '' ((torusLandauBlock n.natAbs) ⁻¹' {torusLandauBlock n.natAbs i}))) ∧
      ∀ i, l2Chirality K Lx Ly (w i) ∈ Submodule.span ℂ {w i} := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  cases n with
  | ofNat N =>
    have hN : 0 < N := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    have hFluxPos : K * Lx * Ly = 2 * Real.pi * (N : ℝ) := by simpa using hFlux
    have hK : 0 < K := by
      have h : 0 < K * (Lx * Ly) := by rw [← mul_assoc, hFluxPos]; positivity
      exact pos_of_mul_pos_left h (mul_nonneg hLx.le hLy.le)
    obtain ⟨hFin, hDim, _⟩ := smoothDirac_ker_finrank hK hLy N hN hFluxPos
    refine ⟨hFin, hDim, torusLandauSpinor hK N hN hFluxPos,
      torusLandauSpinor_orthonormal hK N hN hFluxPos,
      torusLandauSpinor_total hK N hN hFluxPos,
      torusLandauSpinor_dirac_mem hK N hN hFluxPos, ?_⟩
    intro i
    rw [torusLandauSpinor_chirality]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | negSucc m =>
    let N := m + 1
    have hN : 0 < N := Nat.succ_pos m
    have hFluxNeg : K * Lx * Ly = -(2 * Real.pi * (N : ℝ)) := by
      rw [hFlux]
      simp [Int.negSucc_eq, N] <;> ring
    have hK : K < 0 := by
      have h : K * (Lx * Ly) < 0 := by
        rw [← mul_assoc, hFluxNeg]
        exact neg_lt_zero.mpr (by positivity)
      exact neg_of_mul_neg_left h (mul_nonneg hLx.le hLy.le)
    have hFluxPos : (-K) * Lx * Ly = 2 * Real.pi * (N : ℝ) := by
      rw [neg_mul, neg_mul, hFluxNeg, neg_neg]
    obtain ⟨hFin, hDim, _⟩ := smoothDirac_negative_flux_ker_finrank hK hLy N hN hFluxNeg
    obtain ⟨R, hSurj, hDirac, hChirality⟩ :=
      exists_l2_spinor_reflection (Lx := Lx) (Ly := Ly) (neg_neg K).symm
    let w := torusLandauSpinor (Lx := Lx) (Ly := Ly) (neg_pos.mpr hK) N hN hFluxPos
    refine ⟨hFin, hDim, R ∘ w, ?_, ?_, ?_, ?_⟩
    · exact (torusLandauSpinor_orthonormal (neg_pos.mpr hK) N hN hFluxPos).comp_linearIsometryEquiv R
    · let U := R.toLinearIsometry.completion.toContinuousLinearMap
      have hMap := Submodule.topologicalClosure_map U (Submodule.span ℂ (Set.range fun i =>
        (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly))))
      have hTotal := torusLandauSpinor_total (neg_pos.mpr hK) N hN hFluxPos
      have hRange : LinearMap.range U.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hSurj
      rw [show (Submodule.span ℂ (Set.range fun i =>
          (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly)))).topologicalClosure = ⊤ from hTotal,
        Submodule.map_top, hRange, Submodule.map_span, ← Set.range_comp] at hMap
      have hComp : (U.toLinearMap ∘ fun i =>
          (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly))) =
          fun i => (R (w i) : UniformSpace.Completion (TorusL2 K Lx Ly)) :=
        funext fun i => R.toLinearIsometry.completion_apply_coe (w i)
      rw [hComp] at hMap
      exact eq_top_iff.2 hMap
    · intro i
      have hMem := torusLandauSpinor_dirac_mem (neg_pos.mpr hK) N hN hFluxPos i
      have hMapped := Submodule.mem_map_of_mem (f := R.toLinearEquiv.toLinearMap) hMem
      rw [Submodule.map_span, Set.image_image] at hMapped
      change l2Dirac K Lx Ly (R (w i)) ∈ _
      rw [hDirac]
      exact hMapped
    · intro i
      change l2Chirality K Lx Ly (R (w i)) ∈ Submodule.span ℂ {R (w i)}
      rw [hChirality, show l2Chirality (-K) Lx Ly (w i) =
        (if i.1 then (1 : ℂ) else -1) • w i from
        torusLandauSpinor_chirality (neg_pos.mpr hK) N hN hFluxPos i, _root_.map_smul, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The self-adjoint cell Dirac closure and its kernel for two nonzero signed fluxes. -/
theorem signed_torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = n₁.natAbs * n₂.natAbs := by
  classical
  obtain ⟨hfin₁, e₁, w₁, hOrth₁, hTot₁, hblock₁, hChiral₁⟩ :=
    signed_planar_blocks (Lx := L₀) (Ly := L₁) n₁ hn₁ hFlux₁
  obtain ⟨hfin₂, e₂, w₂, hOrth₂, hTot₂, hblock₂, _⟩ :=
    signed_planar_blocks (Lx := L₂) (Ly := L₃) n₂ hn₂ hFlux₂
  let N₁ := n₁.natAbs
  let N₂ := n₂.natAbs
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) := hfin₁
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) := hfin₂
  have hSq : l2Chirality K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁ = 1 := smoothChirality_sq
  have hAnti : l2Chirality K₁ L₀ L₁ * l2Dirac K₁ L₀ L₁ =
      -(l2Dirac K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁) := smoothChirality_anticomm
  have hker := dirac4_ker_eq_productZeroModes (D₂ := l2Dirac K₂ L₂ L₃) l2Dirac_isSymmetric
    l2Chirality_isSymmetric l2Dirac_isSymmetric hSq hAnti
  have hfinK : FiniteDimensional ℂ (LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁)
      (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) := by
    rw [hker, productZeroModes]
    infer_instance
  let β₁ := torusLandauBlock N₁
  let β₂ := torusLandauBlock N₂
  obtain ⟨hon, htot⟩ := tensor_orthonormal_total w₁ w₂ hOrth₁ hOrth₂ hTot₁ hTot₂
  let w : _ → TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ :=
    fun p : (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂)) => w₁ p.1 ⊗ₜ[ℂ] w₂ p.2
  let β := fun p : (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂)) => (β₁ p.1, β₂ p.2)
  have hfin : ∀ a, (β ⁻¹' {a}).Finite := by
    rintro ⟨a₁, a₂⟩
    have h : β ⁻¹' {(a₁, a₂)} = (β₁ ⁻¹' {a₁}) ×ˢ (β₂ ⁻¹' {a₂}) := by
      ext p
      simp [β, Prod.ext_iff]
    rw [h]
    exact (torusLandauBlock_finite N₁ a₁).prod (torusLandauBlock_finite N₂ a₂)
  have hblock : ∀ p, dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w p) ∈
      Submodule.span ℂ (w '' (β ⁻¹' {β p})) := by
    rintro ⟨i, k⟩
    have hgen : ∀ x ∈ w₁ '' (β₁ ⁻¹' {β₁ i}), ∀ y ∈ w₂ '' (β₂ ⁻¹' {β₂ k}),
        x ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (w '' (β ⁻¹' {β (i, k)})) := by
      rintro _ ⟨i', hi', rfl⟩ _ ⟨k', hk', rfl⟩
      refine Submodule.subset_span ⟨(i', k'), ?_, rfl⟩
      have hi' : β₁ i' = β₁ i := hi'
      have hk' : β₂ k' = β₂ k := hk'
      show (β₁ i', β₂ k') = (β₁ i, β₂ k)
      rw [hi', hk']
    have hwk : w₂ k ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ k})) :=
      Submodule.subset_span ⟨k, rfl, rfl⟩
    have hΓi : l2Chirality K₁ L₀ L₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})) := by
      refine Submodule.span_mono ?_ (hChiral₁ i)
      rintro _ rfl
      exact ⟨i, rfl, rfl⟩
    have he : dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w (i, k)) =
        l2Dirac K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] w₂ k +
          l2Chirality K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] l2Dirac K₂ L₂ L₃ (w₂ k) := by
      simp [dirac4, w]
    rw [he]
    exact Submodule.add_mem _ (axial_tmul_mem_of_mem_span hgen (hblock₁ i) hwk)
      (axial_tmul_mem_of_mem_span hgen hΓi (hblock₂ k))
  -- totality of the product family in `L²(T⁴ cell)`
  have hsurj := t4EmbedCompletion_surjective (K₁ := K₁) (L₀ := L₀) (L₁ := L₁) (K₂ := K₂)
    (L₂ := L₂) (L₃ := L₃) n₁ n₂ hFlux₁ hFlux₂
  have htot' : (Submodule.span ℂ (Set.range ((t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w))).topologicalClosure
      = ⊤ := by
    let U := (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃).toContinuousLinearMap
    have hmap := Submodule.topologicalClosure_map U (Submodule.span ℂ (Set.range fun p =>
      ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
        UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))))
    have hrange : LinearMap.range (U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [htot, Submodule.map_top, hrange, Submodule.map_span, ← Set.range_comp] at hmap
    have hfun : (⇑(U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) ∘ fun p =>
        ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
          UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))) =
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w := by
      funext p
      exact LinearIsometry.fromCompletion_apply_coe _ _
    rw [hfun] at hmap
    exact eq_top_iff.2 hmap
  obtain ⟨h1, h2, h3⟩ := blocks_esa_zero_modes
    (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
    (dirac4_isSymmetric l2Dirac_isSymmetric l2Chirality_isSymmetric l2Dirac_isSymmetric)
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) w hon htot' β hfin hblock
  rw [hker] at h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [(productZeroModes_spec (l2Dirac K₁ L₀ L₁) 1 (l2Dirac K₂ L₂ L₃) 1 (fun _ _ => rfl)
    (fun _ _ => rfl)).2.1, e₁, e₂]

/-- The full jointly smooth four-torus graph closes to the signed product Dirac graph. -/
theorem signed_smooth_twisted_torus_dirac_graph_closure
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  exact smooth_twisted_torus_dirac_graph_closure_of_esa
    (signed_torus_four_dim_cell_zero_modes n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂).1

end

end Coelestis.ParticlePhysics
