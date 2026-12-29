import Coelestis.ParticlePhysics.AxialAnomalyIntegralT4Closure

/-!
# Dirac zero modes on rectangular tori with vanishing magnetic flux

The rectangular factors carry the periodic spin structure and have positive periods.
At zero field, the two independent constant spinors span the planar kernel and have
opposite chirality. The planar closed kernel is the image of that smooth kernel.

For integral magnetic fluxes, the four-torus closed kernel is precisely the embedded
product of the planar kernels. A zero-flux plane contributes a factor of two to the
dimension, and a nonzero flux contributes its absolute value. These results use the
constant-field cell model and the full jointly smooth graph of PP-69.

Catalogue id: PP-70.
-/

set_option autoImplicit false

open Complex LinearPMap
open scoped InnerProductSpace TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

private theorem zero_momentum_span_eq_kernel {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (F : Bool × (ℤ × ℤ) → TorusL2 0 Lx Ly) (c : Bool → ℤ × ℤ → ℂ)
    (hon : Orthonormal ℂ F)
    (hTot : (Submodule.span ℂ (Set.range fun p =>
      (F p : UniformSpace.Completion (TorusL2 0 Lx Ly)))).topologicalClosure = ⊤)
    (hDirac : ∀ s m, l2Dirac 0 Lx Ly (F (s, m)) = c s m • F (!s, m))
    (hMomentum : ∀ s m, c s m = 0 ↔ m = (0, 0)) :
    LinearMap.ker (l2Dirac 0 Lx Ly) =
      Submodule.span ℂ (Set.range fun s : Bool => F (s, (0, 0))) := by
  classical
  let w := fun s : Bool => F (s, (0, 0))
  have hi := orthonormal_iff_ite.mp hon
  apply le_antisymm
  · intro v hv
    let v₀ := inner ℂ (w false) v • w false + inner ℂ (w true) v • w true
    have hInner (p : Bool × (ℤ × ℤ)) : inner ℂ (F p) v = inner ℂ (F p) v₀ := by
      obtain ⟨s, m⟩ := p
      change _ = inner ℂ (F (s, m)) (_ • F (false, (0, 0)) + _ • F (true, (0, 0)))
      rw [inner_add_right, inner_smul_right, inner_smul_right, hi, hi]
      by_cases hm : m = (0, 0)
      · subst m
        cases s <;> simp [w]
      · have h := (l2Dirac_isSymmetric (K := 0)) (F (!s, m)) v
        rw [LinearMap.mem_ker.mp hv, inner_zero_right, hDirac,
          Bool.not_not, inner_smul_left] at h
        have hFourier := (mul_eq_zero.mp h).resolve_left
          ((map_ne_zero (starRingEnd ℂ)).2 (mt (hMomentum (!s) m).mp hm))
        rw [hFourier]
        simp [Prod.ext_iff, hm]
    let j := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 0 Lx Ly)
    let b := HilbertBasis.mk (hon.comp_linearIsometry j)
      (le_of_eq hTot.symm)
    have hb (p : Bool × (ℤ × ℤ)) : b p = j (F p) :=
      congrFun (HilbertBasis.coe_mk _ _) p
    have hv₀ : v = v₀ := by
      apply j.injective
      apply b.repr.injective
      apply lp.ext
      funext p
      rw [b.repr_apply_apply, b.repr_apply_apply, hb, j.inner_map_map, j.inner_map_map]
      exact hInner p
    rw [hv₀]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hDirac, (hMomentum s (0, 0)).mpr rfl, zero_smul]


/-- The zero-field smooth planar kernel has an orthonormal basis of two constant spinors
of opposite chirality, exchanged by swapping the spin components. -/
theorem torus_dirac_zero_flux_constant_basis {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ w : Bool → TorusL2 0 Lx Ly,
      Orthonormal ℂ w ∧
      LinearMap.ker (l2Dirac 0 Lx Ly) = Submodule.span ℂ (Set.range w) ∧
      (∀ s, l2Chirality 0 Lx Ly (w s) = (if s then (1 : ℂ) else -1) • w s) ∧
      (∀ s x y, ((w s).1.1 x y, (w s).2.1 x y) = ((w s).1.1 0 0, (w s).2.1 0 0)) ∧
      ∀ s, (((w s).2, (w s).1) : TorusL2 0 Lx Ly) = w (!s) := by
  obtain ⟨F, c, hon, hTot, hDirac, hMomentum, hChirality, hConstant, hSwap⟩ :=
    exists_zero_flux_planar_fourier_family (Lx := Lx) (Ly := Ly)
  exact ⟨fun s => F (s, (0, 0)),
    hon.comp (fun s : Bool => (s, ((0 : ℤ), (0 : ℤ)))) (fun _ _ h => congrArg Prod.fst h),
    zero_momentum_span_eq_kernel F c hon hTot hDirac hMomentum, hChirality, hConstant, hSwap⟩

private theorem zero_flux_planar_kernel_finrank {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    FiniteDimensional ℂ (LinearMap.ker (l2Dirac 0 Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (l2Dirac 0 Lx Ly)) = 2 := by
  obtain ⟨w, hon, hKer, _⟩ := torus_dirac_zero_flux_constant_basis (Lx := Lx) (Ly := Ly)
  rw [hKer]
  exact ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range w),
    (finrank_span_eq_card hon.linearIndependent).trans Fintype.card_bool⟩

/-- The planar periodic zero-field Dirac closure has two zero modes, all coming from
the smooth kernel. -/
theorem torus_dirac_zero_flux_closed_kernel {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    let j := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 0 Lx Ly)
    let T := transportOp (l2Dirac 0 Lx Ly) j
    (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype =
      (LinearMap.ker (l2Dirac 0 Lx Ly)).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker T.closure.toFun).map T.closure.domain.subtype) = 2 := by
  dsimp
  obtain ⟨hFin, hDim⟩ := zero_flux_planar_kernel_finrank (Lx := Lx) (Ly := Ly)
  let := hFin
  obtain ⟨_, b, u, lam, hu, heig⟩ := exists_zero_flux_planar_eigenbasis (Lx := Lx) (Ly := Ly)
  obtain ⟨_, hKer, hMapDim⟩ := eigenbasis_esa_zero_modes (l2Dirac 0 Lx Ly) l2Dirac_isSymmetric
    UniformSpace.Completion.toComplₗᵢ b u hu lam heig
  exact ⟨hKer, hKer.symm ▸ hMapDim.trans hDim⟩

/-- Planar smooth kernel dimension at integral flux, including zero. -/
theorem integral_torus_dirac_kernel_finrank {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * n) :
    FiniteDimensional ℂ (LinearMap.ker (l2Dirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (l2Dirac K Lx Ly)) = (if n = 0 then 2 else n.natAbs) := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  by_cases hn : n = 0
  · have h : K * Lx * Ly = 0 := by simpa [hn] using hFlux
    have hK := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hLy.ne')).resolve_right hLx.ne'
    subst K
    subst n
    simpa using zero_flux_planar_kernel_finrank (Lx := Lx) (Ly := Ly)
  rw [ite_eq_right hn]
  cases n with
  | ofNat N =>
    have hN : 0 < N := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    have hFluxPos : K * Lx * Ly = 2 * Real.pi * (N : ℝ) := by simpa using hFlux
    have hK : 0 < K := by
      have h : 0 < K * (Lx * Ly) := by rw [← mul_assoc, hFluxPos]; positivity
      exact pos_of_mul_pos_left h (mul_nonneg hLx.le hLy.le)
    exact (smoothDirac_ker_finrank hK hLy N hN hFluxPos).imp_right And.left
  | negSucc m =>
    let N := m + 1
    have hN : 0 < N := Nat.succ_pos m
    have hFluxNeg : K * Lx * Ly = -(2 * Real.pi * (N : ℝ)) := by
      rw [hFlux]
      simp [Int.negSucc_eq, N]
      ring
    have hK : K < 0 := by
      have h : K * (Lx * Ly) < 0 := by
        rw [← mul_assoc, hFluxNeg]
        exact neg_lt_zero.mpr (by positivity)
      exact neg_of_mul_neg_left h (mul_nonneg hLx.le hLy.le)
    exact (smoothDirac_negative_flux_ker_finrank hK hLy N hN hFluxNeg).imp_right And.left

/-- The cell Dirac closure has the embedded product kernel at any two integral fluxes.
Each zero-flux factor contributes dimension two and each nonzero factor contributes
the absolute value of its flux integer. -/
theorem integral_torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    let E := t4Embed K₁ L₀ L₁ K₂ L₂ L₃
    let D₁ := l2Dirac K₁ L₀ L₁
    let D₂ := l2Dirac K₂ L₂ L₃
    let T := transportOp (dirac4 D₁ (l2Chirality K₁ L₀ L₁) D₂) E
    T.IsEssentiallySelfAdjoint ∧
      (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype =
        (productZeroModes D₁ D₂).map E.toLinearMap ∧
      Module.finrank ℂ ((productZeroModes D₁ D₂).map E.toLinearMap) =
        (if n₁ = 0 then 2 else n₁.natAbs) * (if n₂ = 0 then 2 else n₂.natAbs) := by
  dsimp
  obtain ⟨hFin₁, hDim₁⟩ := integral_torus_dirac_kernel_finrank n₁ hFlux₁
  obtain ⟨hFin₂, hDim₂⟩ := integral_torus_dirac_kernel_finrank n₂ hFlux₂
  let := hFin₁
  let := hFin₂
  have hSq : l2Chirality K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁ = 1 := smoothChirality_sq
  have hAnti : l2Chirality K₁ L₀ L₁ * l2Dirac K₁ L₀ L₁ =
      -(l2Dirac K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁) := smoothChirality_anticomm
  have hKer := dirac4_ker_eq_productZeroModes (D₂ := l2Dirac K₂ L₂ L₃) l2Dirac_isSymmetric
    l2Chirality_isSymmetric l2Dirac_isSymmetric hSq hAnti
  have hFin : FiniteDimensional ℂ (LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁)
      (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) := by
    rw [hKer, productZeroModes]
    infer_instance
  let := hFin
  obtain ⟨_, b, u, lam, hu, heig⟩ :=
    exists_integral_torus_four_dim_cell_eigenbasis n₁ n₂ hFlux₁ hFlux₂
  obtain ⟨hESA, hClosedKer, hMapDim⟩ := eigenbasis_esa_zero_modes _
    (dirac4_isSymmetric l2Dirac_isSymmetric l2Chirality_isSymmetric l2Dirac_isSymmetric)
    _ b u hu lam heig
  rw [hKer] at hClosedKer hMapDim
  refine ⟨hESA, hClosedKer, hMapDim.trans ?_⟩
  rw [(productZeroModes_spec (l2Dirac K₁ L₀ L₁) 1 (l2Dirac K₂ L₂ L₃) 1
    (fun _ _ => rfl) (fun _ _ => rfl)).2.1, hDim₁, hDim₂]

/-- The zero modes of the closure of the full smooth Dirac graph are the same embedded
products of planar zero modes. -/
theorem fullSmoothDirac4_zero_mode_iff_mem_product {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (u : CellL2Four L₀ L₁ L₂ L₃) :
    (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) ↔
      u ∈ (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap := by
  let T := transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)
  rw [smooth_twisted_torus_dirac_graph_closure_integral_flux n₁ n₂ hFlux₁ hFlux₂,
    ← (integral_torus_four_dim_cell_zero_modes n₁ n₂ hFlux₁ hFlux₂).2.1]
  change (u, 0) ∈ T.closure.graph ↔
    u ∈ (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype
  rw [T.closure.mem_graph_iff]
  constructor
  · rintro ⟨v, hv, hZero⟩
    exact ⟨v, LinearMap.mem_ker.mpr hZero, hv⟩
  · rintro ⟨v, hv, hEq⟩
    exact ⟨v, hEq, LinearMap.mem_ker.mp hv⟩

end

end Coelestis.ParticlePhysics
