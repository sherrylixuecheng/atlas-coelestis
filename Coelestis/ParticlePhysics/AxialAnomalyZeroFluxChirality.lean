import Coelestis.ParticlePhysics.AxialAnomalyZeroFluxKernel
import Coelestis.ParticlePhysics.AxialAnomalyCellChirality
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Chirality of full four-torus Dirac zero modes with a zero-flux plane · PP-71

Take positive periods in both rectangular planes with periodic spin structure and signed
integral magnetic fluxes.
With at least one zero flux, the two chiral subspaces of the closed smooth Dirac kernel
are complementary and have equal dimensions. Each has dimension two at double zero
flux and the magnitude of the nonzero flux at mixed flux. Swapping the spin components in a
zero-flux plane preserves its constant zero modes and reverses product chirality.
-/

set_option autoImplicit false

open LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

/-- The cell zero modes of the closed Dirac graph, realized using the product operator. -/
def fullSmoothDirac4ZeroModes (K₁ L₀ L₁ K₂ L₂ L₃ : ℝ)
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)] :
    Submodule ℂ (CellL2Four L₀ L₁ L₂ L₃) :=
  let T := transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)
  T.closure.graph.comap (LinearMap.id.prod 0)

private theorem balanced_eigenspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Z : Submodule ℂ V) [FiniteDimensional ℂ Z] (Γ F : Module.End ℂ V)
    (hΓ : Function.Involutive Γ) (hF : Function.Involutive F)
    (hAnti : ∀ x, Γ (F x) = -F (Γ x))
    (hΓZ : ∀ x ∈ Z, Γ x ∈ Z) (hFZ : ∀ x ∈ Z, F x ∈ Z)
    (m : ℕ) (hDim : Module.finrank ℂ Z = 2 * m) :
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    P ⊔ N = Z ∧ Disjoint P N ∧ Module.finrank ℂ P = m ∧ Module.finrank ℂ N = m := by
  intro P N
  have hP (x : V) : x ∈ P ↔ x ∈ Z ∧ Γ x = x := by
    simp [P]
  have hN (x : V) : x ∈ N ↔ x ∈ Z ∧ Γ x = -x := by
    simp [N]
  have hJoin : P ⊔ N = Z := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
    refine Submodule.mem_sup.mpr ⟨(2 : ℂ)⁻¹ • (x + Γ x), (hP _).mpr ⟨?_, ?_⟩,
      (2 : ℂ)⁻¹ • (x - Γ x), (hN _).mpr ⟨?_, ?_⟩, ?_⟩
    · exact Z.smul_mem _ (Z.add_mem hx (hΓZ x hx))
    · rw [_root_.map_smul, _root_.map_add, hΓ, add_comm]
    · exact Z.smul_mem _ (Z.sub_mem hx (hΓZ x hx))
    · rw [_root_.map_smul, _root_.map_sub, hΓ, ← smul_neg, neg_sub]
    · module
  have hDis : Disjoint P N := by
    refine Submodule.disjoint_def.mpr fun x hxP hxN => ?_
    have hEq : x = -x := ((hP x).mp hxP).2.symm.trans ((hN x).mp hxN).2
    have hTwice : (2 : ℂ) • x = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact hEq
    exact (smul_eq_zero.mp hTwice).resolve_left (by norm_num)
  have hPN (x : P) : F x ∈ N := by
    obtain ⟨hx, hEigen⟩ := (hP x).mp x.2
    exact (hN _).mpr ⟨hFZ _ hx, by rw [hAnti, hEigen]⟩
  have hNP (x : N) : F x ∈ P := by
    obtain ⟨hx, hEigen⟩ := (hN x).mp x.2
    exact (hP _).mpr ⟨hFZ _ hx, by rw [hAnti, hEigen, _root_.map_neg, neg_neg]⟩
  let e : P ≃ₗ[ℂ] N :=
    { toFun := fun x => ⟨F x, hPN x⟩
      invFun := fun x => ⟨F x, hNP x⟩
      left_inv := fun x => Subtype.ext (hF x)
      right_inv := fun x => Subtype.ext (hF x)
      map_add' := fun x y => Subtype.ext (F.map_add x y)
      map_smul' := fun c x => Subtype.ext (F.map_smul c x) }
  have : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le inf_le_left
  have hSum := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hJoin, hDis.eq_bot, finrank_bot, add_zero, hDim] at hSum
  have hEqual := e.finrank_eq
  exact ⟨hJoin, hDis, by omega, by omega⟩

section Cell

variable {L₀ L₁ L₂ L₃ : ℝ}

private def spinFlip (K Lx Ly : ℝ) :
    Module.End ℂ (TorusL2 K Lx Ly) :=
  (LinearEquiv.prodComm ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)).toLinearMap

private def flipComponent (first : Bool) (ij : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  if first then (ij.1.rev, ij.2) else (ij.1, ij.2.rev)

private def cellSpinFlip (first : Bool) (L₀ L₁ L₂ L₃ : ℝ) :
    Module.End ℂ (CellL2Four L₀ L₁ L₂ L₃) where
  toFun u := WithLp.toLp 2 fun ij => u (flipComponent first ij)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cellSpinFlip_involutive (first : Bool) :
    Function.Involutive (cellSpinFlip first L₀ L₁ L₂ L₃) := by
  intro x
  refine PiLp.ext fun ⟨i, j⟩ => ?_
  change x (flipComponent first (flipComponent first (i, j))) = x (i, j)
  cases first <;> simp [flipComponent]

private theorem cellSpinFlip_anticomm (first : Bool) (x : CellL2Four L₀ L₁ L₂ L₃) :
    cellChirality4 L₀ L₁ L₂ L₃ (cellSpinFlip first L₀ L₁ L₂ L₃ x) =
      -cellSpinFlip first L₀ L₁ L₂ L₃ (cellChirality4 L₀ L₁ L₂ L₃ x) := by
  refine PiLp.ext fun ⟨i, j⟩ => ?_
  change (cellT4Sign i * cellT4Sign j) • x (flipComponent first (i, j)) =
    -((cellT4Sign (flipComponent first (i, j)).1 * cellT4Sign (flipComponent first (i, j)).2) •
      x (flipComponent first (i, j)))
  cases first <;> fin_cases i <;> fin_cases j <;> simp [flipComponent, cellT4Sign]

variable {K₁ K₂ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]

private def spinFlipTensor (first : Bool) :
    Module.End ℂ (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :=
  TensorProduct.map (if first then spinFlip K₁ L₀ L₁ else LinearMap.id)
    (if first then LinearMap.id else spinFlip K₂ L₂ L₃)

private theorem cellSpinFlip_intertwine (first : Bool)
    (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    cellSpinFlip first L₀ L₁ L₂ L₃ (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w) =
      t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (spinFlipTensor first w) := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => simp [_root_.map_add, hu, hv]
  | tmul u v =>
    simp only [spinFlipTensor, TensorProduct.map_tmul, t4Embed_tmul]
    refine PiLp.ext fun ⟨i, j⟩ => ?_
    change cellTensorLin L₀ L₁ L₂ L₃ (cellEmbed K₁ L₀ L₁ u) (cellEmbed K₂ L₂ L₃ v)
        (flipComponent first (i, j)) = _
    cases first <;> fin_cases i <;> fin_cases j <;> rfl

private theorem planar_chirality_preserves_ker {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (x : TorusL2 K Lx Ly) (hx : x ∈ LinearMap.ker (l2Dirac K Lx Ly)) :
    l2Chirality K Lx Ly x ∈ LinearMap.ker (l2Dirac K Lx Ly) := by
  have h := LinearMap.congr_fun (smoothChirality_anticomm (K := K) (Lx := Lx) (Ly := Ly)) x
  change l2Chirality K Lx Ly (l2Dirac K Lx Ly x) = -l2Dirac K Lx Ly (l2Chirality K Lx Ly x) at h
  rw [LinearMap.mem_ker.mp hx, _root_.map_zero, zero_eq_neg] at h
  exact LinearMap.mem_ker.mpr h

private theorem cell_map_preserves_product_kernel
    (F₁ : Module.End ℂ (TorusL2 K₁ L₀ L₁)) (F₂ : Module.End ℂ (TorusL2 K₂ L₂ L₃))
    (C : Module.End ℂ (CellL2Four L₀ L₁ L₂ L₃))
    (h₁ : ∀ x ∈ LinearMap.ker (l2Dirac K₁ L₀ L₁), F₁ x ∈ LinearMap.ker (l2Dirac K₁ L₀ L₁))
    (h₂ : ∀ x ∈ LinearMap.ker (l2Dirac K₂ L₂ L₃), F₂ x ∈ LinearMap.ker (l2Dirac K₂ L₂ L₃))
    (hC : ∀ w, C (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w) =
      t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (TensorProduct.map F₁ F₂ w)) :
    ∀ x ∈ (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
      (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap,
      C x ∈ (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  let Z₁ := LinearMap.ker (l2Dirac K₁ L₀ L₁)
  let Z₂ := LinearMap.ker (l2Dirac K₂ L₂ L₃)
  let F₁' : Module.End ℂ Z₁ := (F₁ ∘ₗ Z₁.subtype).codRestrict _ fun x => h₁ x x.2
  let F₂' : Module.End ℂ Z₂ := (F₂ ∘ₗ Z₂.subtype).codRestrict _ fun x => h₂ x x.2
  let w' := TensorProduct.map F₁' F₂' w
  refine ⟨TensorProduct.map Z₁.subtype Z₂.subtype w', ⟨w', rfl⟩, ?_⟩
  change t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (TensorProduct.map Z₁.subtype Z₂.subtype w') =
    C (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (TensorProduct.map Z₁.subtype Z₂.subtype w))
  rw [hC]
  congr 1
  simp only [w', TensorProduct.map_map]
  rfl

end Cell


private theorem spinFlip_preserves_zero_field_ker {Lx Ly : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Ly)]
    (x : TorusL2 0 Lx Ly) (hx : x ∈ LinearMap.ker (l2Dirac 0 Lx Ly)) :
    spinFlip 0 Lx Ly x ∈ LinearMap.ker (l2Dirac 0 Lx Ly) := by
  obtain ⟨w, _, hSpan, _, _, hSwap⟩ := torus_dirac_zero_flux_constant_basis (Lx := Lx) (Ly := Ly)
  rw [hSpan] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    change (((w s).2, (w s).1) : TorusL2 0 Lx Ly) ∈ _
    rw [hSwap]
    exact Submodule.subset_span (Set.mem_range_self (!s))
  | zero =>
    rw [_root_.map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy => simpa only [_root_.map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [_root_.map_smul] using Submodule.smul_mem _ a hx

private theorem field_eq_zero_of_flux_zero {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (hFlux : K * Lx * Ly = 2 * Real.pi * (0 : ℤ)) : K = 0 := by
  have h : K * (Lx * Ly) = 0 := by simpa [← mul_assoc] using hFlux
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos Fact.out Fact.out))

/-- At least one zero planar flux gives a direct sum with the same multiplicity of each chirality. -/
theorem fullSmoothDirac4_zero_mode_zero_flux_chirality
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (hZero : n₁ = 0 ∨ n₂ = 0) :
    let Z := fullSmoothDirac4ZeroModes K₁ L₀ L₁ K₂ L₂ L₃
    let Γ : Module.End ℂ (CellL2Four L₀ L₁ L₂ L₃) := (cellChirality4 L₀ L₁ L₂ L₃).toLinearMap
    let P := Z ⊓ Γ.eigenspace 1
    let N := Z ⊓ Γ.eigenspace (-1)
    let m := if n₁ = 0 then (if n₂ = 0 then 2 else n₂.natAbs) else n₁.natAbs
    P ⊔ N = Z ∧ Disjoint P N ∧ Module.finrank ℂ P = m ∧ Module.finrank ℂ N = m := by
  dsimp only
  let Z := fullSmoothDirac4ZeroModes K₁ L₀ L₁ K₂ L₂ L₃
  let Γ : Module.End ℂ (CellL2Four L₀ L₁ L₂ L₃) := (cellChirality4 L₀ L₁ L₂ L₃).toLinearMap
  let m := if n₁ = 0 then (if n₂ = 0 then 2 else n₂.natAbs) else n₁.natAbs
  let W := (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap
  obtain ⟨_, _, hRank⟩ := integral_torus_four_dim_cell_zero_modes n₁ n₂ hFlux₁ hFlux₂
  have hZ : Z = W := by
    ext u
    rw [← fullSmoothDirac4_zero_mode_iff_mem_product n₁ n₂ hFlux₁ hFlux₂ u,
      smooth_twisted_torus_dirac_graph_closure_integral_flux n₁ n₂ hFlux₁ hFlux₂] <;> rfl
  have hDim : Module.finrank ℂ Z = 2 * m := by
    rw [hZ]
    change Module.finrank ℂ W = 2 * m
    rw [hRank]
    rcases hZero with h₁ | h₂
    · simp [m, h₁]
    · by_cases h₁ : n₁ = 0 <;> simp [m, h₁, h₂, mul_comm]
  have hMPos : 0 < m := by
    dsimp [m]
    split_ifs with h₁ h₂
    · omega
    · exact Int.natAbs_pos.mpr h₂
    · exact Int.natAbs_pos.mpr h₁
  have : FiniteDimensional ℂ Z := FiniteDimensional.of_finrank_pos (by rw [hDim]; omega)
  have hΓZ : ∀ x ∈ Z, Γ x ∈ Z := by
    rw [hZ]
    exact cell_map_preserves_product_kernel _ _ Γ planar_chirality_preserves_ker
      planar_chirality_preserves_ker cellChirality4_intertwine
  rcases hZero with h₁ | h₂
  · have hK : K₁ = 0 := field_eq_zero_of_flux_zero (h₁ ▸ hFlux₁)
    have hFlip : ∀ x ∈ Z, cellSpinFlip true L₀ L₁ L₂ L₃ x ∈ Z := by
      rw [hZ]
      refine cell_map_preserves_product_kernel (spinFlip K₁ L₀ L₁) LinearMap.id _ ?_
        (fun _ hx => hx) (cellSpinFlip_intertwine true)
      subst K₁
      exact spinFlip_preserves_zero_field_ker
    exact balanced_eigenspaces Z Γ (cellSpinFlip true L₀ L₁ L₂ L₃)
      (cellChirality4_involutive L₀ L₁ L₂ L₃) (cellSpinFlip_involutive true)
      (cellSpinFlip_anticomm true) hΓZ hFlip m hDim
  · have hK : K₂ = 0 := field_eq_zero_of_flux_zero (h₂ ▸ hFlux₂)
    have hFlip : ∀ x ∈ Z, cellSpinFlip false L₀ L₁ L₂ L₃ x ∈ Z := by
      rw [hZ]
      refine cell_map_preserves_product_kernel LinearMap.id (spinFlip K₂ L₂ L₃) _
        (fun _ hx => hx) ?_ (cellSpinFlip_intertwine false)
      subst K₂
      exact spinFlip_preserves_zero_field_ker
    exact balanced_eigenspaces Z Γ (cellSpinFlip false L₀ L₁ L₂ L₃)
      (cellChirality4_involutive L₀ L₁ L₂ L₃) (cellSpinFlip_involutive false)
      (cellSpinFlip_anticomm false) hΓZ hFlip m hDim

end

end Coelestis.ParticlePhysics
