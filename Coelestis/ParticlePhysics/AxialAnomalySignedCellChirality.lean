import Coelestis.ParticlePhysics.AxialAnomalySignedT4Closure
import Coelestis.ParticlePhysics.AxialAnomalyCellChirality

/-!
# Chirality of the full smooth four-torus zero modes at nonzero signed flux · PP-68

The two rectangular magnetic planes have positive periods and nonzero signed integer fluxes
`n₁` and `n₂`. On the four-component cell `L²` space, every zero mode of the closed full smooth
Dirac graph is an eigenvector of the cell chirality with eigenvalue `sign (n₁ n₂)`. The cell
chirality acts on the entire space as in PP-64.1. This eigenvalue claim concerns its action on
the Dirac zero modes. The planar zero-mode chiralities multiply under the tensor embedding.
-/

set_option autoImplicit false

open LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

private theorem planar_zero_mode_chirality {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hn : n ≠ 0) (hFlux : K * Lx * Ly = 2 * Real.pi * n)
    (v : TorusL2 K Lx Ly) (hv : v ∈ LinearMap.ker (l2Dirac K Lx Ly)) :
    l2Chirality K Lx Ly v = (n.sign : ℂ) • v := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  cases n with
  | ofNat N =>
    have hN : 0 < N := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    have hFluxPos : K * Lx * Ly = 2 * Real.pi * (N : ℝ) := by simpa using hFlux
    have hK : 0 < K := by
      have h : 0 < K * (Lx * Ly) := by rw [← mul_assoc, hFluxPos]; positivity
      exact pos_of_mul_pos_left h (mul_nonneg hLx.le hLy.le)
    rw [show Int.sign (Int.ofNat N) = 1 from Int.sign_natCast_of_ne_zero (Nat.ne_of_gt hN)]
    simp only [Int.cast_one, one_smul]
    change smoothChirality K Lx Ly v = v
    exact (smoothDirac_ker_finrank hK hLy N hN hFluxPos).2.2 v hv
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
    rw [show Int.sign (Int.negSucc m) = -1 from rfl]
    simpa using (torus_l2_zero_modes_negative_flux hK N hN hFluxNeg).2.2.2 v hv

/-- Every zero mode of the closed full smooth Dirac graph has the product of the flux signs. -/
theorem fullSmoothDirac4_zero_mode_signed_chirality
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂)
    (u : CellL2Four L₀ L₁ L₂ L₃)
    (hMode : (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃
      (dirac4Field K₁ K₂))) :
    cellChirality4 L₀ L₁ L₂ L₃ u = ((n₁ * n₂).sign : ℂ) • u := by
  let D₁ := l2Dirac K₁ L₀ L₁
  let D₂ := l2Dirac K₂ L₂ L₃
  let Γ₁ := l2Chirality K₁ L₀ L₁
  let Γ₂ := l2Chirality K₂ L₂ L₃
  let E := t4Embed K₁ L₀ L₁ K₂ L₂ L₃
  let T := transportOp (dirac4 D₁ Γ₁ D₂) E
  rw [signed_smooth_twisted_torus_dirac_graph_closure n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂] at hMode
  change (u, 0) ∈ T.closure.graph at hMode
  obtain ⟨v, hVu, hVZero⟩ := T.closure.mem_graph_iff.mp hMode
  have hImage : u ∈ (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype :=
    ⟨v, LinearMap.mem_ker.mpr hVZero, hVu⟩
  have hKernel : (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype =
      (productZeroModes D₁ D₂).map E.toLinearMap :=
    (signed_torus_four_dim_cell_zero_modes n₁ n₂ hn₁ hn₂ hFlux₁ hFlux₂).2.1
  rw [hKernel] at hImage
  obtain ⟨w, hw, rfl⟩ := hImage
  change cellChirality4 L₀ L₁ L₂ L₃ (E w) = _
  rw [cellChirality4_intertwine]
  have hAction : chirality4 Γ₁ Γ₂ w = ((n₁ * n₂).sign : ℂ) • w := by
    obtain ⟨z, rfl⟩ := hw
    let incl := TensorProduct.map (LinearMap.ker D₁).subtype (LinearMap.ker D₂).subtype
    have h : chirality4 Γ₁ Γ₂ ∘ₗ incl = ((n₁ * n₂).sign : ℂ) • incl := by
      refine TensorProduct.ext' fun a b => ?_
      have h₁ : Γ₁ (a : TorusL2 K₁ L₀ L₁) = (n₁.sign : ℂ) • (a : TorusL2 K₁ L₀ L₁) :=
        planar_zero_mode_chirality n₁ hn₁ hFlux₁ a a.2
      have h₂ : Γ₂ (b : TorusL2 K₂ L₂ L₃) = (n₂.sign : ℂ) • (b : TorusL2 K₂ L₂ L₃) :=
        planar_zero_mode_chirality n₂ hn₂ hFlux₂ b b.2
      simp [incl, chirality4, h₁, h₂, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul, Int.sign_mul, Int.cast_mul, mul_comm]
    exact LinearMap.congr_fun h z
  rw [hAction, _root_.map_smul]
  rfl

end Coelestis.ParticlePhysics
