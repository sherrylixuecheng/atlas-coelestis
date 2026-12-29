import Coelestis.ParticlePhysics.AxialAnomalySmoothT4Graph
import CoelestisShared.ParticlePhysics.AxialAnomalyCellChirality

/-!
# Cell L² chirality for the full smooth magnetic four-torus Dirac operator

PP-64. Written by GPT-6.2 Sol medium. The product zero-mode chirality is from
Claude Opus 5.5 medium's PP-10.93. PP-63 identifies the closed product Dirac
graph with the closure of the full smooth twisted-periodic graph.

The diagonal chiral signs give an involutive linear isometry on the full cell
L² space. At positive periods and positive quantized flux in both planes the
closed smooth Dirac graph has only positive-chirality zero modes. The proof
intertwines the cell operator with the algebraic tensor chirality and uses the
previously proved description of the kernel of the product closure.
-/

set_option autoImplicit false

open MeasureTheory LinearPMap
open scoped TensorProduct

namespace Coelestis.ParticlePhysics

noncomputable section

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

private theorem t4Field_chirality4 (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    t4Field K₁ L₀ L₁ K₂ L₂ L₃
        (chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w) =
      fun p => (cellT4Sign p.1.1 * cellT4Sign p.2.1) * t4Field K₁ L₀ L₁ K₂ L₂ L₃ w p := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    funext ⟨⟨i, x, y⟩, ⟨j, s, t⟩⟩
    simp only [chirality4, TensorProduct.map_tmul, t4Field, funTensor_tmul, l2SpinorFun_chirality]
    simp only [cellT4Sign, chiralSign]
    ring
  | add u v hU hV =>
    rw [_root_.map_add, _root_.map_add, _root_.map_add, hU, hV]
    funext p
    simp only [Pi.add_apply, mul_add]

theorem cellChirality4_intertwine
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    cellChirality4 L₀ L₁ L₂ L₃ (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w) =
      t4Embed K₁ L₀ L₁ K₂ L₂ L₃
        (chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w) := by
  refine PiLp.ext fun ij => Lp.ext ?_
  let z := chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w
  change ((cellT4Sign ij.1 * cellT4Sign ij.2) • t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w ij :
    Lp ℂ 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) =ᵐ[_]
      (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ z ij : Lp ℂ 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)))
  filter_upwards [Lp.coeFn_smul (cellT4Sign ij.1 * cellT4Sign ij.2)
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w ij), t4Embed_coeFn w ij, t4Embed_coeFn z ij] with p hS hF hG
  rw [hS, Pi.smul_apply, hF, hG, show z = _ from rfl, t4Field_chirality4]
  rfl

/-- The cell chirality fixes each zero mode of the closed full smooth Dirac graph. -/
theorem fullSmoothDirac4_zero_mode_positive_chirality
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂)
    (u : CellL2Four L₀ L₁ L₂ L₃)
    (hMode : (u, 0) ∈ _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂))) :
    cellChirality4 L₀ L₁ L₂ L₃ u = u := by
  let T := transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
    (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)
  rw [smooth_twisted_torus_dirac_graph_closure hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂] at hMode
  change (u, 0) ∈ T.closure.graph at hMode
  obtain ⟨v, hVu, hVZero⟩ := T.closure.mem_graph_iff.mp hMode
  have hImage : u ∈ (LinearMap.ker T.closure.toFun).map T.closure.domain.subtype :=
    ⟨v, LinearMap.mem_ker.mpr hVZero, hVu⟩
  obtain ⟨⟨_, hKer, _⟩, hChi⟩ :=
    torus_four_dim_cell_zero_modes_chiral hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂
  rw [show T = _ from rfl, hKer] at hImage
  obtain ⟨w, hw, rfl⟩ := hImage
  change cellChirality4 L₀ L₁ L₂ L₃ (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w) =
    t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w
  rw [cellChirality4_intertwine, hChi w hw]


/-- Applying the cell chirality twice gives the identity. -/
theorem cellChirality4_involutive (L₀ L₁ L₂ L₃ : ℝ) :
    Function.Involutive (cellChirality4 L₀ L₁ L₂ L₃) := by
  intro v
  refine PiLp.ext fun ⟨i, j⟩ => ?_
  change (cellT4Sign i * cellT4Sign j) • ((cellT4Sign i * cellT4Sign j) • v (i, j)) =
    v (i, j)
  fin_cases i <;> fin_cases j <;> simp [cellT4Sign, smul_smul]

end

end Coelestis.ParticlePhysics
