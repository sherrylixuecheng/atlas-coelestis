import Coelestis.AdvancedQuantum.LandauLevels
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# QA-19 · All-level oscillator basis in unfolded magnetic-torus coordinates

In the rectangular torus Fourier model, the horizontal boundary condition
identifies labels separated by one flux integer and translates their
coordinate by one circumference. Along a residue chain the cell pieces
partition the real line, giving the exact equality of its cell-summed and
real-line squared norms. The unfolded Hilbert space has one oscillator
copy for each flux residue. Physlib's oscillator orthonormality and
completeness give an orthonormal basis indexed by the residue and by all
nonnegative Landau levels, using the same explicit Plancherel hypothesis
as the upstream completeness proof. The spectral domain of the magnetic
Laplacian and the inverse Fourier map on the physical torus are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal FourierTransform Function InnerProductSpace

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension

/-- Unfolding a full magnetic residue chain preserves its horizontal squared norm.
Here the chain is enumerated in the direction in which its translated coordinate
is x − c + n L. -/
theorem landau_torus_residue_unfold_norm (u : ℝ → ℂ) (L c : ℝ) (hL : 0 < L) :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) L, (‖u (x - c + n • L)‖ₑ)^2) =
      ∫⁻ x, (‖u x‖ₑ)^2 := by
  let D (n : ℤ) := Ioc (-c + n • L) (-c + (n + 1) • L)
  let g (x : ℝ) := (‖u x‖ₑ)^2
  have hCover : (⋃ n, D n) = univ := iUnion_Ioc_add_zsmul hL (-c)
  have hPart : Pairwise (Disjoint on D) := pairwise_disjoint_Ioc_add_zsmul (-c) L
  have hTranslate (n : ℤ) :
      (∫⁻ x in Ioc (0 : ℝ) L, (‖u (x - c + n • L)‖ₑ)^2) = ∫⁻ x in D n, g x := by
    let a := -c + n • L
    have hm : MeasurableEmbedding (fun x : ℝ => x + a) :=
      (MeasurableEquiv.addRight a).measurableEmbedding
    have hSet : (fun x : ℝ => x + a) '' Ioc 0 L = D n := by
      rw [image_add_const_Ioc]
      simp only [D, a, zero_add, add_zsmul, one_zsmul]
      congr 1
      abel
    rw [← hSet, ← (measurePreserving_add_right volume a).setLIntegral_comp_emb hm g (Ioc 0 L)]
    have he (x : ℝ) : x - c + n • L = x + a := by dsimp [a]; abel
    simp only [g, he]
  simp_rw [hTranslate]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hPart g, hCover, Measure.restrict_univ]

/-- The magnetic matching condition identifies the squared Hilbert norm on
one Fourier residue chain with the full-line norm of its representative. -/
theorem landau_torus_matched_residue_norm (N : ℤ) (L : ℝ) (hL : 0 < L)
    (f : ℤ → ℝ → ℂ) (hMatch : ∀ j x, f (j + N) (x + L) = f j x) (j : ℤ) :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) L, (‖f (j - n * N) x‖ₑ)^2) =
      ∫⁻ x, (‖f j x‖ₑ)^2 := by
  have hChain (n : ℤ) (x : ℝ) : f (j - n * N) x = f j (x + n • L) := by
    let g (k : ℤ) := f (j - k * N) (x + n • L - k • L)
    have hg : Function.Periodic g (1 : ℤ) := by
      intro k
      have hLabel : j - (k + 1) * N + N = j - k * N := by ring
      have hCoord : x + n • L - (k + 1) • L + L = x + n • L - k • L := by
        rw [add_zsmul, one_zsmul]
        abel
      calc
        g (k + 1) = f (j - (k + 1) * N + N) (x + n • L - (k + 1) • L + L) :=
          (hMatch _ _).symm
        _ = g k := by simp only [g, hLabel, hCoord]
    have h := (hg.int_mul n) 0
    change g (0 + n * 1) = g 0 at h
    simpa [g] using h
  simp_rw [hChain]
  simpa only [sub_zero] using landau_torus_residue_unfold_norm (f j) L 0 hL

/-- One normalized Hermite state in the unfolded flux residue selected by the first index. -/
noncomputable def landauUnfoldedMode (N : ℕ) (Q : HarmonicOscillator) (i : Fin N × ℕ) :
    PiLp 2 (fun _ : Fin N => HilbertSpace) :=
  PiLp.single 2 i.1 (QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS i.2))

private theorem landau_unfolded_mode_inner (N : ℕ) (Q : HarmonicOscillator)
    (i : Fin N × ℕ) (f : PiLp 2 (fun _ : Fin N => HilbertSpace)) :
    ⟪landauUnfoldedMode N Q i, f⟫_ℂ = ⟪QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS i.2), f i.1⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i.1]
  · simp [landauUnfoldedMode]
  · intro j _ hj
    simp [landauUnfoldedMode, hj]
  · simp

/-- The unfolded magnetic Fourier modes are orthonormal over all Landau
levels and all flux residues. -/
theorem landau_unfolded_modes_orthonormal (N : ℕ) (Q : HarmonicOscillator) :
    Orthonormal ℂ (landauUnfoldedMode N Q) := by
  rw [orthonormal_iff_ite]
  rintro ⟨r, n⟩ ⟨s, m⟩
  rw [landau_unfolded_mode_inner]
  by_cases hrs : r = s
  · subst s
    simpa [landauUnfoldedMode] using (orthonormal_iff_ite.mp Q.eigenfunction_orthonormal n m)
  · simp [landauUnfoldedMode, hrs]

/-- Given the usual real-line Plancherel theorem, every vector in the unfolded
magnetic Fourier Hilbert space is in the closed span of these modes. -/
theorem landau_unfolded_modes_complete (N : ℕ) (Q : HarmonicOscillator)
    (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
      eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) :
    (Submodule.span ℂ (range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply PiLp.ext
  intro r
  change f r = 0
  apply Q.zero_of_orthogonal_eigenVector (f r) _ plancherel
  intro n
  have hm : landauUnfoldedMode N Q (r, n) ∈
      Submodule.span ℂ (range (landauUnfoldedMode N Q)) :=
    Submodule.subset_span ⟨(r, n), rfl⟩
  have hz : ⟪f, landauUnfoldedMode N Q (r, n)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ f).mp hf _ hm
  rw [← landau_unfolded_mode_inner N Q (r, n) f, ← inner_conj_symm, hz]
  simp

/-- At the cyclotron frequency the real-line profile used in each residue
copy solves the oscillator equation at exactly the corresponding Landau energy. -/
theorem landau_unfolded_mode_energy (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (x : ℝ) :
    let Q := cyclotronOscillator m e B hMass hCharge hField
    Q.schrodingerOperator (Q.eigenfunction n) x =
      (landauLevel m e B n : ℂ) * Q.eigenfunction n x := by
  dsimp only
  rw [HarmonicOscillator.schrodingerOperator_eigenfunction]
  have hE : (cyclotronOscillator m e B hMass hCharge hField).eigenValue n =
      landauLevel m e B n := by
    simp only [HarmonicOscillator.eigenValue, cyclotronOscillator, landauLevel]
    ring
  rw [hE]

end Coelestis.AdvancedQuantum
