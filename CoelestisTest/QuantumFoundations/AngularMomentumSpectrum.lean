import Coelestis.QuantumFoundations.AngularMomentumSpectrum

/-!
# Tests for QM-27 · Angular-momentum spectrum of irreducible su(2) representations

Spin ½: `S_i = σ_i / 2` on `ℂ²`, with the Pauli matrices `σ_x`, `σ_y`, `σ_z`.
* Witness: the three operators satisfy the commutation relations and act irreducibly.
* Known answer from the definitions: `S_z e₀ = (1/2) e₀`.
* Known answers from the theorems: `S_z` has exactly the eigenvalues `±1/2`, the `+1/2`
  eigenspace is a line, and `S² = 3/4`.
-/

namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations

/-- `S_x = σ_x / 2`. -/
private noncomputable def Sx : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLin' !![0, 1 / 2; 1 / 2, 0]

/-- `S_y = σ_y / 2`. -/
private noncomputable def Sy : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' !![0, -Complex.I / 2; Complex.I / 2, 0]

/-- `S_z = σ_z / 2`. -/
private noncomputable def Sz : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLin' !![1 / 2, 0; 0, -1 / 2]

/-- Pointwise action of the three spin operators. -/
private lemma Sx_apply (v : Fin 2 → ℂ) : Sx v = ![v 1 / 2, v 0 / 2] := by
  funext i
  fin_cases i <;> simp [Sx, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma Sy_apply (v : Fin 2 → ℂ) :
    Sy v = ![-Complex.I / 2 * v 1, Complex.I / 2 * v 0] := by
  funext i
  fin_cases i <;> simp [Sy, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> try ring

private lemma Sz_apply (v : Fin 2 → ℂ) : Sz v = ![v 0 / 2, -v 1 / 2] := by
  funext i
  fin_cases i <;> simp [Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma spinHalf_xy : Sx * Sy - Sy * Sx = Complex.I • Sz := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, Sx_apply,
    Sy_apply, Sz_apply]
  fin_cases i <;> simp <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring)

private lemma spinHalf_yz : Sy * Sz - Sz * Sy = Complex.I • Sx := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, Sx_apply,
    Sy_apply, Sz_apply]
  fin_cases i <;> simp <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring)

private lemma spinHalf_zx : Sz * Sx - Sx * Sz = Complex.I • Sy := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, Sx_apply,
    Sy_apply, Sz_apply]
  fin_cases i <;> simp <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring)

/-- Spin ½ is irreducible: an invariant subspace containing a nonzero vector contains both
basis vectors. -/
private lemma spinHalf_irreducible : ∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ v ∈ W, Sx v ∈ W) →
    (∀ v ∈ W, Sy v ∈ W) → (∀ v ∈ W, Sz v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hx _ hz
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have e0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) = ![1, 0] := by
    funext i; fin_cases i <;> simp
  have e1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) = ![0, 1] := by
    funext i; fin_cases i <;> simp
  have hpart0 : w 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ W := by
    have h : w 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) = (1 / 2 : ℂ) • w + Sz w := by
      rw [Sz_apply, e0]; funext i; fin_cases i <;> simp <;> ring
    rw [h]
    exact W.add_mem (W.smul_mem _ hwW) (hz w hwW)
  have hpart1 : w 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ W := by
    have h : w 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) = (1 / 2 : ℂ) • w - Sz w := by
      rw [Sz_apply, e1]; funext i; fin_cases i <;> simp <;> ring
    rw [h]
    exact W.sub_mem (W.smul_mem _ hwW) (hz w hwW)
  have hSx0 : Sx (Pi.single 0 (1 : ℂ)) = (1 / 2 : ℂ) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    rw [Sx_apply, e1]; funext i; fin_cases i <;> simp
  have hSx1 : Sx (Pi.single 1 (1 : ℂ)) = (1 / 2 : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) := by
    rw [Sx_apply, e0]; funext i; fin_cases i <;> simp
  have hdouble : ∀ u : Fin 2 → ℂ, (1 / 2 : ℂ) • u ∈ W → u ∈ W := by
    intro u hu
    have h := W.smul_mem (2 : ℂ) hu
    rwa [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h
  have hscale : ∀ (c : ℂ) (u : Fin 2 → ℂ), c ≠ 0 → c • u ∈ W → u ∈ W := by
    intro c u hc hu
    have h := W.smul_mem c⁻¹ hu
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hboth : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ W ∧
      (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ W := by
    have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hw0
      funext i
      fin_cases i
      · simpa using hcon.1
      · simpa using hcon.2
    rcases hw with h | h
    · have h0 := hscale _ _ h hpart0
      refine ⟨h0, hdouble _ ?_⟩
      rw [← hSx0]
      exact hx _ h0
    · have h1 := hscale _ _ h hpart1
      refine ⟨hdouble _ ?_, h1⟩
      rw [← hSx1]
      exact hx _ h1
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    funext i; fin_cases i <;> simp
  rw [hv]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)

/-- Known answer from the definitions: `S_z e₀ = (1/2) e₀`. -/
example : Sz ![1, 0] = (1 / 2 : ℂ) • ![1, 0] := by
  rw [Sz_apply]; funext i; fin_cases i <;> simp

/-- Known answer: the eigenvalues of spin-½ `S_z` are exactly `±1/2`. -/
example (μ : ℂ) : Module.End.HasEigenvalue Sz μ ↔ μ = 1 / 2 ∨ μ = -1 / 2 := by
  rw [su2Irrep_jz_hasEigenvalue_iff spinHalf_xy spinHalf_yz spinHalf_zx spinHalf_irreducible,
    Module.finrank_fin_fun]
  constructor
  · rintro ⟨m, hm, rfl⟩
    interval_cases m
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- Known answer: the `S_z = +1/2` eigenspace of spin ½ is one-dimensional. -/
example : Module.finrank ℂ (Module.End.eigenspace Sz (1 / 2)) = 1 := by
  have h := su2Irrep_jz_eigenspace_finrank spinHalf_xy spinHalf_yz spinHalf_zx
    spinHalf_irreducible 0 (by rw [Module.finrank_fin_fun]; norm_num)
  rw [Module.finrank_fin_fun] at h
  have e : (((2 : ℕ) : ℂ) - 1) / 2 - ((0 : ℕ) : ℂ) = 1 / 2 := by norm_num
  rw [e] at h
  exact h

/-- Known answer: the spin-½ Casimir is `S² = (1/2)(1/2 + 1) = 3/4`. -/
example : Sx * Sx + Sy * Sy + Sz * Sz = (3 / 4 : ℂ) • (1 : Module.End ℂ (Fin 2 → ℂ)) := by
  rw [su2Irrep_casimir spinHalf_xy spinHalf_yz spinHalf_zx spinHalf_irreducible,
    Module.finrank_fin_fun]
  congr 1
  norm_num

end CoelestisTest.QuantumFoundations
