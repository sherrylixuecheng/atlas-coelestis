import Coelestis.AdvancedQuantum.LandauTorusCellSpectrum
import Coelestis.AdvancedQuantum.LandauTorusDegeneracy

/-!
# Tests for the `L²` torus cell: symmetry, orthogonality, no other energies (QA-19)

Parameters `m = e = B = Lx = 1`, `Ly = 2πħ` (one flux quantum, `ω_c = 1`).

1. **The hypotheses can hold together, with nonzero states**: QA-19.44 gives nonzero torus states
   in levels `0` and `1`; they are orthogonal in `L²` of the cell.
2. **Known answer (level recovery)**: a nonzero torus eigenfunction with energy `5ħ/2` lies in
   level `2`.
3. **Known answer (gap)**: `E = ħ` lies strictly between the levels `ħ/2` and `3ħ/2`, so the only
   torus solution of `H ψ = ħ ψ` is `ψ = 0`.
-/

open Complex Constants MeasureTheory Set
open scoped Real ContDiff ComplexConjugate

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- With one flux quantum every torus level contains a nonzero state (QA-19.44). -/
theorem cellSpectrum_exists_state (n : ℕ) : ∃ ψ : ℝ → ℝ → ℂ, ψ ≠ 0 ∧
    ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) n := by
  have := ℏ_pos
  have h := landau_torus_level_finrank (m := 1) (e := 1) (B := 1) (Lx := 1)
    (Ly := 2 * π * (ℏ : ℝ)) (N := 1) one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring) n
  have hpos : 0 < Module.finrank ℂ (landauCovariantLevelSpace 0 1 1 1
      ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ)) (fun _ => 1) n) := by
    rw [h]
    exact one_pos
  have := Module.finite_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  exact ⟨x, fun h0 => hx (Subtype.ext h0), x.2⟩

/-- Witness: nonzero states of levels `0` and `1` exist, and they are orthogonal. -/
example : ∃ ψ φ : ℝ → ℝ → ℂ, ψ ≠ 0 ∧ φ ≠ 0 ∧
    ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 0 ∧
    φ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 1 ∧
    ∫ p in Ioc 0 1 ×ˢ Ioc 0 (2 * π * (ℏ : ℝ)), conj (ψ p.1 p.2) * φ p.1 p.2 = 0 := by
  have := ℏ_pos
  obtain ⟨ψ, hψ0, hψ⟩ := cellSpectrum_exists_state 0
  obtain ⟨φ, hφ0, hφ⟩ := cellSpectrum_exists_state 1
  exact ⟨ψ, φ, hψ0, hφ0, hψ, hφ, landau_torus_levels_orthogonal one_pos one_pos one_pos one_pos
    (by positivity) (by decide) hψ hφ⟩

/-- Known answer: a nonzero torus eigenfunction with energy `5ħ/2` lies in level `2`. -/
example {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hTx : magneticTranslation 0 1 1 1 0 ψ = ψ)
    (hTy : magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) ψ = ψ) (hne : ψ ≠ 0)
    (hH : magneticHamiltonian 0 1 1 1 ψ = (((ℏ : ℝ) * (5 / 2) : ℝ) : ℂ) • ψ) :
    ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 2 := by
  have hħ := ℏ_pos
  obtain ⟨n, hE, hmem⟩ := landau_torus_eigenvalue_mem_level one_pos one_pos one_pos one_pos
    (by positivity) hψ hTx hTy hne hH
  have h1 : (ℏ : ℝ) * (5 / 2) = landauLevel 1 1 1 n := by exact_mod_cast hE
  simp only [landauLevel, cyclotronFrequency] at h1
  have h2 : (ℏ : ℝ) * ((n : ℝ) - 2) = 0 := by linear_combination -h1
  have h3 : (n : ℝ) = 2 := by
    have := (mul_eq_zero.1 h2).resolve_left hħ.ne'
    linarith
  have hn : n = 2 := by exact_mod_cast h3
  rwa [hn] at hmem

/-- Known answer: `E = ħ` (between the levels `ħ/2` and `3ħ/2`) has no nonzero torus state. -/
example {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hTx : magneticTranslation 0 1 1 1 0 ψ = ψ)
    (hTy : magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) ψ = ψ)
    (hH : magneticHamiltonian 0 1 1 1 ψ = ((ℏ : ℝ) : ℂ) • ψ) : ψ = 0 := by
  have hħ := ℏ_pos
  by_contra hne
  obtain ⟨n, hE, -⟩ := landau_torus_eigenvalue_mem_level one_pos one_pos one_pos one_pos
    (by positivity) hψ hTx hTy hne hH
  have h1 : (ℏ : ℝ) = landauLevel 1 1 1 n := by exact_mod_cast hE
  simp only [landauLevel, cyclotronFrequency] at h1
  have h2 : (ℏ : ℝ) * (2 * (n : ℝ) - 1) = 0 := by linear_combination -2 * h1
  have h3 : (2 * n : ℝ) = 1 := by
    have := (mul_eq_zero.1 h2).resolve_left hħ.ne'
    linarith
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

end Coelestis.AdvancedQuantum.Test
