import Coelestis.AdvancedQuantum.LandauTorusL2Completeness
import Coelestis.AdvancedQuantum.LandauTorusDegeneracy

/-!
# Tests for completeness of the Landau levels on the magnetic torus (QA-19)

Parameters `m = e = B = Lx = 1`, `Ly = 2πħ` (one flux quantum).

1. **The hypotheses can hold together, with a nonzero tested function**: a nonzero level-`0` torus
   state (QA-19.44) is continuous and magnetic-periodic, so it satisfies every hypothesis except
   the orthogonality; `f = 0` satisfies all of them.
2. **Known answer (no state is orthogonal to everything)**: for a nonzero level-`0` state `ψ` some
   level state `φ` has `⟨φ, ψ⟩_cell ≠ 0`.
-/

open Complex Constants MeasureTheory Set
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

private lemma l2c_flux : (1 : ℝ) * 1 * (1 * (2 * π * (ℏ : ℝ))) = 2 * π * (ℏ : ℝ) * (1 : ℕ) := by
  push_cast
  ring

/-- With one flux quantum level `0` contains a nonzero state (QA-19.44). -/
private lemma l2c_exists_state : ∃ ψ : ℝ → ℝ → ℂ, ψ ≠ 0 ∧
    ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 0 := by
  have := ℏ_pos
  have h := landau_torus_level_finrank (m := 1) (e := 1) (B := 1) (Lx := 1)
    (Ly := 2 * π * (ℏ : ℝ)) (N := 1) one_pos one_pos one_pos one_pos (by positivity) l2c_flux 0
  have hpos : 0 < Module.finrank ℂ (landauCovariantLevelSpace 0 1 1 1
      ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ)) (fun _ => 1) 0) := by
    rw [h]
    exact one_pos
  have := Module.finite_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  exact ⟨x, fun h0 => hx (Subtype.ext h0), x.2⟩

private lemma l2c_props {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 0) :
    Continuous (Function.uncurry ψ) ∧ magneticTranslation 0 1 1 1 0 ψ = ψ ∧
      magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) ψ = ψ := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  exact ⟨(mem_landauLevelSpace.1 hlev).1.continuous, by simpa using hcov (1, 0) (by simp),
    by simpa using hcov (0, 2 * π * (ℏ : ℝ)) (by simp)⟩

/-- Witness: a nonzero continuous magnetic-periodic function exists, and `f = 0` meets all
hypotheses (orthogonality included). -/
example : (∃ f : ℝ → ℝ → ℂ, f ≠ 0 ∧ Continuous (Function.uncurry f) ∧
      magneticTranslation 0 1 1 1 0 f = f ∧ magneticTranslation 0 1 1 0 (2 * π * (ℏ : ℝ)) f = f) ∧
    (∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
        (fun _ => 1) n,
      ∫ p in Ioc 0 1 ×ˢ Ioc 0 (2 * π * (ℏ : ℝ)),
        conj (ψ p.1 p.2) * (0 : ℝ → ℝ → ℂ) p.1 p.2 = 0) := by
  obtain ⟨ψ, hψ0, hψ⟩ := l2c_exists_state
  obtain ⟨hc, hx, hy⟩ := l2c_props hψ
  exact ⟨⟨ψ, hψ0, hc, hx, hy⟩, fun n ψ _ => by simp⟩

/-- Known answer: a nonzero level-`0` state is not orthogonal to every level state. -/
example {ψ : ℝ → ℝ → ℂ} (hne : ψ ≠ 0)
    (hψ : ψ ∈ landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
      (fun _ => 1) 0) :
    ∃ n : ℕ, ∃ φ ∈
      landauCovariantLevelSpace 0 1 1 1 ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ))
        (fun _ => 1) n,
      ∫ p in Ioc 0 1 ×ˢ Ioc 0 (2 * π * (ℏ : ℝ)), conj (φ p.1 p.2) * ψ p.1 p.2 ≠ 0 := by
  have := ℏ_pos
  obtain ⟨hc, hx, hy⟩ := l2c_props hψ
  by_contra hcon
  push Not at hcon
  exact hne (landau_torus_levels_complete one_pos one_pos one_pos one_pos (by positivity)
    l2c_flux hc hx hy hcon)

end Coelestis.AdvancedQuantum.Test
