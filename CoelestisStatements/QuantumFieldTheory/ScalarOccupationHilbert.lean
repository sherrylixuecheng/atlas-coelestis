import Mathlib

/-!
# QF-01 · Multimode occupation core in Hilbert space

The finitely supported occupation amplitudes embed faithfully and densely
in the square-summable occupation space for an arbitrary mode index
type. Each finite-mode smeared field therefore has a common dense
invariant domain. The spacetime identification of the commutator and
limit of the fields as unbounded operators are separate.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Embed algebraic occupation coefficients into their Hilbert space. -/
noncomputable def scalarOccupationEmbed (ι : Type*) :
    ((ι →₀ ℕ) →₀ ℂ) →ₗ[ℂ] lp (fun _ : ι →₀ ℕ => ℂ) 2 := by
  classical
  exact Finsupp.lsum ℂ (fun n => (lp.singleContinuousLinearMap ℂ (fun _ : ι →₀ ℕ => ℂ) 2 n).toLinearMap)
theorem scalar_occupation_embed_coordinate {ι : Type*} (v : (ι →₀ ℕ) →₀ ℂ) (n : ι →₀ ℕ) :
    scalarOccupationEmbed ι v n = v n := by
  classical
  let L : lp (fun _ : ι →₀ ℕ => ℂ) 2 →ₗ[ℂ] ℂ :=
    lp.evalₗ (𝕜 := ℂ) (fun _ : ι →₀ ℕ => ℂ) 2 n
  have h : L.comp (scalarOccupationEmbed ι) = Finsupp.lapply n := by
    apply Finsupp.lhom_ext
    intro i z
    simp only [LinearMap.comp_apply, scalarOccupationEmbed, Finsupp.lsum_single,
      ContinuousLinearMap.coe_coe, lp.singleContinuousLinearMap_apply]
    simp [L, lp.evalₗ_apply, lp.single_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  simpa only [LinearMap.comp_apply, L, lp.evalₗ_apply, Finsupp.lapply_apply] using
    LinearMap.congr_fun h v

theorem scalar_occupation_embed_injective (ι : Type*) :
    Function.Injective (scalarOccupationEmbed ι) := by
  intro v w h
  exact Finsupp.ext fun n => by
    simpa only [scalar_occupation_embed_coordinate] using
      congrArg (fun x : lp (fun _ : ι →₀ ℕ => ℂ) 2 => x n) h

theorem scalar_occupation_embed_dense (ι : Type*) :
    DenseRange (scalarOccupationEmbed ι) := by
  classical
  intro v
  have hT : HasSum (fun n : ι →₀ ℕ => lp.single 2 n (v n)) v :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v
  refine mem_closure_of_tendsto hT ?_
  filter_upwards with s
  exact ⟨∑ n ∈ s, Finsupp.single n (v n), by
    simp [scalarOccupationEmbed, Finsupp.lsum_single]⟩

end Coelestis.QuantumFieldTheory
