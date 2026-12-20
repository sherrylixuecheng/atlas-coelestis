import CoelestisStatements.QuantumFieldTheory.SingleModeFieldCore

/-!
# QF-01 · Closability of the unbounded single-mode scalar field

In the occupation realization the oscillator field is a Jacobi operator.
Its true core action agrees coordinate by coordinate with a maximal
Jacobi graph on square-summable amplitudes. This graph is closed since
each coordinate equation is continuous, and its vertical fiber at zero
is trivial. Therefore the graph closure of the densely defined field
is single valued. Essential self-adjointness and continuum modes are
outside this result.
-/

set_option autoImplicit false
open BosonicLean.Fock
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- The tridiagonal coefficient formula for the field on the finite-particle core. -/
theorem single_mode_field_coordinate (v : ℕ →₀ ℂ) (n : ℕ) :
    singleModeEmbed (singleModeField v) n =
      sqrtC (n + 1) * v (n + 1) + sqrtC n * v (n - 1) := by
  rw [single_mode_embed_coordinate]
  classical
  let L : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := (Finsupp.lapply n).comp singleModeField
  let R : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
    sqrtC (n + 1) • Finsupp.lapply (n + 1) + sqrtC n • Finsupp.lapply (n - 1)
  change L v = R v
  suffices h : L = R from LinearMap.congr_fun h v
  apply Finsupp.lhom_ext
  intro j z
  simp only [L, R, LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.add_apply,
    LinearMap.smul_apply, singleModeField, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, Finsupp.smul_apply, smul_eq_mul, singleModeFieldColumn,
    Finsupp.add_apply, Finsupp.single_apply]
  by_cases hj : j = n + 1
  · subst j
    have h₁ : n + 1 + 1 ≠ n := by omega
    have h₂ : n + 1 ≠ n - 1 := by omega
    simp [h₁, h₂, Ne.symm h₂] <;> ring
  · have h₁ : j - 1 ≠ n ∨ j = 0 ∧ n = 0 := by omega
    rcases h₁ with h₁ | ⟨rfl, rfl⟩
    · by_cases hn : n = 0
      · subst n
        have h : j + 1 ≠ 0 := by omega
        simp [hj, Ne.symm hj, h₁, h, sqrtC]
      · by_cases hk : j = n - 1
        · have hu : 1 + (n - 1) = n := by omega
          have hu' : n - 1 + 1 = n := by omega
          have hd : n - 1 - 1 ≠ n := by omega
          simp [hj, hk, hd]
          simp only [hu, hu', if_pos rfl, ite_true]
          exact mul_comm _ _
        · have hu : j + 1 ≠ n := by omega
          simp [h₁, hj, Ne.symm hj, hk, Ne.symm hk, hu]
    · simp [sqrtC]

/-- Coordinate constraints define a closed maximal graph for the single-mode field. -/
theorem single_mode_field_maximal_graph_closed :
    IsClosed {p : SingleModeHilbert × SingleModeHilbert | ∀ n : ℕ,
      p.2 n = sqrtC (n + 1) * p.1 (n + 1) + sqrtC n * p.1 (n - 1)} := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let E (n : ℕ) : SingleModeHilbert →L[ℂ] ℂ :=
    lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) (p := 2) n
  have h n : IsClosed {p : SingleModeHilbert × SingleModeHilbert |
      E n p.2 = sqrtC (n + 1) * E (n + 1) p.1 + sqrtC n * E (n - 1) p.1} :=
    isClosed_eq ((E n).continuous.comp continuous_snd)
      ((((E (n + 1)).continuous.comp continuous_fst).const_mul (sqrtC (n + 1))).add
        (((E (n - 1)).continuous.comp continuous_fst).const_mul (sqrtC n)))
  convert isClosed_iInter h using 1
  ext p
  simp [E, lp.evalCLM]

/-- The closure of the oscillator core graph is single valued. -/
theorem single_mode_field_closure_single_valued (x y z : SingleModeHilbert)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (singleModeEmbed v, singleModeEmbed (singleModeField v))))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (singleModeEmbed v, singleModeEmbed (singleModeField v)))) :
    y = z := by
  have hSub : closure (Set.range fun v =>
      (singleModeEmbed v, singleModeEmbed (singleModeField v))) ⊆
      {p : SingleModeHilbert × SingleModeHilbert | ∀ n : ℕ,
        p.2 n = sqrtC (n + 1) * p.1 (n + 1) + sqrtC n * p.1 (n - 1)} := by
    apply closure_minimal _ single_mode_field_maximal_graph_closed
    rintro _ ⟨v, rfl⟩ n
    simpa only [single_mode_embed_coordinate] using single_mode_field_coordinate v n
  apply Subtype.ext
  funext n
  have hY := hSub hy
  have hZ := hSub hz
  exact (hY n).trans (hZ n).symm

end Coelestis.QuantumFieldTheory
