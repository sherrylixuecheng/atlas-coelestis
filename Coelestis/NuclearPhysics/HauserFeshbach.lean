import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# NP-22 · Finite Hauser–Feshbach cross section

Sectors represent the active compound-nucleus spin and parity pairs at a fixed
energy in an energy-averaged model. The exit channels include all decay
channels, with zero transmission for a channel closed in a given sector.
The total transmission is positive in each represented sector.

The statistical inputs are a sector formation cross section
`(π / k²) g Tₐ`, an entrance-independent sector decay distribution proportional
to the exit transmissions, and factorization of the partial cross sections into
formation times decay. Summing over the exits fixes the proportionality
constant, and summing over the sectors gives the Hauser–Feshbach expression.
Summing that expression over the exits recovers the total formation cross section.

The formation law, spin weights, conservation and statistical averaging enter
as model inputs. The model omits width-fluctuation corrections and direct reactions.
-/

open scoped BigOperators

namespace Coelestis.NuclearPhysics

variable {S C : Type*} [Fintype S] [Fintype C]

/-- NP-22.1 · Positive total transmission gives the unique normalized decay law. -/
theorem hauserFeshbach_branching_iff (T p : C → ℝ)
    (hT : ∀ c, 0 ≤ T c) (hTotal : 0 < ∑ c, T c) :
    ((∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧ ∃ q : ℝ, ∀ c, p c = q * T c) ↔
      ∀ c, p c = T c / ∑ d, T d := by
  constructor
  · rintro ⟨_, hNorm, q, hProp⟩
    have hq : q * (∑ c, T c) = 1 := by
      rw [Finset.mul_sum]
      simpa only [← hProp] using hNorm
    intro c
    rw [hProp, eq_div_iff hTotal.ne']
    calc
      q * T c * (∑ d, T d) = (q * ∑ d, T d) * T c := mul_right_comm _ _ _
      _ = T c := by rw [hq, one_mul]
  · intro hp
    refine ⟨fun c => by rw [hp]; exact div_nonneg (hT c) hTotal.le, ?_, ?_⟩
    · simp only [hp, ← Finset.sum_div, div_self hTotal.ne']
    · exact ⟨(∑ c, T c)⁻¹, fun c => by rw [hp, div_eq_mul_inv, mul_comm]⟩

/-- NP-22.2 · The finite-sector cross section follows from factorization and normalization. -/
theorem hauserFeshbach_cross_section
    (T p : S → C → ℝ) (g formation : S → ℝ) (σ : C → ℝ) (a b : C) (k : ℝ)
    (hT : ∀ s c, 0 ≤ T s c) (hTotal : ∀ s, 0 < ∑ c, T s c)
    (hDecay : ∀ s, (∀ c, 0 ≤ p s c) ∧ (∑ c, p s c) = 1 ∧
      ∃ q : ℝ, ∀ c, p s c = q * T s c)
    (hFormation : ∀ s, formation s = Real.pi / k^2 * g s * T s a)
    (hFactor : ∀ c, σ c = ∑ s, formation s * p s c) :
    σ b = Real.pi / k^2 * ∑ s, g s * T s a * T s b / ∑ c, T s c := by
  rw [hFactor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hp := (hauserFeshbach_branching_iff (T s) (p s) (hT s) (hTotal s)).mp (hDecay s) b
  rw [hFormation, hp]
  simp only [div_eq_mul_inv, mul_assoc]

/-- NP-22.3 · The sum over all exits recovers the total formation cross section. -/
theorem hauserFeshbach_sum_exits (T : S → C → ℝ) (g : S → ℝ) (a : C) (k : ℝ)
    (hTotal : ∀ s, 0 < ∑ c, T s c) :
    (∑ b, Real.pi / k^2 * ∑ s, g s * T s a * T s b / ∑ c, T s c) =
      Real.pi / k^2 * ∑ s, g s * T s a := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ (hTotal s).ne']

end Coelestis.NuclearPhysics
