import Mathlib

/-!
# CP-21 · Restricted-volume Simon–Lieb bound at a vertex separator

Zero field, finite Ising spins, nonnegative bond strengths including β.
I consists of internal bonds of S. O contains the remaining bonds, which
can meet S only at B. The restricted copy has the same vertex set, so
its free exterior spins cancel from its normalized correlation.

Write τ = σ η in the duplicate ensemble. An internal pair contributes
1 + [ηᵢ = ηⱼ] (exp(2Jᵢⱼ σᵢσⱼ) − 1). For a fixed set of activated
pairs, the σ sum with the two sources is nonnegative by character
expansion. It vanishes by a component flip unless the source component
meets B. In that case at least one boundary η correlation is one,
and the other unnormalized η correlations are nonnegative.
-/

set_option autoImplicit false
noncomputable section
namespace Coelestis.CriticalPhenomena.SimonCut
open scoped BigOperators
variable {n : ℕ}
/-- Product of two ±1 spins. -/
def pair (e : Fin n × Fin n) (s : Fin n → Bool) : ℝ :=
  if s e.1 = s e.2 then 1 else -1

/-- Zero-field Boltzmann weight on a set of bonds. -/
def weight (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n)) (s : Fin n → Bool) : ℝ :=
  ∏ e ∈ E, Real.exp (J e * pair e s)

/-- Free-boundary two-point function. -/
def corr (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n)) (x y : Fin n) : ℝ :=
  (∑ s, pair (x,y) s * weight J E s) / ∑ s, weight J E s

/-- Simon–Lieb inequality with restricted boundary weights. Any finite internal
bond set is allowed. Each exterior bond touching S must do so in B. -/
theorem simon_lieb_vertex_cut (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (I O : Finset (Fin n × Fin n)) (hd : Disjoint I O)
    (x y : Fin n) (S B : Finset (Fin n)) (hx : x ∈ S) (hy : y ∉ S)
    (hi : ∀ e ∈ I, e.1 ∈ S ∧ e.2 ∈ S)
    (ho : ∀ e ∈ O, (e.1 ∈ S → e.1 ∈ B) ∧ (e.2 ∈ S → e.2 ∈ B)) :
    corr J (I ∪ O) x y ≤ ∑ z ∈ B, corr J I x z * corr J (I ∪ O) z y := by
  sorry

/-- The geometric and mass hypotheses suffice. The cut and both correlation
bounds are derived here, rather than imposed as assumptions on a kernel. -/
theorem simon_lieb_gibbs_decay (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (E : Finset (Fin n × Fin n)) (I : Fin n → Finset (Fin n × Fin n))
    (S B : Fin n → Finset (Fin n)) (d : Fin n → Fin n → ℕ)
    (R : ℕ) (q : ℝ) (hR : 0 < R) (hq : 0 < q) (hq1 : q < 1)
    (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hsub : ∀ x, I x ⊆ E) (hx : ∀ x, x ∈ S x)
    (hball : ∀ x y, y ∈ S x → d x y < R)
    (hrange : ∀ x z, z ∈ B x → d x z ≤ R)
    (hi : ∀ x, ∀ e ∈ I x, e.1 ∈ S x ∧ e.2 ∈ S x)
    (ho : ∀ x, ∀ e ∈ E \ I x, (e.1 ∈ S x → e.1 ∈ B x) ∧ (e.2 ∈ S x → e.2 ∈ B x))
    (hmass : ∀ x, (∑ z ∈ B x, corr J (I x) x z) ≤ q) (x y : Fin n) :
    corr J E x y ≤ Real.exp (((d x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  sorry

end Coelestis.CriticalPhenomena.SimonCut
