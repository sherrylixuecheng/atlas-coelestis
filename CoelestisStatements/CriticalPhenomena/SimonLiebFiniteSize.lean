import CoelestisStatements.CriticalPhenomena.SimonLiebVertexCut
import GibbsMeasure.Model.GKSInequalities

/-!
# CP-45 · The Simon–Lieb finite-size criterion on a translation-invariant lattice

Version: finite zero-field ferromagnetic Ising models whose sites form one finite
ambient lattice `Fin n` (for example a torus) with a family of translations
`T x`, a translation-invariant bond set `A`, translation-invariant couplings
`J ≥ 0` and a translation-invariant integer distance. Every finite volume is a
bond set `E ⊆ A` with free boundary; spins of sites not touched by `E` are free
and cancel from normalized correlations.

One finite template `S₀ ∋ o` with internal bonds `I₀` and boundary `B₀`
(every other bond of `A` meets `S₀` only in `B₀`) is tested once: if
`∑_{z ∈ B₀} ⟨σ_o σ_z⟩_{I₀} ≤ q < 1`, then in **every** volume `E ⊆ A`
`⟨σ_x σ_y⟩_E ≤ exp((d(x,y)/R - 1) log q)`, with `R` the template radius.
The bound is uniform in the volume `E`.

Proof: at each centre `x` take the translated template, with its internal
bonds cut down to `E`. GKS monotonicity in the bonds (vendored
`GibbsMeasure` `corr_mono`) bounds the cut-down boundary correlations by the
translated template's, and translation invariance turns those into the
template's. CP-21.2 (`simon_lieb_gibbs_decay`) then gives the decay.

Not covered: the infinite-volume limit on `ℤᵈ` and the identification of the
criterion's threshold with the critical temperature.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.CriticalPhenomena.SimonCut

open scoped BigOperators
open MeasureTheory.GibbsMeasure

variable {n : ℕ}

/-- Translation of a bond by a site permutation. -/
def bondMap (τ : Equiv.Perm (Fin n)) : Fin n × Fin n ↪ Fin n × Fin n :=
  (τ.prodCongr τ).toEmbedding

/-- GKS monotonicity in the bond set: for nonnegative couplings, adding bonds
cannot decrease a two-point function. -/
theorem corr_mono_bonds (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {E E' : Finset (Fin n × Fin n)} (hEE : E ⊆ E') (x y : Fin n) :
    corr J E x y ≤ corr J E' x y := by
  sorry

/-- Translation invariance: relabelling the sites by a permutation that
preserves the couplings carries two-point functions to two-point functions. -/
theorem corr_map_perm (J : Fin n × Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (hJτ : ∀ e : Fin n × Fin n, J (τ e.1, τ e.2) = J e)
    (E : Finset (Fin n × Fin n)) (x y : Fin n) :
    corr J (E.map (bondMap τ)) (τ x) (τ y) = corr J E x y := by
  sorry

/-- **Simon–Lieb finite-size criterion** (Lieb's restricted-volume form).
On a finite lattice with translations `T x` (`T x o = x`) preserving the bond
set `A`, the couplings and the distance, let one template `S₀ ∋ o` of radius
`R` have internal bonds `I₀` and boundary `B₀`, with every other bond of
`A` meeting `S₀` only in `B₀`. If the template boundary mass
`∑_{z ∈ B₀} ⟨σ_o σ_z⟩_{I₀}` is at most `q < 1`, then every free-boundary
volume `E ⊆ A` obeys `⟨σ_x σ_y⟩_E ≤ exp((d(x,y)/R - 1) log q)`. -/
theorem simon_lieb_finite_size_criterion (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (A : Finset (Fin n × Fin n)) (T : Fin n → Equiv.Perm (Fin n)) (o : Fin n)
    (hTo : ∀ x, T x o = x)
    (hJT : ∀ x (e : Fin n × Fin n), J (T x e.1, T x e.2) = J e)
    (hAT : ∀ x (e : Fin n × Fin n), (T x e.1, T x e.2) ∈ A ↔ e ∈ A)
    (d : Fin n → Fin n → ℕ) (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hdT : ∀ x a b, d (T x a) (T x b) = d a b)
    (S₀ B₀ : Finset (Fin n)) (I₀ : Finset (Fin n × Fin n)) (hoS : o ∈ S₀)
    (hI₀ : ∀ e ∈ I₀, e.1 ∈ S₀ ∧ e.2 ∈ S₀)
    (hB₀ : ∀ e ∈ A, e ∉ I₀ → (e.1 ∈ S₀ → e.1 ∈ B₀) ∧ (e.2 ∈ S₀ → e.2 ∈ B₀))
    (R : ℕ) (hR : 0 < R) (hball : ∀ y ∈ S₀, d o y < R) (hrange : ∀ z ∈ B₀, d o z ≤ R)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hmass : (∑ z ∈ B₀, corr J I₀ o z) ≤ q)
    (E : Finset (Fin n × Fin n)) (hEA : E ⊆ A) (x y : Fin n) :
    corr J E x y ≤ Real.exp (((d x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  sorry

end Coelestis.CriticalPhenomena.SimonCut
