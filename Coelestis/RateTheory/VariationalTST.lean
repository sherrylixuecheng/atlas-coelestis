import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Stoodfast.Chemistry.TransitionState

/-!
# RT-06 · Variational transition-state theory upper bound (proofs)

**Theory.** Transition-state theory (RT-05) computes the rate as the one-way equilibrium flux
`k_TST(s)` through a dividing surface `s` between reactants and products. Every trajectory that
reacts crosses the surface forward at least once, but trajectories that cross forward and then
recross back are also counted, so `k_TST(s)` overestimates the exact rate `k` for every choice of
surface (Wigner 1938; Horiuti 1938; Keck 1967). The best transition-state estimate is therefore the
smallest one: `k ≤ inf_s k_TST(s)` (variational TST). For a one-dimensional reaction coordinate
with dividing surfaces labelled by the position `s` on it, the TST rate is a prefactor times the
Boltzmann factor of the free-energy profile `W(s)`, `k_TST(s) = C · exp(−β W(s))`, so the
variationally best surface is the maximum of the free-energy profile.

**Setting.** Assumption-based. The set of admissible dividing surfaces is an arbitrary nonempty
type `σ`; the exact rate `k` and the one-way fluxes `kTST s` are real numbers. The no-recrossing
inequality `k ≤ kTST s` for every surface is an explicit hypothesis (`hBound`), not derived from
dynamics. In the one-dimensional part the surfaces are the points of a closed interval `[a, b]`
(`a ≤ b`), the free-energy profile `W` is continuous on it, and the prefactor `C > 0` and the
inverse temperature `β > 0` do not depend on `s` (the `s`-dependence of the prefactor is absorbed
into `W`, as in the usual generalized free energy of activation).

**Results.**
* `rate_le_iInf_tstRate`: if `k ≤ kTST s` for every surface `s`, then `k ≤ ⨅ s, kTST s`; and the
  infimum is itself a lower bound of every `kTST s` (the variational estimate is the tightest
  TST bound).
* `tstRate_isMinOn_iff_isMaxOn`: on any set of surfaces, `s` minimizes `C exp(−β W)` iff it
  maximizes `W`.
* `vtst_exists_minimizer`: on `[a, b]` with continuous `W` there is a surface `s*` at which `W`
  is maximal; there `k_TST` is minimal, and `⨅ s ∈ [a,b], k_TST(s) = k_TST(s*) = C exp(−β W(s*))`.
* `rate_le_tstRate_at_max`: under the TST upper-bound hypothesis on `[a, b]`, the exact rate obeys
  `k ≤ C exp(−β max W) ≤ k_TST(s)` for every `s ∈ [a, b]`.
* `tstRate_eq_eyringRate`: with `C = k_B T/h` and `β = 1/(R T)`, `k_TST(s)` is the stoodfast
  Eyring rate (RT-05) with activation free energy `W(s)`.

Proofs of the statements in `CoelestisStatements/RateTheory/VariationalTST.lean`, same names.

**Proof sketch.** `le_ciInf` and `ciInf_le` (the family is bounded below by `k`); `exp` is
strictly increasing and `C > 0`, `β > 0`, so `C exp(−β W)` is strictly decreasing in `W`; the
extreme value theorem (`IsCompact.exists_isMaxOn`) gives the maximizer of `W` on `[a, b]`.

**Not covered.** The TST upper-bound inequality itself (a classical result under suitable
local-equilibrium and flux assumptions, here an input), the definition of `k_TST` as a phase-space flux integral,
multidimensional or curved dividing surfaces, quantum effects (tunnelling, where the inequality
can fail), canonical versus microcanonical VTST, and recrossing (transmission) corrections.
-/

namespace Coelestis.RateTheory

open Real Set

/-- One-dimensional TST rate through the dividing surface at `s` on the reaction coordinate:
prefactor `C` times the Boltzmann factor of the free-energy profile, `C · exp(−β W(s))`. -/
noncomputable def tstRate (C β : ℝ) (W : ℝ → ℝ) (s : ℝ) : ℝ :=
  C * exp (-(β * W s))

/-- **Variational TST bound.** If the one-way flux through every dividing surface bounds the exact
rate from above (TST upper-bound inequality, assumed), the exact rate is at most the infimum over
surfaces, and that infimum lies below every individual TST rate. -/
theorem rate_le_iInf_tstRate {σ : Type*} [Nonempty σ] (kTST : σ → ℝ) (k : ℝ)
    (hBound : ∀ s, k ≤ kTST s) :
    k ≤ ⨅ s, kTST s ∧ ∀ s, (⨅ s', kTST s') ≤ kTST s := by
  have hBdd : BddBelow (Set.range kTST) := ⟨k, by rintro _ ⟨s, rfl⟩; exact hBound s⟩
  exact ⟨le_ciInf hBound, fun s => ciInf_le hBdd s⟩

/-- Minimizing the 1D TST rate over a set of surfaces is the same as maximizing the free-energy
profile, for positive prefactor and inverse temperature. -/
theorem tstRate_isMinOn_iff_isMaxOn (C β : ℝ) (W : ℝ → ℝ) (S : Set ℝ) (s : ℝ)
    (hC : 0 < C) (hβ : 0 < β) :
    IsMinOn (tstRate C β W) S s ↔ IsMaxOn W S s := by
  have hmono : ∀ x y, tstRate C β W x ≤ tstRate C β W y ↔ W y ≤ W x := by
    intro x y
    unfold tstRate
    rw [mul_le_mul_iff_of_pos_left hC, exp_le_exp, neg_le_neg_iff,
      mul_le_mul_iff_of_pos_left hβ]
  constructor
  · intro h x hx
    exact (hmono s x).1 (h hx)
  · intro h x hx
    exact (hmono s x).2 (h hx)

/-- **Variational surface at the free-energy maximum.** On a closed interval with continuous
free-energy profile there is a surface `s*` maximizing `W`; it minimizes the TST rate, and the
infimum of the TST rate over the interval equals `C exp(−β W(s*))`. -/
theorem vtst_exists_minimizer (C β : ℝ) (W : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) (hC : 0 < C) (hβ : 0 < β) :
    ∃ sStar ∈ Icc a b, IsMaxOn W (Icc a b) sStar ∧ IsMinOn (tstRate C β W) (Icc a b) sStar ∧
      (⨅ s : Icc a b, tstRate C β W s) = C * exp (-(β * W sStar)) := by
  obtain ⟨sStar, hs, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hW
  have hMin : IsMinOn (tstRate C β W) (Icc a b) sStar :=
    (tstRate_isMinOn_iff_isMaxOn C β W _ sStar hC hβ).2 hMax
  refine ⟨sStar, hs, hMax, hMin, ?_⟩
  have : Nonempty (Icc a b) := ⟨⟨sStar, hs⟩⟩
  apply le_antisymm
  · exact (ciInf_le ⟨tstRate C β W sStar, by rintro _ ⟨x, rfl⟩; exact hMin x.2⟩
      (⟨sStar, hs⟩ : Icc a b)).trans_eq rfl
  · exact le_ciInf fun x => hMin x.2

/-- **Exact rate below the barrier-top TST rate.** Under the TST upper-bound hypothesis on `[a, b]`,
at any maximizer `s*` of `W` the exact rate satisfies `k ≤ k_TST(s*) ≤ k_TST(s)` for all
`s ∈ [a, b]`. -/
theorem rate_le_tstRate_at_max (C β : ℝ) (W : ℝ → ℝ) (a b k sStar : ℝ)
    (hC : 0 < C) (hβ : 0 < β) (hMax : IsMaxOn W (Icc a b) sStar) (hs : sStar ∈ Icc a b)
    (hBound : ∀ s ∈ Icc a b, k ≤ tstRate C β W s) :
    k ≤ tstRate C β W sStar ∧ ∀ s ∈ Icc a b, tstRate C β W sStar ≤ tstRate C β W s := by
  have hMin := (tstRate_isMinOn_iff_isMaxOn C β W _ sStar hC hβ).2 hMax
  exact ⟨hBound sStar hs, fun s hs' => hMin hs'⟩

/-- With prefactor `k_B T/h` and `β = 1/(R T)` (molar free energies), the 1D TST rate is the
Eyring rate of RT-05 with activation free energy `W(s)` (enthalpy `W(s)`, entropy `0`). -/
theorem tstRate_eq_eyringRate (kB h R T : ℝ) (W : ℝ → ℝ) (s : ℝ) :
    tstRate (kB * T / h) (1 / (R * T)) W s = Stoodfast.Chemistry.eyringRate kB h R T (W s) 0 := by
  simp only [tstRate, Stoodfast.Chemistry.eyringRate, mul_zero, sub_zero]
  congr 2
  ring

end Coelestis.RateTheory
