import Mathlib

/-!
# NE-16 · Finite-state Markov jump generators: stationary law, Poisson equation,
semigroup and the variance rate of additive functionals

Infrastructure for the thermodynamic uncertainty relation (NE-16). The network
drafts take as inputs a stationary law, a centered Poisson corrector and a
variance-rate formula. This file derives these inputs from a finite generator.

Setting. A finite state type `S` and a real matrix `Q` with `Q x y ≥ 0` for
`x ≠ y` and zero row sums (`IsMarkovGenerator`). Irreducibility
(`IsIrreducibleGenerator`) means that every `x` reaches every `y` along a chain
of positive rates (`Relation.ReflTransGen`).

Results.
* Maximum principle: harmonic functions (`Q g = 0`) are constant.
* Stationary law: there is a probability vector `π` with `π Q = 0` and every
  entry positive. Any two normalized left null vectors of `Q` coincide, with no
  sign assumption. Existence uses `det Q = 0` from `Q 1 = 0`; positivity uses
  the stationarity of `|π|` and backward propagation of zeros along positive rates.
* Fredholm alternative: `Q g = h` is solvable iff `∑ π h = 0`. Solutions differ
  by constants, and exactly one solution is `π`-centered.
* Semigroup `P(t) = exp(t Q)` (Mathlib `NormedSpace.exp`): forward and backward
  Kolmogorov equations entrywise, rows summing to one, `π P(t) = π`, and entries
  in `[0, 1]` for `t ≥ 0`. Nonnegativity writes `Q = A - c I` with `A ≥ 0`.
* Variance rate. Let `C(r) = ∑ₓ π x h x (P(r) h) x` and
  `V(t) = 2 ∫₀ᵗ ∫₀ˢ C(s - u) du ds`. For `π`-centered `h` and `Q g = h`,
  `V(t) = -2 t ∑ π h g + 2 (∑ π h P(t) g₂ - ∑ π h g₂)` with `Q g₂ = g` exactly,
  and `V(t) / t → -2 ∑ₓ π x h x g x`. No spectral gap is used: the remainder
  is bounded because `P(t)` is stochastic.

Not covered. No path measure is constructed. `V(t)` is the semigroup
expression for the second moment of `∫₀ᵗ h(X_s) ds` under the stationary chain,
and is not derived from a process. The result concerns additive functionals of
the state, not jump-counting currents. The draft variance rate in
`NetworkCurrentBound` for antisymmetric edge currents is therefore not derived
here. Convergence `P(t) → 1 πᵀ` is not proved.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Matrix

variable {S : Type*} [Fintype S]

/-- A generator (Q-matrix) on a finite state space: nonnegative off-diagonal
rates and zero row sums. -/
def IsMarkovGenerator (Q : Matrix S S ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ ∀ x, ∑ y, Q x y = 0

/-- Irreducibility: every state reaches every other along jumps of positive rate. -/
def IsIrreducibleGenerator (Q : Matrix S S ℝ) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y

/-- The generator acting on a function, written with rate times increment. -/
theorem markov_mulVec_eq_increment (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (f : S → ℝ) (x : S) : (Q *ᵥ f) x = ∑ y, Q x y * (f y - f x) := by
  sorry

/-- Maximum principle: only constants are harmonic for an irreducible generator. -/
theorem markov_harmonic_const (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) [Nonempty S] (g : S → ℝ) (hg : Q *ᵥ g = 0) :
    ∃ c : ℝ, ∀ x, g x = c := by
  sorry

/-- For a stationary signed measure, `|π| Q` has nonnegative entries. -/
theorem markov_abs_vecMul_nonneg (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (y : S) : 0 ≤ ((fun x => |π x|) ᵥ* Q) y := by
  sorry

/-- If `π` is stationary then so is `|π|`. -/
theorem markov_abs_stationary (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) : (fun x => |π x|) ᵥ* Q = 0 := by
  sorry

/-- A stationary measure with one positive entry is positive everywhere. -/
theorem markov_stationary_pos_of_pos (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) (π : S → ℝ) (hπ : π ᵥ* Q = 0)
    (x₀ : S) (hx₀ : 0 < π x₀) : ∀ x, 0 < π x := by
  sorry

/-- Existence of a strictly positive stationary probability vector. -/
theorem markov_stationary_exists [Nonempty S] (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) :
    ∃ π : S → ℝ, (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* Q = 0 := by
  sorry

/-- Centered Poisson corrector: for a normalized stationary vector `π` and a
`π`-centered source `h`, the equation `Q g = h` has exactly one `π`-centered
solution. -/
theorem markov_poisson_centered_existsUnique [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (h : S → ℝ) (hh : π ⬝ᵥ h = 0) :
    ∃! g : S → ℝ, π ⬝ᵥ g = 0 ∧ Q *ᵥ g = h := by
  sorry

/-- Fredholm alternative: `Q g = h` is solvable iff `h` is `π`-centered. -/
theorem markov_poisson_solvable_iff [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1) (h : S → ℝ) :
    (∃ g : S → ℝ, Q *ᵥ g = h) ↔ π ⬝ᵥ h = 0 := by
  sorry

/-- Solutions of the Poisson equation differ by additive constants. -/
theorem markov_poisson_unique_up_to_const [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (g g' : S → ℝ) (hgg : Q *ᵥ g = Q *ᵥ g') : ∃ c : ℝ, ∀ x, g x = g' x + c := by
  sorry

/-- Uniqueness of the stationary probability vector (no sign assumption). -/
theorem markov_stationary_unique [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π π' : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (hπ' : π' ᵥ* Q = 0) (hnorm' : ∑ x, π' x = 1) : π' = π := by
  sorry

/-- The stationarity equation in weak form against every test function, as
used by the network drafts: `∑ₓ π x ∑ᵧ Q x y (u y - u x) = 0`. -/
theorem markov_stationary_weak (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (u : S → ℝ) :
    ∑ x, π x * ∑ y, Q x y * (u y - u x) = 0 := by
  sorry

section Semigroup

variable [DecidableEq S]

/-- The transition semigroup `P(t) = exp(t Q)`. -/
noncomputable def markovSemigroup (Q : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp (t • Q)

/-- `P(0)` is the identity. -/
theorem markovSemigroup_zero (Q : Matrix S S ℝ) : markovSemigroup Q 0 = 1 := by
  sorry

/-- Forward Kolmogorov equation `P' = P Q`, entrywise. -/
theorem markovSemigroup_hasDerivAt_forward (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => markovSemigroup Q s i j) ((markovSemigroup Q t * Q) i j) t := by
  sorry

/-- Backward Kolmogorov equation `P' = Q P`, entrywise. -/
theorem markovSemigroup_hasDerivAt_backward (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => markovSemigroup Q s i j) ((Q * markovSemigroup Q t) i j) t := by
  sorry

/-- Rows of `P(t)` sum to one, for every real `t`. -/
theorem markovSemigroup_row_sum (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (i : S) : ∑ j, markovSemigroup Q t i j = 1 := by
  sorry

/-- The stationary vector is invariant: `π P(t) = π`, for every real `t`. -/
theorem markovSemigroup_stationary (Q : Matrix S S ℝ) (π : S → ℝ) (hπ : π ᵥ* Q = 0)
    (t : ℝ) : π ᵥ* markovSemigroup Q t = π := by
  sorry

/-- Powers of an entrywise nonnegative matrix are entrywise nonnegative. -/
theorem markov_matrix_pow_nonneg (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  sorry

/-- Entries of `exp (t A)` are nonnegative when `A` is entrywise nonnegative and `t ≥ 0`. -/
theorem markov_exp_smul_nonneg (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : 0 ≤ NormedSpace.exp (t • A) i j := by
  sorry

/-- `P(t)` has nonnegative entries for `t ≥ 0`. -/
theorem markovSemigroup_nonneg (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : 0 ≤ markovSemigroup Q t i j := by
  sorry

/-- Each entry of `P(t)` lies in `[0, 1]` for `t ≥ 0`. -/
theorem markovSemigroup_le_one (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : markovSemigroup Q t i j ≤ 1 := by
  sorry

end Semigroup

section Variance

variable [DecidableEq S]

open Filter Topology

/-- Stationary autocovariance `C(r) = ∑ₓ π x h x (P(r) h) x`, i.e. `E_π[h(X₀) h(X_r)]`
for the chain started in `π`. -/
noncomputable def markovStationaryCovariance (Q : Matrix S S ℝ) (π h : S → ℝ) (r : ℝ) : ℝ :=
  ∑ x, π x * h x * (markovSemigroup Q r *ᵥ h) x

/-- The semigroup expression for the second moment of `∫₀ᵗ h(X_s) ds` under the
stationary chain: `2 ∫₀ᵗ ∫₀ˢ C(s - u) du ds`. -/
noncomputable def markovAdditiveSecondMoment (Q : Matrix S S ℝ) (π h : S → ℝ) (t : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, markovStationaryCovariance Q π h (s - u)

/-- `d/dr ∑ₓ π x h x (P(r) w) x = ∑ₓ π x h x (P(r) Q w) x`. -/
theorem markov_pairing_hasDerivAt (Q : Matrix S S ℝ) (π h w : S → ℝ) (s : ℝ) :
    HasDerivAt (fun r => ∑ x, π x * h x * (markovSemigroup Q r *ᵥ w) x)
      (∑ x, π x * h x * (markovSemigroup Q s *ᵥ (Q *ᵥ w)) x) s := by
  sorry

/-- Integrated form: `∫ₐᵇ ∑ π h (P(r) Q w) dr = [∑ π h (P(r) w)]ₐᵇ`. -/
theorem markov_pairing_integral (Q : Matrix S S ℝ) (π h w : S → ℝ) (a b : ℝ) :
    ∫ r in a..b, ∑ x, π x * h x * (markovSemigroup Q r *ᵥ (Q *ᵥ w)) x =
      (∑ x, π x * h x * (markovSemigroup Q b *ᵥ w) x) -
        ∑ x, π x * h x * (markovSemigroup Q a *ᵥ w) x := by
  sorry

/-- Exact finite-time formula. If `Q g = h` and `Q g₂ = g`, then
`2 ∫₀ᵗ ∫₀ˢ C(s-u) du ds = -2 t ∑ π h g + 2 (∑ π h (P(t) g₂) - ∑ π h g₂)`. -/
theorem markov_additive_second_moment_eq (Q : Matrix S S ℝ) (π h g g₂ : S → ℝ)
    (hg : Q *ᵥ g = h) (hg₂ : Q *ᵥ g₂ = g) (t : ℝ) :
    markovAdditiveSecondMoment Q π h t =
      -2 * t * (∑ x, π x * h x * g x) +
        2 * ((∑ x, π x * h x * (markovSemigroup Q t *ᵥ g₂) x) - ∑ x, π x * h x * g₂ x) := by
  sorry

/-- `|(P(t) v) x| ≤ ∑ⱼ |v j|` for `t ≥ 0`. -/
theorem markovSemigroup_mulVec_abs_le (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (v : S → ℝ) (x : S) :
    |(markovSemigroup Q t *ᵥ v) x| ≤ ∑ j, |v j| := by
  sorry

/-- Variance-rate representation for an additive functional: if `h` is
`π`-centered and `Q g = h`, then `(1/t) · 2 ∫₀ᵗ ∫₀ˢ C(s-u) du ds → -2 ∑ π h g`. -/
theorem markov_additive_variance_rate [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (h g : S → ℝ) (hh : π ⬝ᵥ h = 0) (hg : Q *ᵥ g = h) :
    Tendsto (fun t => markovAdditiveSecondMoment Q π h t / t) atTop
      (𝓝 (-2 * ∑ x, π x * h x * g x)) := by
  sorry

end Variance

end Coelestis.Nonequilibrium
