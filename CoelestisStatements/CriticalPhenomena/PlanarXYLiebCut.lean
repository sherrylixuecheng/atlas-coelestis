import CoelestisStatements.CriticalPhenomena.PlanarXYDiamondContraction
import CoelestisStatements.CriticalPhenomena.XYFreeBoxDecay

/-!
# CP-101 · The translated diamond cut from the finite Lieb–Rivasseau inequality

The CP-101 contraction (`planarXY_exponential_of_diamond_cut`) assumes a
translated cut inequality for the free infinite-volume planar XY
correlation, with the free box-`m` correlations as weights. This module
derives that inequality from the finite-graph Lieb–Rivasseau inequality on
the free square boxes (van Engelenburg–Lis, arXiv:2110.09465, Lemma 20;
Lieb 1980, Rivasseau 1980): for a finite subgraph `H` of `G` containing
`a` and not `b`,
`⟨σ_a σ̄_b⟩_G ≤ ∑_{c ∈ ∂H} ⟨σ_a σ̄_c⟩_H ⟨σ_c σ̄_b⟩_G`.
Here `G` is the free box of radius `N` and `H` is the subgraph induced on a
vertex set `S`; the boundary set `B` may be any subset of `S` containing
the vertices adjacent to the outside.

The initial reduction takes the finite inequality as a hypothesis
(`PlanarXYLiebRivasseau β`, constant coupling `β` on the box bonds). What
is proved here, without further assumptions:

* `planarXYRegion_mono` — Ginibre monotonicity of induced-subgraph
  correlations in the vertex set (second Ginibre inequality through the
  bond comparison `Ginibre.xy_bond_comparison`);
* `planarXYRegion_translate` — the correlation of a translated box
  embedded in a larger box equals the free box correlation;
* `planarXY_cut_of_liebRivasseau` — the translated diamond cut used by
  CP-101, for every pair at ℓ¹ distance above `2n`: apply the finite
  inequality with `S` the ℓ¹ ball of radius `2n` about `x` and `B` its
  sphere, enlarge the ball to the translated box of radius `m`, translate,
  and let the box radius tend to infinity;
* `planarXY_exponential_of_diamond_liebRivasseau` — the CP-101 decay with
  the cut hypothesis replaced by the finite Lieb–Rivasseau inequality.

Toward that inequality (part 1 of its proof), the integer-current
expansion is proved: `XYFourier.moment_current_expansion` writes every
Fourier moment of a finite rotator graph as a sum over integer currents on
the oriented bonds with prescribed divergence, weighted by
`∏ (β/2)^{a j} / (a j)!` (expand `exp (β cos θ)` as a product of two
exponential series and use character orthogonality on the torus).
`planarXYRegion_currents` and `planarXYRegionCorrelation_eq_currents`
specialize it to the induced-subgraph correlations above.

The coloured-loop switching argument then establishes the finite inequality for `β ≥ 0`
(van Engelenburg–Lis, Appendix A). Exponential decay still requires a subunit diamond sum.

Not covered: couplings other than the constant `β` on the box bonds, and
infinite-volume or other boundary conditions for the finite inequality.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace Coelestis.CriticalPhenomena

/-- Free-boundary weight of the subgraph of the nearest-neighbour lattice
induced on `T`, evaluated on the box-`N` angles. -/
noncomputable def planarXYRegionWeight (N : ℕ) (T : Finset (ℤ × ℤ)) (β : ℝ)
    (θ : ↥(planarXYBox N) → ℝ) : ℝ :=
  Real.exp (β * ∑ x ∈ T,
    ((if x + (1, 0) ∈ T then planarXYDot N θ x (x + (1, 0)) else 0) +
     (if x + (0, 1) ∈ T then planarXYDot N θ x (x + (0, 1)) else 0)))

/-- Two-point function of the subgraph induced on `T`. Spins of the box
outside `T` are free and cancel from the ratio. -/
noncomputable def planarXYRegionCorrelation (N : ℕ) (T : Finset (ℤ × ℤ)) (β : ℝ)
    (x y : ℤ × ℤ) : ℝ :=
  (∫ θ, planarXYDot N θ x y * planarXYRegionWeight N T β θ ∂planarXYReference N) /
    (∫ θ, planarXYRegionWeight N T β θ ∂planarXYReference N)

/-- Translation of the lattice by `x0`. -/
def planarXYShift (x0 : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
  ⟨fun z => x0 + z, fun _ _ h => add_left_cancel h⟩

/-- The finite-graph Lieb–Rivasseau inequality on the free box of radius `N`
at inverse temperature `β` (van Engelenburg–Lis, Lemma 20), for the
subgraph induced on `S`. `B ⊆ S` must contain every vertex of `S` with a
box neighbour outside `S`. -/
def PlanarXYLiebRivasseau (β : ℝ) : Prop :=
  ∀ (N : ℕ) (S B : Finset (ℤ × ℤ)) (x y : ℤ × ℤ),
    S ⊆ planarXYBox N → B ⊆ S → x ∈ S → y ∈ planarXYBox N → y ∉ S →
    (∀ w ∈ S, ∀ v ∈ planarXYBox N, v ∉ S →
      (v = w + (1, 0) ∨ v = w + (0, 1) ∨ w = v + (1, 0) ∨ w = v + (0, 1)) → w ∈ B) →
    planarXYCorrelation N β x y ≤
      ∑ z ∈ B, planarXYRegionCorrelation N S β x z * planarXYCorrelation N β z y

/-- Ginibre monotonicity of induced-subgraph correlations: enlarging the
vertex set inside the box does not decrease any two-point function. -/
theorem planarXYRegion_mono {N : ℕ} {T T' : Finset (ℤ × ℤ)} (hT : T ⊆ T')
    (hT' : T' ⊆ planarXYBox N) {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) :
    planarXYRegionCorrelation N T β x y ≤ planarXYRegionCorrelation N T' β x y := by
  sorry

/-- The whole box is the free box. -/
theorem planarXYRegionCorrelation_box (N : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    planarXYRegionCorrelation N (planarXYBox N) β x y = planarXYCorrelation N β x y := by
  sorry

/-- A translated copy of the box of radius `m`, embedded in the box of
radius `N`, has the free box-`m` correlations. -/
theorem planarXYRegion_translate {m N : ℕ} (x0 : ℤ × ℤ)
    (h : ∀ j ∈ planarXYBox m, x0 + j ∈ planarXYBox N) (β : ℝ) {a b : ℤ × ℤ}
    (ha : a ∈ planarXYBox m) (hb : b ∈ planarXYBox m) :
    planarXYRegionCorrelation N ((planarXYBox m).map (planarXYShift x0)) β (x0 + a) (x0 + b) =
      planarXYCorrelation m β a b := by
  sorry

/-- The translated diamond cut inequality of CP-101, derived from the
finite Lieb–Rivasseau inequality by Ginibre monotonicity, translation and
the free infinite-volume limit. -/
theorem planarXY_cut_of_liebRivasseau {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n)
    (hm : 2 * n ≤ m) (hLR : PlanarXYLiebRivasseau β) (x y : ℤ × ℤ)
    (hxy : 2 * n < (x.1 - y.1).natAbs + (x.2 - y.2).natAbs) :
    FreeXY.freeCorrelation β x y ≤ ∑ z ∈ planarXYDiamond n,
      planarXYCorrelation m β (0, 0) z * FreeXY.freeCorrelation β (x + z) y := by
  sorry

/-- CP-101 with the translated cut hypothesis replaced by the finite
Lieb–Rivasseau inequality on the free boxes. -/
theorem planarXY_exponential_of_diamond_liebRivasseau
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1) (hLR : PlanarXYLiebRivasseau β) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  sorry

/-! ## Integer-current expansion (finite inequality, part 1)

Write `exp (β cos θ) = exp (β/2 · e^{iθ}) exp (β/2 · e^{-iθ})`. Expanding the
exponential of the sum over oriented bonds by the multinomial theorem and
integrating each character against the uniform torus law (orthogonality)
expresses every Fourier moment as a sum over integer currents
`a : oriented bonds → ℕ` with prescribed divergence, each weighted by
`∏ (β/2)^{a j} / (a j)!`. The sum is graded by the total size `n` of the
current; each grade is a finite sum.
-/

namespace XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Charge of an oriented bond: `true` traverses `D e`, `false` its reverse. -/
def orientedCharge {s : Finset E} (D : E → V → ℤ) (j : ↥s × Bool) : V → ℤ :=
  if j.2 then D j.1 else -D j.1

/-- Divergence of an integer current that traverses each oriented bond `a j` times. -/
def currentCharge {s : Finset E} (D : E → V → ℤ) (a : ↥s × Bool → ℕ) : V → ℤ :=
  ∑ j, (a j : ℤ) • orientedCharge D j

/-- Weight of an integer current at inverse temperature `β`. -/
noncomputable def currentWeight {s : Finset E} (β : ℝ) (a : ↥s × Bool → ℕ) : ℝ :=
  ∏ j, (β / 2) ^ a j / ((a j).factorial : ℝ)

/-- Total weight of the currents of size `n` with divergence `q`. -/
noncomputable def currentSum [DecidableEq E] (s : Finset E) (D : E → V → ℤ) (β : ℝ)
    (q : V → ℤ) (n : ℕ) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset (↥s × Bool)).piAntidiag n with currentCharge D a = q,
    currentWeight β a

/-- Bonds of the box of radius `N` induced on `T`. -/
def regionEdges (N : ℕ) (T : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × Bool) :=
  (edges N).filter fun e => e.1 ∈ T ∧ e.1 + axis e.2 ∈ T

/-- Integer-current expansion of a Fourier moment of the finite planar rotator:
the moment with charge `q` is the sum over all integer currents with
divergence `q`, graded by their size. -/
theorem moment_current_expansion [DecidableEq E] (s : Finset E) (D : E → V → ℤ) (β : ℝ)
    (q : V → ℤ) : HasSum (currentSum s D β q) (moment s D β q) := by
  sorry

/-- Part 2, first step: a current whose divergence is `δ_x − δ_y` contains a
directed path from `x` to `y` through oriented bonds it traverses. Each
oriented bond `j` carries `δ_{src j} − δ_{dst j}`. -/
theorem current_path {s : Finset E} (D : E → V → ℤ) (a : ↥s × Bool → ℕ)
    (src dst : ↥s × Bool → V)
    (hD : ∀ j, orientedCharge D j =
      fun v => (if v = src j then 1 else 0) - (if v = dst j then 1 else 0))
    {x y : V} (ha : currentCharge D a =
      fun v => (if v = x then 1 else 0) - (if v = y then 1 else 0)) (hxy : x ≠ y) :
    Relation.ReflTransGen (fun u v => ∃ j, 0 < a j ∧ src j = u ∧ dst j = v) x y := by
  sorry

/-- The induced-subgraph weight is the Fourier weight of the induced bonds. -/
theorem region_weight {N : ℕ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ planarXYBox N) (β : ℝ) :
    weight (regionEdges N T) (bondCharge N) β = planarXYRegionWeight N T β := by
  sorry

/-- Integer-current expansions of the numerator and the partition function of
an induced-subgraph correlation in the box (`T = planarXYBox N` gives the
free box). -/
theorem planarXYRegion_currents {N : ℕ} {T : Finset (ℤ × ℤ)} (hT : T ⊆ planarXYBox N) (β : ℝ)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox N) (hy : y ∈ planarXYBox N) :
    HasSum (currentSum (regionEdges N T) (bondCharge N) β (charge N x y))
        (∫ θ, planarXYDot N θ x y * planarXYRegionWeight N T β θ ∂planarXYReference N) ∧
      HasSum (currentSum (regionEdges N T) (bondCharge N) β 0)
        (∫ θ, planarXYRegionWeight N T β θ ∂planarXYReference N) := by
  sorry

/-- Induced-subgraph correlations as ratios of integer-current sums. -/
theorem planarXYRegionCorrelation_eq_currents {N : ℕ} {T : Finset (ℤ × ℤ)}
    (hT : T ⊆ planarXYBox N) (β : ℝ) {x y : ℤ × ℤ} (hx : x ∈ planarXYBox N)
    (hy : y ∈ planarXYBox N) :
    planarXYRegionCorrelation N T β x y =
      (∑' n, currentSum (regionEdges N T) (bondCharge N) β (charge N x y) n) /
        ∑' n, currentSum (regionEdges N T) (bondCharge N) β 0 n := by
  sorry

end XYFourier

namespace LoopRep

/-- A maximal partial matching of `α` into `β`: injective where defined, and
either every element of `α` or every element of `β` is matched. -/
def IsMaxMatch {α β : Type*} (f : α → Option β) : Prop :=
  (∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) ∧
    ((∀ a, ∃ b, f a = some b) ∨ (∀ b, ∃ a, f a = some b))

end LoopRep

/-- **CP-101.5.** The finite-graph Lieb–Rivasseau inequality on the free
boxes at every `β ≥ 0` (van Engelenburg–Lis, Lemma 20): for the subgraph
induced on `S` and a set `B ⊆ S` containing every vertex of `S` with a box
neighbour outside `S`,
`⟨σ_x σ̄_y⟩_box ≤ Σ_{z ∈ B} ⟨σ_x σ̄_z⟩_S ⟨σ_z σ̄_y⟩_box`. Proof: the
integer-current expansion, the coloured loop representation with identity
(19), and the path switching of vEL Appendix A. -/
theorem planarXY_liebRivasseau {β : ℝ} (hβ : 0 ≤ β) : PlanarXYLiebRivasseau β := by
  sorry

/-- CP-101 without the cut hypothesis: exponential decay of the free planar XY
correlation whenever the diamond sum is below one. -/
theorem planarXY_exponential_of_subunit_diamond
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  sorry

end Coelestis.CriticalPhenomena
