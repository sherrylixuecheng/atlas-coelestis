import CoelestisStatements.CriticalPhenomena.BerlinKacExactFreeEnergy

/-!
# CP-19 · Berlin–Kac spherical model: free boundary conditions give the same free energy

**Theory.** The Berlin–Kac spherical model with nearest-neighbour coupling. Last round
(`BerlinKacExactFreeEnergy`, CP-19.1–.8) proved the exact free energy and "analytic iff `d ≤ 2`"
along the periodic tori `(ℤ/(L+1))^d`. Here the lattice `ℤ^d` is exhausted instead by the boxes
`Λ_L = {0, …, L}^d` with **free boundary conditions**: only the bonds inside the box are kept, that
is the torus bond sum `∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` without the wrap-around bonds (`xⱼ = L`). With the
spherical constraint this is the same as the Dirichlet (zero outside the box) gradient form, up to
the constant `exp (N β d)`.

**Setting and assumptions.** `d, L ∈ ℕ`, `N = (L+1)^d` sites, hard spherical constraint
`∑ sₓ² = N` written on the unit sphere (`berlinKacHardPartition` conventions of CP-55/CP-59, with
the surface-measure normalisation `(N/2) log N`). The free-boundary coupling matrix is diagonalised
by the product sine basis `∏ⱼ sin (π (xⱼ+1)(kⱼ+1)/(L+2))`, with gaps
`g_box(k) = ∑ⱼ (1 - cos (π (kⱼ+1)/(L+2)))` (`berlinKacBoxGap`). No assumption on `β` or `d` is
needed for the comparison; the limits use `d ≥ 1`, `β > 0`.

**Results.**
* `berlinKac_box_torus_freeEnergy_sub_le` (CP-19.10): for every `d, L, β` the per-site
  hard-sphere log-partition functions with the box spectrum and with the torus spectrum differ by
  at most `|β| d π / (2 (L+2))`.
* `berlinKac_box_freeEnergy_limit_formula` (CP-19.9): hence the box limit is the torus limit
  `ψ_d(β)/2 + log (2π/β)/2`, for every `d ≥ 1` and `β > 0`.
* `berlinKac_box_nn_partition_eq` (CP-19.11): the real-space free-boundary partition integral is
  `exp (N β d)` times the diagonal integral with couplings `-2β g_box`.
* `berlinKac_box_nn_freeEnergy_limit_formula` (CP-19.12): the real-space free-boundary free energy
  tends to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`, the same limit as on the torus (CP-19.2).
* `berlinKac_box_torus_nn_freeEnergy_sub_le` (CP-19.13): free and periodic boundary conditions
  change the real-space per-site free energy by at most `|β| d π / (L+2)`, for every `L`.
* `berlinKac_box_nn_physicalFreeEnergy_analytic_iff` (CP-19.14): the free-boundary thermodynamic
  free energy is real-analytic on `(0, ∞)` iff `d ≤ 2`.

**Proof sketch.** (i) Pair the box modes with the torus modes of the same side coordinatewise:
odd `a` goes to `(a+1)/2`, even `a = 2k` to `-k mod (L+1)`. The paired angles
`π(a+1)/(L+2)` and `2π m/(L+1)` (up to `cos (2π - x) = cos x`) differ by at most `π/(L+2)`, so the
gaps differ by at most `d π/(L+2)` mode by mode. The hard-sphere integral is invariant under
relabelling the modes (rotation invariance, CP-55), monotone in the couplings, and a constant
shift `c` of all couplings multiplies it by `exp (N c/2)` (the constraint `∑ ω² = 1`). This
sandwiches the box integral between `exp (∓ N |β| d π/(2(L+2)))` times the torus integral.
(ii) The one-dimensional sine vectors are eigenvectors of the path adjacency
(`sin (aθ) + sin ((a+2)θ) = 2 cos θ sin ((a+1)θ)`, with `sin 0 = sin ((L+2)θ) = 0`); they are
orthogonal because the eigenvalues `2 cos θₖ` are distinct and the path matrix is symmetric.
Normalised, their products give an orthogonal matrix `U` with `K_box = U diag(μ) Uᵀ`; equal
characteristic polynomials and `berlinKacHard_matrix_eq` (CP-55) give the partition identity.

**Not covered.** General exhaustions (non-cubic boxes, other shapes), Neumann (free gradient-form)
boundary conditions in real space, and boundary fields; critical exponents and magnetisation.

Catalogue: CP-19 (exact free energy on `ℤ^d`, phase transition iff `d > 2`), CP-19.9–CP-19.14.
-/

open MeasureTheory Filter Set Real Metric
open scoped Topology Matrix

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Gaps of the free-boundary box `{0, …, L}^d`: the nearest-neighbour coupling matrix of the box
(bonds inside the box only) has the sine eigenvectors `∏ⱼ sin (π (xⱼ + 1)(kⱼ + 1)/(L + 2))` with
eigenvalues `2 ∑ⱼ cos (π (kⱼ + 1)/(L + 2)) = 2d - 2 g_box(k)`, `k ∈ {0, …, L}^d`. -/
noncomputable def berlinKacBoxGap (d L : ℕ) (k : Fin d → Fin (L + 1)) : ℝ :=
  ∑ j, (1 - Real.cos (π * ((k j).val + 1 : ℝ) / (L + 2 : ℝ)))

/-- Hard spherical-constraint partition integral of the real-space nearest-neighbour model on the
box `{0, …, L}^d` with free boundary conditions: the torus bond sum `∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}` without
the wrap-around bonds (those with `xⱼ = L`). With `s = √N ω` the exponent is
`β ∑_{⟨xy⟩ ⊂ box} sₓ s_y` on `∑ sₓ² = N`, `N = (L+1)^d`. -/
noncomputable def berlinKacBoxNNPartition (d L : ℕ) (β : ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
    Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β *
      ∑ x, ∑ j, if (x j).val < L then
        (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) x *
          (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) (x + Pi.single j 1) else 0)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere

/-- **Boundary-condition comparison (Fourier form), CP-19.10.** For every `d`, `L` and `β`, the
per-site hard-sphere log-partition functions of the free-boundary box `{0, …, L}^d` (sine spectrum
`g_box`) and of the periodic torus `(ℤ/(L+1))^d` (spectrum `g_L`) differ by at most
`|β| d π / (2 (L + 2))`. -/
theorem berlinKac_box_torus_freeEnergy_sub_le (d L : ℕ) (β : ℝ) :
    |(Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      (Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)| ≤
      |β| * d * π / (2 * ((L : ℝ) + 2)) := by
  sorry

/-- **Real-space free-boundary partition identity, CP-19.11.** On the box `{0, …, L}^d` with
free boundary conditions, the hard spherical-constraint integral of the nearest-neighbour
coupling `N β ∑_{⟨xy⟩ ⊂ box} ωₓ ω_y` equals `exp (N β d)` times the diagonal integral with
couplings `-2β g_box(k)` (sine-basis diagonalisation). -/
theorem berlinKac_box_nn_partition_eq (d L : ℕ) (β : ℝ) :
    berlinKacBoxNNPartition d L β =
      Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β * d) *
        berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(2 * β * berlinKacBoxGap d L k)) := by
  sorry

/-- **Free versus periodic boundary conditions, real space, CP-19.13.** For every `d`, `L` and
`β`, the per-site log-partition functions of the real-space nearest-neighbour spherical model on
the box `{0, …, L}^d` with free boundary conditions and on the torus `(ℤ/(L+1))^d` differ by at
most `|β| d π / (L + 2)`. -/
theorem berlinKac_box_torus_nn_freeEnergy_sub_le (d L : ℕ) (β : ℝ) :
    |(Real.log (berlinKacBoxNNPartition d L β) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      (Real.log (berlinKacTorusNNPartition d L β) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)| ≤
      |β| * d * π / ((L : ℝ) + 2) := by
  sorry

/-- **Free-boundary box limit (Fourier form), CP-19.9.** For `d ≥ 1` and `β > 0` the per-site
hard-sphere log-partition function with the free-boundary box spectrum `g_box` on `{0, …, L}^d`
tends to `ψ_d(β)/2 + log (2π/β)/2`, the same limit as on the periodic torus (CP-19.1). -/
theorem berlinKac_box_freeEnergy_limit_formula (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  sorry

/-- **Real-space free-boundary limit, CP-19.12.** For `d ≥ 1` and `β > 0` the per-site
log-partition function of the real-space nearest-neighbour spherical model on the box
`{0, …, L}^d` with free boundary conditions tends to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`, the
torus value (CP-19.2): the free energy does not depend on the boundary condition. -/
theorem berlinKac_box_nn_freeEnergy_limit_formula (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacBoxNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  sorry

/-- **Phase transition iff `d > 2` with free boundary conditions, CP-19.14.** For `d ≥ 1`, any
function that is the free-boundary thermodynamic limit of the real-space nearest-neighbour model
at every `β > 0` is real-analytic on `(0, ∞)` iff `d ≤ 2`. -/
theorem berlinKac_box_nn_physicalFreeEnergy_analytic_iff (d : ℕ) (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacBoxNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  sorry

end Coelestis.CriticalPhenomena
