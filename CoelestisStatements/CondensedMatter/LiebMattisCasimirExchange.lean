import CoelestisStatements.CondensedMatter.LiebMattisStrictSectorOrdering

/-!
# CD-22 · The ladder-form total-spin Casimir is the square of the total spin (spin one-half)

Theory: the total-spin Casimir used for the Lieb–Mattis theorem (Lieb and Mattis, 1962).
In the CD-68 convention the Casimir on the sector with `r` down spins is the ladder form
`S⁻S⁺ + S^z(S^z + 1)` (`liebMattisCasimir`). Here it is identified, as a matrix identity on
every sector, with the square of the total spin written as an exchange sum,
`(Σ_x S_x)² = Σ_{x ≠ y} S_x · S_y + Σ_x S_x²`, where `S_x · S_y` is the imported spin-half bond
exchange `spinHalfBond x y` (`P_xy / 2 - 1/4`, with `P_xy` the site transposition) and
`S_x² = 3/4` for spin one-half.

Setting: finite site set `V` with `N` sites; spin one-half; Ising configurations with `r`
down spins. No assumption on `r` (sectors with `r > N` are empty).

Proof sketch: compare matrix entries. On the diagonal, a transposition fixes a configuration
exactly when both sites have the same spin, giving `r(r-1) + (N-r)(N-r-1)` ordered pairs, and
`S⁻S⁺` has diagonal entry `r`. Off the diagonal, `t = P_xy s` holds for exactly the two ordered
pairs formed by the single site of `s \ t` and the single site of `t \ s`, when these
differences are single sites, and for none otherwise; `S⁻S⁺` has entry
`binom(|s ∩ t|, r - 1)`, which is one or zero in the same cases.

Not covered: spins higher than one half.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix QM.ManyBody Finset Equiv
open scoped BigOperators



namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ladder Casimir equals the squared total spin (spin one-half).** On every sector,
`S⁻S⁺ + S^z(S^z + 1) = Σ_{x ≠ y} S_x · S_y + (3/4) N`, the exchange-sum form of
`(Σ_x S_x)²` with `S_x² = 3/4`. -/
theorem lieb_mattis_casimir_exchange (r : ℕ) :
    liebMattisCasimir V r =
      ∑ x : V, ∑ y ∈ (univ : Finset V).erase x, spinHalfBond (r := r) x y +
        ((3 / 4 : ℝ) * Fintype.card V) • (1 : Matrix (SpinSector V r) (SpinSector V r) ℝ) := by
  sorry

end

end Coelestis.CondensedMatter
