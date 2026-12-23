import CoelestisStatements.MaterialsResponse.WeissMolecularField

/-!
# MR-30 · Néel two-sublattice mean-field antiferromagnet (statement)

**Theory.** Néel (1932, 1936): an antiferromagnet is two interpenetrating sublattices `A` and `B`
whose moments feel a molecular field from the *other* sublattice, opposed to its magnetization.
Each sublattice obeys its own Weiss equation (MR-04); the pair of coupled equations gives the
Néel temperature, the Curie–Weiss law above it with a negative Curie–Weiss temperature, and a
temperature-independent perpendicular susceptibility below it.

**Normalization (exact).** `n > 0` spin-½ moments of size `μ > 0` per unit volume, `n / 2` on each
sublattice; `M_A`, `M_B` are the sublattice magnetizations per unit (total) volume, so each
saturates at `n μ / 2` and the total magnetization is `M = M_A + M_B`. The field acting on
sublattice `A` is `H − γ M_B` and on `B` is `H − γ M_A`, with antiferromagnetic molecular-field
constant `γ > 0` (written `λ` in textbooks). There is no intra-sublattice coupling
(`λ_AA = λ_BB = 0`). Collinear equations (field along the ordering axis):

`M_A = (n μ / 2) tanh(μ (H − γ M_B) / (k_B T))`,  `M_B = (n μ / 2) tanh(μ (H − γ M_A) / (k_B T))`.

With the Curie constant `C = n μ² / k_B` (MR-04's `curieConstant`) the Néel temperature is
`T_N = γ C / 2 = γ n μ² / (2 k_B)`.

* **Néel temperature**: at `H = 0` a staggered solution `M_A = −M_B = m ≠ 0` exists iff `T < T_N`.
* **Sublattice equality above `T_N`**: for `T > T_N` every solution has `M_A = M_B`.
* **Curie–Weiss law**: for `T > T_N` every pair of magnetization curves vanishes at `H = 0` and
  `χ = d(M_A + M_B)/dH |_{H=0} = C / (T + T_N)`, i.e. `C / (T + θ)` with `θ = T_N`
  (equivalently a Curie–Weiss temperature `−T_N` in the convention `C / (T − θ_CW)`).
* **Perpendicular susceptibility**: for the planar (vector) model, where each sublattice responds
  along its local field `h` with magnitude `(n μ / 2) tanh(μ |h| / (k_B T))`, and an applied field
  `(0, H)` perpendicular to the staggered axis `x`, every canted solution
  `M_A = (s, p)`, `M_B = (−s, p)` with `s ≠ 0` has total perpendicular moment `2 p = H / γ`.
  Below `T_N` such solutions exist for all `|H| < 2 γ m₀` (with `m₀` the zero-field staggered
  magnitude; the sublattice magnitude stays `m₀`), and any local family of them has
  `χ_⊥ = 1 / γ`, independent of `T`. Note `1 / γ = C / (2 T_N)`, the value of the Curie–Weiss
  susceptibility at `T_N`.

**Setting.** Real numbers in one consistent unit system (`μ₀` absorbed into `γ`). `n, μ, k_B, T > 0`,
`γ > 0` and the comparison of `T` with `T_N` are explicit hypotheses. "Magnetization curves" are
functions `M_A, M_B : ℝ → ℝ` solving the equations at every field. In the planar model the vector
`(h_x, h_y)` has length `√(h_x² + h_y²)` and the response at `h = 0` is `0`.

**Not covered.** Intra-sublattice coupling (general `θ / T_N ≠ 1`); spins `S > ½`; the parallel
susceptibility below `T_N`; which solution is thermodynamically stable (free-energy comparison,
spin flop, the saturation field `2 γ m₀`); the critical behaviour near `T_N`; anisotropy; the
microscopic origin of `γ` (superexchange). Catalogue id MR-30.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real Filter Topology

/-- Néel temperature `T_N = γ C / 2` of the two-sublattice model. -/
noncomputable def neelTemperature (n μ kB γ : ℝ) : ℝ := γ * curieConstant n μ kB / 2

/-- Collinear Néel equations: `M_A = (n μ / 2) tanh(μ (H − γ M_B) / (k_B T))` and
`M_B = (n μ / 2) tanh(μ (H − γ M_A) / (k_B T))`. -/
def NeelSelfConsistent (n μ kB γ T H MA MB : ℝ) : Prop :=
  MA = n * μ / 2 * tanh (μ * (H - γ * MB) / (kB * T)) ∧
    MB = n * μ / 2 * tanh (μ * (H - γ * MA) / (kB * T))

/-- Planar spin-½ sublattice response to the local field `(hx, hy)`: magnitude
`(n μ / 2) tanh(μ |h| / (k_B T))` along `h / |h|` (and `0` at `h = 0`). -/
noncomputable def sublatticeResponse (n μ kB T hx hy : ℝ) : ℝ × ℝ :=
  (n * μ / 2 * tanh (μ * Real.sqrt (hx ^ 2 + hy ^ 2) / (kB * T)) / Real.sqrt (hx ^ 2 + hy ^ 2) * hx,
    n * μ / 2 * tanh (μ * Real.sqrt (hx ^ 2 + hy ^ 2) / (kB * T)) / Real.sqrt (hx ^ 2 + hy ^ 2) * hy)

/-- Planar Néel equations in the applied field `(Hx, Hy)`:
`M_A = response(H − γ M_B)`, `M_B = response(H − γ M_A)`. -/
def NeelPlanarSelfConsistent (n μ kB γ T Hx Hy MAx MAy MBx MBy : ℝ) : Prop :=
  (MAx, MAy) = sublatticeResponse n μ kB T (Hx - γ * MBx) (Hy - γ * MBy) ∧
    (MBx, MBy) = sublatticeResponse n μ kB T (Hx - γ * MAx) (Hy - γ * MAy)

/-- **Néel temperature.** In zero field a staggered solution `M_A = −M_B = m ≠ 0` exists iff
`T < T_N = γ C / 2`. -/
theorem neel_staggered_iff {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) :
    (∃ m, m ≠ 0 ∧ NeelSelfConsistent n μ kB γ T 0 m (-m)) ↔ T < neelTemperature n μ kB γ := by
  sorry

/-- **Sublattice equality above `T_N`.** For `T > T_N` every solution of the collinear Néel
equations has `M_A = M_B`. -/
theorem neel_sublattices_eq {n μ kB γ T H MA MB : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) (hTN : neelTemperature n μ kB γ < T)
    (hM : NeelSelfConsistent n μ kB γ T H MA MB) : MA = MB := by
  sorry

/-- **Paramagnetic curves exist.** At every `T > 0` there is a uniform magnetization curve
`M_A = M_B = M(H)` solving the collinear Néel equations at every field. -/
theorem neel_exists_uniform_curve {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) :
    ∃ M : ℝ → ℝ, ∀ H, NeelSelfConsistent n μ kB γ T H (M H) (M H) := by
  sorry

/-- **Curie–Weiss law above `T_N`.** For `T > T_N`, any magnetization curves `M_A, M_B` coincide,
vanish in zero field, and the total susceptibility is
`d(M_A + M_B)/dH |_{H=0} = C / (T + T_N)`. -/
theorem neel_curieWeiss_susceptibility {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hkB : 0 < kB) (hγ : 0 < γ) (hT : 0 < T) (hTN : neelTemperature n μ kB γ < T)
    {MA MB : ℝ → ℝ} (hM : ∀ H, NeelSelfConsistent n μ kB γ T H (MA H) (MB H)) :
    MA = MB ∧ MA 0 + MB 0 = 0 ∧
      HasDerivAt (fun H => MA H + MB H)
        (curieConstant n μ kB / (T + neelTemperature n μ kB γ)) 0 := by
  sorry

/-- **Canted moment.** In the perpendicular field `(0, H)`, every canted solution
`M_A = (s, p)`, `M_B = (−s, p)` with `s ≠ 0` has total perpendicular moment `p + p = H / γ`. -/
theorem neel_perp_canted {n μ kB γ T H s p : ℝ} (hγ : γ ≠ 0) (hs : s ≠ 0)
    (hM : NeelPlanarSelfConsistent n μ kB γ T 0 H s p (-s) p) : p + p = H / γ := by
  sorry

/-- **Canted solutions below `T_N`.** For `T < T_N` there is a zero-field staggered magnitude
`m₀ > 0` (`m₀ = (n μ / 2) tanh(μ γ m₀ / (k_B T))`), and for every perpendicular field with
`|H| < 2 γ m₀` the canted state `M_A = (s, H / (2γ))`, `M_B = (−s, H / (2γ))` with `s ≠ 0` and
sublattice magnitude `m₀` solves the planar Néel equations. -/
theorem neel_perp_exists {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) (hTN : T < neelTemperature n μ kB γ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ = n * μ / 2 * tanh (μ * γ * m₀ / (kB * T)) ∧
      ∀ H : ℝ, |H| < 2 * γ * m₀ →
        ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 + (H / (2 * γ)) ^ 2 = m₀ ^ 2 ∧
          NeelPlanarSelfConsistent n μ kB γ T 0 H s (H / (2 * γ)) (-s) (H / (2 * γ)) := by
  sorry

/-- **Perpendicular susceptibility.** Any family of canted solutions near `H = 0` has
`χ_⊥ = d(M_A + M_B)_y/dH |_{H=0} = 1 / γ`, independent of temperature. -/
theorem neel_perp_susceptibility {n μ kB γ T : ℝ} (hγ : 0 < γ) {s p : ℝ → ℝ}
    (hloc : ∀ᶠ H in 𝓝 (0 : ℝ),
      s H ≠ 0 ∧ NeelPlanarSelfConsistent n μ kB γ T 0 H (s H) (p H) (-s H) (p H)) :
    HasDerivAt (fun H => p H + p H) (1 / γ) 0 := by
  sorry

end Coelestis.MaterialsResponse
