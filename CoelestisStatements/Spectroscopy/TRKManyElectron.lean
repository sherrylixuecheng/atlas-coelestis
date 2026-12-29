import CoelestisStatements.Spectroscopy.TRKLocalPotential

/-!
# SP-06 · Many-electron Thomas–Reiche–Kuhn sum rule and a nonlocal-potential counterexample (statement)

**Theory.** For `N` electrons of mass `m` with `H = Σ_k p_k²/2m + U + W`, where `U` is a local
one-body potential `Σ_k u(x_k)` and `W` a two-body interaction depending only on positions, the total
dipole `D = Σ_k x_k` satisfies `[D,[H,D]] = N ħ²/m`, and the oscillator strengths of `D` from a
reference state sum to `N` (Thomas–Reiche–Kuhn). Only kinetic terms contribute, and each
particle's kinetic energy contributes `ħ²/m` through `[x_k, p_j] = iħ δ_kj`.

**Setting.** As in `CoelestisStatements/Spectroscopy/TRKSumRule.lean` and `TRKLocalPotential.lean`:
a finite orthonormal eigenbasis `ι` of `H = diagonal e`, a reference level `g`, Mathlib's ring
bracket `⁅a, b⁆ = ab − ba`, and the oscillator strength `oscillatorStrength m ħ e D g n` of the
observable `D = Σ_k X k`. In addition:
* the particles are indexed by a finite type `κ`, `N = Fintype.card κ`;
* `X k`, `P k : Matrix ι ι ℂ` are Hermitian (one Cartesian coordinate and momentum of particle `k`);
* `U * X k = X k * U` and `W * X k = X k * W` for every `k`: both potentials commute with every
  position. This is the finite-basis encoding of a local one-body potential and of a two-body
  interaction that is a function of the positions. Only this commutation is used, so `U` and `W`
  enter in the same way; they are kept separate to mirror `H = T + V_ext + V_ee`;
* `H = Σ_k P_k²/(2m) + U + W`, with `m ≠ 0`;
* the canonical commutators `[X k, P j] = iħ δ_kj` hold on the vectors `|g⟩` and `X l |g⟩` for all
  `k, j, l`. They cannot hold on the whole space (SP-06.3). Commutation of different positions is
  not assumed.

**Results.**
* `doubleCommutator_kinetic_apply_self` (helper): for one coordinate `X` and one momentum `P`,
  `⟨g|[X,[P²,X]]|g⟩ = 2ħ²` under the two-vector commutator condition.
* `doubleCommutator_dipole_apply_self`: `⟨g|[D,[H,D]]|g⟩ = N ħ²/m`. It is derived by applying the
  helper to `D` and each `P j`, after the commutators `[D, P j] = Σ_k [X k, P j]` reduce to `iħ`.
* `trk_sum_rule_many_electron`: `Σ_{n≠g} f_n(D) = N`, through SP-06.6's
  `sum_oscillatorStrength_eq`.
* `trk_sum_rule_fails_nonlocal`: with a nonlocal potential, all other hypotheses of the one-particle
  rule (`N = 1`) can hold while the sum is `2`. Three oscillator levels, `m = 1`, `ħ = 2`; the
  potential is the local `X²/2` plus the separable term `2|1⟩⟨1|`, which does not commute with `X`.

**Not covered.** The L² or continuum version, the three-dimensional vector form (it is the sum
over one Cartesian component), antisymmetry of the many-electron states (not used), and a
derivation of the two-vector commutator conditions from a truncation scheme.

Catalogue id SP-06.
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kinetic double commutator at the reference state (one coordinate).** For Hermitian `X`, `P`
with `[X, P] = iħ` on `|g⟩` and on `X|g⟩`, `⟨g|[X,[P²,X]]|g⟩ = 2ħ²`. No Hamiltonian is involved. -/
theorem doubleCommutator_kinetic_apply_self (ħ : ℝ) (X P : Matrix ι ι ℂ) (hX : X.IsHermitian)
    (hP : P.IsHermitian) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ⁅X, ⁅P * P, X⁆⁆ g g = ((2 * ħ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **Many-electron double commutator of the total dipole.** For `N = card κ` particles with
Hermitian coordinates `X k` and momenta `P k`, potentials `U` (local one-body) and `W` (two-body,
position-dependent) commuting with every `X k`, `H = diagonal e = Σ_k P_k²/(2m) + U + W` and the
canonical commutators `[X k, P j] = iħ δ_kj` on `|g⟩` and on every `X l |g⟩`, the total dipole
`D = Σ_k X k` satisfies `⟨g|[D,[H,D]]|g⟩ = N ħ²/m`. -/
theorem doubleCommutator_dipole_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m ħ : ℝ) (hm : m ≠ 0) (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ) (U W : Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (P k * P k) + U + W) (g : ι)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g) :
    ⁅∑ k, X k, ⁅diagonal (fun n => (e n : ℂ)), ∑ k, X k⁆⁆ g g =
      ((Fintype.card κ * (ħ ^ 2 / m) : ℝ) : ℂ) := by
  sorry

/-- **Many-electron Thomas–Reiche–Kuhn sum rule (finite basis).** Under the hypotheses of
`doubleCommutator_dipole_apply_self` and `ħ ≠ 0`, the oscillator strengths of the total dipole
`D = Σ_k X k` from the reference level `g` sum to the number of particles:
`Σ_{n≠g} f_n(D) = N`. -/
theorem trk_sum_rule_many_electron {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ)
    (U W : Matrix ι ι ℂ) (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (P k * P k) + U + W) (g : ι)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e (∑ k, X k) g n = Fintype.card κ := by
  sorry

/-- **The TRK sum rule fails for a nonlocal potential.** On three levels, with `m = 1`, `ħ = 2`,
there are Hermitian `X`, `P`, `V` with `H = diagonal e = P²/(2m) + V`, a non-degenerate ground
state `0`, and the canonical commutator `[X, P] = iħ` on `|0⟩` and `X|0⟩`, every hypothesis of
`trk_sum_rule_of_local` except locality `V X = X V`, for which `Σ_{n≠0} f_n = 2 ≠ 1 = N`. -/
theorem trk_sum_rule_fails_nonlocal :
    ∃ (e : Fin 3 → ℝ) (X P V : Matrix (Fin 3) (Fin 3) ℂ), X.IsHermitian ∧ P.IsHermitian ∧
      V.IsHermitian ∧ V * X ≠ X * V ∧
      diagonal (fun n => (e n : ℂ)) = ((1 / (2 * 1) : ℝ) : ℂ) • (P * P) + V ∧
      IsSimpleGround e 0 ∧
      (∀ i, ⁅X, P⁆ i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0) ∧
      (∀ i, (⁅X, P⁆ * X) i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * X i 0) ∧
      ∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 2 e X 0 n = 2 := by
  sorry

end Coelestis.Spectroscopy
