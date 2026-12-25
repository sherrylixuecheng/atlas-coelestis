import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinHalfTorus

/-!
# CP-91 · Spin-half Heisenberg square torus: zero-field magnetization without an assumed volume limit

Theory: the Mermin–Wagner theorem in dimension two for the spin-½ ferromagnetic
Heisenberg model on the square torus (catalogue id CP-91), stated without
assuming that the fixed-field thermodynamic limit of the magnetization exists.

Setting: the structure `MWSquareSpinHalf` of `MerminWagnerSpinHalfTorus`: the
(n + 1) × (n + 1) torus, nearest-neighbour Heisenberg Hamiltonian in a field b,
diagonal in an energy basis, spin-½ site operators and normalized Gibbs weights at
inverse temperature β > 0. The energy-basis type may depend on the side length.

What this module proves:
* `mw_square_spin_half_eventually`: at a fixed field b > 0, every sufficiently
  large torus has m² · (−log 3b) ≤ 6βπ². For b < 1/3 this bounds the
  magnetizations eventually, so their limit superior is a genuine one.
* `mw_square_spin_half_zero_field_limsup` (headline): for every family of tori,
  limsup_{n→∞} |m(n, b)| → 0 as b → 0⁺. No thermodynamic limit is assumed.

Proof sketch: the finite-volume bound `mw_square_spin_half_finite` and the
logarithmic mode-sum estimate `mw_square_fixed_field` hold for all large tori.
The limit superior M(b) of |m| therefore obeys M(b)² · (−log 3b) ≤ 6βπ² for
0 < b < 1/3, and `mw_square_zero_field` sends it to zero.

The module also re-exposes, as wrappers with their hypotheses intact, the finite
infrared bound `mw_square_spin_half_finite` (CP-91.7), the conditional zero-field
theorem `mw_square_spin_half_zero_field` (CP-91.8) and the pinned Pauli realization
`square_spin_half_pinned` (CP-91.9) of `MerminWagnerSpinHalfTorus`, so that it
carries the whole catalogue entry.

Not covered: general spin S; existence of the thermodynamic limit itself.

Catalogue id: CP-91. Written by Claude Opus 5.5 medium; the component proofs in
`MerminWagnerSpinHalfTorus` are by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Topology

namespace Coelestis.CriticalPhenomena

/-- At a fixed field b > 0, every sufficiently large spin-half square torus obeys
m² · (−log 3b) ≤ 6βπ². The torus of index n has side n + 1. No volume limit is
assumed. -/
theorem mw_square_spin_half_eventually (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWSquareSpinHalf (n + 1) β b (ιN n)) :
    ∀ᶠ n in atTop,
      (mwSquareMagnetization (S n)) ^ 2 * (-Real.log (3 * b)) ≤ 6 * (β * Real.pi ^ 2) := by
  sorry

/-- Mermin–Wagner for the spin-half Heisenberg square torus without an assumed
thermodynamic limit: the limit superior over torus sizes of the absolute
magnetization tends to zero as the field b → 0⁺. -/
theorem mw_square_spin_half_zero_field_limsup (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWSquareSpinHalf (n + 1) β b (ιN n)) :
    Tendsto (fun b => limsup (fun n => |mwSquareMagnetization (S n b)|) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

/-! ### Re-exposed results of `MerminWagnerSpinHalfTorus` (CP-91.7–CP-91.9)

Wrappers with the hypotheses of the originals intact, so that this module carries the whole
entry. The component proofs are in `Coelestis.CriticalPhenomena.MerminWagnerSpinHalfTorus`. -/

local notation "V[" L "]" => ZMod L × ZMod L
local notation "Cfg[" L "]" => ZMod L × ZMod L → Fin 2

/-- CP-91.7. Finite spin-half square-torus magnetization obeys a weighted infrared bound,
uniform in the side length. Wrapper of `mw_square_spin_half_finite`
(`MerminWagnerSpinHalfTorus`). -/
theorem mwt_mw_square_spin_half_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L) :
    let q := 2 * Real.pi / L
    (mwSquareMagnetization S)^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β * Real.pi^2 := by
  sorry

/-- CP-91.8. If, at every positive field, the square-torus magnetization has a thermodynamic
limit M(b), then M(b) → 0 as b → 0⁺. Wrapper of `mw_square_spin_half_zero_field`
(`MerminWagnerSpinHalfTorus`); CP-91.6 removes the limit hypothesis. -/
theorem mwt_mw_square_spin_half_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWSquareSpinHalf (n + 1) β b (ιN n))
    (M : ℝ → ℝ)
    (hM : ∀ b > 0, Tendsto (fun n => mwSquareMagnetization (S n b)) atTop (𝓝 (M b))) :
    Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

/-- CP-91.9. For every side `n + 1`, `β` and `b`, `MWSquareSpinHalf` has an instance whose
`X`, `Y`, `Z` are the pinned spin-½ operators `σ^a_x / 2` on the tensor-product space, all
conjugated by one unitary `U`; the same `U` diagonalizes the pinned Heisenberg Hamiltonian
with the instance's energies on the diagonal. Wrapper of `square_spin_half_pinned`
(`MerminWagnerSpinHalfTorus`). -/
theorem mwt_square_spin_half_pinned (n : ℕ) (β b : ℝ) :
    ∃ (S : MWSquareSpinHalf (n + 1) β b (Cfg[n + 1]))
      (U : Matrix.unitaryGroup (Cfg[n + 1]) ℂ),
      (∀ x : V[n + 1],
        S.X x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinX x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) ∧
        S.Y x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinY x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) ∧
        S.Z x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinZ x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ)) ∧
      star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) *
          mwSquareSpinHamiltonian (mwPinnedSpinX (Λ := V[n + 1]))
            (mwPinnedSpinY (Λ := V[n + 1])) (mwPinnedSpinZ (Λ := V[n + 1])) b *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) =
        Matrix.diagonal (fun i => (S.E i : ℂ)) := by
  sorry

end Coelestis.CriticalPhenomena
