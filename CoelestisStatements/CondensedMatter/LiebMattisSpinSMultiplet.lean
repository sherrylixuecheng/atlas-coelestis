import CoelestisStatements.CondensedMatter.LiebMattisSpinSLevels
import CoelestisStatements.CondensedMatter.LiebMattisSpinSFlip

/-!
# CD-22 · The Lieb–Mattis ground multiplet for arbitrary site spins

Theory: Lieb and Mattis (1962). For a connected bipartite antiferromagnetic Heisenberg model
with site spins `S_x ≥ 1/2`, the ground level of the full Hamiltonian is exactly one multiplet
of total spin `|S_A - S_B|`: it is `(2|S_A - S_B| + 1)`-fold degenerate, and every ground
vector, of any magnetization, has total spin `|S_A - S_B|`.

Setting and assumptions (explicit hypotheses), as in `LiebMattisSpinSOrdering`: `G` a finite
connected simple graph (`hG`), bipartite with respect to `A` (`hAB`), antiferromagnetic
exchange `0 < J x y` on edges (`hJ`), site dimensions `d x ≥ 2`. `N = Σ (d x - 1) = 2 Σ S_x`,
`n* = min(2 S_A, 2 S_B)`, `E_n = lmGround G A J n` the sector ground energies and
`C = lmCasimir d` the ladder Casimir, equal to `(Σ_x S_x)²` (`lm_casimir_eq_bond_sum`).

Proved:
* `lm_casimir_commute_minus`: `C` commutes with the total lowering operator;
* `lm_spin_s_multiplet_energy`: `E_n = E_{n*}` for `n* ≤ n ≤ N - n*`;
* `lm_spin_s_full_ground`: every eigenvalue of the full Hamiltonian is at least `E_{n*}`;
* `lm_spin_s_ground_spin`: every eigenvector of the full Hamiltonian with energy `E_{n*}` has
  `C v = M(M+1) v`, `M = Σ S_x - n*`;
* `lm_spin_s_ground_degeneracy`: the eigenspace of the full Hamiltonian at `E_{n*}` has
  dimension `N - 2n* + 1`;
* `lm_spin_s_ground_spin_value`: `Σ S_x - n* = |S_A - S_B|`, so `N - 2n* + 1 = 2|S_A - S_B| + 1`.

Proof sketch: the ground vector `ψ` of the sector `n*` has total spin `M`
(`lm_spin_s_ground_casimir`). Its lowerings `(S⁻)^j ψ`, `j ≤ 2M`, keep the energy and the
Casimir, and do not vanish because `S⁺S⁻ = C - (S^z)² + S^z` has eigenvalue
`M(M+1) - m(m-1) > 0` for `-M < m ≤ M`. So `E_n ≤ E_{n*}` in the sectors `n* ≤ n ≤ N - n*`, and
the reverse holds by `lm_spin_s_global_ground`. Each such sector ground level is simple
(`lm_marshall_spin_s`), so its eigenvectors are multiples of `(S⁻)^(n-n*) ψ`. A full ground
vector splits into sector components (`H` commutes with the diagonal `S^z`); components
outside these sectors vanish by `lm_spin_s_global_ground_two_sided`. Hence the ground
eigenspace is spanned by the `2M + 1` lowered vectors, which lie in distinct sectors and are
linearly independent.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), and the link between the `d x = 2`
case of this model and the spin-one-half occupation-basis model of CD-68 (the two are separate
models; no equivalence is proved).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- **The ladder Casimir commutes with the total lowering operator.** -/
theorem lm_casimir_commute_minus :
    lmCasimir d * lmTotMinus d = lmTotMinus d * lmCasimir d := by
  sorry

/-- **Ground energies of the ground multiplet sectors.** Under the Lieb–Mattis hypotheses, every
sector with `n* ≤ n ≤ N - n*` (that is `|S^z| ≤ |S_A - S_B|`) has the ground energy of the
sector `n*`. -/
theorem lm_spin_s_multiplet_energy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGround (d := d) G A J n = lmGround (d := d) G A J ns := by
  sorry

/-- **Every ground vector has total spin `|S_A - S_B|`.** Under the Lieb–Mattis hypotheses,
every eigenvector of the full Hamiltonian with the energy `E_{n*}`, with no restriction on its
magnetization, has Casimir eigenvalue `M(M+1)` with `M = Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_spin_s_ground_spin (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v := by
  sorry

/-- **Lieb–Mattis ground level of the full Hamiltonian.** Every eigenvalue of the full
spin-S Hamiltonian is at least `E_{n*}`. -/
theorem lm_spin_s_full_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → lmHeisenberg (d := d) G A J *ᵥ v = a • v →
      lmGround (d := d) G A J ns ≤ a := by
  sorry

/-- **Degeneracy of the Lieb–Mattis ground level.** Under the Lieb–Mattis hypotheses the
eigenspace of the full Hamiltonian at the ground energy `E_{n*}` has dimension
`N - 2n* + 1 = 2|S_A - S_B| + 1`: it is exactly one spin-`|S_A - S_B|` multiplet. -/
theorem lm_spin_s_ground_degeneracy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (lmHeisenberg (d := d) G A J))
      (lmGround (d := d) G A J ns)) = ∑ x, (d x - 1) - 2 * ns + 1 := by
  sorry

/-- **The ground spin is `|S_A - S_B|`.** With `S_A = Σ_{x ∈ A} S_x` and `S_B = Σ_{x ∉ A} S_x`,
`Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_spin_s_ground_spin_value (A : Finset V) (hd : ∀ x, 1 ≤ d x) :
    lmSpinMax d - ((min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) : ℕ) : ℝ) =
      |∑ x ∈ A, (((d x : ℝ) - 1) / 2) - ∑ x ∈ Aᶜ, (((d x : ℝ) - 1) / 2)| := by
  sorry

end

end Coelestis.CondensedMatter
