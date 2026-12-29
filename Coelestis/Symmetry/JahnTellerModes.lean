import Coelestis.Symmetry.JahnTeller

/-!
# SY-10 · Zero symmetry average from an invariant vibronic coupling

The finite-block Jahn–Teller theorem `jahn_teller_block_instability` (SY-10.2) takes the
vanishing of the symmetry average of the coupling matrix as a hypothesis `hSymm`. This module
derives it from two more basic symmetry conditions on a multiplet of distortion coordinates.

Setting. A finite group `G` acts on the electronic block by unitary matrices `U g` and on the
real distortion coordinates `q : ι → ℝ` of one vibrational multiplet by a matrix representation
`D : G →* Matrix ι ι ℝ`. The linear vibronic coupling is `q ↦ ∑ α, q α • V α` with Hermitian
coefficient matrices `V α`.

* `hInvariant`: the linear vibronic Hamiltonian is symmetric, `U g · V(q) · U g† = V(D g q)`.
* `hNoFixed`: the multiplet has no totally symmetric component, i.e. `D` has no nonzero fixed
  vector (it holds for every nontrivial irreducible mode).

Then the group sum `∑ g, D g q` is a fixed vector, hence zero, and by linearity
`∑ g, U g · V(q) · U g† = 0` for every distortion direction `q`. Combined with SY-10.2 this
gives the Jahn–Teller splitting and local instability along every coordinate `α` whose coupling
matrix `V α` is nonzero.

Retained inputs. A nonzero coupling (`hActive`, here `∃ α, V α ≠ 0`) is not a symmetry
consequence: symmetry only allows a nonzero coupling, and the coupling constant may vanish
accidentally (see the counterexample in the test file). Whether a non-totally-symmetric mode
coupling to a given degenerate level exists in a nonlinear molecule (Jahn–Teller 1937; Blount
1971) is not proved here. The elastic energy is the isotropic `k t²` along a unit coordinate.

Catalogue: SY-10 (proposed SY-10.3–SY-10.4).
-/
namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- A real matrix representation of a finite group with no nonzero fixed vector has zero
group sum on every vector. -/
theorem sum_mulVec_eq_zero_of_no_fixed {G ι : Type*} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι] (D : G →* Matrix ι ι ℝ)
    (hNoFixed : ∀ x : ι → ℝ, (∀ g, D g *ᵥ x = x) → x = 0) (q : ι → ℝ) :
    ∑ g, D g *ᵥ q = 0 := by
  apply hNoFixed
  intro h
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_mulVec, ← map_mul]
  exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ (fun _ => rfl)

/-- **SY-10.3 (proposed).** For a symmetric linear vibronic coupling of a mode multiplet without a
totally symmetric component, the symmetry average of the coupling along every distortion
direction vanishes. -/
theorem jahn_teller_symmetry_average_eq_zero {n G ι : Type*} [Fintype n] [DecidableEq n]
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (U : G → Matrix.unitaryGroup n ℂ) (D : G →* Matrix ι ι ℝ) (V : ι → Matrix n n ℂ)
    (hInvariant : ∀ g (q : ι → ℝ),
      (U g : Matrix n n ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) * star (U g : Matrix n n ℂ) =
        ∑ α, (((D g *ᵥ q) α : ℝ) : ℂ) • V α)
    (hNoFixed : ∀ x : ι → ℝ, (∀ g, D g *ᵥ x = x) → x = 0) (q : ι → ℝ) :
    ∑ g, (U g : Matrix n n ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) * star (U g : Matrix n n ℂ) = 0 := by
  simp only [hInvariant]
  rw [Finset.sum_comm]
  have hZero := sum_mulVec_eq_zero_of_no_fixed D hNoFixed q
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [← Finset.sum_smul]
  have hα : ∑ g, (((D g *ᵥ q) α : ℝ) : ℂ) = 0 := by
    have := congrFun hZero α
    rw [Finset.sum_apply] at this
    exact_mod_cast this
  rw [hα, zero_smul]

/-- **SY-10.4 (proposed).** Jahn–Teller instability of a degenerate block coupled to a mode
multiplet without a totally symmetric component: along every coordinate with a nonzero coupling
matrix the block splits into branches on both sides of the original energy for all sufficiently
small positive displacements. The zero symmetry average of SY-10.2 is derived, not assumed. -/
theorem jahn_teller_mode_instability {n G ι : Type*} [Fintype n] [DecidableEq n]
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] (hDegenerate : 2 ≤ Fintype.card n)
    (U : G → Matrix.unitaryGroup n ℂ) (D : G →* Matrix ι ι ℝ) (V : ι → Matrix n n ℂ)
    (hHerm : ∀ α, (V α).IsHermitian)
    (hInvariant : ∀ g (q : ι → ℝ),
      (U g : Matrix n n ℂ) * (∑ α, ((q α : ℝ) : ℂ) • V α) * star (U g : Matrix n n ℂ) =
        ∑ α, (((D g *ᵥ q) α : ℝ) : ℂ) • V α)
    (hNoFixed : ∀ x : ι → ℝ, (∀ g, D g *ᵥ x = x) → x = 0)
    (α : ι) (hActive : V α ≠ 0) (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : n → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V α) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V α) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  have hSingle : (∑ β, (((Pi.single α (1 : ℝ) : ι → ℝ) β : ℝ) : ℂ) • V β) = V α := by
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ])
      (fun h => absurd (Finset.mem_univ α) h)]
    simp
  have hSymm := jahn_teller_symmetry_average_eq_zero U D V hInvariant hNoFixed
    (Pi.single α 1)
  rw [hSingle] at hSymm
  have : Nonempty G := ⟨1⟩
  exact jahn_teller_block_instability hDegenerate (V α) (hHerm α) hActive U hSymm E₀ k hElastic

end Coelestis.Symmetry
