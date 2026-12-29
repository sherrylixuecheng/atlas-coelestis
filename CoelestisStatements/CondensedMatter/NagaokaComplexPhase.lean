import CoelestisStatements.CondensedMatter.NagaokaOneHole

/-!
# CD-11 · Nagaoka's theorem for one hole at U = ∞: uniqueness up to a complex phase

Theory: in the Tasaki form of Nagaoka's theorem (CD-55), the ground state of the U = ∞
one-hole Hubbard Hamiltonian in a connected fixed-population sector is unique. CD-55.2 states
this among real amplitudes in the hole gauge, i.e. up to a real factor. Quantum states are
complex vectors; this module extends the result to every complex amplitude on the sector: the
minimal energy is still `−k‖ψ‖²` and it is attained exactly by complex multiples of the Perron
lift, so the ground state is unique up to a complex factor (a phase after normalization).

Setting: as in `NagaokaOneHole`: sites `Fin sites`, spin orbitals `Fin modes` labelled by
`e : Fin modes ≃ Fin sites × Bool`, site-major order `horder`, finite CAR matrices, hopping
`T` symmetric, nonnegative, zero on the diagonal, the projected Hamiltonian
`nagaokaHamiltonian e T`. A complex amplitude `w` on the sector with `r` spins `true` gives
the CAR vector `nagaokaStateC e w` with basis phase `(-1)^hole`; for real `w` it is
`nagaokaState e w`.

Assumptions (explicit hypotheses, the same as CD-55.2): `horder`; `T` symmetric,
nonnegative, zero diagonal; the site graph and the fixed-population configuration graph are
connected; the sector is nonempty.

Results:
* `nagaoka_stateC_energy`: the CAR energy of `nagaokaStateC e w` is
  `−∑ₓ∑ᵧ W(x,y) wₓ conj(w_y)`.
* `nagaoka_stateC_norm_sq`: the CAR norm is `∑ₓ |wₓ|²`.
* `nagaoka_one_hole_ground_state_complex` (headline): there are `k` and a positive Perron
  vector `p` of `T` such that for every complex amplitude the energy is real, at least
  `−k‖ψ‖²`, and equal to it exactly when `w` is a complex multiple of the lift of `p`.

Proof sketch: expand the energy as in `nagaoka_state_energy` with complex amplitudes. By the symmetry of the
configuration weight its imaginary part cancels and its real part is the sum of the real
energies of `Re w` and `Im w`, as is the norm. Apply CD-55.2 to both real parts with the same
`k` and `p`; equality forces both to be real multiples of the lift of `p`.

Not covered: identification of the fiber spin operator with the CAR total-spin operator,
vectors outside the one-hole fixed-population subspace, connectivity for specific lattices
other than complete graphs, two or more holes.

Catalogue: CD-103 (CD-103.1; the norm and energy identities are unnumbered helpers),
crosslisted under CD-11. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open scoped BigOperators Matrix ComplexConjugate

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- The CAR vector of a complex sector amplitude, with phase `(-1)^hole`. -/
noncomputable def nagaokaStateC (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (w : OneHoleDownSector (ι := Fin sites) r → ℂ) : Finset (Fin modes) → ℂ := by
  classical
  exact fun s => ∑ x, if oneHoleOccupation e ⟨x.1, x.2.val⟩ = s then
    (-1 : ℂ) ^ (x.1 : ℕ) * w x else 0

/-- For a real amplitude the complex state is the real state of CD-55. -/
theorem nagaokaStateC_ofReal (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    nagaokaStateC e (fun x => (v x : ℂ)) = nagaokaState e v := by
  sorry

/-- **Energy of a complex sector state.** -/
theorem nagaoka_stateC_energy (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) {r : ℕ} (w : OneHoleDownSector (ι := Fin sites) r → ℂ) :
    star (nagaokaStateC e w) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaStateC e w) =
      -∑ x, ∑ y, (oneHoleSectorWeight T x y : ℂ) * w x * conj (w y) := by
  sorry

/-- **Norm of a complex sector state.** -/
theorem nagaoka_stateC_norm_sq (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (w : OneHoleDownSector (ι := Fin sites) r → ℂ) :
    ∑ s, ‖nagaokaStateC e w s‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
  sorry

/-- **Nagaoka's theorem, one hole at U = ∞, complex amplitudes.** In a connected
fixed-population sector, the ground state of the projected Hubbard hopping among all complex
amplitudes has energy `−k‖ψ‖²` and is unique up to a complex factor. -/
theorem nagaoka_one_hole_ground_state_complex (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hsym : ∀ i j, T i j = T j i) (hnonneg : ∀ i j, 0 ≤ T i j) (hdiag : ∀ i, T i i = 0)
    [Nonempty (Fin sites)] (N r : ℕ) [Nonempty (OneHoleDownSector (ι := Fin sites) r)]
    (enum : ∀ i : Fin sites, Fin N ≃ {j : Fin sites // j ≠ i})
    (hsite : ∀ i j, Relation.ReflTransGen (fun a b => 0 < T a b) i j)
    (hconn : ∀ x y : OneHoleDownSector (ι := Fin sites) r,
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := Fin sites) r =>
          0 < T a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y) :
    ∃ (k : ℝ) (p : Fin sites → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, T i j * p j = k * p i) ∧
      ∀ w : OneHoleDownSector (ι := Fin sites) r → ℂ,
        let ψ := nagaokaStateC e w
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian e T *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℂ, ∀ x, w x = c * (p x.1 : ℂ)) := by
  sorry

end Coelestis.CondensedMatter
