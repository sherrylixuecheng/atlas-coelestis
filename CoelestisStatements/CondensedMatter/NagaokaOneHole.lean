import CoelestisStatements.CondensedMatter.OneHoleSaturatedSpinSector
import CoelestisStatements.CondensedMatter.OneHoleCARProjection

/-!
# CD-11 · Nagaoka's theorem for one hole at U = ∞ (Tasaki form)

Theory: the Hubbard model with infinite on-site repulsion and exactly one
hole. Its Hamiltonian is the hopping operator projected to states without
double occupancy. With the hopping sign of Tasaki's formulation, the ground
state in each fixed-magnetization sector is unique and has maximal total spin.

Setting: finitely many sites `Fin sites`, spin orbitals `Fin modes`, and a
labelling `e : Fin modes ≃ Fin sites × Bool` (site, spin bit; `true` is the
spin counted by `oneHoleDownCount`). The orbitals are ordered site by site
(`horder`). The fermion operators are the finite CAR matrices of lean_dft
(`cre`, `ann`). The hopping operator is

  `hubbardHopping e T = ∑_{p,q : site p ≠ site q, spin p = spin q} T (site p) (site q) c†_p c_q`,

and `nagaokaHamiltonian e T = P (hubbardHopping e T) P` with `P` the
projection to occupations with one electron on every site but one
(`oneHoleCARProjector`). One-hole configurations `⟨i, σ⟩` (hole at `i`, spin
bits on the other sites) give occupation sets `oneHoleOccupation e ⟨i, σ⟩`.
A real amplitude `v` on the sector with `r` spins `true` gives the CAR vector
`nagaokaState e v`, with basis phase `(-1)^i` at hole `i`.

What this module proves:
* `nagaoka_hamiltonian_entry` (the missing lemma): summing the single-term
  projection `oneHoleCAR_projected_hop_entry` over all hops, the matrix of the
  projected Hubbard hopping between one-hole configurations, in the gauge
  `(-1)^hole`, is minus the configuration hopping matrix
  `oneHoleConfigWeight T` used by the saturation theorem.
* `nagaoka_state_energy`, `nagaoka_state_norm_sq`: the CAR expectation of the
  projected Hamiltonian in `nagaokaState e v` is `−∑ₓ∑ᵧ W(x,y) vₓ vᵧ`, and the
  CAR norm is `∑ₓ vₓ²`.
* `nagaoka_one_hole_ground_state` (headline): assume `T` symmetric,
  nonnegative, zero on the diagonal, the site graph `T > 0` connected, and the
  fixed-population configuration graph connected (Tasaki's connectivity
  condition, kept as a hypothesis). Then there are `k` and a positive site
  vector `p` with `T p = k p` such that for every real amplitude `v` on the
  sector, the CAR energy `E = ⟨ψ, P H P ψ⟩` of `ψ = nagaokaState e v` is real,
  `E ≥ −k ‖ψ‖²`, equality holds exactly when `v` is a real multiple of the lift
  of `p` (so the real ground state of the sector is unique up to a factor),
  and every minimizer has total spin `S(S+1)` with `S = N/2` on each spin
  fiber (`N` occupied sites), i.e. maximal total spin.

Assumptions (explicit hypotheses): `horder` (site-major orbital order);
`T i j = T j i`, `0 ≤ T i j`, `T i i = 0`; connectivity of the site graph and
of the configuration graph in the sector; the sector is nonempty. The sign
convention is Tasaki's `H = +∑ T c†c` with `T ≥ 0` (equivalently `t ≤ 0` in
`−t ∑ c†c`); the one-hole sign reduction needs no bipartiteness.

Proof sketch: expand `P H P` into single hop terms and apply
`oneHoleCAR_projected_hop_entry`; for a pair of configurations, the only hop
that survives moves the electron of the target hole site into the source hole
with its spin, which is `oneHoleSpinHop`. Its coefficient is `−T`. The energy
and norm identities are reindexing of finite sums using injectivity of the
occupation map. The headline is `oneHole_connected_sector_saturated_spin`
rewritten through these identities.

Catalogue: CD-11 (crosslisted CD-48.1). Drafts used: OneHoleCARProjection,
OneHoleSaturatedSpinSector, OneHoleSectorGroundRay and their imports.

Not covered: complex amplitudes (uniqueness is stated among real amplitudes in
the hole gauge, i.e. up to a real factor); identification of the fiber spin
operator `totalSpinSq` with the CAR total-spin operator; vectors outside the
one-hole, fixed-population subspace; the connectivity condition for specific
lattices (only `OneHoleCompleteGraph` proves it, for complete graphs); and the
thermodynamic or many-hole statements.
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- The site of a spin orbital. -/
def nagaokaSite (e : Fin modes ≃ Fin sites × Bool) (m : Fin modes) : Fin sites := (e m).1

/-- The Hubbard hopping operator in Tasaki form:
`∑ T (site p) (site q) c†_p c_q` over distinct sites and equal spins. -/
noncomputable def hubbardHopping (e : Fin modes ≃ Fin sites × Bool)
    (T : Fin sites → Fin sites → ℝ) : FockOp modes := by
  classical
  exact ∑ p, ∑ q, (if (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2 then (T (e p).1 (e q).1 : ℂ)
    else 0) • (cre p * ann q)

/-- The U = ∞ one-hole Hamiltonian: hopping projected to one-hole states. -/
noncomputable def nagaokaHamiltonian (e : Fin modes ≃ Fin sites × Bool)
    (T : Fin sites → Fin sites → ℝ) : FockOp modes :=
  oneHoleCARProjector (nagaokaSite e) * hubbardHopping e T * oneHoleCARProjector (nagaokaSite e)

/-- The occupied spin orbitals of a one-hole configuration. -/
noncomputable def oneHoleOccupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) : Finset (Fin modes) := by
  classical
  exact Finset.univ.filter (fun m => ∃ h : (e m).1 ≠ x.1, x.2 ⟨(e m).1, h⟩ = (e m).2)

/-- The CAR vector of a real sector amplitude, with phase `(-1)^hole`. -/
noncomputable def nagaokaState (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) : Finset (Fin modes) → ℂ := by
  classical
  exact fun s => ∑ x, if oneHoleOccupation e ⟨x.1, x.2.val⟩ = s then
    (-1 : ℂ) ^ (x.1 : ℕ) * (v x : ℂ) else 0

theorem mem_oneHoleOccupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) (m : Fin modes) :
    m ∈ oneHoleOccupation e x ↔ ∃ h : (e m).1 ≠ x.1, x.2 ⟨(e m).1, h⟩ = (e m).2 := by
  sorry

/-- A configuration has no double occupancy and exactly the hole `x.1`. -/
theorem oneHoleOccupation_occupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) :
    OneHoleCAROccupation (nagaokaSite e) x.1 (oneHoleOccupation e x) := by
  sorry

/-- Distinct configurations have distinct occupation sets. -/
theorem oneHoleOccupation_injective (e : Fin modes ≃ Fin sites × Bool) :
    Function.Injective (oneHoleOccupation e) := by
  sorry

/-- Moving the electron at site `j` into the hole with its spin gives the
occupation of the hopped configuration. -/
theorem oneHoleOccupation_hop (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) (j : Fin sites) (hj : j ≠ x.1) :
    insert (e.symm (x.1, x.2 ⟨j, hj⟩))
        ((oneHoleOccupation e x).erase (e.symm (j, x.2 ⟨j, hj⟩))) =
      oneHoleOccupation e ⟨j, oneHoleSpinHop x.1 j x.2⟩ := by
  sorry

/-- **Projected hopping in the hole gauge.** Between one-hole
configurations, the U = ∞ Hubbard Hamiltonian in the gauge `(-1)^hole` is
minus the configuration hopping matrix of the saturation theorem. -/
theorem nagaoka_hamiltonian_entry (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) (x y : (i : Fin sites) × oneHoleSpinConfig i) :
    (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) *
        nagaokaHamiltonian e T (oneHoleOccupation e y) (oneHoleOccupation e x) =
      -(oneHoleConfigWeight T x y : ℂ) := by
  sorry

/-- **Energy of a sector state.** The CAR expectation of the projected
Hamiltonian is minus the configuration quadratic form. -/
theorem nagaoka_state_energy (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) {r : ℕ} (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    star (nagaokaState e v) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaState e v) =
      -((∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y : ℝ) : ℂ) := by
  sorry

/-- **Norm of a sector state.** The CAR norm is the norm of the amplitude. -/
theorem nagaoka_state_norm_sq (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    ∑ s, ‖nagaokaState e v s‖ ^ 2 = ∑ x, v x ^ 2 := by
  sorry

/-- **Nagaoka's theorem, one hole at U = ∞ (Tasaki form).** In a connected
fixed-population sector, the real ground state of the projected Hubbard
hopping is unique up to a factor, has energy `−k‖ψ‖²` with `k` the Perron
eigenvalue of `T`, and has maximal total spin on every spin fiber. -/
theorem nagaoka_one_hole_ground_state (e : Fin modes ≃ Fin sites × Bool)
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
      ∀ v : OneHoleDownSector (ι := Fin sites) r → ℝ,
        let ψ := nagaokaState e v
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian e T *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) ∧
          (E.re = -k * n → ∀ i,
            totalSpinSq (oneHoleFiberAmplitude v i (enum i)) =
              (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • oneHoleFiberAmplitude v i (enum i)) := by
  sorry

end Coelestis.CondensedMatter
