import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# EM-07 · DMFT self-consistency, finite-bath form (statement)

**Theory.** Dynamical mean-field theory (Georges and Kotliar 1992) replaces a lattice model by a
single interacting impurity site coupled to a self-consistently determined bath. Everything is
expressed through one-particle Green's functions of a complex frequency `z`:

* the **hybridization function** of a bath with levels `ε_l` and couplings `V_l`,
  `Δ(z) = Σ_l |V_l|² / (z − ε_l)`;
* the noninteracting impurity (Weiss) Green's function `𝒢₀(z)`, with `𝒢₀(z)⁻¹ = z + μ − Δ(z)`;
* the impurity **self-energy** from the Dyson equation, `Σ(z) = 𝒢₀(z)⁻¹ − G_imp(z)⁻¹`, where
  `G_imp` is the interacting impurity Green's function produced by an impurity solver;
* the **local lattice Green's function** with the same, momentum-independent self-energy,
  `G_loc(z) = (1/N) Σ_k (z + μ − ε_k − Σ(z))⁻¹`;
* the **self-consistency condition** `G_imp(z) = G_loc(z)`: the impurity reproduces the local
  Green's function of the lattice.

**Version formalized.** A finite discrete-bath form: one spinless orbital channel, a bath of
finitely many levels `l ∈ L`, and a finite set of momenta or dispersion samples `k ∈ K`
(`N = |K|`) with real band energies `ε_k`. No spin index or spin degeneracy is represented.
The finite `k` sum is an input dispersion sample; it does not establish DMFT exactness for a
finite-size lattice. The impurity level is `−μ`, so the convention is `𝒢₀⁻¹ = z + μ − Δ`. The
frequency `z` is any complex number off the real axis (retarded `z = ω + iη`, or a Matsubara
frequency `z = iω_n`); the self-consistency is imposed on an arbitrary set `S` of frequencies.
The interacting impurity Green's function `G_imp` is an arbitrary function `ℂ → ℂ`: these
statements hold whatever impurity solver produced it.

**Results.**
1. `hybridization_im_nonpos` — `Δ` is anti-Herglotz in the standard mathematical convention:
   `Im Δ(z) ≤ 0` for `Im z > 0` (equivalently, `−Δ` is Herglotz).
2. `weissInv_ne_zero` — `z + μ − Δ(z) ≠ 0` off the real axis, so `𝒢₀(z)` is finite there.
3. `impurity_resolvent_entry` — the Weiss function is the impurity–impurity entry of the resolvent
   of the one-body Anderson matrix (impurity plus bath): `[(z − H)⁻¹]_dd = (z + μ − Δ(z))⁻¹`
   (Schur complement / integrating out the bath).
4. `localGreen_im_neg` — for a causal self-energy (`Im Σ ≤ 0`) and `Im z > 0`, `Im G_loc(z) < 0`;
   in particular `G_loc(z) ≠ 0`.
5. `selfConsistent_iff_hybridization` — the self-consistency `G_imp = G_loc` on `S` is equivalent
   to the bath-update (Dyson-form) equation `Δ(z) = z + μ − Σ(z) − G_loc(z)⁻¹` on `S`.
6. `selfConsistent_noninteracting_iff` — with the noninteracting solver (`G_imp` the resolvent
   entry of 3), the self-energy vanishes and self-consistency reduces to fitting the bath to the
   bare local lattice Green's function, `(z + μ − Δ(z))⁻¹ = G_loc(z)|_{Σ=0}`.

In Lean `x⁻¹ = 0` at `x = 0`; results 2 and 4 show that the inverses that matter are of nonzero
numbers in the physical domain. Result 5 holds literally for all `z` with this convention.

**Not covered.** Existence or uniqueness of a DMFT fixed point (no theorem here asserts one exists
for interacting `G_imp`); the impurity solver (the interacting Anderson impurity model, its
many-body Hamiltonian in Fock space, and the computation of `G_imp`); whether a finite bath can fit
a given `Δ` exactly or how well (bath discretization, fitting on Matsubara frequencies); the
infinite-dimensional limit in which DMFT is exact; continuum densities of states (the Bethe-lattice
semicircle); causality of `Σ` derived from `G_imp`; multi-orbital, cluster and spin-symmetry-broken
versions; the frequency dependence of `Σ` as an analytic function. The catalogue link to MB-02
(fermionic second quantization) records where the impurity model lives; it is not used here.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Embedding/DMFTSelfConsistency.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EM-07
(propositions EM-07.1–EM-07.6).
-/

namespace Coelestis.Embedding

open Matrix

variable {L : Type*} [Fintype L]

/-- **Hybridization function** of a finite bath with real levels `ε l` and complex couplings
`V l` to the impurity: `Δ(z) = Σ_l |V_l|² / (z − ε_l)`. -/
noncomputable def hybridization (ε : L → ℝ) (V : L → ℂ) (z : ℂ) : ℂ :=
  ∑ l, (Complex.normSq (V l) : ℂ) / (z - ε l)

/-- Inverse of the Weiss (noninteracting impurity) Green's function, `𝒢₀(z)⁻¹ = z + μ − Δ(z)`. -/
noncomputable def weissInv (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ) : ℂ :=
  z + μ - hybridization ε V z

/-- One-body Hamiltonian matrix of the Anderson impurity model with a finite bath, on the orbitals
`Unit ⊕ L` (the impurity orbital `Sum.inl ()` first, then the bath orbitals): impurity level `−μ`,
impurity–bath hopping `H_{d,l} = V_l`, `H_{l,d} = V̄_l`, and diagonal bath levels `ε_l`. -/
def andersonMatrix [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) :
    Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => -(μ : ℂ)) (Matrix.of fun _ l => V l)
    (Matrix.of fun l _ => star (V l)) (Matrix.diagonal fun l => (ε l : ℂ))

theorem hybridization_im (ε : L → ℝ) (V : L → ℂ) (z : ℂ) :
    (hybridization ε V z).im = -z.im * ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l) := by
  sorry

/-- **EM-07.1 · The hybridization function is anti-Herglotz.** For `Im z > 0`, `Im Δ(z) ≤ 0`. -/
theorem hybridization_im_nonpos (ε : L → ℝ) (V : L → ℂ) {z : ℂ} (hz : 0 < z.im) :
    (hybridization ε V z).im ≤ 0 := by
  sorry

/-- Scientific result · EM-07.7. -/
theorem weissInv_im (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ) :
    (weissInv μ ε V z).im = z.im * (1 + ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l)) := by
  sorry

/-- **EM-07.2 · The Weiss function is finite off the real axis.** For `Im z ≠ 0` and real `μ`,
`z + μ − Δ(z) ≠ 0`. -/
theorem weissInv_ne_zero (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    weissInv μ ε V z ≠ 0 := by
  sorry

/-- Scientific result · EM-07.8. -/
theorem anderson_resolvent_isUnit [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ}
    (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V) := by
  sorry

/-- **EM-07.3 · Integrating out a finite bath (Schur complement).** For `Im z ≠ 0`, the
impurity–impurity entry of the resolvent `(z − H)⁻¹` of the Anderson one-body matrix equals the
Weiss function `(z + μ − Δ(z))⁻¹`. -/
theorem impurity_resolvent_entry [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (weissInv μ ε V z)⁻¹ := by
  sorry

variable {K : Type*} [Fintype K]

/-- **Local lattice Green's function** for a finite set of momenta `K` with band energies `εk`
and a momentum-independent self-energy value `sigma` at frequency `z`:
`G_loc(z) = (1/|K|) Σ_k (z + μ − ε_k − sigma)⁻¹`. -/
noncomputable def localGreen (μ : ℝ) (εk : K → ℝ) (sigma z : ℂ) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ * ∑ k, (z + μ - εk k - sigma)⁻¹

/-- **Impurity self-energy** from the Dyson equation, `Σ(z) = 𝒢₀(z)⁻¹ − G_imp(z)⁻¹`, for an
impurity Green's function `Gimp` supplied by any impurity solver. -/
noncomputable def selfEnergy (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (Gimp : ℂ → ℂ) (z : ℂ) : ℂ :=
  weissInv μ ε V z - (Gimp z)⁻¹

/-- **DMFT self-consistency** on a set `S` of frequencies: the impurity Green's function equals the
local lattice Green's function computed with the impurity self-energy,
`G_imp(z) = G_loc(z)` for all `z ∈ S`. -/
def IsDMFTSelfConsistent (S : Set ℂ) (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (εk : K → ℝ)
    (Gimp : ℂ → ℂ) : Prop :=
  ∀ z ∈ S, Gimp z = localGreen μ εk (selfEnergy μ ε V Gimp z) z

/-- **EM-07.4 · The local lattice Green's function is causal.** For `Im z > 0` and a self-energy
value with `Im Σ ≤ 0`, `Im G_loc(z) < 0` (so in particular `G_loc(z) ≠ 0`). -/
theorem localGreen_im_neg [Nonempty K] (μ : ℝ) (εk : K → ℝ) {sigma z : ℂ} (hz : 0 < z.im)
    (hsigma : sigma.im ≤ 0) : (localGreen μ εk sigma z).im < 0 := by
  sorry

/-- **EM-07.5 · Self-consistency in bath-update (Dyson) form.** The condition `G_imp = G_loc` on
`S` holds if and only if, on `S`, the bath hybridization satisfies
`Δ(z) = z + μ − Σ(z) − G_loc(z)⁻¹`, i.e. `𝒢₀⁻¹ = G_loc⁻¹ + Σ`. -/
theorem selfConsistent_iff_hybridization (S : Set ℂ) (μ : ℝ) (ε : L → ℝ) (V : L → ℂ)
    (εk : K → ℝ) (Gimp : ℂ → ℂ) :
    IsDMFTSelfConsistent S μ ε V εk Gimp ↔
      ∀ z ∈ S, hybridization ε V z = z + μ - selfEnergy μ ε V Gimp z -
        (localGreen μ εk (selfEnergy μ ε V Gimp z) z)⁻¹ := by
  sorry

/-- **EM-07.6 · Noninteracting limit.** If the impurity Green's function is the noninteracting one,
the impurity entry of `(z − H)⁻¹` for the Anderson one-body matrix, and every `z ∈ S` is off the
real axis, then self-consistency on `S` is equivalent to the bath fit
`(z + μ − Δ(z))⁻¹ = G_loc(z)` with zero self-energy, for all `z ∈ S`. -/
theorem selfConsistent_noninteracting_iff [DecidableEq L] (S : Set ℂ) (hS : ∀ z ∈ S, z.im ≠ 0)
    (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (εk : K → ℝ) :
    IsDMFTSelfConsistent S μ ε V εk
        (fun z => (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V)⁻¹
          (Sum.inl ()) (Sum.inl ())) ↔
      ∀ z ∈ S, (weissInv μ ε V z)⁻¹ = localGreen μ εk 0 z := by
  sorry

end Coelestis.Embedding
