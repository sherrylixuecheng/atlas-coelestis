import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic

/-!
# DD-08 · Interstitial diffusion via bcc octahedral sites (statement)

**Theory.** An interstitial solute in a bcc metal jumps between octahedral interstitial sites.
Its diffusion coefficient follows from the jump frequency and the site geometry: with rate `Γ`
to each of the four neighbouring octahedral sites, at distance `a/2`, an uncorrelated random walk
has `D = (1/6) Σ_j Γ |r_j|² = (1/6) · 4 Γ (a/2)² = Γ a²/6`; with `Γ = ν e^{−Q/kT}` this is
`D = (a² ν/6) e^{−Q/kT}`.

**Setting (geometry as stated here).** bcc host with cubic lattice parameter `a`. Positions are
`(a/2) m` with integer coordinates `m : Fin 3 → ℤ`. Host atoms are the points with all
coordinates of `m` even (cube corners) or all odd (body centres): `IsBccAtomHalf`. An octahedral
site of type `k` (its tetragonal axis) is a point whose coordinate `k` has the opposite parity to
both other coordinates: `IsBccOctaSiteHalf`. For `k = z` these are the face centres such as
`(a/2, a/2, 0)` and the edge midpoints such as `(0, 0, a/2)`. Proved geometric facts: the two
host atoms at `± (a/2) e_k` from a type-`k` site are lattice points (`bccOctaSite_axis_atoms`),
and the four jumps `± (a/2) eᵢ`, `i ≠ k` (`bccOctaStep`, `bccOctaJump`), land on octahedral
sites of the third type, neither `k` nor `i` (`bccOctaSite_step`). For example, from the type-`z`
site `(a/2, a/2, 0)` the jumps go to `(0, a/2, 0)`, `(a, a/2, 0)` (type `y`) and to
`(a/2, 0, 0)`, `(a/2, a, 0)` (type `x`). Each jump is perpendicular to `e_k` and has length
`a/2` (`bccOctaJump_perp`, `bccOctaJump_sq_norm`).

**Assumptions** (explicit hypotheses).
* Jumps only to the four nearest octahedral sites, all at the same rate `Γ` (`hΓ`).
* Uncorrelated jumps (correlation factor `1`): `D` is defined by the uncorrelated-walk formula
  `jumpDiffusivity Γ r = (1/6) Σ_j Γ_j |r_j|²` of DD-05 (`Σ Γ |r|²/(2d)`, `d = 3`), and the
  tensor by `jumpDiffusionTensor Γ r = (1/2) Σ_j Γ_j r_j r_jᵀ`; the scalar is a third of the trace
  (`jumpDiffusivity_eq_trace`).
* For the cubic average: the three site types are equally occupied, weight `1/3` each
  (`hEqualOcc`); then the per-site tensors `(Γ a²/4)(I − e_k e_kᵀ)`
  (`jumpDiffusionTensor_bccOcta`), which are anisotropic, average to the isotropic `(Γ a²/6) I`
  (`jumpDiffusionTensor_bccOcta_cubicAverage`).
* Arrhenius: `Γ = ν e^{−Q/(kB T)}` is taken as given, with `ν` the temperature-independent
  per-neighbour rate prefactor (which may include an activation-entropy contribution) and `Q` the
  activation energy (`jumpDiffusivity_bccOcta_arrhenius`); no positivity is needed for the algebra.

**Not covered.** The derivation of `D` from the long-time mean-square displacement of the walk on
the octahedral sublattice (here the per-site formula of DD-05 and the equal-occupation weights
are inputs, not consequences of a stationary-distribution argument); tetrahedral-site or
mixed-site diffusion; fcc hosts; correlated jumps; solute–solute interaction and trapping; stress
(Snoek) effects; the derivation of `ν` and `Q` (Zener's entropy term, Vineyard DD-14); quantum
tunnelling of light interstitials.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/InterstitialDiffusion.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- A bcc host-atom position, in units of `a/2`: all coordinates even (cube corners) or all odd
(body centres). -/
def IsBccAtomHalf (m : Fin 3 → ℤ) : Prop :=
  (∀ i, Even (m i)) ∨ ∀ i, Odd (m i)

/-- An octahedral interstitial site of the bcc lattice with tetragonal axis `k`, in units of
`a/2`: coordinate `k` has the opposite parity to both other coordinates. Examples for `k = 2`
(`z`): the face centre `(1, 1, 0)` and the edge midpoint `(0, 0, 1)`. -/
def IsBccOctaSiteHalf (k : Fin 3) (m : Fin 3 → ℤ) : Prop :=
  ∀ i, i ≠ k → Odd (m i - m k)

/-- The four jumps from an octahedral site with tetragonal axis `k`, in units of `a/2`:
`±e_i` for the two axes `i ≠ k` (for `k = x`: `±e_y, ±e_z`; for `k = y`: `±e_x, ±e_z`;
for `k = z`: `±e_x, ±e_y`). -/
def bccOctaStep : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]]

/-- Tetragonal axis of the site reached by jump `j` from a site of type `k`: the axis that is
neither `k` nor the jump direction. -/
def bccOctaNeighbourType : Fin 3 → Fin 4 → Fin 3 :=
  ![![2, 2, 1, 1], ![2, 2, 0, 0], ![1, 1, 0, 0]]

/-- The jump vectors in length units: `r_{k,j} = (a/2) · bccOctaStep k j`. -/
noncomputable def bccOctaJump (a : ℝ) (k : Fin 3) (j : Fin 4) : Fin 3 → ℝ :=
  fun i => a / 2 * bccOctaStep k j i

/-- Uncorrelated-walk diffusivity from jump vectors `r j` with rates `Γ j`:
`D = (1/6) Σ_j Γ_j |r_j|²` (the DD-05 convention `D = Σ Γ |r|²/(2d)` with `d = 3`). -/
noncomputable def jumpDiffusivity {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) : ℝ :=
  (1 / 6) * ∑ j, Γ j * ∑ i, r j i ^ 2

/-- Diffusion tensor of the jumps from one site, `D_{ii'} = (1/2) Σ_j Γ_j r_{j,i} r_{j,i'}`. -/
noncomputable def jumpDiffusionTensor {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i i' => (1 / 2) * ∑ j, Γ j * r j i * r j i'

/-- **Site geometry, nearest atoms.** The two host atoms at `± (a/2) e_k` from an octahedral site
of type `k` are bcc lattice points. -/
theorem bccOctaSite_axis_atoms {k : Fin 3} {m : Fin 3 → ℤ} (hSite : IsBccOctaSiteHalf k m) :
    IsBccAtomHalf (m + Pi.single k 1) ∧ IsBccAtomHalf (m - Pi.single k 1) := by
  sorry

/-- **Site geometry, jumps.** Each of the four jumps from an octahedral site of type `k` lands on
an octahedral site, of type `bccOctaNeighbourType k j ≠ k`. -/
theorem bccOctaSite_step {k : Fin 3} {m : Fin 3 → ℤ} (hSite : IsBccOctaSiteHalf k m) (j : Fin 4) :
    bccOctaNeighbourType k j ≠ k ∧
      IsBccOctaSiteHalf (bccOctaNeighbourType k j) (m + bccOctaStep k j) := by
  sorry

/-- Each jump is perpendicular to the tetragonal axis `k` of its starting site. -/
theorem bccOctaJump_perp (a : ℝ) (k : Fin 3) (j : Fin 4) : bccOctaJump a k j k = 0 := by
  sorry

/-- Each jump has length `a/2`: `|r_{k,j}|² = (a/2)²`. -/
theorem bccOctaJump_sq_norm (a : ℝ) (k : Fin 3) (j : Fin 4) :
    ∑ i, bccOctaJump a k j i ^ 2 = (a / 2) ^ 2 := by
  sorry

/-- The scalar diffusivity is one third of the trace of the diffusion tensor. -/
theorem jumpDiffusivity_eq_trace {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) :
    jumpDiffusivity Γ r = Matrix.trace (jumpDiffusionTensor Γ r) / 3 := by
  sorry

/-- **Interstitial diffusivity for bcc octahedral sites.** With equal rate `Γ` to each of the four
neighbouring octahedral sites, `D = Γ a²/6` for every site type `k`. -/
theorem jumpDiffusivity_bccOcta {Γj : Fin 4 → ℝ} {Γ : ℝ} (a : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = Γ) :
    jumpDiffusivity Γj (bccOctaJump a k) = Γ * a ^ 2 / 6 := by
  sorry

/-- **Per-site tensor.** From a site of type `k` the diffusion tensor is
`(Γ a²/4)(I − e_k e_kᵀ)`: anisotropic, with no motion along the tetragonal axis. -/
theorem jumpDiffusionTensor_bccOcta {Γj : Fin 4 → ℝ} {Γ : ℝ} (a : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = Γ) :
    jumpDiffusionTensor Γj (bccOctaJump a k) =
      Matrix.of fun i i' => if i = i' ∧ i ≠ k then Γ * a ^ 2 / 4 else 0 := by
  sorry

/-- **Cubic average.** With the three site types equally occupied (`p k = 1/3`), the averaged
diffusion tensor is isotropic, `(Γ a²/6) I`. -/
theorem jumpDiffusionTensor_bccOcta_cubicAverage {Γj : Fin 4 → ℝ} {Γ : ℝ} {p : Fin 3 → ℝ}
    (a : ℝ) (hΓ : ∀ j, Γj j = Γ) (hEqualOcc : ∀ k, p k = 1 / 3) :
    ∑ k, p k • jumpDiffusionTensor Γj (bccOctaJump a k) =
      (Γ * a ^ 2 / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  sorry

/-- **Arrhenius form.** With per-neighbour jump rate `Γ = ν e^{−Q/kT}`, where `ν` is the
temperature-independent Arrhenius prefactor (possibly including activation entropy),
`D = (a² ν/6) e^{−Q/kT}`. -/
theorem jumpDiffusivity_bccOcta_arrhenius {Γj : Fin 4 → ℝ} (a ν kB T Q : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = ν * Real.exp (-Q / (kB * T))) :
    jumpDiffusivity Γj (bccOctaJump a k) = a ^ 2 * ν / 6 * Real.exp (-Q / (kB * T)) := by
  sorry

end Coelestis.DefectsDiffusion
