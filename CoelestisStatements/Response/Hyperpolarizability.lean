import CoelestisStatements.Response.EnergyDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# RS-10 · Static hyperpolarizability from third-order perturbation theory (statement)

**Theory.** A molecule with Hamiltonian `H₀` in a static uniform electric field `F` has
`H(F) = H₀ − Σ_a F_a μ_a`. With the Taylor-series (T) convention used here, the energy of the
non-degenerate ground state expands as

  `E(F) = E₀ − Σ_a μ₀,a F_a − ½ Σ_ab α_ab F_a F_b − (1/6) Σ_abc β_abc F_a F_b F_c − …`,

so the permanent dipole is `μ₀ = −∂E/∂F`, the polarizability `α = −∂²E/∂F²` and the first
hyperpolarizability `β = −∂³E/∂F³` at `F = 0`. Rayleigh–Schrödinger perturbation theory with
`V = −F·μ` gives the sum-over-states expressions; at third order (Orr and Ward 1971, static limit
of their `β(−ω_σ; ω₁, ω₂)`),

  `β_abc = Σ_P Σ_{m,n≠0} ⟨0|μ_a|m⟩ ⟨m|μ̄_b|n⟩ ⟨n|μ_c|0⟩ / ((E_m − E₀)(E_n − E₀))`,

with `μ̄ = μ − ⟨0|μ|0⟩` and `Σ_P` the sum over the six permutations of `(a, b, c)` (real part
taken; it is real for Hermitian dipoles). For a single field component
`β = 6 Σ_{m,n≠0} μ_0m μ̄_mn μ_n0 / ((E_m − E₀)(E_n − E₀))` and `α = 2 Σ_{n≠0} |μ_0n|² / (E_n − E₀)`.
Equivalently, the third-order energy
`E⁽³⁾ = Σ_{m,n≠0} V_0m V_mn V_n0 / ((E₀ − E_m)(E₀ − E_n)) − V_00 Σ_{n≠0} |V_n0|² / (E₀ − E_n)²`
equals `−(1/6) Σ β_abc F_a F_b F_c`.

**Setting.** As RS-02 and RS-04, whose definitions are reused: finite-dimensional, in the
orthonormal eigenbasis of `H₀ = diagonal e` (`e : ι → ℝ`, basis indexed by a finite type `ι`),
reference level `g` with `IsSimpleGround e g` (`e g < e n` for `n ≠ g`), field components indexed
by a finite type `κ` (`Fin 3` for a molecule), dipole matrices `μ a` in that eigenbasis (so
`μ a m n = ⟨m|μ_a|n⟩`), `V(F) = dipoleCoupling μ F = −Σ_a F_a μ_a` and
`H(F) = fieldHamiltonian e μ F`. Any Hermitian `H₀` on `ℂⁿ` with a simple ground eigenvalue is
brought to this form by the spectral theorem (conjugating `H₀` and every `μ_a` by one unitary).

**The eigenvalue branch (hypothesis).** The derivative statements are about an eigenpair branch
along a field direction `u : κ → ℝ`, `F = t u`: `IsFieldEigenBranch e μ g u E ψ` says `ψ : ℝ → ℂ^ι`
is `C³`, and for `t` near `0`, `H(t u) ψ(t) = E(t) ψ(t)` with `E(t)` real and the intermediate
normalization `⟨g|ψ(t)⟩ = 1`. Such a branch exists: the simple eigenvalue `e g` of `H(0)` continues
analytically in `t` together with an eigenvector (Rellich–Kato analytic perturbation theory), and
dividing that eigenvector by its `g` component (nonzero near `t = 0`) gives the intermediate
normalization. Mathlib does not yet provide analytic perturbation of simple eigenvalues, so the
existence of the branch is **assumed** (as a hypothesis), not proved; only `ψ` is assumed smooth,
the smoothness of `E` follows. Nor is it proved here that `E(t)` equals the exact ground energy
`fieldGroundEnergy e μ (t u)` of RS-04 for small `t` (true by continuity of the spectrum); RS-04
gives that energy's expansion through second order without any branch hypothesis.

**Statements.**
* RS-10.1 `thirdOrderFieldEnergy_eq`: `E⁽³⁾(F) = −(1/6) Σ_abc β_abc F_a F_b F_c` (Hermitian `μ`).
* RS-10.2 `sosHyperpolarizability_symm`: `β` is symmetric in its three indices.
* RS-10.3 `sosHyperpolarizability_contract`: along a direction `u`,
  `Σ_abc β_abc u_a u_b u_c = 6 Re T(M, M, M)` with `M = Σ_a u_a μ_a` (the one-component formula).
* RS-10.4 `branchEnergy_zero`: `E(0) = e g`.
* RS-10.5 `deriv_branchEnergy`: `E'(0) = −d·u`, `d_a = Re⟨g|μ_a|g⟩`.
* RS-10.6 `iteratedDeriv_two_branchEnergy`: `E''(0) = −uᵀ α u` with RS-02's `sosPolarizability`.
* RS-10.7 `iteratedDeriv_three_branchEnergy`: `E'''(0) = −Σ_abc β_abc u_a u_b u_c`.
* RS-10.8 `branchEnergy_taylor_two`: `E''(0) t²/2 = E⁽²⁾(t u)` (RS-02's second-order energy).
* RS-10.9 `branchEnergy_taylor_three`: `E'''(0) t³/6 = E⁽³⁾(t u)`.

Derivatives are Mathlib's `deriv` and `iteratedDeriv` of the real function `E` at `t = 0`.
RS-10.4–10.7 do not need Hermitian dipoles (the branch hypothesis already makes `E` real);
RS-10.5–10.7 use the gap only to divide by `e n − e g`. RS-10.1–10.3 are algebraic identities valid
for any reference level (at a degeneracy Lean's `x / 0 = 0` makes them physically meaningless).

**Not covered.** Existence and analyticity of the eigenvalue branch (assumed, see above);
identification of `E` with the exact ground energy; mixed partial derivatives in several field
components (only directional derivatives along `u` are stated; the symmetric tensor `β` is
determined by its values `Σ β_abc u_a u_b u_c` by polarization, but that step is not stated);
frequency-dependent hyperpolarizabilities `β(−ω_σ; ω₁, ω₂)` of the full Orr–Ward theory, with
their damping and secular terms; the second hyperpolarizability `γ` and higher orders;
degenerate ground states; the other common conventions (the perturbation-series B convention,
in which `β` carries an extra factor ½, and others); convergence of the perturbation series;
continuum Hamiltonians.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Response/Hyperpolarizability.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id RS-10
(propositions RS-10.1–RS-10.9).
-/

namespace Coelestis.Response

open Matrix Filter Finset
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The Orr–Ward static three-state term for dipole matrices `A`, `B`, `C` (eigenbasis entries)
and reference level `g`:
`T(A,B,C) = Σ_{m≠g} Σ_{n≠g} ⟨g|A|m⟩ ⟨m|B̄|n⟩ ⟨n|C|g⟩ / ((e m − e g)(e n − e g))`, with the
fluctuation `B̄ = B − ⟨g|B|g⟩` (that is, `⟨m|B̄|n⟩ = B m n − δ_mn B g g`). -/
noncomputable def orrWardTerm (e : ι → ℝ) (g : ι) (A B C : Matrix ι ι ℂ) : ℂ :=
  ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
    A g m * (B m n - if m = n then B g g else 0) * C n g /
      (((e m - e g) * (e n - e g) : ℝ) : ℂ)

/-- The static sum-over-states first hyperpolarizability (Orr–Ward, zero frequency):
`β_abc = Σ_P Re T(μ_{P a}, μ_{P b}, μ_{P c})`, the sum over the six permutations `P` of the field
indices `(a, b, c)`. For one field component this is `β = 6 Re T(μ, μ, μ)`. -/
noncomputable def sosHyperpolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (a b c : κ) : ℝ :=
  (orrWardTerm e g (μ a) (μ b) (μ c) + orrWardTerm e g (μ a) (μ c) (μ b) +
    orrWardTerm e g (μ b) (μ a) (μ c) + orrWardTerm e g (μ b) (μ c) (μ a) +
    orrWardTerm e g (μ c) (μ a) (μ b) + orrWardTerm e g (μ c) (μ b) (μ a)).re

/-- The third-order Rayleigh–Schrödinger energy of the non-degenerate level `g` of
`H₀ = diagonal e` under the perturbation `V`:
`E⁽³⁾ = Σ_{m,n≠g} V_gm V_mn V_ng / ((e g − e m)(e g − e n)) − V_gg Σ_{n≠g} |V_ng|² / (e g − e n)²`
(written with `V_gn V_ng`, which is `|V_ng|²` for Hermitian `V`). -/
noncomputable def thirdOrderShift (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) : ℂ :=
  ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
      V g m * V m n * V n g / (((e g - e m) * (e g - e n) : ℝ) : ℂ) -
    V g g * ∑ n ∈ Finset.univ.erase g, V g n * V n g / (((e g - e n) ^ 2 : ℝ) : ℂ)

/-- `(E, ψ)` is an eigenpair branch of `H(t u) = H₀ − t Σ_a u_a μ_a` near zero field, for the
field direction `u`: `ψ` is three times continuously differentiable, and for all `t` near `0`,
`H(t u) ψ(t) = E(t) ψ(t)` with the intermediate normalization `⟨g|ψ(t)⟩ = 1`. -/
def IsFieldEigenBranch (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) : Prop :=
  ContDiff ℝ 3 ψ ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), fieldHamiltonian e μ (t • u) *ᵥ ψ t = (E t : ℂ) • ψ t ∧ ψ t g = 1

/-- The third-order Rayleigh–Schrödinger energy of level `g` in the static field `F`:
`thirdOrderShift` for `V(F) = dipoleCoupling μ F = −Σ_a F_a μ_a`. -/
noncomputable def thirdOrderFieldEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (F : κ → ℝ) : ℂ :=
  thirdOrderShift e (dipoleCoupling μ F) g

/-- **RS-10.1 · Third-order Stark energy as a sum over states.** For Hermitian dipole components,
the third-order Rayleigh–Schrödinger energy in the field `F` is
`E⁽³⁾(F) = −(1/6) Σ_abc β_abc F_a F_b F_c` with the Orr–Ward sum-over-states `β`; in particular
it is real. -/
theorem thirdOrderFieldEnergy_eq (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    thirdOrderFieldEnergy e μ g F =
      ((-(1 / 6) * ∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * F a * F b * F c : ℝ) :
        ℂ) := by
  sorry

omit [Fintype κ] in
/-- **RS-10.2 · Permutation symmetry.** `β_bac = β_abc` and `β_acb = β_abc`; these two
transpositions generate all permutations of the three indices. -/
theorem sosHyperpolarizability_symm (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (a b c : κ) :
    sosHyperpolarizability e μ g b a c = sosHyperpolarizability e μ g a b c ∧
      sosHyperpolarizability e μ g a c b = sosHyperpolarizability e μ g a b c := by
  sorry

/-- **RS-10.3 · Orr–Ward formula along one field direction.** Contracting `β` with a direction `u`
gives six times the Orr–Ward term of the dipole component `M = Σ_a u_a μ_a`:
`Σ_abc β_abc u_a u_b u_c = 6 Re Σ_{m,n≠g} M_gm M̄_mn M_ng / ((e m − e g)(e n − e g))`. -/
theorem sosHyperpolarizability_contract (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) :
    ∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * u a * u b * u c =
      6 * (orrWardTerm e g (∑ a, (u a : ℂ) • μ a) (∑ a, (u a : ℂ) • μ a)
        (∑ a, (u a : ℂ) • μ a)).re := by
  sorry

/-- **RS-10.4 · Zero-field value of the branch.** An intermediate-normalized eigenvalue branch
through `g` starts at `E(0) = e g`. -/
theorem branchEnergy_zero (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) (hB : IsFieldEigenBranch e μ g u E ψ) : E 0 = e g := by
  sorry

/-- **RS-10.5 · First derivative: the permanent dipole.** For a non-degenerate ground level,
`dE/dt (0) = −d·u` with `d_a = Re ⟨g|μ_a|g⟩` (Hellmann–Feynman). -/
theorem deriv_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ) (E : ℝ → ℝ)
    (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g) (hB : IsFieldEigenBranch e μ g u E ψ) :
    deriv E 0 = -(permanentDipole μ g ⬝ᵥ u) := by
  sorry

/-- **RS-10.6 · Second derivative: the sum-over-states polarizability.** For a non-degenerate
ground level, `d²E/dt² (0) = −uᵀ α u` with RS-02's `α_ab = 2 Σ_{n≠g} Re(μ_a,gn μ_b,ng)/(e n − e g)`. -/
theorem iteratedDeriv_two_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) :
    iteratedDeriv 2 E 0 = -(u ⬝ᵥ sosPolarizability e μ g *ᵥ u) := by
  sorry

/-- **RS-10.7 · Third derivative: the Orr–Ward static first hyperpolarizability.** For a
non-degenerate ground level, `d³E/dt³ (0) = −Σ_abc β_abc u_a u_b u_c`; for a single field component
(`u = e_a`) this is `−d³E/dF³ = β_aaa = 6 Σ_{m,n≠g} μ_gm μ̄_mn μ_ng / ((E_m − E_g)(E_n − E_g))`. -/
theorem iteratedDeriv_three_branchEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) :
    iteratedDeriv 3 E 0 = -∑ a, ∑ b, ∑ c, sosHyperpolarizability e μ g a b c * u a * u b * u c := by
  sorry

/-- **RS-10.8 · The quadratic Taylor term of the branch is the second-order Rayleigh–Schrödinger
energy.** For Hermitian dipole components, `E''(0) t²/2 = E⁽²⁾(t u)` (RS-02's
`secondOrderFieldEnergy`). -/
theorem branchEnergy_taylor_two (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) (t : ℝ) :
    iteratedDeriv 2 E 0 / 2 * t ^ 2 = secondOrderFieldEnergy e μ g (t • u) := by
  sorry

/-- **RS-10.9 · The cubic Taylor term of the branch is the third-order Rayleigh–Schrödinger
energy.** For Hermitian dipole components, `E'''(0) t³/6 = E⁽³⁾(t u)`. -/
theorem branchEnergy_taylor_three (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (u : κ → ℝ)
    (E : ℝ → ℝ) (ψ : ℝ → ι → ℂ) (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g)
    (hB : IsFieldEigenBranch e μ g u E ψ) (t : ℝ) :
    ((iteratedDeriv 3 E 0 / 6 * t ^ 3 : ℝ) : ℂ) = thirdOrderFieldEnergy e μ g (t • u) := by
  sorry

end Coelestis.Response
