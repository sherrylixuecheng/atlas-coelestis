import CoelestisStatements.SolidElectronic.WannierFunctions

/-!
# BS-15 · Marzari–Vanderbilt spread: `Ω = Ω_I + Ω̃` with gauge-invariant `Ω_I` (statement)

**Theory.** Marzari and Vanderbilt (1997) measure how localized a set of `J` Wannier functions
is by the total quadratic spread `Ω = Σ_n [⟨r²⟩_n − |⟨r⟩_n|²]`. On a discrete k-grid all the
information enters through the overlap matrices between the cell-periodic Bloch parts at
neighbouring grid points,

  `M^{(k,b)}_{mn} = ⟨u_{mk} | u_{n,k+b}⟩`,

and the Brillouin-zone derivatives are replaced by finite differences over a shell of
neighbour vectors `b` with weights `w_b`. Their discrete formulas (MV 1997, Sec. III.B) are

* centre `⟨r⟩_n = −(1/N) Σ_{k,b} w_b b Im ln M^{(k,b)}_{nn}`,
* second moment `⟨r²⟩_n = (1/N) Σ_{k,b} w_b {[1 − |M^{(k,b)}_{nn}|²] + [Im ln M^{(k,b)}_{nn}]²}`,
* `Ω_I = (1/N) Σ_{k,b} w_b (J − Σ_{mn} |M^{(k,b)}_{mn}|²)`,
* `Ω_OD = (1/N) Σ_{k,b} w_b Σ_{m≠n} |M^{(k,b)}_{mn}|²`,
* `Ω_D = (1/N) Σ_{k,b} w_b Σ_n (−Im ln M^{(k,b)}_{nn} − b·⟨r⟩_n)²`,

with `Ω̃ = Ω_OD + Ω_D`. `N` is the number of k-points. `Im ln z` is `(Complex.log z).im`, the
principal branch `arg z ∈ (−π, π]`, which is MV's choice for the discrete formulas. The
decomposition holds for every real value of these phases, so the branch plays no role in
result (1). The finite-difference weights satisfy MV's completeness condition (their Eq. (B1))
`Σ_b w_b b_α b_β = δ_αβ`.

**Setting.** The finite periodic lattice of BS-05 (`Coelestis.SolidElectronic.IsBlochFamily`):
cells form a finite abelian group `G`, orbitals a finite type `m`, states lie in
`EuclideanSpace ℂ (G × m)`, crystal momenta are characters `k : AddChar G ℂ`
(`k(R) = e^{ik·R}`; the k-grid of lean_dft `QM.Finite.kPoint`). A composite group of `J` bands
is `ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)`, one state `ψ_{nk}` per band and
grid point. The cell-periodic part is `u_{nk}(R, i) = e^{−ik·R} ψ_{nk}(R, i)`
(`periodicPart`); for a Bloch family it does not depend on the cell `R`
(`periodicPart_translate`). A neighbour `b` of the shell is given twice: as the character
`bChar b` (the grid step, so `k + b` is the character product `k * bChar b`) and as its
Cartesian vector `bVec b ∈ ℝᵈ`, used in the centre and in `Ω_D`. The inner product is
Mathlib's, summed over the whole supercell; with `ψ_{nk}` normalized to one this is MV's
cell inner product of the `u`'s.

The spread functionals are defined for any family of `J × J` overlap matrices over any finite
k-set `K` (`spread`, `spreadI`, `spreadOD`, `spreadD`, `spreadTilde`); the lattice overlap is
`overlapMatrix ψ bChar : AddChar G ℂ → B → Matrix (Fin J) (Fin J) ℂ`.

**Assumptions, all explicit hypotheses.**
* `hComplete`: the shell is complete, `Σ_b w_b b_α b_β = δ_αβ` (for (1));
* `hw`: the weights are non-negative (MV take `w_b > 0`) (for (2));
* `hψ`: at each `k` the `J` Bloch states are orthonormal (for `Ω_I ≥ 0`);
* `hU`: every `U(k)` is a `J × J` unitary matrix (for (3)).

**Results.**
1. `spread_eq_add`: `Ω = Ω_I + Ω_OD + Ω_D`, and `spread_eq_spreadI_add_spreadTilde`:
   `Ω = Ω_I + Ω̃`, an identity of the discrete definitions for any overlap matrices.
2. `spreadOD_nonneg`, `spreadD_nonneg`, `spreadTilde_nonneg`; `sum_normSq_overlapMatrix_le`
   (Bessel: `Σ_{mn} |M_{mn}|² ≤ J`) and `spreadI_nonneg`.
3. `overlapMatrix_bandGauge`: under `ψ_{nk} ↦ Σ_m U(k)_{mn} ψ_{mk}` the overlaps transform as
   `M^{(k,b)} ↦ U(k)ᴴ M^{(k,b)} U(k+b)`; `spreadI_bandGauge`: `Ω_I` is unchanged by every
   k-dependent unitary gauge transformation. `orthonormal_bandGauge` and
   `isBlochFamily_bandGauge` show that the transformed bands again satisfy the hypotheses.

**Not covered.** The continuum spread functional and the convergence of the discrete formulas
as the grid is refined (MV Sec. III.A and App. B); the existence of a shell of `b` vectors and
weights satisfying `hComplete` for a given lattice, and the consistency of `bVec b` with the
character `bChar b` (taken as independent data here); gauge dependence of `Ω̃` and its
minimization (maximally localized Wannier functions, the gradient of `Ω̃` in `U`);
the alternative "Im ln" with a branch chosen continuously along the grid; disentanglement
of entangled bands (Souza–Marzari–Vanderbilt 2001); exponential localization (BS-10, BS-16).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/MarzariVanderbilt.lean` under the same names.

Catalogue id: BS-15.
-/

namespace Coelestis.SolidElectronic

open Finset Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### The discrete spread functionals (any finite k-set `K`, shell `B`, `J` bands) -/

section Spread

variable {K B : Type*} [Fintype K] [Fintype B] {J d : ℕ}

/-- **Wannier centre** `⟨r⟩_n = −(1/N) Σ_{k,b} w_b b Im ln M^{(k,b)}_{nn}`, a vector in `ℝᵈ`. -/
noncomputable def wannierCentre (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) (n : Fin J) : Fin d → ℝ :=
  fun α => -(Fintype.card K : ℝ)⁻¹ *
    ∑ k, ∑ b, w b * bVec b α * (Complex.log (M k b n n)).im

/-- **Second moment** `⟨r²⟩_n = (1/N) Σ_{k,b} w_b {[1 − |M_nn|²] + [Im ln M_nn]²}`. -/
noncomputable def secondMoment (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ)
    (n : Fin J) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ *
    ∑ k, ∑ b, w b * ((1 - ‖M k b n n‖ ^ 2) + (Complex.log (M k b n n)).im ^ 2)

/-- **Total spread** `Ω = Σ_n [⟨r²⟩_n − |⟨r⟩_n|²]`. -/
noncomputable def spread (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  ∑ n, (secondMoment w M n - ∑ α, wannierCentre w bVec M n α ^ 2)

/-- **Gauge-invariant part** `Ω_I = (1/N) Σ_{k,b} w_b (J − Σ_{mn} |M_mn|²)`. -/
noncomputable def spreadI (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * (J - ∑ i, ∑ j, ‖M k b i j‖ ^ 2)

/-- **Off-diagonal part** `Ω_OD = (1/N) Σ_{k,b} w_b Σ_{m≠n} |M_mn|²`. -/
noncomputable def spreadOD (w : B → ℝ) (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * ∑ i, ∑ j ∈ univ.erase i, ‖M k b i j‖ ^ 2

/-- **Diagonal part** `Ω_D = (1/N) Σ_{k,b} w_b Σ_n (−Im ln M_nn − b·⟨r⟩_n)²`. -/
noncomputable def spreadD (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ b, w b * ∑ n,
    (-(Complex.log (M k b n n)).im - ∑ α, bVec b α * wannierCentre w bVec M n α) ^ 2

/-- **Gauge-dependent part** `Ω̃ = Ω_OD + Ω_D`. -/
noncomputable def spreadTilde (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : ℝ :=
  spreadOD w M + spreadD w bVec M

end Spread

/-! ### Overlap matrices of a composite band on the finite lattice -/

section Lattice

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]
variable {B : Type*} [Fintype B] {J : ℕ}

/-- **Cell-periodic part** `u_k(R, i) = e^{−ik·R} ψ_k(R, i)` of a Bloch state. -/
noncomputable def periodicPart (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (k : AddChar G ℂ) : EuclideanSpace ℂ (G × m) :=
  WithLp.toLp 2 fun p => star (k p.1) * ψ k p

/-- **Overlap matrices** `M^{(k,b)}_{mn} = ⟨u_{mk}, u_{n,k+b}⟩`, where the grid step `b` is the
character `bChar b` and `k + b` is the character product. -/
noncomputable def overlapMatrix (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (bChar : B → AddChar G ℂ) (k : AddChar G ℂ) (b : B) : Matrix (Fin J) (Fin J) ℂ :=
  fun i j => ⟪periodicPart (ψ i) k, periodicPart (ψ j) (k * bChar b)⟫_ℂ

/-- **Multiband gauge transformation** `ψ_{nk} ↦ Σ_m U(k)_{mn} ψ_{mk}`. -/
noncomputable def bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (n : Fin J) (k : AddChar G ℂ) :
    EuclideanSpace ℂ (G × m) :=
  ∑ i, U k i n • ψ i k

end Lattice

/-! ### Statements -/

section Spread

variable {K B : Type*} [Fintype K] [Fintype B] {J d : ℕ}

/-- **(1) Decomposition.** For a complete shell, `Σ_b w_b b_α b_β = δ_αβ`, the discrete spread
splits as `Ω = Ω_I + Ω_OD + Ω_D`, for any overlap matrices. -/
theorem spread_eq_add (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (hComplete : ∀ α β, ∑ b, w b * bVec b α * bVec b β = if α = β then 1 else 0)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) :
    spread w bVec M = spreadI w M + spreadOD w M + spreadD w bVec M := by
  sorry

/-- **(1′)** `Ω = Ω_I + Ω̃`. -/
theorem spread_eq_spreadI_add_spreadTilde (w : B → ℝ) (bVec : B → Fin d → ℝ)
    (hComplete : ∀ α β, ∑ b, w b * bVec b α * bVec b β = if α = β then 1 else 0)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) :
    spread w bVec M = spreadI w M + spreadTilde w bVec M := by
  sorry

/-- **(2a)** `Ω_OD ≥ 0` for non-negative weights. -/
theorem spreadOD_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadOD w M := by
  sorry

/-- **(2b)** `Ω_D ≥ 0` for non-negative weights. -/
theorem spreadD_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadD w bVec M := by
  sorry

/-- **(2c)** `Ω̃ ≥ 0` for non-negative weights. -/
theorem spreadTilde_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (bVec : B → Fin d → ℝ)
    (M : K → B → Matrix (Fin J) (Fin J) ℂ) : 0 ≤ spreadTilde w bVec M := by
  sorry

end Spread

section Lattice

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]
variable {B : Type*} [Fintype B] {J : ℕ}

omit [Fintype m] in
/-- The periodic part of a Bloch state is cell-periodic: `u_k(R + a, i) = u_k(R, i)`. -/
theorem periodicPart_translate {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) (k : AddChar G ℂ) (a R : G) (i : m) :
    periodicPart ψ k (R + a, i) = periodicPart ψ k (R, i) := by
  sorry

/-- The periodic parts of orthonormal Bloch states at one `k` are orthonormal. -/
theorem orthonormal_periodicPart {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    {k : AddChar G ℂ} (hψ : Orthonormal ℂ fun n => ψ n k) :
    Orthonormal ℂ fun n => periodicPart (ψ n) k := by
  sorry

omit [Fintype B] in
/-- **(2d) Bessel bound** `Σ_{mn} |M^{(k,b)}_{mn}|² ≤ J` for bands orthonormal at each `k`. -/
theorem sum_normSq_overlapMatrix_le {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : ∀ k, Orthonormal ℂ fun n => ψ n k) (bChar : B → AddChar G ℂ)
    (k : AddChar G ℂ) (b : B) :
    ∑ i, ∑ j, ‖overlapMatrix ψ bChar k b i j‖ ^ 2 ≤ J := by
  sorry

/-- **(2e)** `Ω_I ≥ 0` for bands orthonormal at each `k` and non-negative weights. -/
theorem spreadI_nonneg {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : ∀ k, Orthonormal ℂ fun n => ψ n k) (bChar : B → AddChar G ℂ)
    {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) :
    0 ≤ spreadI w (overlapMatrix ψ bChar) := by
  sorry

omit [Fintype B] in
/-- **(3a)** Under a gauge transformation the overlaps become `U(k)ᴴ M^{(k,b)} U(k+b)`. -/
theorem overlapMatrix_bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (bChar : B → AddChar G ℂ)
    (k : AddChar G ℂ) (b : B) :
    overlapMatrix (bandGauge U ψ) bChar k b =
      (U k)ᴴ * overlapMatrix ψ bChar k b * U (k * bChar b) := by
  sorry

/-- **(3b) Gauge invariance of `Ω_I`.** For every k-dependent unitary `U(k) ∈ U(J)`,
`Ω_I` computed from the transformed bands equals `Ω_I` of the original bands. -/
theorem spreadI_bandGauge {U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin J) ℂ)
    (ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)) (bChar : B → AddChar G ℂ)
    (w : B → ℝ) :
    spreadI w (overlapMatrix (bandGauge U ψ) bChar) = spreadI w (overlapMatrix ψ bChar) := by
  sorry

omit [Fintype G] [Fintype m] in
/-- **(3c)** A gauge transformation keeps the Bloch translation property of every band. -/
theorem isBlochFamily_bandGauge (U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ)
    {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hB : ∀ n, IsBlochFamily (ψ n))
    (n : Fin J) : IsBlochFamily (bandGauge U ψ n) := by
  sorry

/-- **(3d)** A unitary gauge transformation keeps the bands orthonormal at each `k`. -/
theorem orthonormal_bandGauge {U : AddChar G ℂ → Matrix (Fin J) (Fin J) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin J) ℂ)
    {ψ : Fin J → AddChar G ℂ → EuclideanSpace ℂ (G × m)} {k : AddChar G ℂ}
    (hψ : Orthonormal ℂ fun n => ψ n k) :
    Orthonormal ℂ fun n => bandGauge U ψ n k := by
  sorry

end Lattice

section PlaneBand

open QM.Finite

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One band of plane waves on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeBand : Fin 1 → AddChar G ℂ → EuclideanSpace ℂ (G × Unit) :=
  fun _ => planeWave

lemma periodicPart_planeBand (n : Fin 1) (k : AddChar G ℂ) :
    periodicPart (planeBand (G := G) n) k = WithLp.toLp 2 fun _ => blochNorm G := by
  sorry

lemma planeBand_orthonormal (k : AddChar G ℂ) :
    Orthonormal ℂ fun n => planeBand (G := G) n k := by
  sorry

/-- Known answer: every overlap of the empty-lattice band is `1`. -/
theorem overlapMatrix_planeBand {B : Type*} (bChar : B → AddChar G ℂ) (k : AddChar G ℂ)
    (b : B) : overlapMatrix (planeBand (G := G)) bChar k b = 1 := by
  sorry

/-- Known answer: the empty-lattice band has `Ω_I = 0`. -/
theorem spreadI_planeBand {B : Type*} [Fintype B] (bChar : B → AddChar G ℂ) (w : B → ℝ) :
    spreadI w (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  sorry

/-- Known answer: the empty-lattice band has total spread `Ω = 0`. -/
theorem spread_planeBand {B : Type*} [Fintype B] {d : ℕ} (bChar : B → AddChar G ℂ)
    (w : B → ℝ) (bVec : B → Fin d → ℝ) :
    spread w bVec (overlapMatrix (planeBand (G := G)) bChar) = 0 := by
  sorry

end PlaneBand

end Coelestis.SolidElectronic
