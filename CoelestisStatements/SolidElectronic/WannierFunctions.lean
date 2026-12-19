import QM.Finite.Bands.Bloch
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# BS-05 · Wannier functions of an isolated band (finite lattice) (statement)

**Theory.** Wannier (1937) trades the Bloch states `ψ_k` of one band, delocalized over the
crystal and labelled by crystal momentum, for functions `w_R` labelled by lattice vectors,

  `w_R = N^{-1/2} Σ_k e^{-ik·R} ψ_k`,

the discrete Fourier transform of the band over the Brillouin zone. The `w_R` are orthonormal,
each is the lattice translate of `w_0` (`w_R(r) = w_0(r - R)`), and the inverse transform
`ψ_k = N^{-1/2} Σ_R e^{ik·R} w_R` recovers the Bloch states, so the two sets are related by a
unitary matrix and span the same band subspace. The Bloch states are fixed only up to a phase
`ψ_k ↦ e^{iφ(k)} ψ_k` (gauge freedom); every gauge gives another orthonormal set of lattice
translates, related to the first by a unitary matrix.

**Setting (finite, periodic).** Cells form a finite abelian group `G`, for example
`(ℤ/L)ᵈ` for a periodic supercell of `N = L^d` cells, and orbitals in a cell are indexed by a
finite type `m`. One-electron states are vectors of `EuclideanSpace ℂ (G × m)` with Mathlib's
inner product `⟪u, v⟫ = Σ_{R,i} conj(u(R,i)) v(R,i)`. Crystal momenta are the characters
`k : AddChar G ℂ`, written `k(R) = e^{ik·R}`; on `(ℤ/L)ᵈ` they are exactly the k-grid points
`R ↦ e^{2πi k·R/L}` (lean_dft `QM.Finite.kPoint`, bijective by `QM.Finite.kPoint_bijective`).
The normalization `N^{-1/2}` is lean_dft's `QM.Finite.blochNorm G`.

**Assumptions, all explicit hypotheses.** An isolated band is given as one Bloch state per
crystal momentum, `ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)`, with
* orthonormality over `k`, `Orthonormal ℂ ψ` (Mathlib), and
* the Bloch translation property `IsBlochFamily ψ`: `ψ_k(R + a, i) = e^{ik·a} ψ_k(R, i)`.
No Hamiltonian appears: whether the `ψ_k` are eigenvectors of a translation-invariant `H`
(lean_dft `QM.Finite.mulVec_blochWave`, BS-01) and whether the band is separated by a gap play
no role in the four algebraic statements below; "isolated" enters only as "one state per `k`".

**Results.**
1. `wannier_orthonormal`: the `w_R` are orthonormal (uses only orthonormality of `ψ`).
2. `wannier_translate`: `w_R(S + R, i) = w_0(S, i)` (uses only the Bloch property).
3. `wannierFourier_conjTranspose_mul`, `wannierFourier_mul_conjTranspose`: the transform matrix
   `U_{R,k} = N^{-1/2} e^{-ik·R}` is unitary; `bloch_eq_sum_wannier`: `ψ_k = Σ_R conj(U_{R,k}) w_R`;
   `span_wannier`: the two sets span the same subspace.
4. `gauge_orthonormal`, `isBlochFamily_gauge`: a gauge change keeps an orthonormal Bloch family;
   `wannier_gauge_eq`: the new Wannier functions are `Σ_{R'} V_{R,R'} w_{R'}` with
   `V = U · diag(e^{iφ(k)}) · Uᴴ`, and `gaugeMatrix_mem_unitaryGroup`: `V` is unitary.

For the explicit one-orbital plane-wave family, `wannier_planeWave` gives the single-site orbital.

**Not covered.** Localization of a general band. Exponential localization in the continuum needs a
smooth periodic gauge in the continuum Brillouin zone (Kohn 1959, BS-10; Brouder et al. 2007,
BS-16); maximally localized Wannier functions and the spread functional (BS-15); composite
bands with multiband (matrix-valued) gauge freedom; Wannier centres; the continuum limit
`N → ∞`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/WannierFunctions.lean` under the same names.

Catalogue id: BS-05.
-/

namespace Coelestis.SolidElectronic

open QM.Finite Finset Matrix
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m]

/-- **Bloch translation property.** `ψ_k(R + a, i) = e^{ik·a} ψ_k(R, i)` for every crystal
momentum `k`, lattice translation `a`, cell `R` and orbital `i`. -/
def IsBlochFamily (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) : Prop :=
  ∀ (k : AddChar G ℂ) (a R : G) (i : m), ψ k (R + a, i) = k a * ψ k (R, i)

variable (G) in
/-- The Wannier transform matrix `U_{R,k} = N^{-1/2} e^{-ik·R}`, with `N = |G|`. -/
noncomputable def wannierFourier : Matrix G (AddChar G ℂ) ℂ :=
  fun R k => blochNorm G * star (k R)

/-- **Wannier functions.** `w_R = N^{-1/2} Σ_k e^{-ik·R} ψ_k`. -/
noncomputable def wannier (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) (R : G) :
    EuclideanSpace ℂ (G × m) :=
  ∑ k, wannierFourier G R k • ψ k

/-- **Gauge change.** `ψ_k ↦ e^{iφ(k)} ψ_k` for a real phase `φ(k)`. -/
noncomputable def gauge (φ : AddChar G ℂ → ℝ) (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (k : AddChar G ℂ) : EuclideanSpace ℂ (G × m) :=
  Complex.exp (φ k * Complex.I) • ψ k

variable (G) in
/-- The matrix relating the Wannier functions of two gauges,
`V = U · diag(e^{iφ(k)}) · Uᴴ`, i.e. `V_{R,R'} = N^{-1} Σ_k e^{iφ(k)} e^{-ik·(R-R')}`. -/
noncomputable def gaugeMatrix (φ : AddChar G ℂ → ℝ) : Matrix G G ℂ :=
  wannierFourier G * diagonal (fun k => Complex.exp (φ k * Complex.I)) * (wannierFourier G)ᴴ

/-! ### Statements -/

/-- **(3a)** `Uᴴ U = 1`. -/
theorem wannierFourier_conjTranspose_mul :
    (wannierFourier G)ᴴ * wannierFourier G = 1 := by
  sorry

/-- **(3b)** `U Uᴴ = 1`. -/
theorem wannierFourier_mul_conjTranspose [DecidableEq G] :
    wannierFourier G * (wannierFourier G)ᴴ = 1 := by
  sorry

/-- **(1) Orthonormality.** If the Bloch states are orthonormal, so are the Wannier functions. -/
theorem wannier_orthonormal {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : Orthonormal ℂ ψ) : Orthonormal ℂ (wannier ψ) := by
  sorry

omit [Fintype m] in
/-- **(2) Lattice translates.** For a Bloch family, `w_R(S + R, i) = w_0(S, i)`: every Wannier
function is the translate of `w_0` by its lattice vector. -/
theorem wannier_translate {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) (R S : G) (i : m) :
    wannier ψ R (S + R, i) = wannier ψ 0 (S, i) := by
  sorry

omit [Fintype m] in
/-- **(3c) Inverse transform.** `ψ_k = Σ_R conj(U_{R,k}) w_R = N^{-1/2} Σ_R e^{ik·R} w_R`. -/
theorem bloch_eq_sum_wannier (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) (k : AddChar G ℂ) :
    ψ k = ∑ R, star (wannierFourier G R k) • wannier ψ R := by
  sorry

omit [Fintype m] in
/-- **(3d) Same band subspace.** The Wannier functions and the Bloch states span the same
subspace of `EuclideanSpace ℂ (G × m)`. -/
theorem span_wannier (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) :
    Submodule.span ℂ (Set.range (wannier ψ)) = Submodule.span ℂ (Set.range ψ) := by
  sorry

/-- **(4a)** A gauge change keeps the Bloch states orthonormal. -/
theorem gauge_orthonormal (φ : AddChar G ℂ → ℝ) {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : Orthonormal ℂ ψ) : Orthonormal ℂ (gauge φ ψ) := by
  sorry

omit [Fintype G] [Fintype m] in
/-- **(4b)** A gauge change keeps the Bloch translation property. -/
theorem isBlochFamily_gauge (φ : AddChar G ℂ → ℝ) {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) : IsBlochFamily (gauge φ ψ) := by
  sorry

/-- **(4c)** In every gauge the Wannier functions are orthonormal. -/
theorem wannier_gauge_orthonormal (φ : AddChar G ℂ → ℝ)
    {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hψ : Orthonormal ℂ ψ) :
    Orthonormal ℂ (wannier (gauge φ ψ)) := by
  sorry

omit [Fintype m] in
/-- **(4d)** In every gauge the Wannier functions are lattice translates. -/
theorem wannier_gauge_translate (φ : AddChar G ℂ → ℝ)
    {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hB : IsBlochFamily ψ) (R S : G) (i : m) :
    wannier (gauge φ ψ) R (S + R, i) = wannier (gauge φ ψ) 0 (S, i) := by
  sorry

omit [Fintype m] in
/-- **(4e)** The Wannier functions of the new gauge are a linear combination of the old ones,
`w'_R = Σ_{R'} V_{R,R'} w_{R'}` with `V = gaugeMatrix G φ`. -/
theorem wannier_gauge_eq (φ : AddChar G ℂ → ℝ) (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (R : G) :
    wannier (gauge φ ψ) R = ∑ R', gaugeMatrix G φ R R' • wannier ψ R' := by
  sorry

/-- **(4f)** The gauge transformation of the Wannier functions is unitary. -/
theorem gaugeMatrix_mem_unitaryGroup [DecidableEq G] (φ : AddChar G ℂ → ℝ) :
    gaugeMatrix G φ ∈ Matrix.unitaryGroup G ℂ := by
  sorry

/-- The plane-wave band on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeWave (k : AddChar G ℂ) : EuclideanSpace ℂ (G × Unit) :=
  WithLp.toLp 2 fun p => blochNorm G * k p.1

theorem planeWave_isBloch : IsBlochFamily (planeWave (G := G)) := by
  sorry

theorem planeWave_orthonormal : Orthonormal ℂ (planeWave (G := G)) := by
  sorry

/-- the Wannier functions of the plane-wave band are the site orbitals. -/
theorem wannier_planeWave [DecidableEq G] (R : G) :
    wannier (planeWave (G := G)) R = EuclideanSpace.single (R, ()) 1 := by
  sorry

/-- a constant gauge acts on the Wannier functions as a scalar phase. -/
theorem gaugeMatrix_const [DecidableEq G] (α : ℝ) :
    gaugeMatrix G (fun _ => α) = Complex.exp (α * Complex.I) • (1 : Matrix G G ℂ) := by
  sorry

end Coelestis.SolidElectronic
