import QM.Finite.Bands.Bloch
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# BS-05 · Wannier functions of an isolated band (finite lattice)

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

/-! ### Proofs -/

/-- **(3a)** `Uᴴ U = 1`. -/
theorem wannierFourier_conjTranspose_mul :
    (wannierFourier G)ᴴ * wannierFourier G = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, conjTranspose_apply, wannierFourier, star_mul', star_star,
    Matrix.one_apply]
  calc ∑ R, star (blochNorm G) * k R * (blochNorm G * star (k' R))
      = star (blochNorm G) * blochNorm G * ∑ R, star (k' R) * k R := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_star_mul_addChar, blochNorm_sq]
        by_cases h : k = k'
        · subst h; simp [Fintype.card_ne_zero]
        · simp [h, Ne.symm h]

/-- **(3b)** `U Uᴴ = 1`. -/
theorem wannierFourier_mul_conjTranspose [DecidableEq G] :
    wannierFourier G * (wannierFourier G)ᴴ = 1 := by
  ext R R'
  simp only [Matrix.mul_apply, conjTranspose_apply, wannierFourier, star_mul', star_star,
    Matrix.one_apply]
  calc ∑ k : AddChar G ℂ, blochNorm G * star (k R) * (star (blochNorm G) * k R')
      = star (blochNorm G) * blochNorm G * ∑ k : AddChar G ℂ, k R' * star (k R) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_addChar_mul_star, blochNorm_sq]
        by_cases h : R = R'
        · subst h; simp [Fintype.card_ne_zero]
        · simp [h, Ne.symm h]

/-- **(1) Orthonormality.** If the Bloch states are orthonormal, so are the Wannier functions. -/
theorem wannier_orthonormal {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : Orthonormal ℂ ψ) : Orthonormal ℂ (wannier ψ) := by
  classical
  rw [orthonormal_iff_ite]
  intro R R'
  rw [wannier, wannier, hψ.inner_sum]
  have h := congrFun (congrFun (wannierFourier_mul_conjTranspose (G := G)) R') R
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  rw [show (∑ k, conj (wannierFourier G R k) * wannierFourier G R' k) =
      ∑ k, wannierFourier G R' k * star (wannierFourier G R k) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  by_cases hR : R = R'
  · simp [hR]
  · simp [hR, Ne.symm hR]

omit [Fintype m] in
/-- **(2) Lattice translates.** For a Bloch family, `w_R(S + R, i) = w_0(S, i)`: every Wannier
function is the translate of `w_0` by its lattice vector. -/
theorem wannier_translate {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) (R S : G) (i : m) :
    wannier ψ R (S + R, i) = wannier ψ 0 (S, i) := by
  simp only [wannier, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, wannierFourier, AddChar.map_zero_eq_one, star_one, mul_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : star (k R) * k R = 1 := by
    rw [show star (k R) = k (-R) by rw [AddChar.map_neg_eq_conj]; rfl,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [hB k R S i]
  calc blochNorm G * star (k R) * (k R * ψ k (S, i))
      = blochNorm G * (star (k R) * k R) * ψ k (S, i) := by ring
    _ = _ := by rw [hk, mul_one]

omit [Fintype m] in
/-- **(3c) Inverse transform.** `ψ_k = Σ_R conj(U_{R,k}) w_R = N^{-1/2} Σ_R e^{ik·R} w_R`. -/
theorem bloch_eq_sum_wannier (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) (k : AddChar G ℂ) :
    ψ k = ∑ R, star (wannierFourier G R k) • wannier ψ R := by
  simp only [wannier, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun k' _ => (Finset.sum_smul ..)]
  have h : ∀ k', ∑ R, star (wannierFourier G R k) * wannierFourier G R k' =
      (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) k k' := fun k' => by
    rw [← wannierFourier_conjTranspose_mul (G := G)]; simp [Matrix.mul_apply]
  simp only [h, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [Fintype m] in
/-- **(3d) Same band subspace.** The Wannier functions and the Bloch states span the same
subspace of `EuclideanSpace ℂ (G × m)`. -/
theorem span_wannier (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)) :
    Submodule.span ℂ (Set.range (wannier ψ)) = Submodule.span ℂ (Set.range ψ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [bloch_eq_sum_wannier ψ k]
    exact Submodule.sum_mem _ fun R _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, rfl⟩)

/-- **(4a)** A gauge change keeps the Bloch states orthonormal. -/
theorem gauge_orthonormal (φ : AddChar G ℂ → ℝ) {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hψ : Orthonormal ℂ ψ) : Orthonormal ℂ (gauge φ ψ) := by
  rw [orthonormal_iff_ite] at hψ ⊢
  intro k k'
  simp only [gauge, inner_smul_left, inner_smul_right, hψ k k']
  by_cases h : k = k'
  · subst h
    simp only [ite_true, mul_one]
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp
  · simp [h]

omit [Fintype G] [Fintype m] in
/-- **(4b)** A gauge change keeps the Bloch translation property. -/
theorem isBlochFamily_gauge (φ : AddChar G ℂ → ℝ) {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)}
    (hB : IsBlochFamily ψ) : IsBlochFamily (gauge φ ψ) := by
  intro k a R i
  simp only [gauge, PiLp.smul_apply, smul_eq_mul, hB k a R i]
  ring

/-- **(4c)** In every gauge the Wannier functions are orthonormal. -/
theorem wannier_gauge_orthonormal (φ : AddChar G ℂ → ℝ)
    {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hψ : Orthonormal ℂ ψ) :
    Orthonormal ℂ (wannier (gauge φ ψ)) :=
  wannier_orthonormal (gauge_orthonormal φ hψ)

omit [Fintype m] in
/-- **(4d)** In every gauge the Wannier functions are lattice translates. -/
theorem wannier_gauge_translate (φ : AddChar G ℂ → ℝ)
    {ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m)} (hB : IsBlochFamily ψ) (R S : G) (i : m) :
    wannier (gauge φ ψ) R (S + R, i) = wannier (gauge φ ψ) 0 (S, i) :=
  wannier_translate (isBlochFamily_gauge φ hB) R S i

omit [Fintype m] in
/-- **(4e)** The Wannier functions of the new gauge are a linear combination of the old ones,
`w'_R = Σ_{R'} V_{R,R'} w_{R'}` with `V = gaugeMatrix G φ`. -/
theorem wannier_gauge_eq (φ : AddChar G ℂ → ℝ) (ψ : AddChar G ℂ → EuclideanSpace ℂ (G × m))
    (R : G) :
    wannier (gauge φ ψ) R = ∑ R', gaugeMatrix G φ R R' • wannier ψ R' := by
  conv_lhs => rw [wannier]; simp only [gauge]
  conv_lhs => arg 2; ext k; rw [bloch_eq_sum_wannier ψ k]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [gaugeMatrix, Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **(4f)** The gauge transformation of the Wannier functions is unitary. -/
theorem gaugeMatrix_mem_unitaryGroup [DecidableEq G] (φ : AddChar G ℂ → ℝ) :
    gaugeMatrix G φ ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, gaugeMatrix]
  set U := wannierFourier G
  set D : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ :=
    diagonal (fun k => Complex.exp (φ k * Complex.I))
  have hD : D * Dᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    simp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc U * D * Uᴴ * (U * (Dᴴ * Uᴴ)) = U * D * (Uᴴ * U) * Dᴴ * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (D * Dᴴ) * Uᴴ := by
        rw [wannierFourier_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, wannierFourier_mul_conjTranspose]

/-- The plane-wave band on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeWave (k : AddChar G ℂ) : EuclideanSpace ℂ (G × Unit) :=
  WithLp.toLp 2 fun p => blochNorm G * k p.1

theorem planeWave_isBloch : IsBlochFamily (planeWave (G := G)) := by
  intro k a R i
  show blochNorm G * k (R + a) = k a * (blochNorm G * k R)
  rw [AddChar.map_add_eq_mul]; ring

theorem planeWave_orthonormal : Orthonormal ℂ (planeWave (G := G)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k k'
  have h := congrFun (congrFun (wannierFourier_conjTranspose_mul (G := G)) k') k
  simp only [Matrix.mul_apply, conjTranspose_apply, wannierFourier, star_mul', star_star,
    Matrix.one_apply] at h
  have hc : conj (blochNorm G) = blochNorm G := by
    rw [blochNorm, map_inv₀, Complex.conj_ofReal]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, planeWave, RCLike.inner_apply]
  refine (Finset.sum_congr rfl fun R _ => ?_).trans
    (h.trans (by by_cases hk : k = k' <;> simp [hk, Ne.symm]))
  simp only [Complex.star_def, map_mul, hc]

/-- the Wannier functions of the plane-wave band are the site orbitals. -/
theorem wannier_planeWave [DecidableEq G] (R : G) :
    wannier (planeWave (G := G)) R = EuclideanSpace.single (R, ()) 1 := by
  have hc : star (blochNorm G) = blochNorm G := by
    rw [blochNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext ⟨S, u⟩
  have hS := congrFun (congrFun (wannierFourier_mul_conjTranspose (G := G)) R) S
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, wannierFourier,
    star_mul', star_star, hc] at hS
  rw [PiLp.single_apply]
  simp only [wannier, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, planeWave, wannierFourier]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (hS.trans (by by_cases hRS : R = S <;> simp [hRS, Ne.symm, eq_comm]))
  ring

/-- a constant gauge acts on the Wannier functions as a scalar phase. -/
theorem gaugeMatrix_const [DecidableEq G] (α : ℝ) :
    gaugeMatrix G (fun _ => α) = Complex.exp (α * Complex.I) • (1 : Matrix G G ℂ) := by
  rw [gaugeMatrix, show (diagonal fun _ : AddChar G ℂ => Complex.exp (α * Complex.I)) =
      Complex.exp (α * Complex.I) • (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) by
    rw [← diagonal_one, ← diagonal_smul]; congr 1; funext; simp]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, wannierFourier_mul_conjTranspose]

end Coelestis.SolidElectronic
