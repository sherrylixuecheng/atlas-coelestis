import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules (skeletal molecular-orbital model) (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): a borane or carborane cage with `n`
skeletal vertices adopts a closo deltahedral structure with `n + 1` skeletal electron pairs, a
nido structure (a closo deltahedron with one vertex missing) with `n + 2` pairs, and an arachno
structure (two vertices missing) with `n + 3` pairs. As a structural rule it is empirical and is
not formalized here.

**What is formalized (theoretical model).** The accepted molecular-orbital justification of the
closo count, in a Hückel-type form of the graph-theoretic (King–Rouvray) and tensor surface
harmonic (Stone) pictures. Each BH or CH vertex of a closo deltahedron with `n` vertices supplies
one inward-pointing radial orbital and two tangential orbitals, `3n` skeletal orbitals in all.
Energies are measured from the common Coulomb integral, so an orbital is *bonding* when its
energy is negative; `bondingCount H` counts the negative roots of the characteristic polynomial
of `H` with multiplicity (for a real symmetric `H` these are its negative eigenvalues).

Model hypotheses, each an explicit argument of the theorems below:
* radial block: the `n` radial orbitals interact pairwise with one resonance integral `β < 0`
  (complete graph `K_n`, all radial orbitals point at the cage centre); `n ≥ 2`;
* tangential block: a real symmetric `2n × 2n` matrix `T` with a pairing (chiral) symmetry,
  `S T S⁻¹ = -T` for some invertible `S` (Stone's pairing of the two tangential families of
  opposite parity), and no nonbonding tangential level (`det T ≠ 0`);
* no radial–tangential mixing: the skeletal Hamiltonian is block diagonal;
* closed shell: the skeletal electrons exactly fill the bonding levels, two per level;
* nido/arachno: Wade's parent hypothesis that a cage with `n` vertices derived from a closo
  parent with `n + k` vertices keeps the parent's skeletal bonding levels.

Derived: `K_n` has exactly one bonding radial level; a nonsingular chiral tangential block has
exactly half of its levels bonding; hence a closo cage has exactly `n + 1` bonding skeletal
levels, needs `2n + 2` skeletal electrons, and the all-boron cage is `BₙHₙ²⁻`; a cage obtained
by removing `k` vertices from a closo parent needs `n + k + 1` pairs (`n + 2` nido, `n + 3`
arachno). The concrete octahedral (`n = 6`) and icosahedral (`n = 12`) cases are checked in the
test file with a pairing tangential block.

Proof sketch: eigenvectors of the radial matrix satisfy `(λ + β)(λ - (n-1)β) = 0` and the trace
vanishes, which fixes the multiplicity of `(n-1)β` at one; the chiral symmetry gives
`charpoly (-T) = charpoly T`, so the eigenvalue multiset is symmetric under negation and has no
zero; block-diagonal characteristic polynomials multiply, so bonding counts add.

Not covered: why real clusters obey the model hypotheses (radial–tangential mixing, the size of
tangential overlaps, non-deltahedral or capped and fused cages, transition-metal fragments and
Mingos's PSEPT extensions); the geometric statement that a given electron count forces a given
cage shape; the derivation of the parent hypothesis for nido and arachno cages.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix Polynomial

/-- Number of bonding levels of a skeletal Hamiltonian `H` (energies measured from the Coulomb
integral): the negative roots of its characteristic polynomial, counted with multiplicity. -/
noncomputable def bondingCount {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) : ℕ :=
  H.charpoly.roots.countP (· < 0)

/-- Radial Hückel block of `n` inward-pointing orbitals: resonance integral `β` between every
pair of distinct vertices (complete graph `K_n`), zero on the diagonal. -/
noncomputable def radialHamiltonian (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  β • (Matrix.of (fun _ _ => (1 : ℝ)) - 1)

/-- Tangential block with the pairing (chiral) structure: two families of `n` tangential
orbitals coupled only across families through `B`. -/
def chiralTangential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- Valence electrons available for skeletal bonding in a borane or carborane cage with
`boron` BH and `carbon` CH vertices, `extraH` further hydrogens and overall charge `charge`,
after one two-electron exo B–H or C–H bond per vertex. -/
def skeletalElectrons (boron carbon extraH : ℕ) (charge : ℤ) : ℤ :=
  3 * (boron : ℤ) + 4 * (carbon : ℤ) + ((boron : ℤ) + (carbon : ℤ) + (extraH : ℤ)) -
    charge - 2 * ((boron : ℤ) + (carbon : ℤ))

/-- For a real symmetric Hamiltonian the bonding count is the number of negative eigenvalues. -/
theorem bondingCount_eq_card_eigenvalues_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hHerm : H.IsHermitian) :
    bondingCount H = (Finset.univ.filter fun i => hHerm.eigenvalues i < 0).card := by
  unfold bondingCount
  rw [hHerm.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
  simp [RCLike.ofReal_real_eq_id, Finset.card]

/-- Bonding counts add over decoupled (block-diagonal) Hamiltonians. -/
theorem bondingCount_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (R : Matrix ι ι ℝ) (T : Matrix κ κ ℝ) :
    bondingCount (Matrix.fromBlocks R 0 0 T) = bondingCount R + bondingCount T := by
  unfold bondingCount
  rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
    ((R.charpoly_monic.mul T.charpoly_monic).ne_zero), Multiset.countP_add]

private lemma ones_mul_ones (n : ℕ) :
    (Matrix.of (fun (_ _ : Fin n) => (1 : ℝ))) * Matrix.of (fun _ _ => (1 : ℝ)) =
      (n : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Every eigenvalue of the complete-graph radial block is `(n - 1)β` or `-β`. -/
theorem radial_eigenvalue_mem {n : ℕ} {β : ℝ}
    (hHerm : (radialHamiltonian n β).IsHermitian) (i : Fin n) :
    hHerm.eigenvalues i = ((n : ℝ) - 1) * β ∨ hHerm.eigenvalues i = -β := by
  set R := radialHamiltonian n β
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hAnn : (R + β • 1) * (R - (((n : ℝ) - 1) * β) • 1) = 0 := by
    have h1 : R + β • 1 = β • J := by
      simp [R, J, radialHamiltonian, smul_sub]
    have h2 : R - (((n : ℝ) - 1) * β) • 1 = β • J - ((n : ℝ) * β) • 1 := by
      simp only [R, J, radialHamiltonian, smul_sub]
      rw [sub_sub, ← add_smul]
      congr 2
      ring
    rw [h1, h2, mul_sub, smul_mul_smul_comm, ones_mul_ones, smul_mul_assoc, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, smul_smul, ← sub_smul]
    convert zero_smul ℝ J using 2
    ring
  set v := ⇑(hHerm.eigenvectorBasis i)
  set l := hHerm.eigenvalues i
  have hv : R *ᵥ v = l • v := hHerm.mulVec_eigenvectorBasis i
  have hne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
  have hzero : ((l + β) * (l - ((n : ℝ) - 1) * β)) • v = 0 := by
    have hApp := congrArg (fun M => M *ᵥ v) hAnn
    have e1 : (R - (((n : ℝ) - 1) * β) • 1) *ᵥ v = (l - ((n : ℝ) - 1) * β) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
    have e2 : (R + β • 1) *ᵥ v = (l + β) • v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, add_smul]
    simp only [← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, e2, Matrix.zero_mulVec,
      smul_smul] at hApp
    rw [mul_comm]
    exact hApp
  rcases smul_eq_zero.mp hzero with h | h
  · rcases mul_eq_zero.mp h with h | h
    · right; linarith
    · left; linarith
  · exact absurd h hne

/-- The radial block is real symmetric. -/
theorem radialHamiltonian_isHermitian (n : ℕ) (β : ℝ) :
    (radialHamiltonian n β).IsHermitian := by
  ext i j
  simp [radialHamiltonian, Matrix.one_apply, eq_comm]

/-- **Radial count.** With `β < 0` and at least two vertices, the complete-graph radial block has
exactly one bonding level. -/
theorem radial_one_bonding {n : ℕ} {β : ℝ} (hNeg : β < 0) (hTwo : 2 ≤ n) :
    bondingCount (radialHamiltonian n β) = 1 := by
  have hHerm := radialHamiltonian_isHermitian n β
  rw [bondingCount_eq_card_eigenvalues_neg hHerm]
  set l := hHerm.eigenvalues
  set a : ℝ := ((n : ℝ) - 1) * β
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hTwo
    linarith
  have ha : a < 0 := by
    have : 0 < (n : ℝ) - 1 := by linarith
    exact mul_neg_of_pos_of_neg this hNeg
  have hlt : ∀ i, l i < 0 → l i = a := by
    intro i hi
    rcases radial_eigenvalue_mem hHerm i with h | h
    · exact h
    · exfalso; change hHerm.eigenvalues i < 0 at hi; rw [h] at hi; linarith
  have hge : ∀ i, ¬ l i < 0 → l i = -β := by
    intro i hi
    rcases radial_eigenvalue_mem hHerm i with h | h
    · exfalso; exact hi (by change hHerm.eigenvalues i < 0; rw [h]; exact ha)
    · exact h
  have htr : ∑ i, l i = 0 := by
    have hT := hHerm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at hT
    rw [← hT]
    simp [radialHamiltonian, Matrix.trace]
  set k := (Finset.univ.filter fun i => l i < 0).card
  set m := (Finset.univ.filter fun i => ¬ l i < 0).card
  have hkm : k + m = n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => l i < 0) l
  rw [Finset.sum_congr rfl (fun i hi => hlt i (Finset.mem_filter.1 hi).2),
    Finset.sum_congr rfl (fun i hi => hge i (Finset.mem_filter.1 hi).2),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, htr] at hsplit
  have hkmR : (k : ℝ) + m = n := by exact_mod_cast hkm
  have hβ : β ≠ 0 := hNeg.ne
  have hkey : ((k : ℝ) * n - n) * β = 0 := by
    have : (m : ℝ) = n - k := by linarith
    simp only [a] at hsplit
    rw [this] at hsplit
    linarith [hsplit]
  have hnpos : (0 : ℝ) < n := by linarith
  have hk : (k : ℝ) = 1 := by
    rcases mul_eq_zero.mp hkey with h | h
    · have : ((k : ℝ) - 1) * n = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · exact absurd h hβ
  exact_mod_cast hk

open Unitary in
/-- **Tangential count.** A real symmetric matrix anticommuting with an invertible matrix (up to
conjugation) and with no zero eigenvalue has exactly half of its levels bonding. -/
theorem chiral_half_bonding {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix ι ι ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0) : 2 * bondingCount T = Fintype.card ι := by
  obtain ⟨S, hS⟩ := hChiral
  set l := hHerm.eigenvalues
  have hNegPoly : (-T).charpoly = ∏ i, (X - C (-(l i))) := by
    have hspec := hHerm.spectral_theorem
    have hNegSpec : -T = conjStarAlgAut ℝ _ hHerm.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ (-l))) := by
      conv_lhs => rw [hspec]
      rw [← map_neg]
      congr 1
      ext i j
      simp [Matrix.diagonal_apply, l]
      split_ifs <;> simp
    rw [hNegSpec, conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal]
  have hEq : (-T).charpoly = T.charpoly := by rw [← hS, charpoly_units_conj]
  have hRootsNeg : T.charpoly.roots = Finset.univ.val.map (fun i => -(l i)) := by
    rw [← hEq, hNegPoly, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, X_add_C_ne_zero])]
    simp
  have hRoots : T.charpoly.roots = Finset.univ.val.map l := by
    rw [hHerm.roots_charpoly_eq_eigenvalues]
    simp [RCLike.ofReal_real_eq_id]
    rfl
  have hNZ : ∀ i, l i ≠ 0 := by
    have hdet := hHerm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at hdet
    rw [hdet] at hNonsing
    exact fun i => (Finset.prod_ne_zero_iff.mp hNonsing) i (Finset.mem_univ _)
  have hNeg : bondingCount T = (Finset.univ.filter fun i => l i < 0).card := by
    unfold bondingCount
    rw [hRoots, Multiset.countP_map]
    rfl
  have hPos : bondingCount T = (Finset.univ.filter fun i => 0 < l i).card := by
    unfold bondingCount
    rw [hRootsNeg, Multiset.countP_map]
    simp only [neg_lt_zero]
    rfl
  have hTot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (p := fun i => l i < 0)
  rw [Finset.card_univ] at hTot
  have hc : (Finset.univ.filter fun i => ¬ l i < 0) = Finset.univ.filter fun i => 0 < l i := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h; exact lt_of_le_of_ne (not_lt.mp h) (hNZ i).symm
    · intro h; exact not_lt.mpr h.le
  rw [hc, ← hNeg, ← hPos] at hTot
  omega

/-- The pairing tangential block is real symmetric. -/
theorem chiralTangential_isHermitian {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (chiralTangential B).IsHermitian := by
  simp [chiralTangential, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose]

/-- The pairing tangential block anticommutes with the family grading `diag(1, -1)`. -/
theorem chiralTangential_chiral {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ S : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ,
      S.val * chiralTangential B * S.val⁻¹ = -chiralTangential B := by
  let S0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hSS : S0 * S0 = 1 := by
    simp [S0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  refine ⟨⟨S0, S0, hSS, hSS⟩, ?_⟩
  have hSinv : (S0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)⁻¹ = S0 :=
    Matrix.inv_eq_left_inv hSS
  change S0 * chiralTangential B * S0⁻¹ = -chiralTangential B
  rw [hSinv]
  simp [S0, chiralTangential, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

/-- A nonsingular coupling gives a nonsingular pairing tangential block. -/
theorem chiralTangential_det_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hDet : B.det ≠ 0) : (chiralTangential B).det ≠ 0 := by
  have hSq : chiralTangential B * chiralTangential B =
      Matrix.fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
    simp [chiralTangential, Matrix.fromBlocks_multiply]
  intro h0
  have hDetSq := congrArg Matrix.det hSq
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose] at hDetSq
  have h4 : B.det ^ 4 = 0 := by rw [hDetSq]; ring
  exact hDet (pow_eq_zero_iff (by norm_num) |>.mp h4)

/-- A pairing tangential block with nonsingular coupling has exactly `n` bonding levels out of
`2n`. -/
theorem chiralTangential_bonding {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hDet : B.det ≠ 0) :
    bondingCount (chiralTangential B) = n := by
  have h := chiral_half_bonding (chiralTangential_isHermitian B) (chiralTangential_chiral B)
    (chiralTangential_det_ne_zero B hDet)
  simp [Fintype.card_sum] at h
  omega

/-- **Closo count.** In the skeletal MO model a closo deltahedron with `n` vertices has exactly
`n + 1` bonding skeletal levels. -/
theorem closo_skeletal_pairs {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T) :
    bondingCount H = n + 1 := by
  have hT := chiral_half_bonding hHerm hChiral hNonsing
  rw [hDecoupled, bondingCount_fromBlocks, radial_one_bonding hNeg hTwo]
  omega

/-- **Closo electron count.** If the skeletal electrons of a BH/CH cage with `n` vertices exactly
fill the bonding levels of the closo skeletal model, there are `2n + 2` skeletal electrons. -/
theorem closo_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * (n : ℤ) + 2 := by
  rw [hClosedShell, closo_skeletal_pairs H T hNeg hTwo hCard hHerm hChiral hNonsing hDecoupled]
  push_cast
  ring

/-- **Closo boranes are dianions.** An all-BH closo cage `BₙHₙ^q` that fills exactly the bonding
skeletal levels has charge `q = -2`. -/
theorem closo_borane_dianion {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons n 0 0 charge = 2 * (bondingCount H : ℤ)) :
    charge = -2 := by
  have h := closo_electron_count H T n 0 0 charge hNeg hTwo hCard hHerm hChiral hNonsing
    hDecoupled hClosedShell
  simp only [skeletalElectrons] at h
  push_cast at h
  linarith

/-- **Parent-cage count (nido, arachno).** Under Wade's parent hypothesis, a cage with `n`
vertices whose skeletal levels are those of a closo parent with `n + k` vertices needs
`n + k + 1` skeletal electron pairs when it fills exactly the bonding levels. -/
theorem parent_cage_electron_count {n k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + k) ⊕ κ) (Fin (n + k) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + k) (hCard : Fintype.card κ = 2 * (n + k))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + k) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((boron + carbon : ℕ) + k + 1 : ℤ) := by
  rw [hClosedShell, closo_skeletal_pairs H T hNeg hTwo hCard hHerm hChiral hNonsing hParent,
    hVertices]
  push_cast
  ring

/-- **Nido count.** A cage with `n` vertices on a closo parent with `n + 1` vertices needs
`n + 2` skeletal electron pairs. -/
theorem nido_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 1) ⊕ κ) (Fin (n + 1) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 1) (hCard : Fintype.card κ = 2 * (n + 1))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 1) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 2) := by
  rw [parent_cage_electron_count H T boron carbon extraH charge hVertices hNeg hTwo hCard hHerm
    hChiral hNonsing hParent hClosedShell, hVertices]
  ring

/-- **Arachno count.** A cage with `n` vertices on a closo parent with `n + 2` vertices needs
`n + 3` skeletal electron pairs. -/
theorem arachno_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 2) ⊕ κ) (Fin (n + 2) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 2) (hCard : Fintype.card κ = 2 * (n + 2))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 2) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 3) := by
  rw [parent_cage_electron_count H T boron carbon extraH charge hVertices hNeg hTwo hCard hHerm
    hChiral hNonsing hParent hClosedShell, hVertices]
  ring

end Coelestis.Inorganic
