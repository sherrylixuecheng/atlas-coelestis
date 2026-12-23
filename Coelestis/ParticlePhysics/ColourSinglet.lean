import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PhyslibAlpha.Mathematics.LeviCivita.Basic

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports PhyslibAlpha.Mathematics.LeviCivita.Basic. -/
/-!
# PP-07 · Colour-singlet states: SU(3) singlets in `q q̄` and `qqq` (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/ColourSinglet.lean`, under the
same names. Catalogue id PP-07.

**Proof sketch.**
* `q q̄` pairing: `Σᵢ (Uq)ᵢ conj((Uq̄)ᵢ) = star q̄ ⬝ᵥ (Uᴴ U) q`, and unitarity is `Uᴴ U = 1`.
* `ε` weight: physlib's `sum_leviCivitaSymbol_mul_prod` (contracting the Levi-Civita symbol
  against the rows of `U` selected by `(a, b, c)` gives `det U · ε_{abc}`), with the sum over
  index functions `Fin 3 → Fin 3` rewritten as a triple sum. The column form follows from `Uᵀ`.
  Since `ε_{012} = 1`, `det U · ε = ε` forces `det U = 1`.
* Uniqueness: four explicit real `SU(3)` elements suffice. The sign flips `diag(−1, −1, 1)` and
  `diag(−1, 1, −1)` multiply a component `T_{abc}` (resp. `M_{ab}`) by `±1` according to how many
  indices equal each label; together they kill every component with a repeated colour (resp. every
  off-diagonal `M_{ab}`). The signed swaps of colours `0 ↔ 1` and `1 ↔ 2` (each with one extra sign
  so that `det = 1`) relate the six components with distinct colours by the sign of the
  permutation (resp. equate the diagonal entries). So `T = T_{012} ε` and `M = M_{00} · 1`.
  Conversely `ε` and `1` are invariant by the results above.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-- The colour Levi-Civita symbol `ε_{ijk}` on three colour labels, as a complex number:
`ε_{012} = 1`, it changes sign under exchange of two labels and vanishes when two labels agree.
It is physlib's `leviCivitaSymbol` of the index triple `(i, j, k)`, cast from `ℤ` to `ℂ`. -/
def colourEpsilon (i j k : Fin 3) : ℂ := ((leviCivitaSymbol ![i, j, k] : ℤ) : ℂ)

/-- The action `U ⊗ U ⊗ U` of a `3 × 3` colour matrix on a three-quark colour tensor `T_{ijk}`
(the colour amplitude of `q^i q^j q^k`): `(U·T)_{abc} = Σ_{ijk} U_{ai} U_{bj} U_{ck} T_{ijk}`. -/
def colourTripleAct (U : Matrix (Fin 3) (Fin 3) ℂ) (T : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun a b c => ∑ i, ∑ j, ∑ k, U a i * U b j * U c k * T i j k

/-- The colour symbol as a determinant of Kronecker deltas, for evaluation. -/
lemma colourEpsilon_eq_det (i j k : Fin 3) :
    colourEpsilon i j k
      = (Matrix.of fun r s : Fin 3 => if ![i, j, k] r = s then (1 : ℂ) else 0).det :=
  cast_leviCivitaSymbol _

/-- A sum over index functions `Fin 3 → Fin 3` is a triple sum. -/
private lemma colour_sum_fin_three_arrow {M : Type*} [AddCommMonoid M] (F : (Fin 3 → Fin 3) → M) :
    ∑ g : Fin 3 → Fin 3, F g = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  rw [show (∑ g : Fin 3 → Fin 3, F g)
      = ∑ p : Fin 3 × Fin 3 × Fin 3, F ![p.1, p.2.1, p.2.2] from
        Fintype.sum_equiv
          { toFun := fun d => (d 0, d 1, d 2)
            invFun := fun p => ![p.1, p.2.1, p.2.2]
            left_inv := fun d => by funext i; fin_cases i <;> rfl
            right_inv := fun p => by simp } _ _ fun d => by
          congr 1
          funext i
          fin_cases i <;> rfl]
  simp only [Fintype.sum_prod_type]

theorem colourTripleAct_epsilon (U : Matrix (Fin 3) (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = U.det • colourEpsilon := by
  funext a b c
  have h := sum_leviCivitaSymbol_mul_prod (R := ℂ) U ![a, b, c]
  rw [colour_sum_fin_three_arrow] at h
  simp only [Fin.prod_univ_three] at h
  simp only [colourTripleAct, Pi.smul_apply, smul_eq_mul, colourEpsilon]
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  simp
  ring

/-- A signed permutation matrix: row `a` has the single entry `s a` in column `π a`. -/
def colourSignedPerm (s : Fin 3 → ℂ) (π : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a i => if i = π a then s a else 0

lemma colourTripleAct_signedPerm (s : Fin 3 → ℂ) (π : Fin 3 → Fin 3)
    (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (a b c : Fin 3) :
    colourTripleAct (colourSignedPerm s π) T a b c = s a * s b * s c * T (π a) (π b) (π c) := by
  simp [colourTripleAct, colourSignedPerm, ite_mul, mul_ite, Finset.sum_ite_eq']

lemma colourSignedPerm_mul_star (s : Fin 3 → ℂ) (π : Fin 3 → Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    (colourSignedPerm s π * M * star (colourSignedPerm s π)) a b
      = s a * star (s b) * M (π a) (π b) := by
  simp [colourSignedPerm, Matrix.mul_apply, Matrix.star_apply, ite_mul, mul_ite, Finset.sum_ite_eq',
    apply_ite star]
  ring

/-- Swap of colours `0 ↔ 1` with colour `2` negated, so that `det = 1`. -/
def colourSwap01 : Matrix (Fin 3) (Fin 3) ℂ := colourSignedPerm ![1, 1, -1] ![1, 0, 2]
/-- Swap of colours `1 ↔ 2` with colour `0` negated, so that `det = 1`. -/
private def colourSwap12 : Matrix (Fin 3) (Fin 3) ℂ := colourSignedPerm ![-1, 1, 1] ![0, 2, 1]
/-- The sign flip `diag(−1, −1, 1)`. -/
private def colourSignFlip01 : Matrix (Fin 3) (Fin 3) ℂ := colourSignedPerm ![-1, -1, 1] ![0, 1, 2]
/-- The sign flip `diag(−1, 1, −1)`. -/
private def colourSignFlip02 : Matrix (Fin 3) (Fin 3) ℂ := colourSignedPerm ![-1, 1, -1] ![0, 1, 2]

private lemma colour_mem_SU3_of {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * star U = 1) (hdet : U.det = 1) :
    U ∈ specialUnitaryGroup (Fin 3) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr hU, hdet⟩

lemma colourSwap01_mem : colourSwap01 ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine colour_mem_SU3_of ?_ ?_
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [colourSwap01, colourSignedPerm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · rw [det_fin_three]; simp [colourSwap01, colourSignedPerm]
private lemma colourSwap12_mem : colourSwap12 ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine colour_mem_SU3_of ?_ ?_
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [colourSwap12, colourSignedPerm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · rw [det_fin_three]; simp [colourSwap12, colourSignedPerm]
private lemma colourSignFlip01_mem : colourSignFlip01 ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine colour_mem_SU3_of ?_ ?_
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [colourSignFlip01, colourSignedPerm, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.star_apply]
  · rw [det_fin_three]; simp [colourSignFlip01, colourSignedPerm]
private lemma colourSignFlip02_mem : colourSignFlip02 ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine colour_mem_SU3_of ?_ ?_
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [colourSignFlip02, colourSignedPerm, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.star_apply]
  · rw [det_fin_three]; simp [colourSignFlip02, colourSignedPerm]

theorem colourTriple_invariant_iff (T : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T) ↔
      ∃ z : ℂ, T = z • colourEpsilon := by
  constructor
  · intro hT
    have key : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ a b c,
        colourTripleAct U T a b c = T a b c := fun U hU a b c => by rw [hT U hU]
    have e1 := key colourSignFlip01 colourSignFlip01_mem
    have e2 := key colourSignFlip02 colourSignFlip02_mem
    have p1 := key colourSwap01 colourSwap01_mem
    have p2 := key colourSwap12 colourSwap12_mem
    simp only [colourSignFlip01, colourSignFlip02, colourSwap01, colourSwap12,
      colourTripleAct_signedPerm] at e1 e2 p1 p2
    refine ⟨T 0 1 2, ?_⟩
    have h102 : T 1 0 2 = -T 0 1 2 := by
      have := p1 0 1 2; simp at this; linear_combination -this
    have h021 : T 0 2 1 = -T 0 1 2 := by
      have := p2 0 1 2; simp at this; linear_combination -this
    have h120 : T 1 2 0 = T 0 1 2 := by
      have := p1 0 2 1; simp at this; linear_combination -this - h021
    have h201 : T 2 0 1 = T 0 1 2 := by
      have := p2 1 0 2; simp at this; linear_combination -this - h102
    have h210 : T 2 1 0 = -T 0 1 2 := by
      have := p2 1 2 0; simp at this; linear_combination -this - h120
    funext a b c
    have h1 := e1 a b c
    have h2 := e2 a b c
    simp only [Pi.smul_apply, smul_eq_mul, colourEpsilon_eq_det, det_fin_three]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 ⊢ <;>
      first
      | assumption
      | (linear_combination (-1/2 : ℂ) * h1)
      | (linear_combination (-1/2 : ℂ) * h2)
  · rintro ⟨z, rfl⟩ U hU
    funext a b c
    have h := congrFun (congrFun (congrFun (colourTripleAct_epsilon U) a) b) c
    rw [(mem_specialUnitaryGroup_iff.mp hU).2, one_smul] at h
    simp only [colourTripleAct, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

theorem colourPairing_unitary {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (q qbar : Fin 3 → ℂ) :
    ∑ i, (U *ᵥ q) i * star ((U *ᵥ qbar) i) = ∑ i, q i * star (qbar i) := by
  have h1 : ∀ x y : Fin 3 → ℂ, ∑ i, x i * star (y i) = star y ⬝ᵥ x := fun x y => by
    simp [dotProduct, mul_comm]
  rw [h1, h1, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, (mem_unitaryGroup_iff'.mp hU), vecMul_one]

theorem colourMeson_invariant_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, U * M * star U = M) ↔ ∃ z : ℂ, M = z • 1 := by
  constructor
  · intro hM
    have key : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ a b,
        (U * M * star U) a b = M a b := fun U hU a b => by rw [hM U hU]
    have e1 := key colourSignFlip01 colourSignFlip01_mem
    have e2 := key colourSignFlip02 colourSignFlip02_mem
    have p1 := key colourSwap01 colourSwap01_mem
    have p2 := key colourSwap12 colourSwap12_mem
    simp only [colourSignFlip01, colourSignFlip02, colourSwap01, colourSwap12,
      colourSignedPerm_mul_star] at e1 e2 p1 p2
    refine ⟨M 0 0, ?_⟩
    have h11 : M 1 1 = M 0 0 := by
      have := p1 0 0; simp at this; exact this
    have h22 : M 2 2 = M 0 0 := by
      have := p2 1 1; simp at this; rw [this, h11]
    ext a b
    have h1 := e1 a b
    have h2 := e2 a b
    fin_cases a <;> fin_cases b <;> simp at h1 h2 ⊢ <;>
      first
      | assumption
      | (linear_combination (-1/2 : ℂ) * h1)
      | (linear_combination (-1/2 : ℂ) * h2)
  · rintro ⟨z, rfl⟩ U hU
    rw [mul_smul_comm, mul_one, smul_mul_assoc,
      mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hU).1]

theorem colourEpsilon_ne_zero : colourEpsilon ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h 0) 1) 2
  rw [colourEpsilon_eq_det, det_fin_three] at this
  simp at this

theorem colourTripleAct_epsilon_eq_self_iff (U : Matrix (Fin 3) (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = colourEpsilon ↔ U.det = 1 := by
  rw [colourTripleAct_epsilon]
  constructor
  · intro h
    have h' := congrFun (congrFun (congrFun h 0) 1) 2
    have h012 : colourEpsilon 0 1 2 = 1 := by rw [colourEpsilon_eq_det, det_fin_three]; simp
    simpa [h012] using h'
  · intro h; rw [h, one_smul]

theorem colourEpsilon_invariant_iff_special {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = colourEpsilon ↔ U ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [colourTripleAct_epsilon_eq_self_iff, mem_specialUnitaryGroup_iff]
  exact ⟨fun h => ⟨hU, h⟩, fun h => h.2⟩

theorem colourEpsilon_contract_columns (U : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3) :
    ∑ i, ∑ j, ∑ k, colourEpsilon i j k * U i a * U j b * U k c = U.det * colourEpsilon a b c := by
  have h := congrFun (congrFun (congrFun (colourTripleAct_epsilon Uᵀ) a) b) c
  rw [det_transpose] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [colourTripleAct, transpose_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => by ring

theorem colourInvariants_eq_span :
    {T : Fin 3 → Fin 3 → Fin 3 → ℂ |
        ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T}
      = (Submodule.span ℂ {colourEpsilon} : Set (Fin 3 → Fin 3 → Fin 3 → ℂ)) := by
  ext T
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton,
    colourTriple_invariant_iff]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

theorem finrank_colourInvariants :
    Module.finrank ℂ (Submodule.span ℂ {T : Fin 3 → Fin 3 → Fin 3 → ℂ |
        ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T}) = 1 := by
  rw [colourInvariants_eq_span, Submodule.span_eq]
  exact finrank_span_singleton colourEpsilon_ne_zero

end Coelestis.ParticlePhysics
