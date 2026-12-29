import QuantumInfo.ForMathlib.HayataGroup.TraceInequality.JensenOperatorInequality
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-109 · Converse from the two-operator Hansen–Pedersen inequality

The imported two-operator contraction Jensen inequality implies operator
convexity on nonnegative spectra. Choose the two contractions to be scalar
square-root multiples of the identity. Their squared coefficients sum to
one and their compressed operators give the usual convex mixture.

The appended section proves the general `n`-term Jensen operator inequality
`f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ` with `Σ aᵢ* aᵢ = 1` on any interval, with no condition on
`f(0)` (QI-109.2, restoring QI-18).
-/

namespace Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

/-- Two-operator Jensen on nonnegative spectra implies operator convexity on that interval. -/
theorem jensen_two_operator_implies_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℝ → ℝ} (h : CondV (ℋ := H) f) :
    OperatorConvexOn (ℋ := H) (Set.Ici (0 : ℝ)) f := by
  intro A B t hA hB ht ht' hSpecA hSpecB
  let a := Real.sqrt (1 - t)
  let b := Real.sqrt t
  have ha : a ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht')
  have hb : b ^ 2 = t := Real.sq_sqrt ht
  let X := a • (1 : L H)
  let Y := b • (1 : L H)
  have hmul (c : ℝ) (K : L H) :
      star (c • (1 : L H)) * K * (c • (1 : L H)) = c ^ 2 • K := by
    simp [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  have hXY : star X * X + star Y * Y ≤ (1 : L H) := by
    dsimp [X, Y]
    rw [show star (a • (1 : L H)) * (a • (1 : L H)) =
        star (a • (1 : L H)) * (1 : L H) * (a • (1 : L H)) by rw [mul_one],
      show star (b • (1 : L H)) * (b • (1 : L H)) =
        star (b • (1 : L H)) * (1 : L H) * (b • (1 : L H)) by rw [mul_one],
      hmul, hmul, ha, hb, ← add_smul, sub_add_cancel, one_smul]
  simpa only [X, Y, hmul, ha, hb] using h hA hB hSpecA hSpecB hXY

end Coelestis.QuantumInformation

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Restoring QI-18: the `n`-term Jensen operator inequality (Hansen–Pedersen 2003)

Theory: for `f` operator convex and continuous on an interval `I`, self-adjoint `x₁, …, xₙ` with
spectra in `I`, and `a₁, …, aₙ` with `Σ aᵢ* aᵢ = 1`,
`f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ` in the Loewner order.

Setting: a nontrivial complex Hilbert space `H`; bounded operators `H →L[ℂ] H`; `f` applied by the
real continuous functional calculus `cfc`. `I` is any order-connected subset of `ℝ` (an interval of
any kind: open, closed, half-open, bounded or not). Operator convexity is Physlib's
`LownerHeinzTheorem.OperatorConvexOnAll I f`, required on every nontrivial complex Hilbert space of
the same universe as `H`. No condition on `f(0)` and no condition `0 ∈ I` is imposed.

Proof sketch: on `E = ℓ²(Fin (n+1), H)` let `U = [[0, a*],[a, 1 - a a*]]`, a self-adjoint unitary
(`dil_mul_dil`), and `Y = diag(x_{i₀}, x₁, …, xₙ)`. Then `f(U Y U) = U f(Y) U` and the `(0,0)` corner
of `U Y U` is `Σ aᵢ* xᵢ aᵢ`. Pinching `U Y U` to its diagonal by successive midpoint averages with the
sign flips `diag(±1)` (`pinch_chain`, each step one use of operator convexity on `E`) gives
`f(diag part) ≤ diag part of f(U Y U)`; compressing to coordinate `0` gives the inequality. Spectra
stay in `I` because every operator met is Loewner-bounded between `r, R ∈ I` (`Bnd`).

Catalogue: QI-18 (proposition QI-109.2), written by Claude Opus 5.5 medium; the host module's QI-109
proof keeps its author.
-/

set_option autoImplicit false


namespace Coelestis.QuantumInformation.JensenBlock

universe u

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `ℓ²` sum of `m` copies of `H`. -/
abbrev Blk (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ) : Type u :=
  PiLp 2 (fun _ : Fin m => H)

variable {m : ℕ}

/-- Coordinate projection. -/
private noncomputable def proj (i : Fin m) : Blk H m →L[ℂ] H := PiLp.proj 2 (fun _ : Fin m => H) i

/-- Coordinate injection. -/
private noncomputable def inj (i : Fin m) : H →L[ℂ] Blk H m :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin m => H) i

omit [CompleteSpace H] in
@[simp] lemma proj_apply (i : Fin m) (y : Blk H m) : proj i y = y i := rfl

omit [CompleteSpace H] in
lemma inj_apply (i k : Fin m) (h : H) : (inj i h : Blk H m) k = if k = i then h else 0 := by
  simp [inj, Pi.single_apply]

/-- An operator matrix acting on the `ℓ²` sum. -/
private noncomputable def blk (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : Blk H m →L[ℂ] Blk H m :=
  ∑ i, ∑ j, inj i ∘L M i j ∘L proj j

omit [CompleteSpace H] in
lemma blk_apply (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) (y : Blk H m) (i : Fin m) :
    (blk M y) i = ∑ j, M i j (y j) := by
  simp only [blk, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, proj_apply, WithLp.ofLp_sum, inj_apply]
  rw [Finset.sum_comm]
  simp

omit [CompleteSpace H] in
lemma blk_mul (M N : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : blk (M * N) = blk M * blk N := by
  ext y i
  simp only [ContinuousLinearMap.mul_apply, blk_apply, Matrix.mul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]

omit [CompleteSpace H] in
lemma blk_one : blk (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) = 1 := by
  ext y i
  simp only [blk_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj)]; rfl)
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
  rfl

omit [CompleteSpace H] in
lemma blk_add (M N : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : blk (M + N) = blk M + blk N := by
  ext y i
  simp [blk_apply, Finset.sum_add_distrib]

omit [CompleteSpace H] in
lemma blk_smul (r : ℝ) (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : blk (r • M) = r • blk M := by
  ext y i
  simp [blk_apply, Finset.smul_sum]

lemma blk_star (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : blk (star M) = star (blk M) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro y z
  simp only [PiLp.inner_apply, blk_apply, Matrix.star_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]


omit [CompleteSpace H] in
lemma blk_zero : blk (0 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) = 0 := by
  ext y i
  simp [blk_apply]

set_option synthInstance.maxHeartbeats 200000 in
omit [CompleteSpace H] in
lemma continuous_blk : Continuous (blk (H := H) (m := m)) := by
  unfold blk
  fun_prop

/-- Block-diagonal operators: a unital star-algebra homomorphism. -/
private noncomputable def diagHom : (Fin m → (H →L[ℂ] H)) →⋆ₐ[ℝ] (Blk H m →L[ℂ] Blk H m) where
  toFun x := blk (Matrix.diagonal x)
  map_one' := by
    show blk (Matrix.diagonal (fun _ => 1)) = 1
    rw [Matrix.diagonal_one, blk_one]
  map_mul' x y := by rw [← blk_mul, Matrix.diagonal_mul_diagonal]; rfl
  map_zero' := by
    show blk (Matrix.diagonal (fun _ => 0)) = 0
    rw [Matrix.diagonal_zero, blk_zero]
  map_add' x y := by rw [← blk_add, Matrix.diagonal_add]; rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← blk_one, ← blk_smul]
    congr 1
    ext i j : 2
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  map_star' x := by
    rw [← blk_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

lemma diagHom_apply (x : Fin m → (H →L[ℂ] H)) : diagHom (H := H) (m := m) x = blk (Matrix.diagonal x) := rfl

lemma continuous_diagHom : Continuous (diagHom (H := H) (m := m)) := by
  have : (diagHom (H := H) (m := m) : (Fin m → (H →L[ℂ] H)) → _) =
      blk ∘ Matrix.diagonal := rfl
  rw [this]
  exact continuous_blk.comp (continuous_id.matrix_diagonal)

set_option synthInstance.maxHeartbeats 400000 in
noncomputable local instance instPiCFC :
    ContinuousFunctionalCalculus ℝ (Fin m → (H →L[ℂ] H)) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma cfc_diagHom (f : ℝ → ℝ) (x : Fin m → (H →L[ℂ] H)) (hx : ∀ i, IsSelfAdjoint (x i))
    (hf : ContinuousOn f (⋃ i, spectrum ℝ (x i))) :
    cfc f (diagHom (H := H) (m := m) x) = diagHom (H := H) (m := m) (fun i => cfc f (x i)) := by
  have hxs : IsSelfAdjoint x := by
    rw [IsSelfAdjoint]; funext i; exact hx i
  rw [← cfc_map_pi (S := ℝ) f x hf hxs hx]
  exact (StarAlgHom.map_cfc diagHom f x (by rwa [Pi.spectrum_eq]) continuous_diagHom hxs
    (hxs.map diagHom)).symm

/-- Conjugating by a unitary commutes with the continuous functional calculus. -/
lemma cfc_unitary_conj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : ℝ → ℝ) (U : A) (hU : U ∈ unitary A) (a : A) (ha : IsSelfAdjoint a)
    (hf : ContinuousOn f (spectrum ℝ a)) :
    cfc f (star U * a * U) = star U * cfc f a * U := by
  let u : unitary A := ⟨U, hU⟩
  show cfc f (star (u : A) * a * u) = star (u : A) * cfc f a * u
  let φ : A →⋆ₐ[ℝ] A := (Unitary.conjStarAlgAut ℝ A (star u)).toStarAlgHom
  have hφ : Continuous φ := by
    have h1 : Continuous (fun x : A => (star u : A) * x * (u : A)) := by fun_prop
    have hEq : (fun x : A => φ x) = (fun x : A => (star u : A) * x * (u : A)) := by
      funext x
      simp [φ, Unitary.conjStarAlgAut_apply, mul_assoc]
    simpa [hEq] using h1
  have hmap := StarAlgHom.map_cfc (φ := φ) (f := f) (a := a) (hf := hf) (hφ := hφ) (ha := ha)
    (hφa := ha.map φ)
  simpa [φ, Unitary.conjStarAlgAut_apply, mul_assoc] using hmap.symm

lemma adjoint_inj (i : Fin m) : ContinuousLinearMap.adjoint (inj i : H →L[ℂ] Blk H m) = proj i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y h
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [inj_apply]
  · intro k _ hk
    simp [inj_apply, hk]
  · simp

omit [CompleteSpace H] in
lemma proj_comp_blk_comp_inj (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) (i j : Fin m) :
    proj i ∘L blk M ∘L inj j = M i j := by
  ext h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, proj_apply, blk_apply,
    Finset.sum_eq_single j]
  · simp [inj_apply]
  · intro k _ hk
    simp [inj_apply, hk]
  · simp

/-- Compression to one coordinate is monotone in the Loewner order. -/
lemma compress_mono {T T' : Blk H m →L[ℂ] Blk H m} (hT : T ≤ T') (i : Fin m) :
    proj i ∘L T ∘L inj i ≤ proj i ∘L T' ∘L inj i := by
  rw [ContinuousLinearMap.le_def] at hT ⊢
  have := hT.adjoint_conj (inj i : H →L[ℂ] Blk H m)
  rw [adjoint_inj] at this
  convert this using 1
  simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

omit [CompleteSpace H] in
lemma compress_algebraMap (r : ℝ) (i : Fin m) :
    proj i ∘L (algebraMap ℝ (Blk H m →L[ℂ] Blk H m) r) ∘L inj i = algebraMap ℝ (H →L[ℂ] H) r := by
  ext h
  simp [Algebra.algebraMap_eq_smul_one, inj_apply]


section Bounds

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Two-sided Loewner bounds `r ≤ a ≤ R`. -/
private def Bnd (r R : ℝ) (a : A) : Prop := algebraMap ℝ A r ≤ a ∧ a ≤ algebraMap ℝ A R

lemma Bnd.isSelfAdjoint {r R : ℝ} {a : A} (h : Bnd r R a) : IsSelfAdjoint a := by
  have h0 : IsSelfAdjoint (a - algebraMap ℝ A r) := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h.1)
  have hc : IsSelfAdjoint (algebraMap ℝ A r) := by
    first
    | exact IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all r)
    | exact (IsSelfAdjoint.all r).algebraMap A
  simpa using h0.add hc

lemma Bnd.spectrum_subset {r R : ℝ} {a : A} (h : Bnd r R a) : spectrum ℝ a ⊆ Set.Icc r R :=
  fun x hx => ⟨(algebraMap_le_iff_le_spectrum (ha := h.isSelfAdjoint)).mp h.1 x hx,
    (le_algebraMap_iff_spectrum_le (ha := h.isSelfAdjoint)).mp h.2 x hx⟩

lemma Bnd.spectrum_subset_of_ordConnected {r R : ℝ} {a : A} {I : Set ℝ} (hI : I.OrdConnected)
    (hr : r ∈ I) (hR : R ∈ I) (h : Bnd r R a) : spectrum ℝ a ⊆ I :=
  h.spectrum_subset.trans (hI.out hr hR)

lemma Bnd.conj {r R : ℝ} {a : A} (h : Bnd r R a) (u : A) (hu : star u * u = 1) :
    Bnd r R (star u * a * u) := by
  have hc : ∀ c : ℝ, star u * algebraMap ℝ A c * u = algebraMap ℝ A c := fun c => by
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, hu, one_mul]
  exact ⟨(hc r) ▸ star_left_conjugate_le_conjugate h.1 u,
    (hc R) ▸ star_left_conjugate_le_conjugate h.2 u⟩

lemma Bnd.half {r R : ℝ} {a b : A} (ha : Bnd r R a) (hb : Bnd r R b) :
    Bnd r R ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) := by
  have hc : ∀ c : ℝ, algebraMap ℝ A c =
      (1 - (1 / 2 : ℝ)) • algebraMap ℝ A c + (1 / 2 : ℝ) • algebraMap ℝ A c := fun c => by
    rw [← add_smul]; norm_num
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpos' : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [hc r]
    exact add_le_add (smul_le_smul_of_nonneg_left ha.1 hpos') (smul_le_smul_of_nonneg_left hb.1 hpos)
  · rw [hc R]
    exact add_le_add (smul_le_smul_of_nonneg_left ha.2 hpos') (smul_le_smul_of_nonneg_left hb.2 hpos)

lemma exists_bnd [Nontrivial A] {a : A} (ha : IsSelfAdjoint a) {I : Set ℝ}
    (hs : spectrum ℝ a ⊆ I) : ∃ r ∈ I, ∃ R ∈ I, Bnd r R a := by
  have hne := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) a ha
  have hK := ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a
  refine ⟨sInf (spectrum ℝ a), hs (hK.sInf_mem hne), sSup (spectrum ℝ a), hs (hK.sSup_mem hne),
    ?_, ?_⟩
  · exact (algebraMap_le_iff_le_spectrum (ha := ha)).mpr
      (fun x hx => csInf_le hK.bddBelow hx)
  · exact (le_algebraMap_iff_spectrum_le (ha := ha)).mpr
      (fun x hx => le_csSup hK.bddAbove hx)

lemma Bnd.widen {r R r' R' : ℝ} {a : A} (h : Bnd r R a) (hr : r' ≤ r) (hR : R ≤ R') :
    Bnd r' R' a := by
  have key : ∀ {s t : ℝ}, s ≤ t → algebraMap ℝ A s ≤ algebraMap ℝ A t := fun hst => by
    rw [← sub_nonneg, ← map_sub, Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg (sub_nonneg.mpr hst) zero_le_one
  exact ⟨(key hr).trans h.1, h.2.trans (key hR)⟩

lemma smul_mono_of_nonneg {a b : A} (h : a ≤ b) {c : ℝ} (hc : 0 ≤ c) : c • a ≤ c • b :=
  smul_le_smul_of_nonneg_left h hc

end Bounds

lemma Bnd.diag {r R : ℝ} {x : Fin m → (H →L[ℂ] H)} (h : ∀ i, Bnd r R (x i)) :
    Bnd r R (diagHom (H := H) (m := m) x) := by
  have hc : ∀ c : ℝ, diagHom (H := H) (m := m) (algebraMap ℝ _ c) =
      algebraMap ℝ (Blk H m →L[ℂ] Blk H m) c := fun c => AlgHomClass.commutes _ c
  refine ⟨?_, ?_⟩
  · rw [← hc r]
    exact OrderHomClass.mono _ (fun i => (h i).1)
  · rw [← hc R]
    exact OrderHomClass.mono _ (fun i => (h i).2)

lemma Bnd.compress {r R : ℝ} {T : Blk H m →L[ℂ] Blk H m} (h : Bnd r R T) (i : Fin m) :
    Bnd r R (proj i ∘L T ∘L inj i) := by
  refine ⟨?_, ?_⟩
  · rw [← compress_algebraMap r i]; exact compress_mono h.1 i
  · rw [← compress_algebraMap R i]; exact compress_mono h.2 i


/-- Sign vector flipping coordinate `j`. -/
private noncomputable def sgn (j : Fin m) : Fin m → (H →L[ℂ] H) := fun i => if i = j then -1 else 1

lemma star_sgn (j : Fin m) : star (sgn (H := H) j) = sgn j := by
  funext i
  by_cases h : i = j <;> simp [sgn, h]

omit [CompleteSpace H] in
lemma sgn_mul_sgn (j : Fin m) : sgn (H := H) j * sgn j = 1 := by
  funext i
  by_cases h : i = j <;> simp [sgn, h]

/-- Entries outside the diagonal in the rows or columns `< k` are set to zero. -/
private def kill (k : ℕ) (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : Matrix (Fin m) (Fin m) (H →L[ℂ] H) :=
  Matrix.of fun i l => if i ≠ l ∧ (i.val < k ∨ l.val < k) then 0 else M i l

omit [CompleteSpace H] in
lemma kill_zero (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) : kill 0 M = M := by
  ext i l : 2
  simp [kill]

omit [CompleteSpace H] in
lemma kill_m (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) :
    kill m M = Matrix.diagonal (fun i => M i i) := by
  ext i l : 2
  by_cases h : i = l
  · subst h; simp [kill]
  · simp [kill, h]

lemma kill_succ (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) (k : ℕ) (hk : k < m) :
    (1 - (1 / 2 : ℝ)) • kill k M + (1 / 2 : ℝ) •
      (Matrix.diagonal (star (sgn ⟨k, hk⟩)) * kill k M * Matrix.diagonal (sgn ⟨k, hk⟩)) =
      kill (k + 1) M := by
  ext i l : 2
  rw [star_sgn]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, kill,
    Matrix.of_apply, sgn, Fin.ext_iff]
  by_cases hil : i = l
  · subst hil
    simp only [ne_eq, not_true_eq_false, false_and, if_false]
    split_ifs <;> first | module | (simp; done) | (simp; module)
  · have hne : i.val ≠ l.val := fun h => hil (Fin.ext h)
    simp only [ne_eq, hil, not_false_eq_true, true_and]
    split_ifs <;> first | omega | module | (simp; done) | (simp; module)

/-- The flip unitary. -/
private noncomputable def flip (j : Fin m) : Blk H m →L[ℂ] Blk H m := diagHom (H := H) (m := m) (sgn j)

lemma star_flip (j : Fin m) : star (flip (H := H) j) = flip j := by
  rw [flip, ← map_star, star_sgn]

lemma flip_mul_flip (j : Fin m) : flip (H := H) j * flip j = 1 := by
  rw [flip, ← map_mul, sgn_mul_sgn, map_one]

lemma flip_conj_blk (j : Fin m) (N : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) :
    star (flip (H := H) j) * blk N * flip j =
      blk (Matrix.diagonal (star (sgn j)) * N * Matrix.diagonal (sgn j)) := by
  rw [blk_mul, blk_mul, ← diagHom_apply, ← diagHom_apply, map_star]
  rfl

lemma pinch_blk (M : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) (k : ℕ) (hk : k < m) :
    (1 - (1 / 2 : ℝ)) • blk (kill k M) + (1 / 2 : ℝ) •
      (star (flip (H := H) ⟨k, hk⟩) * blk (kill k M) * flip ⟨k, hk⟩) = blk (kill (k + 1) M) := by
  rw [flip_conj_blk, ← blk_smul, ← blk_smul, ← blk_add, kill_succ]


/-- Successive pinchings by the coordinate flips: Jensen's inequality for the diagonal part. -/
lemma pinch_chain [Nontrivial (Blk H m)] {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hCont : ContinuousOn f I)
    (hConv : LownerHeinzTheorem.OperatorConvexOn (ℋ := Blk H m) I f)
    {r R : ℝ} (hr : r ∈ I) (hR : R ∈ I)
    (Z W : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) (hZ : Bnd r R (blk Z))
    (hW : cfc f (blk Z) = blk W) :
    ∀ k ≤ m, Bnd r R (blk (kill k Z)) ∧ cfc f (blk (kill k Z)) ≤ blk (kill k W) := by
  unfold LownerHeinzTheorem.OperatorConvexOn LownerHeinzCore.OperatorConvexOn at hConv
  intro k
  induction k with
  | zero =>
    intro _
    rw [kill_zero, kill_zero]
    exact ⟨hZ, hW.le⟩
  | succ k ih =>
    intro hk
    obtain ⟨hB, hC⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : k < m := hk
    set T := blk (kill k Z) with hT
    set S : Blk H m →L[ℂ] Blk H m := flip ⟨k, hlt⟩ with hSdef
    have hS : star S * S = 1 := by rw [hSdef, star_flip, flip_mul_flip]
    have hS' : S * star S = 1 := by rw [hSdef, star_flip, flip_mul_flip]
    have hB' : Bnd r R (star S * T * S) := hB.conj S hS
    rw [← pinch_blk Z k hlt, ← pinch_blk W k hlt]
    refine ⟨hB.half hB', ?_⟩
    have hU : S ∈ unitary (Blk H m →L[ℂ] Blk H m) := Unitary.mem_iff.mpr ⟨hS, hS'⟩
    have hConj : cfc f (star S * T * S) = star S * cfc f T * S :=
      cfc_unitary_conj f S hU T hB.isSelfAdjoint
        (hCont.mono (hB.spectrum_subset_of_ordConnected hI hr hR))
    have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hpos' : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
    calc cfc f ((1 - (1 / 2 : ℝ)) • T + (1 / 2 : ℝ) • (star S * T * S))
        ≤ (1 - (1 / 2 : ℝ)) • cfc f T + (1 / 2 : ℝ) • cfc f (star S * T * S) :=
          hConv hB.isSelfAdjoint hB'.isSelfAdjoint hpos (by norm_num)
            (hB.spectrum_subset_of_ordConnected hI hr hR)
            (hB'.spectrum_subset_of_ordConnected hI hr hR)
      _ = (1 - (1 / 2 : ℝ)) • cfc f T + (1 / 2 : ℝ) • (star S * cfc f T * S) := by rw [hConj]
      _ ≤ (1 - (1 / 2 : ℝ)) • blk (kill k W) + (1 / 2 : ℝ) • (star S * blk (kill k W) * S) :=
          add_le_add (smul_mono_of_nonneg hC hpos')
            (smul_mono_of_nonneg (star_left_conjugate_le_conjugate hC S) hpos)


section Dilation

variable {n : ℕ}

/-- The self-adjoint unitary dilation `[[0, V*], [V, 1 - V V*]]` of the column isometry
`V = (a₀, …, aₙ₋₁)ᵀ`, as an operator matrix indexed by `Fin (n + 1)`. -/
private noncomputable def dil (a : Fin n → (H →L[ℂ] H)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (H →L[ℂ] H) :=
  Matrix.of fun i l =>
    Fin.cases (motive := fun _ => H →L[ℂ] H)
      (Fin.cases (motive := fun _ => H →L[ℂ] H) 0 (fun l' => star (a l')) l)
      (fun i' => Fin.cases (motive := fun _ => H →L[ℂ] H) (a i')
        (fun l' => (if i' = l' then 1 else 0) - a i' * star (a l')) l) i

lemma star_dil (a : Fin n → (H →L[ℂ] H)) : star (dil a) = dil a := by
  ext i l : 2
  rw [Matrix.star_apply]
  cases i using Fin.cases <;> cases l using Fin.cases
  · simp [dil]
  · simp [dil]
  · simp [dil]
  · rename_i i l
    simp only [dil, Matrix.of_apply, Fin.cases_succ, star_sub, star_mul, star_star]
    by_cases h : i = l
    · subst h; simp
    · simp [h, Ne.symm h]

lemma dil_mul_dil (a : Fin n → (H →L[ℂ] H)) (hUnital : ∑ i, star (a i) * a i = 1) :
    dil a * dil a = 1 := by
  have hL : ∀ l, ∑ j, star (a j) * (a j * star (a l)) = star (a l) := fun l => by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hUnital, one_mul]
  have hR : ∀ i, ∑ j, (a i * star (a j)) * a j = a i := fun i => by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, hUnital, mul_one]
  have hM : ∀ i l, ∑ j, (a i * star (a j)) * (a j * star (a l)) = a i * star (a l) := fun i l => by
    have : ∀ j, (a i * star (a j)) * (a j * star (a l)) = a i * (star (a j) * a j) * star (a l) :=
      fun j => by noncomm_ring
    simp_rw [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hUnital, mul_one]
  ext i l : 2
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases l using Fin.cases
  · simp [dil, hUnital]
  · rename_i l
    simp only [dil, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hL, sub_self, Matrix.one_apply_ne (Fin.succ_ne_zero l).symm]
  · rename_i i
    simp only [dil, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, hR, sub_self, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  · rename_i i l
    simp only [dil, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hM, Matrix.one_apply,
      Fin.succ_inj]
    by_cases h : i = l
    · subst h; simp
    · simp [h]

lemma dil_conj_corner (a : Fin n → (H →L[ℂ] H)) (y : Fin (n + 1) → (H →L[ℂ] H)) :
    (dil a * Matrix.diagonal y * dil a) 0 0 = ∑ j, star (a j) * y j.succ * a j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [dil, Matrix.mul_diagonal]

end Dilation

end Coelestis.QuantumInformation.JensenBlock

namespace Coelestis.QuantumInformation

open JensenBlock

universe u

/-- **Hansen–Pedersen Jensen operator inequality, `n`-term unital form.** On a complex Hilbert
space `H`, let `f` be continuous and operator convex on an interval `I` (on every Hilbert space of
the same universe), let `x₁, …, xₙ` be self-adjoint with spectra in `I`, and let
`a₁, …, aₙ` satisfy `Σ aᵢ* aᵢ = 1`. Then `f(Σ aᵢ* xᵢ aᵢ) ≤ Σ aᵢ* f(xᵢ) aᵢ`. No condition on
`f(0)` is imposed. -/
theorem jensen_operator_inequality_finite_sum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {I : Set ℝ}
    (hInterval : I.OrdConnected) {f : ℝ → ℝ}
    (hConvex : LownerHeinzTheorem.OperatorConvexOnAll.{u} I f) (hCont : ContinuousOn f I)
    {n : ℕ} (x a : Fin n → (H →L[ℂ] H)) (hSelfAdjoint : ∀ i, IsSelfAdjoint (x i))
    (hSpectrum : ∀ i, spectrum ℝ (x i) ⊆ I) (hUnital : ∑ i, star (a i) * a i = 1) :
    cfc f (∑ i, star (a i) * x i * a i) ≤ ∑ i, star (a i) * cfc f (x i) * a i := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hUnital
      exact absurd hUnital zero_ne_one
    · exact h
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  choose rr hrr RR hRR hB using fun i => exists_bnd (hSelfAdjoint i) (hSpectrum i)
  set r := Finset.univ.inf' hne rr with hrdef
  set R := Finset.univ.sup' hne RR with hRdef
  have hr : r ∈ I := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne rr
    rw [hrdef, hi]; exact hrr i
  have hR : R ∈ I := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne RR
    rw [hRdef, hi]; exact hRR i
  have hBx : ∀ i, Bnd r R (x i) := fun i =>
    (hB i).widen (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_sup' _ (Finset.mem_univ i))
  let y : Fin (n + 1) → (H →L[ℂ] H) := Fin.cases (motive := fun _ => H →L[ℂ] H) (x i₀) x
  have hBy : ∀ k, Bnd r R (y k) := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [y] using hBx i₀
    · simpa [y] using hBx j
  set U : Blk H (n + 1) →L[ℂ] Blk H (n + 1) := blk (dil a) with hUdef
  have hUs : star U = U := by rw [hUdef, ← blk_star, star_dil]
  have hUU : star U * U = 1 := by rw [hUs, hUdef, ← blk_mul, dil_mul_dil a hUnital, blk_one]
  have hUU' : U * star U = 1 := by rw [hUs, hUdef, ← blk_mul, dil_mul_dil a hUnital, blk_one]
  have hUmem : U ∈ unitary (Blk H (n + 1) →L[ℂ] Blk H (n + 1)) := Unitary.mem_iff.mpr ⟨hUU, hUU'⟩
  set Z := dil a * Matrix.diagonal y * dil a with hZdef
  have hZblk : blk Z = star U * diagHom (H := H) (m := n + 1) y * U := by
    rw [hUs, hUdef, diagHom_apply, ← blk_mul, ← blk_mul]
  have hBdiag : Bnd r R (diagHom (H := H) (m := n + 1) y) := Bnd.diag hBy
  have hBZ : Bnd r R (blk Z) := hZblk ▸ hBdiag.conj U hUU
  have hContUnion : ContinuousOn f (⋃ k, spectrum ℝ (y k)) :=
    hCont.mono (Set.iUnion_subset fun k =>
      (hBy k).spectrum_subset_of_ordConnected hInterval hr hR)
  set W := dil a * Matrix.diagonal (fun k => cfc f (y k)) * dil a with hWdef
  have hW : cfc f (blk Z) = blk W := by
    rw [hZblk, cfc_unitary_conj f U hUmem _ hBdiag.isSelfAdjoint
      (hCont.mono (hBdiag.spectrum_subset_of_ordConnected hInterval hr hR)),
      cfc_diagHom f y (fun k => (hBy k).isSelfAdjoint) hContUnion, hUs, hUdef, diagHom_apply,
      ← blk_mul, ← blk_mul]
  have hConv : LownerHeinzTheorem.OperatorConvexOn (ℋ := Blk H (n + 1)) I f := hConvex
  obtain ⟨_, hCk⟩ := pinch_chain hInterval hCont hConv hr hR Z W hBZ hW (n + 1) le_rfl
  rw [kill_m, kill_m] at hCk
  have hBz : ∀ k, Bnd r R (Z k k) := fun k => by
    have := hBZ.compress k
    rwa [proj_comp_blk_comp_inj] at this
  rw [← diagHom_apply, ← diagHom_apply, cfc_diagHom f (fun k => Z k k)
    (fun k => (hBz k).isSelfAdjoint)
    (hCont.mono (Set.iUnion_subset fun k =>
      (hBz k).spectrum_subset_of_ordConnected hInterval hr hR))] at hCk
  have hCorner := compress_mono hCk 0
  rw [diagHom_apply, diagHom_apply, proj_comp_blk_comp_inj, proj_comp_blk_comp_inj,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hCorner
  have hZ0 : Z 0 0 = ∑ j, star (a j) * x j * a j := by
    rw [hZdef, dil_conj_corner]
    rfl
  have hW0 : W 0 0 = ∑ j, star (a j) * cfc f (x j) * a j := by
    rw [hWdef, dil_conj_corner]
    rfl
  rw [hZ0, hW0] at hCorner
  exact hCorner

end Coelestis.QuantumInformation
