import Coelestis.SolidElectronic.WannierCompositeLocalization
import Coelestis.SolidElectronic.WannierCompositeFrameCurvature

/-!
# BS-15 · Removing a globally framed subbundle

An orthogonal splitting of a smooth Bloch projector splits its trace
curvature. The mixed contributions from the two blocks cancel under the
trace. A globally periodic orthonormal subframe has zero trace flux, so
its orthogonal complement carries the whole flux of the original band.
If the subframe leaves a rank-one complement, the three-dimensional
rank-one criterion constructs the last column. This gives a conditional
construction of a continuous composite frame from three zero fluxes.

The partial global subframe is supplied. This argument does not establish
its existence for an arbitrary smooth projector. For the projector
curvature formula see Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402. For the bundle interpretation
see Panati, https://arxiv.org/abs/math-ph/0601034.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

private lemma wannier_trace_left_corner {ι : Type*} [Fintype ι]
    (A L : Matrix ι ι ℂ) (h : A * L = L) : Matrix.trace (L * A) = Matrix.trace L := by
  rw [Matrix.trace_mul_comm, h]

private lemma wannier_trace_split_block {ι : Type*} [Fintype ι]
    (A B X Y U V : Matrix ι ι ℂ)
    (hA : A * A = A) (hB : B * B = B) (hBA : B * A = 0)
    (hV : V * B + B * V = V) (hXU : X * B + A * U = 0) :
    Matrix.trace (A * ((X + U) * (Y + V))) =
      Matrix.trace (A * X * Y) - Matrix.trace (A * X * B * Y) := by
  let L := A * X - A * X * B
  have hL : A * (X + U) = L := by
    have hh : A * U = -(X * B) := eq_neg_of_add_eq_zero_right hXU
    have he := congrArg (fun W : Matrix ι ι ℂ => A * W) hh
    have hAU : A * U = -(A * X * B) := by
      simpa only [← Matrix.mul_assoc, hA, Matrix.mul_neg] using he
    rw [Matrix.mul_add, hAU]
    rfl
  have hAL : A * L = L := by
    dsimp only [L]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hA]
  have hLB : L * B = 0 := by
    dsimp only [L]
    rw [Matrix.sub_mul, Matrix.mul_assoc (A * X), hB, sub_self]
  have hVA : V * A = B * V * A := by
    have he := congrArg (fun W : Matrix ι ι ℂ => W * A) hV
    simpa only [Matrix.add_mul, Matrix.mul_assoc V B A, hBA, Matrix.mul_zero, zero_add] using he.symm
  have hKill : Matrix.trace (L * V) = 0 := by
    have hALV : A * (L * V) = L * V := by rw [← Matrix.mul_assoc, hAL]
    rw [← wannier_trace_left_corner A (L * V) hALV]
    have he : L * V * A = 0 := by
      calc
        _ = L * (V * A) := Matrix.mul_assoc _ _ _
        _ = (L * B) * V * A := by rw [hVA]; noncomm_ring
        _ = 0 := by simp only [hLB, Matrix.zero_mul]
    rw [he, Matrix.trace_zero]
  rw [← Matrix.mul_assoc, hL, Matrix.mul_add, Matrix.trace_add, hKill, add_zero]
  simp only [L, Matrix.sub_mul, Matrix.trace_sub]

private lemma wannier_trace_split_mixed {ι : Type*} [Fintype ι]
    (A B X Y U V : Matrix ι ι ℂ)
    (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0) (hBA : B * A = 0)
    (hU : U * B + B * U = U) (hV : V * B + B * V = V)
    (hXU : X * B + A * U = 0) (hVY : V * A + B * Y = 0) :
    Matrix.trace (A * X * B * Y) = Matrix.trace (B * V * A * U) := by
  have hAU : A * U = A * U * B := by
    have h := congrArg (fun W : Matrix ι ι ℂ => A * W) hU
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hAB, Matrix.zero_mul, add_zero] using h.symm
  have hVA : V * A = B * V * A := by
    have h := congrArg (fun W : Matrix ι ι ℂ => W * A) hV
    simpa only [Matrix.add_mul, Matrix.mul_assoc V B A, hBA, Matrix.mul_zero, zero_add] using h.symm
  have hAX : A * X * B = -(A * U * B) := by
    have h := congrArg (fun W : Matrix ι ι ℂ => A * W) (eq_neg_of_add_eq_zero_left hXU)
    simpa only [← Matrix.mul_assoc, hA, Matrix.mul_neg, ← hAU] using h
  have hBY : B * Y * A = -(B * V * A) := by
    have h := congrArg (fun W : Matrix ι ι ℂ => W * A) (eq_neg_of_add_eq_zero_right hVY)
    simpa only [Matrix.mul_assoc V A A, hA, Matrix.neg_mul, ← hVA] using h
  have hLeft : A * (A * X * B * Y) = A * X * B * Y := by
    simp only [← Matrix.mul_assoc, hA]
  calc
    _ = Matrix.trace ((A * X * B * Y) * A) := (wannier_trace_left_corner A _ hLeft).symm
    _ = Matrix.trace ((A * X * B) * (B * Y * A)) := by
      congr 1
      calc
        _ = (A * X * (B * B) * Y) * A := by rw [hB]
        _ = _ := by noncomm_ring
    _ = Matrix.trace ((A * U * B) * (B * V * A)) := by rw [hAX, hBY, neg_mul_neg]
    _ = Matrix.trace (A * ((U * B) * (B * V * A))) := by
      congr 1
      noncomm_ring
    _ = Matrix.trace (((U * B) * (B * V * A)) * A) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (U * (B * V * A)) := by
      congr 1
      calc
        _ = U * (B * B) * V * (A * A) := by noncomm_ring
        _ = _ := by rw [hB, hA]; noncomm_ring
    _ = _ := Matrix.trace_mul_comm _ _

/-- The projector trace of the derivative commutator is additive for an
orthogonal split, including the cancellation of the mixed terms. -/
theorem wannier_orthogonal_projector_curvature_trace_add {ι : Type*} [Fintype ι]
    (A B X Y U V : Matrix ι ι ℂ)
    (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0) (hBA : B * A = 0)
    (hX : X * A + A * X = X) (hY : Y * A + A * Y = Y)
    (hU : U * B + B * U = U) (hV : V * B + B * V = V)
    (hXU : X * B + A * U = 0) (hYV : Y * B + A * V = 0)
    (hUX : U * A + B * X = 0) (hVY : V * A + B * Y = 0) :
    Matrix.trace ((A + B) * ((X + U) * (Y + V) - (Y + V) * (X + U))) =
      Matrix.trace (A * (X * Y - Y * X)) + Matrix.trace (B * (U * V - V * U)) := by
  have h₁ := wannier_trace_split_block A B X Y U V hA hB hBA hV hXU
  have h₂ := wannier_trace_split_block A B Y X V U hA hB hBA hU hYV
  have h₃ := wannier_trace_split_block B A U V X Y hB hA hAB hY hUX
  have h₄ := wannier_trace_split_block B A V U Y X hB hA hAB hX hVY
  have h₅ := wannier_trace_split_mixed A B X Y U V hA hB hAB hBA hU hV hXU hVY
  have h₆ := wannier_trace_split_mixed A B Y X V U hA hB hAB hBA hV hU hYV hUX
  -- Keep the two directional commutator terms grouped until the block identities apply.
  calc
    _ = Matrix.trace (A * ((X + U) * (Y + V))) -
          Matrix.trace (A * ((Y + V) * (X + U))) +
        (Matrix.trace (B * ((U + X) * (V + Y))) -
          Matrix.trace (B * ((V + Y) * (U + X)))) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
      ring
    _ = _ := by
      rw [h₁, h₂, h₃, h₄, h₅, h₆]
      simp only [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
      ring


private theorem orthogonal_directional_mul (f g : (ℝ × ℝ) → ℂ) (k v : (ℝ × ℝ))
    (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    fderiv ℝ (fun q => f q * g q) k v =
      fderiv ℝ f k v * g k + f k * fderiv ℝ g k v := by
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem orthogonal_projector_derivative_mul {n : Type*} [Fintype n]
    (A : (ℝ × ℝ) → Matrix n n ℂ) (B : (ℝ × ℝ) → Matrix n n ℂ) (k v : (ℝ × ℝ))
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) k) :
    wannierProjectorDerivative (fun q => A q * B q) k v =
      wannierProjectorDerivative A k v * B k + A k * wannierProjectorDerivative B k v := by
  ext i j
  change fderiv ℝ (fun q => ∑ m, A q i m * B q m j) k v =
    (∑ m, fderiv ℝ (fun q => A q i m) k v * B k m j) +
      ∑ m, A k i m * fderiv ℝ (fun q => B q m j) k v
  let f (m : n) (q : (ℝ × ℝ)) := A q i m * B q m j
  have hf : ∀ m ∈ (Finset.univ : Finset n), DifferentiableAt ℝ (f m) k :=
    fun m _ => (hA i m).mul (hB m j)
  change fderiv ℝ (fun q => ∑ m, f m q) k v = _
  rw [fderiv_fun_sum hf, sum_apply]
  unfold f
  simp_rw [orthogonal_directional_mul _ _ k v (hA i _) (hB _ j), Finset.sum_add_distrib]

/-- The Berry trace curvature is additive for two smooth mutually orthogonal
projector families over a two-dimensional parameter plane. -/
theorem wannier_orthogonal_projector_curvature_add {ι : Type*} [Fintype ι]
    (A B : ℝ × ℝ → Matrix ι ι ℂ)
    (hDA : ∀ i j, Differentiable ℝ (fun p => A p i j))
    (hDB : ∀ i j, Differentiable ℝ (fun p => B p i j))
    (hA : ∀ p, A p * A p = A p) (hB : ∀ p, B p * B p = B p)
    (hAB : ∀ p, A p * B p = 0) (hBA : ∀ p, B p * A p = 0)
    (u v k : ℝ × ℝ) :
    wannierProjectorTraceCurvature (fun p => A p + B p) u v k =
      wannierProjectorTraceCurvature A u v k + wannierProjectorTraceCurvature B u v k := by
  let dA := wannierProjectorDerivative A k
  let dB := wannierProjectorDerivative B k
  have hDAA (w : ℝ × ℝ) : dA w * A k + A k * dA w = dA w := by
    have h := orthogonal_projector_derivative_mul A A k w (fun i j => hDA i j k) (fun i j => hDA i j k)
    rw [show (fun p => A p * A p) = A from funext hA] at h
    exact h.symm
  have hDBB (w : ℝ × ℝ) : dB w * B k + B k * dB w = dB w := by
    have h := orthogonal_projector_derivative_mul B B k w (fun i j => hDB i j k) (fun i j => hDB i j k)
    rw [show (fun p => B p * B p) = B from funext hB] at h
    exact h.symm
  have hZero (w : ℝ × ℝ) : wannierProjectorDerivative (fun _ : ℝ × ℝ => (0 : Matrix ι ι ℂ)) k w = 0 := by
    ext i j
    simp [wannierProjectorDerivative]
  have hDAB (w : ℝ × ℝ) : dA w * B k + A k * dB w = 0 := by
    have h := orthogonal_projector_derivative_mul A B k w (fun i j => hDA i j k) (fun i j => hDB i j k)
    rw [show (fun p => A p * B p) = fun _ => 0 from funext hAB, hZero] at h
    exact h.symm
  have hDBA (w : ℝ × ℝ) : dB w * A k + B k * dA w = 0 := by
    have h := orthogonal_projector_derivative_mul B A k w (fun i j => hDB i j k) (fun i j => hDA i j k)
    rw [show (fun p => B p * A p) = fun _ => 0 from funext hBA, hZero] at h
    exact h.symm
  have hAdd (w : ℝ × ℝ) : wannierProjectorDerivative (fun p => A p + B p) k w = dA w + dB w := by
    ext i j
    change fderiv ℝ (fun p => A p i j + B p i j) k w =
      fderiv ℝ (fun p => A p i j) k w + fderiv ℝ (fun p => B p i j) k w
    rw [fderiv_fun_add (hDA i j k) (hDB i j k), ContinuousLinearMap.add_apply]
  unfold wannierProjectorTraceCurvature
  rw [hAdd u, hAdd v]
  change (Matrix.trace ((A k + B k) * ((dA u + dB u) * (dA v + dB v) -
    (dA v + dB v) * (dA u + dB u)))).im = _
  rw [wannier_orthogonal_projector_curvature_trace_add _ _ _ _ _ _ (hA k) (hB k)
    (hAB k) (hBA k) (hDAA u) (hDAA v) (hDBB u) (hDBB v)
    (hDAB u) (hDAB v) (hDBA u) (hDBA v), Complex.add_im]

/-- Removing a framed subspace of dimension `r` from an orthogonal
projector of rank `r+1` leaves an orthogonal rank-one projector. -/
theorem wannier_orthogonal_rank_one_remainder {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (U : Matrix ι (Fin r) ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (hRank : P.rank = r + 1)
    (hU : Uᴴ * U = 1) (hFix : P * U = U) :
    let A := U * Uᴴ
    let B := P - A
    B.IsHermitian ∧ B * B = B ∧ B.rank = 1 ∧ A * B = 0 ∧ B * A = 0 := by
  let A := U * Uᴴ
  let B := P - A
  have hAA : A * A = A := by
    dsimp only [A]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hPA : P * A = A := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, hFix]
  have hAP : A * P = A := by
    have h : Uᴴ * P = Uᴴ := by
      have he := congrArg (fun W : Matrix ι (Fin r) ℂ => Wᴴ) hFix
      simpa only [Matrix.conjTranspose_mul, hP.eq] using he
    dsimp only [A]
    rw [Matrix.mul_assoc, h]
  have hAB : A * B = 0 := by
    dsimp only [B]
    rw [Matrix.mul_sub, hAP, hAA, sub_self]
  have hBA : B * A = 0 := by
    dsimp only [B]
    rw [Matrix.sub_mul, hPA, hAA, sub_self]
  have hPB : P * B = B := by
    dsimp only [B]
    rw [Matrix.mul_sub, hPP, hPA]
  have hBB : B * B = B := by
    change (P - A) * B = B
    rw [Matrix.sub_mul, hPB, hAB, sub_zero]
  have hBH : B.IsHermitian := by
    change (P - U * Uᴴ)ᴴ = _
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP.eq, B, A]
  have hRankA : A.rank = r := by
    have hAU : A * U = U := by
      dsimp only [A]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hRange : A.mulVecLin.range = U.mulVecLin.range := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨Uᴴ *ᵥ w, ?_⟩
        change U *ᵥ (Uᴴ *ᵥ w) = A *ᵥ w
        rw [mulVec_mulVec] <;> rfl
      · rintro ⟨w, rfl⟩
        refine ⟨U *ᵥ w, ?_⟩
        change A *ᵥ (U *ᵥ w) = U *ᵥ w
        rw [mulVec_mulVec, hAU]
    have hInv : Function.LeftInverse (fun y : ι → ℂ => Uᴴ *ᵥ y) U.mulVecLin := by
      intro w
      change Uᴴ *ᵥ (U *ᵥ w) = w
      rw [mulVec_mulVec, hU, one_mulVec]
    rw [← finrank_range_mulVecLin, hRange, LinearMap.finrank_range_of_inj hInv.injective,
      Module.finrank_pi, Fintype.card_fin]
  have hDisj : Disjoint A.mulVecLin.range B.mulVecLin.range := by
    apply Submodule.disjoint_def.mpr
    intro w hw hw'
    obtain ⟨x, hx⟩ := hw
    obtain ⟨y, hy⟩ := hw'
    change A *ᵥ x = w at hx
    change B *ᵥ y = w at hy
    have ha : A *ᵥ w = w := by rw [← hx, mulVec_mulVec, hAA]
    have hb : A *ᵥ w = 0 := by rw [← hy, mulVec_mulVec, hAB, zero_mulVec]
    exact ha.symm.trans hb
  have hSup : A.mulVecLin.range ⊔ B.mulVecLin.range = P.mulVecLin.range := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ⟨x, hx⟩, b, ⟨y, hy⟩, rfl⟩ := Submodule.mem_sup.mp hw
      change A *ᵥ x = a at hx
      change B *ᵥ y = b at hy
      refine ⟨a + b, ?_⟩
      change P *ᵥ (a + b) = _
      simp only [← hx, ← hy, mulVec_add, mulVec_mulVec, hPA, hPB]
    · rintro ⟨w, rfl⟩
      refine Submodule.mem_sup.mpr ⟨A *ᵥ w, ⟨w, rfl⟩, B *ᵥ w, ⟨w, rfl⟩, ?_⟩
      change A *ᵥ w + B *ᵥ w = P *ᵥ w
      rw [← Matrix.add_mulVec, show A + B = P by dsimp only [B]; abel]
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  rw [hSup, hDisj.eq_bot, finrank_bot, add_zero,
    finrank_range_mulVecLin, finrank_range_mulVecLin, finrank_range_mulVecLin, hRank, hRankA] at hDim
  have hRankB : B.rank = 1 := by
    have hd : r + 1 = r + B.rank := hDim
    omega
  exact ⟨hBH, hBB, hRankB, hAB, hBA⟩

private lemma orthogonal_projector_trace_integrable {ι : Type*} [Fintype ι]
    (F : ℝ × ℝ → Matrix ι ι ℂ)
    (hF : ∀ i j, ContDiff ℝ 2 (fun p => F p i j)) :
    IntegrableOn (wannierProjectorTraceCurvature F (1, 0) (0, 1))
      (Icc ((0, 0) : ℝ × ℝ) (1, 1)) := by
  have hd (w : ℝ × ℝ) (i j : ι) :
      Continuous (fun p => wannierProjectorDerivative F p w i j) := by
    change Continuous (fun p => fderiv ℝ (fun q => F q i j) p w)
    have hEval : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        fderiv ℝ (fun p => F p i j) q.1 q.2) :=
      (hF i j).continuous_fderiv_apply (by norm_num)
    have hArg : Continuous (fun p : ℝ × ℝ => (p, w)) :=
      continuous_id.prodMk continuous_const
    have hh := hEval.comp hArg
    change Continuous (fun p => fderiv ℝ (fun q => F q i j) p w) at hh
    exact hh
  have h : Continuous (wannierProjectorTraceCurvature F (1, 0) (0, 1)) := by
    unfold wannierProjectorTraceCurvature
    apply Complex.continuous_im.comp
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    apply continuous_finsetSum _ fun i _ => ?_
    apply continuous_finsetSum _ fun j _ => ?_
    apply (hF i j).continuous.mul
    apply Continuous.sub
    · exact continuous_finsetSum _ fun k _ => (hd (1, 0) j k).mul (hd (0, 1) k i)
    · exact continuous_finsetSum _ fun k _ => (hd (0, 1) j k).mul (hd (1, 0) k i)
  exact h.continuousOn.integrableOn_Icc

set_option maxHeartbeats 1000000 in
/-- The complementary line has the same integrated curvature as the
original projector when the removed columns form a smooth periodic frame. -/
theorem wannier_remainder_face_flux_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (U : ℝ × ℝ → Matrix ι (Fin r) ℂ)
    (hP : ContDiff ℝ 2 P) (hU : ContDiff ℝ 2 U)
    (hPH : ∀ p, (P p).IsHermitian) (hPP : ∀ p, P p * P p = P p)
    (hRank : ∀ p, (P p).rank = r + 1)
    (hUO : ∀ p, (U p)ᴴ * U p = 1) (hFix : ∀ p, P p * U p = U p)
    (hX : ∀ y, U (0, y) = U (1, y)) (hY : ∀ x, U (x, 0) = U (x, 1)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun p => P p - U p * (U p)ᴴ) (1, 0) (0, 1) k) =
    ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k := by
  let A (p : ℝ × ℝ) := U p * (U p)ᴴ
  let B (p : ℝ × ℝ) := P p - A p
  have hUE : ∀ i j, ContDiff ℝ 2 (fun p => U p i j) :=
    fun i j => (contDiff_pi.mp ((contDiff_pi.mp hU) i)) j
  have hPE : ∀ i j, ContDiff ℝ 2 (fun p => P p i j) :=
    fun i j => (contDiff_pi.mp ((contDiff_pi.mp hP) i)) j
  have hAE (i j : ι) : ContDiff ℝ 2 (fun p => A p i j) := by
    change ContDiff ℝ 2 (fun p => ∑ k, U p i k * conj (U p j k))
    exact ContDiff.sum fun k _ => (hUE i k).mul (Complex.conjCLE.contDiff.comp (hUE j k))
  have hBE (i j : ι) : ContDiff ℝ 2 (fun p => B p i j) := (hPE i j).sub (hAE i j)
  have hAA (p : ℝ × ℝ) : A p * A p = A p := by
    dsimp only [A]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U p)ᴴ (U p), hUO, Matrix.one_mul]
  have hBlock (p : ℝ × ℝ) := wannier_orthogonal_rank_one_remainder (P p) (U p)
    (hPH p) (hPP p) (hRank p) (hUO p) (hFix p)
  have hCurv (k : ℝ × ℝ) : wannierProjectorTraceCurvature P (1, 0) (0, 1) k =
      wannierProjectorTraceCurvature A (1, 0) (0, 1) k +
      wannierProjectorTraceCurvature B (1, 0) (0, 1) k := by
    have he : (fun p => A p + B p) = P := by
      funext p
      dsimp only [B]
      abel
    rw [← he]
    exact wannier_orthogonal_projector_curvature_add A B
      (fun i j => (hAE i j).differentiable (by norm_num))
      (fun i j => (hBE i j).differentiable (by norm_num)) hAA
      (fun p => (hBlock p).2.1) (fun p => (hBlock p).2.2.2.1) (fun p => (hBlock p).2.2.2.2)
      (1, 0) (0, 1) k
  have hAZero : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature A (1, 0) (0, 1) k) = 0 :=
    (wannier_composite_periodic_projector_flux_zero U (0, 0) (1, 1)
      (by norm_num [Prod.le_def]) hUE hUO hX hY).2
  change (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature B (1, 0) (0, 1) k) = _
  simp only [hCurv]
  rw [integral_add (orthogonal_projector_trace_integrable A hAE)
    (orthogonal_projector_trace_integrable B hBE), hAZero, zero_add]

/-- Quotient of the unit momentum coordinates onto the three-torus. -/
def wannierUnitThreeTorus (p : ℝ × (ℝ × ℝ)) :
    UnitAddCircle × (UnitAddCircle × UnitAddCircle) := (p.1, p.2.1, p.2.2)

/-- A smooth global orthonormal partial frame with a one-dimensional
complement extends to a continuous full frame if all three projector
trace fluxes vanish. -/
theorem wannier_composite_section_of_codimension_one {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (u : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin r) ℂ))
    (hu : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)))
    (hOrtho : ∀ p, (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1)
    (hFix : ∀ p, P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p))
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ),
      ∀ p, let V := v (wannierUnitThreeTorus p)
        Vᴴ * V = 1 ∧ P p * V = V := by
  classical
  let U (p : ℝ × (ℝ × ℝ)) := u (wannierUnitThreeTorus p)
  let A (p : ℝ × (ℝ × ℝ)) := U p * (U p)ᴴ
  let B (p : ℝ × (ℝ × ℝ)) := P p - A p
  have hUE (i : ι) (j : Fin r) : ContDiff ℝ 2 (fun p => U p i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp hu) i)) j
  have hPE (i j : ι) : ContDiff ℝ 2 (fun p => P p i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp hSmooth) i)) j
  have hBE (i j : ι) : ContDiff ℝ 2 (fun p => B p i j) := by
    apply (hPE i j).sub
    change ContDiff ℝ 2 (fun p => ∑ k, U p i k * conj (U p j k))
    exact ContDiff.sum fun k _ => (hUE i k).mul (Complex.conjCLE.contDiff.comp (hUE j k))
  have hBSmooth : ContDiff ℝ 2 B := contDiff_pi.mpr fun i => contDiff_pi.mpr (hBE i)
  have hBlock (p : ℝ × (ℝ × ℝ)) := wannier_orthogonal_rank_one_remainder (P p) (U p)
    (hHerm p) (hIdem p) (hRank p) (hOrtho p) (hFix p)
  have hQuot : Function.Periodic (fun x : ℝ => (x : UnitAddCircle)) 1 :=
    AddCircle.coe_add_period 1
  have hUX (y z : ℝ) : Function.Periodic (fun x => U (x, y, z)) 1 :=
    fun x => by simp only [U, wannierUnitThreeTorus, hQuot x]
  have hUY (x z : ℝ) : Function.Periodic (fun y => U (x, y, z)) 1 :=
    fun y => by simp only [U, wannierUnitThreeTorus, hQuot y]
  have hUZ (x y : ℝ) : Function.Periodic (fun z => U (x, y, z)) 1 :=
    fun z => by simp only [U, wannierUnitThreeTorus, hQuot z]
  have hBX (y z : ℝ) : Function.Periodic (fun x => B (x, y, z)) 1 :=
    fun x => by simp only [B, A, hPerX y z x, hUX y z x]
  have hBY (x z : ℝ) : Function.Periodic (fun y => B (x, y, z)) 1 :=
    fun y => by simp only [B, A, hPerY x z y, hUY x z y]
  have hBZ (x y : ℝ) : Function.Periodic (fun z => B (x, y, z)) 1 :=
    fun z => by simp only [B, A, hPerZ x y z, hUZ x y z]
  have h0 (h : ℝ × ℝ → ℝ × (ℝ × ℝ)) (hh : ContDiff ℝ 2 h)
      (hx : ∀ y, U (h (0, y)) = U (h (1, y))) (hy : ∀ x, U (h (x, 0)) = U (h (x, 1))) :
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p => B (h p)) (1, 0) (0, 1) k) =
      ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p => P (h p)) (1, 0) (0, 1) k :=
    wannier_remainder_face_flux_eq (P ∘ h) (U ∘ h) (hSmooth.comp hh) (hu.comp hh)
      (fun p => hHerm (h p)) (fun p => hIdem (h p)) (fun p => hRank (h p))
      (fun p => hOrtho (h p)) (fun p => hFix (h p)) hx hy
  let h₁ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (0, p)
  let h₂ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, p.2, 0)
  let h₃ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, 0, p.2)
  have hFluxB₁ := (h0 h₁ (contDiff_const.prodMk contDiff_id)
    (fun y => (hUY 0 y).eq.symm) (fun x => (hUZ 0 x).eq.symm)).trans hFluxX
  have hFluxB₂ := (h0 h₂ (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    (fun y => (hUX y 0).eq.symm) (fun x => (hUY x 0).eq.symm)).trans hFluxY
  have hFluxB₃ := (h0 h₃ (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    (fun y => (hUX 0 y).eq.symm) (fun x => (hUZ x 0).eq.symm)).trans hFluxZ
  obtain ⟨v, hv⟩ := (wannier_rank_one_three_dimensional_flux_zero_iff_unit_section B hBSmooth
    (fun p => (hBlock p).2.2.1) (fun p => (hBlock p).1)
    (fun p => (hBlock p).2.1) hBX hBY hBZ).mp ⟨hFluxB₁, hFluxB₂, hFluxB₃⟩
  let F (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) : Matrix ι (Fin (r + 1)) ℂ :=
    Matrix.of (fun i => Fin.cases (v q i) (fun j => u q i j))
  have hFCont : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (continuous_apply i).comp v.continuous
    · exact (continuous_apply k).comp ((continuous_apply i).comp u.continuous)
  have hFrac (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using (hQuot.zsmul ⌊x⌋).sub_eq x
  refine ⟨⟨F, hFCont⟩, ?_⟩
  intro p
  let q := wannierUnitThreeTorus p
  let x := Int.fract p.1
  let y := Int.fract p.2.1
  let z := Int.fract p.2.2
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hReduce : B (x, y, z) = B p := by
    calc
      _ = B (p.1, y, z) := by
        simpa only [x, Int.fract, zsmul_eq_mul, mul_one] using ((hBX y z).zsmul ⌊p.1⌋).sub_eq p.1
      _ = B (p.1, p.2.1, z) := by
        simpa only [y, Int.fract, zsmul_eq_mul, mul_one] using
          ((hBY p.1 z).zsmul ⌊p.2.1⌋).sub_eq p.2.1
      _ = _ := by
        simpa only [z, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
          ((hBZ p.1 p.2.1).zsmul ⌊p.2.2⌋).sub_eq p.2.2
  have hV : (∑ i, conj (v q i) * v q i) = 1 ∧ B p *ᵥ v q = v q := by
    have he := hv x hx y hy z hz
    dsimp only at he
    simpa only [hReduce, x, y, z, hFrac, q, wannierUnitThreeTorus] using he
  have hAz : A p *ᵥ v q = 0 := by
    rw [← hV.2, mulVec_mulVec, (hBlock p).2.2.2.1, zero_mulVec]
  have hVfix : P p *ᵥ v q = v q := by
    rw [← show A p + B p = P p by dsimp only [B]; abel, add_mulVec, hAz, hV.2, zero_add]
  have hAdj : (U p)ᴴ *ᵥ v q = 0 := by
    have he := congrArg (fun w => (U p)ᴴ *ᵥ w) hAz
    rw [mulVec_mulVec, show (U p)ᴴ * A p = (U p)ᴴ by
      dsimp only [A]; rw [← Matrix.mul_assoc, hOrtho p, Matrix.one_mul]] at he
    -- The left inverse of the partial frame annihilates the complement.
    change (U p)ᴴ *ᵥ v q = (U p)ᴴ *ᵥ 0 at he
    rwa [mulVec_zero] at he
  have hCross (j : Fin r) : (∑ i, conj (U p i j) * v q i) = 0 := by
    have he := congrFun hAdj j
    simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def, Pi.zero_apply] using he
  have hCross' (j : Fin r) : (∑ i, conj (v q i) * U p i j) = 0 := by
    simpa [map_sum, map_mul, mul_comm] using congrArg (starRingEnd ℂ) (hCross j)
  change (F q)ᴴ * F q = 1 ∧ P p * F q = F q
  constructor
  · ext i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using hV.1
      · have hNe : (0 : Fin (r + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
        simpa [F, U, q, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.one_apply_ne hNe] using hCross' b
    · refine Fin.cases ?_ (fun b => ?_) j
      · simpa [F, U, q, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.one_apply_ne (Fin.succ_ne_zero a)] using hCross a
      · have he := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) (hOrtho p)
        simpa [F, U, q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
  · ext i j
    refine Fin.cases ?_ (fun a => ?_) j
    · exact congrFun hVfix i
    · exact congrArg (fun M : Matrix ι (Fin r) ℂ => M i a) (hFix p)

/-- Under a compatible full holomorphic extension, the completed frame has
a common three-dimensional exponential Wannier bound. -/
theorem wannier_composite_localization_of_codimension_one {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (u : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin r) ℂ))
    (hu : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)))
    (hOrtho : ∀ p, (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1)
    (hFix : ∀ p, P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p))
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      P (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = H (fun j => x j)) :
    ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin (r + 1)) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (H (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  obtain ⟨v, hv⟩ := wannier_composite_section_of_codimension_one P hSmooth hRank hHerm hIdem
    hPerX hPerY hPerZ u hu hOrtho hFix hFluxX hFluxY hFluxZ
  let q (x : Fin 3 → ℝ) := (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi))
  let pack (z : UnitAddTorus (Fin 3)) := (z 0, z 1, z 2)
  have hPack : Continuous pack := (continuous_apply 0).prodMk
    ((continuous_apply 1).prodMk (continuous_apply 2))
  let U (i : ι) (j : Fin (r + 1)) : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨fun k => v (pack k) i j, (continuous_apply j).comp
      ((continuous_apply i).comp (v.continuous.comp hPack))⟩
  have hSeed (x : Fin 3 → ℝ) :
      Matrix.of (fun i j => U i j (wannierAngularTorus x)) = v (wannierUnitThreeTorus (q x)) := by
    ext i j
    rfl
  apply wannier_three_dimensional_composite_localization H U
    (fun x => by rw [← hCompat]; exact hIdem (q x))
    (fun x => by rw [← hCompat]; exact hHerm (q x))
    (fun x => by rw [← hCompat]; exact hRank (q x))
    (fun x => by rw [← hCompat, hSeed]; exact (hv (q x)).2)
    (fun x => by dsimp only; rw [hSeed]; exact (hv (q x)).1) hPer s hs hReal hHol

end Coelestis.SolidElectronic
