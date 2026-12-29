import Coelestis.CondensedMatter.TKNNFermiProjectorAssembly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NoncommRing

/-!
# CD-12 · Fermi projector regularity and TKNN quantization

For a finite-dimensional smooth Hermitian Bloch family, a Fermi energy
outside the spectrum at each momentum defines a smooth occupied projector.
The gap is at the Fermi energy, with arbitrary degeneracies in either
sector. The argument uses the positive square root of the square of the
shifted Hamiltonian and the invertible Sylvester derivative of squaring.

On the Brillouin square a finite subdivision of the radial contraction
transports a fixed occupied orthonormal frame through nearby projectors.
The polar factor of the intertwining map gives each unitary transport.
Periodic opposite-edge Hamiltonian values then yield the integer Chern
integral and quantize the interband Kubo conductance.
-/

set_option autoImplicit false
open Filter Set Coelestis.SolidElectronic
open scoped Ring Matrix MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sylvester_injective {S : Matrix ι ι ℂ} (hS : S.PosDef) :
    Function.Injective (fun X : Matrix ι ι ℂ => S * X + X * S) := by
  let U := (Unitary.conjStarAlgAut ℂ _ (star hS.isHermitian.eigenvectorUnitary))
  let d (i : ι) : ℂ := (hS.isHermitian.eigenvalues i : ℝ)
  have hD : U S = Matrix.diagonal d := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  intro X Y hXY
  apply U.injective
  have h := congrArg U hXY
  simp only [map_add, map_mul, hD] at h
  ext i j
  have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  have hd : d i + d j ≠ 0 := by
    rw [show d i + d j = ((hS.isHermitian.eigenvalues i + hS.isHermitian.eigenvalues j : ℝ) : ℂ) by
      simp [d]]
    exact Complex.ofReal_ne_zero.mpr (add_pos (hS.eigenvalues_pos i) (hS.eigenvalues_pos j)).ne'
  apply mul_left_cancel₀ hd
  linear_combination hij

private lemma matrix_sqrt_comp_contDiffAt {n : WithTop ℕ∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → Matrix ι ι ℂ} {k : E}
    (hB : (B k).PosDef) (hSmoothB : ContDiffAt ℝ n B k)
    (hNonneg : ∀ᶠ x in 𝓝 k, 0 ≤ B x) :
    ContDiffAt ℝ n (fun x => CFC.sqrt (B x)) k := by
  let S := CFC.sqrt (B k)
  have hS : S.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt (B k) hB.isStrictlyPositive)
  let T := Matrix ι ι ℂ
  let D : T →L[ℝ] T := ContinuousLinearMap.mul ℝ T S + (ContinuousLinearMap.mul ℝ T).flip S
  have hD (X : T) : D X = S * X + X * S := rfl
  let L : T ≃L[ℝ] T :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap (by
      intro X Y h
      exact sylvester_injective hS ((hD X).symm.trans (h.trans (hD Y))))).toContinuousLinearEquiv
  have hDeriv : HasFDerivAt (fun X : T => X * X) (L : T →L[ℝ] T) S := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) S).mul' (hasFDerivAt_id (𝕜 := ℝ) S)
    have hEq : (L : T →L[ℝ] T) =
        id S • ContinuousLinearMap.id ℝ T +
          MulOpposite.op (id S) • ContinuousLinearMap.id ℝ T := by
      ext1 X
      rfl
    rw [hEq]
    exact h
  have hSmooth : ContDiffAt ℝ (n ⊔ 1) (fun X : T => X * X) S :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hn : (n ⊔ 1) ≠ 0 := by positivity
  have hSquare : S * S = B k := CFC.sqrt_mul_sqrt_self (B k) hB.posSemidef.nonneg
  let e := hSmooth.toOpenPartialHomeomorph _ hDeriv hn
  have hSource : S ∈ e.source := hSmooth.mem_toOpenPartialHomeomorph_source hDeriv hn
  have hC : ContinuousAt (fun x => CFC.sqrt (B x)) k :=
    (CFC.continuousOn_sqrt _ hB.posSemidef.nonneg).tendsto.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨hSmoothB.continuousAt, hNonneg⟩
  have hInv : ContDiffAt ℝ n (hSmooth.localInverse hDeriv hn) (B k) := by
    rw [← hSquare]
    exact (hSmooth.to_localInverse hDeriv hn).of_le le_sup_left
  refine (hInv.comp k hSmoothB).congr_of_eventuallyEq ?_
  have hInSource := hC.eventually (e.open_source.mem_nhds hSource)
  filter_upwards [hInSource, hNonneg] with x hx hP
  have he := e.left_inv hx
  change e.symm (CFC.sqrt (B x) * CFC.sqrt (B x)) = CFC.sqrt (B x) at he
  rw [CFC.sqrt_mul_sqrt_self (B x) hP] at he
  exact he.symm

private lemma fermi_sign_formula (μ : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hGap : μ ∉ spectrum ℝ H) :
    let X := H - algebraMap ℝ (Matrix ι ι ℂ) μ
    tknnFermiProjector μ H = (1 / 2 : ℝ) • (1 - X * (CFC.sqrt (X * X))⁻¹ʳ) := by
  dsimp only
  let X := H - algebraMap ℝ (Matrix ι ι ℂ) μ
  let g (x : ℝ) := x - μ
  let a (x : ℝ) := ‖x - μ‖
  have hFin : (spectrum ℝ H).Finite := hH.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
  have hContinuous (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H) := hFin.continuousOn f
  have hG : cfc g H = X := by
    rw [show g = fun x => id x - μ by rfl,
      cfc_sub id (fun _ => μ) H (hContinuous _) (hContinuous _),
      cfc_id ℝ H hH.isSelfAdjoint, cfc_const _ _ hH.isSelfAdjoint]
  have hSelf : IsSelfAdjoint X :=
    hH.isSelfAdjoint.sub (IsSelfAdjoint.algebraMap _ (.all μ))
  have hR : cfc a H = CFC.sqrt (X * X) := by
    change cfc ((‖·‖) ∘ g) H = _
    rw [cfc_comp (‖·‖) g H hH.isSelfAdjoint continuous_norm.continuousOn (hContinuous _),
      hG, ← CFC.abs_eq_cfc_norm X hSelf, CFC.abs, hSelf.star_eq]
  have hNonzero (x : ℝ) (hx : x ∈ spectrum ℝ H) : x - μ ≠ 0 := by
    intro h
    exact hGap ((sub_eq_zero.mp h) ▸ hx)
  have hInv : cfc (fun x => (a x)⁻¹) H = (CFC.sqrt (X * X))⁻¹ʳ := by
    rw [cfc_inv a H (fun x hx => norm_ne_zero_iff.mpr (hNonzero x hx))
      (hContinuous a) hH.isSelfAdjoint, hR]
  change tknnFermiProjector μ H = (1 / 2 : ℝ) • (1 - X * _)
  rw [← hG, ← hInv, ← cfc_mul g _ H (hContinuous _) (hContinuous _),
    ← show cfc (fun _ : ℝ => 1) H = 1 from cfc_one ℝ H hH.isSelfAdjoint,
    ← cfc_sub (fun _ : ℝ => 1) (fun x => g x * (a x)⁻¹) H (hContinuous _) (hContinuous _),
    ← cfc_smul (1 / 2 : ℝ) _ H (hContinuous _)]
  refine cfc_congr fun x hx => ?_
  change (if x < μ then 1 else 0) = (1 / 2 : ℝ) * (1 - (x - μ) * ‖x - μ‖⁻¹)
  rw [Real.norm_eq_abs]
  by_cases hlt : x < μ
  · rw [ite_eq_left hlt, abs_of_neg (sub_neg.mpr hlt)]
    field_simp [hNonzero x hx]
    ring
  · rw [ite_eq_right hlt, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hlt)),
      mul_inv_cancel₀ (hNonzero x hx)]
    ring

private lemma matrix_contDiff_iff_entries {m : Type*} [Fintype m]
    {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Matrix m ι ℂ} :
    ContDiff ℝ n B ↔ ∀ i j, ContDiff ℝ n (fun x => B x i j) := by
  let e : Matrix m ι ℂ ≃L[ℝ] (m → ι → ℂ) :=
    (LinearEquiv.refl ℝ (Matrix m ι ℂ)).toContinuousLinearEquiv
  rw [← e.comp_contDiff_iff, contDiff_pi]
  simp only [contDiff_pi]
  rfl

/-- A smooth Hermitian matrix family with a pointwise Fermi gap has a
smooth spectral projector below the cutoff. -/
theorem tknn_fermiProjector_contDiff
    {n : WithTop ℕ∞} (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ n (fun k => A k i j)) :
    ∀ i j, ContDiff ℝ n (fun k => tknnFermiProjector μ (A k) i j) := by
  let X (k : ℝ × ℝ) := A k - algebraMap ℝ (Matrix ι ι ℂ) μ
  let B (k : ℝ × ℝ) := X k * X k
  have hXSmooth : ContDiff ℝ n X :=
    (matrix_contDiff_iff_entries.mpr hA).sub contDiff_const
  have hBnonneg (k : ℝ × ℝ) : 0 ≤ B k :=
    (IsSelfAdjoint.sub (hHerm k).isSelfAdjoint
      (IsSelfAdjoint.algebraMap _ (.all μ))).mul_self_nonneg
  have hBpos (k : ℝ × ℝ) : (B k).PosDef := by
    have hUnit : IsUnit (X k) := by
      simpa only [X, neg_sub] using (not_not.mp (spectrum.mem_iff.not.mp (hGap k))).neg
    exact Matrix.isStrictlyPositive_iff_posDef.mp
      ((hUnit.mul hUnit).isStrictlyPositive (hBnonneg k))
  have hS : ContDiff ℝ n (fun k => CFC.sqrt (B k)) := by
    rw [contDiff_iff_contDiffAt]
    intro k
    exact matrix_sqrt_comp_contDiffAt (hBpos k) (hXSmooth.mul hXSmooth).contDiffAt
      (Eventually.of_forall hBnonneg)
  apply matrix_contDiff_iff_entries.mp
  rw [contDiff_iff_contDiffAt]
  intro k
  have hInv : ContDiffAt ℝ n Ring.inverse (CFC.sqrt (B k)) := by
    obtain ⟨u, hu⟩ := (IsStrictlyPositive.sqrt _ (hBpos k).isStrictlyPositive).isUnit
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hReg := (contDiffAt_const (c := (1 : Matrix ι ι ℂ))).sub
    (hXSmooth.contDiffAt.mul (hInv.comp k hS.contDiffAt))
  refine (hReg.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => fermi_sign_formula μ (hHerm x) (hGap x)

private def projectorTransport (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Q * P + (1 - Q) * (1 - P)

private lemma projectorTransport_gram {P Q : Matrix ι ι ℂ}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hp : P * P = P) (hq : Q * Q = Q) :
    star (projectorTransport P Q) * projectorTransport P Q = 1 - (P - Q) * (P - Q) := by
  simp only [projectorTransport, star_add, star_mul, star_sub, star_one,
    hP.star_eq, hQ.star_eq]
  have hq' (X : Matrix ι ι ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hq]
  noncomm_ring [hp, hq, hq']

private lemma projectorTransport_gram_pos {P Q : Matrix ι ι ℂ}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hp : P * P = P) (hq : Q * Q = Q) (hclose : ‖P - Q‖ < 1) :
    (star (projectorTransport P Q) * projectorTransport P Q).PosDef := by
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  apply IsUnit.isStrictlyPositive _ (star_mul_self_nonneg _)
  rw [projectorTransport_gram hP hQ hp hq]
  apply isUnit_one_sub_of_norm_lt_one
  exact (norm_mul_le _ _).trans_lt (by
    nlinarith [norm_nonneg (P - Q)])

private noncomputable def projectorTransportUnitary (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let W := projectorTransport P Q
  W * (CFC.sqrt (star W * W))⁻¹ʳ

private lemma projectorTransport_unitary {P Q : Matrix ι ι ℂ}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hp : P * P = P) (hq : Q * Q = Q) (hclose : ‖P - Q‖ < 1) :
    let V := projectorTransportUnitary P Q
    star V * V = 1 ∧ V * star V = 1 ∧ V * P = Q * V := by
  dsimp only
  let W := projectorTransport P Q
  let B := star W * W
  let S := CFC.sqrt B
  have hB : B.PosDef := projectorTransport_gram_pos hP hQ hp hq hclose
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS : IsSelfAdjoint S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSelfAdjoint
  have hUnit : IsUnit S := (IsStrictlyPositive.sqrt B hB.isStrictlyPositive).isUnit
  have hVP : star (W * S⁻¹ʳ) * (W * S⁻¹ʳ) = 1 := by
    rw [star_mul, hS.ringInverse.star_eq]
    calc
      S⁻¹ʳ * star W * (W * S⁻¹ʳ) = (S⁻¹ʳ * S) * (S * S⁻¹ʳ) := by
        calc
          S⁻¹ʳ * star W * (W * S⁻¹ʳ) = S⁻¹ʳ * (star W * W) * S⁻¹ʳ := by
            simp only [Matrix.mul_assoc]
          _ = (S⁻¹ʳ * S) * (S * S⁻¹ʳ) := by
            rw [show star W * W = S * S from hSS.symm]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Ring.inverse_mul_cancel _ hUnit, Ring.mul_inverse_cancel _ hUnit, one_mul]
  refine ⟨hVP, mul_eq_one_comm.mp hVP, ?_⟩
  have hWP : W * P = Q * W := by
    dsimp only [W, projectorTransport]
    have hq' (X : Matrix ι ι ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hq]
    noncomm_ring [hp, hq, hq']
  have hComm : Commute B P := by
    change Commute (star (projectorTransport P Q) * projectorTransport P Q) P
    rw [projectorTransport_gram hP hQ hp hq]
    show (1 - (P - Q) * (P - Q)) * P = P * (1 - (P - Q) * (P - Q))
    have hp' (X : Matrix ι ι ℂ) : P * (P * X) = P * X := by rw [← mul_assoc, hp]
    have hq' (X : Matrix ι ι ℂ) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hq]
    noncomm_ring [hp, hq, hp', hq']
  have hSP : Commute S P := by
    rw [show S = cfcₙ (fun x : ℝ => Real.sqrt x) B from CFC.sqrt_eq_real_sqrt B hB.posSemidef.nonneg]
    exact hB.isHermitian.isSelfAdjoint.commute_cfcₙ hComm _
  have hSinvP : Commute S⁻¹ʳ P := by
    obtain ⟨u, hu⟩ := hUnit
    rw [← hu, Ring.inverse_unit]
    rw [← hu] at hSP
    exact hSP.units_inv_left
  calc
    W * S⁻¹ʳ * P = W * P * S⁻¹ʳ := by rw [Matrix.mul_assoc, hSinvP.eq, ← Matrix.mul_assoc]
    _ = Q * (W * S⁻¹ʳ) := by rw [hWP, Matrix.mul_assoc]

private lemma projectorTransport_contDiffAt {n : WithTop ℕ∞}
    {P Q : ℝ × ℝ → Matrix ι ι ℂ} {k : ℝ × ℝ}
    (hP : ContDiffAt ℝ n P k) (hQ : ContDiffAt ℝ n Q k)
    (hGram : (star (projectorTransport (P k) (Q k)) *
      projectorTransport (P k) (Q k)).PosDef) :
    ContDiffAt ℝ n (fun x => projectorTransportUnitary (P x) (Q x)) k := by
  let W (x : ℝ × ℝ) := projectorTransport (P x) (Q x)
  let B (x : ℝ × ℝ) := star (W x) * W x
  have hOne : ContDiffAt ℝ n (fun _ : ℝ × ℝ => (1 : Matrix ι ι ℂ)) k := contDiffAt_const
  have hW : ContDiffAt ℝ n W k :=
    (hQ.mul hP).add ((hOne.sub hQ).mul (hOne.sub hP))
  let starMap : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := (starL' ℝ).toContinuousLinearMap
  have hStar : ContDiffAt ℝ n (fun x => star (W x)) k :=
    starMap.contDiff.contDiffAt.comp k hW
  have hB : ContDiffAt ℝ n B k := hStar.mul hW
  have hS : ContDiffAt ℝ n (fun x => CFC.sqrt (B x)) k :=
    matrix_sqrt_comp_contDiffAt (B := B) (k := k) hGram hB
      (Filter.Eventually.of_forall fun x => star_mul_self_nonneg (W x))
  have hInv : ContDiffAt ℝ n Ring.inverse (CFC.sqrt (B k)) := by
    obtain ⟨u, hu⟩ := (IsStrictlyPositive.sqrt _ hGram.isStrictlyPositive).isUnit
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hInvComp := hInv.comp k hS
  change ContDiffAt ℝ n (fun x => W x * (Ring.inverse ∘ fun y => CFC.sqrt (B y)) x) k
  exact hW.mul hInvComp

private lemma radial_projectorTransport {n : WithTop ℕ∞}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ n P)
    (hSelf : ∀ k, IsSelfAdjoint (P k)) (hIdem : ∀ k, P k * P k = P k)
    (R : ℝ) (hR : 0 < R) :
    ∃ V : ℝ × ℝ → Matrix ι ι ℂ, ∀ k, ‖k‖ < R →
      ContDiffAt ℝ n V k ∧ star (V k) * V k = 1 ∧ V k * star (V k) = 1 ∧
      V k * P 0 = P k * V k := by
  have hUC := (isCompact_closedBall (0 : ℝ × ℝ) R).uniformContinuousOn_of_continuous
    hSmooth.continuous.continuousOn
  obtain ⟨δ, hδ, hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hNpos : (0 : ℝ) < N := (div_pos hR hδ).trans hN
  have hMesh : R / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [(div_lt_iff₀ hδ).mp hN]
  let F (j : ℕ) (k : ℝ × ℝ) := ((j : ℝ) / N) • k
  have hF (j : ℕ) : ContDiff ℝ n (F j) := contDiff_id.const_smul _
  have hRange (j : ℕ) (hj : j ≤ N) (k : ℝ × ℝ) (hk : ‖k‖ < R) :
      F j k ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, show F j k = ((j : ℝ) / N) • k from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hRatio : (j : ℝ) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast hj)
    exact (mul_le_mul_of_nonneg_right hRatio (norm_nonneg k)).trans (by simpa using hk.le)
  have hClose (j : ℕ) (hj : j + 1 ≤ N) (k : ℝ × ℝ) (hk : ‖k‖ < R) :
      ‖P (F j k) - P (F (j+1) k)‖ < 1 := by
    rw [← dist_eq_norm]
    apply hMod _ (hRange j (by omega) k hk) _ (hRange (j+1) hj k hk)
    rw [dist_eq_norm, show F j k - F (j+1) k = (-(1 / (N : ℝ))) • k by
      dsimp only [F]
      rw [← sub_smul, Nat.cast_add, Nat.cast_one, add_div]
      congr 1
      ring, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [one_div, ← div_eq_inv_mul]
    exact ((div_lt_div_iff_of_pos_right hNpos).2 hk).trans hMesh
  let V : ℕ → (ℝ × ℝ → Matrix ι ι ℂ) :=
    Nat.rec (fun _ => 1) fun j prev k =>
      projectorTransportUnitary (P (F j k)) (P (F (j+1) k)) * prev k
  have hV (j : ℕ) (hj : j ≤ N) (k : ℝ × ℝ) (hk : ‖k‖ < R) :
      ContDiffAt ℝ n (V j) k ∧ star (V j k) * V j k = 1 ∧ V j k * star (V j k) = 1 ∧
        V j k * P 0 = P (F j k) * V j k := by
    induction j with
    | zero =>
        have hz : F 0 k = 0 := by simp [F]
        simp [V, hz, contDiffAt_const]
    | succ j ih =>
        obtain ⟨hPrev, hL, hR', hInter⟩ := ih (Nat.le_of_succ_le hj)
        let W (x : ℝ × ℝ) := projectorTransportUnitary (P (F j x)) (P (F (j+1) x))
        obtain ⟨hWL, hWR, hWI⟩ := projectorTransport_unitary
          (hSelf _) (hSelf _) (hIdem _) (hIdem _) (hClose j hj k hk)
        have hWS : ContDiffAt ℝ n W k :=
          projectorTransport_contDiffAt (hSmooth.comp (hF j)).contDiffAt
            (hSmooth.comp (hF (j+1))).contDiffAt
            (projectorTransport_gram_pos (hSelf _) (hSelf _) (hIdem _) (hIdem _) (hClose j hj k hk))
        have hWL' : star (W k) * W k = 1 := hWL
        have hWR' : W k * star (W k) = 1 := hWR
        have hWI' : W k * P (F j k) = P (F (j+1) k) * W k := hWI
        refine ⟨hWS.mul hPrev, ?_, ?_, ?_⟩
        · change star (W k * V j k) * (W k * V j k) = 1
          rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (W k)), hWL', Matrix.one_mul, hL]
        · change (W k * V j k) * star (W k * V j k) = 1
          rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V j k), hR', Matrix.one_mul, hWR']
        · change (W k * V j k) * P 0 = P (F (j+1) k) * (W k * V j k)
          rw [Matrix.mul_assoc, hInter, ← Matrix.mul_assoc (W k), hWI', Matrix.mul_assoc]
  refine ⟨V N, fun k hk => ?_⟩
  have hEnd : F N k = k := by simp [F, ne_of_gt hNpos]
  simpa only [hEnd] using hV N le_rfl k hk

private lemma fermi_projector_initial_frame (μ : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix ι (tknnFermiOccupation μ hH) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = tknnFermiProjector μ H := by
  let s := tknnFermiOccupation μ hH
  let W : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let U := W.submatrix id (fun j : s => j.val)
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hSpectral : tknnFermiProjector μ H =
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary (tknnOccupationProjector s) := by
    rw [tknnFermiProjector, hH.cfc_eq, Matrix.IsHermitian.cfc]
    congr 1
    unfold tknnOccupationProjector
    congr 1
    funext j
    by_cases hj : hH.eigenvalues j < μ <;> simp [s, Function.comp_apply, tknnFermiOccupation, hj]
  refine ⟨U, ?_, ?_⟩
  · rw [show U = W.submatrix id (fun j : s => j.val) from rfl, Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hW]
    ext i j
    change (1 : Matrix ι ι ℂ) (i : ι) (j : ι) = (1 : Matrix s s ℂ) i j
    by_cases h : (i : ι) = (j : ι)
    · have h' : i = j := Subtype.ext h
      rw [Matrix.one_apply, Matrix.one_apply, ite_eq_left h, ite_eq_left h']
    · have h' : i ≠ j := fun hij => h (congrArg Subtype.val hij)
      rw [Matrix.one_apply, Matrix.one_apply, ite_eq_right h, ite_eq_right h']
  · rw [hSpectral, Unitary.conjStarAlgAut_apply]
    change U * Uᴴ = W * tknnOccupationProjector s * Wᴴ
    rw [Matrix.mul_assoc]
    ext i j
    change (∑ a : s, W i a * star (W j a)) =
      ∑ a, W i a * (tknnOccupationProjector s * Wᴴ) a j
    rw [Finset.sum_coe_sort s (fun a => W i a * star (W j a))]
    have hs : Finset.univ.filter (fun a => a ∈ s) = s := by simp
    calc
      _ = ∑ a, if a ∈ s then W i a * star (W j a) else 0 := by
        rw [← Finset.sum_filter, hs]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [tknnOccupationProjector, Matrix.diagonal_mul]
        by_cases ha : a ∈ s <;> simp [ha]

private lemma smooth_brillouin_clamp {n : ℕ∞} :
    ∃ c : ℝ → ℝ, ContDiff ℝ n c ∧
      (∀ x, ‖c x‖ < 2 * Real.pi + 3) ∧
      (∀ x ∈ Icc (-1) (2 * Real.pi + 1), c x = x) := by
  obtain ⟨χ, hχ, _, _, hLower, hUpper, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
      (a := -2) (b := -1) (c := 2 * Real.pi + 1) (d := 2 * Real.pi + 2)
      (by norm_num) (by linarith [Real.pi_pos]) (by linarith)
  have hχ_nonneg (x : ℝ) : 0 ≤ χ x :=
    (indicator_nonneg (fun _ _ => zero_le_one' ℝ) x).trans (hLower x)
  have hχ_le_one (x : ℝ) : χ x ≤ 1 :=
    (hUpper x).trans (by
      by_cases hx : x ∈ Ioo (-2 : ℝ) (2 * Real.pi + 2) <;> simp [hx])
  refine ⟨fun x => χ x * x, (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).mul contDiff_id, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Ioo (-2 : ℝ) (2 * Real.pi + 2)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nonneg x)]
      have hBound : |x| < 2 * Real.pi + 3 := abs_lt.mpr
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      exact ((mul_le_mul_of_nonneg_right (hχ_le_one x) (abs_nonneg x)).trans_eq
        (one_mul _)).trans_lt hBound
    · have hZero : χ x = 0 :=
        le_antisymm (by simpa [hx] using hUpper x) (hχ_nonneg x)
      simp [hZero, show 0 < 2 * Real.pi + 3 by positivity]
  · intro x hx
    have hOne : χ x = 1 := le_antisymm (hχ_le_one x) (by simpa [hx] using hLower x)
    simp [hOne]

private lemma exists_fermiFrame_clamped
    {n : ℕ∞} (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ n (fun k => A k i j)) :
    ∃ (c : ℝ → ℝ) (U : ℝ × ℝ → Matrix ι (tknnFermiOccupation μ (hHerm 0)) ℂ),
      (∀ x ∈ Icc (-1) (2 * Real.pi + 1), c x = x) ∧
      (∀ i j, ContDiff ℝ n (fun k => U k i j)) ∧
      (∀ k, (U k)ᴴ * U k = 1) ∧
      (∀ k, U k * (U k)ᴴ = tknnFermiProjector μ (A (c k.1, c k.2))) := by
  let P (k : ℝ × ℝ) := tknnFermiProjector μ (A k)
  have hSmooth : ContDiff ℝ n P :=
    matrix_contDiff_iff_entries.mpr (tknn_fermiProjector_contDiff μ A hHerm hGap hA)
  have hSelf (k : ℝ × ℝ) : IsSelfAdjoint (P k) :=
    cfc_predicate (p := IsSelfAdjoint) _ _
  have hIdem (k : ℝ × ℝ) : P k * P k = P k := by
    let f (x : ℝ) : ℝ := if x < μ then 1 else 0
    have hFin : (spectrum ℝ (A k)).Finite :=
      (hHerm k).spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
    change cfc f (A k) * cfc f (A k) = cfc f (A k)
    rw [← cfc_mul f f (A k) (hFin.continuousOn _) (hFin.continuousOn _)]
    apply cfc_congr
    intro x _
    by_cases hx : x < μ <;> simp [f, hx]
  obtain ⟨V, hV⟩ := radial_projectorTransport P hSmooth hSelf hIdem
    (2 * Real.pi + 3) (by positivity)
  obtain ⟨c, hc, hBound, hFix⟩ := smooth_brillouin_clamp (n := n)
  let C (k : ℝ × ℝ) := (c k.1, c k.2)
  have hCSmooth : ContDiff ℝ n C :=
    (hc.comp contDiff_fst).prodMk (hc.comp contDiff_snd)
  have hCNorm (k : ℝ × ℝ) : ‖C k‖ < 2 * Real.pi + 3 :=
    max_lt (hBound k.1) (hBound k.2)
  have hVGlobal : ContDiff ℝ n (V ∘ C) := by
    rw [contDiff_iff_contDiffAt]
    exact fun k => (hV (C k) (hCNorm k)).1.comp k hCSmooth.contDiffAt
  obtain ⟨U₀, hU₀, hU₀P⟩ := fermi_projector_initial_frame μ (hHerm 0)
  let U (k : ℝ × ℝ) := V (C k) * U₀
  refine ⟨c, U, hFix, ?_, ?_, ?_⟩
  · intro i j
    simp only [U, Matrix.mul_apply]
    exact ContDiff.sum (fun a _ =>
      (matrix_contDiff_iff_entries.mp hVGlobal i a).mul contDiff_const)
  · intro k
    obtain ⟨_, hLeft, _, _⟩ := hV (C k) (hCNorm k)
    change (V (C k) * U₀)ᴴ * (V (C k) * U₀) = 1
    simp only [Matrix.star_eq_conjTranspose] at hLeft
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((V (C k))ᴴ), hLeft,
      Matrix.one_mul, hU₀]
  · intro k
    obtain ⟨_, _, hRight, hInter⟩ := hV (C k) (hCNorm k)
    change (V (C k) * U₀) * (V (C k) * U₀)ᴴ = P (C k)
    have hU₀P' : U₀ * U₀ᴴ = P 0 := hU₀P
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₀, hU₀P',
      ← Matrix.mul_assoc (V (C k)), hInter, Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose, hRight, Matrix.mul_one]

/-- The gapped Fermi projector admits a smooth orthonormal frame on a
neighborhood of the closed Brillouin square. The columns are indexed by
the occupied eigenstates at the origin. The frame on the square has a
global smooth orthonormal extension, with no imposed edge periodicity. -/
theorem tknn_exists_fermiFrame_on_brillouinSquare
    {n : ℕ∞} (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ n (fun k => A k i j)) :
    ∃ U : ℝ × ℝ → Matrix ι (tknnFermiOccupation μ (hHerm 0)) ℂ,
      (∀ i j, ContDiff ℝ n (fun k => U k i j)) ∧
      (∀ k, (U k)ᴴ * U k = 1) ∧
      (∀ k ∈ Set.Icc (-1) (2 * Real.pi + 1) ×ˢ Set.Icc (-1) (2 * Real.pi + 1),
        U k * (U k)ᴴ = tknnFermiProjector μ (A k)) := by
  obtain ⟨c, U, hFix, hSmooth, hIso, hFrame⟩ := exists_fermiFrame_clamped μ A hHerm hGap hA
  refine ⟨U, hSmooth, hIso, ?_⟩
  intro k hk
  rw [hFrame, hFix _ hk.1, hFix _ hk.2]

/-- The Fermi-cutoff interband Kubo conductance of a twice continuously
differentiable Hermitian Bloch Hamiltonian with a Fermi gap and periodic
opposite-edge values is an integer multiple of `e²/(2πℏ)`. The integer is
the signed Fermi-projector Chern integral. -/
theorem tknn_fermiHallConductance_integer_of_gapped_hamiltonian
    (e hbar μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, ContDiff ℝ 2 (fun k => A k i j))
    (hPeriodicX : ∀ y, A (2 * Real.pi, y) = A (0, y))
    (hPeriodicY : ∀ x, A (x, 2 * Real.pi) = A (x, 0)) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => tknnFermiProjector μ (A q)) = C ∧
      tknnFermiHallConductance e hbar μ A hHerm = e ^ 2 / (2 * Real.pi * hbar) * C := by
  let P (k : ℝ × ℝ) := tknnFermiProjector μ (A k)
  obtain ⟨c, U, hFix, hSmoothU, hIso, hClamped⟩ :=
    exists_fermiFrame_clamped μ A hHerm hGap hA
  let D (k : ℝ × ℝ) := U k * (U k)ᴴ
  have hL : 0 < 2 * Real.pi := by positivity
  have h0 := hFix 0 ⟨by norm_num, by linarith⟩
  have hτ := hFix (2 * Real.pi) ⟨by linarith, by linarith⟩
  obtain ⟨j, hFlux⟩ := tknn_composite_periodic_projector_flux_integer U hSmoothU hIso
    (fun y => by
      rw [hClamped, hClamped]
      simpa only [Prod.fst, Prod.snd, hτ, h0] using
        congrArg (tknnFermiProjector μ) (hPeriodicX (c y)))
    (fun x => by
      rw [hClamped, hClamped]
      simpa only [Prod.fst, Prod.snd, hτ, h0] using
        congrArg (tknnFermiProjector μ) (hPeriodicY (c x)))
  have hCurvature (x y : ℝ) (hx : x ∈ Icc 0 (2 * Real.pi)) (hy : y ∈ Icc 0 (2 * Real.pi)) :
      wannierProjectorTraceCurvature P (1, 0) (0, 1) (x, y) =
        wannierProjectorTraceCurvature D (1, 0) (0, 1) (x, y) := by
    have hNear : Ioo (-1 : ℝ) (2 * Real.pi + 1) ×ˢ Ioo (-1 : ℝ) (2 * Real.pi + 1) ∈ 𝓝 (x,y) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hEq : P =ᶠ[𝓝 (x,y)] D := by
      filter_upwards [hNear] with k hk
      rw [show D k = P (c k.1, c k.2) from hClamped k,
        hFix _ (Ioo_subset_Icc_self hk.1), hFix _ (Ioo_subset_Icc_self hk.2)]
    have hDeriv (v : ℝ × ℝ) : wannierProjectorDerivative P (x,y) v =
        wannierProjectorDerivative D (x,y) v := by
      ext i j
      have hEntry : (fun q => P q i j) =ᶠ[𝓝 (x,y)] (fun q => D q i j) :=
        hEq.mono fun q h => congrArg (fun M : Matrix ι ι ℂ => M i j) h
      simp only [wannierProjectorDerivative, Matrix.of_apply, hEntry.fderiv_eq]
    simp only [wannierProjectorTraceCurvature, hEq.self_of_nhds, hDeriv]
  have hFlux' : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      wannierProjectorTraceCurvature P (1, 0) (0, 1) (x, y)) = (2 * Real.pi) * j := by
    rw [← hFlux]
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hL.le] at hx hy
    exact hCurvature x y hx hy
  have hChern : tknnProjectorChernIntegral P = ((-j : ℤ) : ℝ) := by
    unfold tknnProjectorChernIntegral
    rw [hFlux', Int.cast_neg]
    field_simp [hL.ne']
  have hP := tknn_fermiProjector_contDiff μ A hHerm hGap hA
  have hPoint (k : ℝ × ℝ) := tknnFermiHallIntegrand_eq_neg_projectorTraceCurvature
    μ A k hHerm (hGap k)
    (fun i j => (hA i j).differentiable (by norm_num) k)
    (fun i j => (hP i j).differentiable (by norm_num) k)
  refine ⟨-j, hChern, ?_⟩
  rw [← hChern]
  unfold tknnFermiHallConductance tknnProjectorChernIntegral
  simp_rw [hPoint, intervalIntegral.integral_neg]
  ring

end Coelestis.CondensedMatter
