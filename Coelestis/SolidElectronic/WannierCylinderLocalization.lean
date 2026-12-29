import Coelestis.SolidElectronic.WannierCylinderClutching
import Coelestis.SolidElectronic.WannierJointStripLocalization

/-!
# BS-15 · Two-dimensional rank-one Wannier localization from a zero-flux cylinder

A smooth normalized cylinder section of a rank-one periodic projector is
specified on the unit cell. Its vertical seam is a smooth unit phase.
Zero Berry flux removes the seam and gives a continuous torus seed.
The conversion to angular momenta multiplies each cylinder coordinate by
`2π`. Periodic reduction transfers the projector equation from the closed
cell to all real angular momenta. The seed is uniformly nonvanishing on
the compact torus, so a projected Fourier approximation still spans the
line. The reflected Gram square root supplies a holomorphic normalization,
and the joint strip estimate gives localized Wannier coefficients.

The input is a cylinder section, whose construction from the projector
and whose curvature identification with the continuum Chern class are
separate tasks. There is no restriction to a fixed orbital seed.
For the seam and localization arguments see Cornean, Monaco and Teufel,
§3, https://arxiv.org/abs/1603.06752, and Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

private lemma cylinder_pair_periodic {E : Type*} (f : (Fin 2 → ℂ) → E)
    (h : ∀ z j, f (Function.update z j (z j + 2 * Real.pi)) = f z) :
    (∀ w : ℂ, Function.Periodic (fun z => f ![z, w]) (2 * Real.pi : ℂ)) ∧
    (∀ z : ℂ, Function.Periodic (fun w => f ![z, w]) (2 * Real.pi : ℂ)) := by
  constructor
  · intro w z
    have he : (![z + 2 * Real.pi, w] : Fin 2 → ℂ) =
        Function.update ![z, w] 0 (z + 2 * Real.pi) := by
      funext i
      fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    change f ![z + 2 * Real.pi, w] = f ![z, w]
    rw [he]
    exact h ![z, w] 0
  · intro z w
    have he : (![z, w + 2 * Real.pi] : Fin 2 → ℂ) =
        Function.update ![z, w] 1 (w + 2 * Real.pi) := by
      funext i
      fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    change f ![z, w + 2 * Real.pi] = f ![z, w]
    rw [he]
    exact h ![z, w] 1

/-- A zero-flux rank-one cylinder gives a normalized Bloch line frame whose
two-dimensional Wannier coefficients share a positive decay rate. -/
theorem wannier_rank_one_localization_of_cylinder_zero_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y))
    (hFixed : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      P ![((2 * Real.pi * x : ℝ) : ℂ), ((2 * Real.pi * y : ℝ) : ℂ)] *ᵥ
        (fun i => u i (x, y)) = fun i => u i (x, y))
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0) :
    ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  classical
  obtain ⟨v, θ, _, _, hv⟩ :=
    wannier_cylinder_glue_of_zero_flux u g hu hg hUnit hNorm hVertical hSeam hFlux
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let N (x : ℝ) : ℤ := ⌊x / T⌋
  let q (x : ℝ) : ℝ := Int.fract (x / T)
  have hq (x : ℝ) : q x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hCircle (x : ℝ) : (q x : UnitAddCircle) = ((x / T : ℝ) : UnitAddCircle) := by
    have hPerCircle : Function.Periodic (fun y : ℝ => (y : UnitAddCircle)) 1 :=
      AddCircle.coe_add_period 1
    simpa only [q, N, Int.fract, zsmul_eq_mul, mul_one] using
      (hPerCircle.zsmul (N x)).sub_eq (x / T)
  have hRepack (x : ℝ) : (x : ℂ) = ((T * q x : ℝ) : ℂ) + N x • (2 * Real.pi : ℂ) := by
    have hx : T * q x + (N x : ℝ) * T = x := by
      calc
        _ = (q x + (N x : ℝ)) * T := by ring
        _ = (x / T) * T := congrArg (fun r : ℝ => r * T) (Int.fract_add_floor (x / T))
        _ = x := div_mul_cancel₀ _ hT.ne'
    rw [← hTC]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, zsmul_eq_mul] using
      (congrArg (fun r : ℝ => (r : ℂ)) hx).symm
  let S (p : UnitAddTorus (Fin 2)) (i : ι) : ℂ := v i (p 0, p 1)
  let U (i : ι) (_ : Fin 1) : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun p => S p i, (v i).continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have hPackEta (z : Fin 2 → ℂ) : (![z 0, z 1] : Fin 2 → ℂ) = z := by
    funext i
    fin_cases i <;> rfl
  let phase (x : Fin 2 → ℝ) : ℂ := Complex.exp ((-q (x 0) * θ (q (x 1)) : ℝ) * I)
  have hPhaseUnit (x : Fin 2 → ℝ) : conj (phase x) * phase x = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (-q (x 0) * θ (q (x 1)))
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, show ‖phase x‖ = 1 from h]
    norm_num
  have hSeed (x : Fin 2 → ℝ) (i : ι) :
      S (wannierAngularTorus x) i = phase x * u i (q (x 0), q (x 1)) := by
    change v i (((x 0 / T : ℝ) : UnitAddCircle), ((x 1 / T : ℝ) : UnitAddCircle)) = _
    rw [← hCircle (x 0), ← hCircle (x 1)]
    exact hv _ (hq _) _ (hq _) i
  have hSeedUnit (x : Fin 2 → ℝ) : (∑ i, conj (S (wannierAngularTorus x) i) *
      S (wannierAngularTorus x) i) = 1 := by
    calc
      _ = ∑ i, (conj (phase x) * phase x) *
          (conj (u i (q (x 0), q (x 1))) * u i (q (x 0), q (x 1))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hSeed x i, map_mul]
        ring
      _ = 1 := by rw [← Finset.mul_sum, hNorm, hPhaseUnit, mul_one]
  obtain ⟨hPX, hPY⟩ := cylinder_pair_periodic P hPer
  have hSeedFixed (x : Fin 2 → ℝ) :
      P (fun j => (x j : ℂ)) *ᵥ S (wannierAngularTorus x) = S (wannierAngularTorus x) := by
    have hPRep : P (fun j => (x j : ℂ)) =
        P ![((T * q (x 0) : ℝ) : ℂ), ((T * q (x 1) : ℝ) : ℂ)] := by
      calc
        _ = P ![(x 0 : ℂ), (x 1 : ℂ)] := congrArg P (hPackEta _).symm
        _ = P ![((T * q (x 0) : ℝ) : ℂ) + N (x 0) • (2 * Real.pi : ℂ),
            ((T * q (x 1) : ℝ) : ℂ) + N (x 1) • (2 * Real.pi : ℂ)] :=
          congrArg₂ (fun z w : ℂ => P ![z, w]) (hRepack (x 0)) (hRepack (x 1))
        _ = P ![((T * q (x 0) : ℝ) : ℂ),
            ((T * q (x 1) : ℝ) : ℂ) + N (x 1) • (2 * Real.pi : ℂ)] :=
          ((hPX _).zsmul (N (x 0))) _
        _ = _ := ((hPY _).zsmul (N (x 1))) _
    have he : S (wannierAngularTorus x) = phase x • (fun i => u i (q (x 0), q (x 1))) :=
      funext (hSeed x)
    rw [hPRep, he, mulVec_smul, hFixed (q (x 0)) (hq _) (q (x 1)) (hq _)]
  have hUFix (x : Fin 2 → ℝ) :
      P (fun j => x j) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)) := by
    ext i j
    exact congrFun (hSeedFixed x) i
  have hSurj : Function.Surjective (wannierAngularTorus (d := Fin 2)) := by
    intro p
    let r (j : Fin 2) : ℝ := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (p j)).val
    refine ⟨fun j => r j * T, funext fun j => ?_⟩
    change ((r j * T / T : ℝ) : UnitAddCircle) = p j
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact AddCircle.coe_equivIco
  have hSNonzero (p : UnitAddTorus (Fin 2)) : S p ≠ 0 := by
    obtain ⟨x, rfl⟩ := hSurj p
    intro h
    have hFalse := hSeedUnit x
    rw [h] at hFalse
    simp at hFalse
  have hSCont : Continuous S := continuous_pi fun i => (U i 0).continuous
  obtain ⟨A, hA, hAmin⟩ := (isCompact_univ (X := UnitAddTorus (Fin 2))).exists_forall_le'
    hSCont.norm.continuousOn (fun p _ => norm_pos_iff.mpr (hSNonzero p))
  have hULower (x : Fin 2 → ℝ) (w : Fin 1 → ℂ) :
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖ := by
    have hw : ‖w‖ = ‖w 0‖ := by
      apply le_antisymm _ (norm_le_pi_norm w 0)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg (w 0))).2
      intro j
      fin_cases j
      exact le_rfl
    have hmul :
        Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w =
          w 0 • S (wannierAngularTorus x) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, U, mul_comm]
    rw [hmul, hw, norm_smul, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hAmin _ (mem_univ _)) (norm_nonneg _)
  obtain ⟨W, hWper, hWhol, hWreal⟩ :=
    wannier_projected_fourier_frame P U hA hB hIdem hUFix hULower hUpper hPer s hHol
  let c (z : Fin 2 → ℂ) : ι → ℂ := (W z).col 0
  have hCNonzero (x : Fin 2 → ℝ) : c (fun j => x j) ≠ 0 := by
    intro hz
    let z : Fin 2 → ℂ := fun j => x j
    have hcol : W z *ᵥ Pi.single 0 1 = c z := mulVec_single_one _ _
    have he := (hWreal x).2 (Pi.single 0 1) (hcol.trans hz)
    simpa using congrFun he 0
  let S' := s ∩ star ⁻¹' s
  have hSopen : IsOpen S' := hs.inter (hs.preimage continuous_star)
  have hSstar (z : Fin 2 → ℂ) (hz : z ∈ S') : star z ∈ S' := ⟨hz.2, by simpa using hz.1⟩
  have hC (i : ι) : DifferentiableOn ℂ (fun z => c z i) S' :=
    (hWhol i 0).mono Set.inter_subset_left
  have hG : DifferentiableOn ℂ (wannierGramPair c c) S' := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold wannierGramPair
    apply DifferentiableAt.fun_sum
    intro i _
    have hd := ((hC i (star z) (hSstar z hz)).differentiableAt
      (hSopen.mem_nhds (hSstar z hz))).star_star
    rw [star_star] at hd
    exact hd.mul ((hC i z hz).differentiableAt (hSopen.mem_nhds hz))
  let t := S' ∩ {z | 0 < (wannierGramPair c c z).re}
  have ht : IsOpen t := hG.continuousOn.isOpen_inter_preimage hSopen
    (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) continuous_re)
  have htReal (x : Fin 2 → ℝ) : (fun j => (x j : ℂ)) ∈ t := by
    let z : Fin 2 → ℂ := fun j => x j
    have he : star z = z := by
      funext j
      simp [z, Pi.star_apply]
    have hSreal : z ∈ S' := ⟨hReal x, by change star z ∈ s; rw [he]; exact hReal x⟩
    obtain ⟨i, hi⟩ : ∃ i, c z i ≠ 0 := by
      by_contra! hh
      exact hCNonzero x (funext hh)
    refine ⟨hSreal, ?_⟩
    change 0 < (wannierGramPair c c z).re
    rw [wannier_gram_pair_real_self c x, Complex.ofReal_re]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖c z j‖) (Finset.mem_univ i))
  let V := wannierGramUnit c
  have hVhol (i : ι) : DifferentiableOn ℂ (fun z => V z i) t := by
    intro z hz
    have hN := hSopen.mem_nhds hz.1
    exact (wannier_gram_unit_differentiableAt c z i ((hC i z hz.1).differentiableAt hN)
      ((hG z hz.1).differentiableAt hN) hz.2).differentiableWithinAt
  have hVper (z : Fin 2 → ℂ) (j : Fin 2) :
      V (Function.update z j (z j + 2 * Real.pi)) = V z := by
    have hc (w : Fin 2 → ℂ) : c (Function.update w j (w j + 2 * Real.pi)) = c w :=
      congrArg (fun M : Matrix ι (Fin 1) ℂ => M.col 0) (hWper w j)
    have hConj : (fun k => conj (Function.update z j (z j + 2 * Real.pi) k)) =
        Function.update (fun k => conj (z k)) j (conj (z j) + 2 * Real.pi) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self, map_add, ← hTC, Complex.conj_ofReal]
      · simp only [Function.update_of_ne hk]
    funext i
    simp only [V, wannierGramUnit, wannierGramPair, hc, hConj]
  have hVframe (x : Fin 2 → ℝ) :
      (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range := by
    let z : Fin 2 → ℂ := fun j => x j
    have hUnitV : (∑ i, ‖V z i‖ ^ 2) = 1 := wannier_gram_unit_real c x (hCNonzero x)
    have hVne : V z ≠ 0 := by
      intro h
      rw [h] at hUnitV
      simp at hUnitV
    have hcFixed : P z *ᵥ c z = c z :=
      congrArg (fun M : Matrix ι (Fin 1) ℂ => M.col 0) (hWreal x).1
    have hForm : V z = (Complex.sqrt (wannierGramPair c c z))⁻¹ • c z := by
      funext i
      simp [V, wannierGramUnit, div_eq_inv_mul]
    refine ⟨hUnitV, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨V z, ?_⟩
      change P z *ᵥ V z = V z
      rw [hForm, mulVec_smul, hcFixed]
    · rw [finrank_range_mulVecLin, hRank x, finrank_span_singleton hVne]
  let pack (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
  have hPack : Differentiable ℂ pack := by
    intro p
    refine differentiableAt_pi.mpr fun j => ?_
    fin_cases j
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  have hRealPack (x y : ℝ) : pack (x, y) ∈ t := by
    have heq : pack (x, y) = fun i => ((![x, y] : Fin 2 → ℝ) i : ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact htReal _
  obtain ⟨hVX, hVY⟩ := cylinder_pair_periodic V hVper
  obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_joint_periodic_frame_decay (V ∘ pack)
    (pack ⁻¹' t) (ht.preimage hPack.continuous) hRealPack hVX hVY
    (fun i => (hVhol i).comp hPack.differentiableOn (fun _ hz => hz))
  exact ⟨V, t, a, M, ht, fun _ hz => hz.1.1, htReal, hVhol, hVper, hVframe, ha, hM, hDecay⟩

end Coelestis.SolidElectronic
