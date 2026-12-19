import QFT.Wightman.Framework.Axioms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# A constant scalar Wightman model (QA-38)

The trivial scalar representation carries the unit constant field.
At every arity, its Wightman distribution integrates the test function.
The model is supported at zero momentum, is invariant under the
diagonal Poincaré action and reversal, and has positivity because
the Wightman quadratic form is the squared modulus of one scalar.
A nonzero two-point distribution witnesses consistency of these hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT MeasureTheory
open scoped ComplexOrder

private theorem reversal_integral (n : ℕ) (f : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, f (fun i => x (Fin.rev i))) = ∫ x, f x := by
  have hRev (x : Fin n → Fin 4 → ℝ) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin 4 → ℝ) Fin.revPerm) x =
        fun i => x (Fin.rev i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Fin.revPerm_symm]
  simpa only [hRev] using (volume_measurePreserving_piCongrLeft
    (fun _ : Fin n => Fin 4 → ℝ) Fin.revPerm).integral_comp' f

/-- The scalar representation admits a nonzero constant Wightman family satisfying the spin-statistics hypotheses. -/
theorem constant_scalar_wightman_nonvacuous :
    ∃ (S : StarStructure trivialRep) (W : WightmanFamily Unit),
      (∀ n α f, W n α f = ∫ x, f x) ∧
      SpectrumCondition W ∧ PoincareCovariant trivialRep W ∧ Positivity S W ∧
      trivialRep.HasSpinParity 1 ∧ WeakLocality 1 W ∧ W 2 default ≠ 0 := by
  let S : StarStructure trivialRep :=
    ⟨1, by simp, by intro A B; simp [trivialRep]⟩
  let W : WightmanFamily Unit := fun _ _ => Measure.toTemperedDistribution volume
  have hW (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
      W n α f = ∫ x, f x := rfl
  refine ⟨S, W, hW, ?_, ?_, ?_, trivialRep_spinParity, ?_, ?_⟩
  · apply ZeroMomentumSpectrumCondition.toSpectrumCondition
    intro n α f hf
    simpa [hW, minkowskiFourier, minkowskiInner_zero_left] using hf
  · rw [trivialRep_covariant_iff]
    intro n a A f f' h α
    simp only [hW]
    let L := (lorentzEquiv n A).toHomeomorph.toMeasurableEquiv
    let P := L.trans (MeasurableEquiv.addRight (fun _ : Fin n => a))
    have hP : MeasurePreserving P volume volume :=
      (measurePreserving_add_right volume (fun _ : Fin n => a)).comp
        (measurePreserving_lorentzEquiv_n n A)
    rw [← hP.integral_comp' f']
    exact congrArg (fun g : (Fin n → Fin 4 → ℝ) → ℂ => ∫ x, g x) (funext h)
  · intro N F G hG
    let I (j : ℕ) := ∫ x, F j default x
    have hFactor (j k : ℕ) :
        (∫ x, G j k default default x) = (starRingEnd ℂ) (I j) * I k := by
      let e : (Fin j → Fin 4 → ℝ) × (Fin k → Fin 4 → ℝ) ≃ᵐ (Fin (j + k) → Fin 4 → ℝ) :=
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + k) => Fin 4 → ℝ) finSumFinEquiv)
      have he : MeasurePreserving e volume volume :=
        (volume_measurePreserving_piCongrLeft (fun _ : Fin (j + k) => Fin 4 → ℝ)
          (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j + k))).comp
          (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ))
      rw [← he.integral_comp']
      have hProd (x : (Fin j → Fin 4 → ℝ) × (Fin k → Fin 4 → ℝ)) :
          G j k default default (e x) =
            (starRingEnd ℂ) (F j default (fun i => x.1 (Fin.rev i))) * F k default x.2 := by
        have hLeft (i : Fin j) : e x (Fin.castAdd k i) = x.1 i := by
          change e x (finSumFinEquiv (Sum.inl i)) = x.1 i
          trans (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ)).symm x (Sum.inl i)
          · exact MeasurableEquiv.piCongrLeft_apply_apply
              (β := fun _ : Fin (j + k) => Fin 4 → ℝ)
              (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j + k))
              ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ)).symm x)
              (Sum.inl i)
          · rfl
        have hRight (i : Fin k) : e x (Fin.natAdd j i) = x.2 i := by
          change e x (finSumFinEquiv (Sum.inr i)) = x.2 i
          trans (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ)).symm x (Sum.inr i)
          · exact MeasurableEquiv.piCongrLeft_apply_apply
              (β := fun _ : Fin (j + k) => Fin 4 → ℝ)
              (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j + k))
              ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => Fin 4 → ℝ)).symm x)
              (Sum.inr i)
          · rfl
        simp [hG, hLeft, hRight]
      simp_rw [hProd]
      rw [MeasureTheory.Measure.volume_eq_prod,
        integral_prod_mul (fun x : Fin j → Fin 4 → ℝ =>
          (starRingEnd ℂ) (F j default (fun i => x (Fin.rev i)))) (F k default)]
      rw [integral_conj, reversal_integral]
    simp only [Fintype.sum_unique, show ∀ (i j : Unit), S.C i j = 1 from fun _ _ => rfl,
      Finset.prod_const_one, one_mul, hW]
    have hDefault (j : ℕ) (f : Fin j → Unit) : f = default := Subsingleton.elim _ _
    simp_rw [hDefault, hFactor, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
      ← Complex.normSq_eq_conj_mul_self]
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  · intro n α f f' _ hf
    simp only [one_pow, one_mul, hW]
    rw [← reversal_integral n f']
    exact congrArg (fun g : (Fin n → Fin 4 → ℝ) → ℂ => ∫ x, g x) (funext hf).symm
  · let b : ContDiffBump (0 : Fin 2 → Fin 4 → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    have hSupport : HasCompactSupport (Complex.ofRealCLM ∘ b) :=
      b.hasCompactSupport.comp_left rfl
    let f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
      hSupport.toSchwartzMap ((Complex.ofRealCLM.contDiff).comp b.contDiff)
    have hPos : 0 < ∫ x, b x := by
      apply b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        b.hasCompactSupport b.nonneg' (x := 0)
      rw [b.one_of_mem_closedBall (by simp [b])]
      exact one_ne_zero
    intro h
    have hF := congrArg (fun w : TemperedDistribution (Fin 2 → Fin 4 → ℝ) ℂ => w f) h
    change W 2 default f = 0 at hF
    rw [hW 2 default f] at hF
    change (∫ x, (b x : ℂ)) = 0 at hF
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hF
    exact hPos.ne' hF

end Coelestis.AdvancedQuantum
