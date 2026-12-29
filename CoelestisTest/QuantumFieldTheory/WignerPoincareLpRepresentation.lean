import CoelestisStatements.QuantumFieldTheory.WignerPoincareLpRepresentation

/-! QF-02 · A unit translation multiplies a nonzero L² section by i. -/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

private abbrev Rot := Equiv.Perm Unit
private noncomputable abbrev orbitMeasure : Measure Unit := Measure.dirac ()

local instance : DistribMulAction Rot ℝ where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private abbrev GroupSpace := Multiplicative ℝ ⋊[wignerTranslationAut ℝ Rot] Rot

private def pureTranslation : GroupSpace := ⟨Multiplicative.ofAdd 1, 1⟩

private noncomputable def pairing (a : ℝ) (_ : Unit) : ℝ := a * (Real.pi / 2)

example :
    ∃ W : GroupSpace →* (Lp ℂ 2 orbitMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 orbitMeasure),
      ∃ f : Lp ℂ 2 orbitMeasure, f () = 3 ∧ W pureTranslation f () = 3 * Complex.I ∧
        W (pureTranslation * pureTranslation) f () = -3 := by
  let boost : Unit → Rot := fun _ => 1
  have hBoost (x : Unit) : boost x • () = x := Subsingleton.elim _ _
  let ρ : MulAction.stabilizer Rot () →* (ℂ ≃ₗᵢ[ℂ] ℂ) := 1
  have hPreserve (g : Rot) : MeasurePreserving (fun x : Unit => g • x) orbitMeasure orbitMeasure := by
    have he : (fun x : Unit => g • x) = id := funext fun _ => Subsingleton.elim _ _
    rw [he]
    exact MeasurePreserving.id orbitMeasure
  have hFiber (g : Rot) : Measurable (fun z : Unit × ℂ =>
      ρ (wignerOrbitCocycle () boost hBoost g (g⁻¹ • z.1)) z.2) := by
    simpa [ρ] using (measurable_snd : Measurable (Prod.snd : Unit × ℂ → ℂ))
  obtain ⟨W, hW, _⟩ := wigner_poincare_lp_representation orbitMeasure pairing () boost hBoost ρ
    hPreserve hFiber (fun _ => measurable_const) (fun _ _ _ => by simp only [pairing, add_mul])
    (fun g a x => by cases x; rfl)
  have hLp : MemLp (fun _ : Unit => (3 : ℂ)) 2 orbitMeasure := memLp_const _
  let f := hLp.toLp (fun _ : Unit => (3 : ℂ))
  have hConst := hLp.coeFn_toLp
  have hValue : f () = 3 := by
    simpa [f, orbitMeasure, Filter.EventuallyEq, ae_dirac_eq] using hConst
  have hPhase : wignerTranslationPhase pairing 1 () = Complex.I := by
    simpa [wignerTranslationPhase, pairing, Complex.ofReal_div] using Complex.exp_pi_div_two_mul_I
  have hAct (h : Lp ℂ 2 orbitMeasure) : W pureTranslation h () = Complex.I * h () := by
    have hAt : W pureTranslation h () =
        wignerPoincareMap pairing () boost hBoost ρ 1 1 (⇑h) () := by
      simpa [pureTranslation, orbitMeasure, Filter.EventuallyEq, ae_dirac_eq] using
        hW pureTranslation h
    rw [hAt, wignerPoincareMap, wigner_induced_map_one, hPhase] <;> rfl
  refine ⟨W, f, hValue, ?_, ?_⟩
  · rw [hAct f, hValue, mul_comm]
  · rw [map_mul]
    change W pureTranslation (W pureTranslation f) () = -3
    rw [hAct (W pureTranslation f), hAct f, hValue, ← mul_assoc, Complex.I_mul_I] <;> norm_num

end Coelestis.QuantumFieldTheory
