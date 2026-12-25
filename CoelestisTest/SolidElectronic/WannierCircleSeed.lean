import Coelestis.SolidElectronic.WannierCircleSeed

/-!
# Tests for BS-10 · continuous unit Bloch seed on the circle

**Witness.** A non-constant rank-one projector family on `ℂ²` over the Brillouin circle
`ℝ/ℤ`. With `z = e^{2πit}` the matrix is `[[(1 + Re z)/2, Im z/2], [Im z/2, (1 − Re z)/2]]`. It
projects onto the half-angle line `(cos πt, sin πt)`, whose spanning vector changes sign once
around the circle: the naive real section is not periodic, which is exactly the endpoint
mismatch the theorem's phase correction removes. Continuity, idempotence, nonvanishing and the
rank-one condition are all checked, so the theorem produces a continuous unit section.

**Known answers.** At `t = 0` the projector is `diag(1, 0)` (it fixes `e₀` and kills `e₁`), and
at `t = 1/2` it is `diag(0, 1)`.
-/

set_option autoImplicit false

namespace CoelestisTest.SolidElectronic
open Coelestis.SolidElectronic

private noncomputable def Xc (t : AddCircle (1 : ℝ)) : ℝ := ((AddCircle.toCircle t : Circle) : ℂ).re
private noncomputable def Yc (t : AddCircle (1 : ℝ)) : ℝ := ((AddCircle.toCircle t : Circle) : ℂ).im

@[fun_prop] private lemma Xc_cont : Continuous Xc :=
  Complex.continuous_re.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
@[fun_prop] private lemma Yc_cont : Continuous Yc :=
  Complex.continuous_im.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)

private lemma XY_mk (x : ℝ) : Xc (x : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * x) ∧
    Yc (x : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * x) := by
  simp only [Xc, Yc, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  constructor
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

/-- Elementary matrix unit `v ↦ v j • e_i`. -/
private noncomputable def Eij (i j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  (ContinuousLinearMap.proj j).smulRight (Pi.single i (1 : ℂ))

private noncomputable def Mc (t : AddCircle (1 : ℝ)) : Fin 2 → Fin 2 → ℂ :=
  ![![((1 + Xc t) / 2 : ℝ), (Yc t / 2 : ℝ)], ![(Yc t / 2 : ℝ), ((1 - Xc t) / 2 : ℝ)]]

private noncomputable def Pc (t : AddCircle (1 : ℝ)) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ∑ i, ∑ j, Mc t i j • Eij i j

private lemma Pc_cont : Continuous Pc := by
  have hM : ∀ i j, Continuous fun t => Mc t i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Mc, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
] <;> fun_prop
  unfold Pc
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hM i j).smul continuous_const

private lemma Pc_apply (t : AddCircle (1 : ℝ)) (v : Fin 2 → ℂ) (k : Fin 2) :
    Pc t v k = ∑ j, Mc t k j * v j := by
  simp [Pc, Eij, Fin.sum_univ_two, Pi.single_apply]
  fin_cases k <;> simp

/-- The half-angle line `(cos πx, sin πx)`. -/
private noncomputable def ψc (x : ℝ) : Fin 2 → ℂ := ![(Real.cos (Real.pi * x) : ℂ), (Real.sin (Real.pi * x) : ℂ)]

private lemma ψc_dot (x : ℝ) : ψc x 0 * ψc x 0 + ψc x 1 * ψc x 1 = 1 := by
  simp only [ψc, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]; simp

private lemma Pc_mk (x : ℝ) (v : Fin 2 → ℂ) :
    Pc (x : AddCircle (1 : ℝ)) v = (ψc x 0 * v 0 + ψc x 1 * v 1) • ψc x := by
  obtain ⟨hX, hY⟩ := XY_mk x
  have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
  have hc : (1 + Real.cos (2 * Real.pi * x)) / 2 = Real.cos (Real.pi * x) ^ 2 := by
    rw [h2, Real.cos_two_mul]; ring
  have hs : (1 - Real.cos (2 * Real.pi * x)) / 2 = Real.sin (Real.pi * x) ^ 2 := by
    rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
  have hcs : Real.sin (2 * Real.pi * x) / 2 = Real.cos (Real.pi * x) * Real.sin (Real.pi * x) := by
    rw [h2, Real.sin_two_mul]; ring
  funext k
  rw [Pc_apply, Fin.sum_univ_two]
  fin_cases k <;>
    simp only [Mc, ψc, hX, hY, hc, hs, hcs, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;> push_cast <;> ring

private lemma Pc_proj : ∀ t v, Pc t (Pc t v) = Pc t v := by
  intro t v
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hd := ψc_dot x
  rw [Pc_mk, Pc_mk]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ψc x 0 * ((ψc x 0 * v 0 + ψc x 1 * v 1) * ψc x 0) +
      ψc x 1 * ((ψc x 0 * v 0 + ψc x 1 * v 1) * ψc x 1) =
      (ψc x 0 * v 0 + ψc x 1 * v 1) * (ψc x 0 * ψc x 0 + ψc x 1 * ψc x 1) by ring, hd, mul_one]

private lemma Pc_fix (x : ℝ) : Pc (x : AddCircle (1 : ℝ)) (ψc x) = ψc x := by
  rw [Pc_mk, ψc_dot, one_smul]

private lemma ψc_ne (x : ℝ) : ψc x ≠ 0 := by
  intro h
  have := ψc_dot x
  rw [h] at this
  simp at this

private lemma Pc_line : ∀ t v w, Pc t v = v → Pc t w = w → v ≠ 0 → ∃ a : ℂ, w = a • v := by
  intro t v w hv hw hv0
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [Pc_mk] at hv hw
  set α := ψc x 0 * v 0 + ψc x 1 * v 1
  set β := ψc x 0 * w 0 + ψc x 1 * w 1
  have hα : α ≠ 0 := by
    intro h0; apply hv0; rw [← hv, h0, zero_smul]
  refine ⟨β / α, ?_⟩
  rw [← hv, ← hw, smul_smul, div_mul_cancel₀ _ hα]

/-- **Witness.** The theorem yields a continuous unit section of the half-angle line family. -/
example : ∃ u : C(AddCircle (1 : ℝ), Fin 2 → ℂ), ∀ t, Pc t (u t) = u t ∧ ‖u t‖ = 1 :=
  wannier_circle_projector_unit_section 1 one_pos Pc Pc_cont Pc_proj
    (fun t => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨ψc x, by rw [Pc_fix]; exact ψc_ne x⟩)
    Pc_line

/-- **Known answers.** `P(0) = diag(1, 0)` and `P(1/2) = diag(0, 1)`. -/
example : Pc ((0 : ℝ) : AddCircle (1 : ℝ)) ![1, 0] = ![1, 0] ∧
    Pc ((0 : ℝ) : AddCircle (1 : ℝ)) ![0, 1] = 0 ∧
    Pc ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ![0, 1] = ![0, 1] := by
  have hc : Real.cos (Real.pi * (1 / 2)) = 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Pc_mk] <;> simp only [ψc, hc, hs] <;> funext k <;> fin_cases k <;>
    simp

end CoelestisTest.SolidElectronic
