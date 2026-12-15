import A4Proof.MainAssembly
import Mathlib.Analysis.Complex.Basic

/- Independent transcription of Lavoura and Milagre, arXiv:2611.05475v1,
Eqs. (2), (3), and (43)–(47). Load after building the release. -/
namespace A4ReleaseAudit

open A4Proof ComplexConjugate

abbrev Field := ℂ × ℂ

def asReal (u : Field) : Doublet := ⟨u.1.re, u.1.im, u.2.re, u.2.im⟩

def asComplex (u : Doublet) : Field := (⟨u.a, u.b⟩, ⟨u.c, u.d⟩)

example (u : Field) : asComplex (asReal u) = u := rfl
example (u : Doublet) : asReal (asComplex u) = u := rfl

noncomputable def overlap (u v : Field) : ℂ := conj u.1 * v.1 + conj u.2 * v.2

noncomputable def eq3 (l : Couplings) (u v w : Field) : ℝ :=
  let x := (overlap u u).re
  let y := (overlap v v).re
  let z := (overlap w w).re
  let a := overlap u v
  let b := overlap v w
  let c := overlap w u
  (l.l0 + l.l3) / 3 * (x^2 + y^2 + z^2)
    + (2*l.l0 - l.l3) / 3 * (x*y + y*z + z*x)
    + (l.l1 + l.l2) / 2 * (Complex.normSq a + Complex.normSq b + Complex.normSq c)
    + (l.l1 - l.l2) / 2 * (a^2 + b^2 + c^2).re
    + l.l4 / 2 * (a^2 + b^2 + c^2).im

private theorem real_overlap (u v : Field) : re (asReal u) (asReal v) = (overlap u v).re := by
  simp only [re, asReal, overlap, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem imag_overlap (u v : Field) : im (asReal u) (asReal v) = (overlap u v).im := by
  simp only [im, asReal, overlap, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem eq3_agrees (l : Couplings) (u v w : Field) :
    eq3 l u v w = potential l (asReal u) (asReal v) (asReal w) := by
  simp only [eq3, potential, edge, real_overlap, imag_overlap, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def paperConditions (l : Couplings) : Prop :=
  let a := l.l0
  let b := l.l1
  let c := l.l2
  let d := l.l3
  let e := l.l4
  let r := Real.sqrt ((b-c)^2 + e^2)
  a+d ≥ 0 ∧ a+b ≥ 0 ∧ a+(b+3*c-Real.sqrt 3*|e|)/4 ≥ 0 ∧
  a+d/4+3*(b+c-r)/8 ≥ 0 ∧ a+d/4 ≥ 0 ∧
  ¬ (|e|-2*Real.sqrt 3*c < 0 ∧ a+(4*b*c-e^2)/(16*c) < 0) ∧
  ¬ (|3*(c-b)-Real.sqrt 3*e|-3*(3*b+c-Real.sqrt 3*e) < 0 ∧
       a+(4*b*c-e^2)/(4*(3*b+c-Real.sqrt 3*e)) < 0) ∧
  ¬ (|3*(c-b)+Real.sqrt 3*e|-3*(3*b+c+Real.sqrt 3*e) < 0 ∧
       a+(4*b*c-e^2)/(4*(3*b+c+Real.sqrt 3*e)) < 0) ∧
  ¬ (max 0 (2*a)-d < 0 ∧ max (-b-c-2*d) (b+c+6*a*d/(a+d))-r < 0)

theorem conditions_agree (l : Couplings) : paperConditions l ↔ C l := by
  simp only [paperConditions, sub_neg, not_and, not_lt]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩

theorem paper_suffices (l : Couplings) (h : paperConditions l) (u v w : Field) :
    0 ≤ eq3 l u v w := by
  rw [eq3_agrees]
  exact main_conjecture l ((conditions_agree l).mp h) (asReal u) (asReal v) (asReal w)

#print axioms paper_suffices

end A4ReleaseAudit
