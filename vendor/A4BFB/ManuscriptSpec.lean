import SpecBridge

/-! A direct transcription of Eqs. (1)–(5) of the manuscript. The imported
module transcribes Lavoura and Milagre in complex coordinates. -/
namespace A4Manuscript

open A4Proof A4ReleaseAudit

/-- The two-by-two quadratic form vᵀ M v in Eqs. (1) and (2). -/
noncomputable def block (l : Couplings) (z : ℂ) : ℝ :=
  z.re * (l.l1 * z.re + l.l4 / 2 * z.im) +
  z.im * (l.l4 / 2 * z.re + l.l2 * z.im)

/-- Eq. (2), using the cyclic Gram entries G₁₂, G₂₃, G₃₁ in that order. -/
noncomputable def eq2 (l : Couplings) (u v w : Field) : ℝ :=
  let n1 := (overlap u u).re
  let n2 := (overlap v v).re
  let n3 := (overlap w w).re
  l.l0 / 3 * (n1 + n2 + n3)^2 +
    l.l3 / 3 * (n1^2 + n2^2 + n3^2 - (n1*n2 + n2*n3 + n3*n1)) +
    block l (overlap u v) + block l (overlap v w) + block l (overlap w u)

theorem potential_agrees (l : Couplings) (u v w : Field) :
    eq2 l u v w = A4ReleaseAudit.eq3 l u v w := by
  simp only [eq2, block, A4ReleaseAudit.eq3, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- The five tests in Eq. (3), the three guarded tests in Eq. (4), and Eq. (5). -/
noncomputable def conditions (l : Couplings) : Prop :=
  let r := Real.sqrt ((l.l1 - l.l2)^2 + l.l4^2)
  let s := (l.l1 + l.l2 - r) / 2
  let h := (l.l1 + l.l2 + r) / 2
  let Δ := 4*l.l1*l.l2 - l.l4^2
  let tMinus := 3*l.l1 + l.l2 - Real.sqrt 3*l.l4
  let tPlus := 3*l.l1 + l.l2 + Real.sqrt 3*l.l4
  0 ≤ l.l0 + l.l3 ∧ 0 ≤ l.l0 + l.l1 ∧
  0 ≤ l.l0 + (l.l1 + 3*l.l2 - Real.sqrt 3*|l.l4|)/4 ∧
  0 ≤ l.l0 + (l.l3 + 3*s)/4 ∧ 0 ≤ l.l0 + l.l3/4 ∧
  (|l.l4| < 2*Real.sqrt 3*l.l2 → 0 ≤ l.l0 + Δ/(16*l.l2)) ∧
  (|3*(l.l2-l.l1) - Real.sqrt 3*l.l4| < 3*tMinus → 0 ≤ l.l0 + Δ/(4*tMinus)) ∧
  (|3*(l.l2-l.l1) + Real.sqrt 3*l.l4| < 3*tPlus → 0 ≤ l.l0 + Δ/(4*tPlus)) ∧
  (max 0 (2*l.l0) < l.l3 →
    h ≤ -l.l3 ∨ (-3*l.l0*l.l3)/(l.l0+l.l3) ≤ s)

private theorem eq5_alternatives (a b c d r : ℝ) :
    ((b+c+r)/2 ≤ -d ∨ (-3*a*d)/(a+d) ≤ (b+c-r)/2) ↔
      r ≤ max (-b-c-2*d) (b+c+6*a*d/(a+d)) := by
  rw [le_max_iff]
  have scale : 6*a*d/(a+d) = -2*((-3*a*d)/(a+d)) := by ring
  rw [scale]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])

theorem conditions_agree (l : Couplings) :
    conditions l ↔ A4ReleaseAudit.paperConditions l := by
  simp only [conditions, A4ReleaseAudit.paperConditions, sub_neg, not_and, not_lt,
    eq5_alternatives]
  have normalized_D (r : ℝ) :
      l.l0 + (l.l3 + 3*((l.l1+l.l2-r)/2))/4 =
        l.l0 + l.l3/4 + 3*(l.l1+l.l2-r)/8 := by ring
  rw [normalized_D]

/-- The manuscript's sufficiency statement, for three arbitrary complex doublets. -/
theorem manuscript_suffices (l : Couplings) (hc : conditions l) (u v w : Field) :
    0 ≤ eq2 l u v w := by
  rw [potential_agrees]
  exact A4ReleaseAudit.paper_suffices l ((conditions_agree l).mp hc) u v w

#print axioms manuscript_suffices

end A4Manuscript
