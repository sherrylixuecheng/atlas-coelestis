import Coelestis.Astrophysics.BondiIsothermalClassicalGlobal

/-!
# AC-16 · Uniqueness of the selected isothermal Bondi flow on positive radii

Positive-radius mass conservation with the critical flux determines density
from speed. Substituting this expression in the Bernoulli equation reduces
the physical fields to the selected isothermal Mach root, which is unique
at each positive radius. The previously constructed flow supplies existence.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- The inward-accelerating branch crosses the sound speed at the sonic radius. -/
def IsBondiIsothermalTransonic (p : BondiPhysicalParameters) (v : ℝ → ℝ) : Prop :=
  (∀ r, 0 < r → r < p.sonicRadius → p.c < v r) ∧
  v p.sonicRadius = p.c ∧
  (∀ r, p.sonicRadius < r → v r < p.c)

/-- The selected isothermal Bondi solution exists and any other solution on
the same branch has the same density and speed on the positive radius axis. -/
theorem bondi_isothermal_positive_axis_exists_unique (p : BondiPhysicalParameters) :
    ∃ S : BondiGlobalSolution p,
      IsBondiIsothermalTransonic p S.v ∧
      (∀ r > 0, DifferentiableAt ℝ S.ρ r ∧ HasDerivAt S.v (S.vPrime r) r) ∧
      ∀ T : BondiGlobalSolution p, IsBondiIsothermalTransonic p T.v →
        Set.EqOn T.ρ S.ρ (Set.Ioi 0) ∧ Set.EqOn T.v S.v (Set.Ioi 0) := by
  obtain ⟨S, m, hm, hDensity, hVelocity, hDiff, _⟩ := bondi_isothermal_classical_global_solution p
  have hrs := bondi_sonicRadius_pos p
  have hSelected : IsBondiIsothermalTransonic p S.v := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hInner
      have hx := div_pos hr hrs
      have hM := (hm _ hx).2.2.1 ((div_lt_one hrs).2 hInner)
      calc
        p.c = p.c * 1 := (mul_one _).symm
        _ < p.c * m (r / p.sonicRadius) := mul_lt_mul_of_pos_left hM p.hc
        _ = S.v r := (congrFun hVelocity r).symm
    · have hM := (hm 1 one_pos).2.2.2.2 rfl
      simpa only [div_self hrs.ne', hM, bondiVelocity, mul_one] using congrFun hVelocity p.sonicRadius
    · intro r hOuter
      have hx := div_pos (hrs.trans hOuter) hrs
      have hM := (hm _ hx).2.2.2.1 ((one_lt_div hrs).2 hOuter)
      calc
        S.v r = p.c * m (r / p.sonicRadius) := congrFun hVelocity r
        _ < p.c * 1 := mul_lt_mul_of_pos_left hM p.hc
        _ = p.c := mul_one _
  refine ⟨S, hSelected, hDiff, ?_⟩
  intro T hTransit
  have hPointwise (r : ℝ) (hr : 0 < r) : T.ρ r = S.ρ r ∧ T.v r = S.v r := by
    let x := r / p.sonicRadius
    let w := T.v r / p.c
    have hx : 0 < x := div_pos hr hrs
    have hFields := T.positive r hr
    have hw : 0 < w := div_pos hFields.2 p.hc
    have hRad : p.sonicRadius * x = r := mul_div_cancel₀ _ hrs.ne'
    have hSpeed : p.c * w = T.v r := mul_div_cancel₀ _ p.hc.ne'
    have hRec := bondi_reconstruction_continuity p hx hw
    rw [hRad, bondiVelocity, hSpeed] at hRec
    have hDensityT : T.ρ r = bondiDensity p x w := by
      have hCommon :
          (4 * Real.pi * r ^ 2 * T.v r) * T.ρ r =
            (4 * Real.pi * r ^ 2 * T.v r) * bondiDensity p x w := by
        calc
          _ = 4 * Real.pi * r ^ 2 * T.ρ r * T.v r := by ring
          _ = p.massFlux := T.continuity r hr
          _ = 4 * Real.pi * r ^ 2 * bondiDensity p x w * T.v r := hRec.symm
          _ = _ := by ring
      exact mul_left_cancel₀ (mul_pos (mul_pos (by positivity) (pow_pos hr 2)) hFields.2).ne'
        hCommon
    have hLog : Real.log (T.ρ r) = Real.log p.ρinf + 3 / 2 - 2 * Real.log x - Real.log w := by
      rw [hDensityT, bondiDensity,
        Real.log_div (mul_pos p.hρinf (Real.exp_pos _)).ne' (mul_ne_zero (pow_ne_zero 2 hx.ne') hw.ne'),
        Real.log_mul p.hρinf.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (pow_ne_zero 2 hx.ne') hw.ne', Real.log_pow]
      ring
    have hGrav : p.G * p.M / r = 2 * p.c ^ 2 / x := by
      have hSonicGravity : p.G * p.M / p.sonicRadius = 2 * p.c ^ 2 := by
        unfold BondiPhysicalParameters.sonicRadius
        field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
      calc
        _ = (p.G * p.M / p.sonicRadius) / x := by
          dsimp [x]
          field_simp [hr.ne', hrs.ne']
        _ = _ := by rw [hSonicGravity]
    have hBern := T.bernoulli r hr
    rw [hLog, hGrav, ← hSpeed] at hBern
    have hPotential : bondiMachPotential w = bondiRadiusPotential x := by
      apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
      unfold bondiMachPotential bondiRadiusPotential
      linear_combination hBern
    have hRoot : IsBondiIsothermalMach x w := by
      refine ⟨hw, hPotential, ?_, ?_, ?_⟩
      · intro hxInner
        exact (one_lt_div p.hc).2 (hTransit.1 r hr ((div_lt_one hrs).1 hxInner))
      · intro hxOuter
        exact (div_lt_one p.hc).2 (hTransit.2.2 r ((one_lt_div hrs).1 hxOuter))
      · intro hxSonic
        have hrSonic : r = p.sonicRadius := (div_eq_one_iff_eq hrs.ne').1 hxSonic
        dsimp only [w]
        rw [hrSonic, hTransit.2.1, div_self p.hc.ne']
    have hMachEq : w = m x := (bondi_isothermal_mach_unique x hx).unique hRoot (hm x hx)
    refine ⟨?_, ?_⟩
    · rw [hDensityT, hMachEq]
      exact (congrFun hDensity r).symm
    · rw [← hSpeed, hMachEq]
      exact (congrFun hVelocity r).symm
  exact ⟨fun r hr => (hPointwise r hr).1, fun r hr => (hPointwise r hr).2⟩

end Coelestis.Astrophysics
