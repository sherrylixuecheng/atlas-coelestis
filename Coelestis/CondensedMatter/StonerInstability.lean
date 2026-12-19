import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Mean-field Stoner curvature criterion (CD-25)

Use a zero-temperature band energy per spin as a differentiable function of
occupation. The derivative of the chemical potential at the unpolarized
occupation equals the reciprocal of the positive density of states per spin.
At fixed total filling the occupations are shifted by plus and minus half the
polarization, and the exchange term is minus I times its square divided by four.
Differentiation gives the paramagnetic curvature. The criterion concerns negative
quadratic curvature, leaving the zero-curvature case to higher-order terms.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Stoner energy at fixed total filling in the per-spin DOS convention. -/
noncomputable def stonerEnergy (band : ℝ → ℝ) (n₀ I m : ℝ) : ℝ :=
  band (n₀ + m / 2) + band (n₀ - m / 2) - I * m ^ 2 / 4

/-- The origin is stationary and the sign of its curvature gives the
Stoner criterion for quadratic instability. -/
theorem stoner_curvature {band μ : ℝ → ℝ} {n₀ I g : ℝ}
    (hg : 0 < g) (hband : ∀ n, HasDerivAt band (μ n) n)
    (hμ : HasDerivAt μ (1 / g) n₀) :
    deriv (stonerEnergy band n₀ I) 0 = 0 ∧
    deriv (deriv (stonerEnergy band n₀ I)) 0 = (1 / g - I) / 2 ∧
    (deriv (deriv (stonerEnergy band n₀ I)) 0 < 0 ↔ 1 < I * g) := by
  have plus (m : ℝ) : HasDerivAt (fun x => n₀ + x / 2) (1 / 2) m := by
    simpa using ((hasDerivAt_id m).div_const 2).const_add n₀
  have minus (m : ℝ) : HasDerivAt (fun x => n₀ - x / 2) (-(1 / 2)) m := by
    simpa using ((hasDerivAt_id m).div_const 2).const_sub n₀
  have hderiv (m : ℝ) :
      deriv (stonerEnergy band n₀ I) m =
        μ (n₀ + m / 2) * (1 / 2) + μ (n₀ - m / 2) * (-(1 / 2)) - I * m / 2 := by
    have hp : HasDerivAt (fun x => band (n₀ + x / 2)) (μ (n₀ + m / 2) * (1 / 2)) m :=
      HasDerivAt.comp m (h := fun x : ℝ => n₀ + x / 2) (h₂ := band)
        (hband (n₀ + m / 2)) (plus m)
    have hm : HasDerivAt (fun x => band (n₀ - x / 2)) (μ (n₀ - m / 2) * (-(1 / 2))) m :=
      HasDerivAt.comp m (h := fun x : ℝ => n₀ - x / 2) (h₂ := band)
        (hband (n₀ - m / 2)) (minus m)
    have hex := (((hasDerivAt_id m).pow 2).const_mul I).div_const 4
    calc
      deriv (stonerEnergy band n₀ I) m = _ := ((hp.add hm).sub hex).deriv
      _ = _ := by simp only [id_eq]; ring
  have hμplus : HasDerivAt μ (1 / g) (n₀ + 0 / 2) := by simpa using hμ
  have hμminus : HasDerivAt μ (1 / g) (n₀ - 0 / 2) := by simpa using hμ
  have hp : HasDerivAt (fun x => μ (n₀ + x / 2)) (1 / g * (1 / 2)) 0 :=
    HasDerivAt.comp 0 (h := fun x : ℝ => n₀ + x / 2) (h₂ := μ) hμplus (plus 0)
  have hm : HasDerivAt (fun x => μ (n₀ - x / 2)) (1 / g * (-(1 / 2))) 0 :=
    HasDerivAt.comp 0 (h := fun x : ℝ => n₀ - x / 2) (h₂ := μ) hμminus (minus 0)
  have hex := ((hasDerivAt_id (0 : ℝ)).const_mul I).div_const 2
  have hcurv : deriv (deriv (stonerEnergy band n₀ I)) 0 = (1 / g - I) / 2 := by
    rw [funext hderiv]
    calc
      deriv (fun m => μ (n₀ + m / 2) * (1 / 2) +
          μ (n₀ - m / 2) * (-(1 / 2)) - I * m / 2) 0 = _ :=
        (((hp.mul_const (1 / 2)).add (hm.mul_const (-(1 / 2)))).sub hex).deriv
      _ = _ := by ring
  refine ⟨?_, hcurv, ?_⟩
  · rw [hderiv]
    ring_nf
  · rw [hcurv]
    have hsign : (1 / g - I) / 2 < 0 ↔ 1 / g < I := by constructor <;> intro h <;> linarith
    exact hsign.trans (div_lt_iff₀ hg)

end Coelestis.CondensedMatter
