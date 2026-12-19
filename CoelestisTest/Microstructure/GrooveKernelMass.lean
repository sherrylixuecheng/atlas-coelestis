import Coelestis.Microstructure.GrooveKernelMass

set_option autoImplicit false
open scoped ContDiff FourierTransform SchwartzMap

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

/-- A real even bump, viewed as a complex Schwartz multiplier, witnesses
normalization and exercises both boundary conclusions. -/
example :
    ∃ f : 𝓢(ℝ, ℂ), f 0 = 1 ∧ (∀ x : ℝ, f (-x) = f x) ∧
      grooveTail ((𝓕 f).postcompCLM Complex.reCLM) 0 = 1 / 2 ∧
      deriv ((𝓕 f).postcompCLM Complex.reCLM) 0 = 0 := by
  let bump : ContDiffBump (0 : ℝ) := default
  let g : ℝ → ℂ := fun x => (bump x : ℂ)
  have hg : HasCompactSupport g :=
    HasCompactSupport.comp_left bump.hasCompactSupport Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp bump.contDiff
  let f := hg.toSchwartzMap hs
  have h0 : f 0 = 1 := by
    change (bump 0 : ℂ) = 1
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)] <;> simp
  have he (x : ℝ) : f (-x) = f x := by
    change (bump (-x) : ℂ) = (bump x : ℂ)
    exact congrArg Complex.ofReal (bump.neg x)
  exact ⟨f, h0, he, groove_kernel_mass f h0 he⟩

end CoelestisTest.Microstructure
