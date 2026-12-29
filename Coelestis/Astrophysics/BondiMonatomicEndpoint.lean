import Coelestis.Astrophysics.BondiPolytropic
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · The monatomic Bondi endpoint

At γ = 5/3 a differentiable steady flow obeying the local wind and
Bernoulli identities cannot reach the sound speed at a positive radius.
At the critical normalized flux, the subsonic root of the endpoint
Bernoulli equation tends to Mach one at zero radius from above.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- At γ = 5/3 the local Bernoulli and wind equations rule out an ordinary
sonic point at positive radius when the ambient sound speed is positive. -/
theorem bondi_monatomic_no_positive_sonic_point {G M c r a v vPrime : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hv : 0 < v)
    (hBern : v ^ 2 / 2 + 3 * a / 2 - G * M / r = 3 * c ^ 2 / 2)
    (hWind : r ^ 2 * (v ^ 2 - a) * vPrime = v * (2 * a * r - G * M)) :
    v ^ 2 ≠ a := by
  intro hSonic
  rw [hSonic, sub_self, mul_zero, zero_mul, eq_comm, mul_eq_zero] at hWind
  have hBalance := hWind.resolve_left hv.ne'
  have hGravity : G * M / r = 2 * a := by
    apply (div_eq_iff hr.ne').2
    linarith
  rw [hSonic, hGravity] at hBern
  nlinarith only [hBern, sq_pos_of_pos hc]

/-- For x = r c∞² / (GM), t = √Mach, and normalized flux λ = 1/4,
the endpoint Bernoulli equation is this polynomial identity. -/
def IsBondiMonatomicSubsonicRoot (x t : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ t ^ 4 + 3 = 4 * t * (1 + 3 * x / 2)

/-- At each positive normalized radius there is exactly one critical subsonic root. -/
theorem bondi_monatomic_subsonic_root_unique (x : ℝ) (hx : 0 < x) :
    ∃! t, IsBondiMonatomicSubsonicRoot x t := by
  let P (t : ℝ) := t ^ 4 + 3 - 4 * t * (1 + 3 * x / 2)
  have hCont : Continuous P := by dsimp [P]; fun_prop
  have hZero : 0 < P 0 := by norm_num [P]
  have hOne : P 1 < 0 := by dsimp [P]; linarith
  obtain ⟨t, ht, htZero⟩ := intermediate_value_Icc'
    (show (0 : ℝ) ≤ 1 from zero_le_one) hCont.continuousOn
    (show (0 : ℝ) ∈ Icc (P 1) (P 0) from ⟨hOne.le, hZero.le⟩)
  have hDomain : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro hEq
      exact hZero.ne' (hEq ▸ htZero)
    · intro hEq
      exact hOne.ne (hEq ▸ htZero)
  have hAnti : StrictAntiOn P (Icc (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) hCont.continuousOn
    rw [interior_Icc]
    intro z hz
    have hDeriv : HasDerivAt P (4 * z ^ 3 - 4 * (1 + 3 * x / 2)) z := by
      dsimp [P]
      convert ((hasDerivAt_pow 4 z).add_const 3).fun_sub
        (((hasDerivAt_id z).const_mul 4).mul_const (1 + 3 * x / 2)) using 1 <;> norm_num
    rw [hDeriv.deriv]
    have hPower : z ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hz.1.le hz.2.le 3
    linarith
  refine ⟨t, ⟨hDomain, sub_eq_zero.mp htZero⟩, ?_⟩
  intro u hu
  have huZero : P u = 0 := sub_eq_zero.mpr hu.2
  exact hAnti.injOn ⟨hu.1.1.le, hu.1.2.le⟩ ht (huZero.trans htZero.symm)

/-- The critical subsonic normalized profile approaches unit Mach number
as the normalized radius approaches zero from above. -/
theorem bondi_monatomic_subsonic_mach_at_zero :
    ∃ t : ℝ → ℝ,
      (∀ x > 0, IsBondiMonatomicSubsonicRoot x (t x)) ∧
      Tendsto (fun x => t x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  classical
  let t (x : ℝ) : ℝ := if hx : 0 < x then
    Classical.choose (bondi_monatomic_subsonic_root_unique x hx).exists else 1
  have hRoot (x : ℝ) (hx : 0 < x) : IsBondiMonatomicSubsonicRoot x (t x) := by
    simpa only [t, dite_eq_left hx] using
      Classical.choose_spec (bondi_monatomic_subsonic_root_unique x hx).exists
  refine ⟨t, hRoot, ?_⟩
  have hLimit : Tendsto t (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro u hu
      have hRadius : 0 < (1 - u) ^ 2 / 2 := by positivity
      have hSmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < (1 - u) ^ 2 / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds hRadius)
      filter_upwards [eventually_mem_nhdsWithin, hSmall] with x hx hSmall
      obtain ⟨⟨hPos, hSub⟩, hEq⟩ := hRoot x hx
      have hFactor : (1 - t x) ^ 2 * (t x ^ 2 + 2 * t x + 3) = 6 * x * t x := by
        linear_combination hEq
      have hGap : (1 - t x) ^ 2 ≤ 2 * x := by
        have hLower := mul_le_mul_of_nonneg_left
          (show 3 ≤ t x ^ 2 + 2 * t x + 3 by nlinarith) (sq_nonneg (1 - t x))
        have hUpper := mul_le_mul_of_nonneg_left hSub.le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Set.mem_Ioi.mp hx).le)
        linarith
      by_contra! hLe
      have hCompare : (1 - u) ^ 2 ≤ (1 - t x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    · intro u hu
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact (hRoot x hx).1.2.trans hu
  simpa using hLimit.pow 2

end Coelestis.Astrophysics
