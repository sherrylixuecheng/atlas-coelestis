import Coelestis.Elasticity.RiceOpenCrackStrip

/-! EA-23 tests: a Cartesian strip with a nonzero, non-constant current component.

The strip is the identity chart, `U = (1, 0)`, `V = (0, 1)`, with `P(t, s) = s + 2` and
`Q = 0`. The local jet holds with `a = 0`, `b = 1`, `c = 0`. On both crack faces the
second-column stress vanishes, so the face current is zero while the bulk stress and
displacement gradient are nonzero. Both contour integrals equal `5/2`. -/

set_option autoImplicit false

open Set Filter Topology
open MeasureTheory
namespace Coelestis.Elasticity

example (W : ℝ) (u : Fin 2 → ℝ) :
    riceCurrent W (fun _ j => if j = 0 then 2 else 0) u 1 = 0 :=
  rice_current_crack_face_zero W u (by simp)

example : (∫ _s in (0 : ℝ)..1, (3 : ℝ) * 1 - 0 * 2) = 3 := by norm_num

private def stripP : ℝ × ℝ → ℝ := fun z => z.2 + 2
private def stripQ : ℝ × ℝ → ℝ := fun _ => 0
private def stripU : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)
private def stripV : ℝ × ℝ → ℝ × ℝ := fun _ => (0, 1)

/-- A traction-free face stress: the second column vanishes, the first does not. -/
private def faceStress : Fin 2 → Fin 2 → ℝ := fun _ j => if j = 0 then 3 else 0

/-- Known answer: the bulk current component `W - Σᵢ σᵢ₀ uᵢ = 2 - (3·1 + 3·4) = -13`,
while the face component vanishes. -/
example : riceCurrent 2 faceStress ![1, 4] 0 = -13 ∧ riceCurrent 2 faceStress ![1, 4] 1 = 0 := by
  constructor
  · norm_num [riceCurrent, faceStress, Fin.sum_univ_two]
  · exact rice_current_crack_face_zero 2 ![1, 4] (fun _ => by simp [faceStress])

/-- Known answer: the contour integral at `t = 0` is `∫₀¹ (s + 2) ds = 5/2`. -/
example : (∫ s in (0 : ℝ)..1,
    stripP (0, s) * (stripV (0, s)).2 - stripQ (0, s) * (stripV (0, s)).1) = 5 / 2 := by
  have hShift : (∫ s in (0 : ℝ)..1, s + 2) = ∫ s in (0 : ℝ) + 2..1 + 2, s :=
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x) 2
  simp only [stripP, stripQ, stripV, mul_one, zero_mul, sub_zero]
  rw [hShift, integral_id]
  norm_num

/-- Non-vacuity witness: every hypothesis of `rice_open_crack_strip` is discharged. -/
example : (∫ s in (0 : ℝ)..1,
      stripP (0, s) * (stripV (0, s)).2 - stripQ (0, s) * (stripV (0, s)).1) =
    ∫ s in (0 : ℝ)..1, stripP (1, s) * (stripV (1, s)).2 - stripQ (1, s) * (stripV (1, s)).1 :=
  rice_open_crack_strip stripP stripQ stripU stripV
    (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun z => hasFDerivAt_snd.add_const 2)
    (fun z => hasFDerivAt_const 0 z)
    (fun z => hasFDerivAt_const (1, 0) z)
    (fun z => hasFDerivAt_const (0, 1) z)
    (fun _ => by simp)
    (fun _ => ⟨0, 1, 0, by simp [stripU], by simp [stripV], by simp [stripU],
      by simp [stripV]⟩)
    (fun _ _ _ => ⟨rfl, 2, faceStress, ![1, 4],
      (rice_current_crack_face_zero 2 ![1, 4] (fun _ => by simp [faceStress])).symm,
      fun _ => by simp [faceStress]⟩)

end Coelestis.Elasticity

/-!
## Tests for EA-23.2 · J-integral on contours between flat traction-free faces

1. **The hypotheses can hold together with a nonzero field**: the displacement `u = (x, x)` with
   energy `W(H) = H₀₀` (stress `S₀₀ = 1`, all other components zero, so the faces `y = 0` and
   `y = 1` are traction-free) and the identity strip satisfies every hypothesis of
   `rice_elastic_notch_strip`.
2. **Known answer** for the current: uniaxial stress `σ₀₀ = 1` parallel to the faces with
   `W = 1/2` and `∂ₓu = (1, 0)` gives `P₀ = W − σ₀₀ ∂ₓu₀ = −1/2` and `P₁ = 0`.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.RiceElasticNotchStripTest

open Coelestis.Elasticity

/-- The linear energy `W(H) = H₀₀` as a continuous linear map. -/
noncomputable def testEnergyCLM : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0)

/-- Test 1: the hypotheses hold together for `u = (x, x)`, `W(H) = H₀₀` and the identity strip. -/
example : (∫ s in (0 : ℝ)..1,
      riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 0 (id ((0 : ℝ), s)) * (fderiv ℝ id ((0 : ℝ), s) (0, 1)).2 -
        riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 1 (id ((0 : ℝ), s)) * (fderiv ℝ id ((0 : ℝ), s) (0, 1)).1) =
    ∫ s in (0 : ℝ)..1,
      riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 0 (id ((1 : ℝ), s)) * (fderiv ℝ id ((1 : ℝ), s) (0, 1)).2 -
        riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 1 (id ((1 : ℝ), s)) * (fderiv ℝ id ((1 : ℝ), s) (0, 1)).1 := by
  refine rice_elastic_notch_strip (fun _ => Prod.fst) (fun H => H 0 0)
    (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0) (fun _ => testEnergyCLM) id
    contDiff_id (fun _ _ => contDiffAt_fst) (fun _ => testEnergyCLM.hasFDerivAt) ?_
    (fun _ _ _ => differentiableAt_const _) ?_ ?_
  · intro _ K
    simp [testEnergyCLM, Fin.sum_univ_two]
  · intro _ i
    simp
  · intro t s _
    exact ⟨by simp, fun i => by simp⟩

/-- Test 2a: `P₀ = W − σ₀₀ ∂ₓu₀ = 1/2 − 1 = −1/2` for uniaxial stress parallel to the faces. -/
example : riceCurrent (1 / 2) (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ![1, 0] 0 = -1 / 2 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

/-- Test 2b: the normal current `P₁` vanishes for the same traction-free state. -/
example : riceCurrent (1 / 2) (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ![1, 0] 1 = 0 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

end Coelestis.Elasticity.RiceElasticNotchStripTest

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Tests for EA-23.3 (sharp crack with one-sided traces)

A genuine sharp-crack configuration. The strip `Φ(t, s) = (t + 40 s(1 − s), s(1 − s)(1 − 2s))`
maps both face edges `s = 0` and `s = 1` onto the same segment `[0, 1] × {0}`; for `0 < s < 1/2`
it lies above the crack line, for `1/2 < s < 1` below it, and at `s = 1/2` it crosses the line at
`x ≥ 10`, beyond the tip region. The displacement is `u₀ = x` and `u₁ = y` above the line,
`u₁ = y ψ(x)` below it, with `ψ` a smooth step (`0` for `x ≤ 3`, `1` for `x ≥ 4`); `u` is `C²`
off the cut `{y = 0, x ≤ 4}` but `∂_y u₁` has the trace `1` on the upper face and `0` on the lower
face. The material `W(K) = K₀₀ + 1` (constant stress `S₀₀ = 1`) is in equilibrium and its faces are
traction-free.

1. **Known answer**: the two faces coincide, `Φ(t, 0) = Φ(t, 1)`, and the traced gradients differ,
   `H(t, 0)₁₁ = 1`, `H(t, 1)₁₁ = 0`.
2. **Known answer**: for this material the Rice current is `P₀ = 1`, `P₁ = 0` at every gradient.
3. **Non-vacuity**: every hypothesis of `rice_sharp_crack_strip` holds for this configuration.
-/

namespace Coelestis.Elasticity.SharpCrackTest

open Coelestis.Elasticity Set Filter Topology
open scoped ContDiff

/-- Smooth step in `x`: `0` for `x ≤ 3`, `1` for `x ≥ 4`. -/
private noncomputable def ψ (x : ℝ) : ℝ := Real.smoothTransition (x - 3)

/-- Smooth step in `s`: `0` for `s ≤ 1/2`, `1` for `s ≥ 3/4`. -/
private noncomputable def cs (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 2)

private theorem ψ_smooth : ContDiff ℝ ∞ ψ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)

private theorem ψ_c2 : ContDiff ℝ 2 ψ :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_id.sub contDiff_const)

private theorem hsnd (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => p.2) q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  hasFDerivAt_snd.fderiv

private theorem cs_cont : Continuous cs :=
  Real.smoothTransition.continuous.comp (by fun_prop)

private theorem ψ_zero (x : ℝ) (hx : x ≤ 3) : ψ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem ψ_one (x : ℝ) (hx : 4 ≤ x) : ψ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cs_zero (s : ℝ) (hs : s ≤ 1 / 2) : cs s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cs_one (s : ℝ) (hs : 3 / 4 ≤ s) : cs s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem ψ_deriv_zero (x : ℝ) (hx : 4 < x) : deriv ψ x = 0 := by
  have h : ψ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ψ_one y hy.le
  rw [h.deriv_eq]
  simp

/-- The strip: both face edges map onto `[0, 1] × {0}`. -/
private def Φex (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + 40 * z.2 * (1 - z.2), z.2 * (1 - z.2) * (1 - 2 * z.2))

private noncomputable def u1 (p : ℝ × ℝ) : ℝ := if p.2 < 0 then p.2 * ψ p.1 else p.2

private noncomputable def uex : Fin 2 → ℝ × ℝ → ℝ := ![fun p => p.1, u1]

private def Wex (K : Fin 2 → Fin 2 → ℝ) : ℝ := K 0 0 + 1

private def Sex (_K : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 1 else 0

private noncomputable def Lex : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0)

/-- The traced displacement gradient on the closed square. -/
private noncomputable def Hex (z : ℝ × ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![(Φex z).2 * deriv ψ (Φex z).1 * cs z.2, 1 + (ψ (Φex z).1 - 1) * cs z.2]]

/-- Test 1: coincident faces with different traced gradients. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Φex (t, 0) = Φex (t, 1) ∧ Hex (t, 0) 1 1 = 1 ∧ Hex (t, 1) 1 1 = 0 := by
  refine ⟨by simp [Φex], ?_, ?_⟩
  · simp [Hex, cs_zero 0 (by norm_num)]
  · have hx : (Φex (t, 1)).1 = t := by simp [Φex]
    simp [Hex, hx, ψ_zero t (by linarith [ht.2]), cs_one 1 (by norm_num)]

/-- Test 2: the Rice current of this material is `P₀ = 1`, `P₁ = 0`. -/
example (K : Fin 2 → Fin 2 → ℝ) :
    riceCurrent (Wex K) (Sex K) (fun i => K i 0) 0 = 1 ∧
      riceCurrent (Wex K) (Sex K) (fun i => K i 0) 1 = 0 := by
  constructor <;> simp [riceCurrent, Wex, Sex]

private theorem Φex_smooth : ContDiff ℝ 2 Φex := by
  unfold Φex; fun_prop

/-- Gradient of `u₁` along the strip interior, in closed form. -/
private theorem u1_grad (t s : ℝ) (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    fderiv ℝ u1 (Φex (t, s)) (1, 0) = (Φex (t, s)).2 * deriv ψ (Φex (t, s)).1 * cs s ∧
      fderiv ℝ u1 (Φex (t, s)) (0, 1) = 1 + (ψ (Φex (t, s)).1 - 1) * cs s ∧
      ContDiffAt ℝ 2 u1 (Φex (t, s)) := by
  have hψd : Differentiable ℝ ψ := ψ_smooth.differentiable (by simp)
  rcases lt_or_ge s (1 / 2) with hs | hs
  · -- above the crack line
    have hy : 0 < (Φex (t, s)).2 := by
      have h1 : 0 < 1 - s := by linarith
      have h2 : 0 < 1 - 2 * s := by linarith
      show 0 < s * (1 - s) * (1 - 2 * s)
      exact mul_pos (mul_pos hs0 h1) h2
    have he : u1 =ᶠ[𝓝 (Φex (t, s))] fun p => p.2 := by
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hy)] with p hp
      simp [u1, not_lt.2 (le_of_lt (show (0 : ℝ) < p.2 from hp))]
    rw [he.fderiv_eq, cs_zero s hs.le]
    refine ⟨by simp [hsnd], by simp [hsnd], contDiff_snd.contDiffAt.congr_of_eventuallyEq he⟩
  rcases eq_or_lt_of_le hs with hs' | hs'
  · -- crossing point `s = 1/2`, `x = t + 10`
    subst hs'
    have hx : 4 < (Φex (t, 1 / 2)).1 := by
      show 4 < t + 40 * (1 / 2) * (1 - 1 / 2)
      linarith
    have he : u1 =ᶠ[𝓝 (Φex (t, 1 / 2))] fun p => p.2 := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with p hp
      have hp' : (4 : ℝ) < p.1 := hp
      simp only [u1, ψ_one p.1 hp'.le, mul_one, ite_self]
    rw [he.fderiv_eq, cs_zero (1 / 2) le_rfl]
    refine ⟨by simp [hsnd], by simp [hsnd], contDiff_snd.contDiffAt.congr_of_eventuallyEq he⟩
  · -- below the crack line
    have hy : (Φex (t, s)).2 < 0 := by
      have h1 : 0 < 1 - s := by linarith
      have h2 : 0 < 2 * s - 1 := by linarith
      have : 0 < s * (1 - s) * (2 * s - 1) := mul_pos (mul_pos hs0 h1) h2
      show s * (1 - s) * (1 - 2 * s) < 0
      nlinarith
    have he : u1 =ᶠ[𝓝 (Φex (t, s))] fun p => p.2 * ψ p.1 := by
      filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hy)] with p hp
      simp [u1, show p.2 < 0 from hp]
    have hd : HasFDerivAt (fun p : ℝ × ℝ => p.2 * ψ p.1)
        ((Φex (t, s)).2 • (deriv ψ (Φex (t, s)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ψ (Φex (t, s)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Φex (t, s)) :=
      hasFDerivAt_snd.mul ((hψd _).hasDerivAt.comp_hasFDerivAt _ hasFDerivAt_fst)
    rw [he.fderiv_eq, hd.fderiv]
    have hC : ContDiffAt ℝ 2 u1 (Φex (t, s)) :=
      (contDiff_snd.mul (ψ_c2.comp
        contDiff_fst)).contDiffAt.congr_of_eventuallyEq he
    rcases lt_or_ge s (3 / 4) with hs3 | hs3
    · have hx : 4 < (Φex (t, s)).1 := by
        simp only [Φex]
        nlinarith
      refine ⟨?_, ?_, hC⟩
      · simp [ψ_deriv_zero _ hx]
      · simp [ψ_one _ hx.le]
    · refine ⟨?_, ?_, hC⟩
      · simp [cs_one s hs3]
      · simp [cs_one s hs3]

/-- Test 3: every hypothesis of `rice_sharp_crack_strip` holds, so the two contour integrals
agree for this sharp crack. -/
example :
    (∫ s in (0 : ℝ)..1,
      riceCurrentField Wex Sex uex 0 (Φex (0, s)) * (fderiv ℝ Φex (0, s) (0, 1)).2 -
        riceCurrentField Wex Sex uex 1 (Φex (0, s)) * (fderiv ℝ Φex (0, s) (0, 1)).1) =
      ∫ s in (0 : ℝ)..1,
        riceCurrentField Wex Sex uex 0 (Φex (1, s)) * (fderiv ℝ Φex (1, s) (0, 1)).2 -
          riceCurrentField Wex Sex uex 1 (Φex (1, s)) * (fderiv ℝ Φex (1, s) (0, 1)).1 := by
  have hψc : Continuous ψ := ψ_smooth.continuous
  have hψ'c : Continuous (deriv ψ) := ψ_smooth.continuous_deriv (by simp)
  have hcs := cs_cont
  have hgrad : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      Hex z = displacementGradient uex (Φex z) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    obtain ⟨g1, g2, -⟩ := u1_grad t s ht.1 hs.1 hs.2
    have g0 : fderiv ℝ (fun p : ℝ × ℝ => p.1) (Φex (t, s)) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      hasFDerivAt_fst.fderiv
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Hex, displacementGradient, planeBasis, uex, g0, g1, g2]
  refine rice_sharp_crack_strip uex Wex Sex (fun _ => Lex) Φex Hex Φex_smooth
    (by unfold Wex; fun_prop) continuous_const ?_ ?_ ?_ ?_ ?_ ?_ hgrad ?_
  · rintro ⟨t, s⟩ ⟨ht, hs⟩ i
    fin_cases i
    · simpa [uex] using (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := 2)).contDiffAt
    · simpa [uex] using (u1_grad t s ht.1.le hs.1 hs.2).2.2
  · intro z _
    exact Lex.hasFDerivAt.add_const 1
  · intro z _ K
    simp [Lex, Sex, Fin.sum_univ_two]
  · intro z _ i j
    exact differentiableAt_const _
  · intro z _ i
    simp [Sex]
  · refine Continuous.continuousOn ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Hex, Φex] <;> fun_prop
  · intro t _ s _
    refine ⟨?_, fun i => by simp [Sex]⟩
    have hΦd : HasFDerivAt Φex (fderiv ℝ Φex (t, s)) (t, s) :=
      ((Φex_smooth.differentiable (by simp)) (t, s)).hasFDerivAt
    have h1 := hΦd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
    have h2 : HasDerivAt (fun τ => Φex (τ, s)) ((1 : ℝ), (0 : ℝ)) t := by
      simp only [Φex]
      exact ((hasDerivAt_id' t).add_const _).prodMk (hasDerivAt_const t _)
    rw [h1.unique h2]

end Coelestis.Elasticity.SharpCrackTest
