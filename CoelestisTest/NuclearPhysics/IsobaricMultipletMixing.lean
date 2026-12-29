import Coelestis.NuclearPhysics.IsobaricMultipletMixing

/-! Two isospin-two multiplets with unit bare gap and a complex rank-two mixing operator. -/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex Filter Topology
open scoped ComplexConjugate

private abbrev Quintet := Fin 5 → ℝ

private def quintetState (i : ℕ) (j : Fin 5) : ℝ := if j.val = i then 1 else 0

private noncomputable def quintetRaise : Module.End ℝ Quintet where
  toFun v := ![0, v 0, v 1, v 2, v 3]
  map_add' u v := by
    funext j
    fin_cases j <;> simp
  map_smul' c v := by
    funext j
    fin_cases j <;> simp

private noncomputable def quintetReal (v : Quintet) : Quintet :=
  ![2 * v 0, 0, 0, 2 * v 3, 6 * v 4]

private noncomputable def quintetImag (v : Quintet) : Quintet :=
  ![-3 * v 0, 0, v 2, 0, -3 * v 4]

private noncomputable def quintetH₀ : Module.End ℝ (IsobaricPairSpace Quintet) :=
  (0 : Module.End ℝ (Quintet × Quintet)).prodMap LinearMap.id

private noncomputable def quintetK : Module.End ℝ (IsobaricPairSpace Quintet) where
  toFun x := ((quintetReal x.2.1 + quintetImag x.2.2, quintetReal x.2.2 - quintetImag x.2.1),
    (quintetReal x.1.1 - quintetImag x.1.2, quintetReal x.1.2 + quintetImag x.1.1))
  map_add' x y := by
    apply Prod.ext <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [quintetReal, quintetImag] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [quintetReal, quintetImag] <;> ring

private noncomputable def quintetCoupling (i : ℕ) : ℂ :=
  ⟨((i : ℝ) - 2) + ((i : ℝ) - 2) ^ 2, 1 - ((i : ℝ) - 2) ^ 2⟩

set_option maxHeartbeats 1200000 in
private theorem quintetRank :
    ⁅isobaricPairRaise quintetRaise,
      ⁅isobaricPairRaise quintetRaise, ⁅isobaricPairRaise quintetRaise, quintetK⁆⁆⁆ = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
    norm_num [LieRing.of_associative_ring_bracket, Module.End.mul_apply, isobaricPairRaise,
      quintetRaise, quintetK, quintetReal, quintetImag] <;> ring

private theorem quintetReal_state (i : ℕ) (hi : i ≤ 4) (c : ℝ) :
    quintetReal (c • quintetState i) = ((quintetCoupling i).re * c) • quintetState i := by
  funext j
  interval_cases i <;> fin_cases j <;> norm_num [quintetReal, quintetState, quintetCoupling]

private theorem quintetImag_state (i : ℕ) (hi : i ≤ 4) (c : ℝ) :
    quintetImag (c • quintetState i) = ((quintetCoupling i).im * c) • quintetState i := by
  funext j
  interval_cases i <;> fin_cases j <;> norm_num [quintetImag, quintetState, quintetCoupling]

private theorem quintetPerturbation (i : ℕ) (hi : i ≤ 4) (u v : ℂ) :
    quintetK (isobaricPairState (quintetState i) u v) =
      isobaricPairState (quintetState i) (conj (quintetCoupling i) * v) (quintetCoupling i * u) := by
  simp [quintetK, isobaricPairState, quintetReal_state i hi, quintetImag_state i hi, Complex.mul_re,
    Complex.mul_im, sub_smul, add_smul]
  abel

/-- The full theorem applies to a nonzero complex perturbation with all four raising links. -/
example :
    ∃ A B C : ℂ, ∀ i : ℕ, i ≤ 4 →
      let t : ℝ := (i : ℝ) - 2
      let lo := isobaricMixedLower 0 1 0 0 (quintetCoupling i)
      quintetCoupling i = A + B * (t : ℂ) + C * (t : ℂ) ^ 2 ∧
      (∀ strength : ℝ, ∃ u v : ℂ, let ψ := isobaricPairState (quintetState i) u v
        ψ ≠ 0 ∧ (quintetH₀ + strength • quintetK) ψ = lo strength • ψ) ∧
      Tendsto (fun strength => lo strength / strength ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (isobaricMixQuartic A B C 1 t)) := by
  have hState (i : ℕ) (hi : i ≤ 4) : quintetState i ≠ 0 := by
    intro h
    have hz := congrFun h ⟨i, by omega⟩
    norm_num [quintetState] at hz
  have hRaise (i : ℕ) (hi : i < 4) :
      quintetRaise (quintetState i) = (1 : ℝ) • quintetState (i + 1) := by
    funext j
    interval_cases i <;> fin_cases j <;> norm_num [quintetRaise, quintetState]
  have hH₀ (i : ℕ) (_hi : i ≤ 4) (u v : ℂ) :
      quintetH₀ (isobaricPairState (quintetState i) u v) =
        isobaricPairState (quintetState i) ((0 : ℂ) * u) ((1 : ℂ) * v) := by
    simp [quintetH₀, isobaricPairState]
    rfl
  have hK (i : ℕ) (hi : i ≤ 4) (u v : ℂ) :
      quintetK (isobaricPairState (quintetState i) u v) =
        isobaricPairState (quintetState i) ((0 : ℂ) * u + conj (quintetCoupling i) * v)
          (quintetCoupling i * u + (0 : ℂ) * v) := by
    simpa using quintetPerturbation i hi u v
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using isobaric_equal_ladders_mixing_quartic 4 quintetRaise quintetH₀ quintetK
    quintetState (fun _ => 1) (fun _ => 0) (fun _ => 0) quintetCoupling
    (e₀ := 0) (e₁ := 1) (by norm_num) hState (fun _ _ => one_ne_zero) hRaise
    (by simpa using hH₀) (by simpa using hK) quintetRank

private noncomputable def quintetShift (t : ℝ) : ℝ :=
  isobaricMixQuartic Complex.I 1 (1 - Complex.I) 1 t

/-- Exact values and finite differences detect both cubic and quartic terms. -/
example :
    quintetShift (-2) = -13 ∧ quintetShift (-1) = 0 ∧ quintetShift 0 = -1 ∧
    quintetShift 1 = -4 ∧ quintetShift 2 = -45 ∧
    (quintetShift 1 - quintetShift (-1)) / 2 = -2 ∧
    quintetShift 2 - 4 * quintetShift 1 + 6 * quintetShift 0 -
      4 * quintetShift (-1) + quintetShift (-2) = -48 := by
  norm_num [quintetShift, isobaricMixQuartic, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
    Complex.sub_im]

end Coelestis.NuclearPhysics
