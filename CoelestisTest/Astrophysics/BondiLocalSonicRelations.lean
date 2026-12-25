import Coelestis.Astrophysics.BondiLocalSonicRelations

/-!
# Tests for AC-39 · local polytropic Bondi sonic relations

**Witness.** For `γ = 3/2` (so `b = 4`, `1/(γ-1) = 2`), `c = 1/2`, `ρ∞ = 1`, `G = 2`, `M = 1`,
the critical transonic flow is built from the normalized Mach branch `m(x)` supplied by
`bondi_polytropic_mach_unique`: with `A(x) = (m(x) x²)^(-1/5)` (the local sound speed),
`ρ(x) = 16 A(x)⁴` and `v(x) = m(x) A(x)`. Continuity holds with `Ṁ = 64π`, Bernoulli follows
from `bondi_polytropic_mach_bernoulli`, the flow is sonic at `r = 1`, and differentiability at
`r = 1` comes from `bondi_local_polytropic_sonic_slope`. The main theorem then returns the
sonic radius `1`, sonic density `16` and mass flux `64π`.

**Known answers.** `b^(1/(γ-1)) = 4² = 16` and the sound speed squared at density `16` is `1`.
-/

open Coelestis.Astrophysics

namespace Coelestis.Astrophysics.BondiLocalSonicRelationsTest

private lemma mach_exists :
    ∃ Mf : ℝ → ℝ, ∀ x, 0 < x → IsBondiPolytropicMach (3 / 2) x (Mf x) := by
  have hex (x : ℝ) : ∃ m, 0 < x → IsBondiPolytropicMach (3 / 2) x m := by
    by_cases hx : 0 < x
    · obtain ⟨m, hm, _⟩ := bondi_polytropic_mach_unique (3 / 2) x (by norm_num) (by norm_num) hx
      exact ⟨m, fun _ => hm⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose Mf hMf using hex
  exact ⟨Mf, hMf⟩

/-- The selected normalized Mach branch for `γ = 3/2`. -/
private noncomputable def Mf : ℝ → ℝ := Classical.choose mach_exists

private lemma hMf : ∀ x, 0 < x → IsBondiPolytropicMach (3 / 2) x (Mf x) :=
  Classical.choose_spec mach_exists

/-- Local sound speed `A = (m x²)^(-1/5)` in units of the sonic sound speed. -/
private noncomputable def bA (x : ℝ) : ℝ := (Mf x * x ^ 2) ^ (-(1 / 5 : ℝ))

private noncomputable def bρ (x : ℝ) : ℝ := 16 * bA x ^ 4

private noncomputable def bv (x : ℝ) : ℝ := Mf x * bA x

private lemma rpow_fifth (y : ℝ) (hy : 0 < y) :
    (y ^ (-(1 / 5 : ℝ))) ^ 5 * y = 1 ∧ (y ^ (-(1 / 5 : ℝ))) ^ 2 = y ^ (-(2 / 5 : ℝ)) := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      show (-(1 / 5 : ℝ)) * ((5 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ hy.ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      show (-(1 / 5 : ℝ)) * ((2 : ℕ) : ℝ) = -(2 / 5) by norm_num]

private lemma machPos (x : ℝ) (hx : 0 < x) : 0 < Mf x * x ^ 2 :=
  mul_pos (hMf x hx).1 (by positivity)

private lemma Mf_one : Mf 1 = 1 := (hMf 1 one_pos).2.2.2.2 rfl

private lemma bA_one : bA 1 = 1 := by simp [bA, Mf_one]

private lemma sound_eq (x : ℝ) (hx : 0 < x) :
    bondiSoundSq (3 / 2) (1 / 2) 1 (bρ x) = bA x ^ 2 := by
  have hA : 0 ≤ bA x := Real.rpow_nonneg (machPos x hx).le _
  unfold bondiSoundSq bρ
  rw [div_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    show 16 * bA x ^ 4 = (4 * bA x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- Continuity with mass flux `Ṁ = 64π`. -/
private lemma hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * bρ x * bv x = 64 * Real.pi := by
  intro x hx
  have h := (rpow_fifth _ (machPos x hx)).1
  calc 4 * Real.pi * x ^ 2 * bρ x * bv x
      = 64 * Real.pi * (bA x ^ 5 * (Mf x * x ^ 2)) := by unfold bρ bv; ring
    _ = 64 * Real.pi := by unfold bA; rw [h, mul_one]

/-- Bernoulli with `G M = 2` and `c = 1/2`. -/
private lemma hBern : ∀ x > 0, bv x ^ 2 / 2 + bondiSoundSq (3 / 2) (1 / 2) 1 (bρ x) / (3 / 2 - 1)
    - 2 * 1 / x = (1 / 2) ^ 2 / (3 / 2 - 1) := by
  intro x hx
  have hB := bondi_polytropic_mach_bernoulli (3 / 2) x (Mf x) (by norm_num) hx (hMf x hx)
  rw [show bondiPolytropicExponent (3 / 2) = 2 / 5 by norm_num [bondiPolytropicExponent],
    ← (rpow_fifth _ (machPos x hx)).2] at hB
  rw [sound_eq x hx]
  unfold bv
  have hAdef : (Mf x * x ^ 2) ^ (-(1 / 5 : ℝ)) = bA x := rfl
  rw [hAdef] at hB
  norm_num at hB ⊢
  linear_combination hB

private lemma Mf_deriv : HasDerivAt Mf (-Real.sqrt ((5 - 3 * (3 / 2 : ℝ)) / 2)) 1 :=
  bondi_local_polytropic_sonic_slope (3 / 2) (by norm_num) (by norm_num) Mf hMf

private lemma bA_diff : DifferentiableAt ℝ bA 1 := by
  have h := (Mf_deriv.differentiableAt.mul (differentiableAt_pow 2 (x := (1 : ℝ)))).rpow_const
    (p := -(1 / 5 : ℝ)) (Or.inl (by simp [Mf_one]))
  exact h

/-- **Witness.** All hypotheses of `bondi_local_polytropic_sonic_relations` hold for the
`γ = 3/2` critical flow, which is sonic at `r = 1`; the theorem returns the sonic radius `1`,
the sonic density `16` and the mass flux `64π`. -/
example :
    let b := 2 / (5 - 3 * (3 / 2 : ℝ))
    (1 : ℝ) = 2 * 1 / (2 * (b * (1 / 2) ^ 2)) ∧
      bρ 1 = 1 * b ^ (1 / ((3 / 2 : ℝ) - 1)) ∧
      64 * Real.pi = 4 * Real.pi * (b ^ (1 / ((3 / 2 : ℝ) - 1)) / (4 * b ^ 2) * Real.sqrt b)
        * 2 ^ 2 * 1 ^ 2 * 1 / (1 / 2) ^ 3 := by
  have hρd : DifferentiableAt ℝ bρ 1 := (bA_diff.pow 4).const_mul 16
  have hvd : DifferentiableAt ℝ bv 1 := Mf_deriv.differentiableAt.mul bA_diff
  exact bondi_local_polytropic_sonic_relations (G := 2) (M := 1) (γ := 3 / 2) (c := 1 / 2)
    (ρinf := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCont hBern
    one_pos (by simp [bρ, bA_one]) (by simp [bv, bA_one, Mf_one]) hρd.hasDerivAt hvd.hasDerivAt
    (by rw [sound_eq 1 one_pos]; simp [bv, bA_one, Mf_one])

/-- **Known answers.** With `b = 4` and `1/(γ-1) = 2`, the sonic-density factor is `16`; the
squared sound speed at that density is `1`, matching `v(1)² = 1` above. -/
example : (2 / (5 - 3 * (3 / 2 : ℝ))) ^ (1 / ((3 / 2 : ℝ) - 1)) = 16 ∧
    bondiSoundSq (3 / 2) (1 / 2) 1 16 = 1 := by
  constructor
  · rw [show 2 / (5 - 3 * (3 / 2 : ℝ)) = 4 by norm_num,
      show 1 / ((3 / 2 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · unfold bondiSoundSq
    rw [div_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- The supplied Mach branch has the slope `-√((5-3γ)/2) = -1/2` at the sonic point. -/
example : HasDerivAt Mf (-(1 / 2)) 1 := by
  convert Mf_deriv using 1
  rw [show (5 - 3 * (3 / 2 : ℝ)) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Coelestis.Astrophysics.BondiLocalSonicRelationsTest
