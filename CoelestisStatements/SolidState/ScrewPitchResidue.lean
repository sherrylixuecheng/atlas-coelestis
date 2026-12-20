import CoelestisStatements.SolidState.CyclicSpaceGroupLift
import Mathlib.Data.Int.ModEq

/-!
# SS-03 · Screw pitch modulo a primitive axial period

Write a primitive product lattice as L × ℤ in V × ℝ. The transverse action
A has period dividing n. In a crystal A is a lattice-preserving rotation.
The affine lift shifts the axis by k/n plus an integer. The accumulated
axial translation modulo n distinguishes generator lifts up to lattice
translation, and is zero exactly when a lift satisfying the cyclic relation
exists. The orientation and generator are fixed. Centred lattices with
fractional projected axial translations and space-group conjugacy lie
outside this result.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

variable {V : Type*} [AddCommGroup V]

/-- A transverse shift u and an integral axial shift m change the representative. -/
noncomputable def screwPitchLift (A : V →+ V) (n : ℕ) (k : ℤ) (u : V) (m : ℤ)
    (x : V × ℝ) : V × ℝ :=
  (A x.1 + u, x.2 + ((m : ℝ) + (k : ℝ) / n))

/-- The transverse norm and the axial winding separate after n iterations. -/
theorem screwPitchLift_power (A : V →+ V) (n : ℕ) (hn : 0 < n)
    (hperiod : ∀ v, (A : V → V)^[n] v = v) (k : ℤ) (u : V) (m : ℤ) (x : V × ℝ) :
    (screwPitchLift A n k u m)^[n] x =
      (x.1 + cyclicLiftNorm A n u, x.2 + (((n : ℤ) * m + k : ℤ) : ℝ)) := by
  have h (j : ℕ) : (screwPitchLift A n k u m)^[j] x =
      ((fun v => A v + u)^[j] x.1, x.2 + (j : ℝ) * ((m : ℝ) + (k : ℝ) / n)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp only [screwPitchLift, Nat.cast_succ]
      congr 1
      ring
  rw [h, cyclic_affine_lift_iterate, hperiod]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [mul_add, mul_div_cancel₀ _ hn']

/-- Two pitch numerators give the same lift up to a translation in L × ℤ
exactly when they are congruent modulo n. -/
theorem screwPitchLift_equiv_iff (A : V →+ V) (L : AddSubgroup V)
    (n : ℕ) (hn : 0 < n) (k r : ℤ) :
    (∃ u : L, ∃ m : ℤ, screwPitchLift A n k (u : V) m = screwPitchLift A n r 0 0) ↔
      k ≡ r [ZMOD (n : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro ⟨u, m, he⟩
    have ha := congrArg Prod.snd (congrFun he (0, 0))
    simp only [screwPitchLift, Int.cast_zero, zero_add] at ha
    field_simp at ha
    refine ⟨m, ?_⟩
    have hr : (r : ℝ) - k = (n : ℝ) * m := by linarith
    exact_mod_cast hr
  · rintro ⟨m, hm⟩
    have hr : (r : ℝ) - k = (n : ℝ) * m := by exact_mod_cast hm
    refine ⟨0, m, ?_⟩
    funext x
    simp only [screwPitchLift, AddSubgroup.coe_zero, Int.cast_zero, zero_add]
    apply Prod.ext
    · rfl
    · dsimp only
      field_simp
      linarith

/-- The cyclic relation splits for some translated lift exactly at residue zero. -/
theorem screwPitchLift_splits_iff (A : V →+ V) (L : AddSubgroup V)
    (n : ℕ) (hn : 0 < n) (hperiod : ∀ v, (A : V → V)^[n] v = v) (k : ℤ) :
    (∃ u : L, ∃ m : ℤ, ∀ x, (screwPitchLift A n k (u : V) m)^[n] x = x) ↔
      k ≡ 0 [ZMOD (n : ℤ)] := by
  constructor
  · rintro ⟨u, m, h⟩
    have he := h (0, 0)
    rw [screwPitchLift_power A n hn hperiod] at he
    have ha := congrArg Prod.snd he
    change (0 : ℝ) + (((n : ℤ) * m + k : ℤ) : ℝ) = 0 at ha
    rw [zero_add] at ha
    have hz : (n : ℤ) * m + k = 0 := by exact_mod_cast ha
    exact Int.modEq_iff_dvd.mpr ⟨m, by linarith⟩
  · intro h
    obtain ⟨u, m, he⟩ := (screwPitchLift_equiv_iff A L n hn k 0).mpr h
    refine ⟨u, m, fun x => ?_⟩
    rw [he, screwPitchLift_power A n hn hperiod]
    have hu (j : ℕ) : (A : V → V)^[j] 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [cyclicLiftNorm, hu]

end Coelestis.SolidState
