import Coelestis.GeneralRelativity.BirkhoffSignedArealClock

/-! A vacuum interior fixture with `M = 1`, radius in `(0,2)), and clock scale four. -/

set_option autoImplicit false

open GravityInLean Set

namespace CoelestisTest.GeneralRelativity

private noncomputable def interiorA (_ r : ℝ) : ℝ := 4 * schwA 1 r
private noncomputable def interiorB (_ r : ℝ) : ℝ := schwB 1 r

private lemma interior_lapse_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) : schwA 1 r < 0 := by
  unfold schwA
  rw [sub_neg, lt_div_iff₀ hr.1]
  simpa using hr.2

private lemma interior_setting : Setting interiorA interiorB univ (Ioo 0 2) where
  openJ := isOpen_univ
  onePieceJ := isPreconnected_univ
  openI := isOpen_Ioo
  onePieceI := isPreconnected_Ioo
  pos := fun _ hr => hr.1
  smoothA := fun t _ r hr => by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 4 * (1 - 2 * 1 / p.2)) (t, r)
    exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_snd hr.1.ne'))
  smoothB := fun t _ r hr => by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (1 - 2 * 1 / p.2)⁻¹) (t, r)
    exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_snd hr.1.ne')).inv
      (interior_lapse_neg hr).ne
  A_ne := fun _ _ _ hr => mul_ne_zero (by norm_num) (interior_lapse_neg hr).ne
  B_ne := fun _ _ _ hr => inv_ne_zero (interior_lapse_neg hr).ne

example :
    Setting interiorA interiorB univ (Ioo 0 2) ∧
      (0 : ℝ) ∈ (univ : Set ℝ) ∧ (1 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧
      (∀ t ∈ (univ : Set ℝ), ∀ r ∈ Ioo (0 : ℝ) 2, 0 < interiorA t r * interiorB t r) ∧
      IsEmptyOn interiorA interiorB univ (Ioo 0 2) := by
  refine ⟨interior_setting, mem_univ 0, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro t _ r hr
    change 0 < 4 * schwA 1 r * (schwA 1 r)⁻¹
    rw [mul_assoc, mul_inv_cancel₀ (interior_lapse_neg hr).ne, mul_one]
    norm_num
  · exact (birkhoff interior_setting).2 ⟨1, fun _ => 4, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

example : interiorA 0 1 = -4 ∧ interiorB 0 1 = -1 := by
  norm_num [interiorA, interiorB, schwA, schwB]

end CoelestisTest.GeneralRelativity
