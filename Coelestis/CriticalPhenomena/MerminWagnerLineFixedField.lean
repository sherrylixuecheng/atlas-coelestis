import Mathlib

/-!
# CP-11 · One-dimensional mesh estimate at fixed positive field

For a fixed mass `b > 0`, count all lattice momenta up to `√b`.
Each contributes at least `1/(2b)`. As soon as the mesh is at most
`√b/2`, the total normalized contribution is at least `1/(4√b)`.
This yields a volume-uniform squared-magnetization bound compatible
with sending the mesh to zero before sending the field to zero, once
the finite-volume spin inequality is supplied.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

/-- One-sided normalized one-dimensional lattice resolvent sum. -/
noncomputable def merminWagnerLineResolvent (N : ℕ) (q b : ℝ) : ℝ :=
  q * ∑ j ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * j)))⁻¹

/-- The fixed-field infrared estimate is uniform in sufficiently fine meshes. -/
theorem merminWagner_line_fixed_field_lower (N : ℕ) (q b : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hfine : q ≤ Real.sqrt b / 2)
    (hcutoff : Real.sqrt b ≤ q * N) :
    (4 * Real.sqrt b)⁻¹ ≤ merminWagnerLineResolvent N q b := by
  let s := Real.sqrt b
  let m := ⌊s / q⌋₊
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hsq : s ^ 2 = b := Real.sq_sqrt hb.le
  have hmN : m ≤ N := Nat.floor_le_of_le
    ((div_le_iff₀ hq).2 (by simpa [mul_comm] using hcutoff))
  have hqm : q * m ≤ s := by
    have hf := (le_div_iff₀ hq).1 (Nat.floor_le (show 0 ≤ s / q by positivity))
    simpa [m, mul_comm] using hf
  have hcount : s / 2 ≤ q * m := by
    have hf := (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one (s / q))
    have hf' : s < q * m + q := by
      calc
        s < ((m : ℝ) + 1) * q := hf
        _ = q * m + q := by ring
    change q ≤ s / 2 at hfine
    linarith
  have hpos (j : ℕ) : 0 < b + 2 * (1 - Real.cos (q * j)) := by
    linarith [Real.cos_le_one (q * j)]
  have hmode (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      (2 * b)⁻¹ ≤ (b + 2 * (1 - Real.cos (q * j)))⁻¹ := by
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hjs : q * j ≤ s := (mul_le_mul_of_nonneg_left hjm hq.le).trans hqm
    have hjsq := pow_le_pow_left₀ (show 0 ≤ q * (j : ℝ) by positivity) hjs 2
    apply inv_anti₀ (hpos j)
    linarith [Real.one_sub_sq_div_two_le_cos (x := q * j)]
  have hsum :
      ((m : ℝ) * (2 * b)⁻¹) ≤
        ∑ j ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * j)))⁻¹ := by
    calc
      _ = ∑ _j ∈ Finset.Icc 1 m, (2 * b)⁻¹ := by
        simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (b + 2 * (1 - Real.cos (q * j)))⁻¹ :=
        Finset.sum_le_sum hmode
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj => Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmN⟩)
        (fun j _ _ => (inv_pos.mpr (hpos j)).le)
  calc
    _ = (s / 2) * (2 * b)⁻¹ := by
      change (4 * s)⁻¹ = (s / 2) * (2 * b)⁻¹
      field_simp [hb.ne', hs.ne'] <;> nlinarith only [hsq]
    _ ≤ (q * m) * (2 * b)⁻¹ :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = q * ((m : ℝ) * (2 * b)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hq.le

/-- The model's finite-volume infrared inequality implies a fourth-root
magnetization bound uniform over sufficiently fine meshes at fixed field. -/
theorem merminWagner_line_fixed_field_order (N : ℕ) (q b m K : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hfine : q ≤ Real.sqrt b / 2)
    (hcutoff : Real.sqrt b ≤ q * N)
    (hIR : m ^ 2 * merminWagnerLineResolvent N q b ≤ K) :
    m ^ 2 ≤ 4 * K * Real.sqrt b := by
  have h := (mul_le_mul_of_nonneg_left
    (merminWagner_line_fixed_field_lower N q b hq hb hfine hcutoff) (sq_nonneg m)).trans hIR
  rw [← div_eq_mul_inv] at h
  have h' := (div_le_iff₀ (show 0 < 4 * Real.sqrt b by positivity)).1 h
  linarith

end Coelestis.CriticalPhenomena
