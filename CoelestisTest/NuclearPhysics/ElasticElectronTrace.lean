import Coelestis.NuclearPhysics.ElasticElectronTrace

/-!
# Tests for NP-21.4–NP-21.10 · lepton trace and lab kinematics

Witness: `k = (2, 0, 0, 2)`, `k′ = (1, 1, 0, 0)` (massless, scattering angle π/2) and
`p = (2, 0, 0, 0)` (target of mass `M = 2` at rest). Then `E = 2`, `E′ = 1`, `k·k′ = 2`,
`p′ = (3, −1, 0, 2)` is on shell, and `sin²(θ/2) = 1/2`. All hypotheses hold with nonzero
momenta and recoil. Known answers: `k·k′ = 2` from the coordinates; the lepton trace with
`J = p + p′` is `16 M² E E′ (1 − s) = 64`; the Mott cross section at `α = 1`, `|F|² = 1` is `1/16`,
agreeing with the NP-21 test of the supplied numerator; the metric trace is `−8`.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics
open scoped Lorentz.Vector

private noncomputable def lv (t x y z : ℝ) : Lorentz.Vector :=
  ⟨Sum.elim (fun _ => t) ![x, y, z]⟩

private lemma lv_mp (t x y z t' x' y' z' : ℝ) :
    ⟪lv t x y z, lv t' x' y' z'⟫ₘ = t * t' - (x * x' + y * y' + z * z') := by
  rw [Lorentz.Vector.minkowskiProduct_toCoord]
  simp [lv, Fin.sum_univ_three] <;> ring

/-- Known answer straight from the coordinates. -/
example : ⟪lv 2 0 0 2, lv 1 1 0 0⟫ₘ = 2 := by
  rw [lv_mp]
  norm_num

private lemma recoil_on_shell :
    ⟪lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0, lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0⟫ₘ =
      (2 : ℝ) ^ 2 := by
  rw [elastic_recoil_minkowski_sq]
  simp only [lv_mp]
  norm_num

/-- Witness and known answer: the derived numerator is `64`. -/
example : elasticLeptonTrace (lv 2 0 0 2) (lv 1 1 0 0)
      (lv 2 0 0 0 + (lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0))
      (lv 2 0 0 0 + (lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0)) = 64 := by
  rw [elastic_charge_numerator_of_trace (lv 2 0 0 2) (lv 1 1 0 0) (lv 2 0 0 0) 2 2 1
    (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num)
    recoil_on_shell (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num), lv_mp]
  norm_num [elasticChargeNumerator]

/-- Witness and known answer: Mott cross section `1/16` with all hypotheses discharged. -/
example : elasticBornCrossSection 1 2 2 1 ⟪lv 2 0 0 2, lv 1 1 0 0⟫ₘ
      (1 * (elasticLeptonTrace (lv 2 0 0 2) (lv 1 1 0 0)
        (lv 2 0 0 0 + (lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0))
        (lv 2 0 0 0 + (lv 2 0 0 2 + lv 2 0 0 0 - lv 1 1 0 0))).re) = 1 / 16 := by
  rw [mott_spin_zero_cross_section_of_trace (lv 2 0 0 2) (lv 1 1 0 0) (lv 2 0 0 0)
    1 2 2 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num)
    recoil_on_shell (by rw [lv_mp]; norm_num) (by rw [lv_mp]; norm_num)
    (by rw [lv_mp]; norm_num)]
  norm_num

/-- Known answer: the metric trace is `−4 k·k′ = −8`. -/
example : elasticLeptonMetricTrace (lv 2 0 0 2) (lv 1 1 0 0) = -8 := by
  rw [elastic_lepton_metric_trace, lv_mp]
  norm_num
