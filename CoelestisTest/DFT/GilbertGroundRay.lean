import Coelestis.DFT.GilbertGroundRay
import Mathlib.Tactic.NormNum

/-! # The single configuration in the vacuum sector has a unique real ray. -/
namespace CoelestisTest.DFT

open Coelestis.DFT DFT.Lattice.RDMFT QM.Finite QM.ManyBody Matrix

private instance : Unique (Conf 0 0) where
  default := ⟨∅, rfl⟩
  uniq s := Subtype.ext (Finset.card_eq_zero.mp s.property)

private def vac : Conf 0 0 → ℝ := fun _ ↦ 1

private theorem vac_ground : IsGroundState (hamR (M := 0) (N := 0) 0 0) vac := by
  unfold IsGroundState
  refine ⟨?_, fun φ ↦ ?_⟩
  · intro h
    have hh := congrFun h default
    norm_num [vac] at hh
  · simp [qf, dotProduct, mulVec, vac]
    ring_nf
    exact le_rfl

example : vac = vac ∨ vac = -vac := by
  apply gilbert_ground_ray (h := 0) (h' := 0) (W := 0) vac_ground vac_ground
  · simp [vac, dotProduct]
  · simp [vac, dotProduct]
  · rfl
  · intro φ _
    refine ⟨φ default, ?_⟩
    funext s
    rw [Unique.eq_default s]
    simp [vac]

end CoelestisTest.DFT
