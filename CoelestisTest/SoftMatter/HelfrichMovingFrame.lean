import Coelestis.SoftMatter.HelfrichMovingFrame

open Coelestis.SoftMatter
open scoped InnerProductSpace

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private noncomputable def e (i : Fin 3) : Space := EuclideanSpace.single i 1

-- Orthonormal tangent directions, unit normal, and identity shape operator.
example : deriv (fun t : ℝ => ⟪e 2, e 1 + t • e 2⟫_ℝ) 0 -
    deriv (fun _ : ℝ => ⟪(0 : Space), e 1⟫_ℝ) 0 = 1 := by
  have h := helfrich_frame_density (e 0) (e 1) (e 2) 0
    (by simp [e, EuclideanSpace.inner_single_left])
    (by simp [e, EuclideanSpace.inner_single_left])
    (by simp [e, EuclideanSpace.inner_single_left]) (by simp [e])
    0 0 0 0 1 0 1 1 0 0 1
    (fun _ => e 2) (fun _ => 0) (fun _ => e 1) (fun t => e 1 + t • e 2)
    (by simp) (by simp) rfl (by simp)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (by simpa using hasDerivAt_const (0 : ℝ) (e 1))
    (by simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (e 2)).const_add (e 1)))
  norm_num at h ⊢
  exact h

example : ‖e 2‖ = 1 := by simp [e]
