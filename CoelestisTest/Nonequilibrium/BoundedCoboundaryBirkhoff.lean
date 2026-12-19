import Coelestis.Nonequilibrium.BoundedCoboundaryBirkhoff

namespace Coelestis.Nonequilibrium.Test

open Filter
open scoped Topology

/-- A coboundary changes the observable along the two-cycle, but its average tends to zero. -/
example : Tendsto (fun n => birkhoffAverage ℝ Bool.not (fun x => if x then (3 : ℝ) else 5) n false)
    atTop (𝓝 (4 : ℝ)) := by
  let u : Bool → ℝ := fun x => if x then 1 else 0
  have hu : Bornology.IsBounded (Set.range (fun n : ℕ => u (Bool.not^[n] false))) :=
    (Set.finite_range u).isBounded.subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)
  have h := birkhoffAverage_invariant_add_bounded_coboundary Bool.not
    (fun _ => 4) u false (fun _ => rfl) hu
  have hobs : (fun x => 4 + (u (!x) - u x)) = (fun x => if x then (3 : ℝ) else 5) := by
    funext x
    cases x <;> norm_num [u]
  rwa [hobs] at h

end Coelestis.Nonequilibrium.Test
