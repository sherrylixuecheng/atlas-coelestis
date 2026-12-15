import TriBodyVol3.Core

namespace TriBodyVol3

universe u

@[simp] def lenseThirringAcc {R : Type u} [Mul R] [Sub R] [OfNat R 2] (omega v : Vec3 R) : Vec3 R :=
  cross3 ⟨2 * omega.x, 2 * omega.y, 2 * omega.z⟩ v

theorem lense_thirring_energy_orthogonal_and_polar_torque {R : Type u} [Lean.Grind.CommRing R]
    (omega v : Vec3 R) (rz vx oz : R) :
    dot3 v (lenseThirringAcc omega v) = 0 ∧
    (let r : Vec3 R := ⟨0, 0, rz⟩
     let vp : Vec3 R := ⟨vx, 0, 0⟩
     let op : Vec3 R := ⟨0, 0, oz⟩
     let L := cross3 r vp
     cross3 r (lenseThirringAcc op vp) =
       ⟨2 * (cross3 ⟨0, 0, oz⟩ L).x, 2 * (cross3 ⟨0, 0, oz⟩ L).y, 2 * (cross3 ⟨0, 0, oz⟩ L).z⟩) := by
  constructor
  · unfold dot3 lenseThirringAcc cross3; grind
  · apply Vec3.ext <;> unfold lenseThirringAcc cross3 <;> grind

theorem lense_thirring_iers_2010_equivalence {R : Type u} [Lean.Grind.CommRing R]
    (J r v : Vec3 R) :
    let jdotr := dot3 J r
    let r2 := dot3 r r
    let omegaScaled : Vec3 R :=
      ⟨3 * jdotr * r.x - r2 * J.x, 3 * jdotr * r.y - r2 * J.y, 3 * jdotr * r.z - r2 * J.z⟩
    let rxv := cross3 r v
    let vxj := cross3 v J
    cross3 ⟨2 * omegaScaled.x, 2 * omegaScaled.y, 2 * omegaScaled.z⟩ v =
      ⟨2 * (3 * jdotr * rxv.x + r2 * vxj.x),
       2 * (3 * jdotr * rxv.y + r2 * vxj.y),
       2 * (3 * jdotr * rxv.z + r2 * vxj.z)⟩ := by
  apply Vec3.ext <;> unfold cross3 dot3 <;> grind

end TriBodyVol3
