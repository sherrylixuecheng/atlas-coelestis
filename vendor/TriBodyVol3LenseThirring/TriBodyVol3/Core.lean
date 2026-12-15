namespace TriBodyVol3

universe u

@[ext]
structure Vec3 (R : Type u) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

@[simp] def dot3 {R : Type u} [Add R] [Mul R] (a b : Vec3 R) : R :=
  a.x * b.x + a.y * b.y + a.z * b.z

@[simp] def cross3 {R : Type u} [Sub R] [Mul R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

end TriBodyVol3
