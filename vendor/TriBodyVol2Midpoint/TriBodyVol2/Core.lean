namespace TriBodyVol2

universe u

@[ext]
structure Vec3 (R : Type u) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

@[simp] def add3 {R : Type u} [Add R] (a b : Vec3 R) : Vec3 R := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

@[simp] def smul3 {R : Type u} [Mul R] (c : R) (a : Vec3 R) : Vec3 R := ⟨c * a.x, c * a.y, c * a.z⟩

end TriBodyVol2
