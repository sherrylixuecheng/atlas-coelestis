import TriBodyVol2.Core

namespace TriBodyVol2

universe u

/-- Implicit midpoint fixed-point relation (Prop. 2.1a). -/
@[simp] def isMidpointStep {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (z0 z1 : Vec3 K × Vec3 K) : Prop :=
  let half := (2 : K)⁻¹
  let zmid := (smul3 half (add3 z0.1 z1.1), smul3 half (add3 z0.2 z1.2))
  let d := F zmid
  z1.1 = add3 z0.1 (smul3 h d.1) ∧ z1.2 = add3 z0.2 (smul3 h d.2)

theorem midpoint_involution {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (z0 z1 : Vec3 K × Vec3 K)
    (hm : isMidpointStep F h z0 z1) :
    isMidpointStep F (-h) z1 z0 := by
  have hmid : (smul3 ((2 : K)⁻¹) (add3 z1.1 z0.1), smul3 ((2 : K)⁻¹) (add3 z1.2 z0.2)) =
      (smul3 ((2 : K)⁻¹) (add3 z0.1 z1.1), smul3 ((2 : K)⁻¹) (add3 z0.2 z1.2)) := by
    ext <;> simp <;> grind
  simp only [isMidpointStep] at hm ⊢
  rw [hmid]
  rcases hm with ⟨h1, h2⟩
  have hx1 := congrArg Vec3.x h1; have hy1 := congrArg Vec3.y h1; have hz1 := congrArg Vec3.z h1
  have hx2 := congrArg Vec3.x h2; have hy2 := congrArg Vec3.y h2; have hz2 := congrArg Vec3.z h2
  simp only [add3, smul3] at hx1 hy1 hz1 hx2 hy2 hz2
  constructor <;> ext <;> simp only [add3, smul3] <;> grind

end TriBodyVol2
