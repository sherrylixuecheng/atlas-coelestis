import Coelestis.CondensedMatter.BetheManyMagnonBulk

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example : betheBulkMonomial (fun _ : Fin 3 => (1 : ℂ)) (Equiv.refl _) (fun _ => 2) = 1 := by
  simp [betheBulkMonomial]

example : betheBulkMonomial (fun _ : Fin 1 => (2 : ℂ)) (Equiv.refl _)
    (fun _ => 3) = 8 := by norm_num [betheBulkMonomial]

end Coelestis.CondensedMatter
