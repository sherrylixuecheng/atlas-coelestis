import Coelestis.CondensedMatter.BetheManyMagnonBulk
namespace Coelestis.CondensedMatter
example {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) : True := by trivial
end Coelestis.CondensedMatter
