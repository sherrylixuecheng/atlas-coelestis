import Coelestis.Astrophysics.BondiMonatomicEndpoint

/-! AC-16 · A subsonic local state satisfies both endpoint identities.
At x = 17/48 the unique normalized root t = 1/2 has Mach number 1/4. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example : (1 : ℝ) ^ 2 ≠ 2 := by
  exact bondi_monatomic_no_positive_sonic_point
    (G := 2) (M := 1) (c := 1) (r := 1) (a := 2) (v := 1) (vPrime := -2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∃ t : ℝ → ℝ,
    Tendsto (fun x => t x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
      t (17 / 48) ^ 2 = 1 / 4 := by
  obtain ⟨t, hRoot, hLimit⟩ := bondi_monatomic_subsonic_mach_at_zero
  have hx : (0 : ℝ) < 17 / 48 := by norm_num
  have hKnown : IsBondiMonatomicSubsonicRoot (17 / 48) (1 / 2) := by
    norm_num [IsBondiMonatomicSubsonicRoot]
  have hEq :=
    (bondi_monatomic_subsonic_root_unique _ hx).unique (hRoot _ hx) hKnown
  refine ⟨t, hLimit, ?_⟩
  norm_num [hEq]

end Coelestis.Astrophysics
