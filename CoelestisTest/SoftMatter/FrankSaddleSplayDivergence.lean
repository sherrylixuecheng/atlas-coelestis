import Coelestis.SoftMatter.FrankSaddleSplayDivergence

/-!
# Tests for the saddle-splay divergence

Non-vacuity: the director `e₃` with linear coordinate profiles `nᵢ + t Aᵢⱼ` along each axis
and constant gradients (so all second derivatives `B` vanish and are trivially symmetric)
satisfies every hypothesis of `frank_saddleSplay_divergence`. With the transverse gradient
`A = diag(1, 1, 0)` the divergence of the current is `(tr A)² − tr(A²) = 2`, which also
equals twice the transverse determinant from `frank_saddleSplay_transverse`. Known answer:
a constant director with zero gradient has zero current.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The director `e₃`. -/
private def nZ : Fin 3 → ℝ := ![0, 0, 1]

/-- A transverse gradient with unit splay in both transverse directions. -/
private def AT : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

/-- Known answer: zero gradient gives zero current. -/
example : frankSaddleSplayCurrent (fun _ => 1) (fun _ _ => 0) 2 = 0 := by
  simp [frankSaddleSplayCurrent]

/-- Known answer: `(tr A)² − tr(A²) = 2` for `A = diag(1, 1, 0)`. -/
private theorem AT_density : (∑ i, AT i i) ^ 2 - ∑ j, ∑ i, AT i j * AT j i = 2 := by
  norm_num [AT, Fin.sum_univ_three]

/-- Non-vacuity: the linear director profile realizes the divergence identity. -/
example :
    (∑ j, deriv (fun t => frankSaddleSplayCurrent
      (fun i => nZ i + t * AT i j) (fun i k => AT i k) j) 0) = 2 :=
  (frank_saddleSplay_divergence nZ AT (fun _ _ _ => 0)
    (fun j i t => nZ i + t * AT i j) (fun _ i k _ => AT i k)
    (fun i j => by simp)
    (fun i j k => rfl)
    (fun i j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (AT i j)).const_add (nZ i))
    (fun i j k => hasDerivAt_const _ _)
    (fun _ _ _ => rfl)).trans AT_density

/-- Through `frank_saddleSplay_transverse`: the density is twice the transverse determinant. -/
example : (∑ i, AT i i) ^ 2 - ∑ j, ∑ i, AT i j * AT j i =
    2 * (AT 0 0 * AT 1 1 - AT 0 1 * AT 1 0) :=
  frank_saddleSplay_transverse AT (fun j => by fin_cases j <;> simp [AT])

end Coelestis.SoftMatter
