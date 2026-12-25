import Coelestis.QuantumFieldTheory.SchwingerGFactorAssembly

/-!
# QF-03 · On-shell charge renormalization and the static g-factor

The full Dirac form factor of the one-loop vertex is the tree value `1`, plus
the loop part `F₁loop(t, λ)` of the supplied vertex, plus a counterterm
`δ(λ)` that does not depend on the transfer `t`. The charge is defined at zero
transfer, so the renormalization condition is `F₁(0⁺, λ) = 1` at every photon
mass `λ > 0`.

Setting. Same kinematics and supplied vertex as `SchwingerGFactorAssembly`,
for spacelike transfers `t > 0` and photon masses `λ > 0`. The loop part
`F₁loop` is the coefficient of `ū γ^μ u` in that vertex. The supplied vertex
leaves the quadratic loop moment `s` free, so `F₁loop` is not determined by it.
Two inputs are therefore explicit hypotheses:
* `hLoopForward`: at each `λ > 0`, `F₁loop(t, λ)` has a forward limit
  `L(λ)` as `t → 0⁺`. This holds for an ultraviolet-regularized loop with
  `λ > 0`.
* `hSubtract`: the counterterm is the on-shell subtraction `δ(λ) = -L(λ)`.

Derived.
* `schwinger_on_shell_counterterm`: with a forward limit `L`, the condition
  `F₁ → 1` as `t → 0⁺` holds exactly when `δ = -L`. The on-shell subtraction
  is therefore the unique `t`-independent counterterm.
* `schwinger_static_g_factor`: at each `λ > 0` the renormalized `F₁` tends to
  `1`, the Pauli form factor tends to its zero-transfer value
  `schwingerPauliRegIntegral alpha m 0 λ` (the QF-122 double integral), and twice
  the on-shell spin coupling tends to `2(1 + F₂(0, λ))`. This is
  `g(λ) = 2(F₁ + F₂)(0, λ)` at fixed photon mass. Removing the photon mass
  afterwards gives `(g(λ) - 2)/2 → alpha/(2π)`.

Order of limits. Here `t → 0⁺` is taken first at fixed `λ > 0`, which is the
static order. The joint charge hypothesis of `schwinger_g_factor` is not used.
That hypothesis is stronger: the renormalized one-loop `F₁` is logarithmically
infrared divergent in `λ` at fixed `t > 0`.

Not covered: computing `F₁loop` or its forward limit from a regularized
quadratic moment, the nonrelativistic identification of the spin coupling with
the magnetic moment, and everything listed as not covered in
`SchwingerAnomalousMomentAssembly`.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- On-shell subtraction. If the loop part of the Dirac form factor has forward
limit `L`, the full form factor `1 + F₁loop + δ` satisfies the charge condition
`F₁(0⁺) = 1` exactly when the counterterm is `δ = -L`. -/
theorem schwinger_on_shell_counterterm (F₁loop F₁ : ℝ → ℝ) (L δ : ℝ)
    (hDirac : ∀ t, 0 < t → F₁ t = 1 + F₁loop t + δ)
    (hLoopForward : Tendsto F₁loop (𝓝[>] 0) (𝓝 L)) :
    Tendsto F₁ (𝓝[>] 0) (𝓝 1) ↔ δ = -L := by
  have hLim : Tendsto F₁ (𝓝[>] 0) (𝓝 (1 + L + δ)) := by
    refine ((hLoopForward.const_add 1).add_const δ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hDirac t ht).symm
  constructor
  · intro hOne
    have h := tendsto_nhds_unique hLim hOne
    linarith
  · intro hδ
    convert hLim using 2
    rw [hδ]
    ring

/-- Static g-factor with on-shell charge renormalization. At each photon mass
`lam > 0`, the renormalized Dirac form factor tends to `1` and twice the
on-shell spin coupling tends to `2(1 + F₂(0, lam))` as `t → 0⁺`. The static
g-factor `g(lam) = lim_{t→0⁺} 2 cSpin(t, lam)` then satisfies
`(g(lam) - 2)/2 → alpha/(2π)` as `lam → 0⁺`. Here `g` is twice the spin-coupling
coefficient by definition; `schwinger_magnetic_moment` derives it from the static
Breit-frame current instead. -/
theorem schwinger_static_g_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ F₁ cConv cSpin : ℝ → ℝ → ℝ) (δ L : ℝ → ℝ)
    (hKin : ∀ t, 0 < t →
      SchwingerOnShellKinematics metric gamma (f t) (P t) (Q t) (G t) (p t) (q t) (g t)
        (u t) (v t) (d t) m t)
    (hVertex : ∀ t, 0 < t → ∀ lam, 0 < lam →
      ∃ (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V),
        SchwingerSuppliedVertex metric gamma (f t) (P t) (Q t) (G t) m t lam alpha E s J
          (Λ t lam))
    (hIndep : ∀ t, 0 < t →
      LinearIndependent ℝ ![f t (G t), f t (schwingerPauliStructure (P t) (Q t) (G t))])
    (hForm : ∀ t, 0 < t → ∀ lam, 0 < lam → Λ t lam = F₁loop t lam • f t (G t) +
      (F₂ t lam / m) • f t (schwingerPauliStructure (P t) (Q t) (G t)))
    (hSpinIndep : ∀ t, 0 < t →
      LinearIndependent ℝ ![f t 1, f t (schwingerPauliStructure (P t) (Q t) (G t))])
    (hSpin : ∀ t, 0 < t → ∀ lam, 0 < lam →
      f t (F₁ t lam • G t + (F₂ t lam / m) • schwingerPauliStructure (P t) (Q t) (G t)) =
        cConv t lam • f t 1 +
          (cSpin t lam / m) • f t (schwingerPauliStructure (P t) (Q t) (G t)))
    (hDirac : ∀ t, 0 < t → ∀ lam, 0 < lam → F₁ t lam = 1 + F₁loop t lam + δ lam)
    (hLoopForward : ∀ lam, 0 < lam →
      Tendsto (fun t => F₁loop t lam) (𝓝[>] 0) (𝓝 (L lam)))
    (hSubtract : ∀ lam, 0 < lam → δ lam = -L lam) :
    (∀ lam, 0 < lam → Tendsto (fun t => F₁ t lam) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ lam, 0 < lam → Tendsto (fun t => F₂ t lam) (𝓝[>] 0)
        (𝓝 (schwingerPauliRegIntegral alpha m 0 lam))) ∧
      (∀ lam, 0 < lam → Tendsto (fun t => 2 * cSpin t lam) (𝓝[>] 0)
        (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha m 0 lam)))) ∧
      Tendsto (fun lam => (limUnder (𝓝[>] 0) (fun t => 2 * cSpin t lam) - 2) / 2)
        (𝓝[>] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  have hCharge : ∀ lam, 0 < lam → Tendsto (fun t => F₁ t lam) (𝓝[>] 0) (𝓝 1) :=
    fun lam hlam => (schwinger_on_shell_counterterm (fun t => F₁loop t lam)
      (fun t => F₁ t lam) (L lam) (δ lam) (fun t ht => hDirac t ht lam hlam)
      (hLoopForward lam hlam)).2 (hSubtract lam hlam)
  have hF : ∀ t, 0 < t → ∀ lam, 0 < lam → F₂ t lam = schwingerPauliRegIntegral alpha m t lam := by
    intro t ht lam hlam
    obtain ⟨E, s, J, hV⟩ := hVertex t ht lam hlam
    exact schwinger_supplied_vertex_pauli_form_factor metric gamma (f t) (P t) (Q t) (G t)
      (p t) (q t) (g t) (u t) (v t) (d t) m t lam alpha E s J (Λ t lam) (F₁loop t lam)
      (F₂ t lam) hm ht.le hlam (hKin t ht) hV (hIndep t ht) (hForm t ht lam hlam)
  have hStatic : ∀ lam, 0 < lam → Tendsto (fun t => F₂ t lam) (𝓝[>] 0)
      (𝓝 (schwingerPauliRegIntegral alpha m 0 lam)) := by
    intro lam hlam
    refine ((schwinger_pauli_reg_transfer_continuity alpha m lam hm hlam).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hF t ht lam hlam).symm
  have hCoeff : ∀ t, 0 < t → ∀ lam, 0 < lam → cSpin t lam = F₁ t lam + F₂ t lam := by
    intro t ht lam hlam
    have hK := hKin t ht
    exact (schwinger_spin_coupling_coefficient (f t) (P t) (Q t) (G t) m (u t) (v t) (F₁ t lam)
      (F₂ t lam) (cConv t lam) (cSpin t lam) hm.ne' hK.hOnP hK.hOnQ hK.hGP hK.hGQ
      (hSpinIndep t ht) (hSpin t ht lam hlam)).1
  have hG : ∀ lam, 0 < lam → Tendsto (fun t => 2 * cSpin t lam) (𝓝[>] 0)
      (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha m 0 lam))) := by
    intro lam hlam
    refine (((hCharge lam hlam).add (hStatic lam hlam)).const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hCoeff t ht lam hlam]
  refine ⟨hCharge, hStatic, hG, ?_⟩
  refine (schwinger_pauli_reg_static_mass_removal alpha m hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [(hG lam hlam).limUnder_eq]
  ring

end Coelestis.QuantumFieldTheory
