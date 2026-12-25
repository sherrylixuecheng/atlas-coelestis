import Mathlib

/-!
# PL-05 · Vlasov and Vlasov–Poisson conservation laws in `d` dimensions

Setting. Phase space is `ℝᵈ × ℝᵈ` (`VlasovPhaseSpace d`, positions × velocities) with Lebesgue
measure, for an arbitrary dimension `d`. A distribution function `f(t, x, v)` is `C¹` in
`(t, x, v)`, its support in phase space is compact, uniformly for times in every unit interval,
and it solves the Vlasov equation with unit charge and mass,
`∂ₜf + v·∇ₓf + E(t, x)·∇ᵥf = 0`, written as the derivative of `f` along the characteristic
vector `(1, v, E(t, x))`. The force field `E(t, ·)` is continuous.

Results.
* `vlasov_phase_integral_hasDerivAt`: for any `C¹` density `Q` with the same support condition,
  `d/dt ∫ Q = ∫ DQ · (1, v, E)`. The transport term vanishes by integration by parts in `x` and
  in `v` (the field `(v, E(x))` is divergence free); the time derivative passes under the
  integral by dominated convergence. Both steps are proved here.
* Mass conservation, Casimir conservation `∫ G(f)` for every `C¹` `G` with `G 0 = 0`, the weighted
  moment balance, the momentum balance `d/dt ∫ vₖ f = ∫ Eₖ(x) f`, and the kinetic-energy balance
  `d/dt ∫ (|v|²/2) f = ∫ (v·E) f`.
* `vlasov_poisson_energy_conserved`: with `E = -∇ₓφ` for a `C²` potential solving
  `-Δφ = ρ - n₀`, `ρ = ∫ f dv`, and a continuous compactly supported static background `n₀`,
  the total energy `∫ (|v|²/2) f + ½ ∫ |∇φ|²` is constant. Proof: the phase-space identity
  `d/dt ∫ (|v|²/2 + φ) f = ∫ ∂ₜφ f`, Fubini, Poisson's equation and Green's identity
  `∫ g ∂ᵢ∂ᵢφ = -∫ ∂ᵢg ∂ᵢφ` (Mathlib's whole-space integration by parts) applied with `g = φ`
  and `g = ∂ₜφ`, and symmetry of second derivatives.
* `vlasov_poisson_momentum_balance`: for the same self-consistent system,
  `d/dt ∫ vₖ f = -∫ ∂ₖφ n₀`. The self-force `∑ᵢ ∫ ∂ₖφ ∂ᵢ∂ᵢφ` vanishes (Green's identity and
  symmetry of second derivatives), so only the force of the static background remains.
  `vlasov_poisson_momentum_conserved`: without background (`-Δφ = ρ`) total momentum is constant.
* Periodic setting `𝕋ᵈ × ℝᵈ`, realised as the unit cell `[0,1]ᵈ × ℝᵈ` with `f` `1`-periodic in
  every position coordinate and vanishing for large `|v|` (locally uniformly in time):
  `vlasov_torus_integral_hasDerivAt` (position transport integrates to zero over a period by
  the fundamental theorem of calculus and periodicity, velocity transport by integration by
  parts), mass and Casimir conservation, the weighted-moment, momentum and kinetic-energy
  balances.
* Vlasov–Poisson on `𝕋ᵈ × ℝᵈ`: with a `C²` potential `φ`, `1`-periodic in position,
  `E = -∇ₓφ` and `-Δφ = ρ - n₀` for a continuous static background `n₀` (in particular the
  uniform background `n₀ = n̄`), `vlasov_torus_poisson_energy_conserved` shows that
  `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f + ½ ∫_{[0,1]ᵈ} |∇φ|²` is constant, with no decay hypotheses: the
  Green identities are over a period cell (Fubini, the fundamental theorem of calculus and
  periodicity). `vlasov_torus_poisson_momentum_balance` gives `d/dt ∫ vₖ f = -∫ ∂ₖφ n₀`, and
  `vlasov_torus_poisson_momentum_conserved` shows that for a uniform background
  (`∫ n̄ ∂ₖφ = 0` by periodicity) total momentum is constant.

Explicit assumptions. Compact phase-space support of `f` on `ℝᵈ × ℝᵈ` (on the torus:
periodicity of `f` and `φ` and vanishing of `f` at large velocity); for the field energy on
`ℝᵈ`, the decay hypotheses `hDecay*` (integrability on `ℝᵈ` of the products of `φ`, `∂ₜφ`,
their gradients and `∂ᵢ∂ᵢφ` that appear in the integrations by parts) and an integrable
dominating function `hDominated` for `∂ₜ |∇φ|²` near each time. These hold when the total charge `∫ (ρ - n₀)`
vanishes and `φ` has the corresponding multipole decay; for a net charge in `d ≤ 3` the
product `φ ∂ᵢφ` is not integrable and this version does not apply.

Not covered: existence, uniqueness or regularity of solutions; non-compactly supported `f`
on `ℝᵈ × ℝᵈ`; net-charge configurations on `ℝᵈ` in `d ≤ 3`; a torus of general period lattice
(only the unit lattice `ℤᵈ` is treated).

Catalogue id: PL-05. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter
open scoped Topology

/-- Phase space `ℝᵈ × ℝᵈ` of positions and velocities. -/
abbrev VlasovPhaseSpace (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

private lemma vps_integrable {d : ℕ} (h : VlasovPhaseSpace d → ℝ) (hc : Continuous h)
    (K : Set (VlasovPhaseSpace d)) (hK : IsCompact K) (hz : ∀ z ∉ K, h z = 0) :
    Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

private lemma vps_ibp_zero {d : ℕ} (h h' g : VlasovPhaseSpace d → ℝ) (w : VlasovPhaseSpace d)
    (hh : ∀ z, HasLineDerivAt ℝ h (h' z) z w) (hg : ∀ z (s : ℝ), g (z + s • w) = g z)
    (hi1 : Integrable fun z => h' z * g z) (hi2 : Integrable fun z => h z * g z) :
    ∫ z, h' z * g z = 0 := by
  have : (volume : Measure (VlasovPhaseSpace d)).IsAddHaarMeasure := by
    have := isAddHaarMeasure_volume_pi (Fin d)
    exact Measure.prod.instIsAddHaarMeasure volume volume
  have hg' : ∀ z, HasLineDerivAt ℝ g 0 z w := by
    intro z
    have hcst : (fun s : ℝ => g (z + s • w)) = fun _ => g z := funext (hg z)
    unfold HasLineDerivAt
    rw [hcst]
    exact hasDerivAt_const _ _
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := h) (f' := h') (g := g)
    (g' := fun _ => (0 : ℝ)) (v := w) (by simpa using hi1) (by simp) (by simpa using hi2)
    (fun z _ => hh z) (fun z _ => hg' z)
  simp only [ContinuousLinearMap.mul_apply', mul_zero, integral_zero] at key
  linarith

/-- Differentiation under the integral sign for densities that vanish off a fixed compact set
near the time `t`. -/
private lemma vlasov_hasDerivAt_integral_of_compact {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] (F F' : ℝ → α → ℝ) (hF : ∀ s, Continuous (F s))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s z, HasDerivAt (fun r => F r z) (F' s z) s)
    (K : Set α) (hK : IsCompact K) (t : ℝ) (hFK : ∀ z ∉ K, F t z = 0)
    (hF'K : ∀ s ∈ Metric.ball t 1, ∀ z ∉ K, F' s z = 0) :
    Integrable (F' t) μ ∧ HasDerivAt (fun s => ∫ z, F s z ∂μ) (∫ z, F' t z ∂μ) t := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ Metric.closedBall t 1 ×ˢ K, ‖Function.uncurry F' p‖ ≤ C :=
    ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'.continuousOn
  have hbound : ∀ z, ∀ s ∈ Metric.ball t 1, ‖F' s z‖ ≤ K.indicator (fun _ => C) z := by
    intro z s hs
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
      exact hC (s, z) ⟨Metric.ball_subset_closedBall hs, hz⟩
    · rw [Set.indicator_of_notMem hz, hF'K s hs z hz, norm_zero]
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hbint : Integrable (K.indicator fun _ => C) μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hKm
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := t) (bound := K.indicator fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.intro hK hFK))
    (hF'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (ae_of_all _ fun z s hs => hbound z s hs) hbint (ae_of_all _ fun z s _ => hd s z)

/-- **Phase-space transport identity.** For a `C¹` density `Q(t, x, v)` with compact
phase-space support (locally uniform in time) and a continuous force field `E(t, x)`,
the time derivative of `∫ Q` equals the integral of the derivative of `Q` along the
characteristic vector field `(1, v, E(t, x))`. The vector field `(v, E(x))` is
divergence free, so its transport term integrates to zero by integration by parts. -/
theorem vlasov_phase_integral_hasDerivAt {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, Q t z = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z)
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))) t := by
  obtain ⟨K, hK, hQK⟩ := hSupp t
  set D := fderiv ℝ (Function.uncurry Q) with hDdef
  have hDc : Continuous D := hQ.continuous_fderiv one_ne_zero
  have hdiff : ∀ p, HasFDerivAt (Function.uncurry Q) (D p) p := fun p =>
    ((hQ.differentiable one_ne_zero) p).hasFDerivAt
  have hQc : ∀ s, Continuous (Q s) := fun s =>
    hQ.continuous.comp (Continuous.prodMk_right s)
  have htime : ∀ s z, HasDerivAt (fun r => Q r z) (D (s, z) (1, 0)) s := by
    intro s z
    have hpath : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : VlasovPhaseSpace d)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (hdiff (s, z)).comp_hasDerivAt s hpath
  have hspace : ∀ z, HasFDerivAt (Q t)
      ((D (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (VlasovPhaseSpace d))) z := fun z =>
    (hdiff (t, z)).comp z (hasFDerivAt_prodMk_right t z)
  have hKc : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- Spatial derivatives vanish off `K`.
  have hspace0 : ∀ z ∉ K, ∀ w : VlasovPhaseSpace d, D (t, z) (0, w) = 0 := by
    intro z hz w
    have hloc : Q t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hKc.mem_nhds hz] with y hy using hQK t (Metric.mem_ball_self one_pos) y hy
    have h0 := (hspace z).unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hloc)
    have := congrArg (fun L : VlasovPhaseSpace d →L[ℝ] ℝ => L w) h0
    simpa using this
  -- Time derivative vanishes off `K`.
  have hzero : ∀ s ∈ Metric.ball t 1, ∀ z ∉ K, D (s, z) (1, 0) = 0 := by
    intro s hs z hz
    have hloc : (fun r => Q r z) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with r hr using hQK r hr z hz
    exact (htime s z).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hloc)
  have hderiv := vlasov_hasDerivAt_integral_of_compact volume Q (fun s z => D (s, z) (1, 0))
    hQc (hDc.clm_apply continuous_const) htime K hK t
    (hQK t (Metric.mem_ball_self one_pos)) hzero
  -- The transport term integrates to zero.
  have hcontw : ∀ w : VlasovPhaseSpace d, Continuous fun z => D (t, z) (0, w) := fun w =>
    (hDc.comp (Continuous.prodMk_right t)).clm_apply continuous_const
  have hlin : ∀ w : VlasovPhaseSpace d, ∀ z, HasLineDerivAt ℝ (Q t) (D (t, z) (0, w)) z w := by
    intro w z
    simpa using (hspace z).hasLineDerivAt w
  have hX : ∀ z : VlasovPhaseSpace d, D (t, z) (0, (z.2, E t z.1)) =
      ∑ i, (D (t, z) (0, (Pi.single i 1, 0)) * z.2 i +
        D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i) := by
    intro z
    have hvec : ((0 : ℝ), (z.2, E t z.1)) = ∑ i : Fin d,
        (z.2 i • ((0 : ℝ), ((Pi.single i 1 : Fin d → ℝ), (0 : Fin d → ℝ))) +
          E t z.1 i • ((0 : ℝ), ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)))) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (E t z.1 i)]
  have hterm1 : ∀ i, ∫ z : VlasovPhaseSpace d, D (t, z) (0, (Pi.single i 1, 0)) * z.2 i = 0 := by
    intro i
    have hgc : Continuous fun z : VlasovPhaseSpace d => z.2 i :=
      (continuous_apply i).comp continuous_snd
    refine vps_ibp_zero (Q t) _ (fun z => z.2 i) _ (hlin _) (fun z s => by simp) ?_ ?_
    · refine vps_integrable _ ((hcontw _).mul hgc) K hK fun z hz => ?_
      simp [hspace0 z hz]
    · refine vps_integrable _ ((hQc t).mul hgc) K hK fun z hz => ?_
      simp [hQK t (Metric.mem_ball_self one_pos) z hz]
  have hterm2 : ∀ i, ∫ z : VlasovPhaseSpace d,
      D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i = 0 := by
    intro i
    have hgc : Continuous fun z : VlasovPhaseSpace d => E t z.1 i :=
      (continuous_apply i).comp ((hE t).comp continuous_fst)
    refine vps_ibp_zero (Q t) _ (fun z => E t z.1 i) _ (hlin _) (fun z s => by simp) ?_ ?_
    · refine vps_integrable _ ((hcontw _).mul hgc) K hK fun z hz => ?_
      simp [hspace0 z hz]
    · refine vps_integrable _ ((hQc t).mul hgc) K hK fun z hz => ?_
      simp [hQK t (Metric.mem_ball_self one_pos) z hz]
  have hint1 : ∀ i, Integrable fun z : VlasovPhaseSpace d =>
      D (t, z) (0, (Pi.single i 1, 0)) * z.2 i := fun i =>
    vps_integrable _ ((hcontw _).mul ((continuous_apply i).comp continuous_snd)) K hK
      fun z hz => by simp [hspace0 z hz]
  have hint2 : ∀ i, Integrable fun z : VlasovPhaseSpace d =>
      D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i := fun i =>
    vps_integrable _ ((hcontw _).mul ((continuous_apply i).comp ((hE t).comp continuous_fst)))
      K hK fun z hz => by simp [hspace0 z hz]
  have htrans : ∫ z, D (t, z) (0, (z.2, E t z.1)) = 0 := by
    simp_rw [hX]
    rw [integral_finsetSum (μ := volume) Finset.univ (f := fun i (z : VlasovPhaseSpace d) =>
      D (t, z) (0, (Pi.single i 1, 0)) * z.2 i + D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i)
      fun i _ => (hint1 i).add (hint2 i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (hint1 i) (hint2 i), hterm1, hterm2, add_zero]
  have htransint : Integrable fun z => D (t, z) (0, (z.2, E t z.1)) := by
    simp_rw [hX]
    exact integrable_finsetSum' (μ := volume) Finset.univ (f := fun i (z : VlasovPhaseSpace d) =>
      D (t, z) (0, (Pi.single i 1, 0)) * z.2 i + D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i)
      (fun i _ => (hint1 i).add (hint2 i)) |>.congr (ae_of_all _ fun z => by simp)
  have hsplit : ∀ z : VlasovPhaseSpace d, D (t, z) (1, (z.2, E t z.1)) =
      D (t, z) (1, 0) + D (t, z) (0, (z.2, E t z.1)) := by
    intro z
    rw [← map_add]
    simp
  have heq : (∫ z, D (t, z) (1, (z.2, E t z.1))) = ∫ z, D (t, z) (1, 0) := by
    simp_rw [hsplit]
    rw [integral_add hderiv.1 htransint, htrans, add_zero]
  rw [heq]
  exact hderiv.2

private lemma vlasov_const_of_hasDerivAt_zero (F : ℝ → ℝ) (hF : ∀ t, HasDerivAt F 0 t) (t : ℝ) :
    F t = F 0 :=
  is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0

/-- **Mass conservation.** A `C¹` compactly supported solution of the Vlasov equation
`∂ₜf + v·∇ₓf + E·∇ᵥf = 0` in `d` dimensions keeps its phase-space integral. -/
theorem vlasov_mass_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, f t z = ∫ z, f 0 z := by
  refine vlasov_const_of_hasDerivAt_zero (fun s => ∫ z, f s z) (fun s => ?_) t
  have h := vlasov_phase_integral_hasDerivAt f E hf hE hSupp s
  simpa [hVlasov s] using h

/-- **Casimir conservation.** For every `C¹` function `G` with `G 0 = 0`, the Casimir
integral `∫ G(f)` of a `C¹` compactly supported Vlasov solution is constant in time. -/
theorem vlasov_casimir_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, G (f t z) = ∫ z, G (f 0 z) := by
  have hQ : ContDiff ℝ 1 (Function.uncurry fun s z => G (f s z)) := hG.comp hf
  have hSuppQ : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, G (f t z) = 0 := by
    intro t₀
    obtain ⟨K, hK, hz⟩ := hSupp t₀
    exact ⟨K, hK, fun t ht z hzK => by rw [hz t ht z hzK, hG0]⟩
  refine vlasov_const_of_hasDerivAt_zero (fun s => ∫ z, G (f s z)) (fun s => ?_) t
  have h := vlasov_phase_integral_hasDerivAt _ E hQ hE hSuppQ s
  refine h.congr_deriv ?_
  have hpt : ∀ z : VlasovPhaseSpace d,
      fderiv ℝ (Function.uncurry fun s z => G (f s z)) (s, z) (1, (z.2, E s z.1)) = 0 := by
    intro z
    have hF := ((hf.differentiable one_ne_zero) (s, z)).hasFDerivAt
    have hGd := ((hG.differentiable one_ne_zero) (f s z)).hasDerivAt
    have hcomp := hGd.comp_hasFDerivAt (s, z) hF
    have hfun : (Function.uncurry fun s z => G (f s z)) = G ∘ Function.uncurry f := rfl
    rw [hfun, hcomp.fderiv]
    simp [hVlasov s z]
  simp [hpt]

/-- **Weighted moment balance.** For a `C¹` phase-space weight `w`, the time derivative of
`∫ w f` along a `C¹` compactly supported Vlasov solution is `∫ (Dw · (v, E)) f`. -/
theorem vlasov_weighted_moment_hasDerivAt {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hw : ContDiff ℝ 1 w)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z)
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z) t := by
  have hQ : ContDiff ℝ 1 (Function.uncurry fun s z => w z * f s z) :=
    (hw.comp contDiff_snd).mul hf
  have hSuppQ : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, w z * f t z = 0 := by
    intro t₀
    obtain ⟨K, hK, hz⟩ := hSupp t₀
    exact ⟨K, hK, fun t ht z hzK => by rw [hz t ht z hzK, mul_zero]⟩
  have h := vlasov_phase_integral_hasDerivAt _ E hQ hE hSuppQ t
  refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hF := ((hf.differentiable one_ne_zero) (t, z)).hasFDerivAt
  have hW := ((hw.differentiable one_ne_zero) z).hasFDerivAt.comp (t, z)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := VlasovPhaseSpace d) (p := (t, z)))
  have hprod := hW.mul hF
  have hfun : (Function.uncurry fun s z => w z * f s z) =
      (w ∘ Prod.snd) * Function.uncurry f := rfl
  show fderiv ℝ (Function.uncurry fun s z => w z * f s z) (t, z) (1, (z.2, E t z.1)) = _
  rw [hfun, hprod.fderiv]
  simp [hVlasov t z, mul_comm]

/-- **Momentum balance.** The `k`-th momentum `∫ vₖ f` changes at the rate `∫ Eₖ(x) f`. -/
theorem vlasov_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (∫ z, E t z.1 k * f t z) t := by
  have hw : ContDiff ℝ 1 fun z : VlasovPhaseSpace d => z.2 k := by
    fun_prop
  refine (vlasov_weighted_moment_hasDerivAt f E _ hf hE hw hSupp hVlasov t).congr_deriv
    (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hd : HasFDerivAt (fun z : VlasovPhaseSpace d => z.2 k)
      ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) k z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ))
  simp [hd.fderiv]

private lemma vlasov_kinetic_weight_hasFDerivAt {d : ℕ} (z : VlasovPhaseSpace d) :
    HasFDerivAt (fun z : VlasovPhaseSpace d => ∑ i, z.2 i ^ 2 / 2)
      (∑ i, z.2 i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))) z := by
  refine HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ)
    (A := fun i (y : VlasovPhaseSpace d) => y.2 i ^ 2 / 2) fun i _ => ?_
  have hi := HasFDerivAt.mul_const (HasFDerivAt.pow ((hasFDerivAt_apply (𝕜 := ℝ) i z.2).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin d → ℝ) (F := Fin d → ℝ) (p := z))) 2) (1 / 2 : ℝ)
  convert hi using 1
  · funext y
    simp only [Function.comp_apply]
    ring
  · refine ContinuousLinearMap.ext fun y => ?_
    simp
    ring

/-- **Kinetic-energy balance.** The kinetic energy `∫ (|v|²/2) f` changes at the rate of the
work `∫ (v·E(x)) f` done by the force field. -/
theorem vlasov_kinetic_energy_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z)
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z) t := by
  have hw : ContDiff ℝ 1 fun z : VlasovPhaseSpace d => ∑ i, z.2 i ^ 2 / 2 := by
    fun_prop
  refine (vlasov_weighted_moment_hasDerivAt f E _ hf hE hw hSupp hVlasov t).congr_deriv
    (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hd := vlasov_kinetic_weight_hasFDerivAt z
  simp only [hd.fderiv]
  simp

/-! ## Self-consistent electrostatic energy -/

/-- Spatial partial derivative `∂ᵢφ(t, x)` of a time-dependent potential. -/
noncomputable def vlasovPotDx {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1)

/-- Time derivative `∂ₜφ(t, x)` of a time-dependent potential. -/
noncomputable def vlasovPotDt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)

/-- Second spatial derivative `∂ᵢ∂ᵢφ(t, x)`. -/
noncomputable def vlasovPotDxx {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (0, Pi.single i 1)

/-- Mixed derivative `∂ᵢ(∂ₜφ)(t, x)`. -/
noncomputable def vlasovPotDxt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (1, 0)

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def vlasovPhaseDensity {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ v, f t (x, v)

/-- Kinetic energy `∫ (|v|²/2) f dx dv`. -/
noncomputable def vlasovPhaseKinetic {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (∑ i, z.2 i ^ 2 / 2) * f t z

/-- Electrostatic field energy `½ ∫ |∇φ|² dx`. -/
noncomputable def vlasovFieldEnergy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∫ x, ∑ i, vlasovPotDx φ i t x ^ 2) / 2

private lemma vlasov_green_coord {d : ℕ} (a a' b b' : (Fin d → ℝ) → ℝ) (i : Fin d)
    (ha : ∀ x, HasLineDerivAt ℝ a (a' x) x (Pi.single i 1))
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x (Pi.single i 1))
    (h1 : Integrable fun x => a' x * b x) (h2 : Integrable fun x => a x * b' x)
    (h3 : Integrable fun x => a x * b x) :
    ∫ x, a x * b' x = -∫ x, a' x * b x := by
  have := isAddHaarMeasure_volume_pi (Fin d)
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := a) (f' := a') (g := b) (g' := b')
    (v := Pi.single i 1) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (fun x _ => ha x) (fun x _ => hb x)

private lemma vlasov_lineDeriv_pot {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (e x : Fin d → ℝ) :
    HasLineDerivAt ℝ (φ t) (fderiv ℝ (Function.uncurry φ) (t, x) (0, e)) x e := by
  have h := (((hφ.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).hasLineDerivAt e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
  exact h

private lemma vlasov_lineDeriv_fderiv_apply {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) (w : ℝ × (Fin d → ℝ))
    (e x : Fin d → ℝ) :
    HasLineDerivAt ℝ (fun y => fderiv ℝ (Function.uncurry φ) (t, y) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, e) w) x e := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) :=
    hφ.fderiv_right (m := 1) (by norm_num)
  have hL := ((((hD.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).hasLineDerivAt e)
  have h := HasDerivAt.clm_apply hL (hasDerivAt_const (0 : ℝ) w)
  simpa [HasLineDerivAt] using h

private lemma vlasov_clm_decomp {d : ℕ} (L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ) (a : ℝ)
    (v : Fin d → ℝ) :
    L (a, v) = a * L (1, 0) + ∑ i, v i * L (0, Pi.single i 1) := by
  have hvec : (a, v) = a • ((1 : ℝ), (0 : Fin d → ℝ)) +
      ∑ i : Fin d, v i • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_add, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma vlasov_phase_fubini {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (F : VlasovPhaseSpace d → ℝ) (hF : Continuous F) (K : Set (VlasovPhaseSpace d))
    (hK : IsCompact K) (hFK : ∀ z ∉ K, F z = 0) :
    ∫ z, g z.1 * F z = ∫ x, g x * ∫ v, F (x, v) := by
  have hint : Integrable (fun z : VlasovPhaseSpace d => g z.1 * F z) :=
    vps_integrable _ ((hg.comp continuous_fst).mul hF) K hK fun z hz => by simp [hFK z hz]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp only [integral_const_mul]


/-- The energy weight `|v|²/2 + φ(t, x)` is `C¹` in `(t, x, v)`. -/
private lemma vlasov_energy_weight_contDiff {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ1 : ContDiff ℝ 1 (Function.uncurry φ)) :
    ContDiff ℝ 1 (fun p : ℝ × VlasovPhaseSpace d =>
      ∑ i, p.2.2 i ^ 2 / 2 + Function.uncurry φ (p.1, p.2.1)) := by
  refine ContDiff.add (by fun_prop) (hφ1.comp ?_)
  fun_prop

/-- Algebraic core of the energy law, shared by `ℝᵈ` and the torus: along the characteristic
vector, the derivative of `(|v|²/2 + φ) f` is `∂ₜφ f` (the work `v·E f` cancels `v·∇φ f`). -/
private lemma vlasov_weighted_energy_pointwise {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x) (s : ℝ) (z : VlasovPhaseSpace d) :
    fderiv ℝ (Function.uncurry fun s z => (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) (s, z)
      (1, (z.2, E s z.1)) = vlasovPotDt φ s z.1 * f s z := by
  have hW := vlasov_energy_weight_contDiff φ hφ1
  have hF := ((hf.differentiable one_ne_zero) (s, z)).hasFDerivAt
  have hWd := ((hW.differentiable one_ne_zero) (s, z)).hasFDerivAt
  have hfun : (Function.uncurry fun s z => (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) =
      (((fun z : VlasovPhaseSpace d => ∑ i, z.2 i ^ 2 / 2) ∘ Prod.snd +
        Function.uncurry φ ∘ fun p : ℝ × VlasovPhaseSpace d => (p.1, p.2.1)) *
          Function.uncurry f) := rfl
  show fderiv ℝ (Function.uncurry fun s z => (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) (s, z)
    (1, (z.2, E s z.1)) = vlasovPotDt φ s z.1 * f s z
  have hπ : HasFDerivAt (fun p : ℝ × VlasovPhaseSpace d => (p.1, p.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (VlasovPhaseSpace d)).prod
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (VlasovPhaseSpace d)))) (s, z) :=
    ((ContinuousLinearMap.fst ℝ ℝ (VlasovPhaseSpace d)).prod
        ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (VlasovPhaseSpace d)))).hasFDerivAt
  have hφd := ((hφ1.differentiable one_ne_zero) (s, z.1)).hasFDerivAt.comp (s, z) hπ
  have hkin := (vlasov_kinetic_weight_hasFDerivAt z).comp (s, z)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := VlasovPhaseSpace d) (p := (s, z)))
  have hWfd := hkin.add hφd
  rw [hfun]
  rw [(hWfd.mul hF).fderiv]
  have hdec := vlasov_clm_decomp (fderiv ℝ (Function.uncurry φ) (s, z.1)) 1 z.2
  have hcancel : ∑ i, z.2 i * E s z.1 i + ∑ i, z.2 i * fderiv ℝ (Function.uncurry φ) (s, z.1) (0, Pi.single i 1) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hField, vlasovPotDx]
    ring
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hVlasov s z,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    mul_zero, zero_add, Function.uncurry_apply_pair]
  rw [hdec]
  simp only [vlasovPotDt]
  linear_combination (f s z) * hcancel

private lemma vlasov_poisson_weighted_energy_hasDerivAt {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hEc : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x) (s : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z)
      (∫ z, vlasovPotDt φ s z.1 * f s z) s := by
  have hQ : ContDiff ℝ 1 (Function.uncurry fun s z =>
      (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) := (vlasov_energy_weight_contDiff φ hφ1).mul hf
  have hSuppQ : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, (∑ i, z.2 i ^ 2 / 2 + φ t z.1) * f t z = 0 := by
    intro t₀
    obtain ⟨K, hK, hz⟩ := hSupp t₀
    exact ⟨K, hK, fun t ht z hzK => by rw [hz t ht z hzK, mul_zero]⟩
  exact (vlasov_phase_integral_hasDerivAt _ E hQ hEc hSuppQ s).congr_deriv
    (integral_congr_ae (ae_of_all _ fun z =>
      vlasov_weighted_energy_pointwise f E φ hf hφ1 hVlasov hField s z))

private lemma vlasov_poisson_green_density {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (s : ℝ) (g : (Fin d → ℝ) → ℝ) (g' : Fin d → (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (hg' : ∀ i x, HasLineDerivAt ℝ g (g' i x) x (Pi.single i 1))
    (h1 : ∀ i, Integrable fun x => g' i x * vlasovPotDx φ i s x)
    (h2 : ∀ i, Integrable fun x => g x * vlasovPotDxx φ i s x)
    (h3 : ∀ i, Integrable fun x => g x * vlasovPotDx φ i s x) :
    ∫ x, g x * vlasovPhaseDensity f s x =
      (∫ x, g x * n₀ x) + ∑ i, ∫ x, g' i x * vlasovPotDx φ i s x := by
  have hρ : ∀ x, g x * vlasovPhaseDensity f s x =
      g x * n₀ x - ∑ i, g x * vlasovPotDxx φ i s x := by
    intro x
    rw [← Finset.mul_sum]
    linear_combination (-g x) * hPoisson s x
  have hgn : Integrable fun x => g x * n₀ x :=
    (hg.mul hn₀).integrable_of_hasCompactSupport hn₀c.mul_left
  have hsum : Integrable fun x => ∑ i, g x * vlasovPotDxx φ i s x :=
    integrable_finsetSum' (μ := volume) Finset.univ
      (f := fun i x => g x * vlasovPotDxx φ i s x) (fun i _ => h2 i)
      |>.congr (ae_of_all _ fun x => by simp)
  simp_rw [hρ]
  rw [integral_sub hgn hsum,
    integral_finsetSum (μ := volume) Finset.univ
      (f := fun i x => g x * vlasovPotDxx φ i s x) (fun i _ => h2 i),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vlasov_green_coord g (g' i) (vlasovPotDx φ i s) (vlasovPotDxx φ i s) i (hg' i)
    (fun x => vlasov_lineDeriv_fderiv_apply φ hφ s (0, Pi.single i 1) (Pi.single i 1) x)
    (h1 i) (h2 i) (h3 i), neg_neg]

private lemma vlasov_background_hasDerivAt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ) (hφ1 : ContDiff ℝ 1 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀) (s : ℝ) :
    HasDerivAt (fun r => ∫ x, φ r x * n₀ x) (∫ x, vlasovPotDt φ s x * n₀ x) s := by
  have hφc : Continuous (Function.uncurry φ) := hφ1.continuous
  have hDtc : Continuous (Function.uncurry (vlasovPotDt φ)) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have htime : ∀ r x, HasDerivAt (fun q => φ q x) (vlasovPotDt φ r x) r := by
    intro r x
    have hpath : HasDerivAt (fun q : ℝ => (q, x)) ((1 : ℝ), (0 : Fin d → ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    exact ((hφ1.differentiable one_ne_zero) (r, x)).hasFDerivAt.comp_hasDerivAt r hpath
  refine (vlasov_hasDerivAt_integral_of_compact volume (fun r x => φ r x * n₀ x)
    (fun r x => vlasovPotDt φ r x * n₀ x)
    (fun r => (hφc.comp (Continuous.prodMk_right r)).mul hn₀)
    (hDtc.mul (hn₀.comp continuous_snd)) (fun r x => (htime r x).mul_const (n₀ x))
    (tsupport n₀) hn₀c s ?_ ?_).2
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · intro r _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

private lemma vlasov_field_sq_pointwise_hasDerivAt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (r : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun q => ∑ i, vlasovPotDx φ i q x ^ 2)
      (2 * ∑ i, vlasovPotDx φ i r x * vlasovPotDxt φ i r x) r := by
  have hDφ1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) :=
    hφ.fderiv_right (m := 1) (by norm_num)
  have hpath : HasDerivAt (fun q : ℝ => (q, x)) ((1 : ℝ), (0 : Fin d → ℝ)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  have hDpath :=
    ((hDφ1.differentiable one_ne_zero) (r, x)).hasFDerivAt.comp_hasDerivAt r hpath
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i q => vlasovPotDx φ i q x ^ 2)
    (A' := fun i => 2 * (vlasovPotDx φ i r x * vlasovPotDxt φ i r x)) fun i _ => ?_
  have hsymm : fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (r, x) (1, 0) (0, Pi.single i 1) =
      vlasovPotDxt φ i r x :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, Pi.single i 1)
  have hi : HasDerivAt (fun q => vlasovPotDx φ i q x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (r, x) (1, 0) (0, Pi.single i 1)) r := by
    have h := hDpath.clm_apply (hasDerivAt_const r ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)))
    simpa [vlasovPotDx, Function.comp_def] using h
  rw [hsymm] at hi
  have h2 := hi.pow 2
  convert h2 using 1
  simp
  ring

private lemma vlasov_field_sq_hasDerivAt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayRateGrad : ∀ t i, Integrable fun x => vlasovPotDxt φ i t x * vlasovPotDx φ i t x)
    (hDominated : ∀ t₀ : ℝ, ∃ g : (Fin d → ℝ) → ℝ, Integrable g ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ x, |∑ i, vlasovPotDx φ i t x * vlasovPotDxt φ i t x| ≤ g x)
    (s : ℝ) :
    HasDerivAt (fun r => ∫ x, ∑ i, vlasovPotDx φ i r x ^ 2)
      (2 * ∑ i, ∫ x, vlasovPotDxt φ i s x * vlasovPotDx φ i s x) s := by
  have hDφ1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) :=
    hφ.fderiv_right (m := 1) (by norm_num)
  have hDφc : Continuous (fderiv ℝ (Function.uncurry φ)) := hDφ1.continuous
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    hDφ1.continuous_fderiv one_ne_zero
  obtain ⟨g, hg, hgb⟩ := hDominated s
  have hd := vlasov_field_sq_pointwise_hasDerivAt φ hφ
  have hc : ∀ i r, Continuous fun x => vlasovPotDx φ i r x := by
    intro i r
    unfold vlasovPotDx
    exact (hDφc.comp (Continuous.prodMk_right r)).clm_apply continuous_const
  have hc' : ∀ i r, Continuous fun x => vlasovPotDxt φ i r x := by
    intro i r
    unfold vlasovPotDxt
    exact ((hD2c.comp (Continuous.prodMk_right r)).clm_apply continuous_const).clm_apply
      continuous_const
  have hcont : ∀ r, Continuous fun x => ∑ i, vlasovPotDx φ i r x ^ 2 := by
    intro r
    have hcr : ∀ i, Continuous fun x => vlasovPotDx φ i r x := fun i => hc i r
    fun_prop
  have hF'c : Continuous fun x => 2 * ∑ i, vlasovPotDx φ i s x * vlasovPotDxt φ i s x := by
    have hcs : ∀ i, Continuous fun x => vlasovPotDx φ i s x := fun i => hc i s
    have hcs' : ∀ i, Continuous fun x => vlasovPotDxt φ i s x := fun i => hc' i s
    fun_prop
  have hint : Integrable fun x => ∑ i, vlasovPotDx φ i s x ^ 2 := by
    simp only [sq]
    exact integrable_finsetSum' (μ := volume) Finset.univ
      (f := fun i x => vlasovPotDx φ i s x * vlasovPotDx φ i s x) (fun i _ => hDecayGrad s i)
      |>.congr (ae_of_all _ fun x => by simp)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r x => ∑ i, vlasovPotDx φ i r x ^ 2)
    (F' := fun r x => 2 * ∑ i, vlasovPotDx φ i r x * vlasovPotDxt φ i r x) (x₀ := s)
    (bound := fun x => 2 * g x) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r => (hcont r).aestronglyMeasurable) hint
    hF'c.aestronglyMeasurable
    (ae_of_all _ fun x r hr => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      exact mul_le_mul_of_nonneg_left (hgb r hr x) zero_le_two)
    (hg.const_mul 2) (ae_of_all _ fun x r _ => hd r x)).2
  have hval : (∫ x, 2 * ∑ i, vlasovPotDx φ i s x * vlasovPotDxt φ i s x) =
      2 * ∑ i, ∫ x, vlasovPotDxt φ i s x * vlasovPotDx φ i s x := by
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum (μ := volume) Finset.univ
    (f := fun i x => vlasovPotDx φ i s x * vlasovPotDxt φ i s x)
    (fun i _ => (hDecayRateGrad s i).congr (ae_of_all _ fun x => mul_comm _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [← hval]
  exact hmain

/-- **Energy conservation for the `d`-dimensional Vlasov–Poisson system.**
Let `f` be a `C¹` solution of `∂ₜf + v·∇ₓf + E·∇ᵥf = 0` with compact phase-space support
(locally uniform in time), let `E = -∇ₓφ` for a `C²` potential, and let `φ` solve
Poisson's equation `-Δφ = ρ - n₀` with `ρ = ∫ f dv` and a continuous, compactly supported,
time-independent background `n₀`. Under the stated decay hypotheses on `φ` (which make the
spatial integrations by parts legitimate and allow differentiation of the field energy under
the integral sign), the total energy `∫ (|v|²/2) f + ½ ∫ |∇φ|²` is constant. -/
theorem vlasov_poisson_energy_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayPot : ∀ t i, Integrable fun x => φ t x * vlasovPotDx φ i t x)
    (hDecayPotLap : ∀ t i, Integrable fun x => φ t x * vlasovPotDxx φ i t x)
    (hDecayRate : ∀ t i, Integrable fun x => vlasovPotDt φ t x * vlasovPotDx φ i t x)
    (hDecayRateLap : ∀ t i, Integrable fun x => vlasovPotDt φ t x * vlasovPotDxx φ i t x)
    (hDecayRateGrad : ∀ t i, Integrable fun x => vlasovPotDxt φ i t x * vlasovPotDx φ i t x)
    (hDominated : ∀ t₀ : ℝ, ∃ g : (Fin d → ℝ) → ℝ, Integrable g ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ x, |∑ i, vlasovPotDx φ i t x * vlasovPotDxt φ i t x| ≤ g x)
    (t : ℝ) :
    vlasovPhaseKinetic f t + vlasovFieldEnergy φ t =
      vlasovPhaseKinetic f 0 + vlasovFieldEnergy φ 0 := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hDφc : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ1.continuous_fderiv one_ne_zero
  have hφc : Continuous (Function.uncurry φ) := hφ.continuous
  have hEc : ∀ t, Continuous (E t) := by
    intro t
    refine continuous_pi fun i => ?_
    have heq : (fun x => E t x i) = fun x => -vlasovPotDx φ i t x :=
      funext fun x => hField t x i
    rw [heq]
    exact ((hDφc.comp (Continuous.prodMk_right t)).clm_apply continuous_const).neg
  have hfc : ∀ s, Continuous (f s) := fun s => hf.continuous.comp (Continuous.prodMk_right s)
  have hφx : ∀ s, Continuous (φ s) := fun s => hφc.comp (Continuous.prodMk_right s)
  have hDt : ∀ s, Continuous (vlasovPotDt φ s) := fun s =>
    ((hDφc.comp (Continuous.prodMk_right s)).clm_apply continuous_const)
  have hfK : ∀ s, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧ ∀ z ∉ K, f s z = 0 := by
    intro s
    obtain ⟨K, hK, hz⟩ := hSupp s
    exact ⟨K, hK, hz s (Metric.mem_ball_self one_pos)⟩
  -- `∫ φ f = ∫ φ n₀ + 2W`.
  have hA : ∀ s, ∫ z, φ s z.1 * f s z =
      (∫ x, φ s x * n₀ x) + ∫ x, ∑ i, vlasovPotDx φ i s x ^ 2 := by
    intro s
    obtain ⟨K, hK, hz⟩ := hfK s
    rw [vlasov_phase_fubini (φ s) (hφx s) (f s) (hfc s) K hK hz]
    change ∫ x, φ s x * vlasovPhaseDensity f s x = _
    rw [vlasov_poisson_green_density f φ n₀ hφ hn₀ hn₀c hPoisson s (φ s)
        (fun i => vlasovPotDx φ i s) (hφx s)
        (fun i x => vlasov_lineDeriv_pot φ hφ1 s (Pi.single i 1) x) (hDecayGrad s)
        (hDecayPotLap s) (hDecayPot s)]
    simp only [sq]
    exact congrArg (fun y => (∫ x, φ s x * n₀ x) + y) (integral_finsetSum (μ := volume) Finset.univ
      (f := fun i x => vlasovPotDx φ i s x * vlasovPotDx φ i s x)
      (fun i _ => hDecayGrad s i)).symm
  -- `∫ ∂ₜφ f = ∫ ∂ₜφ n₀ + ∑ ∫ ∂ᵢ∂ₜφ ∂ᵢφ`.
  have hR : ∀ s, ∫ z, vlasovPotDt φ s z.1 * f s z =
      (∫ x, vlasovPotDt φ s x * n₀ x) +
        ∑ i, ∫ x, vlasovPotDxt φ i s x * vlasovPotDx φ i s x := by
    intro s
    obtain ⟨K, hK, hz⟩ := hfK s
    rw [vlasov_phase_fubini (vlasovPotDt φ s) (hDt s) (f s) (hfc s) K hK hz]
    exact vlasov_poisson_green_density f φ n₀ hφ hn₀ hn₀c hPoisson s (vlasovPotDt φ s)
      (fun i => vlasovPotDxt φ i s) (hDt s)
      (fun i x => vlasov_lineDeriv_fderiv_apply φ hφ s (1, 0) (Pi.single i 1) x)
      (hDecayRateGrad s) (hDecayRateLap s) (hDecayRate s)
  -- `∫ (|v|²/2 + φ) f = K + ∫ φ f`.
  have hSKA : ∀ s, ∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z =
      vlasovPhaseKinetic f s + ∫ z, φ s z.1 * f s z := by
    intro s
    obtain ⟨K, hK, hz⟩ := hfK s
    have h1 : Integrable fun z : VlasovPhaseSpace d => (∑ i, z.2 i ^ 2 / 2) * f s z :=
      vps_integrable _ ((by fun_prop : Continuous fun z : VlasovPhaseSpace d =>
        ∑ i, z.2 i ^ 2 / 2).mul (hfc s)) K hK fun z hzK => by simp [hz z hzK]
    have h2 : Integrable fun z : VlasovPhaseSpace d => φ s z.1 * f s z :=
      vps_integrable _ (((hφx s).comp continuous_fst).mul (hfc s)) K hK
        fun z hzK => by simp [hz z hzK]
    simp only [vlasovPhaseKinetic, add_mul]
    exact integral_add h1 h2
  have hT : ∀ s, vlasovPhaseKinetic f s + vlasovFieldEnergy φ s =
      (∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) - (∫ x, φ s x * n₀ x) -
        (∫ x, ∑ i, vlasovPotDx φ i s x ^ 2) / 2 := by
    intro s
    simp only [vlasovFieldEnergy]
    linarith [hSKA s, hA s]
  have hTd : ∀ s, HasDerivAt (fun s => vlasovPhaseKinetic f s + vlasovFieldEnergy φ s) 0 s := by
    intro s
    have h := ((vlasov_poisson_weighted_energy_hasDerivAt f E φ hf hφ1 hEc hSupp hVlasov
      hField s).sub (vlasov_background_hasDerivAt φ n₀ hφ1 hn₀ hn₀c s)).sub
      ((vlasov_field_sq_hasDerivAt φ hφ hDecayGrad hDecayRateGrad hDominated s).div_const 2)
    rw [hR s] at h
    have h2 := h.congr_of_eventuallyEq (Eventually.of_forall fun r => hT r)
    refine h2.congr_deriv ?_
    ring
  exact vlasov_const_of_hasDerivAt_zero _ hTd t

/-! ## Momentum of the self-consistent system -/

/-- Mixed second spatial derivative `∂ᵢ∂ₖφ(t, x)`. -/
noncomputable def vlasovPotDxy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i k : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (0, Pi.single k 1)

/-- The self-force of a decaying electrostatic field vanishes coordinatewise:
`∫ ∂ᵢ∂ₖφ ∂ᵢφ = ½ ∫ ∂ₖ (∂ᵢφ)² = 0`. -/
private lemma vlasov_field_self_force_zero {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) (i k : Fin d)
    (hGrad : Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hHess : Integrable fun x => vlasovPotDxy φ i k t x * vlasovPotDx φ i t x) :
    ∫ x, vlasovPotDxy φ i k t x * vlasovPotDx φ i t x = 0 := by
  have hsymm : ∀ x, vlasovPotDxy φ i k t x = vlasovPotDxy φ k i t x := fun x =>
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (0, Pi.single i 1) (0, Pi.single k 1)
  have hline : ∀ x, HasLineDerivAt ℝ (vlasovPotDx φ i t) (vlasovPotDxy φ k i t x) x
      (Pi.single k 1) := fun x =>
    vlasov_lineDeriv_fderiv_apply φ hφ t (0, Pi.single i 1) (Pi.single k 1) x
  have hHess' : Integrable fun x => vlasovPotDxy φ k i t x * vlasovPotDx φ i t x :=
    hHess.congr (ae_of_all _ fun x => by simp only [hsymm x])
  have h := vlasov_green_coord (vlasovPotDx φ i t) (vlasovPotDxy φ k i t) (vlasovPotDx φ i t)
    (vlasovPotDxy φ k i t) k hline hline hHess'
    (hHess'.congr (ae_of_all _ fun x => mul_comm _ _)) hGrad
  have hc : ∫ x, vlasovPotDx φ i t x * vlasovPotDxy φ k i t x =
      ∫ x, vlasovPotDxy φ k i t x * vlasovPotDx φ i t x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  simp_rw [hsymm]
  linarith

/-- **Momentum balance for the self-consistent system.** Under the hypotheses of the energy
theorem and the decay of the products of first and second derivatives of `φ` listed below, the
field's self-force cancels, `∑ᵢ ∫ ∂ₖφ ∂ᵢ∂ᵢφ = 0`, and the `k`-th momentum of the particles
changes only through the force on the static background:
`d/dt ∫ vₖ f = ∫ Eₖ n₀ = -∫ ∂ₖφ n₀`. -/
theorem vlasov_poisson_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayMix : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDx φ i t x)
    (hDecayMixLap : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDxx φ i t x)
    (hDecayHess : ∀ t i k, Integrable fun x => vlasovPotDxy φ i k t x * vlasovPotDx φ i t x)
    (k : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (-∫ x, vlasovPotDx φ k t x * n₀ x) t := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hDφc : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ1.continuous_fderiv one_ne_zero
  have hDx : ∀ i s, Continuous fun x => vlasovPotDx φ i s x := by
    intro i s
    unfold vlasovPotDx
    exact (hDφc.comp (Continuous.prodMk_right s)).clm_apply continuous_const
  have hEc : ∀ t, Continuous (E t) := by
    intro t
    refine continuous_pi fun i => ?_
    have heq : (fun x => E t x i) = fun x => -vlasovPotDx φ i t x :=
      funext fun x => hField t x i
    rw [heq]
    exact (hDx i t).neg
  have hfc : Continuous (f t) := hf.continuous.comp (Continuous.prodMk_right t)
  obtain ⟨K, hK, hz⟩ := hSupp t
  have hzK : ∀ z ∉ K, f t z = 0 := hz t (Metric.mem_ball_self one_pos)
  refine (vlasov_momentum_balance f E k hf hEc hSupp hVlasov t).congr_deriv ?_
  have hEf : ∫ z, E t z.1 k * f t z = -∫ z, vlasovPotDx φ k t z.1 * f t z := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show E t z.1 k * f t z = -(vlasovPotDx φ k t z.1 * f t z)
    rw [hField, neg_mul]
  have hgreen := vlasov_poisson_green_density f φ n₀ hφ hn₀ hn₀c hPoisson t
    (fun x => vlasovPotDx φ k t x) (fun i x => vlasovPotDxy φ i k t x) (hDx k t)
    (fun i x => vlasov_lineDeriv_fderiv_apply φ hφ t (0, Pi.single k 1) (Pi.single i 1) x)
    (fun i => hDecayHess t i k) (fun i => hDecayMixLap t i k) (fun i => hDecayMix t i k)
  have hzero : ∑ i, ∫ x, vlasovPotDxy φ i k t x * vlasovPotDx φ i t x = 0 :=
    Finset.sum_eq_zero fun i _ =>
      vlasov_field_self_force_zero φ hφ t i k (hDecayGrad t i) (hDecayHess t i k)
  rw [hEf, vlasov_phase_fubini (fun x => vlasovPotDx φ k t x) (hDx k t) (f t) hfc K hK hzK]
  change -∫ x, vlasovPotDx φ k t x * vlasovPhaseDensity f t x = _
  rw [hgreen, hzero, add_zero]

/-- **Momentum conservation for the self-consistent system without background.** With
`n₀ = 0` and the decay hypotheses of `vlasov_poisson_momentum_balance`, every component of the
total momentum `∫ v f` is constant. -/
theorem vlasov_poisson_momentum_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayMix : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDx φ i t x)
    (hDecayMixLap : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDxx φ i t x)
    (hDecayHess : ∀ t i k, Integrable fun x => vlasovPotDxy φ i k t x * vlasovPotDx φ i t x)
    (k : Fin d) (t : ℝ) :
    ∫ z, z.2 k * f t z = ∫ z, z.2 k * f 0 z := by
  refine vlasov_const_of_hasDerivAt_zero (fun s => ∫ z, z.2 k * f s z) (fun s => ?_) t
  have h := vlasov_poisson_momentum_balance f E φ (fun _ => 0) hf hφ continuous_const
    HasCompactSupport.zero hSupp hVlasov hField (fun t x => by rw [sub_zero]; exact hPoisson t x)
    hDecayGrad hDecayMix hDecayMixLap hDecayHess k s
  simpa using h

/-! ## Periodic setting `𝕋ᵈ × ℝᵈ` -/

/-- Unit cell `[0,1]ᵈ` of the torus `𝕋ᵈ = ℝᵈ/ℤᵈ`. -/
def vlasovCell (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

private lemma vlasov_insertNth_affine {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i s y =
      Fin.insertNth (α := fun _ => ℝ) i 0 y + s • Pi.single i 1 := by
  funext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succAbove_ne]

private lemma vlasov_cell_deriv_zero {n : ℕ} (i : Fin (n + 1)) (k : (Fin (n + 1) → ℝ) → ℝ)
    (hk : ContDiff ℝ 1 k) (hper : ∀ x, k (x + Pi.single i 1) = k x) :
    ∫ x in vlasovCell (n + 1), fderiv ℝ k x (Pi.single i 1) = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i with he
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hset : vlasovCell (n + 1) = e ⁻¹' (Set.Icc 0 1 ×ˢ vlasovCell n) := by
    ext x
    simp only [vlasovCell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage,
      Set.mem_prod, he, MeasurableEquiv.piFinSuccAbove_apply]
    rw [Fin.forall_iff_succAbove i]
    rfl
  have hDc : Continuous (fderiv ℝ k) := hk.continuous_fderiv one_ne_zero
  set G : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    fderiv ℝ k (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2) (Pi.single i 1) with hG
  have hGc : Continuous G :=
    (hDc.comp (Continuous.finInsertNth i continuous_fst continuous_snd)).clm_apply
      continuous_const
  have hchange : ∫ x in vlasovCell (n + 1), fderiv ℝ k x (Pi.single i 1) =
      ∫ p in Set.Icc 0 1 ×ˢ vlasovCell n, G p ∂(volume.prod volume) := by
    rw [hset, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
    refine setIntegral_congr_fun (e.measurableSet_preimage.2
      (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc))) fun x _ => ?_
    simp [hG, he, MeasurableEquiv.piFinSuccAbove_apply]
  rw [hchange, ← Measure.prod_restrict]
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ vlasovCell n) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint : Integrable G ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (vlasovCell n))) := by
    rw [Measure.prod_restrict]
    exact hGc.continuousOn.integrableOn_compact hcompact
  rw [integral_prod_symm G hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  have hderiv : ∀ s, HasDerivAt (fun s => k (Fin.insertNth (α := fun _ => ℝ) i s y))
      (G (s, y)) s := by
    intro s
    have hline : HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i 0 y +
        s • (Pi.single i 1 : Fin (n + 1) → ℝ)) (Pi.single i 1) s := by
      simpa using ((hasDerivAt_id s).smul_const (Pi.single i 1 : Fin (n + 1) → ℝ)).const_add
        (Fin.insertNth (α := fun _ => ℝ) i 0 y)
    have h := ((hk.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hline
    simp only [← vlasov_insertNth_affine] at h
    exact h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hderiv s) ((hGc.comp (Continuous.prodMk_left y)).intervalIntegrable 0 1)
  show ∫ x in Set.Icc (0 : ℝ) 1, G (x, y) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hftc, vlasov_insertNth_affine i 1 y, one_smul, hper, sub_self]

private lemma vlasov_cell_deriv_zero' {d : ℕ} (i : Fin d) (k : (Fin d → ℝ) → ℝ)
    (hk : ContDiff ℝ 1 k) (hper : ∀ x, k (x + Pi.single i 1) = k x) :
    ∫ x in vlasovCell d, fderiv ℝ k x (Pi.single i 1) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  exact vlasov_cell_deriv_zero i k hk hper

/-- Phase-space measure of `𝕋ᵈ × ℝᵈ`: Lebesgue measure on the unit cell `[0,1]ᵈ` times
Lebesgue measure in velocity. -/
noncomputable abbrev vlasovTorusMeasure (d : ℕ) : Measure (VlasovPhaseSpace d) :=
  (volume.restrict (vlasovCell d)).prod volume

private lemma vlasov_torus_ae_cell {d : ℕ} :
    ∀ᵐ z ∂(vlasovTorusMeasure d), z.1 ∈ vlasovCell d := by
  have hm : MeasurableSet (vlasovCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h0 : vlasovTorusMeasure d ((vlasovCell d)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply hm.compl, Set.compl_inter_self,
      measure_empty, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h0
  exact ⟨hz, Set.mem_univ _⟩

private lemma vlasov_torus_integrable {d : ℕ} (g : VlasovPhaseSpace d → ℝ) (hg : Continuous g)
    (R : ℝ) (hR : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → g z = 0) :
    Integrable g (vlasovTorusMeasure d) := by
  set K : Set (VlasovPhaseSpace d) := vlasovCell d ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 R)
  have hOn : IntegrableOn g K (vlasovTorusMeasure d) := hg.continuousOn.integrableOn_compact hK
  refine (hOn.integrable_indicator hK.isClosed.measurableSet).congr ?_
  filter_upwards [vlasov_torus_ae_cell] with z hz
  by_cases hzK : z ∈ K
  · rw [Set.indicator_of_mem hzK]
  · rw [Set.indicator_of_notMem hzK, hR z]
    by_contra hle
    exact hzK ⟨hz, by simpa using not_lt.1 hle⟩

private lemma vlasov_hasDerivAt_integral_of_ae {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    (μ : Measure α) (F F' : ℝ → α → ℝ) (hF : ∀ s, Continuous (F s))
    (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s z, HasDerivAt (fun r => F r z) (F' s z) s)
    (K : Set α) (hK : IsCompact K) (hμK : μ K ≠ ⊤) (t : ℝ) (hFint : Integrable (F t) μ)
    (hF'K : ∀ᵐ z ∂μ, z ∉ K → ∀ s ∈ Metric.ball t 1, F' s z = 0) :
    Integrable (F' t) μ ∧ HasDerivAt (fun s => ∫ z, F s z ∂μ) (∫ z, F' t z ∂μ) t := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ Metric.closedBall t 1 ×ˢ K, ‖Function.uncurry F' p‖ ≤ C :=
    ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'.continuousOn
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hbint : Integrable (K.indicator fun _ => C) μ :=
    (integrableOn_const hμK).integrable_indicator hKm
  have hbound : ∀ᵐ z ∂μ, ∀ s ∈ Metric.ball t 1, ‖F' s z‖ ≤ K.indicator (fun _ => C) z := by
    filter_upwards [hF'K] with z hz s hs
    by_cases hzK : z ∈ K
    · rw [Set.indicator_of_mem hzK]
      exact hC (s, z) ⟨Metric.ball_subset_closedBall hs, hzK⟩
    · rw [Set.indicator_of_notMem hzK, hz hzK s hs, norm_zero]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := t) (bound := K.indicator fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hFint
    (hF'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    hbound hbint (ae_of_all _ fun z s _ => hd s z)

/-- **Phase-space transport identity on `𝕋ᵈ × ℝᵈ`.** For a `C¹` density `Q(t, x, v)` that is
`1`-periodic in each position coordinate and vanishes for large velocities (locally uniformly
in time), and a continuous force field `E`, the time derivative of `∫_{[0,1]ᵈ×ℝᵈ} Q` equals the
integral of the derivative of `Q` along `(1, v, E(t, x))`. The position transport integrates to
zero over a period cell by periodicity, the velocity transport by integration by parts. -/
theorem vlasov_torus_integral_hasDerivAt {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, Q t (x + Pi.single i 1, v) = Q t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → Q t (x, v) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))
        ∂(vlasovTorusMeasure d)) t := by
  obtain ⟨R, hR⟩ := hVel t
  set D := fderiv ℝ (Function.uncurry Q) with hDdef
  have hDc : Continuous D := hQ.continuous_fderiv one_ne_zero
  have hdiff : ∀ p, HasFDerivAt (Function.uncurry Q) (D p) p := fun p =>
    ((hQ.differentiable one_ne_zero) p).hasFDerivAt
  have hQc : ∀ s, Continuous (Q s) := fun s =>
    hQ.continuous.comp (Continuous.prodMk_right s)
  have htime : ∀ s z, HasDerivAt (fun r => Q r z) (D (s, z) (1, 0)) s := by
    intro s z
    have hpath : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : VlasovPhaseSpace d)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (hdiff (s, z)).comp_hasDerivAt s hpath
  have hRt : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → Q t z = 0 := fun z hz =>
    hR t (Metric.mem_ball_self one_pos) z.1 z.2 hz
  -- Derivatives vanish at large velocity.
  have hopen : IsOpen {z : VlasovPhaseSpace d | R < ‖z.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have hspace : ∀ z, HasFDerivAt (Q t)
      ((D (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (VlasovPhaseSpace d))) z := fun z =>
    (hdiff (t, z)).comp z (hasFDerivAt_prodMk_right t z)
  have hspace0 : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → ∀ w, D (t, z) (0, w) = 0 := by
    intro z hz w
    have hloc : Q t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hz] with y hy using hRt y hy
    have h0 := (hspace z).unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hloc)
    have := congrArg (fun L : VlasovPhaseSpace d →L[ℝ] ℝ => L w) h0
    simpa using this
  have hzero : ∀ s ∈ Metric.ball t 1, ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ →
      D (s, z) (1, 0) = 0 := by
    intro s hs z hz
    have hloc : (fun r => Q r z) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with r hr using hR r hr z.1 z.2 hz
    exact (htime s z).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hloc)
  -- Time derivative under the integral.
  set K : Set (VlasovPhaseSpace d) := vlasovCell d ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 R)
  have hderiv := vlasov_hasDerivAt_integral_of_ae (vlasovTorusMeasure d) Q
    (fun s z => D (s, z) (1, 0)) hQc (hDc.clm_apply continuous_const) htime K hK
    hK.measure_lt_top.ne t (vlasov_torus_integrable _ (hQc t) R hRt) (by
      filter_upwards [vlasov_torus_ae_cell] with z hz hzK s hs
      refine hzero s hs z ?_
      by_contra hle
      exact hzK ⟨hz, by simpa using not_lt.1 hle⟩)
  -- Transport term.
  have hcontw : ∀ w : VlasovPhaseSpace d, Continuous fun z => D (t, z) (0, w) := fun w =>
    (hDc.comp (Continuous.prodMk_right t)).clm_apply continuous_const
  have hX : ∀ z : VlasovPhaseSpace d, D (t, z) (0, (z.2, E t z.1)) =
      ∑ i, (D (t, z) (0, (Pi.single i 1, 0)) * z.2 i +
        D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i) := by
    intro z
    have hvec : ((0 : ℝ), (z.2, E t z.1)) = ∑ i : Fin d,
        (z.2 i • ((0 : ℝ), ((Pi.single i 1 : Fin d → ℝ), (0 : Fin d → ℝ))) +
          E t z.1 i • ((0 : ℝ), ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)))) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (E t z.1 i)]
  have hint1 : ∀ i, Integrable (fun z : VlasovPhaseSpace d =>
      D (t, z) (0, (Pi.single i 1, 0)) * z.2 i) (vlasovTorusMeasure d) := fun i =>
    vlasov_torus_integrable _ ((hcontw _).mul ((continuous_apply i).comp continuous_snd)) R
      fun z hz => by simp [hspace0 z hz]
  have hint2 : ∀ i, Integrable (fun z : VlasovPhaseSpace d =>
      D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i) (vlasovTorusMeasure d) := fun i =>
    vlasov_torus_integrable _ ((hcontw _).mul ((continuous_apply i).comp
      ((hE t).comp continuous_fst))) R fun z hz => by simp [hspace0 z hz]
  -- Position transport: periodicity over the unit cell.
  have hterm1 : ∀ i, ∫ z, D (t, z) (0, (Pi.single i 1, 0)) * z.2 i
      ∂(vlasovTorusMeasure d) = 0 := by
    intro i
    rw [integral_prod_symm _ (hint1 i)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    have hk : ContDiff ℝ 1 fun x : Fin d → ℝ => Q t (x, v) :=
      hQ.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
    have hfd : ∀ x : Fin d → ℝ, fderiv ℝ (fun x : Fin d → ℝ => Q t (x, v)) x (Pi.single i 1) =
        D (t, (x, v)) (0, (Pi.single i 1, 0)) := by
      intro x
      have hin : HasFDerivAt (fun x : Fin d → ℝ => (t, (x, v)))
          ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod 0)) x :=
        (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
      have h := HasFDerivAt.comp (g := Function.uncurry Q)
        (f := fun x : Fin d → ℝ => (t, (x, v))) x (hdiff (t, (x, v))) hin
      rw [show (fun x : Fin d → ℝ => Q t (x, v)) =
        Function.uncurry Q ∘ (fun x : Fin d → ℝ => (t, (x, v))) from rfl, h.fderiv]
      simp
    show ∫ x in vlasovCell d, D (t, (x, v)) (0, (Pi.single i 1, 0)) * v i = 0
    rw [integral_mul_const]
    simp_rw [← hfd]
    rw [vlasov_cell_deriv_zero' i _ hk (fun x => hPer t x v i), zero_mul]
  -- Velocity transport: integration by parts in `v` at fixed position.
  have hterm2 : ∀ i, ∫ z, D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i
      ∂(vlasovTorusMeasure d) = 0 := by
    intro i
    rw [integral_prod _ (hint2 i)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    show ∫ v, D (t, (x, v)) (0, (0, Pi.single i 1)) * E t x i = 0
    rw [integral_mul_const]
    have := isAddHaarMeasure_volume_pi (Fin d)
    have hline : ∀ v : Fin d → ℝ, HasLineDerivAt ℝ (fun v => Q t (x, v))
        (D (t, (x, v)) (0, (0, Pi.single i 1))) v (Pi.single i 1) := by
      intro v
      have hin : HasFDerivAt (fun v : Fin d → ℝ => (t, (x, v)))
          ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) v :=
        (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
      have h := HasFDerivAt.comp (g := Function.uncurry Q)
        (f := fun v : Fin d → ℝ => (t, (x, v))) v (hdiff (t, (x, v))) hin
      have hl := h.hasLineDerivAt (Pi.single i 1)
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply] at hl
      exact hl
    have hcv : Continuous fun v : Fin d → ℝ => D (t, (x, v)) (0, (0, Pi.single i 1)) :=
      (hcontw _).comp (Continuous.prodMk_right x)
    have hvK : ∀ v : Fin d → ℝ, v ∉ Metric.closedBall 0 R →
        D (t, (x, v)) (0, (0, Pi.single i 1)) = 0 := fun v hv =>
      hspace0 (x, v) (by simpa using hv) _
    have hfK : ∀ v : Fin d → ℝ, v ∉ Metric.closedBall 0 R → Q t (x, v) = 0 := fun v hv =>
      hRt (x, v) (by simpa using hv)
    have hI1 : Integrable (fun v : Fin d → ℝ => D (t, (x, v)) (0, (0, Pi.single i 1))) :=
      hcv.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall 0 R) hvK)
    have hI2 : Integrable (fun v : Fin d → ℝ => Q t (x, v)) :=
      ((hQc t).comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall 0 R) hfK)
    have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun v => Q t (x, v))
      (f' := fun v => D (t, (x, v)) (0, (0, Pi.single i 1))) (g := fun _ => (1 : ℝ))
      (g' := fun _ => (0 : ℝ)) (v := Pi.single i 1)
      (by simpa using hI1) (by simp) (by simpa using hI2)
      (fun v _ => hline v) (fun v _ => hasDerivAt_const _ _)
    simp only [ContinuousLinearMap.mul_apply', mul_zero, integral_zero, mul_one] at key
    rw [show (∫ v, D (t, (x, v)) (0, (0, Pi.single i 1))) = 0 by linarith, zero_mul]
  have htrans : ∫ z, D (t, z) (0, (z.2, E t z.1)) ∂(vlasovTorusMeasure d) = 0 := by
    simp_rw [hX]
    rw [integral_finsetSum (μ := vlasovTorusMeasure d) Finset.univ
      (f := fun i (z : VlasovPhaseSpace d) =>
        D (t, z) (0, (Pi.single i 1, 0)) * z.2 i + D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i)
      fun i _ => (hint1 i).add (hint2 i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (hint1 i) (hint2 i), hterm1, hterm2, add_zero]
  have htransint : Integrable (fun z => D (t, z) (0, (z.2, E t z.1))) (vlasovTorusMeasure d) := by
    simp_rw [hX]
    exact integrable_finsetSum' (μ := vlasovTorusMeasure d) Finset.univ
      (f := fun i (z : VlasovPhaseSpace d) =>
        D (t, z) (0, (Pi.single i 1, 0)) * z.2 i + D (t, z) (0, (0, Pi.single i 1)) * E t z.1 i)
      (fun i _ => (hint1 i).add (hint2 i)) |>.congr (ae_of_all _ fun z => by simp)
  have hsplit : ∀ z : VlasovPhaseSpace d, D (t, z) (1, (z.2, E t z.1)) =
      D (t, z) (1, 0) + D (t, z) (0, (z.2, E t z.1)) := by
    intro z
    rw [← map_add]
    simp
  have heq : (∫ z, D (t, z) (1, (z.2, E t z.1)) ∂(vlasovTorusMeasure d)) =
      ∫ z, D (t, z) (1, 0) ∂(vlasovTorusMeasure d) := by
    simp_rw [hsplit]
    rw [integral_add hderiv.1 htransint, htrans, add_zero]
  rw [heq]
  exact hderiv.2

private lemma vlasov_torus_const {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F 0 t) (t : ℝ) :
    F t = F 0 :=
  is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0

/-- **Mass conservation on `𝕋ᵈ × ℝᵈ`.** A `C¹` solution of the Vlasov equation that is
periodic in position and vanishes at large velocity keeps its mass `∫_{[0,1]ᵈ×ℝᵈ} f`. -/
theorem vlasov_torus_mass_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, f t z ∂(vlasovTorusMeasure d) = ∫ z, f 0 z ∂(vlasovTorusMeasure d) := by
  refine vlasov_torus_const (F := fun s => ∫ z, f s z ∂(vlasovTorusMeasure d)) (fun s => ?_) t
  simpa [hVlasov s] using vlasov_torus_integral_hasDerivAt f E hf hE hPer hVel s

/-- **Casimir conservation on `𝕋ᵈ × ℝᵈ`.** For every `C¹` function `G` with `G 0 = 0`, the
Casimir `∫_{[0,1]ᵈ×ℝᵈ} G(f)` of a position-periodic Vlasov solution vanishing at large
velocity is constant. -/
theorem vlasov_torus_casimir_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, G (f t z) ∂(vlasovTorusMeasure d) = ∫ z, G (f 0 z) ∂(vlasovTorusMeasure d) := by
  have hQ : ContDiff ℝ 1 (Function.uncurry fun s z => G (f s z)) := hG.comp hf
  have hVelQ : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ →
      G (f t (x, v)) = 0 := by
    intro t₀
    obtain ⟨R, hR⟩ := hVel t₀
    exact ⟨R, fun t ht x v hv => by rw [hR t ht x v hv, hG0]⟩
  refine vlasov_torus_const (F := fun s => ∫ z, G (f s z) ∂(vlasovTorusMeasure d))
    (fun s => ?_) t
  have h := vlasov_torus_integral_hasDerivAt (fun s z => G (f s z)) E hQ hE
    (fun t x v i => by simp only [hPer]) hVelQ s
  refine h.congr_deriv ?_
  have hpt : ∀ z : VlasovPhaseSpace d,
      fderiv ℝ (Function.uncurry fun s z => G (f s z)) (s, z) (1, (z.2, E s z.1)) = 0 := by
    intro z
    have hF := ((hf.differentiable one_ne_zero) (s, z)).hasFDerivAt
    have hGd := ((hG.differentiable one_ne_zero) (f s z)).hasDerivAt
    have hcomp := hGd.comp_hasFDerivAt (s, z) hF
    have hfun : (Function.uncurry fun s z => G (f s z)) = G ∘ Function.uncurry f := rfl
    rw [hfun, hcomp.fderiv]
    simp [hVlasov s z]
  simp [hpt]

/-- **Weighted moments on `𝕋ᵈ × ℝᵈ`.** For a `C¹` weight `w(x, v)` periodic in position,
`d/dt ∫_{[0,1]ᵈ×ℝᵈ} w f = ∫ (∇ₓw · v + ∇ᵥw · E) f`. -/
theorem vlasov_torus_weighted_moment_hasDerivAt {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hw : ContDiff ℝ 1 w) (hwPer : ∀ x v i, w (x + Pi.single i 1, v) = w (x, v))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z ∂(vlasovTorusMeasure d)) t := by
  have hQ : ContDiff ℝ 1 (Function.uncurry fun s z => w z * f s z) :=
    (hw.comp contDiff_snd).mul hf
  have hVelQ : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ →
      w (x, v) * f t (x, v) = 0 := by
    intro t₀
    obtain ⟨R, hR⟩ := hVel t₀
    exact ⟨R, fun t ht x v hv => by rw [hR t ht x v hv, mul_zero]⟩
  have h := vlasov_torus_integral_hasDerivAt (fun s z => w z * f s z) E hQ hE
    (fun t x v i => by simp only [hPer, hwPer]) hVelQ t
  refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hF := ((hf.differentiable one_ne_zero) (t, z)).hasFDerivAt
  have hW := ((hw.differentiable one_ne_zero) z).hasFDerivAt.comp (t, z)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := VlasovPhaseSpace d) (p := (t, z)))
  have hprod := hW.mul hF
  have hfun : (Function.uncurry fun s z => w z * f s z) =
      (w ∘ Prod.snd) * Function.uncurry f := rfl
  show fderiv ℝ (Function.uncurry fun s z => w z * f s z) (t, z) (1, (z.2, E t z.1)) = _
  rw [hfun, hprod.fderiv]
  simp [hVlasov t z, mul_comm]

/-- **Momentum balance on `𝕋ᵈ × ℝᵈ`.** `d/dt ∫ vₖ f = ∫ Eₖ(x) f` over the period cell. -/
theorem vlasov_torus_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (∫ z, E t z.1 k * f t z ∂(vlasovTorusMeasure d)) t := by
  have hw : ContDiff ℝ 1 fun z : VlasovPhaseSpace d => z.2 k := by
    fun_prop
  refine (vlasov_torus_weighted_moment_hasDerivAt f E _ hf hE hw (fun _ _ _ => rfl) hPer hVel
    hVlasov t).congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hd : HasFDerivAt (fun z : VlasovPhaseSpace d => z.2 k)
      ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) k z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ))
  simp only [hd.fderiv]
  simp

/-- **Kinetic-energy balance on `𝕋ᵈ × ℝᵈ`.** `d/dt ∫ ½|v|² f = ∫ (v · E) f` over the period
cell. -/
theorem vlasov_torus_kinetic_energy_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z ∂(vlasovTorusMeasure d))
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z ∂(vlasovTorusMeasure d)) t := by
  have hw : ContDiff ℝ 1 fun z : VlasovPhaseSpace d => ∑ i, z.2 i ^ 2 / 2 := by
    fun_prop
  refine (vlasov_torus_weighted_moment_hasDerivAt f E _ hf hE hw (fun _ _ _ => rfl) hPer hVel
    hVlasov t).congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hd := vlasov_kinetic_weight_hasFDerivAt z
  simp only [hd.fderiv]
  simp

/-! ## Self-consistent Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ` -/

/-- Kinetic energy `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f` over the period cell. -/
noncomputable def vlasovTorusKinetic {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (∑ i, z.2 i ^ 2 / 2) * f t z ∂(vlasovTorusMeasure d)

/-- Electrostatic field energy `½ ∫_{[0,1]ᵈ} |∇φ|²` over the period cell. -/
noncomputable def vlasovTorusFieldEnergy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∫ x in vlasovCell d, ∑ i, vlasovPotDx φ i t x ^ 2) / 2

private lemma vlasov_cell_compact (d : ℕ) : IsCompact (vlasovCell d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma vlasov_cell_integrable {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (vlasovCell d) :=
  hg.continuousOn.integrableOn_compact (vlasov_cell_compact d)

private lemma vlasov_fderiv_apply_eq {d : ℕ} {a : (Fin d → ℝ) → ℝ} (ha : ContDiff ℝ 1 a)
    {a' : ℝ} {x e : Fin d → ℝ} (h : HasLineDerivAt ℝ a a' x e) : fderiv ℝ a x e = a' :=
  ((ha.differentiable one_ne_zero x).lineDeriv_eq_fderiv).symm.trans h.lineDeriv

/-- Green's identity on the period cell: for `C¹` functions periodic in direction `i`,
`∫_{[0,1]ᵈ} a ∂ᵢb = -∫_{[0,1]ᵈ} ∂ᵢa b`. -/
private lemma vlasov_cell_green {d : ℕ} (a b a' b' : (Fin d → ℝ) → ℝ) (i : Fin d)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (ha' : ∀ x, HasLineDerivAt ℝ a (a' x) x (Pi.single i 1))
    (hb' : ∀ x, HasLineDerivAt ℝ b (b' x) x (Pi.single i 1))
    (hpa : ∀ x, a (x + Pi.single i 1) = a x) (hpb : ∀ x, b (x + Pi.single i 1) = b x) :
    ∫ x in vlasovCell d, a x * b' x = -∫ x in vlasovCell d, a' x * b x := by
  have hda : ∀ x, fderiv ℝ a x (Pi.single i 1) = a' x := fun x =>
    vlasov_fderiv_apply_eq ha (ha' x)
  have hdb : ∀ x, fderiv ℝ b x (Pi.single i 1) = b' x := fun x =>
    vlasov_fderiv_apply_eq hb (hb' x)
  have hca' : Continuous a' := by
    have h : a' = fun x => fderiv ℝ a x (Pi.single i 1) := funext fun x => (hda x).symm
    rw [h]
    exact (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcb' : Continuous b' := by
    have h : b' = fun x => fderiv ℝ b x (Pi.single i 1) := funext fun x => (hdb x).symm
    rw [h]
    exact (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h0 := vlasov_cell_deriv_zero' i (fun x => a x * b x) (ha.mul hb)
    (fun x => by simp only [hpa, hpb])
  have hpt : ∀ x, fderiv ℝ (fun x => a x * b x) x (Pi.single i 1) =
      a x * b' x + a' x * b x := by
    intro x
    rw [fderiv_fun_mul (ha.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hda, hdb]
    ring
  simp_rw [hpt] at h0
  rw [integral_add (f := fun x => a x * b' x) (g := fun x => a' x * b x)
    (vlasov_cell_integrable (ha.continuous.mul hcb'))
    (vlasov_cell_integrable (hca'.mul hb.continuous))] at h0
  linarith

/-- Differentiation under the integral sign over the period cell. -/
private lemma vlasov_cell_hasDerivAt {d : ℕ} (F F' : ℝ → (Fin d → ℝ) → ℝ)
    (hF : ∀ s, Continuous (F s)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s x, HasDerivAt (fun r => F r x) (F' s x) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in vlasovCell d, F s x) (∫ x in vlasovCell d, F' t x) t := by
  have hm : MeasurableSet (vlasovCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  exact (vlasov_hasDerivAt_integral_of_ae (volume.restrict (vlasovCell d)) F F' hF hF' hd
    (vlasovCell d) (vlasov_cell_compact d)
    (by rw [Measure.restrict_apply hm, Set.inter_self]
        exact (vlasov_cell_compact d).measure_lt_top.ne)
    t (vlasov_cell_integrable (hF t))
    (by filter_upwards [ae_restrict_mem hm] with x hx hxK; exact absurd hx hxK)).2

/-- Fubini over `𝕋ᵈ × ℝᵈ`: `∫ g(x) F = ∫_{[0,1]ᵈ} g(x) ∫ F(x, v) dv dx`. -/
private lemma vlasov_torus_fubini {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (F : VlasovPhaseSpace d → ℝ) (hF : Continuous F) (R : ℝ)
    (hR : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → F z = 0) :
    ∫ z, g z.1 * F z ∂(vlasovTorusMeasure d) = ∫ x in vlasovCell d, g x * ∫ v, F (x, v) := by
  have hint := vlasov_torus_integrable (fun z => g z.1 * F z) ((hg.comp continuous_fst).mul hF) R
    (fun z hz => by simp [hR z hz])
  rw [integral_prod _ hint]
  simp only [integral_const_mul]

/-- A function invariant under a translation has a translation-invariant derivative. -/
private lemma vlasov_fderiv_translate {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : ℝ × (Fin d → ℝ) → G) (e : Fin d → ℝ)
    (hF : ∀ p, F (p + (0, e)) = F p) (p : ℝ × (Fin d → ℝ)) :
    fderiv ℝ F (p + (0, e)) = fderiv ℝ F p := by
  have h : (fun q => F (q + (0, e))) = F := funext hF
  rw [← fderiv_comp_add_right, h]

private lemma vlasov_pair_add {d : ℕ} (t : ℝ) (x e : Fin d → ℝ) :
    ((t, x + e) : ℝ × (Fin d → ℝ)) = (t, x) + (0, e) := by
  ext <;> simp

/-- Periodicity of the first and second derivatives of a periodic potential. -/
private lemma vlasov_pot_derivs_periodic {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x) (i : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    fderiv ℝ (Function.uncurry φ) (t, x + Pi.single i 1) =
        fderiv ℝ (Function.uncurry φ) (t, x) ∧
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x + Pi.single i 1) =
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) := by
  have h0 : ∀ p : ℝ × (Fin d → ℝ),
      Function.uncurry φ (p + (0, Pi.single i 1)) = Function.uncurry φ p := by
    intro p
    show φ (p.1 + 0) (p.2 + Pi.single i 1) = φ p.1 p.2
    rw [add_zero, hφPer]
  have h1 := vlasov_fderiv_translate _ _ h0
  rw [vlasov_pair_add]
  exact ⟨h1 _, vlasov_fderiv_translate _ _ h1 _⟩

private lemma vlasov_pot_coeff_contDiff {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) (w : ℝ × (Fin d → ℝ)) :
    ContDiff ℝ 1 fun x => fderiv ℝ (Function.uncurry φ) (t, x) w :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

/-- Poisson's equation and Green's identity on the period cell:
`∫ g ρ = ∫ g n₀ + ∑ᵢ ∫ ∂ᵢg ∂ᵢφ` for a periodic `C¹` weight `g`. -/
private lemma vlasov_torus_green_density {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hn₀ : Continuous n₀)
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (s : ℝ) (g : (Fin d → ℝ) → ℝ) (g' : Fin d → (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ 1 g)
    (hg' : ∀ i x, HasLineDerivAt ℝ g (g' i x) x (Pi.single i 1))
    (hgPer : ∀ i x, g (x + Pi.single i 1) = g x) :
    ∫ x in vlasovCell d, g x * vlasovPhaseDensity f s x =
      (∫ x in vlasovCell d, g x * n₀ x) +
        ∑ i, ∫ x in vlasovCell d, g' i x * vlasovPotDx φ i s x := by
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hxx : ∀ i, Continuous fun x => vlasovPotDxx φ i s x := fun i =>
    ((hD2c.comp (Continuous.prodMk_right s)).clm_apply continuous_const).clm_apply
      continuous_const
  have hρ : ∀ x, g x * vlasovPhaseDensity f s x =
      g x * n₀ x - ∑ i, g x * vlasovPotDxx φ i s x := by
    intro x
    rw [← Finset.mul_sum]
    linear_combination (-g x) * hPoisson s x
  have h2 : ∀ i, IntegrableOn (fun x => g x * vlasovPotDxx φ i s x) (vlasovCell d) := fun i =>
    vlasov_cell_integrable (hg.continuous.mul (hxx i))
  have hsum : IntegrableOn (fun x => ∑ i, g x * vlasovPotDxx φ i s x) (vlasovCell d) :=
    integrable_finsetSum' (μ := volume.restrict (vlasovCell d)) Finset.univ
      (f := fun i x => g x * vlasovPotDxx φ i s x) (fun i _ => h2 i)
      |>.congr (ae_of_all _ fun x => by simp)
  simp_rw [hρ]
  rw [integral_sub (f := fun x => g x * n₀ x) (g := fun x => ∑ i, g x * vlasovPotDxx φ i s x)
      (vlasov_cell_integrable (hg.continuous.mul hn₀)) hsum,
    integral_finsetSum (μ := volume.restrict (vlasovCell d)) Finset.univ
      (f := fun i x => g x * vlasovPotDxx φ i s x) (fun i _ => h2 i),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vlasov_cell_green g (vlasovPotDx φ i s) (g' i) (vlasovPotDxx φ i s) i hg
    (vlasov_pot_coeff_contDiff φ hφ s _) (hg' i)
    (fun x => vlasov_lineDeriv_fderiv_apply φ hφ s (0, Pi.single i 1) (Pi.single i 1) x)
    (hgPer i) (fun x => by simp only [vlasovPotDx, (vlasov_pot_derivs_periodic φ hφPer i s x).1]),
    neg_neg]

/-- **Energy conservation for the Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ`.**
Let `f` be a `C¹` solution of `∂ₜf + v·∇ₓf + E·∇ᵥf = 0`, `1`-periodic in every position
coordinate and vanishing at large velocity (locally uniformly in time), let `E = -∇ₓφ` for a
`C²` potential `φ` that is `1`-periodic in position, and let `φ` solve Poisson's equation
`-Δφ = ρ - n₀` with `ρ = ∫ f dv` and a continuous static background `n₀` (the uniform
neutralising background `n₀ = n̄` is the case of a constant). Then the total energy over the
period cell, `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f + ½ ∫_{[0,1]ᵈ} |∇φ|²`, is constant. No decay hypotheses
are needed: the integrations by parts are over a period. -/
theorem vlasov_torus_poisson_energy_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (t : ℝ) :
    vlasovTorusKinetic f t + vlasovTorusFieldEnergy φ t =
      vlasovTorusKinetic f 0 + vlasovTorusFieldEnergy φ 0 := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hDφc : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ1.continuous_fderiv one_ne_zero
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hEc : ∀ t, Continuous (E t) := by
    intro t
    refine continuous_pi fun i => ?_
    have heq : (fun x => E t x i) = fun x => -vlasovPotDx φ i t x :=
      funext fun x => hField t x i
    rw [heq]
    exact ((hDφc.comp (Continuous.prodMk_right t)).clm_apply continuous_const).neg
  have hfc : ∀ s, Continuous (f s) := fun s => hf.continuous.comp (Continuous.prodMk_right s)
  have hφs : ∀ s, ContDiff ℝ 1 (φ s) := fun s =>
    hφ1.comp (contDiff_const.prodMk contDiff_id)
  have hcDxr : ∀ r, Continuous fun x => ∑ i, vlasovPotDx φ i r x ^ 2 := by
    intro r
    have h : ∀ i, Continuous fun x => vlasovPotDx φ i r x := fun i =>
      (vlasov_pot_coeff_contDiff φ hφ r _).continuous
    fun_prop
  have hcDxt : Continuous fun p : ℝ × (Fin d → ℝ) =>
      2 * ∑ i, vlasovPotDx φ i p.1 p.2 * vlasovPotDxt φ i p.1 p.2 := by
    have h : ∀ i, Continuous fun p : ℝ × (Fin d → ℝ) => vlasovPotDx φ i p.1 p.2 := fun i =>
      hDφc.clm_apply continuous_const
    have h' : ∀ i, Continuous fun p : ℝ × (Fin d → ℝ) => vlasovPotDxt φ i p.1 p.2 := fun i =>
      (hD2c.clm_apply continuous_const).clm_apply continuous_const
    fun_prop
  have hDtc : Continuous fun p : ℝ × (Fin d → ℝ) => vlasovPotDt φ p.1 p.2 :=
    hDφc.clm_apply continuous_const
  -- `∫ φ f = ∫ φ n₀ + 2W`.
  have hA : ∀ s, ∫ z, φ s z.1 * f s z ∂(vlasovTorusMeasure d) =
      (∫ x in vlasovCell d, φ s x * n₀ x) +
        ∫ x in vlasovCell d, ∑ i, vlasovPotDx φ i s x ^ 2 := by
    intro s
    obtain ⟨R, hR⟩ := hVel s
    rw [vlasov_torus_fubini (φ s) (hφs s).continuous (f s) (hfc s) R
      (fun z hz => hR s (Metric.mem_ball_self one_pos) z.1 z.2 hz)]
    change ∫ x in vlasovCell d, φ s x * vlasovPhaseDensity f s x = _
    rw [vlasov_torus_green_density f φ n₀ hφ hn₀ hφPer hPoisson s (φ s)
        (fun i => vlasovPotDx φ i s) (hφs s)
        (fun i x => vlasov_lineDeriv_pot φ hφ1 s (Pi.single i 1) x)
        (fun i x => hφPer s x i)]
    simp only [sq]
    exact congrArg (fun y => (∫ x in vlasovCell d, φ s x * n₀ x) + y)
      (integral_finsetSum (μ := volume.restrict (vlasovCell d)) Finset.univ
        (f := fun i x => vlasovPotDx φ i s x * vlasovPotDx φ i s x)
        (fun i _ => vlasov_cell_integrable
          ((vlasov_pot_coeff_contDiff φ hφ s _).continuous.mul
            (vlasov_pot_coeff_contDiff φ hφ s _).continuous))).symm
  -- `∫ ∂ₜφ f = ∫ ∂ₜφ n₀ + ∑ ∫ ∂ᵢ∂ₜφ ∂ᵢφ`.
  have hR : ∀ s, ∫ z, vlasovPotDt φ s z.1 * f s z ∂(vlasovTorusMeasure d) =
      (∫ x in vlasovCell d, vlasovPotDt φ s x * n₀ x) +
        ∑ i, ∫ x in vlasovCell d, vlasovPotDxt φ i s x * vlasovPotDx φ i s x := by
    intro s
    obtain ⟨R, hRv⟩ := hVel s
    rw [vlasov_torus_fubini (vlasovPotDt φ s) (vlasov_pot_coeff_contDiff φ hφ s _).continuous
      (f s) (hfc s) R (fun z hz => hRv s (Metric.mem_ball_self one_pos) z.1 z.2 hz)]
    exact vlasov_torus_green_density f φ n₀ hφ hn₀ hφPer hPoisson s (vlasovPotDt φ s)
      (fun i => vlasovPotDxt φ i s) (vlasov_pot_coeff_contDiff φ hφ s _)
      (fun i x => vlasov_lineDeriv_fderiv_apply φ hφ s (1, 0) (Pi.single i 1) x)
      (fun i x => by simp only [vlasovPotDt, (vlasov_pot_derivs_periodic φ hφPer i s x).1])
  -- `∫ (|v|²/2 + φ) f = K + ∫ φ f`.
  have hSKA : ∀ s, ∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z ∂(vlasovTorusMeasure d) =
      vlasovTorusKinetic f s + ∫ z, φ s z.1 * f s z ∂(vlasovTorusMeasure d) := by
    intro s
    obtain ⟨R, hRv⟩ := hVel s
    have hz : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → f s z = 0 := fun z hz =>
      hRv s (Metric.mem_ball_self one_pos) z.1 z.2 hz
    have h1 := vlasov_torus_integrable (fun z : VlasovPhaseSpace d => (∑ i, z.2 i ^ 2 / 2) * f s z)
      ((by fun_prop : Continuous fun z : VlasovPhaseSpace d =>
        ∑ i, z.2 i ^ 2 / 2).mul (hfc s)) R fun z hzR => by simp [hz z hzR]
    have h2 := vlasov_torus_integrable (fun z : VlasovPhaseSpace d => φ s z.1 * f s z)
      (((hφs s).continuous.comp continuous_fst).mul (hfc s)) R fun z hzR => by simp [hz z hzR]
    simp only [vlasovTorusKinetic, add_mul]
    exact integral_add h1 h2
  have hT : ∀ s, vlasovTorusKinetic f s + vlasovTorusFieldEnergy φ s =
      (∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z ∂(vlasovTorusMeasure d)) -
        (∫ x in vlasovCell d, φ s x * n₀ x) -
          (∫ x in vlasovCell d, ∑ i, vlasovPotDx φ i s x ^ 2) / 2 := by
    intro s
    simp only [vlasovTorusFieldEnergy]
    linarith [hSKA s, hA s]
  -- Derivative of the weighted phase-space integral.
  have hW : ∀ s, HasDerivAt
      (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z ∂(vlasovTorusMeasure d))
      (∫ z, vlasovPotDt φ s z.1 * f s z ∂(vlasovTorusMeasure d)) s := by
    intro s
    have hQ : ContDiff ℝ 1 (Function.uncurry fun s z =>
        (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) := (vlasov_energy_weight_contDiff φ hφ1).mul hf
    have hVelQ : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ →
        (∑ i, v i ^ 2 / 2 + φ t x) * f t (x, v) = 0 := by
      intro t₀
      obtain ⟨R, hRv⟩ := hVel t₀
      exact ⟨R, fun t ht x v hv => by rw [hRv t ht x v hv, mul_zero]⟩
    exact (vlasov_torus_integral_hasDerivAt
      (fun s z => (∑ i, z.2 i ^ 2 / 2 + φ s z.1) * f s z) E hQ hEc
      (fun t x v i => by simp only [hPer, hφPer]) hVelQ s).congr_deriv
      (integral_congr_ae (ae_of_all _ fun z =>
        vlasov_weighted_energy_pointwise f E φ hf hφ1 hVlasov hField s z))
  -- Derivative of the background term.
  have hB : ∀ s, HasDerivAt (fun r => ∫ x in vlasovCell d, φ r x * n₀ x)
      (∫ x in vlasovCell d, vlasovPotDt φ s x * n₀ x) s := by
    intro s
    refine vlasov_cell_hasDerivAt (fun r x => φ r x * n₀ x)
      (fun r x => vlasovPotDt φ r x * n₀ x) (fun r => (hφs r).continuous.mul hn₀)
      (hDtc.mul (hn₀.comp continuous_snd)) (fun r x => ?_) s
    have hpath : HasDerivAt (fun q : ℝ => (q, x)) ((1 : ℝ), (0 : Fin d → ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    exact (((hφ1.differentiable one_ne_zero) (r, x)).hasFDerivAt.comp_hasDerivAt r
      hpath).mul_const (n₀ x)
  -- Derivative of the field energy.
  have hFd : ∀ s, HasDerivAt (fun r => ∫ x in vlasovCell d, ∑ i, vlasovPotDx φ i r x ^ 2)
      (2 * ∑ i, ∫ x in vlasovCell d, vlasovPotDxt φ i s x * vlasovPotDx φ i s x) s := by
    intro s
    have h := vlasov_cell_hasDerivAt (fun r x => ∑ i, vlasovPotDx φ i r x ^ 2)
      (fun r x => 2 * ∑ i, vlasovPotDx φ i r x * vlasovPotDxt φ i r x)
      hcDxr hcDxt
      (fun r x => vlasov_field_sq_pointwise_hasDerivAt φ hφ r x) s
    refine h.congr_deriv ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum (μ := volume.restrict (vlasovCell d)) Finset.univ
      (f := fun i x => vlasovPotDx φ i s x * vlasovPotDxt φ i s x)
      (fun i _ => vlasov_cell_integrable
        ((vlasov_pot_coeff_contDiff φ hφ s _).continuous.mul
          ((hD2c.comp (Continuous.prodMk_right s)).clm_apply continuous_const |>.clm_apply
            continuous_const)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hTd : ∀ s, HasDerivAt (fun s => vlasovTorusKinetic f s + vlasovTorusFieldEnergy φ s)
      0 s := by
    intro s
    have h := ((hW s).sub (hB s)).sub ((hFd s).div_const 2)
    rw [hR s] at h
    have h2 := h.congr_of_eventuallyEq (Eventually.of_forall fun r => hT r)
    refine h2.congr_deriv ?_
    ring
  exact vlasov_torus_const hTd t

/-- **Momentum balance for the Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ`.** In the setting of
`vlasov_torus_poisson_energy_conserved`, the self-force of the periodic field vanishes, and
`d/dt ∫_{[0,1]ᵈ×ℝᵈ} vₖ f = -∫_{[0,1]ᵈ} ∂ₖφ n₀`. -/
theorem vlasov_torus_poisson_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (k : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (-∫ x in vlasovCell d, vlasovPotDx φ k t x * n₀ x) t := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hDφc : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ1.continuous_fderiv one_ne_zero
  have hEc : ∀ t, Continuous (E t) := by
    intro t
    refine continuous_pi fun i => ?_
    have heq : (fun x => E t x i) = fun x => -vlasovPotDx φ i t x :=
      funext fun x => hField t x i
    rw [heq]
    exact ((hDφc.comp (Continuous.prodMk_right t)).clm_apply continuous_const).neg
  have hfc : Continuous (f t) := hf.continuous.comp (Continuous.prodMk_right t)
  have hDx : ∀ i, ContDiff ℝ 1 fun x => vlasovPotDx φ i t x := fun i =>
    vlasov_pot_coeff_contDiff φ hφ t _
  have hDxPer : ∀ i j x, vlasovPotDx φ i t (x + Pi.single j 1) = vlasovPotDx φ i t x :=
    fun i j x => by simp only [vlasovPotDx, (vlasov_pot_derivs_periodic φ hφPer j t x).1]
  refine (vlasov_torus_momentum_balance f E k hf hEc hPer hVel hVlasov t).congr_deriv ?_
  have hEf : ∫ z, E t z.1 k * f t z ∂(vlasovTorusMeasure d) =
      -∫ z, vlasovPotDx φ k t z.1 * f t z ∂(vlasovTorusMeasure d) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show E t z.1 k * f t z = -(vlasovPotDx φ k t z.1 * f t z)
    rw [hField, neg_mul]
  -- The self-force `∫ ∂ᵢ∂ₖφ ∂ᵢφ` vanishes over a period.
  have hzero : ∑ i, ∫ x in vlasovCell d, vlasovPotDxy φ i k t x * vlasovPotDx φ i t x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsymm : ∀ x, vlasovPotDxy φ i k t x = vlasovPotDxy φ k i t x := fun x =>
      (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (0, Pi.single i 1) (0, Pi.single k 1)
    have hline : ∀ x, HasLineDerivAt ℝ (fun x => vlasovPotDx φ i t x) (vlasovPotDxy φ k i t x) x
        (Pi.single k 1) := fun x =>
      vlasov_lineDeriv_fderiv_apply φ hφ t (0, Pi.single i 1) (Pi.single k 1) x
    have h := vlasov_cell_green (fun x => vlasovPotDx φ i t x) (fun x => vlasovPotDx φ i t x)
      (vlasovPotDxy φ k i t) (vlasovPotDxy φ k i t) k (hDx i) (hDx i) hline hline
      (fun x => hDxPer i k x) (fun x => hDxPer i k x)
    have hc : ∫ x in vlasovCell d, vlasovPotDx φ i t x * vlasovPotDxy φ k i t x =
        ∫ x in vlasovCell d, vlasovPotDxy φ k i t x * vlasovPotDx φ i t x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    simp_rw [hsymm]
    linarith
  obtain ⟨R, hRv⟩ := hVel t
  rw [hEf, vlasov_torus_fubini (fun x => vlasovPotDx φ k t x) (hDx k).continuous (f t) hfc R
    (fun z hz => hRv t (Metric.mem_ball_self one_pos) z.1 z.2 hz)]
  change -∫ x in vlasovCell d, vlasovPotDx φ k t x * vlasovPhaseDensity f t x = _
  rw [vlasov_torus_green_density f φ n₀ hφ hn₀ hφPer hPoisson t (fun x => vlasovPotDx φ k t x)
    (fun i x => vlasovPotDxy φ i k t x) (hDx k)
    (fun i x => vlasov_lineDeriv_fderiv_apply φ hφ t (0, Pi.single k 1) (Pi.single i 1) x)
    (fun i x => hDxPer k i x), hzero, add_zero]

/-- **Momentum conservation on `𝕋ᵈ × ℝᵈ` with a uniform neutralising background.** For the
periodic Vlasov–Poisson system `-Δφ = ρ - n̄` with a constant background `n̄`, the force on the
background `n̄ ∫_{[0,1]ᵈ} ∂ₖφ` vanishes by periodicity, so every component of the total momentum
`∫_{[0,1]ᵈ×ℝᵈ} v f` is constant. -/
theorem vlasov_torus_poisson_momentum_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (nbar : ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - nbar)
    (k : Fin d) (t : ℝ) :
    ∫ z, z.2 k * f t z ∂(vlasovTorusMeasure d) = ∫ z, z.2 k * f 0 z ∂(vlasovTorusMeasure d) := by
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  refine vlasov_torus_const (F := fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
    (fun s => ?_) t
  have h := vlasov_torus_poisson_momentum_balance f E φ (fun _ => nbar) hf hφ continuous_const
    hPer hφPer hVel hVlasov hField hPoisson k s
  have hcell : ∫ x in vlasovCell d, vlasovPotDx φ k s x = 0 := by
    have hφs : ContDiff ℝ 1 (φ s) := hφ1.comp (contDiff_const.prodMk contDiff_id)
    have h0 := vlasov_cell_deriv_zero' k (φ s) hφs (fun x => hφPer s x k)
    rw [← h0]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (vlasov_fderiv_apply_eq hφs (vlasov_lineDeriv_pot φ hφ1 s (Pi.single k 1) x)).symm)
  refine h.congr_deriv ?_
  rw [integral_mul_const, hcell, zero_mul, neg_zero]

end Coelestis.Plasma
