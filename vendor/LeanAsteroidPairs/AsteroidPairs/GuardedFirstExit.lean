module

public import AsteroidPairs.CertifiedForceWindow

public section

/-!
# Exclusion Windows: a first-exit bootstrap, without assumed tube invariance

The first result is a pure real-analysis lemma. If a continuous scalar
observable begins strictly below a threshold and later reaches or
exceeds it, there is a *first* contact with that threshold. Before
that time the observable remains strictly below the threshold.

The second result uses that first contact to bootstrap a Euclidean
acceleration envelope which is known only *inside a closed tube*
around the initial position. If the acceleration-derived speed
budget is too small to travel to the tube boundary, then no such
first exit can exist. Thus tube membership is CONCLUDED, not assumed.

Neither lemma proves existence of a trajectory on the time interval:
the differentiable path and its conditional equation are still
hypotheses. No sharp Palomar constant, real asteroid certificate,
or new numbered R059 is asserted.
-/

namespace AsteroidPairs

/-- A continuous real observable which starts strictly below D
cannot reach or exceed D without first attaining D. A compact
minimum construction additionally certifies that *every earlier*
time in the interval stays below D. -/
theorem first_contact_of_continuous
    (f : ℝ → ℝ) (t₀ t₁ D : ℝ)
    (hf : Continuous f)
    (htime : t₀ ≤ t₁)
    (hstart : f t₀ < D)
    (hfinal : D ≤ f t₁) :
    ∃ τ ∈ Set.Icc t₀ t₁,
      f τ = D ∧ ∀ s ∈ Set.Ico t₀ τ, f s < D := by
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ f ⁻¹' Set.Ici D
  have hclosed : IsClosed (f ⁻¹' Set.Ici D) :=
    isClosed_Ici.preimage hf
  have hcompact : IsCompact S := isCompact_Icc.inter_right hclosed
  have hnonempty : S.Nonempty := by
    refine ⟨t₁, ?_⟩
    exact ⟨⟨htime, le_refl _⟩, hfinal⟩
  obtain ⟨τ, hτ, hmin⟩ :=
    hcompact.exists_isMinOn hnonempty continuousOn_id
  have hτtime : τ ∈ Set.Icc t₀ t₁ := hτ.1
  have hτbound : D ≤ f τ := hτ.2
  have hDmem : D ∈ Set.Icc (f t₀) (f τ) :=
    ⟨le_of_lt hstart, hτbound⟩
  obtain ⟨s, hsrange, hsvalue⟩ :=
    (intermediate_value_Icc hτtime.1 hf.continuousOn) hDmem
  have hsS : s ∈ S := by
    refine ⟨⟨hsrange.1, le_trans hsrange.2 hτtime.2⟩, ?_⟩
    exact le_of_eq hsvalue.symm
  have hτ_le_s : τ ≤ s := hmin hsS
  have hs_eqτ : s = τ := le_antisymm hsrange.2 hτ_le_s
  have hτvalue : f τ = D := by
    rw [← hs_eqτ]
    exact hsvalue
  refine ⟨τ, hτtime, hτvalue, ?_⟩
  intro s hs
  have hnot : ¬ D ≤ f s := by
    intro hsbound
    have hsS : s ∈ S := by
      exact ⟨⟨hs.1, le_trans (le_of_lt hs.2) hτtime.2⟩, hsbound⟩
    exact (not_le_of_gt hs.2) (hmin hsS)
  exact lt_of_not_ge hnot

/-- A first-exit argument for a *locally certified* acceleration
envelope: a pre-existing classical path cannot leave the Euclidean
tube when its maximal acceleration-derived travel budget is smaller
than the tube radius. The bound on a(t) is imposed only at points
already within the tube; no global acceleration or uniform speed
bound is assumed.

The global continuity premise for the physical position function
is independent of tube invariance. It holds for a globally
differentiable position function and is used only to locate a
first contact. The theorem does not prove that the path exists. -/
theorem euclidean_tube_invariant_of_guarded_acceleration
    (q v a : ℝ → Vec3)
    (t₀ t₁ D B : ℝ)
    (htime : t₀ ≤ t₁)
    (hB : 0 ≤ B)
    (hcont : Continuous (fun t => toPhysicalVec3 (q t)))
    (hq : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) ≤ D →
        ‖toPhysicalVec3 (a t)‖ ≤ B)
    (hgap :
      (‖toPhysicalVec3 (v t₀)‖ + B * (t₁ - t₀)) *
        (t₁ - t₀) < D) :
    ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) < D := by
  let T : ℝ := t₁ - t₀
  let V : ℝ := ‖toPhysicalVec3 (v t₀)‖ + B * T
  have hT : 0 ≤ T := sub_nonneg.mpr htime
  have hV : 0 ≤ V := by
    dsimp [V]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hB hT)
  have hgapV : V * T < D := hgap
  have hD : 0 < D :=
    lt_of_le_of_lt (mul_nonneg hV hT) hgapV
  let g : ℝ → ℝ := fun t =>
    dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀))
  have hg : Continuous g := hcont.dist continuous_const
  have hgstart : g t₀ < D := by
    dsimp [g]
    simpa only [dist_self] using hD
  intro t ht
  by_contra hbad
  have hfinal : D ≤ g t := le_of_not_gt hbad
  obtain ⟨τ, hτ, hτvalue, hbefore⟩ :=
    first_contact_of_continuous g t₀ t D hg ht.1 hgstart hfinal
  have hsub : Set.Icc t₀ τ ⊆ Set.Icc t₀ t₁ := by
    intro s hs
    exact ⟨hs.1, le_trans (le_trans hs.2 hτ.2) ht.2⟩
  have hguard : ∀ s ∈ Set.Icc t₀ τ, g s ≤ D := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact le_of_lt (hbefore s ⟨hs.1, hlt⟩)
    · rw [heq, hτvalue]
  have hderq : ∀ s ∈ Set.Icc t₀ τ, HasDerivAt q (v s) s := by
    intro s hs
    exact hq s (hsub hs)
  have hderv : ∀ s ∈ Set.Icc t₀ τ, HasDerivAt v (a s) s := by
    intro s hs
    exact hv s (hsub hs)
  have hacc : ∀ s ∈ Set.Icc t₀ τ,
      ‖toPhysicalVec3 (a s)‖ ≤ B := by
    intro s hs
    exact ha s (hsub hs) (hguard s hs)
  have hhorizon : ∀ s ∈ Set.Icc t₀ τ, ‖s - t₀‖ ≤ T := by
    intro s hs
    have hnonneg : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1
    calc
      ‖s - t₀‖ = s - t₀ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ T := by
        dsimp [T]
        linarith only [hs.2, hτ.2, ht.2]
  have ht₀mem : t₀ ∈ Set.Icc t₀ τ := ⟨le_refl _, hτ.1⟩
  have hτmem : τ ∈ Set.Icc t₀ τ := ⟨hτ.1, le_refl _⟩
  have hspeed : ∀ s ∈ Set.Icc t₀ τ,
      ‖toPhysicalVec3 (v s)‖ ≤ V := by
    intro s hs
    have hvary :=
      euclidean_speed_le_of_acceleration_bound
        v a (Set.Icc t₀ τ) B
        (convex_Icc t₀ τ) hderv hacc
        t₀ s ht₀mem hs
    have hbound : B * ‖s - t₀‖ ≤ B * T :=
      mul_le_mul_of_nonneg_left (hhorizon s hs) hB
    dsimp [V]
    linarith only [hvary, hbound]
  have hdisplacement :=
    euclidean_norm_variation_le
      q v (Set.Icc t₀ τ) V
      (convex_Icc t₀ τ) hderq hspeed
      t₀ τ ht₀mem hτmem
  have hbound : V * ‖τ - t₀‖ ≤ V * T :=
    mul_le_mul_of_nonneg_left (hhorizon τ hτmem) hV
  have hcontact :
      ‖toPhysicalVec3 (q τ) - toPhysicalVec3 (q t₀)‖ = D := by
    simpa only [g, dist_eq_norm] using hτvalue
  linarith only [hdisplacement, hbound, hcontact, hgapV]

end AsteroidPairs
