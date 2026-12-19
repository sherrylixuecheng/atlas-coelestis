import Mathlib

/-!
# BS-10 · Continuous unit Bloch seed on a one-dimensional Brillouin zone

A continuous family of projections onto complex lines over a circle
has a continuous unit section. On a finite subdivision of one period,
project a fixed reference vector on each segment. Match the resulting
nonzero sections by constant scalars at the joints, then correct the
endpoint mismatch with a continuous complex exponential before
descending to the circle. This constructs the seed from the line
projector. Obtaining an analytic projector from a spectral gap is separate.
-/

set_option autoImplicit false
open Set

namespace Coelestis.SolidElectronic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem wannier_circle_projector_unit_section (p : ℝ) (hp : 0 < p)
    (P : AddCircle p → E →L[ℂ] E) (hP : Continuous P)
    (hproj : ∀ t v, P t (P t v) = P t v)
    (hNonzero : ∀ t, ∃ v, P t v ≠ 0)
    (hLine : ∀ t v w, P t v = v → P t w = w → v ≠ 0 → ∃ a : ℂ, w = a • v) :
    ∃ u : C(AddCircle p, E), ∀ t, P t (u t) = u t ∧ ‖u t‖ = 1 := by
  classical
  letI : Fact (0 < p) := ⟨hp⟩
  let Q (x : ℝ) := P (x : AddCircle p)
  have hQ : Continuous Q := hP.comp (AddCircle.continuous_mk' p)
  let U (v : E) : Set (Icc (0 : ℝ) p) := {x | Q x v ≠ 0}
  have hOpen (v : E) : IsOpen (U v) :=
    isOpen_ne_fun ((hQ.clm_apply (g := fun _ => v) continuous_const).comp continuous_subtypeVal)
      continuous_const
  have hCover : univ ⊆ ⋃ v : E, U v := by
    intro x _
    obtain ⟨v, hv⟩ := hNonzero (x.val : AddCircle p)
    exact mem_iUnion.mpr ⟨v, hv⟩
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hp.le hOpen hCover
  let good (b : ℝ) (f : ℝ → E) :=
    ContinuousOn f (Icc 0 b) ∧ ∀ x ∈ Icc 0 b, Q x (f x) = f x ∧ f x ≠ 0
  have hSection (n : ℕ) : ∃ f : ℝ → E, good (t n).val f := by
    induction n with
    | zero =>
        obtain ⟨v, hv⟩ := hNonzero (0 : AddCircle p)
        rw [ht0]
        refine ⟨fun _ => P 0 v, continuous_const.continuousOn, ?_⟩
        intro x hx
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        subst x
        exact ⟨by simpa [Q] using hproj 0 v, hv⟩
    | succ n ih =>
        obtain ⟨f, hfc, hf⟩ := ih
        obtain ⟨v, hv⟩ := htcover n
        let a : ℝ := (t n).val
        let b : ℝ := (t (n + 1)).val
        have ha : 0 ≤ a := (t n).property.1
        have hab : a ≤ b := htmono (Nat.le_succ n)
        have hn (x : ℝ) (hx : x ∈ Icc a b) : Q x v ≠ 0 := by
          let y : Icc (0 : ℝ) p := ⟨x, ha.trans hx.1, hx.2.trans (t (n + 1)).property.2⟩
          exact hv (show y ∈ Icc (t n) (t (n + 1)) from hx)
        have hfa := hf a (right_mem_Icc.mpr ha)
        obtain ⟨c, hc⟩ := hLine (a : AddCircle p) (Q a v) (f a)
          (hproj _ _) hfa.1 (hn a (left_mem_Icc.mpr hab))
        have hcn : c ≠ 0 := by
          intro h
          exact hfa.2 (by simpa [h] using hc)
        let g (x : ℝ) := c • Q x v
        have hgc : Continuous g := continuous_const.smul (hQ.clm_apply continuous_const)
        refine ⟨(Iic a).piecewise f g, ?_, ?_⟩
        · apply ContinuousOn.piecewise
          · intro x hx
            have he : x = a := mem_singleton_iff.mp (frontier_Iic_subset a hx.2)
            simpa only [he, g] using hc
          · rw [isClosed_Iic.closure_eq]
            exact hfc.mono fun x hx => ⟨hx.1.1, hx.2⟩
          · exact hgc.continuousOn
        · intro x hx
          by_cases hxa : x ∈ Iic a
          · rw [piecewise_eq_of_mem _ _ _ hxa]
            exact hf x ⟨hx.1, hxa⟩
          · rw [piecewise_eq_of_notMem _ _ _ hxa]
            have hx' : x ∈ Icc a b := ⟨(lt_of_not_ge hxa).le, hx.2⟩
            exact ⟨by simp only [g, map_smul, Q, hproj],
              smul_ne_zero hcn (hn x hx')⟩
  obtain ⟨f, hfc, hf⟩ := hSection m
  have htm : (t m).val = p := hm m le_rfl
  rw [htm] at hfc hf
  have hperiod : Q p = Q 0 := by
    change P (p : AddCircle p) = P ((0 : ℝ) : AddCircle p)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hf0 := hf 0 (left_mem_Icc.mpr hp.le)
  have hfp := hf p (right_mem_Icc.mpr hp.le)
  obtain ⟨c, hc⟩ := hLine 0 (f 0) (f p)
    (by simpa [Q] using hf0.1) (by rw [hperiod] at hfp; simpa [Q] using hfp.1)
    hf0.2
  have hcn : c ≠ 0 := by
    intro h
    exact hfp.2 (by simpa [h] using hc)
  let g (x : ℝ) := Complex.exp (-((x / p : ℝ) : ℂ) * Complex.log c) • f x
  have hgc : ContinuousOn g (Icc 0 p) := by
    unfold g
    exact (by fun_prop : Continuous (fun x : ℝ =>
      Complex.exp (-((x / p : ℝ) : ℂ) * Complex.log c))).continuousOn.smul hfc
  have hmatch : g 0 = g p := by
    simp [g, hp.ne', hc, Complex.exp_neg, Complex.exp_log hcn, smul_smul, hcn]
  let v := AddCircle.liftIco p 0 g
  have hvc : Continuous v := AddCircle.liftIco_zero_continuous hmatch hgc
  have hv (x : AddCircle p) : P x (v x) = v x ∧ v x ≠ 0 := by
    have hx : x ∈ ((↑) : ℝ → AddCircle p) '' Ico (0 : ℝ) p := by
      have he : ((↑) : ℝ → AddCircle p) '' Ico 0 p = univ := by
        simpa only [zero_add] using (AddCircle.coe_image_Ico_eq p (0 : ℝ))
      rw [he]
      exact mem_univ x
    obtain ⟨y, hy, rfl⟩ := hx
    rw [show v (y : AddCircle p) = g y from AddCircle.liftIco_zero_coe_apply hy]
    have hy' := hf y ⟨hy.1, hy.2.le⟩
    change Q y (g y) = g y ∧ g y ≠ 0
    exact ⟨by simp only [g, map_smul, hy'.1],
      smul_ne_zero (Complex.exp_ne_zero _) hy'.2⟩
  let u (x : AddCircle p) := ((‖v x‖⁻¹ : ℝ) : ℂ) • v x
  have hnv (x : AddCircle p) : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr (hv x).2
  have huc : Continuous u := by
    unfold u
    exact (Complex.continuous_ofReal.comp (hvc.norm.inv₀ hnv)).smul hvc
  refine ⟨⟨u, huc⟩, fun x => ⟨?_, ?_⟩⟩
  · change P x (u x) = u x
    simp only [u, map_smul, (hv x).1]
  · change ‖((‖v x‖⁻¹ : ℝ) : ℂ) • v x‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hnv x)]

end Coelestis.SolidElectronic
