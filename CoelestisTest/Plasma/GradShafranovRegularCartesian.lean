import Coelestis.Plasma.GradShafranovRegularCartesian

/-!
# PL-29 · Regular Cartesian interface tests

For ψ = Z, F = 1 and p = 0 on the positive-radius half-plane, the current and pressure
gradient vanish. The second test uses ψ = R and a nonconstant profile to check the radial branch.
-/

set_option autoImplicit false
namespace CoelestisTest.Plasma.GradShafranovRegularCartesian

open Coelestis.Plasma Set

private def domain : Set (ℝ × ℝ) := {q | 0 < q.1}

private lemma domain_open : IsOpen domain := isOpen_lt continuous_const continuous_fst

private lemma levels (c : ℝ) : IsPreconnected {q ∈ domain | q.2 = c} := by
  have h : {q ∈ domain | q.2 = c} = (Ioi 0 : Set ℝ) ×ˢ {c} := by
    ext q
    rfl
  rw [h]
  exact isPreconnected_Ioi.prod isPreconnected_singleton

private lemma fluxR : fluxDerivR (fun q : ℝ × ℝ => q.2) = fun _ => 0 := by
  ext q
  simp [fluxDerivR, fderiv_snd]

private lemma fluxZ : fluxDerivZ (fun q : ℝ × ℝ => q.2) = fun _ => 1 := by
  ext q
  simp [fluxDerivZ, fderiv_snd]

example : ∃ G P : ℝ → ℝ, (∀ q ∈ domain, 1 = G q.2 ∧ 0 = P q.2) ∧
    DifferentiableAt ℝ G 0 ∧ DifferentiableAt ℝ P 0 := by
  have h := gradShafranov_regular_cartesian_equilibrium domain domain_open
    (fun q => q.2) (fun _ => 1) (fun _ => 0) 1 one_pos (fun _ hq => hq)
    contDiff_snd (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
    (fun q _ => by
      intro he
      have hz : fluxDerivZ (fun q : ℝ × ℝ => q.2) q = 0 := by simp [fluxDerivZ, he]
      simp [fluxZ] at hz)
    levels (fun q _ => by
      simp [fluxR, fluxZ, gradShafranovOperator, fluxDerivR, fluxDerivZ, fderiv_snd])
  obtain ⟨G, P, hGP, hd, _⟩ := h
  have hd0 := hd (1, 0) (by norm_num [domain])
  exact ⟨G, P, hGP, hd0.1, hd0.2.1⟩

example : DifferentiableAt ℝ (fun s : ℝ => s ^ 2) 2 ∧ deriv (fun s : ℝ => s ^ 2) 2 = 4 := by
  refine ⟨gradShafranov_profile_differentiable domain domain_open Prod.fst
    (fun q => q.1 ^ 2) (fun s => s ^ 2) (fun _ _ => rfl) (2, 0) (by norm_num [domain])
    contDiff_fst.contDiffAt ?_ (differentiableAt_fst.pow 2), ?_⟩
  · intro h
    have h' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) h
    simp [fderiv_fst] at h'
  · norm_num [deriv_pow_field]

end CoelestisTest.Plasma.GradShafranovRegularCartesian
