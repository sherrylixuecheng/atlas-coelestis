import Coelestis.SoftMatter.MicelleMassAction

/-! A finite mass-action witness above the critical concentration. -/

example : (3 : ℝ) = 1 + (2 : ℝ) * (1 : ℝ) ^ (2 : ℕ) := by norm_num

example : ∃! x : ℝ, 0 ≤ x ∧ 3 = x + (2 : ℝ) * x ^ 2 := by
  simpa using Coelestis.SoftMatter.micelle_unique 3 (by norm_num) 2

example : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := by
  apply Coelestis.SoftMatter.micelle_dilute_limit 0 _ le_rfl zero_lt_one (fun _ => le_rfl)
  intro n
  cases n <;> simp

/-- The physical root of `t = x + n xⁿ` for loading `t ≥ 0`. -/
private noncomputable def micelleRoot (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : ℝ :=
  (Coelestis.SoftMatter.micelle_unique t ht n).exists.choose

private theorem micelleRoot_spec (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ micelleRoot t ht n ∧ t = micelleRoot t ht n + (n : ℝ) * micelleRoot t ht n ^ n :=
  (Coelestis.SoftMatter.micelle_unique t ht n).exists.choose_spec

/-- Saturation above the critical scale: at loading `t = 2` the free monomer tends to `1`. -/
example : Filter.Tendsto (micelleRoot 2 (by norm_num)) Filter.atTop (nhds 1) :=
  Coelestis.SoftMatter.micelle_monomer_saturation 2 _ (by norm_num)
    (fun n => (micelleRoot_spec 2 _ n).1) (fun n => (micelleRoot_spec 2 _ n).2)

/-- Dilute regime: at loading `t = 1/2` the free monomer tends to the whole loading `1/2`. -/
example : Filter.Tendsto (micelleRoot (1 / 2) (by norm_num)) Filter.atTop (nhds (1 / 2)) :=
  Coelestis.SoftMatter.micelle_dilute_limit (1 / 2) _ (by norm_num) (by norm_num)
    (fun n => (micelleRoot_spec _ _ n).1) (fun n => (micelleRoot_spec _ _ n).2)
