import Std

/-! Exact arithmetic for finite spectral lists. Each entry is an excited
weight relative to a single vacuum weight of one, at the same time period. -/

namespace YMTools

def moment (xs : List Rat) (k : Nat) : Rat :=
  (xs.map (· ^ k)).sum

theorem sum_nonneg (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact Rat.add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem member_le_sum (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x)
    (y : Rat) (hy : y ∈ xs) : y ≤ xs.sum := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ z ∈ xs, 0 ≤ z := fun z hz => h z (by simp [hz])
    have hs := sum_nonneg xs ht
    simp only [List.sum_cons, List.mem_cons] at *
    rcases hy with rfl | hy
    · grind
    · have := ih ht hy
      grind

private theorem moment_step (xs : List Rat) (k : Nat) (cap : Rat)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap) :
    moment xs (k+1) ≤ moment xs k * cap := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hterm := Rat.mul_le_mul_of_nonneg_left hx.2 (Rat.pow_nonneg (n := k) hx.1)
    change x ^ (k+1) + moment xs (k+1) ≤ (x ^ k + moment xs k) * cap
    rw [Rat.pow_succ, Rat.add_mul]
    grind

/-- Integer time extension. A certified bound on the total excited weight
at one time controls the sum of the powered weights at every integer multiple. -/
theorem long_circle_weight (xs : List Rat) (q : Rat)
    (h : ∀ x ∈ xs, 0 ≤ x) (hq : xs.sum ≤ q) (k : Nat) :
    moment xs (k+1) ≤ q ^ (k+1) := by
  have hq0 := Rat.le_trans (sum_nonneg xs h) hq
  induction k with
  | zero => simpa [moment] using hq
  | succ k ih =>
    have hstep := moment_step xs (k+1) q (fun x hx =>
      ⟨h x hx, Rat.le_trans (member_le_sum xs h x hx) hq⟩)
    exact Rat.le_trans hstep (by
      rw [Rat.pow_succ q (k+1)]
      exact Rat.mul_le_mul_of_nonneg_right ih hq0)

def purity (xs : List Rat) : Rat :=
  (1 + moment xs 2) / (1 + xs.sum)^2

theorem purity_nonneg (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ purity xs := by
  have hs := sum_nonneg xs hx
  have hh : 0 ≤ moment xs 2 := by
    apply sum_nonneg
    intro y hy
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hy
    exact Rat.pow_nonneg (hx x h)
  have hpos : 0 < 1 + xs.sum := by grind
  apply Rat.le_of_lt
  apply (Rat.lt_div_iff (Rat.pow_pos (n := 2) hpos)).mpr
  rw [Rat.zero_mul]
  grind

/-- Given a purity deficit at most d, q is a certified ratio whenever
(1-d)q ≥ d. Clearing the denominator keeps the certificate rational. -/
theorem short_circle_weight (xs : List Rat) (d q : Rat)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (hd : d < 1) (hp : 1-d ≤ purity xs) (hq : d ≤ (1-d)*q) :
    xs.sum ≤ q := by
  have hs := sum_nonneg xs (fun x h => (hx x h).1)
  have hm : moment xs 2 ≤ xs.sum := by
    simpa [moment] using moment_step xs 1 1 hx
  have hpos : 0 < 1 + xs.sum := by grind
  have hpos2 : 0 < (1 + xs.sum)^2 := Rat.pow_pos hpos
  have cross : (1-d) * ((1 + xs.sum)^2) ≤ 1 + moment xs 2 := by
    apply Classical.byContradiction
    intro h
    have hlt : 1 + moment xs 2 < (1-d) * ((1 + xs.sum)^2) := by grind
    exact (Rat.not_lt.mpr hp) ((Rat.div_lt_iff hpos2).mpr hlt)
  have cancel : ((1-d)*(1+xs.sum))*(1+xs.sum) ≤ 1*(1+xs.sum) := by
    have := Rat.le_trans cross ((Rat.add_le_add_left (c := 1)).mpr hm)
    simpa [Rat.pow_succ, Rat.mul_assoc] using this
  have linear := Rat.le_of_mul_le_mul_right cancel hpos
  apply Rat.le_of_mul_le_mul_left (c := 1-d) _ (by grind)
  rw [Rat.mul_add, Rat.mul_one] at linear
  grind

/-- The combined implication with the physical input hp exposed. -/
theorem purity_to_long_circle (xs : List Rat) (d q : Rat) (k : Nat)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (hd : d < 1)
    (hp : 1-d ≤ purity xs) (hq : d ≤ (1-d)*q) :
    moment xs (k+1) ≤ q ^ (k+1) :=
  long_circle_weight xs q (fun x h => (hx x h).1)
    (short_circle_weight xs d q hx hd hp hq) k

theorem purity_deficit_le (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) :
    1 - purity xs ≤ 2 * xs.sum := by
  have hs := sum_nonneg xs hx
  have hh : 0 ≤ moment xs 2 := by
    apply sum_nonneg
    intro y hy
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hy
    exact Rat.pow_nonneg (hx x h)
  have hpos : 0 < 1 + xs.sum := by grind
  have hs2 := Rat.mul_nonneg hs hs
  have hs3 := Rat.mul_nonneg hs2 hs
  have cross : (1-2*xs.sum)*(1+xs.sum)^2 ≤ 1 + moment xs 2 := by grind
  have hl : 1-2*xs.sum ≤ purity xs := by
    apply Classical.byContradiction
    intro hn
    have hlt : purity xs < 1-2*xs.sum := by grind
    exact (Rat.not_lt.mpr cross) ((Rat.div_lt_iff (Rat.pow_pos hpos)).mp hlt)
  grind

/-- Purity deficit at an integer multiple of the original period. -/
theorem long_circle_deficit (xs : List Rat) (d q : Rat) (k : Nat)
    (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (hd : d < 1)
    (hp : 1-d ≤ purity xs) (hq : d ≤ (1-d)*q) :
    1 - purity (xs.map (· ^ (k+1))) ≤ 2 * q ^ (k+1) := by
  have hn : ∀ y ∈ xs.map (· ^ (k+1)), 0 ≤ y := by
    intro y hy
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hy
    exact Rat.pow_nonneg (hx x h).1
  exact Rat.le_trans (purity_deficit_le _ hn)
    (Rat.mul_le_mul_of_nonneg_left (purity_to_long_circle xs d q k hx hd hp hq) (by decide))

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- Compose a bound on the Hellinger distance of the two slices with a
sum of conditional squared distances. Both measure-theoretic inputs are explicit. -/
theorem block_purity_budget {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (deficit joint blockTotal : R)
    (hpur : deficit ≤ 4 * joint) (hchain : joint ≤ 7 * blockTotal) :
    deficit ≤ 28 * blockTotal := by grind

/-- Two conditional Hellinger chains, retaining a separate finite-mesh
reconstruction error from the two walls. -/
theorem wall_pair_budget {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (deficit joint first pairTotal remainder : R)
    (hpur : deficit ≤ 4*joint+remainder) (hnear : joint ≤ 7*first)
    (hfar : first ≤ 7*pairTotal) : deficit ≤ 196*pairTotal+remainder := by grind

/-- One-sided relative trace errors suffice. After clearing the full and
cut partition-function denominators, hrel reads u ≥ (1−e)² uCut.
The ordered-ring interface also admits non-rational trace values. -/
theorem cutoff_purity_budget {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (u uCut e d : R)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hcut : 1-d ≤ uCut) (hrel : (1-e)^2 * uCut ≤ u) :
    1-u ≤ d + 2*e := by
  have hne : 0 ≤ 1-e := by grind
  have hsq : 0 ≤ (1-e)^2 := by
    simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using
      OrderedRing.mul_nonneg hne hne
  have hprod : (1-e)^2*(1-d) ≤ (1-e)^2*uCut := by
    exact OrderedRing.mul_le_mul_of_nonneg_left hcut hsq
  have hcross : 0 ≤ (e*e)*(1-d) := by
    apply OrderedRing.mul_nonneg
    · exact OrderedRing.mul_nonneg he he
    · grind
  have hed : 0 ≤ e*d := OrderedRing.mul_nonneg he hd
  grind

/-- Input r = Zcut(n)/Z(n), r₂ = Zcut(2n)/Z(2n). The identity is
just the definition of the two purities. Only the n-trace needs a
quantitative lower bound; for the doubled trace r₂ ≤ 1 is enough. -/
theorem trace_cutoff_deficit {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (u uCut r r₂ e d : R) (hu : 0 ≤ u) (hc : 0 ≤ uCut)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hret : 1-e ≤ r) (h₂ : r₂ ≤ 1) (hcut : 1-d ≤ uCut)
    (hid : r^2*uCut = u*r₂) : 1-u ≤ d+2*e := by
  have hn : 0 ≤ 1-e := by grind
  have hr : 0 ≤ r := by grind
  have ha := OrderedRing.mul_le_mul_of_nonneg_right hret hn
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hret hr
  have sq : (1-e)^2 ≤ r^2 := by grind
  have hleft := OrderedRing.mul_le_mul_of_nonneg_right sq hc
  have hright := OrderedRing.mul_le_mul_of_nonneg_left h₂ hu
  exact cutoff_purity_budget u uCut e d he he1 hd hd1 hcut (by grind)

/-- Projection onto the zero-sum subspace of eight real sector amplitudes.
For a complex amplitude apply separately to its real and imaginary parts. -/
theorem eight_sector_projection {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (z a b c d e f g : R) (hzero : z+a+b+c+d+e+f+g = 0) :
    8*z^2 ≤ 7*(z^2+a^2+b^2+c^2+d^2+e^2+f^2+g^2) := by
  have horth : z*(z+a+b+c+d+e+f+g) = 0 := by rw [hzero, Semiring.mul_zero]
  have ha := OrderedRing.sq_nonneg (a := 7*a+z)
  have hb := OrderedRing.sq_nonneg (a := 7*b+z)
  have hc := OrderedRing.sq_nonneg (a := 7*c+z)
  have hd := OrderedRing.sq_nonneg (a := 7*d+z)
  have he := OrderedRing.sq_nonneg (a := 7*e+z)
  have hf := OrderedRing.sq_nonneg (a := 7*f+z)
  have hg := OrderedRing.sq_nonneg (a := 7*g+z)
  grind

-- Three consecutive dyadic traces count the same spectrum at times r, 2r and 4r.
private theorem weighted_cubic_tangent (xs : List Rat) (a b : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ∀ x ∈ xs, 0 ≤ x) :
    3*a*b^2 * moment xs 2 ≤ a^3 * moment xs 4 + 2*b^3 * xs.sum := by
  induction xs with
  | nil =>
    simp [moment]
    grind
  | cons x xs ih =>
    have h := hx x (by simp)
    have ht := ih (fun y hy => hx y (by simp [hy]))
    have hax := Rat.mul_nonneg ha h
    have hterm := Rat.mul_nonneg (Rat.mul_nonneg h (OrderedRing.sq_nonneg (a := a*x-b)))
      (show 0 ≤ a*x + 2*b by grind)
    change 3*a*b^2*(x^2 + moment xs 2) ≤ a^3*(x^4 + moment xs 4) + 2*b^3*(x+xs.sum)
    grind

/-- For a finite nonnegative spectrum with vacuum weight one,
Z(2r)^3 ≤ Z(r)^2 Z(4r). All three traces come from the same weights. -/
theorem dyadic_trace_interpolation (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) :
    (1 + moment xs 2)^3 ≤ (1 + xs.sum)^2 * (1 + moment xs 4) := by
  let a := 1 + xs.sum
  let b := 1 + moment xs 2
  have ha : 0 < a := by
    have := sum_nonneg xs hx
    dsimp [a]
    grind
  have h2 : 0 ≤ moment xs 2 := by
    apply sum_nonneg
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact OrderedRing.sq_nonneg
  have hb : 0 ≤ b := by
    dsimp [b]
    grind
  have hall : ∀ y ∈ (1 :: xs), 0 ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · decide
    · exact hx y h
  have h := weighted_cubic_tangent (1::xs) a b (Rat.le_of_lt ha) hb hall
  change 3*a*b^2*((1:Rat)^2 + moment xs 2) ≤
    a^3*((1:Rat)^4 + moment xs 4) + 2*b^3*(1+xs.sum) at h
  rw [show (1 : Rat)^2 = 1 by decide +kernel, show (1 : Rat)^4 = 1 by decide +kernel] at h
  change 3*a*b^2*b ≤ a^3*(1 + moment xs 4) + 2*b^3*a at h
  change b^3 ≤ a^2*(1 + moment xs 4)
  apply Rat.le_of_mul_le_mul_left (c := a) _ ha
  grind

/-- If f j = log Z(2^j n), this is the second Rényi entropy on that circle. -/
def dyadicEntropy {R : Type} [CommRing R] (f : Nat → R) (j : Nat) : R :=
  2 * f j - f (j+1)

/-- The entropy lost in one time doubling, expressed by three log traces. -/
def dyadicDrop {R : Type} [CommRing R] (f : Nat → R) (j : Nat) : R :=
  2 * f j - 3 * f (j+1) + f (j+2)

private theorem dyadic_step {R : Type} [CommRing R] (f : Nat → R) (j : Nat) :
    dyadicEntropy f j = dyadicEntropy f (j+1) + dyadicDrop f j := by
  unfold dyadicEntropy dyadicDrop
  grind

/-- Exact at every finite number of doublings, with the final entropy retained. -/
theorem dyadic_entropy_telescope {R : Type} [CommRing R] (f : Nat → R) (j k : Nat) :
    dyadicEntropy f j = dyadicEntropy f (j+k) +
      ((List.range k).map (fun h => dyadicDrop f (j+h))).sum := by
  induction k with
  | zero => simp [Semiring.add_zero]
  | succ k ih =>
    letI : LeftIdentity (α := R) (· + ·) 0 := ⟨⟩
    letI : LawfulLeftIdentity (α := R) (· + ·) 0 :=
      ⟨fun x => (Semiring.add_comm 0 x).trans (Semiring.add_zero x)⟩
    letI : Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Semiring.add_zero]
    have step := dyadic_step f (j+k)
    change dyadicEntropy f j = dyadicEntropy f ((j+k)+1) + _
    grind

/-- An upper bound at each of the k scales transfers to the original circle. -/
theorem dyadic_entropy_budget {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (f : Nat → R) (j k : Nat) (cap : R)
    (hcap : ∀ h < k, dyadicDrop f (j+h) ≤ cap) :
    dyadicEntropy f j ≤ dyadicEntropy f (j+k) + (k : R)*cap := by
  induction k with
  | zero => simp [Semiring.natCast_zero, Semiring.zero_mul, Semiring.add_zero]
  | succ k ih =>
    have first := ih (fun h hh => hcap h (by omega))
    have last := hcap k (by omega)
    have step := dyadic_step f (j+k)
    rw [Semiring.natCast_succ]
    change dyadicEntropy f j ≤ dyadicEntropy f ((j+k)+1) + _
    grind

section
variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A bound on the cost of a force witness gives a certified additional loss.
The last premise matches the conclusion of CenterCurvature.residualCurrent. -/
theorem band_witness_gain (loss probe cross cost cap gain : R)
    (hcost : 0 < cost) (hcap : cost ≤ cap) (hg : 0 ≤ gain)
    (hbudget : cap*gain ≤ cross^2)
    (hres : cross^2 + cost*probe ≤ cost*loss) : probe + gain ≤ loss := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right hcap hg
  apply Classical.byContradiction
  intro hbad
  have hpos : 0 < probe + gain - loss := by grind
  have := OrderedRing.mul_pos hcost hpos
  grind

/-- Certify a fractional loss with separate bounds on the absolute loss and
the center second moment. The conclusion uses no division at a zero endpoint. -/
theorem endpoint_relative_budget (loss center lower upper d : R)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hl : lower ≤ loss) (hu : center ≤ upper)
    (hb : d*(upper+lower) ≤ lower) : d*(center+loss) ≤ loss := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hu hd
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ loss-lower by grind)
  grind

/-- Transfer an on-circle loss to the next circle, charging its change of law. -/
theorem circle_change_budget (prev next early d amp : R) (hd : d ≤ 1)
    (hloss : d*early ≤ early-next) (hchange : early ≤ prev*amp) :
    next ≤ prev*((1-d)*amp) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hchange (show 0 ≤ 1-d by grind)
  grind

/-- Compose possibly different nonnegative factors on a finite sequence of circles. -/
theorem circle_loss_product (u factor : Nat → R) (n : Nat)
    (hf : ∀ j < n, 0 ≤ factor j) (hs : ∀ j < n, u (j+1) ≤ u j * factor j) :
    u n ≤ u 0 * ((List.range n).map factor).prod := by
  induction n with
  | zero => simp [Semiring.mul_one]
  | succ n ih =>
    have prev := ih (fun j hj => hf j (by omega)) (fun j hj => hs j (by omega))
    have step := hs n (by omega)
    have product := OrderedRing.mul_le_mul_of_nonneg_right prev (hf n (by omega))
    letI : LeftIdentity (α := R) (· * ·) 1 := ⟨⟩
    letI : LawfulLeftIdentity (α := R) (· * ·) 1 := ⟨Semiring.one_mul⟩
    letI : Associative (α := R) (· * ·) := ⟨Semiring.mul_assoc⟩
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Semiring.mul_one]
    grind
end

section
variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Normalize a replica witness with an upper bound on u Q and a lower bound
on its nonnegative signal. The conditional bridge moment inequality is explicit. -/
theorem replica_error_budget (p lo weight cap e d : R)
    (hlo : 0 ≤ lo) (hp : lo ≤ p) (he : 0 ≤ e) (hc : 0 < cap) (hw : weight ≤ cap)
    (hm : p^2 ≤ 2*weight*e) (hb : 2*cap*d ≤ lo^2) : d ≤ e := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ p-lo by grind) (show 0 ≤ p+lo by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hw he
  apply Classical.byContradiction
  intro hbad
  have h₃ := OrderedRing.mul_pos hc (show 0 < d-e by grind)
  grind
end

/-- Given an independent activity test with probability p on each retry,
this recursion is the chance of finding an active proposal by a fixed cap. -/
def cappedHit (p : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => p + (1-p) * cappedHit p n

theorem capped_retry_identity (p : Rat) (n : Nat) : cappedHit p n + (1-p)^n = 1 := by
  induction n with
  | zero => simp [cappedHit, Rat.zero_add]
  | succ n ih =>
    change p + (1-p)*cappedHit p n + (1-p)^(n+1) = 1
    rw [Rat.pow_succ]
    have h := congrArg (fun x : Rat => (1-p)*x) ih
    grind

/-- Per-endpoint population masses for a fixed budget of independent trivalent
proposals. With n proposals, unresolved = active * (1-active)^(n-1). -/
structure CappedArm where
  active : Rat
  unresolved : Rat
  mismatch : Rat

def CappedArm.Valid (a : CappedArm) : Prop :=
  0 ≤ a.unresolved ∧ a.unresolved ≤ a.active ∧ a.active ≤ 1 ∧
  0 ≤ a.mismatch ∧ a.mismatch ≤ 1/2

def CappedArm.keep (a : CappedArm) := a.active * (1 - a.mismatch)
def CappedArm.upper (a : CappedArm) := a.keep + a.unresolved * a.mismatch
def CappedArm.lower (a : CappedArm) := a.upper - (1/2 : Rat) * a.unresolved

/-- Resolved opposite signs and singleton active proposals bracket the true
retained mass. The singleton contributes at most half its mass to conflict. -/
theorem capped_arm_bounds (a : CappedArm) (h : a.Valid) :
    0 ≤ a.lower ∧ a.lower ≤ a.keep ∧ a.keep ≤ a.upper := by
  rcases h with ⟨hm, hmp, _, hq, hhalf⟩
  have h₀ := Rat.mul_nonneg (show 0 ≤ a.active-a.unresolved by grind)
    (show 0 ≤ 1-a.mismatch by grind)
  have h₁ := Rat.mul_nonneg hm (show 0 ≤ (1/2 : Rat)-a.mismatch by grind)
  have h₂ := Rat.mul_nonneg hm hq
  unfold CappedArm.lower CappedArm.upper CappedArm.keep
  grind

/-- The two-arm bracket width is controlled by the chance, under the
survivor law, that all remaining proposals on either arm are inactive. -/
theorem paired_tail_width (a b : CappedArm) (ha : a.Valid) (hb : b.Valid) :
    a.upper*b.upper - a.lower*b.lower ≤
      (1/2 : Rat)*(a.unresolved*b.active + a.active*b.unresolved) := by
  have upper_le (z : CappedArm) (hz : z.Valid) : z.upper ≤ z.active := by
    rcases hz with ⟨_, hm, _, hq, _⟩
    have h := Rat.mul_nonneg (show 0 ≤ z.active-z.unresolved by grind) hq
    unfold CappedArm.upper CappedArm.keep
    grind
  have al := capped_arm_bounds a ha
  have alo := Rat.le_trans al.2.1 (Rat.le_trans al.2.2 (upper_le a ha))
  have h₁ := Rat.mul_le_mul_of_nonneg_left (upper_le b hb) ha.1
  have h₂ := Rat.mul_le_mul_of_nonneg_right alo hb.1
  unfold CappedArm.lower at *
  grind

structure EndpointPair where
  weight : Rat
  left : CappedArm
  right : CappedArm

def EndpointPair.Valid (row : EndpointPair) : Prop :=
  0 ≤ row.weight ∧ row.left.Valid ∧ row.right.Valid

def pairedMass (score : CappedArm → Rat) (rows : List EndpointPair) : Rat :=
  (rows.map (fun row => row.weight * (score row.left * score row.right))).sum

private theorem pairedMass_le (rows : List EndpointPair) (f g : CappedArm → Rat)
    (hrow : ∀ row ∈ rows, row.Valid) (hfg : ∀ a, a.Valid → 0 ≤ f a ∧ f a ≤ g a) :
    pairedMass f rows ≤ pairedMass g rows := by
  induction rows with
  | nil => simp [pairedMass]
  | cons r rs ih =>
    obtain ⟨hw, hl, hr⟩ := hrow r (by simp)
    have l := hfg r.left hl
    have h := hfg r.right hr
    have step := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right l.2 h.1)
      (Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_trans l.1 l.2))
    have term := Rat.mul_le_mul_of_nonneg_left step hw
    have tail := ih (fun s hs => hrow s (by simp [hs]))
    change _ + pairedMass f rs ≤ _ + pairedMass g rs
    grind

/-- Average both arms on the original endpoint-pair law. Independence of the
two sets of proposals is what gives each product of conditional expectations. -/
theorem paired_law_bounds (rows : List EndpointPair) (h : ∀ r ∈ rows, r.Valid)
    (hs : 0 < pairedMass CappedArm.active rows) :
    pairedMass CappedArm.lower rows / pairedMass CappedArm.active rows ≤
      pairedMass CappedArm.keep rows / pairedMass CappedArm.active rows ∧
    pairedMass CappedArm.keep rows / pairedMass CappedArm.active rows ≤
      pairedMass CappedArm.upper rows / pairedMass CappedArm.active rows := by
  have hl := pairedMass_le rows CappedArm.lower CappedArm.keep h (fun a ha =>
    let v := capped_arm_bounds a ha
    ⟨v.1, v.2.1⟩)
  have hu := pairedMass_le rows CappedArm.keep CappedArm.upper h (fun a ha =>
    let v := capped_arm_bounds a ha
    ⟨Rat.le_trans v.1 v.2.1, v.2.2⟩)
  have hi := (Rat.inv_pos.mpr hs)
  simpa only [Rat.div_def] using And.intro
    (Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hi))
    (Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hi))

section
variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A symmetric endpoint pair has mean squared signed drift "energy".
Away from the center this drift corrects the diagonal sign identity.
The two expectation expansions and both population upper bounds are explicit. -/
theorem offcenter_mismatch_budget (leftSq rightSq signed energy mismatch
    signedCap energyCap gain : R)
    (hs : 4*mismatch = 2-leftSq-rightSq)
    (hd : energy = leftSq+rightSq-2*signed)
    (hv : signed ≤ signedCap) (he : energy ≤ energyCap)
    (hg : 4*gain ≤ 2-2*signedCap-energyCap) :
    4*mismatch+2*signed+energy = 2 ∧ gain ≤ mismatch := by
  constructor <;> grind

/-- Denominator-free linear upper bound for the step weight.
For exp(-h*y) the last hypothesis follows from the quadratic Taylor bound. -/
theorem tilt_chord_budget (h y w : R) (hh : 0 ≤ h) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (he : w*(2+2*h*y+(h*y)^2) ≤ 2) :
    w*(2+2*h+h^2) ≤ (1-y)*(2+2*h+h^2)+2*y := by
  have hx := OrderedRing.mul_nonneg hh hy
  have hh₂ := OrderedRing.mul_nonneg hh hh
  have hx₂ := OrderedRing.mul_nonneg hx hx
  have hd : 0 ≤ 2+2*h+h^2 := by grind
  have hb : 0 < 2+2*h*y+(h*y)^2 := by grind
  have h₀ := OrderedRing.mul_nonneg (show 0 ≤ 2*h+h^2 by grind) hy
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ h^2 by grind)
    (show 0 ≤ 2+2*h+(2*h+h^2)*y by grind)
  have h₂ := OrderedRing.mul_nonneg h₁ (OrderedRing.mul_nonneg hy (show 0 ≤ 1-y by grind))
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right he hd
  apply Classical.byContradiction
  intro bad
  have pos := OrderedRing.mul_pos
    (show 0 < w*(2+2*h+h^2)-((1-y)*(2+2*h+h^2)+2*y) by grind) hb
  grind
end

/-- Squared swap affinity for independent normalized Gaussian modes with
squared shell correlations given by xs. -/
def shellAffinitySq : List Rat → Rat
  | [] => 1
  | s :: rest => (1 - s) * shellAffinitySq rest

/-- A small total squared correlation preserves affinity. A growing total
forces it down. The statement uses rational inputs and no division. -/
theorem shell_affinity_budget (xs : List Rat) (h : ∀ s ∈ xs, 0 ≤ s ∧ s ≤ 1) :
    0 ≤ xs.sum ∧ 0 ≤ shellAffinitySq xs ∧ shellAffinitySq xs ≤ 1 ∧
    1 - xs.sum ≤ shellAffinitySq xs ∧ shellAffinitySq xs * (1 + xs.sum) ≤ 1 := by
  induction xs with
  | nil => decide +kernel
  | cons s rest ih =>
    have hs := h s (by simp)
    obtain ⟨ht, hp, hp1, hlo, hhi⟩ := ih (fun v hv => h v (by simp [hv]))
    have hleft : 0 ≤ 1 - s := by grind
    have hpnew := Rat.mul_nonneg hleft hp
    have hcross := Rat.mul_nonneg hs.1 hp
    have hdp : s * shellAffinitySq rest ≤ s := by
      simpa using Rat.mul_le_mul_of_nonneg_left hp1 hs.1
    have hsum : 0 ≤ rest.sum + s := by grind
    have hterm := Rat.mul_nonneg hcross hsum
    simp only [shellAffinitySq, List.sum_cons]
    grind

/-- The library's finite Gibbs purity is a lower bound for the probability
of its single vacuum, whose relative Boltzmann weight is one. -/
theorem purity_le_vacuum_weight (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    purity xs ≤ 1 / (1 + xs.sum) := by
  have hm : moment xs 2 ≤ xs.sum := by simpa [moment] using moment_step xs 1 1 hx
  have hs := sum_nonneg xs (fun x h => (hx x h).1)
  have hz : 0 < 1 + xs.sum := by grind
  have hz2 : 0 < (1 + xs.sum)^2 := Rat.pow_pos hz
  apply Rat.le_of_mul_le_mul_right (c := (1 + xs.sum)^2) _ hz2
  unfold purity
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hz2)]
  rw [Rat.pow_succ, Rat.pow_one, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hz), Rat.one_mul]
  grind

section
variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The maximum of the three-time polynomial is (1-q)^2/4. -/
theorem window_kernel_cap (x q : R) :
    4 * ((1 - x) * (x - q)) ≤ (1 - q)^2 := by
  have hs := OrderedRing.sq_nonneg (a := 2*x - (1+q))
  grind

theorem window_kernel_outside (x q : R) (hq : q ≤ 1) (hout : x ≤ q ∨ 1 ≤ x) :
    (1 - x) * (x - q) ≤ 0 := by
  rcases hout with h | h
  · have hh := OrderedRing.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ q-x by grind)
    grind
  · have hh := OrderedRing.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ x-q by grind)
    grind

/-- Transfer a thermal row bound to its vacuum row using a lower bound u
on the vacuum probability p. The spectral expansion supplies hthermal. -/
theorem thermal_window_budget (b vac cap u p : R) (hup : u ≤ p) (hv : vac ≤ cap)
    (hthermal : b ≤ p*vac + (1-p)*cap) :
    b - (1-u)*cap ≤ u*vac := by
  have hh := OrderedRing.mul_nonneg (show 0 ≤ p-u by grind) (show 0 ≤ cap-vac by grind)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Pair the two directions of a thermal transition at times h, 2h, 3h on a 6h circle. -/
theorem six_step_pair_factor (x q : R) :
    (1+q)*(x^2+x^4) - q*(x+x^5) - 2*x^3 =
      x*(1-x)^2*(x-q*(1+x+x^2)) := by grind

/-- At q ≥ 1/3 no paired transition can give a positive score on this geometry. -/
theorem six_step_pair_nonpos (x q : R) (hx : 0 ≤ x) (hq : 1 ≤ 3*q) :
    (1+q)*(x^2+x^4) - q*(x+x^5) - 2*x^3 ≤ 0 := by
  rw [six_step_pair_factor]
  have hs := OrderedRing.sq_nonneg (a := 1-x)
  have hx2 := OrderedRing.sq_nonneg (a := x)
  have hp := OrderedRing.mul_nonneg (show 0 ≤ 3*q-1 by grind) (show 0 ≤ 1+x+x^2 by grind)
  have hb : 0 ≤ q*(1+x+x^2)-x := by grind
  have hprod := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hs) hb
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Pairing at the thermal midpoint gives a polynomial in y = cosh(hω). -/
theorem midpoint_pair_factor (y edge : R) :
    2*(1+edge)*y - (2*y^2-1) - (2*edge+1) = 2*((y-1)*(edge-y)) := by grind

theorem midpoint_kernel_cap (y edge : R) : 4*((y-1)*(edge-y)) ≤ (edge-1)^2 := by
  have hs := OrderedRing.sq_nonneg (a := 2*y-1-edge)
  grind

/-- The pair containing the vacuum counts both directions. Dividing by p>0
and u>0 gives a lower bound for the midpoint-weighted vacuum combination. -/
theorem midpoint_thermal_budget (b vac cap u p : R) (hu : 0 ≤ u) (hp : u ≤ p)
    (hb : b ≤ cap) (ht : b ≤ 2*p*vac+(1-p)*cap) :
    p*(b-(1-u)*cap) ≤ 2*u*p*vac := by
  have hs := OrderedRing.mul_nonneg (show 0 ≤ p-u by grind) (show 0 ≤ cap-b by grind)
  have hh := OrderedRing.mul_nonneg hu (show 0 ≤ 2*p*vac+(1-p)*cap-b by grind)
  grind

/-- For an event oriented to have p ≥ q, a common acceptance floor pays for
the difference of the normalized, filtered rows. -/
theorem right_filter_event_budget (p q a b s delta : R)
    (hpq : q ≤ p) (hq : 0 ≤ q) (hs : s ≤ a) (hb : b ≤ a)
    (hd : a*p-b*q ≤ delta) : s*(p-q) ≤ delta := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ a-s by grind) (show 0 ≤ p-q by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ a-b by grind) hq
  grind

/-- Weighted square bound used when mixing signed input pairs on a translation orbit. -/
theorem orbit_weighted_square (s t x y : R) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s*x+t*y)^2 ≤ (s+t)*(s*x^2+t*y^2) := by
  have h := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs ht)
    (OrderedRing.sq_nonneg (a := x-y))
  grind

/-- Transfer a two-arm third-block estimate through the true survivor denominator h. -/
theorem third_survival_budget (h a x y u v : R) (hh : 1 ≤ 16*h)
    (hr : 4*a = h+2*x+y) (hx : x ≤ u) (hy : y ≤ v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4*a ≤ h*(1+16*(2*u+v)) := by
  have hprod := OrderedRing.mul_nonneg (show 0 ≤ 16*h-1 by grind) (show 0 ≤ 2*u+v by grind)
  grind

/-- A phase outside the spectral event has a nonpositive signed witness. -/
theorem phase_coverage_atom (score slope : R) (active : Bool) (hs : 0 ≤ slope)
    (hmiss : active = false → score ≤ 0) :
    2*slope*score - (slope*score)^2 ≤ if active then 1 else 0 := by
  cases active with
  | false =>
    have hneg := hmiss rfl
    have hh := OrderedRing.mul_nonneg hs (show 0 ≤ -score by grind)
    have hsq := OrderedRing.sq_nonneg (a := slope*score)
    simp
    grind
  | true =>
    have hsq := OrderedRing.sq_nonneg (a := 1-slope*score)
    simp
    grind
end

/-- On a closed transfer band, bound both directions of each vacuum transition
in a thermal second difference. Here k=n and r=N-n-2. -/
theorem curvature_paired_floor (lo hi x : Rat) (k r : Nat)
    (hl : 0 ≤ lo) (hlx : lo ≤ x) (hxh : x ≤ hi) (hh : hi ≤ 1) :
    (lo^k + lo^r)*(1-hi)^2 ≤ (x^k + x^r)*(1-x)^2 := by
  have hx : 0 ≤ x := Rat.le_trans hl hlx
  have hpow (s : Nat) : lo^s ≤ x^s := by
    induction s with
    | zero => simp [Rat.pow_zero]
    | succ s ih =>
      have h1 := Rat.mul_le_mul_of_nonneg_right ih hl
      have h2 := Rat.mul_le_mul_of_nonneg_left hlx (Rat.pow_nonneg (n := s) hx)
      simpa only [Rat.pow_succ] using Rat.le_trans h1 h2
  have hsq : (1-hi)^2 ≤ (1-x)^2 := by
    have hf := Rat.mul_nonneg (show 0 ≤ hi-x by grind) (show 0 ≤ 2-hi-x by grind)
    grind
  have hsum : lo^k + lo^r ≤ x^k + x^r := by
    have hk := hpow k
    have hr := hpow r
    grind
  have hpos : 0 ≤ x^k + x^r := by
    have hk := Rat.pow_nonneg (n := k) hx
    have hr := Rat.pow_nonneg (n := r) hx
    grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hsum (Rat.pow_nonneg (show 0 ≤ 1-hi by grind)))
    (Rat.mul_le_mul_of_nonneg_left hsq hpos)

/-- Summing the signed witnesses within the same phase gives a probability
bound at every nonnegative slope. Both moments use the same rows and weights. -/
theorem phase_coverage_finite {ι : Type} (rows : List ι) (weight score : ι → Rat)
    (active : ι → Bool) (slope : Rat) (hs : 0 ≤ slope)
    (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (hmiss : ∀ i ∈ rows, active i = false → score i ≤ 0) :
    2*slope*(rows.map (fun i => weight i * score i)).sum -
      slope^2 * (rows.map (fun i => weight i * (score i)^2)).sum ≤
      (rows.map (fun i => weight i * (if active i then 1 else 0))).sum := by
  induction rows with
  | nil => simp; decide +kernel
  | cons i rest ih =>
    have ht := ih (fun j hj => hw j (by simp [hj])) (fun j hj => hmiss j (by simp [hj]))
    have hh := phase_coverage_atom (score i) slope (active i) hs (hmiss i (by simp))
    have hi := Rat.mul_le_mul_of_nonneg_left hh (hw i (by simp))
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem perm_rat_sum {xs ys : List Rat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons]; rw [ih]
  | swap _ _ _ => simp only [List.sum_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An odd score cancels on any finite uniform fiber permuted by the proposed flip. -/
theorem exchange_flip_cancellation {ι : Type} (xs : List ι) (flip : ι → ι) (score : ι → Rat)
    (hp : (xs.map flip).Perm xs) (ha : ∀ i ∈ xs, score (flip i) = -score i) :
    (xs.map score).sum = 0 := by
  have perm := perm_rat_sum (hp.map score)
  rw [List.map_map] at perm
  have changed : xs.map (score ∘ flip) = xs.map (fun i => -score i) :=
    List.map_congr_left ha
  have negsum (ys : List ι) : (ys.map (fun i => -score i)).sum = -(ys.map score).sum := by
    induction ys with
    | nil => change (0 : Rat) = -0; decide +kernel
    | cons i rest ih => simp only [List.map_cons, List.sum_cons]; grind
  rw [changed, negsum] at perm
  grind

/-- On a finite weighted law a conditionally centered residual is orthogonal
to an exterior prediction. Its second moment is exactly the variance removed. -/
theorem exterior_variance_split {ι : Type} (xs : List ι) (weight predict err : ι → Rat) (m : Rat)
    (h : (xs.map (fun i => weight i * (predict i-m) * err i)).sum = 0) :
    (xs.map (fun i => weight i * (predict i+err i-m)^2)).sum =
      (xs.map (fun i => weight i * (predict i-m)^2)).sum +
      (xs.map (fun i => weight i * (err i)^2)).sum := by
  have expand (ys : List ι) :
      (ys.map (fun i => weight i * (predict i+err i-m)^2)).sum =
      (ys.map (fun i => weight i * (predict i-m)^2)).sum +
      (ys.map (fun i => weight i * (err i)^2)).sum +
      2*(ys.map (fun i => weight i * (predict i-m) * err i)).sum := by
    induction ys with
    | nil => change (0 : Rat) = 0+0+2*0; decide +kernel
    | cons i rest ih => simp only [List.map_cons, List.sum_cons]; grind
  rw [expand xs, h]
  grind

/-- The squared change across two independent draws on the same normalized
finite fiber is twice its variance. This fixes the heat-bath loss normalization. -/
theorem independent_redraw_square {ι : Type} (xs : List ι) (w f : ι → Rat)
    (hn : (xs.map w).sum = 1) :
    (xs.map (fun i => w i * (xs.map (fun j => w j*(f i-f j)^2)).sum)).sum =
      2*((xs.map (fun i => w i*(f i)^2)).sum - (xs.map (fun i => w i*f i)).sum^2) := by
  have row (x : Rat) (ys : List ι) :
      (ys.map (fun j => w j*(x-f j)^2)).sum =
      x^2*(ys.map w).sum - 2*x*(ys.map (fun j => w j*f j)).sum +
        (ys.map (fun j => w j*(f j)^2)).sum := by
    induction ys with
    | nil => simp; grind
    | cons i rest ih => simp only [List.map_cons, List.sum_cons]; grind
  have outer (ys : List ι) :
      (ys.map (fun i => w i * (xs.map (fun j => w j*(f i-f j)^2)).sum)).sum =
        (ys.map (fun i => w i*(f i)^2)).sum -
        2*(xs.map (fun j => w j*f j)).sum*(ys.map (fun i => w i*f i)).sum +
        (xs.map (fun j => w j*(f j)^2)).sum*(ys.map w).sum := by
    induction ys with
    | nil => simp; grind
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [row (f i) xs, hn]
      grind
  rw [outer xs, hn]
  grind

/-- Translate a uniform observed margin when the Casimir contribution has a certified relative cap. -/
theorem casimir_relative_margin (eta norm loss extra cap : Rat)
    (hq : extra ≤ cap*loss) (h : eta*norm ≤ loss+extra) :
    eta*norm ≤ (1+cap)*loss := by grind

/-- Finite sum of consecutive window costs. -/
def hardyCost (cost : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => hardyCost cost n + cost n

/-- Bound any finite string of adaptive windows. At their starts w is reciprocal prefix mass. -/
theorem hardy_window_telescope (n : Nat) (cost w : Nat → Rat) (growth cap : Rat)
    (hg : 1 < growth) (ha : 0 ≤ cap)
    (hd : ∀ i, i < n → growth*w (i+1) ≤ w i)
    (hc : ∀ i, i < n → cost i ≤ cap*w i) :
    (growth-1)*hardyCost cost n ≤ growth*cap*(w 0 - w n) := by
  induction n with
  | zero => simp [hardyCost]; grind
  | succ n ih =>
    have hprev := ih (fun i hi => hd i (by omega)) (fun i hi => hc i (by omega))
    have hcost := Rat.mul_le_mul_of_nonneg_left (hc n (by omega)) (show 0 ≤ growth-1 by grind)
    have hmass := Rat.mul_le_mul_of_nonneg_left (hd n (by omega)) ha
    simp only [hardyCost]
    grind

/-- One Jacobi edge after real upper bidiagonal factorization. The diagonal remainder is
absorbed into the next pivot via b_next = 1 - alpha_next - a^2 / b. -/
theorem jacobi_pivot_square (b a t u v : Rat) (ht : b*t = a) :
    b*(u-t*v)^2 = b*u^2 - 2*a*u*v + (a*t)*v^2 := by grind

/-- A Schur complement with spectrum in [d,1] has row variance at most (1-b)(b-d).
This turns one observed contraction into a uniform squared ratio for the visible edges. -/
theorem schur_ratio_bound (a b d : Rat) (hd : 0 ≤ d) (h : a^2 ≤ (1-b)*(b-d)) :
    4*d*a^2 ≤ (1-d)^2*b^2 := by
  have hmul := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 4*d by grind)
  have hs := OrderedRing.sq_nonneg (a := (1+d)*b-2*d)
  grind

/-- A directly measured positive square above its band cap forces positive tail weight.
The input masses may be unnormalized. Both integrals concern the same positive measure. -/
theorem square_tail_weight (inside outside total band cap val gain : Rat)
    (hm : inside+outside=total) (hu : val ≤ band*inside+cap*outside)
    (hg : band*total+gain ≤ val) : gain ≤ (cap-band)*outside := by
  rw [← hm] at hg
  have budget := Rat.le_trans hg hu
  grind

/-- Pointwise completion of the two squares for a bounded inverse problem. -/
theorem range_two_squares (a u v p l : Rat) :
    (v-a*u-l*p)^2 + l*(u-a*p)^2 =
    (v-a*u)^2 + l*u^2 - l*(2*v*p-(a^2+l)*p^2) := by grind

/-- The test polynomial 1+6x combines into five ordinary transfer moments. -/
theorem range_five_moments (x cap : Rat) :
    2*(1+6*x)-(1-2*x)^2*(1+6*x)^2-cap =
    1-cap+4*x+8*x^2+96*x^3-144*x^4 := by grind

/-- One doubling with curvature log-cap c and a per-level increment l. -/
theorem source_curvature_step (a b c l : Rat) (h : 2*a-b ≤ c) :
    2*(a-c-l) ≤ b-(c+l)-l := by grind

/-- A positive surplus can be carried through arbitrarily many finite doublings. -/
theorem source_surplus_doubling (s : Nat → Rat)
    (h : ∀ j, 2*s j ≤ s (j+1)) (n : Nat) : (2:Rat)^n*s 0 ≤ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have twice := Rat.mul_le_mul_of_nonneg_left ih (show (0:Rat) ≤ 2 by decide)
    have next := h n
    rw [Rat.pow_succ]
    grind

/-- The equal-time normalization of the five-lag Wilson gain. -/
theorem wilson_equal_time_peak (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) :
    3125*x^2*(1-x)^3 ≤ 108 := by
  have hy : 0 ≤ 1-x := by grind
  have ha := Rat.pow_nonneg (n := 3) hy
  have hb := Rat.mul_nonneg hx (Rat.pow_nonneg (n := 2) hy)
  have hc := Rat.mul_nonneg (Rat.pow_nonneg (n := 2) hx) hy
  have hd := Rat.pow_nonneg (n := 3) hx
  have sum : 0 ≤ 27*(1-x)^3+216*(x*(1-x)^2)+76*(x^2*(1-x))+12*x^3 := by grind
  have := Rat.mul_nonneg (OrderedRing.sq_nonneg (a := 5*x-2)) sum
  grind

/-- The moment interpolation (E m²)³ ≤ (E m)² E m⁴ bounds variance of m. -/
theorem mass_variance_from_moments (a b d : Rat) (h : b^3 ≤ a^2*d) :
    d*(b-a^2) ≤ b*(d-b^2) := by grind

/-- A centered mass-squared residual is minimal at the physical first moment. -/
theorem mass_square_trial (b d l : Rat) :
    (d-2*l*b+l^2)-(d-b^2) = (l-b)^2 := by grind

/-- For a nonnegative concave chord defect, the midpoint sees at least half any value.
The convex combination with the opposite endpoint supplies the hypothesis on its weight. -/
theorem midpoint_defect_bound (val mid weight : Rat)
    (hv : 0 ≤ val) (hw : 1/2 ≤ weight) (h : weight*val ≤ mid) : val ≤ 2*mid := by
  have := Rat.mul_le_mul_of_nonneg_right hw hv
  grind

/-- Popoviciu's variance inequality for the shell-mean displacement.
The supplied moment inequality is the expectation of (X-lo)(X-hi) ≤ 0. -/
theorem diagonal_offset_variance (a q lo hi : Rat)
    (h : q-(lo+hi)*a+lo*hi ≤ 0) : 4*(q-a^2) ≤ (hi-lo)^2 := by
  have := OrderedRing.sq_nonneg (a := 2*a-lo-hi)
  grind

/-- If the scaled endpoint readings force a strict total surplus, one physical anchor
inside the observed block exceeds its target. The same source and buffer define all y. -/
theorem anchor_block_exists (y : Nat → Rat) (n : Nat) (h : y n < y 0) :
    ∃ j, j < n ∧ y (j+1) < y j := by
  induction n with
  | zero => grind
  | succ n ih =>
    by_cases last : y (n+1) < y n
    · exact ⟨n, Nat.lt_succ_self n, last⟩
    · have before : y n < y 0 := by grind
      obtain ⟨j, hj, hv⟩ := ih before
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), hv⟩

/-- Critical Ward envelope with weight j+1 has enough slack for double-exponential iteration. -/
theorem ward_weight_slack (j : Rat) : (j+2)^2-(j+1)*(j+3)=1 := by grind

/-- Rational remainder for a single-replica tangent to the overlap product. -/
theorem overlap_tangent_square (a b k z : Rat) :
    k*b^2 - k*(2*b*z-a*z^2)*a = k*(b-a*z)^2 := by grind

/-- Vacuum dressing cancels exactly on the disconnected two-plaquette eigenvalue y=x^2. -/
theorem electric_dressing_numerator (x y : Rat) :
    (x+y)*(1-x)-(1+x)*(x-y)=2*(y-x^2) := by grind

/-- Angular variance for scalar and shear fractions 2/3, 1/3 and splitting 12j. -/
theorem mixed_plaquette_splitting (a j : Rat) :
    (2/3)*(a+12*j)^2+(1/3)*a^2-((2/3)*(a+12*j)+(1/3)*a)^2=32*j^2 := by grind

/-- Remainder for the fourfold single-source comparison across a skipped dyadic level. -/
theorem fourth_power_tangent (b z : Rat) :
    b^4 - z^3*(4*b-3*z) = (b-z)^2*(b^2+2*b*z+3*z^2) := by grind

/-- A linear one-source comparison implies the fourth moment product bound. -/
theorem fourth_power_tangent_le (b z : Rat) : z^3*(4*b-3*z) ≤ b^4 := by
  have hs := OrderedRing.sq_nonneg (a := b+z)
  have hz := OrderedRing.sq_nonneg (a := z)
  have hq : 0 ≤ b^2+2*b*z+3*z^2 := by grind
  have hp := Rat.mul_nonneg (OrderedRing.sq_nonneg (a := b-z)) hq
  have he := fourth_power_tangent b z
  grind

/-- Adding a positive multiple of a nonnegative physical pairing preserves an upper bound. -/
theorem positive_row_dual_upper (target pairing y upper : Rat)
    (hg : 0 ≤ pairing) (hy : 0 ≤ y) (h : target+y*pairing ≤ upper) : target ≤ upper := by
  have hp := Rat.mul_nonneg hy hg
  grind

end YMTools
