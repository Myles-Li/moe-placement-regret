import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Experts
open Finset
abbrev D := Fin 4
variable {E : Type}
abbrev Route (E : Type) := Fin 4 → E
def visits (L : E → D) (r : Route E) : ℕ :=
  (({L (r 0), L (r 1), L (r 2), L (r 3)} : Finset D)).card

def applySix {α : Type} [Add α] (f : E → E → α) (r : Route E) : α :=
  f (r 0) (r 1) + f (r 0) (r 2) + f (r 0) (r 3) +
  f (r 1) (r 2) + f (r 1) (r 3) + f (r 2) (r 3)

def collision (L : E → D) (x y : E) : ℕ := if L x = L y then 1 else 0
def c (L : E → D) := applySix (collision L)
abbrev constraints (v k : ℕ) :=
  6 ≤ 2*v+k ∧ 2*v+k ≤ 8 ∧ 4 ≤ v+k ∧ 10 ≤ 4*v+k

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem local_cost (L : E → D) (r : Route E) : constraints (visits L r) (c L r) := by
  have h : ∀ a b c d : D, constraints ({a,b,c,d} : Finset D).card
      ((if a=b then 1 else 0) + (if a=c then 1 else 0) + (if a=d then 1 else 0) +
      (if b=c then 1 else 0) + (if b=d then 1 else 0) + (if c=d then 1 else 0)) := by
    decide
  exact h (L (r 0)) (L (r 1)) (L (r 2)) (L (r 3))

structure Law (E : Type) where
  n : ℕ
  route : Fin n → Route E
  distinct : ∀ i, Function.Injective (route i)
  w : Fin n → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

def visitsMean (P : Law E) (L : E → D) : ℝ :=
  ∑ i, P.w i * (visits L (P.route i) : ℝ)

-- The table acts by integration against arbitrary symmetric pair tests.
def table (P : Law E) (f : E → E → ℕ) : ℝ :=
  ∑ i, P.w i * ((applySix f (P.route i) : ℕ) : ℝ)

def score (P : Law E) (L : E → D) := table P (collision L)

theorem bounds (P : Law E) (L : E → D) :
    6 ≤ 2*visitsMean P L + score P L ∧ 2*visitsMean P L + score P L ≤ 8 ∧
    4 ≤ visitsMean P L + score P L ∧ 10 ≤ 4*visitsMean P L + score P L := by
  let v (i : Fin P.n) : ℝ := visits L (P.route i)
  let k (i : Fin P.n) : ℝ := c L (P.route i)
  have claim (a b : ℝ) (hv : ∀ i, a ≤ b * v i + k i) :
      a ≤ b * visitsMean P L + score P L := by
    have h := Finset.sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hv i) (P.pos i))
    simp only [mul_add, mul_left_comm (P.w _) b, sum_add_distrib, ← mul_sum, ← sum_mul, P.norm, one_mul] at h
    exact h
  have all (i : Fin P.n) :
      6 ≤ 2*v i+k i ∧ 2*v i+k i ≤ 8 ∧ 4 ≤ v i+k i ∧ 10 ≤ 4*v i+k i := by
    unfold v k
    exact_mod_cast (show 6 ≤ 2*visits L (P.route i)+c L (P.route i) ∧
       2*visits L (P.route i)+c L (P.route i) ≤ 8 ∧ 4 ≤ visits L (P.route i)+c L (P.route i) ∧
       10 ≤ 4*visits L (P.route i)+c L (P.route i) from local_cost L (P.route i))
  refine ⟨claim 6 2 (fun i => (all i).1), ?_, by simpa using claim 4 1 (fun i => by simpa using (all i).2.2.1), claim 10 4 (fun i => (all i).2.2.2)⟩
  have h := Finset.sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (all i).2.1 (P.pos i))
  simp only [mul_add, mul_left_comm (P.w _) (2 : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul,
    P.norm, one_mul] at h
  exact h

theorem certificate (P : Law E) (A B : E → D) (δ : ℝ)
    (opt : score P B ≤ score P A + δ) :
    visitsMean P A - visitsMean P B ≤ 1 + δ/2 ∧
    visitsMean P A - visitsMean P B ≤ score P A / 2 + δ ∧
    visitsMean P A - visitsMean P B ≤ (6-score P A + δ)/4 := by
  obtain ⟨_,x,_,_⟩ := bounds P A
  obtain ⟨y,_,z,t⟩ := bounds P B
  constructor
  · linarith
  constructor <;> linarith

def agrees (P Q : Law E) := ∀ f : E → E → ℕ, (∀ x y, f x y = f y x) → table P f = table Q f

theorem transfer (P Q : Law E) (h : agrees P Q) (A : E → D) : score P A = score Q A :=
  h (collision A) (by intro x y; simp [collision,eq_comm])

theorem minimax_upper (S : Finset (E → D)) (hne : S.Nonempty) (P : Law E) :
    ∃ A ∈ S, ∀ Q : Law E, agrees P Q → ∀ B ∈ S, visitsMean Q A - visitsMean Q B ≤ 1 := by
  obtain ⟨A,ha,hmax⟩ := S.exists_max_image (score P) hne
  refine ⟨A,ha,?_⟩
  intro Q h B hb
  have h1 : score Q B ≤ score Q A + 0 := by
    rw [← transfer P Q h, ← transfer P Q h, add_zero]
    exact hmax B hb
  simpa using (certificate Q A B 0 h1).1



-- Transport routes by a change of expert labels.
def move (P : Law E) (e : E ≃ E) : Law E where
  n := P.n
  w := P.w
  pos := P.pos
  norm := P.norm
  route := fun i => e ∘ P.route i
  distinct := fun i => e.injective.comp (P.distinct i)

theorem moved_cost (P : Law E) (e : E ≃ E) (L : E → D) :
    visitsMean (move P e) L = visitsMean P (L ∘ e) := rfl

theorem moved_pairs (P : Law E) (e : E ≃ E) (f : E → E → ℕ) :
    table (move P e) f = table P (fun i j => f (e i) (e j)) := rfl

theorem transport_lower (S : Finset (E → D)) (P : Law E) (A B : E → D) (e : E ≃ E)
    (hB : B ∘ e.symm ∈ S) (r : ℝ)
    (h : r ≤ visitsMean P (A ∘ e) - visitsMean P B)
    (symm : ∀ f : E → E → ℕ, (∀ x y, f x y = f y x) →
             table P f = table P (fun i j => f (e i) (e j))) :
    ∃ Q : Law E, agrees P Q ∧ ∃ C ∈ S, r ≤ visitsMean Q A - visitsMean Q C := by
  refine ⟨move P e, symm, B ∘ e.symm, hB, ?_⟩
  rw [moved_cost,moved_cost]
  have hc : (B ∘ e.symm) ∘ e = B := by funext i; simp
  rwa [hc]

-- Algebra for the uniform lift, with weights left unnormalised.
theorem lift_weights (m : ℝ) (hm : 1 ≤ m) :
    let a := 3*(m-1)
    let b := m+2
    let d := 9*m
    let e := 3*m
    0 ≤ a ∧ a+b+d+e=16*m-1 ∧ 2*a=6*(m-1) ∧ 4*a+6*b=18*m ∧
      2*d=18*m ∧ 4*d+6*e=54*m ∧ 2*(a+d)-3*(a+b)=3*(4*m-1) := by
  dsimp
  constructor
  · linarith
  repeat' first | constructor | ring

-- sum of mono-pool twin counts and cross-pool same-device counts
theorem pool_score (d x : ℝ) (hd : d ≤ 16) (hx : x ≤ 96) :
    (3*d+x)/72 ≤ 2 ∧ ((3*d+x)/72 = 2 → d = 16 ∧ x = 96) := by
  constructor
  · linarith
  intro h
  constructor <;> linarith

-- integer constraints in the 144-request family
theorem parity_cost (c t v : ℕ) (identity : v + c = 576+t)
    (budget : 402 ≤ 576+t-c) : 114 ≤ v-288 := by omega

-- cost envelope for the layout confined to two pairs of pools
theorem robust_pool (a b d e v : ℝ)
    (ha : 0 ≤ a) (twins : 2*a+2*b+d+e=2/3)
    (withinPairs : 2+2*a-2*b-e=16/9)
    (excess : v ≤ 4-14/9+3*a+d) : v-2 ≤ 8/9 := by linarith

theorem random_pool (a b c v : ℝ)
    (ha : 0 ≤ a) (norm : a+b+c=1) (twins : 2*a+b=2/3)
    (cost : v=a*(7/4)+b*(37/16)+c*(175/64)) : v-2 ≤ 29/64 := by linarith

theorem miss_bound (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hs : x+y+z+w=3) :
    2/3 * ((x*y*z+x*y*w+x*z*w+y*z*w)/4) + 1/3*x*y*z*w ≤ 99/256 := by
  have a : x*y ≤ ((x+y)/2)^2 := by nlinarith [sq_nonneg (x-y)]
  have b : z*w ≤ ((z+w)/2)^2 := by nlinarith [sq_nonneg (z-w)]
  have ab : (x+y)*(z+w) ≤ 9/4 := by
    nlinarith [sq_nonneg (x+y-z-w), congrArg (fun t : ℝ => t^2) hs]
  have m := mul_nonneg (add_nonneg hx hy) (add_nonneg hz hw)
  have c := mul_le_mul_of_nonneg_right a (add_nonneg hz hw)
  have d := mul_le_mul_of_nonneg_right b (add_nonneg hx hy)
  have f := mul_le_mul a b (mul_nonneg hz hw) (sq_nonneg _)
  have g := mul_le_mul_of_nonneg_right ab m
  have h := congrArg (fun t : ℝ => t*((x+y)*(z+w))) hs

  linarith

theorem random_sixteen (a b v oracle : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : 4*a+b=4/3) (cost : v=2+3*a/2+b/2)
    (cases : 2+b/2 ≤ oracle ∨ 2+1/6 ≤ oracle) :
    v-oracle ≤ 1/2 := by
  rcases cases with h|h <;> linarith

theorem sample_selection (v w hv hw ε : ℝ) (a : hv ≤ hw)
    (b : v ≤ hv + ε) (c : hw ≤ w + ε) : v-w ≤ 2*ε := by linarith

-- Quantitative rigidity at four slots.
theorem step_cost (ca cb v w d e : ℝ) (h : v-w > 127/128)
    (u : d=8-2*v-ca) (l : e=2*w+cb-6) :
    d+e < 2/128+cb-ca := by linarith

theorem start_heavy (p t d : ℝ) (hp : 6*p ≥ 2-2/128-3*d)
    (ht : t+d ≤ 8/128) (hd : 0 ≤ d) : 4*t < p := by linarith

theorem propagate (a b t u e d : ℝ) (ha : a > t)
    (h : t=e+d+u) (he : 0 ≤ e) (hp : a ≤ b+d) : u < b := by linarith

theorem no_two (p t d d' heavy next cross : ℝ)
    (hp : 6*p ≥ 2-6/128-3*d) (hd : 0 ≤ d)
    (ht : t+d ≤ 8/128) (hn : d' ≤ t)
    (hh : p ≤ heavy+2*t)
    (hpair : 2*heavy ≤ 2*next+d')
    (hl : 4*next ≤ cross)
    (hu : cross ≤ 1-p+3*d) : False := by linarith

theorem must_grow (k l : ℕ) (a : 0 < k) (b : k < 4)
    (inc : k ≤ l) (even : k = l → 2 ∣ k)
    (two : k = 2 → l ≠ 2) : k < l := by
  by_contra hn
  have he : k = l := by omega
  have hh := even he
  have ht : k = 2 := by omega
  exact two ht (he.symm.trans ht)

theorem four_steps (a b c d : ℕ) (ha : 0 < a)
    (h : a < 4 → a < b) (i : b < 4 → b < c) (j : c < 4 → c < d) :
    4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c ∨ 4 ≤ d := by omega

theorem bit_split (p r d e f s v o : ℝ)
    (hp : 6*p ≥ 2-8/128-3*d) (hr : 1-p-d ≤ r)
    (he : 0 ≤ e) (ht : d+e ≤ 8/128)
    (hf : f ≤ 4*(d+e))
    (hs : s ≥ 2*p+r-3*f/4) (hv : v ≤ 4-s)
    (ho : 2-1/128 ≤ o) : v-o ≤ 127/128 := by linarith

-- Loss after adding the same perturbation to every law on a table.
theorem perturb (gap other r t : ℝ) (a : r ≤ gap) (b : -3 ≤ other)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*r-3*t ≤ (1-t)*gap+t*other := by
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left b ht]

def mates (a b : D) : ℕ :=
  if a.val / 2 = b.val / 2 ∧ a ≠ b then 1 else 0

theorem local_matching (L : E → D) (r : Route E) :
    visits L r ≤ 2 + applySix (fun x y => mates (L x) (L y)) r := by
  have h : ∀ a b c d : D, ({a,b,c,d} : Finset D).card ≤ 2 +
      (mates a b + mates a c + mates a d + mates b c + mates b d + mates c d) := by
    decide
  exact h (L (r 0)) (L (r 1)) (L (r 2)) (L (r 3))

theorem matching_bound (P : Law E) (L : E → D) :
    visitsMean P L ≤ 2 + table P (fun x y => mates (L x) (L y)) := by
  let f := fun x y => mates (L x) (L y)
  have g (i : Fin P.n) : (visits L (P.route i) : ℝ) ≤
      2 + ((applySix f (P.route i) : ℕ) : ℝ) := by
    exact_mod_cast local_matching L (P.route i)
  have h := Finset.sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (g i) (P.pos i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.norm, one_mul] at h
  exact h

theorem hedge (P : Law E) (A B : E → D) (h : score P B ≤ 2)
    (m : table P (fun x y => mates (A x) (A y)) ≤ 8/9) :
    visitsMean P A - visitsMean P B ≤ 8/9 := by
  have u := matching_bound P A
  have v := (bounds P B).2.2.1
  linarith

theorem general_mix (u x : ℝ) :
    min (u-(10-x)/4) ((6-x)/4) ≤ (u-1)/2 := by
  rcases le_total (u-(10-x)/4) ((6-x)/4) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

-- Bounds used by each alternative layout in the overlap certificates.
theorem price_bounds (P : Law E) (A L B : E → D) (s r : ℝ)
    (cost : visitsMean P L ≤ 4 - s) (opt : score P B ≤ score P A)
    (adverse : r ≤ visitsMean P L - visitsMean P B) :
    r ≤ 3/2 + score P A / 4 - s ∧ r ≤ 1 + score P A / 2 - s ∧
    r ≤ score P A - s := by
  obtain ⟨x,_,y,z⟩ := bounds P B
  constructor
  · linarith
  constructor <;> linarith

-- The weights include the stabilizer average. A zero left coefficient
-- represents an auxiliary inequality, e.g. pair-score optimality.
theorem combined (P : Law E) {n : ℕ} (w k : Fin n → ℝ)
    (u : Fin n → Fin P.n → ℝ) (r : ℝ) (pos : ∀ j, 0 ≤ w j)
    (den : 0 < ∑ j, w j * k j)
    (terms : ∀ j, k j * r ≤ ∑ i, P.w i * u j i)
    (test : ∀ i, ∑ j, w j * u j i ≤ (∑ j, w j * k j) * (9/10)) :
    r ≤ 9/10 := by
  have h := Finset.sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (terms j) (pos j))
  have t := Finset.sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (test i) (P.pos i))
  simp only [mul_sum, mul_left_comm (w _) (P.w _), ← mul_assoc (w _) (k _) r] at h
  rw [sum_comm (f := fun j i => P.w i * (w j * u j i))] at h
  rw [← sum_mul, P.norm, one_mul] at t
  simp only [mul_sum] at t
  rw [← sum_mul] at h
  exact le_of_mul_le_mul_left (le_trans h t) den

theorem triangle (L : E → D) (i j k : E) :
    collision L i j + collision L i k ≤ 1 + collision L j k := by
  simp only [collision]
  split_ifs <;> first | omega | grind

theorem split_small (η p s δ : ℝ) (h : η = 1/4000) (hp : p ≥ 1/3 - 5*η)
    (hs : s ≥ 2/3 - 9*η) (hd : δ ≤ 4*η) :
    4 - (2*p + 8/9*(s-64*η)) + 8*(δ+64*η) + 192*η - (2-η) < 1-η := by
  linarith

-- The decision in plan16 uses only the alternative's observable bound.
theorem fallback (a u : ℝ) (dual : min a u ≤ 9/10) :
    (if u ≤ 9/10 then u else a) ≤ 9/10 := by
  split
  · assumption
  · rename_i hbig
    rcases le_total a u with h|h
    · rwa [min_eq_left h] at dual
    · rw [min_eq_right h] at dual
      exact (hbig dual).elim

#print axioms fallback
#print axioms price_bounds
#print axioms combined
#print axioms triangle
#print axioms split_small
#print axioms local_matching
#print axioms matching_bound
#print axioms hedge
#print axioms general_mix
#print axioms local_cost
#print axioms bounds
#print axioms certificate
#print axioms transfer
#print axioms minimax_upper
#print axioms moved_cost
#print axioms moved_pairs
#print axioms transport_lower
#print axioms lift_weights
#print axioms pool_score
#print axioms parity_cost
#print axioms robust_pool
#print axioms random_pool
#print axioms miss_bound
#print axioms random_sixteen
#print axioms sample_selection
#print axioms step_cost
#print axioms start_heavy
#print axioms propagate
#print axioms no_two
#print axioms must_grow
#print axioms four_steps
#print axioms bit_split
#print axioms perturb

-- Appendix H. Labelled triples as a strictly richer observation.
section
variable [DecidableEq E] [Fintype E]
def part (r : Route E) (i : Fin 4) : Finset E :=
  match i with
  | 0 => {r 1, r 2, r 3}
  | 1 => {r 0, r 2, r 3}
  | 2 => {r 0, r 1, r 3}
  | 3 => {r 0, r 1, r 2}

def mass3 (P : Law E) (s : Finset E) : ℝ :=
  ∑ j, P.w j * ∑ i : Fin 4, if part (P.route j) i = s then (1:ℝ) else 0

def rebate (a : Finset D) : ℕ := if a.card = 1 then 3 else if a.card = 2 then 2 else 0
def paid (L : E → D) (r : Route E) : ℕ :=
  ∑ i : Fin 4, rebate ((part r i).image L)

noncomputable def proxy (M : Finset E → ℝ) (L : E → D) : ℝ :=
  4 - (∑ s, M s * (rebate (s.image L) : ℝ)) / 4

theorem expand3 (P : Law E) (L : E → D) :
    proxy (mass3 P) L = 4 - (∑ j, P.w j * (paid L (P.route j) : ℝ))/4 := by
  unfold proxy mass3
  simp only [sum_mul]
  rw [sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, sum_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp [paid,ite_mul]

omit [Fintype E] in
theorem local3 (L : E → D) (r : Route E) :
    16 ≤ 4*visits L r + paid L r ∧ 4*visits L r + paid L r ≤ 17 := by
  have h : ∀ a b c d : D, let t := 4*({a,b,c,d} : Finset D).card +
      (rebate {b,c,d} + rebate {a,c,d} + rebate {a,b,d} + rebate {a,b,c})
      ; 16 ≤ t ∧ t ≤ 17 := by decide
  simpa [paid,visits,Fin.sum_univ_four,part,add_assoc] using h (L (r 0)) (L (r 1)) (L (r 2)) (L (r 3))

theorem sandwich3 (P : Law E) (L : E → D) :
    proxy (mass3 P) L ≤ visitsMean P L ∧ visitsMean P L ≤ proxy (mass3 P) L + 1/4 := by
  rw [expand3]
  let v (j : Fin P.n) : ℝ := visits L (P.route j)
  let a (j : Fin P.n) : ℝ := paid L (P.route j)
  have h (j : Fin P.n) : 16 ≤ 4*v j+a j ∧ 4*v j+a j ≤ 17 := by
    unfold v a
    exact_mod_cast local3 L (P.route j)
  have x := Finset.sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i).1 (P.pos i))
  have y := Finset.sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (P.pos i))
  simp only [mul_add, mul_left_comm (P.w _) (4 : ℝ), sum_add_distrib, ← mul_sum,
    ← sum_mul, P.norm, one_mul] at x y
  unfold v a at x y
  unfold visitsMean
  constructor <;> linarith

theorem approx3 (P : Law E) (L B : E → D) (δ : ℝ)
    (h : proxy (mass3 P) L ≤ proxy (mass3 P) B + δ) :
    visitsMean P L - visitsMean P B ≤ 1/4+δ := by
  linarith [(sandwich3 P L).2,(sandwich3 P B).1]

theorem upper3 (F : Finset (E → D)) (hne : F.Nonempty) (M : Finset E → ℝ) :
    ∃ L ∈ F, ∀ P : Law E, mass3 P = M → ∀ B ∈ F, visitsMean P L - visitsMean P B ≤ 1/4 := by
  obtain ⟨L,hL,hmin⟩ := F.exists_min_image (proxy M) hne
  refine ⟨L,hL,?_⟩
  intro P hp B hb
  have t := hmin B hb
  rw [← hp] at t
  simpa using approx3 P L B 0 (by simpa using t)

#print axioms expand3
#print axioms local3
#print axioms sandwich3
#print axioms approx3
#print axioms upper3

theorem random3 {n : ℕ} (P : Law E) (B : E → D) (L : Fin n → E → D)
    (w : Fin n → ℝ) (pos : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (δ : ℝ)
    (h : ∑ i, w i * proxy (mass3 P) (L i) ≤ proxy (mass3 P) B + δ) :
    (∑ i, w i * visitsMean P (L i)) - visitsMean P B ≤ 1/4+δ := by
  have x := Finset.sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sandwich3 P (L i)).2 (pos i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, norm, one_mul] at x
  linarith [(sandwich3 P B).1]

-- At occupancy n the zero-hit majorant gives the stated remainder.
theorem coefficient3 (n : ℕ) (h : n ≤ 4) :
    4*(if n=0 then 0 else 1) + 4*n.choose 2 =
      4*n + 3*n.choose 3 + (if n=3 then 1 else 0) := by
  have v : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases v with t|t|t|t|t <;> subst n <;> decide

#print axioms random3
#print axioms coefficient3
end

end Experts
