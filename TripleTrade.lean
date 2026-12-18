import Std

namespace TripleTrade
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

-- Two parity classes from the eight-expert example of MoEAtlas D.5.4.
-- Bits 2i and 2i+1 are the two experts of pair i.
def even : List Nat := [85,90,102,105,150,153,165,170]
def odd : List Nat := [86,89,101,106,149,154,166,169]
def book (p : Bool) := if p then odd else even
def size (a : Nat) := ((List.range 8).filter (fun i => a.testBit i)).length
def occurs (p : Bool) (s : Nat) :=
  ((book p).filter fun r => r &&& s == s).length
def hit (p : Bool) (s : Nat) :=
  ((book p).filter fun r => r &&& s != 0).length

theorem inputs :
    (([false,true].all fun p => (book p).length == 8 &&
      (book p).all fun a => a < 256 && size a == 4) = true) ∧
    ((List.range 256).all fun s => size s > 3 ||
      occurs false s == occurs true s) = true := by decide

def test (a : Nat) : Bool :=
  let k := size a
  k > 4 || (7*k ≤ 4*hit false a && 7*k ≤ 4*hit true a &&
    15*k ≤ 4*(hit false a + hit true a) &&
    (2*k ≤ hit false a || even.contains a) &&
    (2*k ≤ hit true a || odd.contains a))

theorem prices : ((List.range 256).all test) = true := by decide

theorem overlap :
    (even.all fun a => odd.all fun b => a &&& b != 0) = true := by decide

def cost (p : Bool) (xs : List Nat) := (xs.map (hit p)).sum
def slots (xs : List Nat) := (xs.map size).sum
def Small (xs : List Nat) := ∀ x ∈ xs, x < 256 ∧ size x ≤ 4

theorem block (x : Nat) (hx : x < 256) (k : size x ≤ 4) :
    7*size x ≤ 4*hit false x ∧ 7*size x ≤ 4*hit true x ∧
    15*size x ≤ 4*(hit false x + hit true x) ∧
    (∀ p, 2*size x ≤ hit p x ∨ x ∈ book p) := by
  have h := List.all_eq_true.mp prices x (List.mem_range.mpr hx)
  simp [and_assoc,test,show ¬size x > 4 by omega] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro p
  cases p
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem totals (xs : List Nat) (h : Small xs) :
    7*slots xs ≤ 4*cost false xs ∧ 7*slots xs ≤ 4*cost true xs ∧
    15*slots xs ≤ 4*(cost false xs+cost true xs) ∧
    (∀ p, 2*slots xs ≤ cost p xs ∨ ∃ x ∈ xs, x ∈ book p) := by
  induction xs with
  | nil => simp [slots,cost]
  | cons x xs ih =>
    have h0 := h x (by simp)
    obtain ⟨u,v,w,m⟩ := block x h0.1 h0.2
    obtain ⟨a,b,c,d⟩ := ih (fun t ht => h t (by simp [ht]))
    simp only [slots,cost,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,by omega,by omega,?_⟩
    intro p
    rcases m p with g|g
    · rcases d p with j|⟨t,ht,ht'⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨t,by simp [ht],ht'⟩
    · exact Or.inr ⟨x,by simp,g⟩

structure Pool (xs : List Nat) : Prop where
  small : Small xs
  eight : slots xs = 8
  disjoint : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a &&& b = 0

theorem separated : (even.all fun a => !odd.contains a) = true := by decide

theorem attack (xs : List Nat) (h : Pool xs) : ∃ p, 16 ≤ cost p xs := by
  obtain ⟨_,_,_,d⟩ := totals xs h.small
  have n := h.eight
  rcases d false with u|⟨a,ha,ha'⟩
  · exact ⟨false,by omega⟩
  rcases d true with v|⟨b,hb,hb'⟩
  · exact ⟨true,by omega⟩
  change a ∈ even at ha'
  change b ∈ odd at hb'
  have neq : a ≠ b := by
    intro e
    subst b
    have t := List.all_eq_true.mp separated a ha'
    simp [hb'] at t
  have ov := List.all_eq_true.mp (List.all_eq_true.mp overlap a ha') b hb'
  simp [h.disjoint a ha b hb neq] at ov

def axis (p : Bool) := if p then [86,169] else [85,170]
def good (p : Bool) : Bool :=
  (axis p).length == 2 && ((axis p).all fun x => size x == 4) &&
  ((List.range 8).all fun i => ((axis p).filter fun x => x.testBit i).length == 1) &&
  cost p (axis p) == 14 && cost (!p) (axis p) == 16
theorem oracle (p : Bool) : good p = true := by cases p <;> decide

theorem lower (xs ys : List Nat) (x : Pool xs) (y : Pool ys) :
    ∃ p q, cost p (axis p) + cost q (axis q) + 4 ≤ cost p xs + cost q ys := by
  obtain ⟨p,hp⟩ := attack xs x
  obtain ⟨q,hq⟩ := attack ys y
  have t (u : Bool) : cost u (axis u) = 14 := by cases u <;> decide
  exact ⟨p,q,by rw [t,t]; omega⟩

-- A triple either lies inside a single pool or has count zero.
-- Two masks encode the parts of the triple in the respective pools.
abbrev Observation := Nat → Nat → Nat
def entry (p : Bool) (a : Nat) : Nat :=
  if a < 256 ∧ size a = 3 then occurs p a else 0
def table (p q : Bool) : Observation := fun a b =>
  (if b = 0 then entry p a else 0) + (if a = 0 then entry q b else 0)

theorem same (p q : Bool) : table p q = table false false := by
  have step (r : Bool) (s : Nat) : entry r s = entry false s := by
    unfold entry
    split
    · rename_i h
      have t := List.all_eq_true.mp inputs.2 s (List.mem_range.mpr h.1)
      simp [h.2] at t
      cases r
      · rfl
      · exact t.symm
    · rfl
  funext a b
  simp only [table,step p a,step q b]

-- Every balanced layout yields two such restrictions. The conclusion
-- even holds without requiring their corresponding block sizes to sum to four.
abbrev Output := List Nat × List Nat
theorem every_rule (rule : Observation → Output)
    (valid : ∀ M, Pool (rule M).1 ∧ Pool (rule M).2) :
    ∃ p q, good p = true ∧ good q = true ∧
      cost p (axis p) + cost q (axis q) + 4 ≤
        cost p (rule (table p q)).1 + cost q (rule (table p q)).2 := by
  obtain ⟨x,y⟩ := valid (table false false)
  obtain ⟨p,q,h⟩ := lower _ _ x y
  refine ⟨p,q,oracle p,oracle q,?_⟩
  rw [same p q]
  exact h

theorem both_phases (xs : List Nat) (h : Pool xs) :
    14 ≤ cost false xs ∧ 14 ≤ cost true xs ∧ 30 ≤ cost false xs + cost true xs := by
  obtain ⟨a,b,c,_⟩ := totals xs h.small
  have t := h.eight
  omega

def oriented (a : Nat) := [a,255-a]
def onRoute (s : Nat) (xs : List Nat) := (xs.filter fun a => a &&& s != 0).length
theorem hedge :
    ((even ++ odd).all fun s =>
      ((even ++ odd).map fun a => onRoute s (oriented a)).sum == 30) = true := by decide

#print axioms same
#print axioms every_rule
#print axioms both_phases
#print axioms hedge
#print axioms inputs
#print axioms prices
#print axioms overlap
#print axioms block
#print axioms totals
#print axioms attack
#print axioms oracle
#print axioms lower
end TripleTrade
