import Std

namespace Weighted
set_option maxHeartbeats 1000000
-- One device, with a the number of twin pairs and b,c,d the
-- counts at weights 95,6,66. A block within one half with a single
-- twin contains a diagonal pair. A split block has at least 3 cross pairs.
theorem block (a b c d : Nat) (h : a+b+c+d=6) (ha : a ≤ 2)
    (split : d=0 ∨ 3≤d) (two : a=2 → b=4 ∨ c=4 ∨ d=4) (one : d=0 → a=1 → 1≤c) :
    (a=2 ∧ b=4 ∧ 175*a+95*b+6*c+66*d=730) ∨
      175*a+95*b+6*c+66*d≤614 := by omega

theorem nonaxis (count sum : Nat) (h : count ≤ 2)
    (hh : sum ≤ 730*count+614*(4-count)) : sum ≤ 2688 := by omega

def target : List Nat := [1,1,2,2,3,3,2,3,0,0,0,0,2,3,1,1]
def price (i j : Nat) : Nat :=
  if i/8 != j/8 then 66 else if i/2 == j/2 then 175
  else if (i/2 ^^^ j/2)==3 then 6 else 95

theorem target_ok : target.length=16 ∧
    ((List.range 4).all fun k => (target.filter (· == k)).length == 4) = true ∧
    ((List.range 16).all fun i => ((List.range 16).map fun j =>
       if i=j then 0 else price i j).sum == 1095) = true := by decide

-- A weighted dual list is checked pointwise on route costs. Sum the
-- resulting bounds over an arbitrary sequence of requests.
theorem aggregate (xs : List Nat) (v w p : Nat → Nat) (d : Nat)
    (h : ∀ i ∈ xs, d * v i ≤ d * w i + p i) :
    d * (xs.map v).sum ≤ d * (xs.map w).sum + (xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have x := h i (by simp)
    have y := ih (by intro j hj; exact h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem finish (a b c t : Nat) (ha : a ≤ 4181*t)
    (hc : c ≤ 2688*t) (hb : 4*1460*t ≤ b+c) :
    365*a ≤ 365*b+264*(1460*t) := by omega

theorem axes (a b t : Nat) (ha : a ≤ b+1056*t) :
    365*a ≤ 365*b+264*(1460*t) := by omega

def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def edgePrice (t k : Nat) (e : Nat × Nat) : Int :=
  if t < 4 then if t = e.1 ∨ t = e.2 then 1 else 0
  else 1 - (if k = (t-4)/6 ∨ 5-k = (t-4)/6 then 1 else 0) -
       (if k = (t-4)%6 then 1 else 0)

def localTest (t mask : Nat) : Bool :=
  let k := ((List.range 4).filter (fun i => mask.testBit i)).length
  let total := (edges.zipIdx.map fun (e,j) =>
    if mask.testBit e.1 && mask.testBit e.2 then edgePrice t j e else 0).sum
  decide (total ≤ (↑(k-1) : Int))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem all_prices : ((List.range 22).all fun t =>
    (List.range 16).all (localTest t)) = true := by decide

def log : List (Nat × Nat) :=
  [(15,24),(195,8),(4369,12),(8721,12),(33825,12),(18465,12),(17426,12),
   (34834,12),(8482,12),(4642,12),(60,8),(4420,6),(8516,6),(8772,6),
   (17476,3),(34884,3),(4740,6),(33924,9),(18564,9),(4680,6),(17480,9),
   (34888,9),(4488,6),(8584,6),(8840,6),(33928,3),(18568,3),(240,24),
   (3840,24),(49920,8),(15360,8),(61440,24)]
def counts (i j : Nat) : Nat :=
  (log.map fun (s,w) => if s.testBit i && s.testBit j then w else 0).sum
def expected (i j : Nat) : Nat :=
  if i == j then 80 else if i/8 != j/8 then 12 else if i/2 == j/2 then 32
  else if (i/2 ^^^ j/2)==3 then 8 else 24
def charge (L : List Nat) : Nat :=
  (log.map fun (s,w) => w * (L.filter (fun g => g &&& s != 0)).length).sum

set_option maxHeartbeats 12000000 in
theorem tight_log :
    (log.map Prod.snd).sum = 320 ∧
    (log.all fun (s,w) => s < 65536 && w > 0 &&
        ((List.range 16).filter (fun i => s.testBit i)).length == 4) = true ∧
    ((List.range 16).all fun i => (List.range 16).all fun j =>
        counts i j == expected i j) = true ∧
    charge [15,240,3840,61440] = 928 ∧ charge [51,204,13056,52224] = 640 := by
  decide

theorem cutoff (c v w : Nat) (hc : c ≤ 136) (hv : v ≤ 232) (hw : 320 ≤ w+c) :
    v ≤ w+48 := by omega

#print axioms tight_log
#print axioms cutoff
#print axioms all_prices
#print axioms block
#print axioms nonaxis
#print axioms target_ok
#print axioms aggregate
#print axioms finish
#print axioms axes
end Weighted
