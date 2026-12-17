import Std
namespace Pools
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- Entries are the four indices in successive pools. Witnesses use the
-- transpositions and 4-cycles on the left and their coset on the right.
def odd : List (List Nat) :=
  [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[1,2,3,0],[1,3,0,2],
   [2,0,3,1],[2,1,0,3],[2,3,1,0],[3,0,1,2],[3,1,2,0],[3,2,0,1]]
def even := odd.map fun r => [r[1]!,r[0]!,r[2]!,r[3]!]
def four := List.range 4
def two := List.range 2
def shifted (swap : Bool) (i : Nat) := if swap && i<2 then 1-i else i
def paired (v : List Nat) := v.length == 4 &&
  four.all fun i => let k := (v.filter (· == i)).length; k==0 || k==2

def valid (book : List (List Nat)) (swap : Bool) : Bool :=
  book.length == 12 &&
  book.all (fun r => r.length==4 && r.eraseDups.length==4 && r.all (· < 4) &&
    paired (four.map fun i => r[i]! ^^^ shifted swap i)) &&
  four.all fun i => four.all fun j => i==j || (
    (four.all fun a => (a ^^^ shifted swap i) != (a ^^^ shifted swap j)) &&
    four.all fun a => four.all fun b =>
      (book.filter (fun r => r[i]! == a && r[j]! == b)).length == (if a==b then 0 else 1))

def bits (k i : Nat) := (k >>> i) % 2
def endpoints (p t : Nat) := (List.range 16).filter fun k =>
    (((four.filter (· != t)).map (bits k)).sum % 2) == p

theorem codes : valid odd false = true ∧ valid even true = true := by decide

theorem bitChoices : ((List.range 5).all fun t => two.all fun p =>
    (endpoints p t).length == 8 &&
    four.all fun i => four.all fun j => i==j ||
      two.all fun a => two.all fun b =>
        ((endpoints p t).filter fun k => bits k i == a && bits k j == b).length == 2) = true := by
  decide

-- For a device confined to two pools, a triple or quadruple can
-- contribute at most the correction of its whole half.
def corr (z : Nat) := if z=4 then 3 else if z=3 then 1 else 0
def pairs (z : Nat) := z*(z-1)/2

theorem halves (x y : Nat) (h : x+y=4) :
    corr x+corr y+2 ≤ pairs x+pairs y := by
  have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl
  all_goals
    have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
    rcases b with rfl|rfl|rfl|rfl|rfl <;> first | omega | decide

theorem fuse (x y : Nat) (h : x+y≤4) : corr x+corr y ≤ corr (x+y) := by
  unfold corr
  repeat' first | split | omega

#print axioms codes
#print axioms bitChoices
#print axioms halves
#print axioms fuse
end Pools
