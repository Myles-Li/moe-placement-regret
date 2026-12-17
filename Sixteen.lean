import Std

namespace Sixteen
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
-- Bit i denotes expert i. Each entry of a log is one request.
def log0 : List Nat := [15, 240, 3840, 61440, 15, 240, 3840, 61440, 4369, 8721, 4386, 8738, 17441, 34849, 17426, 34834, 8516, 4676, 8584, 4744, 33924, 18564, 33864, 18504]
def best0 : List Nat := [51, 204, 13056, 52224]
def log1 : List Nat := [15, 240, 13056, 52224, 15, 240, 13056, 52224, 1297, 2577, 1314, 2594, 20513, 40993, 20498, 40978, 2372, 1604, 2440, 1672, 36996, 24708, 36936, 24648]
def best1 : List Nat := [51, 204, 3840, 61440]
def log2 : List Nat := [51, 204, 3840, 61440, 51, 204, 3840, 61440, 4357, 8709, 4362, 8714, 17417, 34825, 17414, 34822, 8528, 4688, 8608, 4768, 33936, 18576, 33888, 18528]
def best2 : List Nat := [15, 240, 13056, 52224]
def log3 : List Nat := [51, 204, 13056, 52224, 51, 204, 13056, 52224, 1285, 2565, 1290, 2570, 20489, 40969, 20486, 40966, 2384, 1616, 2464, 1696, 37008, 24720, 36960, 24672]
def best3 : List Nat := [15, 240, 3840, 61440]

def bit (i : Nat) : Nat := 2^i
def four (a b c d : Nat) := bit a + bit b + bit c + bit d
def Good (g : Nat) := ∃ a b c d : Nat, a<b ∧ b<c ∧ c<d ∧ d<16 ∧ g=four a b c d
def hits (p : List Nat) (g : Nat) : Nat := (p.filter fun r => r &&& g != 0).length
def both (p : List Nat) (i j : Nat) : Nat :=
  (p.filter fun r => (r &&& bit i != 0) && (r &&& bit j != 0)).length
def weight (i j : Nat) := if i/8 != j/8 then 1 else if (i/2 ^^^ j/2)==3 then 0 else 2
def value (p l : List Nat) := (l.map (hits p)).sum
def legal (g : Nat) := g < 65536 && ((List.range 16).filter (fun i => g &&& bit i != 0)).length == 4
def layout (l : List Nat) := l.length == 4 && l.all legal &&
  (List.range 16).all (fun i => (l.filter (fun g => g &&& bit i != 0)).length == 1)
def check (p l : List Nat) := p.length == 24 && p.all legal && layout l && value p l == 48 &&
  (List.range 16).all fun i => hits p (bit i) == 6 &&
   (List.range 16).all fun j => i >= j || both p i j == weight i j

theorem inputs : check log0 best0 ∧ check log1 best1 ∧ check log2 best2 ∧ check log3 best3 := by
  decide

def line (s g : Nat) : Bool := g == 15*s || g == 240*s
def col (s g : Nat) : Bool := g == 51*s || g == 204*s

def groupTest (p : List Nat) (g : Nat) (x y : Bool) : Bool :=
  16 ≤ hits p g || (if x then col 1 g else line 1 g) ||
    (if y then col 256 g else line 256 g)

def tests (g : Nat) : Bool :=
  groupTest log0 g true true && groupTest log1 g true false &&
  groupTest log2 g false true && groupTest log3 g false false

def upto (n : Nat) (f : Nat → Bool) := (List.range n).all f
def slice (d : Nat) := upto d fun c => upto c fun b => upto b fun a => tests (four a b c d)

theorem s0 : slice 0 = true := by decide
theorem s1 : slice 1 = true := by decide
theorem s2 : slice 2 = true := by decide
theorem s3 : slice 3 = true := by decide
theorem s4 : slice 4 = true := by decide
theorem s5 : slice 5 = true := by decide
theorem s6 : slice 6 = true := by decide
theorem s7 : slice 7 = true := by decide
theorem s8 : slice 8 = true := by decide
theorem s9 : slice 9 = true := by decide
theorem s10 : slice 10 = true := by decide
theorem s11 : slice 11 = true := by decide
theorem s12 : slice 12 = true := by decide
theorem s13 : slice 13 = true := by decide
theorem s14 : slice 14 = true := by decide
theorem s15 : slice 15 = true := by decide

theorem slices : upto 16 slice = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat).all slice = true
  simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem tested (g : Nat) (hg : Good g) : tests g = true := by
  obtain ⟨a,b,c,d,h1,h2,h3,h4,rfl⟩ := hg
  have hh := slices
  simp only [slice, upto, List.all_eq_true, List.mem_range] at hh
  exact hh d h4 c h3 b h2 a h1

def chosen (x y : Bool) := if x then (if y then log0 else log1) else (if y then log2 else log3)
def alt (x y : Bool) := if x then (if y then best0 else best1) else (if y then best2 else best3)

theorem overlap (s g h : Nat) (hs : s=1 ∨ s=256) (a : line s g = true)
    (b : col s h = true) : g ≠ h ∧ g &&& h ≠ 0 := by
  simp [line] at a
  simp [col] at b
  rcases hs with rfl|rfl <;> rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> decide

def prefer (l : List Nat) (s : Nat) := l.any (line s)
def Admissible (l : List Nat) :=
  l.length=4 ∧ (∀ g ∈ l, Good g) ∧ (∀ g ∈ l, ∀ h ∈ l, g ≠ h → g &&& h = 0)

theorem avoid {l : List Nat} (hl : Admissible l) {g : Nat} (hg : g ∈ l)
    (s : Nat) (hs : s=1 ∨ s=256) :
    (if prefer l s then col s g else line s g) = false := by
  split
  · next h =>
      obtain ⟨u,hu,ha⟩ := List.any_eq_true.mp h
      cases e : col s g with
      | false => rfl
      | true =>
        obtain ⟨ne,nz⟩ := overlap s u g hs ha e
        exact False.elim (nz (hl.2.2 u hu g hg ne))
  · next h =>
      cases e : line s g with
      | false => rfl
      | true => exact False.elim (h (List.any_eq_true.mpr ⟨g,hg,e⟩))

theorem safe (l : List Nat) (hl : Admissible l) (g : Nat) (hg : g ∈ l) :
    16 ≤ hits (chosen (prefer l 1) (prefer l 256)) g := by
  have h := tested g (hl.2.1 g hg)
  have a := avoid hl hg 1 (.inl rfl)
  have b := avoid hl hg 256 (.inr rfl)
  cases x : prefer l 1 <;> cases y : prefer l 256 <;>
    simp [tests,groupTest,chosen,x,y] at a b h ⊢ <;> simp [a,b] at h <;> simp_all

theorem addHits (l p : List Nat) (h : ∀ g ∈ l, 16 ≤ hits p g) :
    16*l.length ≤ value p l := by
  induction l with
  | nil => simp [value]
  | cons g t ih =>
    have a := h g (by simp)
    have b := ih (by intro i hi; exact h i (by simp [hi]))
    simp [value] at b ⊢
    omega

theorem lower (l : List Nat) (hl : Admissible l) :
    ∃ x y : Bool, check (chosen x y) (alt x y) = true ∧
      value (chosen x y) (alt x y) + 16 ≤ value (chosen x y) l := by
  have chk : ∀ x y : Bool, check (chosen x y) (alt x y) = true ∧
      value (chosen x y) (alt x y) = 48 := by
    intro x y
    cases x <;> cases y <;> decide
  refine ⟨prefer l 1, prefer l 256, (chk _ _).1, ?_⟩
  rw [(chk _ _).2]
  have h := addHits l _ (safe l hl)
  rw [hl.1] at h
  exact h

#print axioms inputs
#print axioms slices
#print axioms lower
end Sixteen
