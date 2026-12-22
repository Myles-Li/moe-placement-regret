import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/- Appendix J. Store a canonical route with its largest ID first. -/
namespace RoutePacking

def valid : ℕ → ℕ → List ℕ → Prop
  | _, 0, [] => True
  | n, k+1, x :: xs => x < n ∧ valid x k xs
  | _, _, _ => False

def rank : ℕ → List ℕ → ℕ
  | k+1, x :: xs => x.choose (k+1) + rank k xs
  | _, _ => 0

def pick (n k u : ℕ) := Nat.findGreatest (fun x => x.choose (k+1) ≤ u) n

def unrank : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | n, k+1, u =>
    let x := pick n k u
    x :: unrank x k (u - x.choose (k+1))

theorem interval {n k u : ℕ} (hu : u < n.choose (k+1)) :
    pick n k u < n ∧ (pick n k u).choose (k+1) ≤ u ∧
    u < (pick n k u + 1).choose (k+1) := by
  have lower : (pick n k u).choose (k+1) ≤ u :=
    Nat.findGreatest_spec (P := fun z => z.choose (k+1) ≤ u) (Nat.zero_le n)
      (by simp)
  have small : pick n k u < n := by
    by_contra! h
    exact hu.not_ge ((Nat.choose_le_choose _ h).trans lower)
  refine ⟨small, lower, ?_⟩
  by_contra! h
  exact (Nat.lt_irrefl (pick n k u))
    (Nat.le_findGreatest (P := fun z => z.choose (k+1) ≤ u) small h)

theorem rank_bound {n k : ℕ} {xs : List ℕ} (h : valid n k xs) :
    rank k xs < n.choose k := by
  induction k generalizing n xs with
  | zero => cases xs <;> simp_all [valid, rank]
  | succ k ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      simp only [valid] at h
      apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show x+1 ≤ n from h.1))
      rw [Nat.choose_succ_succ', rank]
      have := ih h.2
      omega

theorem from_rank {n k : ℕ} {xs : List ℕ} (h : valid n k xs) :
    unrank n k (rank k xs) = xs := by
  induction k generalizing n xs with
  | zero => cases xs <;> simp_all [valid, unrank]
  | succ k ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      have hp := (interval (rank_bound h)).2.1
      simp only [valid] at h
      have eq : pick n k (rank (k+1) (x :: xs)) = x := by
        apply Nat.le_antisymm
        · by_contra! hlt
          have := (Nat.choose_le_choose _ hlt).trans hp
          rw [Nat.choose_succ_succ, rank, Nat.succ_eq_add_one] at this
          have := rank_bound h.2
          omega
        · apply Nat.le_findGreatest (P := fun z => z.choose (k+1) ≤ rank (k+1) (x :: xs))
          · exact h.1.le
          · rw [rank]
            omega
      simp only [unrank, eq]
      rw [rank, Nat.add_sub_cancel_left, ih h.2]

theorem from_index {n k u : ℕ} (h : u < n.choose k) :
    valid n k (unrank n k u) ∧ rank k (unrank n k u) = u := by
  induction k generalizing n u with
  | zero =>
    rw [Nat.choose_zero_right] at h
    simp [unrank, valid, rank, show u = 0 by omega]
  | succ k ih =>
    obtain ⟨lt, lo, hi⟩ := interval h
    rw [Nat.choose_succ_succ'] at hi
    have hr : u - (pick n k u).choose (k+1) < (pick n k u).choose k := by omega
    obtain ⟨hv, he⟩ := ih hr
    simp only [unrank, valid, rank, hv, he, lt, Nat.add_sub_of_le lo, and_self]

theorem count : Nat.choose 64 4 = 635376 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem widths : 2^19 < (635376 : ℕ) ∧ (635376 : ℕ) ≤ 2^20 ∧
    256^4934 < (635376 : ℕ)^2048 ∧ (635376 : ℕ)^2048 ≤ 256^4935 := by
  decide +kernel

abbrev Route := {xs : List ℕ // valid 64 4 xs}

def indexEquiv : Route ≃ Fin 635376 where
  toFun r := ⟨rank 4 r.val, count ▸ rank_bound r.property⟩
  invFun u := ⟨unrank 64 4 u.val, (from_index (count.symm ▸ u.isLt : u.val < Nat.choose 64 4)).1⟩
  left_inv r := Subtype.ext (from_rank r.property)
  right_inv u := Fin.ext (from_index (count.symm ▸ u.isLt : u.val < Nat.choose 64 4)).2

theorem capacity {t b w : ℕ} {f : (Fin t → Route) → (Fin w → Fin b)}
    (hf : Function.Injective f) : 635376^t ≤ b^w := by
  let g := fun u : Fin t → Fin 635376 => f (fun i => indexEquiv.symm (u i))
  have ig : Function.Injective g := by
    intro x y h
    funext i
    exact indexEquiv.symm.injective (congrFun (hf h) i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective g ig

theorem bits {w : ℕ} {f : (Fin 1 → Route) → (Fin w → Fin 2)}
    (hf : Function.Injective f) : 20 ≤ w := by
  by_contra! h
  have lim := (capacity hf).trans (Nat.pow_le_pow_right (by decide) (show w ≤ 19 by omega))
  rw [pow_one] at lim
  exact widths.1.not_ge lim

set_option exponentiation.threshold 5000 in
theorem bytes {w : ℕ} {f : (Fin 2048 → Route) → (Fin w → Fin 256)}
    (hf : Function.Injective f) : 4935 ≤ w := by
  by_contra! h
  exact widths.2.2.1.not_ge ((capacity hf).trans
    (Nat.pow_le_pow_right (by decide) (show w ≤ 4934 by omega)))

/- Least significant digit first at both the route and byte layers. -/
def roll (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * roll b xs

def digits (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, u => u % b :: digits b n (u / b)

theorem roll_lt {b : ℕ} (_h : 0 < b) {xs : List ℕ} (hx : ∀ x ∈ xs, x < b) :
    roll b xs < b ^ xs.length := by
  induction xs with
  | nil => simp [roll]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    rw [roll, List.length_cons, pow_succ']
    have step := Nat.mul_le_mul_left b (show roll b xs + 1 ≤ b^xs.length from ih hx.2)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega

theorem split_roll {b : ℕ} (h : 0 < b) {xs : List ℕ} (hx : ∀ x ∈ xs, x < b) :
    digits b xs.length (roll b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    rw [List.length_cons, roll, digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1,
      Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hx.1, zero_add, ih hx.2]

theorem roll_split {b : ℕ} (h : 0 < b) {u n : ℕ} (hu : u < b^n) :
    roll b (digits b n u) = u := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero] at hu
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)).symm
  | succ n ih =>
    rw [pow_succ] at hu
    rw [digits, roll, ih ((Nat.div_lt_iff_lt_mul h).mpr hu), Nat.mod_add_div]

theorem digit_format {b : ℕ} (h : 0 < b) (n u : ℕ) :
    (digits b n u).length = n ∧ ∀ x ∈ digits b n u, x < b := by
  induction n generalizing u with
  | zero => simp [digits]
  | succ n ih =>
    obtain ⟨he, hv⟩ := ih (u / b)
    simp [digits, he, Nat.mod_lt _ h]
    exact hv

def pack (b w : ℕ) (xs : List Route) : List ℕ :=
  digits 256 w (roll b (xs.map (fun x => (indexEquiv x).val)))

def readBack (b t : ℕ) (buf : List ℕ) : List (List ℕ) :=
  (digits b t (roll 256 buf)).map (unrank 64 4)

theorem roundtrip {b w : ℕ} (xs : List Route) (hb : 635376 ≤ b)
    (hw : b^xs.length ≤ 256^w) :
    (pack b w xs).length = w ∧ (∀ x ∈ pack b w xs, x < 256) ∧
    readBack b xs.length (pack b w xs) = xs.map Subtype.val := by
  let ys := xs.map (fun x => (indexEquiv x).val)
  have pos : 0 < b := by omega
  have bounds : ∀ y ∈ ys, y < b := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact lt_of_lt_of_le (indexEquiv z).isLt hb
  have len : ys.length = xs.length := List.length_map _
  have small := roll_lt pos bounds
  rw [len] at small
  have fmt := digit_format (b := 256) (by decide) w (roll b ys)
  refine ⟨fmt.1, fmt.2, ?_⟩
  have inv := split_roll pos bounds
  rw [len] at inv
  change (digits b xs.length (roll 256 (digits 256 w (roll b ys)))).map _ = _
  rw [roll_split (by decide) (lt_of_lt_of_le small hw), inv]
  unfold ys
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => from_rank x.property)

theorem paired (xs : List Route) (h : xs.length = 2) :
    readBack (2^20) 2 (pack (2^20) 5 xs) = xs.map Subtype.val := by
  have cap : (2^20 : ℕ)^xs.length ≤ 256^5 := by rw [h]; decide
  simpa only [h] using (roundtrip xs widths.2.1 cap).2.2

theorem block (xs : List Route) (h : xs.length = 2048) :
    readBack 635376 2048 (pack 635376 4935 xs) = xs.map Subtype.val := by
  have cap : 635376^xs.length ≤ (256 : ℕ)^4935 := by
    rw [h]
    exact widths.2.2.2
  simpa only [h] using (roundtrip xs le_rfl cap).2.2

theorem preserved {α : Type} (score : List (List ℕ) → α)
    {b w : ℕ} (xs : List Route) (hb : 635376 ≤ b) (hw : b^xs.length ≤ 256^w) :
    score (readBack b xs.length (pack b w xs)) = score (xs.map Subtype.val) :=
  congrArg score (roundtrip xs hb hw).2.2


/- A histogram is a descending list of ranks, repetitions allowed.
   Here m is the largest permitted rank, not the alphabet size. -/
def weak : ℕ → ℕ → List ℕ → Prop
  | _, 0, [] => True
  | m, k+1, x :: xs => x ≤ m ∧ weak x k xs
  | _, _, _ => False

def liftRanks : ℕ → List ℕ → List ℕ
  | k+1, x :: xs => (x+k) :: liftRanks k xs
  | _, _ => []

def dropOffsets : ℕ → List ℕ → List ℕ
  | k+1, x :: xs => (x-k) :: dropOffsets k xs
  | _, _ => []

theorem lift_ok {m k : ℕ} {xs : List ℕ} (h : weak m k xs) :
    valid (m+k) k (liftRanks k xs) ∧ dropOffsets k (liftRanks k xs) = xs := by
  induction k generalizing m xs with
  | zero => cases xs <;> simp_all [weak, liftRanks, valid, dropOffsets]
  | succ k ih =>
    cases xs with
    | nil => simp [weak] at h
    | cons x xs =>
      simp only [weak] at h
      obtain ⟨hv, he⟩ := ih h.2
      simp only [liftRanks, valid, dropOffsets, hv, he, Nat.add_sub_cancel, and_true]
      omega

theorem drop_ok {m k : ℕ} {xs : List ℕ} (h : valid (m+k) k xs) :
    weak m k (dropOffsets k xs) ∧ liftRanks k (dropOffsets k xs) = xs := by
  induction k generalizing m xs with
  | zero => cases xs <;> simp_all [valid, dropOffsets, weak, liftRanks]
  | succ k ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      simp only [valid] at h
      have hk : k ≤ x := Nat.choose_ne_zero_iff.mp (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (rank_bound h.2)))
      have eq := Nat.sub_add_cancel hk
      have rest : valid (x-k+k) k xs := by rw [eq]; exact h.2
      obtain ⟨hv, he⟩ := ih rest
      simp only [dropOffsets, weak, liftRanks, hv, he, eq, and_true]
      omega

abbrev Hist (m k : ℕ) := {xs : List ℕ // weak m k xs}

def histEquiv (m k : ℕ) : Hist m k ≃ Fin ((m+k).choose k) where
  toFun r := ⟨rank k (liftRanks k r.val), rank_bound (lift_ok r.property).1⟩
  invFun u := ⟨dropOffsets k (unrank (m+k) k u.val), (drop_ok (from_index u.isLt).1).1⟩
  left_inv r := by
    apply Subtype.ext
    change dropOffsets k (unrank _ _ (rank k (liftRanks k r.val))) = r.val
    rw [from_rank (lift_ok r.property).1, (lift_ok r.property).2]
  right_inv u := by
    apply Fin.ext
    change rank k (liftRanks k (dropOffsets k (unrank (m+k) k u.val))) = u.val
    rw [(drop_ok (from_index u.isLt).1).2, (from_index u.isLt).2]

theorem hist_roundtrip {m k w : ℕ} (xs : Hist m k) (hw : (m+k).choose k ≤ 256^w) :
    let buf := digits 256 w (histEquiv m k xs).val
    buf.length = w ∧ (∀ x ∈ buf, x < 256) ∧
    dropOffsets k (unrank (m+k) k (roll 256 buf)) = xs.val := by
  have fmt := digit_format (b := 256) (by decide) w (histEquiv m k xs).val
  refine ⟨fmt.1, fmt.2, ?_⟩
  rw [roll_split (by decide) (lt_of_lt_of_le (histEquiv m k xs).isLt hw)]
  exact congrArg Subtype.val ((histEquiv m k).symm_apply_apply xs)

theorem hist_lower {m k w : ℕ} {f : Hist m k → (Fin w → Fin 256)}
    (hf : Function.Injective f) : (m+k).choose k ≤ 256^w := by
  have h := Fintype.card_le_of_injective (f ∘ (histEquiv m k).symm)
    (hf.comp (histEquiv m k).symm.injective)
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

theorem totals (score : ℕ → ℕ) {xs ys : List ℕ} (h : xs.Perm ys) :
    (xs.map score).sum = (ys.map score).sum := (h.map score).sum_eq

set_option maxHeartbeats 700000 in
theorem histogram_width :
    256^2488 < Nat.choose 637423 2048 ∧ Nat.choose 637423 2048 ≤ 256^2489 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem chunk_width :
    256^218 < Nat.choose 635503 128 ∧ Nat.choose 635503 128 ≤ 256^219 ∧
    16 * 219 = (3504 : ℕ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option exponentiation.threshold 5000 in
theorem histogram_minimum {w : ℕ} {f : Hist 635375 2048 → (Fin w → Fin 256)}
    (hf : Function.Injective f) : 2489 ≤ w := by
  by_contra! h
  exact histogram_width.1.not_ge ((hist_lower hf).trans
    (Nat.pow_le_pow_right (by decide) (show w ≤ 2488 by omega)))

theorem counters :
    (2^11 : ℕ) ≤ 2048 ∧ 2048 < (2^12 : ℕ) ∧
    2016 * 12 = (3024 : ℕ) * 8 ∧ 41664 * 12 = (62496 : ℕ) * 8 ∧
    2016 * 4 = (8064 : ℕ) ∧ 41664 * 4 = (166656 : ℕ) := by decide

#print axioms lift_ok
#print axioms drop_ok
#print axioms hist_roundtrip
#print axioms hist_lower
#print axioms totals
#print axioms histogram_width
#print axioms chunk_width
#print axioms histogram_minimum
#print axioms counters

set_option maxHeartbeats 3500000 in
theorem table_widths :
    256^1047 < Nat.choose 14303 12288 ∧ Nat.choose 14303 12288 ≤ 256^1048 ∧
    256^4015 < Nat.choose 49855 8192 ∧ Nat.choose 49855 8192 ≤ 256^4016 := by
  rw [← Nat.choose_symm (n := 14303) (k := 12288) (by decide),
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem format_sizes :
    256^2 < (2^20 : ℕ) ∧ (2^20 : ℕ) ≤ 256^3 ∧
    (2^20 : ℕ)^2 = 256^5 ∧ 1024 * 5 = (5120 : ℕ) ∧
    Nat.choose 64 2 = 2016 ∧ Nat.choose 64 3 = 41664 ∧
    Nat.choose 4 2 * 2048 = 12288 ∧ Nat.choose 4 3 * 2048 = 8192 := by
  rw [Nat.choose_eq_factorial_div_factorial (n := 64) (k := 2) (by decide),
    Nat.choose_eq_factorial_div_factorial (n := 64) (k := 3) (by decide)]
  decide +kernel

#print axioms table_widths
#print axioms format_sizes

theorem crossing :
    Nat.choose 637951 2576 ≤ 256^3024 ∧ 256^3024 < Nat.choose 637952 2577 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem hist_mono {s t : ℕ} (h : s ≤ t) :
    Nat.choose (635375+s) s ≤ Nat.choose (635375+t) t := by
  rw [Nat.choose_symm_of_eq_add (show 635375+s = s+635375 by omega),
      Nat.choose_symm_of_eq_add (show 635375+t = t+635375 by omega)]
  exact Nat.choose_le_choose _ (Nat.add_le_add_left h _)

theorem budget (t : ℕ) :
    Nat.choose (635375+t) t ≤ 256^3024 ↔ t ≤ 2576 := by
  constructor
  · intro h
    by_contra! hh
    exact crossing.2.not_ge ((hist_mono (show 2577 ≤ t by omega)).trans h)
  · intro h
    exact (hist_mono h).trans crossing.1

#print axioms crossing
#print axioms budget

/- Elias-Fano high positions. The bitmap is modelled by its set of ones. -/
def pos {k : ℕ} (b : ℕ) (r : Fin k → ℕ) (i : Fin k) := r i / b + i.val

theorem high_strict {k : ℕ} (b : ℕ) {r : Fin k → ℕ} (hr : Monotone r) :
    StrictMono (pos b r) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right (hr hij.le)) hij

theorem high_bound {k : ℕ} (b : ℕ) (r : Fin k → ℕ) (hr : ∀ i, r i < 635376)
    (i : Fin k) : pos b r i < 635375 / b + k :=
  Nat.add_lt_add_of_le_of_lt
    (Nat.div_le_div_right (show r i ≤ 635375 by have := hr i; omega)) i.isLt

theorem ef_recover {k : ℕ} (b : ℕ) (r : Fin k → ℕ) (i : Fin k) :
    r i % b + b * (pos b r i - i.val) = r i := by
  rw [pos, Nat.add_sub_cancel, Nat.mod_add_div]

theorem ef_unique {k : ℕ} (b : ℕ) {r s : Fin k → ℕ} (hr : Monotone r) (hs : Monotone s)
    (low : ∀ i, r i % b = s i % b) (high : Set.range (pos b r) = Set.range (pos b s)) :
    r = s := by
  have eq := ((high_strict b hr).range_inj (high_strict b hs)).mp high
  funext i
  exact (ef_recover b r i).symm.trans (by rw [eq, low, ef_recover])

theorem ef_sizes :
    (2048*8 + 2048 + 635375 / (2^8) + 7) / 8 = (2615 : ℕ) ∧
    (128*12 + 128 + 635375 / (2^12) + 7) / 8 = (228 : ℕ) ∧
    228*16 = (3648 : ℕ) := by decide

#print axioms high_strict
#print axioms high_bound
#print axioms ef_recover
#print axioms ef_unique
#print axioms ef_sizes

#print axioms rank_bound
#print axioms from_rank
#print axioms from_index
#print axioms count
#print axioms widths
#print axioms capacity
#print axioms bits
#print axioms bytes
#print axioms roundtrip
#print axioms paired
#print axioms block
#print axioms preserved

/- Appendix K. A block has A possible ordered lists of route ranks.
   Readers have fixed sets of byte addresses and no side channel. -/
abbrev A : ℕ := 635376^128
abbrev Block := Fin 16

theorem projection {w : ℕ} (S : Block → Finset (Fin w))
    (enc : (Block → Fin A) → Fin w → Fin 256)
    (ok : ∀ x y i, (∀ p ∈ S i, enc x p = enc y p) → x i = y i)
    (t : Finset Block) : A^t.card ≤ 256^(t.biUnion S).card := by
  let extend (x : ↥t → Fin A) (i : Block) := if h : i ∈ t then x ⟨i,h⟩ else ⟨0, by decide +kernel⟩
  let g (x : ↥t → Fin A) (p : ↥(t.biUnion S)) := enc (extend x) p.val
  have inj : Function.Injective g := by
    intro x y h
    funext i
    have eq := ok (extend x) (extend y) i (fun p hp =>
      congrFun h ⟨p, Finset.mem_biUnion.mpr ⟨i, i.property, hp⟩⟩)
    simpa only [extend, dif_pos i.property] using eq
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective g inj

theorem needed {n b : ℕ} (lo : 256^b < A^n) {m : ℕ} (hi : A^n ≤ 256^m) :
    b + 1 ≤ m := by
  by_contra! h
  exact lo.not_ge (hi.trans (Nat.pow_le_pow_right (by decide) (show m ≤ b by omega)))

open Finset

theorem local_bounds {w : ℕ} (S : Block → Finset (Fin w))
    (h : ∀ t : Finset Block, A^t.card ≤ 256^(t.biUnion S).card) :
    (∀ i, 309 ≤ (S i).card) ∧ (∀ i j, i ≠ j → 617 ≤ (S i ∪ S j).card) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 926 ≤ (S i ∪ (S j ∪ S k)).card) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · have x := h {i}
    rw [card_singleton, singleton_biUnion] at x
    exact needed (b := 308) (by decide +kernel) x
  · have x := h {i,j}
    rw [card_insert_of_notMem (by simp [hij]), card_singleton, biUnion_insert,
        singleton_biUnion] at x
    exact needed (b := 616) (by decide +kernel) x
  · have x := h {i,j,k}
    rw [card_insert_of_notMem (by simp [hij,hik]), card_insert_of_notMem (by simp [hjk]),
        card_singleton, biUnion_insert, biUnion_insert, singleton_biUnion] at x
    exact needed (b := 925) (by decide +kernel) x

theorem byte_lower {w : ℕ} (S : Block → Finset (Fin w))
    (enc : (Block → Fin A) → Fin w → Fin 256)
    (ok : ∀ x y i, (∀ p ∈ S i, enc x p = enc y p) → x i = y i)
    (cap : ∀ i, (S i).card ≤ 309) : 4936 ≤ w := by
  obtain ⟨single, pair, triple⟩ := local_bounds S (projection S enc ok)
  let users (p : Fin w) := univ.filter (fun i => p ∈ S i)
  have mem (i : Block) (p : Fin w) : i ∈ users p ↔ p ∈ S i := by simp [users]
  have many (p : Fin w) : (users p).card ≤ 2 := by
    by_cases hp : (users p).Nonempty
    · obtain ⟨i,hi⟩ := hp
      have small : ((users p).erase i).card ≤ 1 := by
        apply card_le_one.mpr
        intro j hj k hk
        obtain ⟨hji,hj'⟩ := mem_erase.mp hj
        obtain ⟨hki,hk'⟩ := mem_erase.mp hk
        by_contra hjk
        have t := triple i j k (Ne.symm hji) (Ne.symm hki) hjk
        have a := card_union_add_card_inter (S j) (S k)
        have b := card_union_add_card_inter (S i) (S j ∪ S k)
        have c : 0 < (S j ∩ S k).card :=
          card_pos.mpr ⟨p,mem_inter.mpr ⟨(mem j p).mp hj', (mem k p).mp hk'⟩⟩
        have d : 0 < (S i ∩ (S j ∪ S k)).card :=
          card_pos.mpr ⟨p,mem_inter.mpr ⟨(mem i p).mp hi, mem_union_left _ ((mem j p).mp hj')⟩⟩
        have := cap i
        have := cap j
        have := cap k
        omega
      rw [card_erase_of_mem hi] at small
      omega
    · simp [not_nonempty_iff_eq_empty.mp hp]
  let shared (i : Block) := (S i).filter (fun p => 1 < (users p).card)
  have small (i : Block) : (shared i).card ≤ 1 := by
    have other (p : Fin w) (hp : p ∈ shared i) : ∃ j, i ≠ j ∧ p ∈ S j := by
      obtain ⟨_,h⟩ := mem_filter.mp hp
      by_contra! hno
      exact h.not_ge (card_le_one.mpr (by
        intro j hj k hk
        have hj' : i = j := by by_contra hne; exact hno j hne ((mem j p).mp hj)
        have hk' : i = k := by by_contra hne; exact hno k hne ((mem k p).mp hk)
        exact hj'.symm.trans hk'))
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨j,hij,hp'⟩ := other p hp
    obtain ⟨k,hik,hq'⟩ := other q hq
    have pi := (mem_filter.mp hp).1
    have qi := (mem_filter.mp hq).1
    have := cap i
    have := cap j
    have := cap k
    by_cases hjk : j = k
    · subst k
      have a := pair i j hij
      have b := card_union_add_card_inter (S i) (S j)
      exact card_le_one.mp (show (S i ∩ S j).card ≤ 1 by omega)
        p (mem_inter.mpr ⟨pi,hp'⟩) q (mem_inter.mpr ⟨qi,hq'⟩)
    · have a := triple i j k hij hik hjk
      have b := card_union_add_card_inter (S i) (S j ∪ S k)
      have c := card_union_le (S j) (S k)
      exact card_le_one.mp (show (S i ∩ (S j ∪ S k)).card ≤ 1 by omega)
        p (mem_inter.mpr ⟨pi,mem_union_left _ hp'⟩) q (mem_inter.mpr ⟨qi,mem_union_right _ hq'⟩)
  let wt (p : Fin w) := if 1 < (users p).card then 1 else (2 : ℕ)
  let f (i : Block) (p : Fin w) := if p ∈ S i then wt p else 0
  have rows (i : Block) : 617 ≤ ∑ p, f i p := by
    have a : ∑ p, f i p = ∑ p ∈ S i, wt p := by simp [f]
    have b : (∑ p ∈ S i, wt p) + (shared i).card = (S i).card * 2 := by
      have c : (shared i).card = ∑ p ∈ S i, if 1 < (users p).card then 1 else (0 : ℕ) := by
        simp [shared, ← sum_filter]
      rw [c, ← sum_add_distrib]
      calc
        _ = ∑ _p ∈ S i, (2 : ℕ) := sum_congr rfl (fun p _ => by unfold wt; split <;> rfl)
        _ = _ := by simp
    have := small i
    have := single i
    omega
  have cols (p : Fin w) : (∑ i, f i p) ≤ 2 := by
    have a : ∑ i, f i p = (users p).card * wt p := by simp [f, ← sum_filter, users]
    rw [a]
    have := many p
    unfold wt
    split <;> omega
  have a := sum_le_sum (s := univ) (fun i _ => rows i)
  rw [sum_comm (f := f)] at a
  have b := a.trans (sum_le_sum (fun p _ => cols p))
  simp [Block] at b
  omega

#print axioms projection
#print axioms needed
#print axioms local_bounds
#print axioms byte_lower

/- A suffix starts at a shared field of a bytes. It owes its predecessor
   one digit z < prev. All starts and readers are independent of the data. -/
abbrev Stream := ℕ → Fin A

def LocalCode (q a prev n w : ℕ) : Prop :=
  ∃ E : ℕ → Stream → List ℕ,
    (∀ z, z < prev → ∀ x, (E z x).length = w ∧ (∀ c ∈ E z x, c < 256) ∧
      roll 256 ((E z x).take a) % prev = z) ∧
    ∀ i, i < n → ∃ o, o + q ≤ w ∧ ∃ D : List ℕ → ℕ,
      ∀ z, z < prev → ∀ x, D (((E z x).drop o).take q) = (x i).val

theorem empty_code (q : ℕ) : LocalCode q 0 1 0 0 := by
  refine ⟨fun _ _ => [], fun z hz _ => ?_, fun i hi => by omega⟩
  simp [roll, show z = 0 by omega]

theorem local_step {q a prev n w b d L R : ℕ}
    (shape : a + d + b = q) (fit : b ≤ w)
    (cap : prev * L ≤ 256^a) (space : A ≤ R * L * 256^d)
    (hp : 0 < prev) (hl : 0 < L)
    (tail : LocalCode q b R n w) :
    LocalCode q a prev (n+1) (a+d+w) := by
  obtain ⟨e,fmt,reads⟩ := tail
  let low (x : Stream) := (x 0).val % 256^d
  let hi (x : Stream) := (x 0).val / 256^d
  let carry (x : Stream) := hi x / L
  let left (z : ℕ) (x : Stream) := z + prev * (hi x % L)
  let suffix (x : Stream) := e (carry x) (fun i => x (i+1))
  let pre (z : ℕ) (x : Stream) := digits 256 a (left z x) ++ digits 256 d (low x)
  let E (z : ℕ) (x : Stream) := pre z x ++ suffix x
  have pd : 0 < (256 : ℕ)^d := Nat.pow_pos (by decide)
  have carry_lt (x : Stream) : carry x < R :=
    (Nat.div_lt_iff_lt_mul hl).mpr ((Nat.div_lt_iff_lt_mul pd).mpr
      ((x 0).isLt.trans_le space))
  have left_lt (z) (hz : z < prev) (x : Stream) : left z x < 256^a := by
    apply lt_of_lt_of_le _ cap
    have h := Nat.mul_le_mul_left prev (show hi x % L + 1 ≤ L from Nat.mod_lt _ hl)
    rw [Nat.mul_add, Nat.mul_one] at h
    unfold left
    omega
  have len (z) (x) : (pre z x).length = a+d := by
    simp only [pre, List.length_append, (digit_format (b := 256) (by decide) _ _).1]
  have lp (z) (x) : (E z x).take a = digits 256 a (left z x) := by
    rw [show E z x = digits 256 a (left z x) ++ (digits 256 d (low x) ++ suffix x)
        by simp [E,pre], List.take_left' (digit_format (by decide) _ _).1]
  have drop (z) (x) : (E z x).drop (a+d) = suffix x := by
    change (pre z x ++ suffix x).drop _ = _
    rw [← len z x, List.drop_left]
  refine ⟨E, ?_, ?_⟩
  · intro z hz x
    obtain ⟨l,v,_⟩ := fmt _ (carry_lt x) (fun i => x (i+1))
    refine ⟨by rw [show E z x = pre z x ++ suffix x from rfl,
                       List.length_append, len]; exact congrArg (a+d+·) l, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with h|h
      · rcases List.mem_append.mp h with f|f
        · exact (digit_format (by decide) _ _).2 c f
        · exact (digit_format (by decide) _ _).2 c f
      · exact v c h
    · rw [lp, roll_split (by decide) (left_lt z hz x)]
      simp only [left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  · intro i hi'
    cases i with
    | succ i =>
      obtain ⟨o,ho,D,H⟩ := reads i (by omega)
      refine ⟨a+d+o,by omega,D,?_⟩
      intro z hz x
      rw [← List.drop_drop, drop]
      exact H _ (carry_lt x) (fun j => x (j+1))
    | zero =>
      let D (s : List ℕ) := roll 256 ((s.drop a).take d) +
        256^d * (roll 256 (s.take a) / prev + L * (roll 256 (s.drop (a+d)) % R))
      refine ⟨0, by omega, D, ?_⟩
      intro z hz x
      have mid : ((E z x).drop a).take d = digits 256 d (low x) := by
        rw [show E z x = digits 256 a (left z x) ++ (digits 256 d (low x) ++ suffix x)
          by simp [E,pre], List.drop_left' (digit_format (by decide) _ _).1,
          List.take_left' (digit_format (by decide) _ _).1]
      have endval : roll 256 ((suffix x).take b) % R = carry x :=
        (fmt _ (carry_lt x) (fun i => x (i+1))).2.2
      unfold D
      rw [List.drop_zero, List.drop_take, List.take_take, List.take_take,
          min_eq_left (show d ≤ q-a by omega), min_eq_left (show a ≤ q by omega),
          mid, lp, List.drop_take, drop, show q-(a+d) = b by omega, endval,
          roll_split (by decide) (left_lt z hz x), roll_split (by decide) (show low x < 256^d from Nat.mod_lt _ pd)]
      simp only [left, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hz, zero_add,
                 carry, Nat.mod_add_div, hi, low]

set_option maxHeartbeats 1000000 in
theorem windows309 : LocalCode 309 0 1 16 4936 := by
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 4628)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 4319)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 4011)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 3702)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 3394)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 3085)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 2777)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 2468)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 2160)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 1851)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 1543)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 1234)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 926)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 617)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 308) (L := 1) (R := 16) (w := 309)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 308) (L := 16) (R := 1) (w := 0)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  exact empty_code _

set_option maxHeartbeats 1000000 in
theorem windows310 : LocalCode 310 0 1 16 4935 := by
  refine local_step (b := 3) (d := 307) (L := 1) (R := 2873) (w := 4628)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 306) (L := 5839) (R := 126) (w := 4319)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 2) (R := 1437) (w := 4011)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 45) (R := 64) (w := 3702)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 4) (R := 719) (w := 3394)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 91) (R := 32) (w := 3085)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 8) (R := 360) (w := 2777)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 182) (R := 16) (w := 2468)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 16) (R := 180) (w := 2160)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 364) (R := 8) (w := 1851)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 32) (R := 90) (w := 1543)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 728) (R := 4) (w := 1234)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 2) (d := 307) (L := 64) (R := 45) (w := 926)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 1) (d := 307) (L := 1456) (R := 2) (w := 617)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 3) (d := 306) (L := 128) (R := 5746) (w := 310)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  refine local_step (b := 0) (d := 307) (L := 2919) (R := 1) (w := 0)
    rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) ?_
  exact empty_code _

#print axioms local_step
#print axioms windows309
#print axioms windows310


/- Appendix L. The dense score table counts the occupied devices.
   No balance assumption is needed for this identity. -/
def table (L : ℕ → Fin 4) (r : ℕ) : ℕ :=
  (univ.filter (fun d => ∃ e ∈ (unrank 64 4 r).toFinset, L e = d)).card

def visits (L : ℕ → Fin 4) (xs : List ℕ) := (xs.toFinset.image L).card

theorem direct (L : ℕ → Fin 4) (x : Route) :
    table L (rank 4 x.val) = visits L x.val := by
  unfold table visits
  rw [from_rank x.property]
  congr 1
  ext d
  simp [mem_image]

theorem ef_total {k : ℕ} (L : ℕ → Fin 4) (x : Fin k → Route)
    (σ : Equiv.Perm (Fin k)) (b : ℕ) :
    let r := fun i => rank 4 (x (σ i)).val
    (∑ i, table L (r i % b + b * (pos b r i - i.val))) =
      ∑ i, visits L (x i).val := by
  let r := fun i => rank 4 (x (σ i)).val
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => visits L (x i).val))
  apply sum_congr rfl
  intro i _
  exact (congrArg (table L) (ef_recover b r i)).trans (direct L (x (σ i)))

set_option exponentiation.threshold 5000 in
theorem frame_lower {w : ℕ} (enc : (Block → Fin A) → Fin w → Fin 256)
    (ok : Function.Injective enc) : 4935 ≤ w := by
  have h := Fintype.card_le_of_injective enc ok
  simp only [Fintype.card_fun, Fintype.card_fin, Block, A, ← pow_mul] at h
  by_contra! hlt
  exact widths.2.2.1.not_ge (h.trans
    (Nat.pow_le_pow_right (by decide) (show w ≤ 4934 by omega)))

#print axioms direct
#print axioms ef_total
#print axioms frame_lower

/- Connect contiguous list recovery to the nonadaptive probe model. -/
def Feasible (q w : ℕ) : Prop :=
  ∃ (enc : (Block → Fin A) → Fin w → Fin 256) (S : Block → Finset (Fin w)),
    (∀ i, (S i).card ≤ q) ∧
    ∀ x y i, (∀ p ∈ S i, enc x p = enc y p) → x i = y i

theorem probes {q w : ℕ} (h : LocalCode q 0 1 16 w) : Feasible q w := by
  obtain ⟨e,fmt,reads⟩ := h
  let extend (x : Block → Fin A) (j : ℕ) := if hj : j < 16 then x ⟨j,hj⟩ else x 0
  let buf (x : Block → Fin A) := e 0 (extend x)
  have len (x) : (buf x).length = w := (fmt 0 (by decide) (extend x)).1
  have small (x) (p : Fin w) : p.val < (buf x).length := by rw [len]; exact p.isLt
  let enc (x) (p : Fin w) : Fin 256 :=
    ⟨(buf x)[p.val]'(small x p), (fmt 0 (by decide) (extend x)).2.1 _ (List.getElem_mem _)⟩
  have readers (i : Block) := reads i.val i.isLt
  choose o ho using readers
  let addr (i : Block) (j : Fin q) : Fin w :=
    ⟨o i + j.val, (Nat.add_lt_add_left j.isLt (o i)).trans_le (ho i).1⟩
  refine ⟨enc, fun i => univ.image (addr i), fun i => ?_, ?_⟩
  · exact card_image_le.trans (by simp)
  intro x y i agree
  obtain ⟨D,good⟩ := (ho i).2
  have eq : ((buf x).drop (o i)).take q = ((buf y).drop (o i)).take q := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, len]
    intro j hx hy
    have hj : j < q := by rw [List.length_take] at hx; omega
    have g := congrArg Fin.val (agree _ (mem_image.mpr
      ⟨⟨j,hj⟩,mem_univ _,rfl⟩))
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
    exact g
  have v := (good 0 (by decide) (extend x)).symm.trans
    ((congrArg D eq).trans (good 0 (by decide) (extend y)))
  apply Fin.ext
  simpa only [extend, dif_pos i.isLt] using v

theorem sharp :
    (Feasible 309 4936 ∧ ∀ w, Feasible 309 w → 4936 ≤ w) ∧
    (Feasible 310 4935 ∧ ∀ w, Feasible 310 w → 4935 ≤ w) := by
  refine ⟨⟨probes windows309,?_⟩, ⟨probes windows310,?_⟩⟩
  · rintro w ⟨enc,S,cap,ok⟩
    exact byte_lower S enc ok cap
  · rintro w ⟨enc,S,_,ok⟩
    apply frame_lower enc
    intro x y eq
    exact funext (fun i => ok x y i fun p _ => congrFun eq p)

#print axioms probes
#print axioms sharp

/- Little-endian tight128. A pair consists of 617 bytes. The lower
   309 bytes and the upper 309 bytes have one byte in common. -/
set_option exponentiation.threshold 5000 in
theorem tightPair (x y : Fin A) :
    let z := x.val + 2^2468 * y.val
    z < 256^617 ∧ (z % 256^309) % 2^2468 = x.val ∧
      (z / 256^308) / 16 = y.val := by
  have lim : A ≤ 2^2468 := by decide +kernel
  have hx := x.isLt.trans_le lim
  have hy := y.isLt.trans_le lim
  have p : 0 < (2 : ℕ)^2468 := by decide +kernel
  have hmul := Nat.mul_le_mul_left (2^2468) (show y.val + 1 ≤ 2^2468 from hy)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [show (256 : ℕ)^617 = 2^2468 * 2^2468 by decide +kernel]
    exact (Nat.add_lt_add_right hx _).trans_le (by rw [Nat.add_comm]; exact hmul)
  · rw [Nat.mod_mod_of_dvd _ (show (2 : ℕ)^2468 ∣ 256^309 from
        ⟨16, by decide +kernel⟩), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.div_div_eq_div_mul, show (256 : ℕ)^308 * 16 = 2^2468 by decide +kernel,
        Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hx, zero_add]

#print axioms tightPair

/- At the global minimum no nontrivial cut of the readers can be disjoint. -/
def cutLen (n : ℕ) := [0,309,617,926,1234,1543,1851,2160,2468,
                        2776,3085,3393,3702,4010,4319,4627,4935][n]?.getD 0

set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 5000 in
theorem cut_sizes : ∀ i : Fin 15,
    256^(cutLen (i.val+1) - 1) < A^(i.val+1) ∧
    cutLen (i.val+1) + cutLen (16-(i.val+1)) = 4936 := by decide +kernel

theorem connected (S : Block → Finset (Fin 4935))
    (enc : (Block → Fin A) → Fin 4935 → Fin 256)
    (ok : ∀ x y i, (∀ p ∈ S i, enc x p = enc y p) → x i = y i)
    (t : Finset Block) (h : 0 < t.card) (k : t.card < 16) :
    ¬ Disjoint (t.biUnion S) (tᶜ.biUnion S) := by
  have lower (u : Finset Block) (hu : 0 < u.card) (ku : u.card < 16) :
      cutLen u.card ≤ (u.biUnion S).card ∧
      cutLen u.card + cutLen (16-u.card) = 4936 := by
    have z := cut_sizes ⟨u.card-1,by omega⟩
    simp only [Nat.sub_add_cancel hu] at z
    have j := needed z.1 (projection S enc ok u)
    exact ⟨by omega,z.2⟩
  intro dis
  have size : tᶜ.card = 16-t.card := by
    rw [compl_eq_univ_sdiff, card_sdiff_of_subset (subset_univ t)]
    simp [Block]
  obtain ⟨lo,eq⟩ := lower t h k
  have hi := (lower tᶜ (by omega) (by omega)).1
  rw [size] at hi
  have cap : (t.biUnion S ∪ tᶜ.biUnion S).card ≤ 4935 :=
    (card_le_univ _).trans (by simp)
  rw [card_union_of_disjoint dis] at cap
  omega

#print axioms cut_sizes
#print axioms connected
end RoutePacking
