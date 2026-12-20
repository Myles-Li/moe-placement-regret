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
end RoutePacking
