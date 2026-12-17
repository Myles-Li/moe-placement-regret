import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace StrictBound
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

-- Price matrices in units of one fifth.
def a : List (List Nat) :=
  [[5,15,15,25,15,25],[15,5,35,15,5,25],[15,35,5,15,25,5],
   [25,15,15,5,25,15],[15,5,25,25,5,15],[25,25,5,15,15,5]]
def b : List (List Nat) :=
  [[5,15,15,35,17,17],[15,5,25,15,5,21],[15,25,5,15,21,5],
   [35,15,15,5,17,17],[17,5,21,17,5,17],[17,21,5,17,17,5]]
def label (i : Nat) := [0,1,2,3,1,2][i]!
def check (m : List (List Nat)) :=
  (List.range 6).all fun l => (List.range (l+1)).all fun k =>
  (List.range (k+1)).all fun j => (List.range (j+1)).all fun i =>
    30 * [label i,label j,label k,label l].eraseDups.length ≤
    m[i]![j]!+m[i]![k]!+m[i]![l]!+m[j]![k]!+m[j]![l]!+m[k]![l]!

theorem prices : check a = true ∧ check b = true := by decide

noncomputable section
abbrev η : ℝ := 1/1000000
theorem errors (d e : ℝ) (he : 0 ≤ e) (h : e+d ≤ 6*η) :
    4/3*(2*e/3+d) ≤ 8*η := by unfold η at *; linarith

theorem nine (p δ : ℝ) (hm : p ≤ 1/3+5*η) (hb : δ ≤ 4*η) :
    p-(1-p-δ)/3+9*δ ≤ 1/9+100*η ∧ 3*(p+249*η) ≤ 1+1200*η := by
  unfold η at *
  constructor <;> linarith

theorem budget (h y α : ℝ) (a : h ≤ 1/9+100*η) (c : y ≤ 1+1200*η)
    (d : 0 ≤ α) (e : α ≤ 6/5) :
    h+α*y < 1/9+α+1/600 := by
  unfold η at *
  nlinarith [mul_le_mul_of_nonneg_left c d]

def ell (z : ℝ) := z*(1-z)/32
def aa (z : ℝ) := 1/36-110*η+29*z^2/36-11*z/18-11*ell z/18
def cc (z : ℝ) := 4/9+14*z^2/9-10*z/9-10*ell z/9
def dd (z : ℝ) := 1/4+z/2-3*z^2/4+ell z/2
def gg (z : ℝ) := 1/36-110*η+23*z^2/60+z/6-11*ell z/15
def jj (z : ℝ) := -4/9+8*z^2/15+4*z/15-4*ell z/3
def ii (z : ℝ) := 1/4-z/10-3*z^2/20+3*ell z/5
def α : ℝ := 11/20
def T : ℝ := (1/9+α+1/600)/9
def pp (z : ℝ) := cc z+α*dd z
def qq (z : ℝ) := -jj z-α*ii z

theorem polynomial (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    0 < dd z ∧ 0 < ii z ∧ 0 < pp z ∧ 0 < qq z ∧
    0 < (aa z-T*dd z)*qq z+(gg z-T*ii z)*pp z := by
  have zs : z^2 ≤ z/2 := by nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold dd ell; nlinarith
  · unfold ii ell; nlinarith
  · unfold pp cc dd ell α; nlinarith [sq_nonneg z]
  · unfold qq jj ii ell α; nlinarith
  let t := 2*z-1/4
  have ht : -1 ≤ t ∧ t ≤ 1 := by dsimp [t]; constructor <;> linarith
  have eq : (aa z-T*dd z)*qq z+(gg z-T*ii z)*pp z =
      67067*t^4/16588800 + 908453*t^3/746496000 + 158442821701*t^2/1244160000000 -
      785941369*t/7464960000000 + 29414462243/119439360000000 := by
    unfold aa T pp qq cc dd ii jj gg ell α η
    dsimp [t]
    ring
  rw [eq]
  have hi := mul_nonneg (sq_nonneg t) (show 0 ≤ t+1 by linarith)
  linarith [sq_nonneg t, sq_nonneg (t^2)]

theorem large (z h y : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/2)
    (h1 : aa z+cc z*y ≤ dd z*h) (h2 : gg z+jj z*y ≤ ii z*h) :
    T < h+α*y := by
  obtain ⟨hd,hi,hp,hq,hk⟩ := polynomial z hz hu
  by_contra hn
  have hh := le_of_not_gt hn
  have e1 : aa z - T*dd z ≤ -(pp z)*y := by
    unfold pp
    linarith [mul_le_mul_of_nonneg_left hh hd.le]
  have e2 : gg z - T*ii z ≤ qq z*y := by
    unfold qq
    linarith [mul_le_mul_of_nonneg_left hh hi.le]
  linarith [mul_le_mul_of_nonneg_right e1 hq.le, mul_le_mul_of_nonneg_right e2 hp.le]

theorem small (m w d : ℝ) (hm : 1-68*η ≤ m) (hw : 0 ≤ w) (hd : 0 ≤ d) :
    m*(3*w-(500*w+540*d)*η) + 516*d*η+7*(1-m)*w ≤ (3-2*η)*w := by
  unfold η at *
  nlinarith [mul_le_mul_of_nonneg_right hm hw, mul_le_mul_of_nonneg_right hm hd]

#print axioms prices
#print axioms errors
#print axioms nine
#print axioms budget
#print axioms polynomial
#print axioms large
#print axioms small
end
end StrictBound
