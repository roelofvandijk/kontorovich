module

public import Kontorovich.ApollonianLocalGlobal.ChamberDescent
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! BK Remark 4.2. Direct convergence and divergence certificates for the
orbital series. We use both chambers of the signed lift, so each reflection
is an involution and the two ends of each edge cancel. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
namespace Growth
open scoped Classical
open Finset

local notation "u" => (7 / 4 : ℝ)
local notation "l" => (101 / 100 : ℝ)

private theorem upper_power {x : ℝ} (hx : 0 < x) :
    x ^ u ≤ x * (1 + 3*x) / 4 := by
  have h := rpow_one_add_le_one_add_mul_self (s := x-1) (p := 3/4)
    (by linarith) (by norm_num) (by norm_num)
  rw [show 1+(x-1) = x by ring] at h
  rw [show u = 1 + 3/4 by norm_num, Real.rpow_add hx, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h hx.le]

private theorem upper_big {x y z t : ℝ} (hx : 1/2 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x+y ≤ 1) (hxz : x+z ≤ 1) (ht : t ≤ y) :
    x^u + y^u + z^u + t/16 ≤ 1 := by
  have hy' : y * (1 + 3*y) ≤ (1-x) * (1+3*(1-x)) := by
    gcongr <;> linarith
  have hz' : z * (1 + 3*z) ≤ (1-x) * (1+3*(1-x)) := by
    gcongr <;> linarith
  nlinarith only [upper_power (show 0 < x by linarith), upper_power hy, upper_power hz,
    hy', hz', ht, hxy, hy, mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ x-1/2 by linarith)]

private theorem upper_three {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x+y ≤ 1) (hxz : x+z ≤ 1) (hyz : y+z ≤ 1)
    (tx : t ≤ x) (ty : t ≤ y) (_tz : t ≤ z) :
    x^u + y^u + z^u + t/16 ≤ 1 := by
  by_cases a : 1/2 ≤ x
  · exact upper_big a hy hz hxy hxz ty
  by_cases b : 1/2 ≤ y
  · linarith only [upper_big b hx hz (by linarith) hyz tx]
  by_cases c : 1/2 ≤ z
  · linarith only [upper_big c hx hy (by linarith) (by linarith) tx]
  have small {r : ℝ} (hr : 0 < r) (h : ¬ 1/2 ≤ r) : r^u ≤ 5/16 := by
    nlinarith [upper_power hr]
  linarith [small hx a, small hy b, small hz c]

private theorem scale {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    (p / q) ^ s * p ^ (-s) = q ^ (-s) := by
  rw [Real.div_rpow hp.le hq.le, Real.rpow_neg hp.le, Real.rpow_neg hq.le]
  have h := Real.rpow_pos_of_pos hp s
  field_simp

private theorem upper_local {p a b c H : ℝ} (hp : 0 < p) (ha : p < a) (hb : p < b) (hc : p < c)
    (aH : a ≤ H) (bH : b ≤ H) (cH : c ≤ H)
    (ab : p*(a+b) ≤ a*b) (ac : p*(a+c) ≤ a*c) (bc : p*(b+c) ≤ b*c) :
    a^(-u) + b^(-u) + c^(-u) + H^(-u)/16 ≤ p^(-u) := by
  have ha' := hp.trans ha
  have hb' := hp.trans hb
  have hc' := hp.trans hc
  have hh := ha'.trans_le aH
  have pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : p*(x+y) ≤ x*y) :
      p/x + p/y ≤ 1 := by
    field_simp
    linarith
  have h := upper_three (div_pos hp ha') (div_pos hp hb') (div_pos hp hc')
    (pair ha' hb' ab) (pair ha' hc' ac) (pair hb' hc' bc)
    (t := (p/H)^u)
    (by exact (Real.rpow_le_self_of_le_one (by positivity) (by rw [div_le_one hh]; linarith)
      (by norm_num)).trans (by gcongr))
    (by exact (Real.rpow_le_self_of_le_one (by positivity) (by rw [div_le_one hh]; linarith)
      (by norm_num)).trans (by gcongr))
    (by exact (Real.rpow_le_self_of_le_one (by positivity) (by rw [div_le_one hh]; linarith)
      (by norm_num)).trans (by gcongr))
  have g := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hp (-u)).le
  rw [add_mul, add_mul, add_mul, div_mul_eq_mul_div, scale hp ha', scale hp hb',
    scale hp hc', scale hp hh, one_mul] at g
  exact g

private theorem lower_power {H Q : ℝ} (h : 0 < H) (q : 0 < Q) :
    (1 + l * ((6 - Q/H)/9 - 1)) * H^(-l) ≤ Q^(-l) := by
  have a : (6-Q/H)/9 ≤ H/Q := by
    field_simp
    nlinarith [sq_nonneg (3*H-Q)]
  have b := one_add_mul_self_le_rpow_one_add (s := H/Q-1) (p := l)
    (by have := div_pos h q; linarith) (by norm_num)
  rw [show 1+(H/Q-1) = H/Q by ring] at b
  rw [← scale h q l]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos h _).le

private theorem lower_local {H a b c : ℝ} (hh : 0 < H) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c ≤ 8*H) : H^(-l) < a^(-l) + b^(-l) + c^(-l) := by
  have h : a/H + b/H + c/H ≤ 8 := by
    rw [← add_div, ← add_div, div_le_iff₀ hh]
    exact hs
  have p := Real.rpow_pos_of_pos hh (-l)
  linarith only [lower_power hh ha, lower_power hh hb, lower_power hh hc, p,
    mul_le_mul_of_nonneg_right h p.le]

private theorem rotate (i : Fin 4) :
    ∃ j k m : Fin 4, j ≠ i ∧ k ≠ i ∧ m ≠ i ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m ∧
      ∀ f : Fin 4 → ℝ, ∑ r, f r = f i + f j + f k + f m := by
  fin_cases i
  · exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,
      fun f ↦ by simp [Fin.sum_univ_four]⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,by decide,by decide,by decide,
      fun f ↦ by simp [Fin.sum_univ_four]; ring⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,
      fun f ↦ by simp [Fin.sum_univ_four]; ring⟩
  · exact ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide,
      fun f ↦ by simp [Fin.sum_univ_four]; ring⟩

/-- The upper weight depends only on the common face, with opposite
signs at its two ends. -/
def up (x : RealQuad) (i : Fin 4) : ℝ :=
  if 0 < realFace x i then (realFace x i)^(-u) else
  if realFace x i < 0 then -((-realFace x i)^(-u)) else 0

def low (x : RealQuad) (i : Fin 4) : ℝ :=
  if 0 < realFace x i then (realHeight (realReflect i x))^(-l) else
  if realFace x i < 0 then -(realHeight x)^(-l) else 0

theorem signs (x : RealQuad) (i : Fin 4) :
    up (realReflect i x) i = -up x i ∧ low (realReflect i x) i = -low x i := by
  unfold up low
  rw [realReflect_face_self, realReflect_twice]
  rcases lt_trichotomy (realFace x i) 0 with h|h|h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

theorem balance (x : RealQuad) (hh : 0 < realHeight x) (i : Fin 4)
    (hp : 0 < -realFace x i) (hs : -realFace x i ≤ realHeight x / 2)
    (hb : ∀ j, j ≠ i → -realFace x i < realFace x j ∧ realFace x j ≤ realHeight x)
    (hc : ∀ j k, j ≠ i → k ≠ i → j ≠ k →
      (-realFace x i) * (realFace x j + realFace x k) ≤ realFace x j * realFace x k) :
    (∑ j, up x j) + (realHeight x)^(-u)/16 ≤ 0 ∧ 0 < ∑ j, low x j := by
  obtain ⟨j,k,m,hj,hk,hm,jk,jm,km,rot⟩ := rotate i
  have a := hp.trans (hb j hj).1
  have b := hp.trans (hb k hk).1
  have c := hp.trans (hb m hm).1
  have hi : realFace x i < 0 := by linarith
  rw [rot (up x), rot (low x)]
  simp only [up, low, ite_eq_left a, ite_eq_left b, ite_eq_left c, ite_eq_right (not_lt.mpr hi.le), ite_eq_left hi]
  constructor
  · linarith only [upper_local hp (hb j hj).1 (hb k hk).1 (hb m hm).1
      (hb j hj).2 (hb k hk).2 (hb m hm).2 (hc j k hj hk jk) (hc j m hj hm jm) (hc k m hk hm km)]
  · have eq : ∑ r, realFace x r = 2*realHeight x := by
      simp only [Fin.sum_univ_four, realFace, realHeight]
      ring
    rw [rot] at eq
    simp only [realHeight_reflect]
    have h := lower_local hh (show 0 < realHeight x + 2 * realFace x j by linarith)
      (show 0 < realHeight x + 2 * realFace x k by linarith)
      (show 0 < realHeight x + 2 * realFace x m by linarith) (by linarith)
    linarith only [h]

theorem low_bound (x : RealQuad) (hh : 0 < realHeight x) (i : Fin 4) :
    |low x i| ≤ (realHeight x)^(-l) := by
  have hp := Real.rpow_pos_of_pos hh (-l)
  unfold low
  split_ifs with h h'
  · rw [realHeight_reflect, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hh (by linarith) (by norm_num)
  · rw [abs_neg, abs_of_pos hp]
  · simpa using hp.le

theorem scalar_compare (s x y C : ℝ) (hs : 0 ≤ s) (hx : 0 < x)
    (hy : 0 < y) (hc : 0 < C) (h : y ≤ C*x) :
    x^(-s) ≤ C^s * y^(-s) := by
  have a := Real.rpow_le_rpow_of_nonpos hy h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hc.le hx.le, Real.rpow_neg hc.le] at a
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hc s)).mp a

end Growth
end Kontorovich.ApollonianLocalGlobal
