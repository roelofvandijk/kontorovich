module
public import Kontorovich.ApollonianLocalGlobal.GeometryReflection
import Mathlib.Tactic.Positivity

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal.CircleFrame

/-- Evaluate the four oriented disk equations at one Euclidean point. -/
def values (F : CircleFrame) (p : ℝ × ℝ) (i : Fin 4) : ℝ :=
  circleEval (F.circle i) p.1 p.2

private def pointVec (p : ℝ × ℝ) : CircleCoordinates :=
  ![-2, -2*p.1, -2*p.2, -2*(p.1^2+p.2^2)]

private theorem eval_pair (c : CircleCoordinates) (p : ℝ × ℝ) :
    circleEval c p.1 p.2 = circlePair c (pointVec p) := by
  simp [circleEval, circlePair, pointVec]
  ring

theorem values_cone (F : CircleFrame) (p : ℝ × ℝ) :
    2 * (∑ i, (F.values p i)^2) = (∑ i, F.values p i)^2 := by
  have hn := F.norm_pairings (pointVec p)
  have hz : circlePair (pointVec p) (pointVec p) = 0 := by
    simp [circlePair, pointVec]
    ring
  rw [hz, mul_zero] at hn
  simp only [values, eval_pair]
  exact sub_eq_zero.mp hn.symm

theorem values_total_pos (F : CircleFrame) (p : ℝ × ℝ) :
    0 < ∑ i, F.values p i := by
  let c := ∑ i, F.circle i
  have hb : 0 < c 0 := by simpa [c, Finset.sum_apply] using F.oriented
  have hn : circlePair c c = -8 := by
    have h : circlePair c c = ∑ i, circlePair c (F.circle i) := by
      rw [← circlePairLinear_apply c c]
      change circlePairLinear c (∑ i, F.circle i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => circlePair_symm _ _
    rw [h]
    (simp [c, F.pair_total]; nlinarith)
  have hsum : ∑ i, F.values p i = circleEval c p.1 p.2 := by
    simp only [values, eval_pair, ← circlePairLinear_apply, c, map_sum]
  rw [hsum]
  apply pos_of_mul_pos_right _ hb.le
  have h : c 0 * circleEval c p.1 p.2 =
      (c 0*p.1-c 1)^2 + (c 0*p.2-c 2)^2 + 8 := by
    unfold circleEval
    unfold circlePair at hn
    linear_combination -hn
  rw [h]
  positivity

private theorem pair_nonneg (v : Fin 4 → ℝ) (ht : 0 < ∑ i, v i)
    (hc : 2 * (∑ i, v i ^ 2) = (∑ i, v i)^2) {i j : Fin 4} (h : i ≠ j) :
    0 ≤ v i + v j := by
  let t := ∑ k, v k
  have H := Finset.sum_nonneg (s := Finset.univ) (fun k _ =>
    sq_nonneg (v k - t/2 + (if k = i then t/2 else 0) + (if k = j then t/2 else 0)))
  have he (k : Fin 4) :
      (v k - t/2 + (if k = i then t/2 else 0) + (if k = j then t/2 else 0))^2 =
      v k ^ 2 - t*v k + t^2/4 + (if k = i then t*v k - t^2/4 else 0) +
        (if k = j then t*v k - t^2/4 else 0) := by
    by_cases hi : k = i
    · subst k; simp [h]
    · simp only [ite_eq_right hi]
      by_cases hj : k = j <;> simp [hj]; ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at H
  apply nonneg_of_mul_nonneg_right _ ht
  dsimp [t] at H
  nlinarith only [H,hc]

theorem values_pair_nonneg (F : CircleFrame) (p : ℝ × ℝ) {i j : Fin 4} (h : i ≠ j) :
    0 ≤ F.values p i + F.values p j :=
  pair_nonneg _ (F.values_total_pos p) (F.values_cone p) h

theorem values_flip (F : CircleFrame) (p : ℝ × ℝ) (i : Fin 4) :
    (F.flip i).values p i = 2 * (∑ j, F.values p j) - 3 * F.values p i := by
  simp only [values, flip_circle_same, eval_pair, ← circlePairLinear_apply,
    opposite, map_sub, map_sum, map_smul, smul_eq_mul]

end Kontorovich.ApollonianLocalGlobal.CircleFrame
