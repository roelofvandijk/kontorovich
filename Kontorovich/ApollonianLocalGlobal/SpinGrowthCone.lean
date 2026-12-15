module

public import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Mathlib.Tactic.Linarith

noncomputable section

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal.Growth

private def squareSum (x : RealQuad) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private def afterReflection (x : RealQuad) (i : Fin 4) : Prop :=
  (∀ j, 1 ≤ x j) ∧ 0 < -realFace x i ∧ ∀ j, j ≠ i → -realFace x i < realFace x j

private theorem lorentzInvariant (w : List (Fin 4)) :
    let x := realOrbit (fun _ => 1) w
    realHeight x ^ 2 - 2 * squareSum x = 8 := by
  have same (i : Fin 4) (y : RealQuad) :
      realHeight (realReflect i y) ^ 2 - 2 * squareSum (realReflect i y) =
        realHeight y ^ 2 - 2 * squareSum y := by
    fin_cases i <;> norm_num [realHeight, realReflect, squareSum] <;> ring
  have preserve (v : List (Fin 4)) (y : RealQuad) :
      realHeight (realOrbit y v) ^ 2 - 2 * squareSum (realOrbit y v) =
        realHeight y ^ 2 - 2 * squareSum y := by
    induction v generalizing y with
    | nil => rfl
    | cons i v ih =>
      change realHeight (realOrbit (realReflect i y) v) ^ 2 -
        2 * squareSum (realOrbit (realReflect i y) v) = _
      rw [ih, same]
  exact (preserve w (fun _ => 1)).trans (by norm_num [realHeight, squareSum])

private theorem orbitFaceStatus (w : List (Fin 4)) (hw : w.IsChain (· ≠ ·)) :
    let x := realOrbit (fun _ => 1) w
    (realHeight x = 4 ∧ ∀ i, 0 < realFace x i) ∨ ∃ i, afterReflection x i := by
  have step (y : RealQuad) (i : Fin 4) (hy : ∀ k, 1 ≤ y k)
      (hi : 0 < realFace y i)
      (hpair : ∀ j, j ≠ i → 0 < realFace y i + realFace y j) :
      afterReflection (realReflect i y) i := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k
        simp [realReflect]
        unfold realFace at hi
        linarith [hy i]
      · simpa [realReflect, hk] using hy k
    · rwa [realReflect_face_self, neg_neg]
    · intro j hj
      rw [realReflect_face_self, realReflect_face_of_ne y hj]
      linarith [hpair j hj]
  have follow (v : List (Fin 4)) {y : RealQuad} {i : Fin 4}
      (hv : (i :: v).IsChain (· ≠ ·)) (hy : afterReflection y i) :
      ∃ k, afterReflection (realOrbit y v) k := by
    induction v generalizing y i with
    | nil => exact ⟨i, hy⟩
    | cons j v ih =>
      have hji : j ≠ i := hv.rel.symm
      have hj : 0 < realFace y j := by linarith [hy.2.1, hy.2.2 j hji]
      refine ih hv.tail (step y j hy.1 hj ?_)
      intro k hkj
      by_cases hki : k = i
      · subst k
        linarith [hy.2.2 j hji]
      · linarith [hy.2.1, hy.2.2 k hki]
  have hbase (i : Fin 4) : realFace (fun _ => 1) i = 2 := by
    norm_num [realFace, realHeight]
  cases w with
  | nil =>
    exact Or.inl ⟨by norm_num [realOrbit, realHeight], fun i => by rw [realOrbit, List.foldl_nil, hbase]; norm_num⟩
  | cons i w =>
    have hs := step (fun _ => 1) i (fun _ => le_rfl) (by rw [hbase]; norm_num)
      (by intro j _; rw [hbase, hbase]; norm_num)
    exact Or.inr (follow w hw hs)

theorem cone (x : RealQuad) (hx : ∃ w, x = realOrbit (fun _ => 1) w) :
    0 < realHeight x ∧
      ((realHeight x = 4 ∧ ∀ i, 0 < realFace x i) ∨
        ∃ i, 0 < -realFace x i ∧ -realFace x i ≤ realHeight x / 2 ∧
          (∀ j, j ≠ i → -realFace x i < realFace x j ∧ realFace x j ≤ realHeight x) ∧
          (∀ j k, j ≠ i → k ≠ i → j ≠ k →
            (-realFace x i) * (realFace x j + realFace x k) ≤ realFace x j * realFace x k)) := by
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨r, hr, _, he, _⟩ := realOrbit_reduce w
  rw [← he (fun _ => 1)]
  let y := realOrbit (fun _ => 1) r
  have hn : realHeight y ^ 2 - 2 * squareSum y = 8 := lorentzInvariant r
  have hstatus : (realHeight y = 4 ∧ ∀ i, 0 < realFace y i) ∨ ∃ i, afterReflection y i :=
    orbitFaceStatus r hr
  rcases hstatus with ⟨hh, hf⟩ | ⟨i, hcoord, hp, hfaces⟩
  · exact ⟨by linarith only [hh], Or.inl ⟨hh, hf⟩⟩
  have hs : 0 < realHeight y := by
    unfold realHeight
    linarith only [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  refine ⟨hs, Or.inr ⟨i, hp, ?_, ?_, ?_⟩⟩
  · have hsq : y i ^ 2 ≤ squareSum y := by
      fin_cases i <;> norm_num [squareSum] <;>
        nlinarith only [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    unfold realFace
    by_contra! h
    have hu : 0 < y i - 3 * realHeight y / 4 := by linarith only [h]
    have hv : 0 < y i + 3 * realHeight y / 4 := by linarith only [hs, hcoord i]
    nlinarith only [hsq, hn, mul_pos hu hv, sq_nonneg (realHeight y)]
  · intro j hj
    exact ⟨hfaces j hj, by unfold realFace; linarith only [hcoord j]⟩
  · intro j k hji hki hjk
    have hsq : squareSum y =
        y i ^ 2 + y j ^ 2 + y k ^ 2 + (realHeight y - y i - y j - y k) ^ 2 := by
      clear hp hfaces hcoord hs hn hr he
      fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals first
        | exact (hji rfl).elim
        | exact (hki rfl).elim
        | exact (hjk rfl).elim
        | norm_num [squareSum, realHeight]
          ring
    have hidentity :
        realFace y j * realFace y k + realFace y i * (realFace y j + realFace y k) =
        realHeight y ^ 2 - 2 * squareSum y + 4 * (realHeight y - y i - y j - y k) ^ 2 := by
      rw [hsq]
      unfold realFace
      ring
    rw [hn] at hidentity
    nlinarith only [hidentity, sq_nonneg (realHeight y - y i - y j - y k)]

end Kontorovich.ApollonianLocalGlobal.Growth
