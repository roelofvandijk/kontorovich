module
public import Kontorovich.ApollonianLocalGlobal.BoundarySupport
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Kontorovich.ApollonianLocalGlobal.SpinChamber
import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The fundamental strip at the north pole. The level-one reflection
orbit stays in the nonnegative Descartes cone. At the boundary the last
two coordinates give 0 ≤ Im w ≤ 2 in the finite complex plane. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

theorem h3_reflection_cone (x : RealQuad) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ realFace x i) (w : List (Fin 4)) :
    ∀ i, 0 ≤ realOrbit x w i := by
  obtain ⟨v,hv,_,he,_⟩ := realOrbit_reduce w
  rw [← he x]
  have aux (l : List (Fin 4)) (y : RealQuad) (hy : ∀ i, 0 ≤ y i)
      (hl : l.IsChain (· ≠ ·)) (h : ∀ i ∈ l.head?, 0 ≤ realFace y i)
      (hp : ∀ i j, i ≠ j → 0 ≤ realFace y i + realFace y j) :
      ∀ i, 0 ≤ realOrbit y l i := by
    induction l generalizing y with
    | nil => exact hy
    | cons i l ih =>
      have hi := h i (by simp)
      apply ih (realReflect i y) _ hl.tail
      · intro j hj
        have hji : j ≠ i := by
          cases l with
          | nil => simp at hj
          | cons k l => simp at hj; subst j; exact hl.rel.symm
        rw [realReflect_face_of_ne _ hji]
        linarith [hp j i hji]
      · intro j k hjk
        by_cases hj : j = i
        · subst j
          rw [realReflect_face_self, realReflect_face_of_ne _ hjk.symm]
          linarith [hp i k hjk]
        by_cases hk : k = i
        · subst k
          rw [realReflect_face_self, realReflect_face_of_ne _ hj]
          linarith [hp j i hj]
        rw [realReflect_face_of_ne _ hj, realReflect_face_of_ne _ hk]
        linarith [hp j k hjk]
      · intro j
        by_cases hj : j = i
        · subst j
          simp [realReflect]
          unfold realFace at hi
          linarith [hy i]
        simpa [realReflect, hj] using hy j
  exact aux v x hx hv (fun i _ => hf i) (fun i j _ => add_nonneg (hf i) (hf j))

theorem h3_orbit_strip (A : BisectorCartan) (g : bkAppendixH3Subgroup 1) :
    0 ≤ (orbitalDirection A g.val 0 1).im ∧
      (orbitalDirection A g.val 0 1).im ≤ 2 * (orbitalDirection A g.val 1 1).re := by
  have hc : ∀ i, 0 ≤ decodeSpin (bisectorHyperbolicAction g.val 1) i := by
    obtain ⟨g,hg⟩ := g
    rw [spin_level_one] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    let a : bkAppendixGroup := ⟨k,hk⟩
    rw [decodeSpin_action a _ (by simp)]
    apply h3_reflection_cone
    · intro i
      fin_cases i <;> norm_num [decodeSpin, Matrix.one_apply]
    · intro i
      fin_cases i <;> norm_num [realFace, realHeight, decodeSpin, Matrix.one_apply]
  have h₂ := hc 2
  have h₃ := hc 3
  simp [decodeSpin] at h₂ h₃
  simp only [orbitalDirection, Matrix.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (by linarith)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem h3_limit_strip (A : BisectorCartan) (v : BisectorSphere)
    (hv : v ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) :
    0 ≤ v.val 1 ∧ v.val 1 ≤ 2 * (1 - v.val 2) := by
  let G := bkAppendixH3Subgroup 1
  change MapClusterPt v (cofinite : Filter G) (fun g : G => A.left g.val) at hv
  obtain ⟨U,hU,h⟩ := mapClusterPt_iff_ultrafilter.mp hv
  let L := (U : Filter G)
  have ht := (orbitalDirection_limit G A (spin_height_finite 1)).mono_left
    hU
  have hc := (boundary_spinLine_continuous.tendsto v).comp h
  have H : Tendsto (fun g : G => orbitalDirection A g.val) L (𝓝 (spinLine v)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht.add hc
  have h₁ := ((show Continuous (fun X : BisectorMatrix => (X 0 1).im) by fun_prop).tendsto _).comp H
  have h₂ := ((show Continuous (fun X : BisectorMatrix => 2 * (X 1 1).re) by fun_prop).tendsto _).comp H
  have ha := ge_of_tendsto h₁ (Eventually.of_forall fun g => (h3_orbit_strip A g).1)
  have hb := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun g => (h3_orbit_strip A g).2)
  simp [spinLine] at ha hb
  constructor <;> linarith

end Kontorovich.ApollonianLocalGlobal
