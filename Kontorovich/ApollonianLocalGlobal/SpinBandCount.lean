module

public import Kontorovich.ApollonianLocalGlobal.SpinList
public import Kontorovich.ApollonianLocalGlobal.CapRadius

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.MetricSpace.ProperSpace

/-! BK (3.4). Count the selected signed representatives of the spin
annulus using a finite cover of each compact angular coordinate. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset MeasureTheory
open scoped Matrix Classical

/-- A fixed finite cover of the sphere by open caps of radius one. -/
theorem exists_radiusOne_cap_cover :
    ∃ F : Finset BisectorSphere, ∀ x : BisectorSphere,
      ∃ y ∈ F, x ∈ bisectorCap y 1 := by
  obtain ⟨F,hF⟩ := (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere)).elim_finite_subcover
    (fun x => bisectorCap x 1) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, by simp [bisectorCap]⟩)
  refine ⟨F,fun x => ?_⟩
  simpa using hF (Set.mem_univ x)

theorem bisector_radial_pos_of_two_lt (A : BisectorCartan) (g : BisectorSL2)
    (hg : 2 < bisectorFrobeniusSq g) : 0 < A.radial g := by
  apply (A.radial_pos g).mpr
  intro he
  have ht : (((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)).trace).re =
      bisectorFrobeniusSq g := by
    norm_num [bisectorFrobeniusSq, Matrix.trace_fin_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
      Complex.normSq_apply]
    ring
  rw [he] at ht
  have h : ((1 : BisectorMatrix).trace).re = 2 := by norm_num [Matrix.trace_fin_two]
  linarith only [ht,h,hg]

/-- Every retained index contributes its chosen sign to one pair of caps.
All caps are counted on the full turn and at radius twice the band scale. -/
private theorem SpinList.card_le_caps_with_radii {Y : ℝ} (L : SpinList Y) (hY : 2 < Y)
    (A : BisectorCartan) (F : Finset BisectorSphere) (rad : BisectorSphere → ℝ)
    (hF : ∀ x : BisectorSphere, ∃ y ∈ F, x ∈ bisectorCap y (rad y)) :
    (L.indices.card:ℝ) ≤
      ∑ p ∈ F ×ˢ F, ((bisectorBall (bkAppendixH3Subgroup 1) A
        (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc (2*Y)).ncard:ℝ) := by
  let G (i : ℕ) := bkAppendixSpinEmbedding (L.lift i).val
  let ball (p : BisectorSphere × BisectorSphere) :=
    bisectorBall (bkAppendixH3Subgroup 1) A
      (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc (2*Y)
  have hfin (p : BisectorSphere × BisectorSphere) : (ball p).Finite :=
    (spin_height_finite 1 (2*Y)).subset fun g hg => ⟨hg.1, hg.2.2.2.2.2⟩
  let B (p : BisectorSphere × BisectorSphere) := (hfin p).toFinset
  have hMaps : Set.MapsTo G (L.indices : Set ℕ) (↑((F ×ˢ F).biUnion B) : Set BisectorSL2) := by
    intro i hi
    have hg := L.inside i hi
    obtain ⟨x,hx,hx'⟩ := hF (A.left (G i))
    obtain ⟨y,hy,hy'⟩ := hF (sphereNeg (A.right (G i)))
    have harc : A.twist (G i) ∈ bisectorArc bisectorFullArc := by
      exact ⟨0, by simpa [bisectorFullArc] using A.twist_range (G i)⟩
    exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      (Set.Finite.mem_toFinset _).mpr ⟨hg.1,
        bisector_radial_pos_of_two_lt A _ (hY.trans_le hg.2.1),
        hx',hy',harc,hg.2.2⟩⟩
  have hInj : (L.indices : Set ℕ).InjOn G := by
    intro i hi j hj hij
    apply L.unique i hi j hj
    left
    apply Matrix.SpecialLinearGroup.ext
    intro k l
    apply GaussianInt.toComplex_injective
    exact congrArg (fun z : BisectorSL2 => z k l) hij
  have hcard := (Finset.card_le_card_of_injOn G hMaps hInj).trans
    (Finset.card_biUnion_le (s := F ×ˢ F) (t := B))
  refine (Nat.cast_le.mpr hcard).trans_eq ?_
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [Set.ncard_eq_toFinset_card _ (hfin p)]

/-- The cap sum with radius one at every center. -/
private theorem SpinList.card_le_caps {Y : ℝ} (L : SpinList Y) (hY : 2 < Y)
    (A : BisectorCartan) (F : Finset BisectorSphere)
    (hF : ∀ x : BisectorSphere, ∃ y ∈ F, x ∈ bisectorCap y 1) :
    (L.indices.card:ℝ) ≤
      ∑ p ∈ F ×ˢ F, ((bisectorBall (bkAppendixH3Subgroup 1) A
        (bisectorCap p.1 1) (bisectorCap p.2 1) bisectorFullArc (2*Y)).ncard:ℝ) :=
  L.card_le_caps_with_radii hY A F (fun _ => 1) hF

/-- BK (3.4) for the concrete signed list. Enlarge each radius-one cap to
a radius with the uniform square-root boundary bound. -/
theorem spinList_card_le_rpow (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (cap : CapRate A δ 8 (1/2) ν) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 2 < Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ L : SpinList Y, (L.indices.card:ℝ) ≤ C*Y^δ := by
  obtain ⟨F,hF⟩ := exists_radiusOne_cap_cover
  choose rad hrad hboundary using (exists_bisector_cap_radius ν)
  have hcover (x : BisectorSphere) : ∃ y ∈ F, x ∈ bisectorCap y (rad y) := by
    obtain ⟨y,hy,hy'⟩ := hF x
    exact ⟨y,hy,hy'.trans_le (hrad y).1⟩
  obtain ⟨c,θ,B,T₀,hc,hθ,hθδ,hB,hT₀,hcount⟩ := cap
  have hthreshold : (2:ℝ) < max 3 T₀ :=
    lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) (le_max_left _ _)
  refine ⟨(F.card:ℝ)^2*(c+B)*2^δ + 1,max 3 T₀,by positivity,hthreshold,?_⟩
  intro Y hY L
  have hY₃ : 3 ≤ Y := (le_max_left _ _).trans hY
  have hY₂ : 2 < Y := by linarith
  have hT : T₀ ≤ 2*Y := (le_max_right _ _).trans (hY.trans (by linarith))
  have hcap (x : BisectorSphere) : (ν (bisectorCap x (rad x))).toReal ≤ 1 := by
    have hmono : ν (bisectorCap x (rad x)) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    simpa using ENNReal.toReal_mono (measure_ne_top ν Set.univ) hmono
  have hp (p : BisectorSphere × BisectorSphere) :
      ((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2))
        bisectorFullArc (2*Y)).ncard:ℝ) ≤ (c+B)*(2*Y)^δ := by
    have he := (abs_le.mp (hcount p.1 p.2 (rad p.1) (rad p.2)
      (zero_le_one.trans (hrad p.1).1) (hrad p.1).2 (zero_le_one.trans (hrad p.2).1)
      (hrad p.2).2 (hboundary p.1) (hboundary p.2) (2*Y) hT)).2
    have hmain : c * (ν (bisectorCap p.1 (rad p.1))).toReal *
        (ν (bisectorCap p.2 (rad p.2))).toReal ≤ c := by
      calc
        _ ≤ c * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hcap p.1) hc.le)
          (hcap p.2) ENNReal.toReal_nonneg (by positivity)
        _ = _ := by ring
    have hm := mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ (2*Y)^δ)
    have herror := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*Y) hθδ.le) hB
    change _ - c * (ν (bisectorCap p.1 (rad p.1))).toReal * (ν (bisectorCap p.2 (rad p.2))).toReal *
      1 * (2*Y)^δ ≤ _ at he
    rw [add_mul]
    linarith only [he,hm,herror]
  calc
    _ ≤ _ := L.card_le_caps_with_radii hY₂ A F rad hcover
    _ ≤ ∑ _p ∈ F ×ˢ F, (c+B)*(2*Y)^δ := sum_le_sum fun p _ => hp p
    _ = (F.card:ℝ)^2*(c+B)*2^δ*Y^δ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity)

end Kontorovich.ApollonianLocalGlobal
