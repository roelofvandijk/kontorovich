module
public import Kontorovich.ApollonianLocalGlobal.SpinSharpWeighted

/-! BK (5.22). Count both signs in the support of the unfolded weighted test. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical


def spinOuter (Y : ℝ) := (spin_height_finite 1 (4*Y)).toFinset

private theorem spinOuter_caps (Y : ℝ) (A : BisectorCartan) (F : Finset BisectorSphere)
    (rad : BisectorSphere → ℝ)
    (hF : ∀ x : BisectorSphere, ∃ y ∈ F, x ∈ bisectorCap y (rad y)) :
    ((spinOuter Y).card:ℝ) ≤ ((spinOuter 1).card:ℝ) +
      ∑ p ∈ F ×ˢ F, ((bisectorBall (bkAppendixH3Subgroup 1) A
        (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc (4*Y)).ncard:ℝ) := by
  let ball (p : BisectorSphere × BisectorSphere) :=
    bisectorBall (bkAppendixH3Subgroup 1) A
      (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc (4*Y)
  have hfin (p) : (ball p).Finite :=
    (spin_height_finite 1 (4*Y)).subset fun g hg => ⟨hg.1, hg.2.2.2.2.2⟩
  let B (p : BisectorSphere × BisectorSphere) := (hfin p).toFinset
  have hi : spinOuter Y ⊆ spinOuter 1 ∪ (F ×ˢ F).biUnion B := by
    intro g hg
    have hh := (Set.Finite.mem_toFinset (spin_height_finite 1 (4*Y))).mp hg
    apply mem_union.mpr
    by_cases h : bisectorFrobeniusSq g ≤ 2
    · exact Or.inl ((Set.Finite.mem_toFinset (spin_height_finite 1 (4*1))).mpr ⟨hh.1,by linarith⟩)
    obtain ⟨x,hx,hx'⟩ := hF (A.left g)
    obtain ⟨y,hy,hy'⟩ := hF (sphereNeg (A.right g))
    have ht : A.twist g ∈ bisectorArc bisectorFullArc :=
      ⟨0, by simpa [bisectorFullArc] using A.twist_range g⟩
    exact Or.inr (mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      (Set.Finite.mem_toFinset _).mpr ⟨hh.1,bisector_radial_pos_of_two_lt A _ (lt_of_not_ge h),
        hx',hy',ht,hh.2⟩⟩)
  have hc := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := F ×ˢ F) (t := B)) _))
  refine (Nat.cast_le.mpr hc).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun p _ => by rw [Set.ncard_eq_toFinset_card _ (hfin p)])

theorem spinOuter_count (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (cap : CapRate A δ 8 (1/2) ν) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 2 < Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ((spinOuter Y).card:ℝ) ≤ C*Y^δ := by
  obtain ⟨F,hF⟩ := exists_radiusOne_cap_cover
  choose rad hrad hboundary using (exists_bisector_cap_radius ν)
  have hcover (x : BisectorSphere) : ∃ y ∈ F, x ∈ bisectorCap y (rad y) := by
    obtain ⟨y,hy,hy'⟩ := hF x
    exact ⟨y,hy,hy'.trans_le (hrad y).1⟩
  obtain ⟨c,θ,B,T₀,hc,hθ,hθδ,hB,hT₀,hcount⟩ := cap
  have hthreshold : (2:ℝ) < max 3 T₀ :=
    lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) (le_max_left _ _)
  refine ⟨(F.card:ℝ)^2*(c+B)*4^δ + ((spinOuter 1).card:ℝ) + 1,max 3 T₀,by positivity,hthreshold,?_⟩
  intro Y hY
  have hY₃ : 3 ≤ Y := (le_max_left _ _).trans hY
  have hY₂ : 2 < Y := by linarith
  have hT : T₀ ≤ 4*Y := (le_max_right _ _).trans (hY.trans (by linarith))
  have hcap (x : BisectorSphere) : (ν (bisectorCap x (rad x))).toReal ≤ 1 := by
    have hmono : ν (bisectorCap x (rad x)) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    simpa using ENNReal.toReal_mono (measure_ne_top ν Set.univ) hmono
  have hp (p : BisectorSphere × BisectorSphere) :
      ((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2))
        bisectorFullArc (4*Y)).ncard:ℝ) ≤ (c+B)*(4*Y)^δ := by
    have he := (abs_le.mp (hcount p.1 p.2 (rad p.1) (rad p.2)
      (zero_le_one.trans (hrad p.1).1) (hrad p.1).2 (zero_le_one.trans (hrad p.2).1)
      (hrad p.2).2 (hboundary p.1) (hboundary p.2) (4*Y) hT)).2
    have hmain : c * (ν (bisectorCap p.1 (rad p.1))).toReal *
        (ν (bisectorCap p.2 (rad p.2))).toReal ≤ c := by
      calc
        _ ≤ c * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hcap p.1) hc.le)
          (hcap p.2) ENNReal.toReal_nonneg (by positivity)
        _ = _ := by ring
    have hm := mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ (4*Y)^δ)
    have herror := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*Y) hθδ.le) hB
    change _ - c * (ν (bisectorCap p.1 (rad p.1))).toReal * (ν (bisectorCap p.2 (rad p.2))).toReal *
      1 * (4*Y)^δ ≤ _ at he
    rw [add_mul]
    linarith only [he,hm,herror]
  have hb : (∑ p ∈ F ×ˢ F, ((bisectorBall (bkAppendixH3Subgroup 1) A
      (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc (4*Y)).ncard:ℝ)) ≤
      (F.card:ℝ)^2*(c+B)*4^δ*Y^δ := by
    calc
    _ ≤ ∑ _p ∈ F ×ˢ F, (c+B)*(4*Y)^δ := sum_le_sum fun p _ => hp p
    _ = (F.card:ℝ)^2*(c+B)*4^δ*Y^δ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,Real.mul_rpow (by norm_num) (by positivity)]
      ring
  have h1 := mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith : 1 ≤ Y)
    (hθ.trans hθδ).le) (Nat.cast_nonneg (α := ℝ) (spinOuter 1).card)
  refine (spinOuter_caps Y A F rad hcover).trans ?_
  linarith only [hb,h1,show 0 ≤ Y^δ by positivity]

end Kontorovich.ApollonianLocalGlobal
