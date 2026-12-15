module
public import Kontorovich.ApollonianLocalGlobal.SpinWeightedCount

/-! BK (5.22). Upper bounds for a cover by moving sectors. Keep the angular mass when summing the main terms. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical


private theorem spin_short_radial (δ Y a b w : ℝ) (hd : 1 < δ) (hd' : δ < 2)
    (hy : 0 < Y) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 4*Y)
    (hw : b-a ≤ w*Y) : b^δ - a^δ ≤ 8*w*Y^δ := by
  have hb' := ha.trans_le hab
  have ht := Real.rpow_le_rpow_of_exponent_ge (div_pos ha hb') ((div_le_one hb').mpr hab) (LT.lt.le hd')
  rw [Real.div_rpow ha.le hb'.le,Real.div_rpow ha.le hb'.le,Real.rpow_two,Real.rpow_two] at ht
  have hp : b^(δ-1) ≤ 4*Y^(δ-1) := by
    refine (Real.rpow_le_rpow hb'.le hb (by linarith : 0 ≤ δ-1)).trans ?_
    rw [Real.mul_rpow (by norm_num) hy.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) (by linarith : δ-1 ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  have he (t : ℝ) (h : 0 < t) : t^δ = t*t^(δ-1) := by
    conv_lhs => rw [show δ = 1 + (δ-1) by ring,Real.rpow_add h,Real.rpow_one]
  have ht' := (div_le_div_iff₀ (by positivity : 0 < b^2) (by positivity : 0 < b^δ)).mp ht
  rw [he b hb'] at ht'
  have hc : a^2*b^(δ-1) ≤ a^δ*b := by
    apply (mul_le_mul_iff_right₀ hb').mp
    linarith only [ht']
  rw [he b hb',he Y hy]
  calc
    _ ≤ 2*(b-a)*b^(δ-1) := by
      apply (mul_le_mul_iff_right₀ hb').mp
      linarith only [hc,show 0 ≤ (b-a)^2*b^(δ-1) by positivity]
    _ ≤ 2*(w*Y)*(4*Y^(δ-1)) := mul_le_mul (by linarith) hp (by positivity)
      (by linarith)
    _ = _ := by ring

private theorem InnerCell.short_upper {ι : Type*} (V : InnerCell ι)
    (A : BisectorCartan) (ν : Measure BisectorSphere) (c B θ δ Y w : ℝ)
    (hc : 0 < c) (hb : 0 ≤ B) (ht : 0 < θ) (ht' : θ < δ)
    (hd : 1 < δ) (hd' : δ < 2) (hy : 0 < Y)
    (ha : 0 < V.lo) (hab : V.lo ≤ V.hi) (hz : V.hi ≤ 4*Y)
    (hw : V.hi - V.lo ≤ w*Y)
    (herr : |((V.region A).ncard:ℝ) - c * V.main ν δ| ≤ B * V.error θ) :
    ((V.region A).ncard:ℝ) ≤ (8*c*w*Y^δ)*V.angular ν + 32*B*Y^θ := by
  have hh (t : ℝ) (h : 0 < t) (h' : t ≤ 4*Y) : t^θ ≤ 16*Y^θ := by
    refine (Real.rpow_le_rpow h.le h' ht.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hy.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (ht'.trans hd').le).trans_eq (by rw [Real.rpow_two]; norm_num)
  have he : V.error θ ≤ 32*Y^θ := by
    unfold InnerCell.error
    linarith only [hh V.lo ha (hab.trans hz),hh V.hi (ha.trans_le hab) hz]
  have hw' := spin_short_radial δ Y _ _ w hd hd' hy ha hab hz hw
  have hn : 0 ≤ V.angular ν :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) V.arc.length_nonneg
  have hm := mul_le_mul_of_nonneg_left hw' (mul_nonneg hc.le hn)
  change |((V.region A).ncard:ℝ) - c * (V.angular ν * (V.hi^δ - V.lo^δ))| ≤ _ at herr
  linarith only [(abs_le.mp herr).2,hm,mul_le_mul_of_nonneg_left he hb]

private theorem spin_cover_sum {ι τ : Type*} (A : BisectorCartan)
    (H : Finset BisectorSL2) (S : Finset τ) (V : τ → InnerCell ι)
    (h : ∀ g ∈ H, ∃ i ∈ S, g ∈ (V i).region A) :
    (H.card:ℝ) ≤ ∑ i ∈ S, (((V i).region A).ncard:ℝ) := by
  let F (i) := ((V i).finite A).toFinset
  have hh : H ⊆ S.biUnion F := by
    intro g hg
    obtain ⟨i,hi,hu⟩ := h g hg
    exact mem_biUnion.mpr ⟨i,hi,(Set.Finite.mem_toFinset _).mpr hu⟩
  refine (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)).trans_eq ?_
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Set.ncard_eq_toFinset_card _ ((V i).finite A)]

theorem spin_moving_sector_count (A : BisectorCartan) (δ D κ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hd : 1 < δ) (hd' : δ < 2) (cap : CapRate A δ D κ ν) :
    ∃ c θ B R : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ R ∧ θ = cap.θ ∧
    ∀ (H : Finset BisectorSL2) (Y w : ℝ) (S : Finset ℕ) (V : ℕ → InnerCell ℕ),
      0 < Y → (∀ g ∈ H, ∃ i ∈ S, g ∈ (V i).region A) →
      (∀ i ∈ S, let X := V i
        0 ≤ X.r ∧ X.r ≤ 2 ∧ 0 ≤ X.u ∧ X.u ≤ 2 ∧
        bisectorCapBoundaryBound ν D κ X.left X.r ∧
        bisectorCapBoundaryBound ν D κ X.right X.u ∧ R ≤ X.lo ∧ X.lo ≤ X.hi ∧
        X.hi ≤ 4*Y ∧ X.hi - X.lo ≤ w*Y) →
      (H.card:ℝ) ≤ 8*c*w*Y^δ*(∑ i ∈ S, (V i).angular ν) + (S.card:ℝ)*(32*B*Y^θ) := by
  have h := cap.shells (spin_height_finite 1)
  rcases cap with ⟨c,θ,B,R,hc,ht,ht',hb,hr,hball⟩
  refine ⟨c,θ,B,R,hc,ht,ht',hb,hr,rfl,?_⟩
  intro H Y w S V hy hcover hcell
  refine (spin_cover_sum A H S V hcover).trans ?_
  refine le_trans (b := ∑ i ∈ S, ((8*c*w*Y^δ)*(V i).angular ν + 32*B*Y^θ)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨hl,hl',hu,hu',hx,hz,ha,hab,hhi,hw⟩ := hcell i hi
    refine (V i).short_upper A ν c B θ δ Y w hc hb ht ht' hd hd' hy
      (by linarith only [hr,ha]) hab hhi hw ?_
    have he := h _ _ _ _ hl hl' hu hu' hx hz _ _ ha hab
    unfold InnerCell.region InnerCell.main InnerCell.error
    simpa only [mul_assoc] using he
  · rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]

end Kontorovich.ApollonianLocalGlobal
