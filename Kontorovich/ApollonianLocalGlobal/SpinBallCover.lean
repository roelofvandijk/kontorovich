module
public import Kontorovich.ApollonianLocalGlobal.SpinRadialMoment
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real

/-! BK (5.10). Estimate Haar volume by translates of a fixed compact
Frobenius ball. The Haar normalization stays fixed across all levels. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ENNReal

def spinUnitBall : Set BKSpinGroup := {g | bisectorFrobeniusSq g ≤ 10}

theorem spin_volume_cover (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (Y : ℝ)
    (F : Finset BKSpinGroup) (hc : (F.card:ℝ) ≤ 1024*Y^2)
    (h : ∀ g : BKSpinGroup, bisectorFrobeniusSq g < 2*Y →
      ∃ k ∈ F, bisectorFrobeniusSq (k⁻¹*g) ≤ 10) :
    μ.real {g | bisectorFrobeniusSq g < 2*Y} ≤ (1024*μ.real spinUnitBall)*Y^2 := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let f (k : BKSpinGroup) := (fun g => k⁻¹*g) ⁻¹' spinUnitBall
  have he (k : BKSpinGroup) : μ (f k) = μ spinUnitBall := measure_preimage_mul μ _ _
  have hf : μ spinUnitBall < ⊤ := (isCompact_spin_radial_le 10).measure_lt_top
  have hu : μ (⋃ k ∈ F, f k) < ⊤ := by
    refine (measure_biUnion_finset_le F f).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun k _ => (he k).trans_lt hf
  have hsub : {g | bisectorFrobeniusSq g < 2*Y} ⊆ ⋃ k ∈ F, f k := by
    intro g hg
    obtain ⟨k,hk,hg'⟩ := h g hg
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,hg'⟩⟩
  have hm (k : BKSpinGroup) : μ.real (f k) = μ.real spinUnitBall := congrArg ENNReal.toReal (he k)
  refine (measureReal_mono hsub hu.ne).trans ((measureReal_biUnion_finset_le F f).trans ?_)
  simp only [hm,sum_const,nsmul_eq_mul]
  calc
    _ ≤ 1024*Y^2 * μ.real spinUnitBall := mul_le_mul_of_nonneg_right hc measureReal_nonneg
    _ = _ := by ring

theorem spin_centers_union (Y : ℝ) (S : Finset ℝ) (hs : (∑ t ∈ S, 256*Y/t) ≤ 1024*Y^2)
    (piece : ∀ t ∈ S, ∃ F : Finset BKSpinGroup, (F.card:ℝ) ≤ 256*Y/t ∧
      ∀ g : BKSpinGroup, bisectorFrobeniusSq g < 2*Y →
      let z := bkH3Act g (0,1)
      t ≤ z.2 → z.2 ≤ 2*t → ‖z.1‖^2 ≤ 4*Y*t →
      ∃ k ∈ F, bisectorFrobeniusSq (k⁻¹*g) ≤ 10)
    (hor : ∀ g : BKSpinGroup, bisectorFrobeniusSq g < 2*Y →
      let z := bkH3Act g (0,1)
      ∃ t ∈ S, t ≤ z.2 ∧ z.2 ≤ 2*t ∧ ‖z.1‖^2 ≤ 4*Y*t) :
    ∃ F : Finset BKSpinGroup, (F.card:ℝ) ≤ 1024*Y^2 ∧
      ∀ g : BKSpinGroup, bisectorFrobeniusSq g < 2*Y →
        ∃ k ∈ F, bisectorFrobeniusSq (k⁻¹*g) ≤ 10 := by
  choose! F hF hG using piece
  refine ⟨S.biUnion F,?_,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := S) (t := F))
    rw [Nat.cast_sum] at hh
    exact hh.trans ((sum_le_sum hF).trans hs)
  intro g hg
  obtain ⟨t,ht,hl,hu,hd⟩ := hor g hg
  obtain ⟨k,hk,hb⟩ := hG t ht g hg hl hu hd
  exact ⟨k,mem_biUnion.mpr ⟨t,ht,hk⟩,hb⟩

end Kontorovich.ApollonianLocalGlobal
