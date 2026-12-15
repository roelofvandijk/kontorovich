module

public import Kontorovich.ApollonianLocalGlobal.SpinGrowth
public import Kontorovich.ApollonianLocalGlobal.SpinGrowthSum
public import Kontorovich.ApollonianLocalGlobal.SpinGrowthCone
public import Kontorovich.ApollonianLocalGlobal.SpinGrowthBridge

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
namespace Growth
open Finset
open scoped Classical

local notation "u" => (7 / 4 : ℝ)
local notation "l" => (101 / 100 : ℝ)

private theorem positive (z : State) : 0 < realHeight (point z) :=
  (cone _ (point_word z)).1

private theorem finite_height (A : BisectorCartan) (R : ℝ) :
    {z : State | realHeight (point z) ≤ R}.Finite := by
  obtain ⟨C,hC,h⟩ := height_compare A
  let T := 2*(C*R)+1
  have hf : {g : G | bisectorFrobeniusSq g.val < T}.Finite :=
    ((spin_height_finite 1 T).preimage (f := fun g : G ↦ g.val)
      Subtype.val_injective.injOn).subset fun g hg ↦ ⟨g.property,hg⟩
  apply (hf.prod (Set.finite_univ (α := Bool))).subset
  intro z hz
  change realHeight (point z) ≤ R at hz
  refine ⟨?_, Set.mem_univ _⟩
  change bisectorFrobeniusSq z.1.val < 2*(C*R)+1
  linarith only [(radial_frobenius A z.1.val).2,(h z).1,mul_le_mul_of_nonneg_left hz hC.le]

private theorem upper_summable (A : BisectorCartan) :
    Summable (fun z : State ↦ (realHeight (point z))^(-u)/16) := by
  apply converges (fun z ↦ realHeight (point z)) step (fun i z ↦ up (point z) i) _
    (finite_height A) step_inv
  · intro i z
    rw [point_step]
    exact (signs _ _).1
  · intro i z hz
    rw [point_step, realHeight_reflect] at hz
    rw [up, ite_eq_left (show 0 < realFace (point z) i by linarith)]
    exact Real.rpow_nonneg (by linarith) _
  · intro z
    exact div_nonneg (Real.rpow_nonneg (positive z).le _) (by norm_num)
  · intro z hz
    obtain ⟨hh,h⟩ := cone _ (point_word z)
    rcases h with ⟨he,_⟩|⟨i,hp,hs,hb,hc⟩
    · exact (ne_of_gt hz he).elim
    · exact (balance _ hh i hp hs hb hc).1

private theorem lower_diverges : ¬ Summable (fun z : State ↦ (realHeight (point z))^(-l)) := by
  apply diverges step (fun i z ↦ low (point z) i) _ step_inv
  · intro i z
    rw [point_step]
    exact (signs _ _).2
  · exact fun i z ↦ low_bound _ (positive z) i
  · intro z
    obtain ⟨hh,h⟩ := cone _ (point_word z)
    rcases h with ⟨_,hr⟩|⟨i,hp,hs,hb,hc⟩
    · apply Finset.sum_pos _ univ_nonempty
      intro i _
      rw [low, ite_eq_left (hr i), realHeight_reflect]
      exact Real.rpow_pos_of_pos (by linarith [hr i]) _
    · exact (balance _ hh i hp hs hb hc).2

private theorem series_upper (A : BisectorCartan) :
    Summable (fun g : G ↦ Real.exp (-u * A.radial g.val)) := by
  obtain ⟨C,hC,h⟩ := height_compare A
  have hf : Function.Injective (fun g : G ↦ ((g,false) : State)) :=
    fun _ _ he ↦ congrArg Prod.fst he
  have hs := ((upper_summable A).comp_injective hf).mul_left (C^u * 16)
  refine hs.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) ?_
  intro g
  change Real.exp (-u * A.radial g.val) ≤ C^u * 16 * (realHeight (point (g,false)) ^ (-u) / 16)
  rw [mul_comm (-u), Real.exp_mul]
  exact (scalar_compare u _ _ C (by norm_num) (Real.exp_pos _) (positive (g,false)) hC
    (h (g,false)).2).trans_eq (by ring)

private theorem series_lower (A : BisectorCartan) :
    ¬ Summable (fun g : G ↦ Real.exp (-l * A.radial g.val)) := by
  intro hs
  obtain ⟨C,hC,h⟩ := height_compare A
  apply lower_diverges
  have hsum : Summable (fun z : State ↦ Real.exp (-l * A.radial z.1.val)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, two_mul] using hs.mul_left 2
  apply (hsum.mul_left (C^l)).of_nonneg_of_le
  · exact fun z ↦ (Real.rpow_pos_of_pos (positive z) _).le
  intro z
  rw [mul_comm (-l), Real.exp_mul]
  exact scalar_compare l _ _ _ (by norm_num) (positive z) (Real.exp_pos _) hC (h z).1

/-- BK Remark 4.2. The orbital exponent lies in the closed interval [101/100, 7/4].
No identification with the Hausdorff dimension is used. -/
theorem exponent_bounds (A : BisectorCartan) :
    l ≤ bisectorCriticalExponent (bkAppendixH3Subgroup 1) A ∧
    bisectorCriticalExponent (bkAppendixH3Subgroup 1) A ≤ u := by
  let S := {s : ℝ | Summable (fun g : G ↦ Real.exp (-s * A.radial g.val))}
  have hu : u ∈ S := series_upper A
  have hl : l ∈ lowerBounds S := by
    intro s hs
    by_contra! h
    apply series_lower A
    exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun g ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg h.le) (A.radial_nonneg _))) hs
  exact ⟨le_csInf ⟨u,hu⟩ hl, csInf_le ⟨l,hl⟩ hu⟩

end Growth
end Kontorovich.ApollonianLocalGlobal
