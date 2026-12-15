module

public import Kontorovich.ApollonianLocalGlobal.MinorRanges
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Reindex the reduced numerators in BK §§8–9 by the units of the outer
modulus. The common real integration domain remains unchanged. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset AddCircle MeasureTheory

private theorem sum_reduced_residues_eq_sum_units {c : ℕ} [NeZero c] {A : Type*}
    [AddCommMonoid A] (F : ℕ → A) :
    (∑ a ∈ (range c).filter (Nat.Coprime · c), F a) = ∑ r : (ZMod c)ˣ, F r.val.val := by
  symm
  refine Finset.sum_nbij (fun r : (ZMod c)ˣ => r.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r _
    exact mem_filter.mpr ⟨mem_range.mpr r.val.val_lt, ZMod.val_coe_unit_coprime r⟩
  · intro r _ r' _ he
    exact Units.ext (ZMod.val_injective c he)
  · intro a ha
    obtain ⟨hr, hc⟩ := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a hc, mem_univ _, ?_⟩
    change (↑(ZMod.unitOfCoprime a hc) : ZMod c).val = a
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp hr)]

private theorem arc_term_integrableOn_Icc (Z : Signal) (c a : ℕ) (l h : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖Z (arcCenter c a + (t : AddCircle (1 : ℝ)))‖^2)
      (Set.Icc l h) := by
  have hc : Continuous (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) := AddCircle.continuous_mk' _
  exact ((Z.continuous.comp (continuous_const.add hc)).norm.pow 2).continuousOn.integrableOn_Icc

theorem arc_unit_sum_integrableOn_Icc (Z : Signal) (c : ℕ) [NeZero c] (l h : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ ∑ r : (ZMod c)ˣ, ‖Z (arcCenter c r.val.val + (t : AddCircle (1 : ℝ)))‖^2)
      (Set.Icc l h) := by
  exact integrable_finsetSum univ fun r _ => arc_term_integrableOn_Icc Z c r.val.val l h

theorem arcEnergy_eq_integral_units (Z : Signal) (M c : ℕ) [NeZero c] :
    arcEnergy Z M c =
      ∫ t in Set.Icc (-(1 / ((c : ℝ) * M))) (1 / ((c : ℝ) * M)),
        ∑ r : (ZMod c)ˣ, ‖Z (arcCenter c r.val.val + (t : AddCircle (1 : ℝ)))‖^2 := by
  rw [arcEnergy, sum_reduced_residues_eq_sum_units]
  symm
  exact integral_finsetSum univ fun r _ => arc_term_integrableOn_Icc Z c r.val.val _ _

end Kontorovich.ApollonianLocalGlobal
