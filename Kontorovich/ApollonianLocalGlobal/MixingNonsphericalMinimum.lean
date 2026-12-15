module

public import Kontorovich.ApollonianLocalGlobal.MixingTransfer
import all Kontorovich.ApollonianLocalGlobal.MixingRepTempered
import Mathlib.Data.Nat.Find

/-! The least nonzero compact type in an `SL₂(ℂ)` unitary action. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The compact type of degree zero vanishes when there are no compact-fixed vectors. -/
public theorem bkKTypeProj_zero_of_kFixed_eq_bot (ρ : BKUnitaryAction V)
    (hK : bkKFixedSubspace ρ = ⊥) : bkKTypeProj ρ 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change bkKTypeProj ρ 0 v = 0
  rw [← bk_isotypic_eq_ktype]
  have hv := bkIsotypicProj_zero_mem_kFixed ρ v
  simpa only [hK, Submodule.mem_bot] using hv

/-- At least one compact isotypic projection of a nonzero action space is nonzero. -/
public theorem bk_exists_nonzero_ktype [Nontrivial V] (ρ : BKUnitaryAction V) :
    ∃ n : ℕ, bkKTypeProj ρ n ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_contra h
  apply hv
  apply bkIsotypicProj_eq_zero_of_all_zero ρ
  intro n
  have hn : bkKTypeProj ρ n = 0 := not_not.mp (fun hneq => h ⟨n, hneq⟩)
  rw [bk_isotypic_eq_ktype, hn]
  rfl

/-- A nonzero action space has a least compact type. -/
public theorem bk_exists_least_nonzero_ktype [Nontrivial V] (ρ : BKUnitaryAction V) :
    ∃ n : ℕ, bkKTypeProj ρ n ≠ 0 ∧ ∀ m < n, bkKTypeProj ρ m = 0 := by
  classical
  let h := bk_exists_nonzero_ktype ρ
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  exact fun m hm => not_not.mp (Nat.find_min h hm)

/-- The least compact type has positive degree in the absence of compact-fixed vectors. -/
public theorem bk_exists_pos_least_nonzero_ktype [Nontrivial V] (ρ : BKUnitaryAction V)
    (hK : bkKFixedSubspace ρ = ⊥) :
    ∃ n : ℕ, 0 < n ∧ bkKTypeProj ρ n ≠ 0 ∧ ∀ m < n, bkKTypeProj ρ m = 0 := by
  obtain ⟨n, hn, hmin⟩ := bk_exists_least_nonzero_ktype ρ
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn, hmin⟩
  rintro rfl
  exact hn (bkKTypeProj_zero_of_kFixed_eq_bot ρ hK)

end Kontorovich.ApollonianLocalGlobal
