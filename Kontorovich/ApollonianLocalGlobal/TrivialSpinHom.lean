module

public import Kontorovich.ApollonianLocalGlobal.SpinHaar
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.NormNum

/-! The complex spin group has trivial abelianization. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_hom_trivial {G : Type*} [CommMonoid G]
    (f : BKSpinGroup →* G) (g : BKSpinGroup) : f g = 1 := by
  have hc : commutator BKSpinGroup = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)
  have hg : g ∈ commutator BKSpinGroup := by rw [hc]; exact Subgroup.mem_top g
  have he := Group.Abelianization.commutator_le_ker f.toHomUnits hg
  rw [MonoidHom.ker_toHomUnits] at he
  exact MonoidHom.mem_ker.mp he

end Kontorovich.ApollonianLocalGlobal
