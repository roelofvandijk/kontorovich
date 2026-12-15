module

public import Kontorovich.ApollonianLocalGlobal.GapTransfer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The congruence images and generating sets in Varjú’s Appendix A. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical

noncomputable section

/-- Entrywise reduction of integral determinant-one matrices. -/
def sl2CongruenceReduction (q : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q))

/-- Reduce the fixed generators modulo the level and discard repetitions. -/
def sl2CongruenceGenerators (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (S : Finset H) (q : ℕ) : Finset (H.map (sl2CongruenceReduction q)) :=
  S.image ((sl2CongruenceReduction q).subgroupMap H)

end
end Kontorovich.ApollonianLocalGlobal
