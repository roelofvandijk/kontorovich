module
public import Kontorovich.ApollonianLocalGlobal.ChamberMoves
public import Kontorovich.ApollonianLocalGlobal.ChamberFaces

/-! BK §4.1. The six sides of the even reflection domain give the geometric
finiteness hypothesis in the bisector count. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_finite_domain : bisectorFiniteSideDomain (bkAppendixH3Subgroup 1) := by
  refine ⟨chamberFaces, ⟨chamberInteriorPoint, chamberInteriorPoint_hyperbolic,
    chamberInteriorPoint_interior⟩, ?_, ?_⟩
  · intro X hX
    obtain ⟨g,hg,h⟩ := chamber_cover X hX
    exact ⟨g,hg,(chamberFaces_closed _ (bisectorHyperbolicAction_point g hX).1).2 h⟩
  · intro X hX hx g hg hy
    exact chamber_center X hX ((chamberFaces_interior X hX.1).1 hx) g hg
      ((chamberFaces_interior _ (bisectorHyperbolicAction_point g hX).1).1 hy)

end Kontorovich.ApollonianLocalGlobal
