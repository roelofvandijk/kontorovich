module
public import Kontorovich.ApollonianLocalGlobal.GeometryFill
public import Kontorovich.ApollonianLocalGlobal.GeometryGaps

public section
namespace Kontorovich.ApollonianLocalGlobal.CircleFrame

/-- Descendants stay in their original open gap by the subdivision theorem. -/
private theorem Fills.inside {F : CircleFrame} {i : Fin 4} {c : CircleCoordinates}
    (h : Fills F i c) : circleInterior c ⊆ F.gap i := by
  induction h with
  | insert _ _ hi => exact hi
  | @child G H j k d hfix hi hj _ ih =>
    rw [inserted_frame hfix hi] at ih
    intro p hp
    exact ((G.gap_refined_iff j p).mpr ⟨k, hj.symm, ih hp⟩).1

/-- An initial disk and any different member of the recursively filled packing
have disjoint interiors, including in an exterior or half-plane configuration. -/
private theorem initial_disjoint (F : CircleFrame) (i : Fin 4) {c : CircleCoordinates}
    (hc : c ∈ F.packing) (hne : F.circle i ≠ c) :
    Disjoint (circleInterior (F.circle i)) (circleInterior c) := by
  rcases (F.mem_packing_iff c).mp hc with ⟨j,rfl⟩ | ⟨j,h⟩
  · exact F.interior_disjoint (fun he => hne (congrArg F.circle he))
  · rw [Set.disjoint_left]
    intro p hp hc'
    exact (h.inside hc').1 i |>.asymm hp

/-- Reroot at a frame containing the first circle. This proves global
non-overlap without assuming disjointness between different generations. -/
theorem packing_disjoint (F : CircleFrame) :
    F.packing.Pairwise fun c d => Disjoint (circleInterior c) (circleInterior d) := by
  rintro c ⟨w,i,rfl⟩ d hd hne
  exact (F.follow w).initial_disjoint i (by rwa [packing_follow]) hne

end Kontorovich.ApollonianLocalGlobal.CircleFrame
