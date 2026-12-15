module
public import Kontorovich.ApollonianLocalGlobal.GeometryPacking
public import Kontorovich.ApollonianLocalGlobal.GeometryGaps
public import Kontorovich.ApollonianLocalGlobal.GeometryPlane
import Mathlib.Data.List.Chain

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal.CircleFrame

/-- Fill the gap opposite i. The three children are precisely the choices
other than the disk just inserted. Membership has a finite derivation. -/
inductive Fills : CircleFrame → Fin 4 → CircleCoordinates → Prop
  | insert {F : CircleFrame} {i : Fin 4} {c : CircleCoordinates}
      (unit : CircleUnit c) (touch : ∀ j, j ≠ i → CircleContact c (F.circle j))
      (inside : circleInterior c ⊆ F.gap i) : Fills F i c
  | child {F G : CircleFrame} {i j : Fin 4} {c : CircleCoordinates}
      (fixed : ∀ k, k ≠ i → G.circle k = F.circle k)
      (inside : circleInterior (G.circle i) ⊆ F.gap i)
      (h : i ≠ j) (next : Fills G j c) : Fills F i c

theorem inserted_frame {F G : CircleFrame} {i : Fin 4}
    (fixed : ∀ k, k ≠ i → G.circle k = F.circle k)
    (inside : circleInterior (G.circle i) ⊆ F.gap i) : G = F.flip i := by
  apply eq_of_circles
  funext k
  by_cases hk : k = i
  · subst k
    rw [flip_circle_same]
    exact (F.fills_gap_iff i _).mp ⟨G.unit i, fun j hj => by
      rw [← fixed j hj]
      exact G.tangent hj.symm, inside⟩
  · rw [flip_circle_other F hk, fixed k hk]

private theorem fills_opposite (F : CircleFrame) (i : Fin 4) : Fills F i (F.opposite i) := by
  refine .insert (F.opposite_unit i) ?_ (F.opposite_inside_gap i)
  intro j hj
  simpa only [flip_circle_same, flip_circle_other F hj] using
    (F.flip i).contact hj.symm

private theorem packing_flip (F : CircleFrame) (i : Fin 4) : (F.flip i).packing = F.packing := by
  ext c
  constructor
  · rintro ⟨w,j,h⟩
    exact ⟨i :: w,j,h⟩
  · rintro ⟨w,j,h⟩
    exact ⟨i :: w,j,by simpa only [follow, flip_twice] using h⟩

theorem packing_follow (F : CircleFrame) (w : List (Fin 4)) :
    (F.follow w).packing = F.packing := by
  induction w generalizing F with
  | nil => rfl
  | cons i w ih => rw [follow, ih, packing_flip]

private theorem Fills.mem {F : CircleFrame} {i : Fin 4} {c : CircleCoordinates}
    (h : Fills F i c) : c ∈ F.packing := by
  induction h with
  | @insert G j d hu ht hi =>
    exact ⟨[j], j, (G.flip_circle_same j).trans ((G.fills_gap_iff j d).mp ⟨hu,
      fun k hk => (ht k hk).tangent hu (G.unit k), hi⟩).symm⟩
  | child hfix hi _ _ ih => rwa [inserted_frame hfix hi, packing_flip] at ih

private theorem follow_reduce (F : CircleFrame) (w : List (Fin 4)) :
    ∃ r : List (Fin 4), r.IsChain (· ≠ ·) ∧ F.follow r = F.follow w := by
  induction w generalizing F with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons i w ih =>
    obtain ⟨r, hr, he⟩ := ih (F.flip i)
    cases r with
    | nil => exact ⟨[i], .singleton _, he⟩
    | cons j r =>
      by_cases h : i = j
      · subst j
        rw [follow, flip_twice] at he
        exact ⟨r, hr.tail, he⟩
      · exact ⟨i :: j :: r, hr.cons_cons h, he⟩

private theorem follow_gap (F : CircleFrame) (i : Fin 4) (w : List (Fin 4))
    (hr : (i :: w).IsChain (· ≠ ·)) (k : Fin 4) :
    (∃ j, F.circle j = (F.follow (i :: w)).circle k) ∨
      Fills F i ((F.follow (i :: w)).circle k) := by
  induction w generalizing i F with
  | nil =>
    by_cases h : k = i
    · subst k
      right
      rw [follow, follow, flip_circle_same]
      exact F.fills_opposite i
    · exact .inl ⟨k, (F.flip_circle_other h).symm⟩
  | cons j w ih =>
    rcases ih (F.flip i) j hr.tail with ⟨l,hl⟩ | h
    · by_cases he : l = i
      · subst l
        rw [flip_circle_same] at hl
        rw [follow, ← hl]
        exact .inr (F.fills_opposite i)
      · exact .inl ⟨l, (F.flip_circle_other he).symm.trans hl⟩
    · exact .inr (.child (G := F.flip i) (j := j) (fun _ hk => F.flip_circle_other hk)
        (by rw [flip_circle_same]; exact F.opposite_inside_gap i) hr.rel h)

/-- The set from all words agrees with recursive insertion in the four gaps. -/
theorem mem_packing_iff (F : CircleFrame) (c : CircleCoordinates) :
    c ∈ F.packing ↔ (∃ j, F.circle j = c) ∨ ∃ i, Fills F i c := by
  constructor
  · rintro ⟨w,k,rfl⟩
    obtain ⟨r,hr,he⟩ := F.follow_reduce w
    rw [← he]
    cases r with
    | nil => exact .inl ⟨k,rfl⟩
    | cons i w => exact (F.follow_gap i w hr k).imp_right fun h => ⟨i,h⟩
  · rintro (⟨j,rfl⟩ | ⟨i,h⟩)
    · exact ⟨[],j,rfl⟩
    · exact h.mem

end Kontorovich.ApollonianLocalGlobal.CircleFrame

