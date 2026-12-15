module
public import Kontorovich.ApollonianLocalGlobal.SpinDomain
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! BK (5.5). Every frame has exactly one representative above the selected scalar point. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

theorem spinDomain_unique (q : ℕ) (g : BKSpinGroup) :
    ∃! k : bkAppendixH3Subgroup q, k.val*g ∈ spinDomain q := by
  have hz : spinFoot g ∈ bkH3 :=
    bkH3Act_mem g (show ((0,1) : BKH3Coordinates) ∈ bkH3 from (show (0:ℝ) < 1 by norm_num))
  obtain ⟨z,⟨hz',a,ha⟩,hu⟩ := h3BaseDomain_rep q hz
  let S := {k : bkAppendixH3Subgroup q | spinFoot (k.val*g) = z}
  have hs : S.Finite := (h3Level_finite q hz (h3Height z)).subset (by
    intro k hk
    change spinFoot (k.val*g) = z at hk
    rw [spinFoot_mul] at hk
    exact (congrArg h3Height hk).le)
  have han : a ∈ hs.toFinset := by
    rw [Set.Finite.mem_toFinset]
    change spinFoot (a.val*g) = z
    rwa [spinFoot_mul]
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image hs.toFinset
    (fun b => spinOrderKey (b.val*g)) ⟨a,han⟩
  have hkz : spinFoot (k.val*g) = z := (Set.Finite.mem_toFinset _).mp hk
  refine ⟨k,⟨hkz.symm ▸ hz',?_⟩,?_⟩
  · intro l hl
    have hl' : l*k ∈ hs.toFinset := by
      rw [Set.Finite.mem_toFinset]
      change spinFoot (l.val*k.val*g) = z
      rw [mul_assoc,hl,hkz]
    simpa only [Subgroup.coe_mul,mul_assoc] using hmin (l*k) hl'
  · intro l hl
    have hlz := hu (spinFoot (l.val*g)) ⟨hl.1,l,(spinFoot_mul _ _).symm⟩
    have he : (k*l⁻¹).val*(l.val*g) = k.val*g := by simp [mul_assoc]
    have hlk := hl.2 (k*l⁻¹) (by rw [he,hkz,hlz])
    rw [he] at hlk
    have hkl := hmin l ((Set.Finite.mem_toFinset _).mpr hlz)
    exact Subtype.ext (mul_right_cancel (spinOrderKey_injective (le_antisymm hlk hkl)))

theorem spinDomain_fundamental (q : ℕ) (μ : Measure BKSpinGroup) :
    IsFundamentalDomain (bkAppendixH3Subgroup q) (spinDomain q) μ := by
  exact IsFundamentalDomain.mk' (spinDomain_measurable q).nullMeasurableSet (spinDomain_unique q)

theorem spinDomain_frame (q : ℕ) (μ : Measure BKSpinGroup) :
    ∀ᵐ g ∂μ, ∃! h, h ∈ spinDomain q ∧ ∃ k : bkAppendixH3Subgroup q, k.val*g = h := by
  refine Filter.Eventually.of_forall fun g => ?_
  obtain ⟨k,hk,hu⟩ := spinDomain_unique q g
  refine ⟨_,⟨hk,k,rfl⟩,?_⟩
  rintro h ⟨hh,l,rfl⟩
  rw [hu l hh]

def spinFrame (q : ℕ) (g : BKSpinGroup) : BKSpinGroup :=
  (spinDomain_unique q g).choose.val * g

theorem spinFrame_invariant (q : ℕ) (a : bkAppendixH3Subgroup q) (g : BKSpinGroup) :
    spinFrame q (a.val*g) = spinFrame q g := by
  let k := (spinDomain_unique q (a.val*g)).choose
  have hk : k.val*(a.val*g) ∈ spinDomain q := (spinDomain_unique q (a.val*g)).choose_spec.1
  have he : k*a = (spinDomain_unique q g).choose :=
    (spinDomain_unique q g).choose_spec.2 _ (by simpa only [Subgroup.coe_mul,mul_assoc] using hk)
  change k.val*(a.val*g) = _
  rw [← mul_assoc,← Subgroup.coe_mul,he]
  rfl

theorem spinFrame_fixed (q : ℕ) {g : BKSpinGroup} (hg : g ∈ spinDomain q) :
    spinFrame q g = g := by
  have he := (spinDomain_unique q g).choose_spec.2 1 (by simpa using hg)
  (simp [spinFrame]; dsimp only [Exists.choose]; simp [*])

theorem spinFrame_measurable (q : ℕ) : Measurable (spinFrame q) := by
  let _ := h3Level_countable q
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  intro s hs
  have he : spinFrame q ⁻¹' s =
      ⋃ a : bkAppendixH3Subgroup q, (fun g => a.val*g) ⁻¹' (spinDomain q ∩ s) := by
    ext g
    constructor
    · intro hg
      exact Set.mem_iUnion.mpr ⟨_,(spinDomain_unique q g).choose_spec.1,hg⟩
    · intro hg
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hg
      change a.val*g ∈ spinDomain q ∩ s at ha
      change spinFrame q g ∈ s
      rw [← spinFrame_invariant q a g,spinFrame_fixed q ha.1]
      exact ha.2
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    ((spinDomain_measurable q).inter hs).preimage (continuous_const.mul continuous_id).measurable

end Kontorovich.ApollonianLocalGlobal
