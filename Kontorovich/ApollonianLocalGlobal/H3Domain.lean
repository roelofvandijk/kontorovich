module
public import Kontorovich.ApollonianLocalGlobal.H3Proper
public import Kontorovich.ApollonianLocalGlobal.H3Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! BK §4.1. A Borel transversal for the base scalar product.
Lexicographic ties select points, so stabilizers do not affect uniqueness. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

theorem h3Level_le (q : ℕ) : bkAppendixH3Subgroup q ≤ bkAppendixH3Subgroup 1 := by
  rw [spin_level_one]
  exact Subgroup.map_mono inf_le_left

theorem h3Level_countable (q : ℕ) : Countable (bkAppendixH3Subgroup q) := by
  exact Function.Injective.countable (Subgroup.inclusion_injective (h3Level_le q))

theorem h3Level_finite (q : ℕ) {z : BKH3Coordinates} (hz : z ∈ bkH3) (T : ℝ) :
    {g : bkAppendixH3Subgroup q | h3Height (bkH3Act g.val z) ≤ T}.Finite := by
  exact (h3Height_finite hz T).preimage (Subgroup.inclusion_injective (h3Level_le q)).injOn

def h3BaseDomain (q : ℕ) : Set BKH3Coordinates :=
  {z | z ∈ bkH3 ∧ ∀ g : bkAppendixH3Subgroup q,
    h3Key h3Height z ≤ h3Key h3Height (bkH3Act g.val z)}

theorem h3BaseDomain_measurable (q : ℕ) : MeasurableSet (h3BaseDomain q) := by
  let := h3Level_countable q
  have hh : Measurable h3Height := by unfold h3Height; fun_prop
  have hu : MeasurableSet bkH3 := measurableSet_lt measurable_const measurable_snd
  unfold h3BaseDomain
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact hu.inter (MeasurableSet.iInter fun g => measurableSet_h3Key_le hh g.val)

theorem h3BaseDomain_rep (q : ℕ) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    ∃! w, w ∈ (h3BaseDomain q) ∧ ∃ g : bkAppendixH3Subgroup q, bkH3Act g.val z = w := by
  let f (g : bkAppendixH3Subgroup q) := bkH3Act g.val z
  let F (g : bkAppendixH3Subgroup q) := h3Key h3Height (f g)
  have hs := h3Level_finite q hz (h3Height (f 1))
  have h1 : (1 : bkAppendixH3Subgroup q) ∈ hs.toFinset :=
    (Set.Finite.mem_toFinset hs).mpr (id (le_refl (h3Height (bkH3Act 1 z))))
  obtain ⟨g,_,hm⟩ := Finset.exists_min_image hs.toFinset F ⟨1,h1⟩
  have hmin (k : bkAppendixH3Subgroup q) : F g ≤ F k := by
    rcases le_or_gt (h3Height (f k)) (h3Height (f 1)) with h|h
    · exact hm k ((Set.Finite.mem_toFinset hs).mpr h)
    · exact (hm 1 h1).trans (h3Key_le_of_lt h)
  have act (a b : bkAppendixH3Subgroup q) : bkH3Act a.val (f b) = f (a*b) :=
    (bkH3Act_mul _ _ hz).symm
  refine ⟨f g, ⟨⟨bkH3Act_mem _ hz, ?_⟩, g,rfl⟩, ?_⟩
  · intro a
    rw [act]
    exact hmin _
  · rintro w ⟨hw,k,rfl⟩
    have h := hw.2 (g*k⁻¹)
    change F k ≤ h3Key h3Height (bkH3Act _ (f k)) at h
    rw [act, inv_mul_cancel_right] at h
    exact h3Key_injective h3Height (le_antisymm h (hmin k))

theorem h3BaseDomain_fundamental (q : ℕ) :
    bkH3FundamentalDomain (bkAppendixH3Subgroup q) (h3BaseDomain q) := by
  refine ⟨h3BaseDomain_measurable q, fun _ h => h.1, ?_⟩
  have hu : MeasurableSet bkH3 := measurableSet_lt measurable_const measurable_snd
  filter_upwards [ae_restrict_mem (μ := volume) hu] with z hz
  exact h3BaseDomain_rep q hz

end Kontorovich.ApollonianLocalGlobal
