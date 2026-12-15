module
public import Kontorovich.ApollonianLocalGlobal.SpinVolume
public import Kontorovich.ApollonianLocalGlobal.H3Domain
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Measure

/-! BK (4.7), (5.5). Lift the scalar Borel domain to the group by
selecting a unique element in the finite stabilizer orbit of each frame. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

def spinFoot (g : BKSpinGroup) := bkH3Act g (0,1)

def spinOrderKey (g : BKSpinGroup) : ℝ :=
  embeddingReal (Fin 2 → Fin 2 → ℂ) (bkSpinEntries g)

def spinDomain (q : ℕ) : Set BKSpinGroup :=
  {g | spinFoot g ∈ h3BaseDomain q ∧ ∀ k : bkAppendixH3Subgroup q,
    spinFoot (k.val*g) = spinFoot g → spinOrderKey g ≤ spinOrderKey (k.val*g)}

theorem spinOrderKey_injective : Function.Injective spinOrderKey := by
  intro g h he
  have hh := (measurableEmbedding_embeddingReal (Fin 2 → Fin 2 → ℂ)).injective he
  apply Matrix.SpecialLinearGroup.ext
  exact fun i j => congrFun (congrFun hh i) j

theorem spinFoot_mul (a b : BKSpinGroup) : spinFoot (a*b) = bkH3Act a (spinFoot b) := by
  exact bkH3Act_mul _ _ (show ((0,1) : BKH3Coordinates) ∈ bkH3 from (show (0:ℝ) < 1 by norm_num))

theorem spinDomain_measurable (q : ℕ) : MeasurableSet (spinDomain q) := by
  let _ := h3Level_countable q
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  have hm : Measurable spinFoot := by
    unfold spinFoot bkH3Act
    dsimp only
    fun_prop
  have hk : Measurable spinOrderKey := by
    have hc : Continuous bkSpinEntries := by unfold bkSpinEntries; fun_prop
    exact (measurableEmbedding_embeddingReal _).measurable.comp hc.measurable
  unfold spinDomain
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine ((h3BaseDomain_measurable q).preimage hm).inter (MeasurableSet.iInter fun k => ?_)
  have ha : Measurable (fun g : BKSpinGroup => k.val*g) := (continuous_const.mul continuous_id).measurable
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact (measurableSet_eq_fun (hm.comp ha) hm).compl.union (measurableSet_le hk (hk.comp ha))

end Kontorovich.ApollonianLocalGlobal
