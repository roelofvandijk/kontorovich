module
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Sullivan §5. Partition the finite boundary plane into translates of
a half-open strip or square for the normalized parabolic lattice. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped Function

theorem ps_cusp_split {ι : Type} [AddGroup ι] [Countable ι]
    (μ : Measure (ℝ × ℝ)) (key : ℝ × ℝ → ι) (p : ι → ℝ × ℝ)
    (hm : ∀ i, MeasurableSet {x | key x = i})
    (hk : ∀ x i, key (x + p i) = key x + i)
    (ht : ∀ i, Measure.map (fun x => x + p i) μ = μ) :
    μ = Measure.sum (fun i => Measure.map (fun x => x + p i) (μ.restrict {x | key x = 0})) := by
  let S (i : ι) := {x | key x = i}
  have hu : (⋃ i, S i) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨key x,rfl⟩
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij ((show key x = i from hx).symm.trans hy)
  calc
    μ = μ.restrict (⋃ i, S i) := by rw [hu, Measure.restrict_univ]
    _ = Measure.sum (fun i => μ.restrict (S i)) := Measure.restrict_iUnion hd hm
    _ = _ := by
      apply congrArg Measure.sum
      funext i
      have he : (fun x => x + p i) ⁻¹' S i = {x | key x = 0} := by
        ext x
        change key (x + p i) = i ↔ key x = 0
        rw [hk, add_eq_right]
      have h := Measure.restrict_map (μ := μ) (measurable_id.add_const (p i)) (hm i)
      change (Measure.map (fun x => x + p i) μ).restrict (S i) =
        Measure.map (fun x => x + p i) (μ.restrict ((fun x => x + p i) ⁻¹' S i)) at h
      rwa [ht i, he] at h

theorem ps_cusp_strip (μ : Measure (ℝ × ℝ))
    (ht : ∀ n : ℤ, Measure.map (fun x => x + ((n : ℝ),0)) μ = μ) :
    μ = Measure.sum (fun n : ℤ => Measure.map (fun x => x + ((n : ℝ),0))
      (μ.restrict {x | ⌊x.1⌋ = 0})) := by
  exact ps_cusp_split μ (fun x => ⌊x.1⌋) (fun n => ((n : ℝ),0))
    (fun i => measurable_fst.floor (measurableSet_singleton i))
    (fun x i => Int.floor_add_intCast x.1 i) ht

theorem ps_cusp_square (μ : Measure (ℝ × ℝ))
    (ht : ∀ n : ℤ × ℤ, Measure.map (fun x => x + ((n.1 : ℝ),(n.2 : ℝ))) μ = μ) :
    μ = Measure.sum (fun n : ℤ × ℤ => Measure.map (fun x => x + ((n.1 : ℝ),(n.2 : ℝ)))
      (μ.restrict {x | (⌊x.1⌋,⌊x.2⌋) = (0,0)})) := by
  exact ps_cusp_split μ (fun x => (⌊x.1⌋,⌊x.2⌋)) (fun n => ((n.1 : ℝ),(n.2 : ℝ)))
    (fun i => (measurable_fst.floor.prodMk measurable_snd.floor) (measurableSet_singleton i))
    (fun x i => Prod.ext (Int.floor_add_intCast x.1 i.1) (Int.floor_add_intCast x.2 i.2)) ht

end Kontorovich.ApollonianLocalGlobal
