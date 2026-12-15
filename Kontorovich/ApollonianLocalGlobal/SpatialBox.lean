module
public import Kontorovich.ApollonianLocalGlobal.ProductCutoff
public import Kontorovich.ApollonianLocalGlobal.CutoffGrid
public import Kontorovich.ApollonianLocalGlobal.InteriorBox

/-! BK (3.5), (5.23) and (7.1). Fix the product cutoff before the
shell parameters. Each spatial factor carries its compensating mass. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

def bkSpatialBox (X : ℝ) (U Q : ℕ) (hu : 0 < U) (w : ℝ) (hw : 0 < w) : BoxEnsemble where
  labels := 1
  words := []
  X := ⌈X⌉₊
  Y := ⌈2*X⌉₊
  spatial p := bkWeightedUpsilon (2*(p.1:ℝ)/X) * bkWeightedUpsilon ((p.2:ℝ)/X)
  spatial_nonneg _ := mul_nonneg (bkWeightedUpsilon_nonneg _) (bkWeightedUpsilon_nonneg _)
  spatial_le _ _ := (mul_le_of_le_one_left (bkWeightedUpsilon_nonneg _) (bkWeightedUpsilon_le_one _)).trans (bkWeightedUpsilon_le_one _)
  U := U
  U_pos := hu
  Q := Q
  width := w
  width_pos := hw

private theorem bkCutoff_grid (X : ℝ) (u : ℕ) (n : Fin 2 → ℤ) :
    bkCutoff (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) =
      ((bkWeightedUpsilon (((minorGrid u n).1:ℝ)/X) * bkWeightedUpsilon (((minorGrid u n).2:ℝ)/X) : ℝ):ℂ) := by
  simp only [bkCutoff,integerCoordinates,minorGrid,minorFirstScale,PiLp.smul_apply,smul_eq_mul,decide_eq_true_eq]
  split <;> push_cast <;> congr 3 <;> ring

theorem bkSpatialBox_grid (X : ℝ) (U Q : ℕ) (hu : 0 < U) (w : ℝ) (hw : 0 < w) (hX : 0 < X) :
    let D := bkSpatialBox X U Q hu w hw
    (∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u, bkCutoff (decide (2 ∣ u))
      (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) = (D.spatial p:ℂ)) ∧
    (∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
      bkCutoff (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) := by
  intro D
  constructor
  · intro u _ p hp
    rw [bkCutoff_grid,minor_grid_parameter D u p hp]
    push_cast
    rw [← Complex.ofReal_mul]
    rfl
  · intro u hu' n hn
    rw [bkCutoff_grid]
    by_cases h : ((minorGrid u n).1:ℝ)/X ∈ Set.Ioo (1:ℝ) 2
    · have h' : ((minorGrid u n).2:ℝ)/X ∉ Set.Ioo (1:ℝ) 2 :=
        fun h' => hn (minorGrid_support D u (mem_Ico.mp hu').1 n X hX
          (Nat.le_ceil _) (Nat.le_ceil _) h h')
      rw [bkWeightedUpsilon_zero h',mul_zero,Complex.ofReal_zero]
    rw [bkWeightedUpsilon_zero h,zero_mul,Complex.ofReal_zero]

theorem bkSpatialBox_core (X : ℝ) (U Q : ℕ) (hu : 0 < U) (w : ℝ) (hw : 0 < w)
    (hX : 100000000 ≤ X) :
    let D := bkSpatialBox X U Q hu w hw
    ∃ S : Finset (ℕ × ℕ), S ⊆ D.primitive ∧
      (∀ p ∈ S, D.spatial p = 1 ∧ 2*(p.1:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) ∧
        (p.2:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4)) ∧ X^2/10000 ≤ (S.card:ℝ) := by
  intro D
  obtain ⟨S,hS,hp,hc⟩ := exists_interior_primitive_pairs X hX
  refine ⟨S,?_,?_,hc⟩
  · intro p h
    refine mem_filter.mpr ⟨hS h,?_⟩
    have hh : Nat.Coprime (2*p.1) p.2 := (hp p h).1
    simpa using Nat.isCoprime_iff_coprime.mpr hh
  intro p h
  refine ⟨?_,(hp p h).2⟩
  change bkWeightedUpsilon _ * bkWeightedUpsilon _ = 1
  rw [bkWeightedUpsilon_one (hp p h).2.1,bkWeightedUpsilon_one (hp p h).2.2,one_mul]

end Kontorovich.ApollonianLocalGlobal
