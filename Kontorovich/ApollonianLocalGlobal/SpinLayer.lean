module
public import Kontorovich.ApollonianLocalGlobal.ChamberDomain
public import Kontorovich.ApollonianLocalGlobal.SpinBandCount
public import Kontorovich.ApollonianLocalGlobal.SpinThinShell

/-! BK (5.9). Uniform control of radial boundary layers by a fixed
finite family of cap pairs, for either edge of a Frobenius annulus. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical

def spinLayer (a b : ℝ) : Set BisectorSL2 :=
  {g | g ∈ bkAppendixH3Subgroup 1 ∧ a ≤ bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < b}

theorem spinLayer_finite (a b : ℝ) : (spinLayer a b).Finite := by
  exact (spin_height_finite 1 b).subset fun g h => ⟨h.1,h.2.2⟩

private theorem spinLayer_le_caps (a b : ℝ) (ha : 2 < a) (A : BisectorCartan)
    (F : Finset BisectorSphere) (rad : BisectorSphere → ℝ)
    (hF : ∀ x : BisectorSphere, ∃ y ∈ F, x ∈ bisectorCap y (rad y)) :
    ((spinLayer a b).ncard:ℝ) ≤
      ∑ p ∈ F ×ˢ F, ((bisectorShell (bkAppendixH3Subgroup 1) A
        (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc a b).ncard:ℝ) := by
  let piece (p : BisectorSphere × BisectorSphere) :=
    bisectorShell (bkAppendixH3Subgroup 1) A
      (bisectorCap p.1 (rad p.1)) (bisectorCap p.2 (rad p.2)) bisectorFullArc a b
  have hf (p) : (piece p).Finite := (spinLayer_finite a b).subset fun g h =>
    ⟨h.1.1,h.2,h.1.2.2.2.2.2⟩
  let cells (p) := (hf p).toFinset
  have hi : (spinLayer_finite a b).toFinset ⊆ (F ×ˢ F).biUnion cells := by
    intro g hg
    have h := (Set.Finite.mem_toFinset _).mp hg
    obtain ⟨x,hx,hx'⟩ := hF (A.left g)
    obtain ⟨y,hy,hy'⟩ := hF (sphereNeg (A.right g))
    have ht : A.twist g ∈ bisectorArc bisectorFullArc :=
      ⟨0, by simpa [bisectorFullArc] using A.twist_range g⟩
    exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      (Set.Finite.mem_toFinset _).mpr ⟨⟨h.1,bisector_radial_pos_of_two_lt A _ (ha.trans_le h.2.1),
        hx',hy',ht,h.2.2⟩,h.2.1⟩⟩
  rw [Set.ncard_eq_toFinset_card _ (spinLayer_finite a b)]
  refine (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)).trans_eq ?_
  rw [Nat.cast_sum]
  exact sum_congr rfl fun p _ => by rw [Set.ncard_eq_toFinset_card _ (hf p)]

private theorem spinLayer_count (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2) (cap : CapRate A δ 8 (1/2) ν) :
    ∃ C θ T : ℝ, 0 < C ∧ 0 < θ ∧ θ < δ ∧ 2 < T ∧ θ = cap.θ ∧
    ∀ Y ξ a b : ℝ, 1 ≤ Y → 0 < ξ → ξ ≤ 1/4 → Y/2 ≤ a → a ≤ b →
      b ≤ 3*Y → b-a ≤ ξ*Y → T ≤ a →
      ((spinLayer a b).ncard:ℝ) ≤ C*(ξ*Y^δ + Y^θ) := by
  obtain ⟨F,hF⟩ := exists_radiusOne_cap_cover
  choose rad hrad hboundary using (exists_bisector_cap_radius ν)
  have hcover (x : BisectorSphere) : ∃ y ∈ F, x ∈ bisectorCap y (rad y) := by
    obtain ⟨y,hy,hy'⟩ := hF x
    exact ⟨y,hy,hy'.trans_le (hrad y).1⟩
  obtain ⟨c,θ,B,T,hc,hθ,hθ',hB,hT,heq,hcount⟩ :=
    vinogradov_bisector_thin_shells A δ 8 (1/2) ν (spin_height_finite 1) hδ₁ hδ₂ cap
  let D := 12*c + 18*B
  refine ⟨((F ×ˢ F).card:ℝ)*D + 1,θ,T+1,by unfold D; positivity,hθ,hθ',by linarith,heq,?_⟩
  intro Y ξ a b hy hξ hξ' ha hab hb hgap ht
  have hy' := zero_lt_one.trans_le hy
  refine (spinLayer_le_caps a b (by linarith) A F rad hcover).trans ?_
  refine le_trans (b := ∑ _p ∈ F ×ˢ F, D*(ξ*Y^δ + Y^θ)) ?_ ?_
  · refine sum_le_sum fun p _ => ?_
    have he := hcount p.1 p.2 (rad p.1) (rad p.2)
      (zero_le_one.trans (hrad p.1).1) (hrad p.1).2 (zero_le_one.trans (hrad p.2).1)
      (hrad p.2).2 (hboundary p.1) (hboundary p.2) Y ξ a b hy hξ hξ' ha hab hb hgap (by linarith)
    refine he.trans ?_
    unfold D
    linarith only [show 0 ≤ c*Y^θ by positivity,show 0 ≤ B*ξ*Y^δ by positivity]
  · rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

def spinBoundary (Y ξ : ℝ) :=
  ((spinLayer (Y-4*ξ*Y) (Y+4*ξ*Y)).ncard:ℝ) +
    ((spinLayer (2*Y-4*ξ*Y) (2*Y+4*ξ*Y)).ncard:ℝ)

/-- Both boundaries of the half-open annulus. -/
theorem spin_boundary_count (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2) (cap : CapRate A δ 8 (1/2) ν) :
    ∃ C θ T : ℝ, 0 < C ∧ 0 < θ ∧ θ < δ ∧ 2 < T ∧ θ = cap.θ ∧
      ∀ Y ξ : ℝ, T ≤ Y → 0 < ξ → ξ ≤ 1/32 →
        spinBoundary Y ξ ≤ C*(ξ*Y^δ + Y^θ) := by
  obtain ⟨C,θ,T,hc,hθ,hθ',ht,heq,h⟩ := spinLayer_count A δ ν hδ₁ hδ₂ cap
  refine ⟨16*C,θ,2*T,by positivity,hθ,hθ',by linarith,heq,?_⟩
  intro Y ξ hy hξ hξ'
  have hy₀ : 0 < Y := by linarith
  have hh := h Y (8*ξ) (Y-4*ξ*Y) (Y+4*ξ*Y)
  have hh' := h Y (8*ξ) (2*Y-4*ξ*Y) (2*Y+4*ξ*Y)
  have hxy := mul_le_mul_of_nonneg_right hξ' hy₀.le
  have hp := mul_pos hξ hy₀
  have he : Y/2 ≤ Y-4*ξ*Y := by linarith
  have hu : 2*Y+4*ξ*Y ≤ 3*Y := by linarith
  have hs : 1 ≤ Y := by linarith
  have ht' : 8*ξ ≤ 1/4 := by linarith
  refine (add_le_add (hh hs (by positivity) ht' he (by linarith) (by linarith)
    (by linarith) (by linarith)) (hh' hs (by positivity) ht' (by linarith)
      (by linarith) hu (by linarith) (by linarith))).trans ?_
  linarith only [show 0 ≤ C*Y^θ by positivity]

theorem spin_boundary_absorb (C θ δ ε Y ξ : ℝ)
    (hc : 0 < C) (hy : 1 ≤ Y) (he : θ ≤ δ-ε)
    (h : spinBoundary Y ξ ≤ C*(ξ*Y^δ + Y^θ)) :
    2 * spinBoundary Y ξ ≤ 2*C*(ξ*Y^δ + Y^(δ-ε)) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.rpow_le_rpow_of_exponent_le hy he) _) hc.le)) (by norm_num)

end Kontorovich.ApollonianLocalGlobal
