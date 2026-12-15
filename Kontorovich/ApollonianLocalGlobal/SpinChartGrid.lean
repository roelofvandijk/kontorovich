module
public import Kontorovich.ApollonianLocalGlobal.SpinBallGrid
public import Kontorovich.ApollonianLocalGlobal.SpinTube
import Mathlib.Tactic.Linarith

/-! BK (5.10). A six-dimensional grid on the chart where the first
entry stays away from zero. The determinant controls the fourth entry. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical
open Finset

def spinChartPatch : Set BKSpinGroup :=
  {g | 1/2 < ‖g 0 0‖ ∧ ∀ i j, ‖g i j‖ < 2}

private theorem spin_chart_grid (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ S : Finset ℂ, (S.card:ℝ) ≤ 256/t^2 ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 → ∃ w ∈ S, ‖z-w‖ ≤ 2*t := by
  obtain ⟨S,hs,h⟩ := spin_ball_grid 1 (t^2) le_rfl (by positivity) (by nlinarith)
  refine ⟨S.image (fun z => z/(t:ℂ)),?_,?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans (by simpa using hs)
  intro z hz
  have hn : ‖(t:ℂ)‖ = t := by simp [abs_of_pos ht]
  obtain ⟨w,hw,he⟩ := h (z*t) (by
    rw [norm_mul,hn,mul_pow]
    simpa using mul_le_mul_of_nonneg_right (show ‖z‖^2 ≤ 4 by nlinarith [norm_nonneg z])
      (sq_nonneg t))
  refine ⟨_,mem_image_of_mem _ hw,?_⟩
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← mul_div_cancel_right₀ z hc,← sub_div,norm_div,hn,div_le_iff₀ ht]
  exact he.trans_eq (by ring)

private theorem spin_chart_fourth {g h : BKSpinGroup} (hg : g ∈ spinChartPatch) (hh : h ∈ spinChartPatch)
    (t : ℝ) (ha : ‖g 0 0-h 0 0‖ ≤ 4*t)
    (hb : ‖g 0 1-h 0 1‖ ≤ 4*t) (hc : ‖g 1 0-h 1 0‖ ≤ 4*t) :
    ‖g 1 1-h 1 1‖ ≤ 48*t := by
  have hdet (x : BKSpinGroup) : x 0 0*x 1 1 - x 0 1*x 1 0 = 1 := by
    exact (Matrix.det_fin_two x.val).symm.trans x.property
  have he : g 0 0*(g 1 1-h 1 1) = (h 0 0-g 0 0)*h 1 1 +
      (g 0 1-h 0 1)*h 1 0 + g 0 1*(g 1 0-h 1 0) := by
    linear_combination hdet g - hdet h
  have h1 := norm_add_le ((h 0 0-g 0 0)*h 1 1) ((g 0 1-h 0 1)*h 1 0)
  have h2 := norm_add_le ((h 0 0-g 0 0)*h 1 1 + (g 0 1-h 0 1)*h 1 0) (g 0 1*(g 1 0-h 1 0))
  rw [← he,norm_mul,norm_mul] at h2
  rw [norm_mul,norm_mul,norm_sub_rev (h 0 0)] at h1
  nlinarith [hg.1,mul_le_mul_of_nonneg_left (hh.2 1 1).le (norm_nonneg (g 0 0-h 0 0)),
    mul_le_mul_of_nonneg_left (hh.2 1 0).le (norm_nonneg (g 0 1-h 0 1)),
    mul_le_mul_of_nonneg_right (hg.2 0 1).le (norm_nonneg (g 1 0-h 1 0)),
    norm_nonneg (g 1 1-h 1 1)]

private theorem spin_chart_translate {g h : BKSpinGroup} (hh : h ∈ spinChartPatch)
    (t : ℝ) (hclose : ∀ i j, ‖g i j - h i j‖ ≤ 48*t) :
    ‖bkSpinEntries (h⁻¹*g) - bkSpinEntries 1‖ ≤ 192*t := by
  have ht : 0 ≤ t := by linarith [norm_nonneg (g 0 0 - h 0 0),hclose 0 0]
  have hi (i j : Fin 2) : ‖(h⁻¹ : BKSpinGroup) i j‖ ≤ 2 := by
    change ‖(h⁻¹ : BKSpinGroup).val i j‖ ≤ 2
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> exact (hh.2 _ _).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have he : (h⁻¹*g : BKSpinGroup).val - (1 : BKSpinGroup).val =
      (h⁻¹ : BKSpinGroup).val * (g.val-h.val) := by
    rw [Matrix.mul_sub,← Matrix.SpecialLinearGroup.coe_mul,← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel]
  change ‖((h⁻¹*g : BKSpinGroup).val - (1 : BKSpinGroup).val) i j‖ ≤ _
  rw [he,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hb (k) : ‖(h⁻¹ : BKSpinGroup).val i k * (g.val - h.val) k j‖ ≤ 2*(48*t) := by
    rw [norm_mul]
    exact mul_le_mul (hi i k) (hclose k j) (norm_nonneg _) (by norm_num)
  rw [Fin.sum_univ_two]
  exact (add_le_add (hb 0) (hb 1)).trans_eq (by ring)

theorem spin_chart_cover (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ S : Finset BKSpinGroup, (S.card:ℝ) ≤ (256/t^2)^3 ∧ ∀ g ∈ spinChartPatch,
      ∃ h ∈ S, ‖bkSpinEntries (h⁻¹*g) - bkSpinEntries 1‖ ≤ 192*t := by
  obtain ⟨A,hA,hgrid⟩ := spin_chart_grid t ht ht'
  let R (p : ℂ × ℂ × ℂ) (g : BKSpinGroup) := g ∈ spinChartPatch ∧
    ‖g 0 0-p.1‖ ≤ 2*t ∧ ‖g 0 1-p.2.1‖ ≤ 2*t ∧ ‖g 1 0-p.2.2‖ ≤ 2*t
  let f (p) := if h : ∃ g, R p g then h.choose else 1
  refine ⟨(A ×ˢ A ×ˢ A).image f,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← pow_two,← pow_succ]
    exact pow_le_pow_left₀ (by positivity) hA _
  intro g hg
  obtain ⟨x,hx,hx'⟩ := hgrid _ (hg.2 0 0).le
  obtain ⟨y,hy,hy'⟩ := hgrid _ (hg.2 0 1).le
  obtain ⟨z,hz,hz'⟩ := hgrid _ (hg.2 1 0).le
  let p := (x,y,z)
  have he : ∃ u, R p u := ⟨g,hg,hx',hy',hz'⟩
  have hf : R p (f p) := by unfold f; rw [dite_eq_left he]; exact he.choose_spec
  refine ⟨f p,mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩),?_⟩
  apply spin_chart_translate hf.1
  have tri {a b c : ℂ} (ha : ‖a-c‖ ≤ 2*t) (hb : ‖b-c‖ ≤ 2*t) : ‖a-b‖ ≤ 4*t := by
    rw [← sub_sub_sub_cancel_right a b c]
    exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have ha := tri hx' hf.2.1
  have hb := tri hy' hf.2.2.1
  have hc := tri hz' hf.2.2.2
  have hd := spin_chart_fourth hg hf.1 t ha hb hc
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha.trans (by linarith)
  · exact hb.trans (by linarith)
  · exact hc.trans (by linarith)
  · exact hd

end Kontorovich.ApollonianLocalGlobal
