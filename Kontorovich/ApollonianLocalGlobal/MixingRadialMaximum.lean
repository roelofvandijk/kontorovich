module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Kontorovich.ApollonianLocalGlobal

open Set

/-- A differential inequality at the positive spatial maxima controls the entire radial family. -/
theorem radial_le_inv_cosh_sq_of_contact_deriv
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℝ → X → ℝ) (hf : Continuous (Function.uncurry f))
    (hzero : ∀ x, f 0 x ≤ 1)
    (hcontact : ∀ (t : ℝ) (x : X), 0 < t → (∀ y : X, f t y ≤ f t x) →
      0 < f t x → ∃ d : ℝ, HasDerivAt (fun r => f r x) d t ∧
        d ≤ -2 * Real.tanh t * f t x)
    (t : ℝ) (ht : 0 ≤ t) (x : X) :
    f t x ≤ 1 / Real.cosh t ^ 2 := by
  by_contra h
  have hc : 0 < Real.cosh t ^ 2 := sq_pos_of_pos (Real.cosh_pos t)
  have hbad : 1 < Real.cosh t ^ 2 * f t x := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp (lt_of_not_ge h)
  let ε := (Real.cosh t ^ 2 * f t x - 1) / (t + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
  have hε_id : ε * (t + 1) = Real.cosh t ^ 2 * f t x - 1 := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by linarith)
  let F : ℝ × X → ℝ := fun p => Real.cosh p.1 ^ 2 * f p.1 p.2 - ε * p.1
  have hF : Continuous F :=
    (((Real.continuous_cosh.comp continuous_fst).pow 2).mul hf).sub
      (continuous_const.mul continuous_fst)
  let S : Set (ℝ × X) := Icc 0 t ×ˢ univ
  have hmem : (t, x) ∈ S := ⟨⟨ht, le_rfl⟩, mem_univ _⟩
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨r, y⟩, hry, hmax⟩ := hSc.exists_isMaxOn ⟨(t, x), hmem⟩ hF.continuousOn
  have hr : r ∈ Icc 0 t := hry.1
  have hstart : 1 < F (t, x) := by
    dsimp only [F]
    rw [mul_add, mul_one] at hε_id
    linarith
  have hval : 1 < F (r, y) := hstart.trans_le (hmax hmem)
  have hrpos : 0 < r := by
    by_contra hn
    have hz : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    have hv : F (r, y) = f 0 y := by simp [F, hz]
    exact (not_lt_of_ge (hzero y)) (hv ▸ hval)
  have hspace (z : X) : f r z ≤ f r y := by
    have h := hmax (show (r, z) ∈ S from ⟨hr, mem_univ _⟩)
    change Real.cosh r ^ 2 * f r z - ε * r ≤ Real.cosh r ^ 2 * f r y - ε * r at h
    exact le_of_mul_le_mul_left ((sub_le_sub_iff_right (ε * r)).mp h) (sq_pos_of_pos (Real.cosh_pos r))
  have hpositive : 0 < f r y := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.cosh r)) (le_of_not_gt hn)
    change 1 < Real.cosh r ^ 2 * f r y - ε * r at hval
    linarith [mul_nonneg hε.le hr.1]
  obtain ⟨d, hd, hsign⟩ := hcontact r y hrpos hspace hpositive
  let G : ℝ → ℝ := fun s => F (s, y)
  let D := 2 * Real.cosh r * Real.sinh r * f r y + Real.cosh r ^ 2 * d - ε
  have hD : HasDerivAt G D r := by
    convert (((Real.hasDerivAt_cosh r).mul (Real.hasDerivAt_cosh r)).mul hd).sub
      ((hasDerivAt_id r).const_mul ε) using 1
    · funext s
      simp only [G, F, Pi.sub_apply, Pi.mul_apply, id_eq, pow_two]
    · simp only [D, Pi.mul_apply]
      ring
  have hDneg : D < 0 := by
    have hm := mul_le_mul_of_nonneg_left hsign (sq_nonneg (Real.cosh r))
    rw [Real.tanh_eq_sinh_div_cosh] at hm
    have he : Real.cosh r ^ 2 * (-2 * (Real.sinh r / Real.cosh r) * f r y) =
        -(2 * Real.cosh r * Real.sinh r * f r y) := by
      field_simp [(Real.cosh_pos r).ne']
    rw [he] at hm
    dsimp only [D]
    linarith
  have hradmax : IsMaxOn G (Icc 0 t) r := fun s hs =>
    hmax (show (s, y) ∈ S from ⟨hs, mem_univ _⟩)
  have htan : 0 - r ∈ posTangentConeAt (Icc 0 t) r :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 t).segment_subset hr ⟨le_rfl, ht⟩)
  have hleft := hradmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hD.hasFDerivAt.hasFDerivWithinAt htan
  change (0 - r) * D ≤ 0 at hleft
  exact (not_lt_of_ge hleft) (mul_pos_of_neg_of_neg (sub_neg.mpr hrpos) hDneg)

end Kontorovich.ApollonianLocalGlobal
