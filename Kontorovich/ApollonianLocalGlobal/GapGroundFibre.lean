module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Right-regular quotient fibres of a test function on an Apollonian cover. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators Classical

/-- The gap for the left Cayley graph also controls right displacements,
with the same constant and the same generating set. -/
theorem dirichletGap_right_variance {G : Type*} [Group G] [Fintype G]
    {S : Finset G} {ε : ℝ} (hgap : HasDirichletGap S ε) (v : G → ℝ) :
    ε * (∑ x, (v x - (∑ a, v a) / (Fintype.card G : ℝ)) ^ 2) ≤
      (∑ s ∈ S, ∑ x, (v (x * s) - v x) ^ 2) / (2 * (S.card : ℝ)) := by
  let m := (∑ a, v a) / (Fintype.card G : ℝ)
  let g : G → ℝ := fun x => v x⁻¹ - m
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hsum : (∑ x, g x) = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (∑ x : G, v x⁻¹) = ∑ x, v x from Equiv.sum_comp (Equiv.inv G) v]
    dsimp [m]
    field_simp
    ring
  have hmass : (∑ x, g x ^ 2) = ∑ x, (v x - m) ^ 2 :=
    Equiv.sum_comp (Equiv.inv G) (fun x => (v x - m) ^ 2)
  have hdisp (s : G) : (∑ x, (g (s * x) - g x) ^ 2) =
      ∑ x, (v (x * s) - v x) ^ 2 := by
    calc
      _ = ∑ x, (v (x⁻¹ * s⁻¹) - v x⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [g, mul_inv_rev]
        ring
      _ = ∑ x, (v (x * s⁻¹) - v x) ^ 2 :=
        Equiv.sum_comp (Equiv.inv G) (fun x => (v (x * s⁻¹) - v x) ^ 2)
      _ = ∑ x, (v ((x * s) * s⁻¹) - v (x * s)) ^ 2 :=
        (Equiv.sum_comp (Equiv.mulRight s) (fun x => (v (x * s⁻¹) - v x) ^ 2)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_inv_cancel_right]
        ring
  simpa only [hmass, dirichletEnergy, hdisp, m] using hgap g hsum

/-- Read the values on the cover above one point using representatives in
`bkAppendixGroup`. Any ineffective stabilizers occur through the index set. -/
def bkAppendixFibre (q : ℕ) (u : BKH3Coordinates → ℝ) (z : BKH3Coordinates)
    (x : BKAppendixQuotient q) : ℝ :=
  u (bkH3Act (bkAppendixSpinEmbedding
    (Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)).val) z)

/-- The fibre value depends only on the finite image of the translating element. -/
theorem bkAppendixFibre_reduction (q : ℕ) (u : BKH3Coordinates → ℝ)
    (hu : bkH3Invariant (bkAppendixH3Subgroup q) u) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (a : bkAppendixGroup) :
    bkAppendixFibre q u z ((bkAppendixReduction q).subgroupMap bkAppendixGroup a) =
      u (bkH3Act (bkAppendixSpinEmbedding a.val) z) := by
  let ρ := (bkAppendixReduction q).subgroupMap bkAppendixGroup
  let b := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup (ρ a))
  have hb : ρ b = ρ a :=
    Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup (ρ a))
  have hb' : bkAppendixReduction q b.val = bkAppendixReduction q a.val := congrArg Subtype.val hb
  have hk : bkAppendixSpinEmbedding (b.val * a.val⁻¹) ∈ bkAppendixH3Subgroup q := by
    refine ⟨b.val * a.val⁻¹, ⟨bkAppendixGroup.mul_mem b.property (bkAppendixGroup.inv_mem a.property), ?_⟩, rfl⟩
    change bkAppendixReduction q (b.val * a.val⁻¹) = 1
    rw [map_mul, map_inv, hb', mul_inv_cancel]
  have h := hu ⟨_, hk⟩ _ (bkH3Act_mem (bkAppendixSpinEmbedding a.val) hz)
  change u (bkH3Act (bkAppendixSpinEmbedding (b.val * a.val⁻¹))
    (bkH3Act (bkAppendixSpinEmbedding a.val) z)) = _ at h
  rw [← bkH3Act_mul _ _ hz, ← map_mul, inv_mul_cancel_right] at h
  exact h

/-- Moving the base point permutes the regular fibre by right multiplication. -/
theorem bkAppendixFibre_translate (q : ℕ) (u : BKH3Coordinates → ℝ)
    (hu : bkH3Invariant (bkAppendixH3Subgroup q) u) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (a : bkAppendixGroup) (x : BKAppendixQuotient q) :
    bkAppendixFibre q u (bkH3Act (bkAppendixSpinEmbedding a.val) z) x =
      bkAppendixFibre q u z (x * (bkAppendixReduction q).subgroupMap bkAppendixGroup a) := by
  let ρ := (bkAppendixReduction q).subgroupMap bkAppendixGroup
  let b := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
  have hb : ρ b = x :=
    Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
  change bkAppendixFibre q u _ x = bkAppendixFibre q u z (x * ρ a)
  rw [← hb, ← map_mul]
  rw [bkAppendixFibre_reduction q u hu hz (b * a),
    bkAppendixFibre_reduction q u hu (bkH3Act_mem (bkAppendixSpinEmbedding a.val) hz) b]
  change _ = u (bkH3Act (bkAppendixSpinEmbedding (b.val * a.val)) z)
  rw [map_mul, bkH3Act_mul _ _ hz]

end Kontorovich.ApollonianLocalGlobal
