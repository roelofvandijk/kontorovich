module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical

noncomputable section

/-! ## Appendix A, Lemma A.2

Use counting measure and left translation. A factor in a bounded-length word
moves a mean-zero function by at least its full-group mean square displacement
divided by the squared word length. Subtract the mean on each right coset of
that factor's subgroup and apply the gap on the subgroup itself. -/

variable {G : Type*} [Group G] [Fintype G]

private def mass (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

private def displacementSq (f : G → ℝ) (s : G) : ℝ :=
  ∑ x, (f (s * x) - f x) ^ 2

/-- Counting-measure Dirichlet energy with the normalized generator average. -/
def dirichletEnergy (S : Finset G) (f : G → ℝ) : ℝ :=
  (∑ s ∈ S, ∑ x, (f (s * x) - f x) ^ 2) / (2 * (S.card : ℝ))

/-- A lower bound on Dirichlet energy for real functions of mean zero. -/
def HasDirichletGap (S : Finset G) (gapValue : ℝ) : Prop :=
  ∀ f : G → ℝ, (∑ x, f x) = 0 →
    gapValue * (∑ x, f x ^ 2) ≤ dirichletEnergy S f

/-- The intersection of the ambient generators with a subgroup, as a finset
of elements of that subgroup. -/
def subgroupGenerators (S : Finset G) (H : Subgroup G) : Finset H :=
  S.subtype (· ∈ H)

omit [Fintype G] in
private theorem card_subgroupGenerators (S : Finset G) (H : Subgroup G) :
    (subgroupGenerators S H).card = (S.filter (· ∈ H)).card :=
  Finset.card_subtype _ _

omit [Group G] in
private theorem mass_nonneg (f : G → ℝ) : 0 ≤ mass f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem displacementSq_nonneg (f : G → ℝ) (s : G) :
    0 ≤ displacementSq f s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem exists_large_displacement (f : G → ℝ) (hf : (∑ x, f x) = 0) :
    ∃ g : G, 2 * mass f ≤ displacementSq f g := by
  have inner (x : G) :
      (∑ y : G, (f y - f x) ^ 2) = mass f + (Fintype.card G : ℝ) * f x ^ 2 := by
    calc
      _ = ∑ y : G, (f y ^ 2 - (2 * f x) * f y + f x ^ 2) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
        simp [mass, nsmul_eq_mul]
  have total : (∑ g : G, displacementSq f g) = (Fintype.card G : ℝ) * (2 * mass f) := by
    unfold displacementSq
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : G, ∑ y : G, (f y - f x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        exact Equiv.sum_comp (Equiv.mulRight x) (fun y => (f y - f x) ^ 2)
      _ = _ := by
        simp only [inner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mass]
        ring
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G) (displacementSq f) Finset.univ_nonempty
  have bound := Finset.sum_le_sum hg
  rw [total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  have card_pos : 0 < (Fintype.card G : ℝ) := by positivity
  exact ⟨g, le_of_mul_le_mul_left bound card_pos⟩

private theorem sqrt_displacement_mul_le (f : G → ℝ) (a b : G) :
    Real.sqrt (displacementSq f (a * b)) ≤
      Real.sqrt (displacementSq f a) + Real.sqrt (displacementSq f b) := by
  let u : G → ℝ := fun x => f (a * (b * x)) - f (b * x)
  let v : G → ℝ := fun x => f (b * x) - f x
  have huv : u + v = fun x => f ((a * b) * x) - f x := by
    funext x
    change (f (a * (b * x)) - f (b * x)) + (f (b * x) - f x) = _
    rw [mul_assoc]
    ring
  have norm_eq (w : G → ℝ) :
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ G)‖ = Real.sqrt (mass w) := by
    rw [mass, ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hu : mass u = displacementSq f a :=
    Equiv.sum_comp (Equiv.mulLeft b) (fun x => (f (a * x) - f x) ^ 2)
  have htriangle := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ G) (WithLp.toLp 2 v)
  rw [← WithLp.toLp_add, norm_eq, norm_eq, norm_eq, hu, huv] at htriangle
  exact htriangle

private theorem sqrt_displacement_prod_le (f : G → ℝ) (w : List G) (B : ℝ)
    (hw : ∀ s ∈ w, Real.sqrt (displacementSq f s) ≤ B) :
    Real.sqrt (displacementSq f w.prod) ≤ (w.length : ℝ) * B := by
  induction w with
  | nil => simp [displacementSq]
  | cons a w ih =>
      have ha := hw a (by simp)
      have htail := ih fun s hs => hw s (List.mem_cons_of_mem _ hs)
      simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (sqrt_displacement_mul_le f a w.prod).trans (by linarith)

private theorem exists_large_factor_displacement {k : ℕ} (hk : 0 < k)
    (H : Fin k → Subgroup G)
    (product : ∀ g : G, ∃ a : Fin k → G, (∀ i, a i ∈ H i) ∧ (List.ofFn a).prod = g)
    (f : G → ℝ) (hf : (∑ x, f x) = 0) :
    ∃ i : Fin k, ∃ a : H i, 2 * mass f ≤ (k : ℝ) ^ 2 * displacementSq f a := by
  obtain ⟨g, hg⟩ := exists_large_displacement f hf
  obtain ⟨a, ha, hprod⟩ := product g
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j => displacementSq f (a j)) Finset.univ_nonempty
  have bound := sqrt_displacement_prod_le f (List.ofFn a)
    (Real.sqrt (displacementSq f (a i))) (List.forall_mem_ofFn_iff.mpr fun j =>
      Real.sqrt_le_sqrt (hi j (Finset.mem_univ _)))
  rw [hprod, List.length_ofFn] at bound
  have square := (sq_le_sq₀ (Real.sqrt_nonneg (displacementSq f g))
    (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))).mpr bound
  rw [mul_pow, Real.sq_sqrt (displacementSq_nonneg f g),
    Real.sq_sqrt (displacementSq_nonneg f (a i))] at square
  exact ⟨i, ⟨a i, ha i⟩, hg.trans square⟩

private def cosetMean (H : Subgroup G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ h : H, f ((h : G) * x)) / (Fintype.card H : ℝ)

private def residual (H : Subgroup G) (f : G → ℝ) (x : G) : ℝ :=
  f x - cosetMean H f x

private theorem cosetMean_invariant (H : Subgroup G) (f : G → ℝ) (a : H) (x : G) :
    cosetMean H f ((a : G) * x) = cosetMean H f x := by
  unfold cosetMean
  congr 1
  have rotated := Equiv.sum_comp (Equiv.mulRight a) (fun h : H => f ((h : G) * x))
  change (∑ h : H, f (((h * a : H) : G) * x)) = _ at rotated
  simpa only [Subgroup.coe_mul, mul_assoc] using rotated

private theorem residual_sum_zero (H : Subgroup G) (f : G → ℝ) (x : G) :
    (∑ h : H, residual H f ((h : G) * x)) = 0 := by
  have card_ne : (Fintype.card H : ℝ) ≠ 0 := by positivity
  simp only [residual, cosetMean_invariant, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  unfold cosetMean
  field_simp
  ring

private theorem residual_diff (H : Subgroup G) (f : G → ℝ) (a : H) (x : G) :
    residual H f ((a : G) * x) - residual H f x = f ((a : G) * x) - f x := by
  rw [residual, residual, cosetMean_invariant]
  ring

private theorem displacement_le_residual (H : Subgroup G) (f : G → ℝ) (a : H) :
    displacementSq f (a : G) ≤ 4 * mass (residual H f) := by
  unfold displacementSq
  simp_rw [← residual_diff H f a]
  calc
    _ ≤ ∑ x : G, (2 * residual H f ((a : G) * x) ^ 2 + 2 * residual H f x ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith only [sq_nonneg (residual H f ((a : G) * x) + residual H f x)]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have translated :
          (∑ x : G, residual H f ((a : G) * x) ^ 2) = ∑ x : G, residual H f x ^ 2 :=
        Equiv.sum_comp (Equiv.mulLeft (a : G)) (fun x => residual H f x ^ 2)
      rw [translated]
      unfold mass
      ring

private theorem sum_translates (H : Subgroup G) (g : G → ℝ) :
    (∑ x : G, ∑ h : H, g ((h : G) * x)) = (Fintype.card H : ℝ) * ∑ x : G, g x := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _h : H, ∑ x : G, g x :=
      Finset.sum_congr rfl fun h _ => Equiv.sum_comp (Equiv.mulLeft (h : G)) g
    _ = _ := by simp [nsmul_eq_mul]

private theorem subgroup_gap_translates (S : Finset G) (H : Subgroup G) (gapValue : ℝ)
    (gap : HasDirichletGap (subgroupGenerators S H) gapValue) (f : G → ℝ) :
    gapValue * mass (residual H f) ≤
      (∑ s ∈ subgroupGenerators S H, displacementSq f (s : G)) /
        (2 * ((subgroupGenerators S H).card : ℝ)) := by
  have translated (x : G) :
      gapValue * (∑ h : H, residual H f ((h : G) * x) ^ 2) ≤
        (∑ s ∈ subgroupGenerators S H, ∑ h : H,
          (f ((s : G) * ((h : G) * x)) - f ((h : G) * x)) ^ 2) /
          (2 * ((subgroupGenerators S H).card : ℝ)) := by
    have h := gap (fun h : H => residual H f ((h : G) * x)) (residual_sum_zero H f x)
    simpa only [dirichletEnergy, Subgroup.coe_mul, mul_assoc, residual_diff] using h
  have left :
      (∑ x : G, gapValue * ∑ h : H, residual H f ((h : G) * x) ^ 2) =
        (Fintype.card H : ℝ) * (gapValue * mass (residual H f)) := by
    rw [← Finset.mul_sum, sum_translates H (fun x => residual H f x ^ 2)]
    unfold mass
    ring
  have right :
      (∑ x : G, (∑ s ∈ subgroupGenerators S H, ∑ h : H,
        (f ((s : G) * ((h : G) * x)) - f ((h : G) * x)) ^ 2) /
        (2 * ((subgroupGenerators S H).card : ℝ))) =
        (Fintype.card H : ℝ) * ((∑ s ∈ subgroupGenerators S H, displacementSq f (s : G)) /
          (2 * ((subgroupGenerators S H).card : ℝ))) := by
    have sum_displacements (s : H) :
        (∑ x : G, ∑ h : H, (f ((s : G) * ((h : G) * x)) - f ((h : G) * x)) ^ 2) =
          (Fintype.card H : ℝ) * displacementSq f (s : G) :=
      sum_translates H (fun x => (f ((s : G) * x) - f x) ^ 2)
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [sum_displacements]
    rw [← Finset.mul_sum, mul_div_assoc]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => translated x)
  rw [left, right] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem subgroup_energy_le (S : Finset G) (H : Subgroup G)
    (hS : S.Nonempty) (hSH : (subgroupGenerators S H).Nonempty) (gapValue : ℝ)
    (gap : HasDirichletGap (subgroupGenerators S H) gapValue) (f : G → ℝ) :
    ((subgroupGenerators S H).card : ℝ) / S.card * gapValue * mass (residual H f) ≤
      dirichletEnergy S f := by
  let inclusion : H ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have subset : (subgroupGenerators S H).map inclusion ⊆ S := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_subtype.mp hs
  have compare : (∑ s ∈ subgroupGenerators S H, displacementSq f (s : G)) ≤
      ∑ s ∈ S, displacementSq f s := by
    calc
      _ = ∑ s ∈ (subgroupGenerators S H).map inclusion, displacementSq f s :=
        (Finset.sum_map _ inclusion (displacementSq f)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset
        (fun a _ _ => displacementSq_nonneg f a)
  have hS_pos : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hSH_pos : 0 < ((subgroupGenerators S H).card : ℝ) := by exact_mod_cast hSH.card_pos
  have weighted := mul_le_mul_of_nonneg_left (subgroup_gap_translates S H gapValue gap f)
    (div_nonneg hSH_pos.le hS_pos.le)
  have cancel :
      (((subgroupGenerators S H).card : ℝ) / S.card) *
        ((∑ s ∈ subgroupGenerators S H, displacementSq f (s : G)) /
          (2 * ((subgroupGenerators S H).card : ℝ))) =
        (∑ s ∈ subgroupGenerators S H, displacementSq f (s : G)) / (2 * (S.card : ℝ)) := by
    field_simp
  rw [cancel, ← mul_assoc] at weighted
  exact weighted.trans (div_le_div_of_nonneg_right compare (by positivity))

/-- Bounded products transfer subgroup gaps to the ambient finite group.
Take μ to be a common nonnegative lower bound on the subgroup gaps weighted
by their proportion of the ambient generators. The resulting gap is
μ divided by 2k². -/
theorem gap_of_bounded_product (S : Finset G) (hS : S.Nonempty)
    {k : ℕ} (hk : 0 < k) (H : Fin k → Subgroup G)
    (hSH : ∀ i, (subgroupGenerators S (H i)).Nonempty)
    (product : ∀ g : G, ∃ a : Fin k → G, (∀ i, a i ∈ H i) ∧ (List.ofFn a).prod = g)
    (gapValue : Fin k → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (gaps : ∀ i, HasDirichletGap (subgroupGenerators S (H i)) (gapValue i))
    (bound : ∀ i, μ ≤ ((subgroupGenerators S (H i)).card : ℝ) / S.card * gapValue i) :
    HasDirichletGap S (μ / (2 * (k : ℝ) ^ 2)) := by
  intro f hf
  obtain ⟨i, a, moved⟩ := exists_large_factor_displacement hk H product f hf
  have residual_large : mass f / (2 * (k : ℝ) ^ 2) ≤ mass (residual (H i) f) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (displacement_le_residual (H i) f a)
      (sq_nonneg (k : ℝ))
    linarith only [moved, h]
  change (μ / (2 * (k : ℝ) ^ 2)) * mass f ≤ _
  calc
    _ = μ * (mass f / (2 * (k : ℝ) ^ 2)) := by ring
    _ ≤ μ * mass (residual (H i) f) := mul_le_mul_of_nonneg_left residual_large hμ
    _ ≤ _ := (mul_le_mul_of_nonneg_right (bound i) (mass_nonneg _)).trans
      (subgroup_energy_le S (H i) hS (hSH i) (gapValue i) (gaps i) f)

end
end Kontorovich.ApollonianLocalGlobal
