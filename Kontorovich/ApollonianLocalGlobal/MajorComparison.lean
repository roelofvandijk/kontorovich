module

public import Kontorovich.ApollonianLocalGlobal.BoxEnsemble

/-! BK §6. Compare the rational average with a local factor times a real
average at each pair. The discrepancy is measured after summing the words.
Only primitive pairs are used for positivity. All pairs enter truncation. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical

def realAtPair (s : Seed) (W : Window) (K : ℤ → ℝ) (p : ℕ × ℕ) (n : ℕ) : ℝ :=
  (W.rows.map fun r => if (r.x, r.y) = p then
    r.weight * K (value s W r - n) else 0).sum

def BoxEnsemble.box (E : BoxEnsemble) := Finset.Icc 1 E.X ×ˢ Finset.Icc 1 E.Y

def BoxEnsemble.primitive (E : BoxEnsemble) :=
  E.box.filter fun p => IsCoprime (2 * (p.1 : ℤ)) (p.2 : ℤ)

private theorem list_interchange {α ι : Type} (P : Finset ι) (rows : List α)
    (f : ι → α → ℝ) :
    (∑ p ∈ P, (rows.map (f p)).sum) = (rows.map fun r => ∑ p ∈ P, f p r).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem BoxEnsemble.major_primitive (E : BoxEnsemble) (s : Seed) (n : ℕ) :
    major s E.window exactWeight n = ∑ p ∈ E.primitive, majorAtPair s E.window p n := by
  unfold major majorAtPair
  rw [list_interchange E.primitive E.window.rows
    (fun p r => if (r.x,r.y) = p then r.weight * majorKernel E.window (value s E.window r - n)
      else 0)]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hp : (r.x,r.y) ∈ E.box :=
    rectangularRows_mem_box E.words E.X E.Y E.spatial E.spatial_nonneg r hr
  simp only [Finset.sum_ite_eq, primitive, Finset.mem_filter, hp, true_and, exactWeight,
    ite_mul, zero_mul]

private theorem BoxEnsemble.real_mass (E : BoxEnsemble) (s : Seed) (A : Finset ℕ)
    (K : ℤ → ℝ) (hK : ∀ m, 0 ≤ K m)
    (hL : ∀ v : ℤ, (∑ n ∈ A, K (v - n)) ≤ 16)
    (p : ℕ × ℕ) (hp : p ∈ E.box) :
    (∑ n ∈ A, |realAtPair s E.window K p n|) ≤ 16 * E.mass := by
  let w (r : Sample) := if (r.x,r.y) = p then r.weight else 0
  have hw (r : Sample) : 0 ≤ w r := by
    unfold w
    split
    · exact r.nonneg
    · exact le_rfl
  have hrow (rs : List Sample) :
      (∑ n ∈ A, |(rs.map fun r => w r * K (value s E.window r - n)).sum|) ≤
        16 * (rs.map w).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (Finset.sum_le_sum (fun n _ => abs_add_le _ _)).trans ?_
      rw [Finset.sum_add_distrib, mul_add]
      refine add_le_add ?_ ih
      simp_rw [abs_mul, abs_of_nonneg (hw r), abs_of_nonneg (hK _)]
      rw [← Finset.mul_sum, mul_comm 16]
      exact mul_le_mul_of_nonneg_left (hL _) (hw r)
  have he : (E.window.rows.map w).sum = E.spatial p * E.mass := by
    unfold window w mass
    rw [rectangularRows_pair_weight]
    exact ite_eq_left hp
  have hm : 0 ≤ E.mass := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact a.nonneg
  have ht := hrow E.window.rows
  rw [he] at ht
  have h := ht.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (E.spatial_le p hp) hm).trans_eq (one_mul _)) (by norm_num))
  simpa only [realAtPair, w, ite_mul, zero_mul] using h

/-- A single error budget supplies the primitive shortfall and all-pair
major transfer. No positivity is required of the nonprimitive local factors. -/
theorem BoxEnsemble.compare (E : BoxEnsemble) (s : Seed) (A : Finset ℕ)
    (K : ℤ → ℝ) (hK : ∀ m, 0 ≤ K m)
    (hL : ∀ v : ℤ, (∑ n ∈ A, K (v - n)) ≤ 16)
    (ρ : ℕ × ℕ → ℕ → ℝ) (H ε B : ℝ) (hH : 0 ≤ H)
    (hρ : ∀ p ∈ E.box, ∀ n ∈ A, |ρ p n| ≤ H)
    (hd : ∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s E.window p n -
      ρ p n * realAtPair s E.window K p n|) ≤ ε)
    (hmain : (∑ n ∈ A, max 0 (2 -
      ∑ p ∈ E.primitive, ρ p n * realAtPair s E.window K p n)) +
      E.primitive.card * ε ≤ B) :
    (∑ n ∈ A, max 0 (2 - major s E.window exactWeight n)) ≤ B ∧
    ∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s E.window p n|) ≤ ε + H * (16 * E.mass) := by
  let a := majorAtPair s E.window
  let b := fun p n => ρ p n * realAtPair s E.window K p n
  constructor
  · refine le_trans ?_ hmain
    calc
      _ ≤ ∑ n ∈ A, (max 0 (2 - ∑ p ∈ E.primitive, b p n) +
          ∑ p ∈ E.primitive, |a p n - b p n|) := by
        apply Finset.sum_le_sum
        intro n _
        rw [E.major_primitive]
        have h := Finset.abs_sum_le_sum_abs (fun p => a p n - b p n) E.primitive
        rw [Finset.sum_sub_distrib] at h
        change max 0 (2 - ∑ p ∈ E.primitive, a p n) ≤ _
        apply max_le
        · exact add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        · linarith only [h, neg_le_abs ((∑ p ∈ E.primitive, a p n) -
            ∑ p ∈ E.primitive, b p n), le_max_right (0:ℝ) (2 - ∑ p ∈ E.primitive, b p n)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        apply add_le_add le_rfl
        rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun p hp => hd p (Finset.mem_filter.mp hp).1
  · intro p hp
    calc
      _ ≤ ∑ n ∈ A, (|a p n - b p n| + H * |realAtPair s E.window K p n|) := by
        refine Finset.sum_le_sum fun n hn => ?_
        change |a p n| ≤ _
        have hh : |a p n| ≤ |a p n - b p n| + |b p n| := by
          simpa only [sub_add_cancel] using abs_add_le (a p n - b p n) (b p n)
        apply hh.trans
        unfold b
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hρ p hp n hn) (abs_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (hd p hp) (mul_le_mul_of_nonneg_left (E.real_mass s A K hK hL p hp) hH)

end Kontorovich.ApollonianLocalGlobal
