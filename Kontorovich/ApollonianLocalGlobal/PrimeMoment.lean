module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "U" => (ZMod p)ˣ

/-- The Kloosterman sum of a weight on the nonzero elements of a prime field. -/
noncomputable def primeWeightedSum (f : U → ℂ) (a b : F) : ℂ :=
  ∑ x : U, f x * ZMod.stdAddChar (a * (x : F) + b * ((x⁻¹ : U) : F))

private def pairFreq (x : U × U) : F × F :=
  ((x.1 : F) + x.2, ((x.1⁻¹ : U) : F) + ((x.2⁻¹ : U) : F))

private def pairWeight (f : U → ℂ) (x : U × U) : ℂ := f x.1 * f x.2

private def pairPhase (a b : F) (x : U × U) : F :=
  a * (pairFreq x).1 + b * (pairFreq x).2

private noncomputable def primeCollisions (p : ℕ) [Fact p.Prime] :
    Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ)) :=
  Finset.univ.filter fun q => pairFreq q.1 = pairFreq q.2

private theorem collision_polynomial (x y z w : U)
    (hs : (x : F) + y = z + w)
    (hi : ((x⁻¹ : U) : F) + ((y⁻¹ : U) : F) =
      ((z⁻¹ : U) : F) + ((w⁻¹ : U) : F)) :
    ((x : F) + y) * ((z : F) - x) * ((z : F) - y) = 0 := by
  have hc := congrArg (fun t : F => t * (x : F) * y * z * w) hi
  have hm : ((x : F) + y) * (z : F) * w = ((z : F) + w) * (x : F) * y := by
    simpa only [add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm, Units.inv_mul,
      Units.mul_inv, one_mul, mul_one, add_comm, add_left_comm] using hc
  linear_combination (norm := ring_nf)
    -hm + ((x : F) * y - ((x : F) + y) * (z : F)) * hs

private theorem primeCollisions_card_le : (primeCollisions p).card ≤ 3 * p ^ 2 := by
  let base : Finset (U × U) := Finset.univ
  let direct := base.image fun q => (q, q)
  let swapped := base.image fun q => (q, (q.2, q.1))
  let opposite := base.image fun q => ((q.1, -q.1), (q.2, -q.2))
  have cover : primeCollisions p ⊆ direct ∪ swapped ∪ opposite := by
    intro q hq
    obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := q
    change ((x,y),(z,w)) ∈ Finset.univ.filter
      (fun q : (U × U) × (U × U) => pairFreq q.1 = pairFreq q.2) at hq
    have collision := (Finset.mem_filter.mp hq).2
    have hs : (x : F) + y = z + w := congrArg Prod.fst collision
    have hi : ((x⁻¹ : U) : F) + ((y⁻¹ : U) : F) =
        ((z⁻¹ : U) : F) + ((w⁻¹ : U) : F) := congrArg Prod.snd collision
    by_cases hzero : (x : F) + y = 0
    · have hy : y = -x := Units.ext (by rw [Units.val_neg]; linear_combination hzero)
      have hw : w = -z := Units.ext (by rw [Units.val_neg]; linear_combination hzero - hs)
      subst y
      subst w
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(x, z), Finset.mem_univ _, rfl⟩))
    have hp := collision_polynomial x y z w hs hi
    rw [mul_assoc] at hp
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hzero) with hz | hz
    · have hz' : z = x := Units.ext (sub_eq_zero.mp hz)
      subst z
      have hw : w = y := Units.ext (by linear_combination -hs)
      subst w
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))))
    · have hz' : z = y := Units.ext (sub_eq_zero.mp hz)
      subst z
      have hw : w = x := Units.ext (by linear_combination -hs)
      subst w
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))))
  have card_units : Fintype.card U ≤ p := by
    rw [ZMod.card_units]
    exact Nat.sub_le _ _
  have card_base : base.card ≤ p ^ 2 := by
    simpa only [base, Finset.card_univ, Fintype.card_prod, pow_two] using
      Nat.mul_le_mul card_units card_units
  have card_direct : direct.card ≤ base.card := Finset.card_image_le
  have card_swapped : swapped.card ≤ base.card := Finset.card_image_le
  have card_opposite : opposite.card ≤ base.card := Finset.card_image_le
  have h₁ := Finset.card_union_le direct swapped
  have h₂ := Finset.card_union_le (direct ∪ swapped) opposite
  have h₃ := Finset.card_le_card cover
  omega

private theorem stdAddChar_conj (x : F) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  let χ : AddChar F ℂ := ZMod.stdAddChar
  change star (χ x) = χ (-x)
  rw [χ.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (χ.norm_apply x)).symm

private theorem pair_orthogonality (u v : F) :
    (∑ a : F, ∑ b : F, ZMod.stdAddChar (a * u + b * v)) =
      if u = 0 ∧ v = 0 then (p : ℂ) ^ 2 else 0 := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar p),
    AddChar.sum_mulShift v (ZMod.isPrimitive_stdAddChar p)]
  simp only [ZMod.card]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, pow_two]

private theorem pair_expansion (f : U → ℂ) (a b : F) :
    ((‖primeWeightedSum f a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ u : U × U, ∑ v : U × U, pairWeight f u * star (pairWeight f v) *
        ZMod.stdAddChar (a * ((pairFreq u).1 - (pairFreq v).1) +
          b * ((pairFreq u).2 - (pairFreq v).2)) := by
  have hsq :
      primeWeightedSum f a b * primeWeightedSum f a b =
        ∑ u : U × U, pairWeight f u * ZMod.stdAddChar (pairPhase a b u) := by
    simp only [primeWeightedSum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hphase : pairPhase a b (x, y) =
        (a * (x : F) + b * ((x⁻¹ : U) : F)) + (a * (y : F) + b * ((y⁻¹ : U) : F)) := by
      dsimp [pairPhase, pairFreq]
      ring
    rw [hphase]
    simp only [AddChar.map_add_eq_mul, pairWeight]
    ring
  have hnorm (z : ℂ) : ((‖z‖ ^ 4 : ℝ) : ℂ) = (z * z) * star (z * z) := by
    calc
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
      _ = (z * star z) ^ 2 := by
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by rw [star_mul]; ring
  rw [hnorm, hsq]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, stdAddChar_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (pairWeight f u * star (pairWeight f v)) *
        (ZMod.stdAddChar (pairPhase a b u) * ZMod.stdAddChar (-pairPhase a b v)) := by ring
    _ = _ := by
      rw [← AddChar.map_add_eq_mul]
      congr 2
      unfold pairPhase
      ring

private theorem weighted_moment_identity (f : U → ℂ) :
    ((∑ a : F, ∑ b : F, ‖primeWeightedSum f a b‖ ^ 4 : ℝ) : ℂ) =
      (p : ℂ) ^ 2 * ∑ q ∈ primeCollisions p, pairWeight f q.1 * star (pairWeight f q.2) := by
  simp only [Complex.ofReal_sum, pair_expansion]
  have interchange (g : F → F → (U × U) → (U × U) → ℂ) :
      (∑ a, ∑ b, ∑ u, ∑ v, g a b u v) = ∑ u, ∑ v, ∑ a, ∑ b, g a b u v := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := (Finset.univ : Finset (F × F)))
        (t := (Finset.univ : Finset ((U × U) × (U × U))))
        (f := fun s t => g s.1 s.2 t.1 t.2))
  rw [interchange]
  simp_rw [← Finset.mul_sum, pair_orthogonality]
  unfold primeCollisions
  rw [Finset.sum_filter]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have heq : ((pairFreq u).1 - (pairFreq v).1 = 0 ∧
      (pairFreq u).2 - (pairFreq v).2 = 0) ↔ pairFreq u = pairFreq v := by
    simp only [sub_eq_zero, Prod.ext_iff]
  by_cases h : pairFreq u = pairFreq v <;> simp [heq, h, mul_comm]

/-- The weighted fourth moment over both frequencies of the prime field.
The three covers are direct matches, swapped pairs, and zero-sum pairs. -/
private theorem primeWeightedSum_fourth_moment_le (f : U → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ x : U, ‖f x‖ ≤ M) :
    (∑ a : F, ∑ b : F, ‖primeWeightedSum f a b‖ ^ 4) ≤ 3 * (p : ℝ) ^ 4 * M ^ 4 := by
  have pair_bound (q : U × U) : ‖pairWeight f q‖ ≤ M * M := by
    rw [pairWeight, norm_mul]
    exact mul_le_mul (hf _) (hf _) (norm_nonneg _) hM
  have term_bound (q : (U × U) × (U × U)) :
      ‖pairWeight f q.1 * star (pairWeight f q.2)‖ ≤ M ^ 4 := by
    rw [norm_mul, norm_star]
    calc
      _ ≤ (M * M) * (M * M) :=
        mul_le_mul (pair_bound _) (pair_bound _) (norm_nonneg _) (mul_nonneg hM hM)
      _ = _ := by ring
  have hnonneg : 0 ≤ ∑ a : F, ∑ b : F, ‖primeWeightedSum f a b‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have moment := congrArg norm (weighted_moment_identity f)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_mul, norm_pow,
    Complex.norm_natCast] at moment
  have hcount : ((primeCollisions p).card : ℝ) ≤ 3 * (p : ℝ) ^ 2 := by
    exact_mod_cast (primeCollisions_card_le (p := p))
  rw [moment]
  calc
    _ ≤ (p : ℝ) ^ 2 * ∑ q ∈ primeCollisions p, ‖pairWeight f q.1 * star (pairWeight f q.2)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)
    _ ≤ (p : ℝ) ^ 2 * ∑ _q ∈ primeCollisions p, M ^ 4 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => term_bound q) (sq_nonneg _)
    _ = (p : ℝ) ^ 2 * (((primeCollisions p).card : ℝ) * M ^ 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ 2 * (3 * (p : ℝ) ^ 2 * M ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (by positivity)) (sq_nonneg _)
    _ = _ := by ring

/-- Square-invariant weights allow rescaling the two frequencies by
reciprocal square units. -/
private theorem primeWeightedSum_square_scaling (f : U → ℂ) (hf : ∀ x u : U, f (x * u ^ 2) = f x)
    (a b : F) (u : U) :
    primeWeightedSum f (a * ((u ^ 2 : U) : F)) (b * ((((u ^ 2)⁻¹ : U) : F))) =
      primeWeightedSum f a b := by
  unfold primeWeightedSum
  have hs := Equiv.sum_comp (Equiv.mulRight (u ^ 2))
    (fun x : U => f x * ZMod.stdAddChar (a * (x : F) + b * ((x⁻¹ : U) : F)))
  change (∑ x : U, f (x * u ^ 2) * ZMod.stdAddChar
    (a * ((x * u ^ 2 : U) : F) + b * (((x * u ^ 2)⁻¹ : U) : F))) = _ at hs
  simpa only [hf, Units.val_mul, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hs

/-- The pointwise fourth-power bound from the orbit of a frequency under
square scaling. It includes the prime two and every second frequency. -/
theorem primeWeightedSum_pointwise_fourth_le (f : U → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ x : U, ‖f x‖ ≤ M)
    (hsquare : ∀ x u : U, f (x * u ^ 2) = f x) {a b : F} (ha : a ≠ 0) :
    ((p : ℝ) - 1) * ‖primeWeightedSum f a b‖ ^ 4 ≤ 6 * (p : ℝ) ^ 4 * M ^ 4 := by
  let scale : U → F × F := fun u => (a * ((u ^ 2 : U) : F), b * (((u ^ 2)⁻¹ : U) : F))
  let value : F × F → ℝ := fun q => ‖primeWeightedSum f q.1 q.2‖ ^ 4
  have fiber_bound (q : F × F) : (Finset.univ.filter (fun u => scale u = q)).card ≤ 2 := by
    set fiber := Finset.univ.filter (fun u => scale u = q)
    by_cases hne : fiber.Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hsubset : fiber ⊆ ({v, -v} : Finset U) := by
        intro u hu
        have he : a * ((u ^ 2 : U) : F) = a * ((v ^ 2 : U) : F) :=
          congrArg Prod.fst ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        have hs : (u : F) ^ 2 = (v : F) ^ 2 := by
          simpa only [Units.val_pow_eq_pow_val] using mul_left_cancel₀ ha he
        have hp : ((u : F) - v) * ((u : F) + v) = 0 := by linear_combination hs
        rcases mul_eq_zero.mp hp with heq | heq
        · have huv : u = v := Units.ext (sub_eq_zero.mp heq)
          simp [huv]
        · have huv : u = -v := Units.ext (by rw [Units.val_neg]; linear_combination heq)
          simp [huv]
      exact (Finset.card_le_card hsubset).trans
        (by simpa using Finset.card_insert_le v ({-v} : Finset U))
    · have hEmpty : fiber = ∅ := by simpa using hne
      simp [hEmpty]
  have hscale (u : U) : value (scale u) = ‖primeWeightedSum f a b‖ ^ 4 := by
    dsimp [value, scale]
    erw [primeWeightedSum_square_scaling f hsquare]
  have hcount :
      (∑ u : U, value (scale u)) = ((p : ℝ) - 1) * ‖primeWeightedSum f a b‖ ^ 4 := by
    simp only [hscale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card_units,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  have regroup := Finset.sum_fiberwise' (Finset.univ : Finset U) scale value
  rw [← hcount, ← regroup]
  calc
    _ = ∑ q : F × F, (((Finset.univ.filter fun u => scale u = q).card : ℝ) * value q) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q : F × F, 2 * value q := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_bound q) (by dsimp [value]; positivity)
    _ = 2 * (∑ a : F, ∑ b : F, ‖primeWeightedSum f a b‖ ^ 4) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ 2 * (3 * (p : ℝ) ^ 4 * M ^ 4) :=
      mul_le_mul_of_nonneg_left (primeWeightedSum_fourth_moment_le f M hM hf) (by norm_num)
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
