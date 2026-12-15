module
public import Kontorovich.ApollonianLocalGlobal.VarjuAssembly
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Varjú A.4. Choose a short integral representative in the base
quotient. The lift need not be a homomorphism. Its residual factor lies
in the kernel treated by the three-conjugate argument. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

abbrev VarjuPair := varjuSignedSubgroup 0 × varjuSignedSubgroup 1

def varjuPairProduct (w : List VarjuPair) : BKGaussianSL2 :=
  (w.map fun x => x.1.val * x.2.val).prod

def varjuBall (q : ℕ) [NeZero q] (k : ℕ) : Finset (BKAppendixQuotient q) :=
  univ.filter fun y => ∃ w : List VarjuPair, w.length ≤ k ∧
    bkAppendixReduction q (varjuPairProduct w) = y.val

private theorem varju_ball_stable (q : ℕ) [NeZero q] :
    ∃ k < Fintype.card (BKAppendixQuotient q), varjuBall q (k+1) ⊆ varjuBall q k := by
  by_contra! h
  have hc (k : ℕ) (hk : k ≤ Fintype.card (BKAppendixQuotient q)) :
      k < (varjuBall q k).card := by
    induction k with
    | zero =>
      apply card_pos.mpr
      refine ⟨1,mem_filter.mpr ⟨mem_univ _,[],le_rfl,?_⟩⟩
      simp [varjuPairProduct]
    | succ k ih =>
      have hs : varjuBall q k ⊆ varjuBall q (k+1) := by
        intro y hy
        obtain ⟨hm,w,hw,he⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hm,w,hw.trans (Nat.le_succ _),he⟩
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card ⟨hs,h k hk⟩)
  exact (not_lt_of_ge (card_le_univ _)) (hc _ le_rfl)

private theorem varju_generator_pair (g : BKGaussianSL2) (hg : g ∈ bkAppendixGenerators) :
    (g ∈ varjuSignedSubgroup 0 ∨ g ∈ varjuSignedSubgroup 1) := by
  have hh (j : Fin 3) : ∃ b : Fin 2, bkAppendixGenerator j ∈ varjuSignedSubgroup b ∧
      -bkAppendixGenerator j ∈ varjuSignedSubgroup b := by
    fin_cases j
    · refine ⟨0,?_⟩
      rw [varjuSignedSubgroup_eq_closure]
      exact ⟨Subgroup.subset_closure (by simp),Subgroup.subset_closure (by simp)⟩
    · refine ⟨0,?_⟩
      rw [varjuSignedSubgroup_eq_closure]
      exact ⟨Subgroup.subset_closure (by simp [varjuGeneratorIndex]),
        Subgroup.subset_closure (by simp [varjuGeneratorIndex])⟩
    · refine ⟨1,?_⟩
      rw [varjuSignedSubgroup_eq_closure]
      exact ⟨Subgroup.subset_closure (by simp [varjuGeneratorIndex]),
        Subgroup.subset_closure (by simp [varjuGeneratorIndex])⟩
  obtain ⟨⟨j,r,s⟩,_,rfl⟩ := mem_image.mp hg
  obtain ⟨b,hp,hn⟩ := hh j
  have hm : (if s then -(if r then (bkAppendixGenerator j)⁻¹ else bkAppendixGenerator j)
      else (if r then (bkAppendixGenerator j)⁻¹ else bkAppendixGenerator j)) ∈
      varjuSignedSubgroup b := by
    cases r <;> cases s
    · exact hp
    · exact hn
    · exact (varjuSignedSubgroup b).inv_mem hp
    · simpa using (varjuSignedSubgroup b).inv_mem hn
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact Or.inl hm
  · exact Or.inr hm

private theorem varju_short_representative (q : ℕ) [NeZero q] (g : BKGaussianSL2)
    (hg : g ∈ bkAppendixGroup) :
    ∃ w : List VarjuPair, w.length ≤ Fintype.card (BKAppendixQuotient q) ∧
      bkAppendixReduction q (varjuPairProduct w) = bkAppendixReduction q g := by
  obtain ⟨k,hk,hstable⟩ := varju_ball_stable q
  let P (x : BKGaussianSL2) := ∃ w : List VarjuPair, w.length ≤ k ∧
    bkAppendixReduction q (varjuPairProduct w) = bkAppendixReduction q x
  have step (x : BKGaussianSL2) (hx : x ∈ varjuSignedSubgroup 0 ∨ x ∈ varjuSignedSubgroup 1)
      (y : BKGaussianSL2) (hy : y ∈ bkAppendixGroup) (ih : P y) : P (x*y) := by
    obtain ⟨w,hw,he⟩ := ih
    have hg' : x ∈ bkAppendixGroup := hx.elim (fun h => varjuSignedSubgroup_le 0 h) (fun h => varjuSignedSubgroup_le 1 h)
    have hpair : ∃ a : VarjuPair, a.1.val * a.2.val = x := by
      rcases hx with hx|hx
      · exact ⟨(⟨x,hx⟩,1),mul_one _⟩
      · exact ⟨(1,⟨x,hx⟩),one_mul _⟩
    obtain ⟨a,ha⟩ := hpair
    let z : BKAppendixQuotient q := ⟨_,x*y,bkAppendixGroup.mul_mem hg' hy,rfl⟩
    have hz : z ∈ varjuBall q (k+1) := by
      refine mem_filter.mpr ⟨mem_univ _,a::w,Nat.succ_le_succ hw,?_⟩
      change bkAppendixReduction q (a.1.val*a.2.val*varjuPairProduct w) = bkAppendixReduction q (x*y)
      rw [ha,map_mul,he,map_mul]
    exact (mem_filter.mp (hstable hz)).2
  have hp : P g := by
    apply Subgroup.closure_induction_left (p := fun g _ => P g) _ _ _ hg
    · exact ⟨[],Nat.zero_le _,rfl⟩
    · exact fun x hx => step x (varju_generator_pair x hx)
    · intro x hx
      exact step x⁻¹ ((varju_generator_pair x hx).imp
        (fun h => (varjuSignedSubgroup 0).inv_mem h) (fun h => (varjuSignedSubgroup 1).inv_mem h))
  obtain ⟨w,hw,he⟩ := hp
  exact ⟨w,hw.trans hk.le,he⟩

private theorem varju_reduced_pair_list (q : ℕ) (w : List VarjuPair) :
    ∃ v : List (varjuLocalImage q 0 × varjuLocalImage q 1),
      v.length = w.length ∧ (v.map (fun x => x.1.val * x.2.val)).prod =
        bkAppendixReduction q (varjuPairProduct w) := by
  let f (z : VarjuPair) : varjuLocalImage q 0 × varjuLocalImage q 1 :=
    ((bkAppendixReduction q).subgroupMap _ z.1,(bkAppendixReduction q).subgroupMap _ z.2)
  refine ⟨w.map f,by simp,?_⟩
  rw [varjuPairProduct,map_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  exact (map_mul (bkAppendixReduction q) a.1.val a.2.val).symm

/-- The base quotient contributes at most its order in alternating pairs.
The kernel contributes the three pairs in Varjú's conjugate word. -/
theorem varju_product_of_kernel (q b k : ℕ) [NeZero b]
    (hcard : Fintype.card (BKAppendixQuotient b) + 3 ≤ k)
    (hkernel : ∀ x : BKGaussianSL2, bkAppendixReduction b x = 1 →
      ∃ w : List (varjuLocalImage q 0 × varjuLocalImage q 1), w.length ≤ 3 ∧
        (w.map (fun z => z.1.val * z.2.val)).prod = bkAppendixReduction q x)
    (g : BKGaussianSL2) (hg : g ∈ bkAppendixGroup) :
    ∃ a : Fin (2*k) → Matrix.SpecialLinearGroup (Fin 2) (BKGaussianResidue q),
      (∀ j, a j ∈ alternatingSubgroups k (varjuLocalImage q 0)
        (varjuLocalImage q 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction q g := by
  obtain ⟨w,hw,he⟩ := varju_short_representative b g hg
  obtain ⟨v,hv,hv'⟩ := varju_reduced_pair_list q w
  obtain ⟨u,hu,hu'⟩ := hkernel ((varjuPairProduct w)⁻¹*g) (by
    rw [map_mul,map_inv,he,inv_mul_cancel])
  have hl : (v++u).length ≤ k := by rw [List.length_append,hv]; omega
  obtain ⟨a,ha,ha'⟩ := varju_pad_alternating_pairs _ _ _ hl
  refine ⟨a,ha,ha'.trans ?_⟩
  rw [List.map_append,List.prod_append,hv',hu',map_mul,map_inv,mul_inv_cancel_left]

end Kontorovich.ApollonianLocalGlobal
