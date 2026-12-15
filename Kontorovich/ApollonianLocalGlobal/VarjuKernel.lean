module

public import Kontorovich.ApollonianLocalGlobal.VarjuKernelStep
public import Kontorovich.ApollonianLocalGlobal.VarjuAssembly
import Mathlib.Tactic.Group

/-! The dyadic kernel in Lemma A.4, as a bounded alternating product. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem varju_kernel_dyadic_word (n : ℕ) (g : BKGaussianSL2)
    (hg : bkAppendixReduction 128 g = 1) :
    ∃ A B E : VarjuRealSL, dyadicNearIdentity A.val ∧ dyadicNearIdentity B.val ∧
      dyadicNearIdentity E.val ∧ bkAppendixReduction (2^(n+7)) (varjuKernelWord A B E) =
        bkAppendixReduction (2^(n+7)) g := by
  induction n with
  | zero =>
    have h₁ : dyadicNearIdentity (1 : VarjuRealSL).val :=
      ⟨0, by rw [smul_zero,add_zero]; rfl⟩
    refine ⟨1,1,1,h₁,h₁,h₁,?_⟩
    change bkAppendixReduction 128 (varjuKernelWord 1 1 1) = bkAppendixReduction 128 g
    simp [varjuKernelWord, hg, mul_assoc]
  | succ n ih =>
    obtain ⟨A,B,E,hA,hB,hE,he⟩ := ih
    exact varju_kernel_dyadic_step n g A B E hA hB hE he.symm

private theorem varju_kernel_embed_mem (A : VarjuRealSL) (hA : dyadicNearIdentity A.val) :
    varjuKernelEmbed A ∈ varjuSignedSubgroup 0 := by
  refine ⟨A,varju_kernel_near_mem_real A hA,?_⟩
  simp [varjuGaussianLift, varjuConjugator]

theorem varju_kernel_dyadic_pairs (m : ℕ) (g : BKGaussianSL2)
    (hg : bkAppendixReduction 128 g = 1) :
    ∃ w : List (varjuLocalImage (2^m) 0 × varjuLocalImage (2^m) 1),
      w.length ≤ 3 ∧ (w.map (fun x => x.1.val * x.2.val)).prod = bkAppendixReduction (2^m) g := by
  by_cases hm : m ≤ 7
  · have h128 : bkAppendixReduction (2^7) g = bkAppendixReduction (2^7) 1 := by
      rw [map_one]
      exact hg
    have hh := varju_kernel_reduce_dvd (pow_dvd_pow 2 hm) h128
    exact ⟨[], by simp, by simpa only [List.map_nil, List.prod_nil, map_one] using hh.symm⟩
  · let n := m - 7
    have hn : n + 7 = m := by dsimp [n]; omega
    obtain ⟨A,B,E,hA,hB,hE,he⟩ := varju_kernel_dyadic_word n g hg
    rw [hn] at he
    let q := 2^m
    let C := bkAppendixGenerator 2
    have hC : C ∈ varjuSignedSubgroup 1 := by
      rw [varju_signedSubgroup_eq_central_closure]
      exact Subgroup.subset_closure (by simp [C, varjuGeneratorIndex])
    let u : varjuLocalImage q 0 := ⟨_, varjuKernelEmbed A, varju_kernel_embed_mem A hA, rfl⟩
    let v : varjuLocalImage q 0 := ⟨_, varjuKernelEmbed B, varju_kernel_embed_mem B hB, rfl⟩
    let w : varjuLocalImage q 0 := ⟨_, varjuKernelEmbed E, varju_kernel_embed_mem E hE, rfl⟩
    let c : varjuLocalImage q 1 := ⟨_, C, hC, rfl⟩
    let c' : varjuLocalImage q 1 := ⟨_, C⁻¹*C⁻¹,
      (varjuSignedSubgroup 1).mul_mem ((varjuSignedSubgroup 1).inv_mem hC)
        ((varjuSignedSubgroup 1).inv_mem hC), rfl⟩
    refine ⟨[(u,c),(v,c),(w,c')], Nat.le_refl 3, ?_⟩
    rw [← he]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, u,v,w,c,c']
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    dsimp [varjuKernelWord, C]
    group

end Kontorovich.ApollonianLocalGlobal
