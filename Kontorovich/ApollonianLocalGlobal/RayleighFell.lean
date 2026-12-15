module

public import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cyclic-coefficient criterion for the Fell Gram-matrix approximation
used in the spectral support passage of BK §4.3. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace

theorem bk_rayleigh_cyclic_gram_sum {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (π : BKUnitaryAction U) (x : U)
    (S : Finset BKSpinGroup) (a b : BKSpinGroup → ℂ) (g : BKSpinGroup) :
    ⟪π.operator g (∑ j ∈ S, a j • π.operator j x), ∑ k ∈ S, b k • π.operator k x⟫_ℂ =
      ∑ j ∈ S, ∑ k ∈ S, (conj (a j) * b k) * ⟪π.operator (k⁻¹*g*j) x, x⟫_ℂ := by
  have hinner (j k : BKSpinGroup) :
      ⟪π.operator g (π.operator j x), π.operator k x⟫_ℂ = ⟪π.operator (k⁻¹*g*j) x, x⟫_ℂ := by
    have hc : π.operator k⁻¹ (π.operator k x) = x := by
      rw [← π.map_mul, inv_mul_cancel, π.map_one]
    calc
      _ = ⟪π.operator k⁻¹ (π.operator g (π.operator j x)), π.operator k⁻¹ (π.operator k x)⟫_ℂ :=
        ((π.operator k⁻¹).inner_map_map _ _).symm
      _ = _ := by simp only [π.map_mul, hc]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Compact convergence of the single spherical coefficient gives the
Fell Gram approximation for finite sums of its cyclic translates. -/
theorem bk_rayleigh_fell_on_cyclic_span
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : BKUnitaryAction U) (ρ : BKUnitaryAction V) (x : U) (s : ℝ)
    (hcoeff : ∀ g, ⟪π.operator g x, x⟫_ℂ = bkSphericalCoefficient s g)
    (hweak : bkWeaklyContainsSpherical ρ s)
    (n : ℕ) (S : Finset BKSpinGroup) (d : Fin n → BKSpinGroup → ℂ)
    (K : Set BKSpinGroup) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → Fin n → V), ∀ a b, ∀ g ∈ K,
      ‖⟪π.operator g (∑ j ∈ S, d a j • π.operator j x), ∑ k ∈ S, d b k • π.operator k x⟫_ℂ -
        ∑ r, ⟪ρ.operator g (w r a), w r b⟫_ℂ‖ < ε := by
  classical
  let F (a b : Fin n) (j k : BKSpinGroup) := conj (d a j) * d b k
  let B (a b : Fin n) := ∑ j ∈ S, ∑ k ∈ S, ‖F a b j k‖
  let A := ∑ a, ∑ b, B a b
  have hB (a b) : 0 ≤ B a b := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB a b
  have hBA (a b : Fin n) : B a b ≤ A :=
    (Finset.single_le_sum (fun j _ => hB a j) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hB i j) (Finset.mem_univ a))
  let δ := ε / (A+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let K' := ⋃ p : ↥S × ↥S, (fun g : BKSpinGroup => p.2.val⁻¹ * g * p.1.val) '' K
  have hK' : IsCompact K' := isCompact_iUnion fun p =>
    hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨m, v, hv⟩ := hweak K' hK' δ hδ
  let w (r : Fin m) (a : Fin n) := ∑ j ∈ S, d a j • ρ.operator j (v r)
  refine ⟨m, w, ?_⟩
  intro a b g hg
  have hw : (∑ r, ⟪ρ.operator g (w r a), w r b⟫_ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, F a b j k * ∑ r, ⟪ρ.operator (k⁻¹*g*j) (v r), v r⟫_ℂ := by
    simp_rw [w, bk_rayleigh_cyclic_gram_sum, F, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  let E (j k : BKSpinGroup) := bkSphericalCoefficient s (k⁻¹*g*j) -
    ∑ r, ⟪ρ.operator (k⁻¹*g*j) (v r), v r⟫_ℂ
  have hE (j : BKSpinGroup) (hj : j ∈ S) (k : BKSpinGroup) (hk : k ∈ S) : ‖E j k‖ ≤ δ :=
    (hv _ (Set.mem_iUnion.mpr ⟨(⟨j,hj⟩,⟨k,hk⟩), ⟨g,hg,rfl⟩⟩)).le
  rw [bk_rayleigh_cyclic_gram_sum, hw]
  change ‖(∑ j ∈ S, ∑ k ∈ S, F a b j k * ⟪π.operator (k⁻¹*g*j) x, x⟫_ℂ) -
    ∑ j ∈ S, ∑ k ∈ S, F a b j k * ∑ r, ⟪ρ.operator (k⁻¹*g*j) (v r), v r⟫_ℂ‖ < ε
  simp_rw [hcoeff, ← Finset.sum_sub_distrib, ← mul_sub]
  change ‖∑ j ∈ S, ∑ k ∈ S, F a b j k * E j k‖ < ε
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ‖F a b j k‖ * δ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hE j hj k hk) (norm_nonneg _)
    _ = B a b * δ := by simp only [B, Finset.sum_mul]
    _ ≤ A * δ := mul_le_mul_of_nonneg_right (hBA a b) hδ.le
    _ < (A+1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := by
      dsimp [δ]
      rw [mul_comm, div_mul_cancel₀ _ (by linarith)]

/-- The bundled representation used in the ordinary Fell theory. -/
def BKUnitaryAction.toContRepresentation {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (π : BKUnitaryAction U) : ContRepresentation ℂ BKSpinGroup U where
  toMonoidHom :=
    { toFun := fun g => (π.operator g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun u => π.map_one u
      map_mul' := fun g h => ContinuousLinearMap.ext fun u => π.map_mul g h u }

@[simp] theorem BKUnitaryAction.toContRepresentation_apply {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (π : BKUnitaryAction U) (g : BKSpinGroup) (u : U) :
    π.toContRepresentation g u = π.operator g u := rfl

theorem bk_rayleigh_gram_stability {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : BKUnitaryAction U) (g : BKSpinGroup) (u₁ u₂ v₁ v₂ : U) :
    ‖⟪π.operator g u₁, u₂⟫_ℂ - ⟪π.operator g v₁, v₂⟫_ℂ‖ ≤
      ‖u₁ - v₁‖ * ‖u₂‖ + ‖v₁‖ * ‖u₂ - v₂‖ := by
  have hs : ⟪π.operator g u₁, u₂⟫_ℂ - ⟪π.operator g v₁, v₂⟫_ℂ =
      ⟪π.operator g (u₁-v₁), u₂⟫_ℂ + ⟪π.operator g v₁, u₂-v₂⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hs]
  exact (norm_add_le _ _).trans <| add_le_add
    (by simpa only [(π.operator g).norm_map] using norm_inner_le_norm (π.operator g (u₁-v₁)) u₂)
    (by simpa only [(π.operator g).norm_map] using norm_inner_le_norm (π.operator g v₁) (u₂-v₂))

/-- The repository's one-coefficient weak containment upgrades to Fell's
full compact Gram-matrix approximation for a cyclic model. -/
theorem bk_rayleigh_fell_gram_of_cyclic
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : BKUnitaryAction U) (ρ : BKUnitaryAction V) (x : U) (s : ℝ)
    (hcoeff : ∀ g, ⟪π.operator g x, x⟫_ℂ = bkSphericalCoefficient s g)
    (hcyc : Dense (Submodule.span ℂ (Set.range (fun g => π.operator g x)) : Set U))
    (hweak : bkWeaklyContainsSpherical ρ s)
    (n : ℕ) (u : Fin n → U) (K : Set BKSpinGroup) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → Fin n → V), ∀ a b, ∀ g ∈ K,
      ‖⟪π.toContRepresentation g (u a), u b⟫_ℂ -
        ∑ r, ⟪ρ.toContRepresentation g (w r a), w r b⟫_ℂ‖ < ε := by
  classical
  let B := ∑ a, ‖u a‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => norm_nonneg _
  have huB (a : Fin n) : ‖u a‖ ≤ B := Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ _)
  let δ := min 1 (ε / (4 * (2 * B + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  let L := Finsupp.linearCombination ℂ (fun g => π.operator g x)
  have hex (a : Fin n) : ∃ c : BKSpinGroup →₀ ℂ, ‖u a - L c‖ < δ := by
    obtain ⟨y, hy, hys⟩ := (Metric.dense_iff.mp hcyc) (u a) δ hδ
    change y ∈ Submodule.span ℂ (Set.range (fun g => π.operator g x)) at hys
    rw [← Finsupp.range_linearCombination] at hys
    obtain ⟨c, rfl⟩ := hys
    exact ⟨c, by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy⟩
  choose d hd using hex
  let S := Finset.univ.biUnion fun a : Fin n => (d a).support
  let z (a : Fin n) := ∑ j ∈ S, (d a) j • π.operator j x
  have hS (a : Fin n) : (d a).support ⊆ S := fun j hj =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩
  have hz (a) : z a = L (d a) := by
    change _ = Finsupp.linearCombination ℂ (fun g => π.operator g x) (d a)
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    symm
    apply Finset.sum_subset (hS a)
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
  have hd' (a) : ‖u a - z a‖ ≤ δ := by rw [hz]; exact (hd a).le
  have hzB (a) : ‖z a‖ ≤ B + 1 := by
    have his : ‖z a - u a‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (hd' a).trans (min_le_left _ _)
    calc
      ‖z a‖ = ‖u a + (z a - u a)‖ := by rw [add_comm (u a), sub_add_cancel]
      _ ≤ ‖u a‖ + ‖z a - u a‖ := norm_add_le _ _
      _ ≤ B + 1 := add_le_add (huB a) his
  have hbound (a b : Fin n) (g : BKSpinGroup) :
      ‖⟪π.operator g (u a), u b⟫_ℂ - ⟪π.operator g (z a), z b⟫_ℂ‖ ≤ ε/4 := by
    calc
      _ ≤ ‖u a - z a‖ * ‖u b‖ + ‖z a‖ * ‖u b - z b‖ :=
        bk_rayleigh_gram_stability π g _ _ _ _
      _ ≤ δ * B + (B+1) * δ := add_le_add
        (mul_le_mul (hd' a) (huB b) (norm_nonneg _) hδ.le)
        (mul_le_mul (hzB a) (hd' b) (norm_nonneg _) (by linarith))
      _ = (2 * B + 1) * δ := by ring
      _ ≤ (2 * B + 1) * (ε / (4 * (2 * B + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε/4 := by
        have hne : 2 * B + 1 ≠ 0 := by positivity
        rw [← div_div, mul_comm (2 * B + 1), div_mul_cancel₀ _ hne]
  obtain ⟨m, w, hw⟩ := bk_rayleigh_fell_on_cyclic_span π ρ x s hcoeff hweak n S
    (fun a j => d a j) K hK (ε/2) (by linarith)
  refine ⟨m, w, ?_⟩
  intro a b g hg
  simp only [BKUnitaryAction.toContRepresentation_apply]
  let P := ⟪π.operator g (u a), u b⟫_ℂ
  let Q := ⟪π.operator g (z a), z b⟫_ℂ
  let R := ∑ r, ⟪ρ.operator g (w r a), w r b⟫_ℂ
  change ‖P - R‖ < ε
  have hQR : ‖Q - R‖ < ε/2 := hw a b g hg
  have hPQ : ‖P - Q‖ ≤ ε/4 := hbound a b g
  rw [show P - R = (P - Q) + (Q - R) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Kontorovich.ApollonianLocalGlobal
