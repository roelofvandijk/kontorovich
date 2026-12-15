module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.WeakDual


/-! Pure states for the passage from general unitary actions to irreducible actions. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ComplexOrder InnerProductSpace
open Set

/-- The state space of a unital C*-algebra with its weak-* topology. -/
def bkStateSet (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (WeakDual ℂ A) := {φ | φ 1 = 1 ∧ Monotone φ.toStrongDual}

theorem bkStateSet_isCompact
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsCompact (bkStateSet A) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ A) 1).of_isClosed_subset ?_ ?_
  · have heq : bkStateSet A = {φ : WeakDual ℂ A | φ 1 = 1} ∩
        ⋂ a : A, ⋂ b : A, ⋂ (_ : a ≤ b), {φ : WeakDual ℂ A | φ a ≤ φ b} := by
      ext φ
      simp only [bkStateSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, Monotone]
      rfl
    rw [heq]
    apply (isClosed_eq (WeakDual.eval_continuous (1 : A)) continuous_const).inter
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (WeakDual.eval_continuous a) (WeakDual.eval_continuous b)
  · intro φ hφ
    have hh := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hφ.2
    change (↑‖φ.toStrongDual‖ : ℂ) = φ 1 at hh
    have hh' : ‖φ.toStrongDual‖ = 1 := by
      simpa only [hφ.1, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hh
    simpa [Metric.mem_closedBall, dist_zero_right] using hh'.le

theorem bkStateSet_exists_extreme_ge
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) {φ : WeakDual ℂ A} (hφ : φ ∈ bkStateSet A) :
    ∃ ψ ∈ (bkStateSet A).extremePoints ℝ, (φ a).re ≤ (ψ a).re := by
  let F : WeakDual ℂ A → ℝ := fun u => (u a).re
  have hc : Continuous F := Complex.continuous_re.comp (WeakDual.eval_continuous a)
  obtain ⟨ψ₀, hψ₀, hmax⟩ :=
    bkStateSet_isCompact.exists_isMaxOn ⟨φ, hφ⟩ hc.continuousOn
  let T := {ψ ∈ bkStateSet A | F ψ = F ψ₀}
  have hT : IsCompact T :=
    bkStateSet_isCompact.inter_right (isClosed_eq hc continuous_const)
  have hext : IsExtreme ℝ (bkStateSet A) T := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro x hx y hy z hz ⟨t, s, ht, hs, hts, rfl⟩
    exact ⟨hx, by
      have h₁ := hmax hx
      have h₂ := hmax hy
      change F x ≤ F ψ₀ at h₁
      change F y ≤ F ψ₀ at h₂
      have h₃ : t * F x + s * F y = F ψ₀ := by
        have hh := hz.2
        change (((t : ℂ) * x a + (s : ℂ) * y a).re) = F ψ₀ at hh
        simpa [F, Complex.add_re, Complex.mul_re] using hh
      by_contra hn
      have hh := mul_lt_mul_of_pos_left (lt_of_le_of_ne h₁ hn) ht
      have hh' := mul_le_mul_of_nonneg_left h₂ hs.le
      linarith [congrArg (fun c : ℝ => c * F ψ₀) hts, hh, hh']⟩
  have : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ A)))
  obtain ⟨ψ, hψ⟩ := hT.extremePoints_nonempty ⟨ψ₀, hψ₀, rfl⟩
  refine ⟨ψ, hext.extremePoints_subset_extremePoints hψ, ?_⟩
  change F φ ≤ F ψ
  rw [hψ.1.2]
  exact hmax hφ

def bkVectorFunctional
    {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) :
    WeakDual ℂ A :=
  StrongDual.toWeakDual ((innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ H v).comp
    ((π.toAlgHom.toLinearMap).mkContinuous 1 fun a => by
      change ‖π a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a)))

def bkStatePositive
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : WeakDual ℂ A) (hφ : φ ∈ bkStateSet A) : A →ₚ[ℂ] ℂ where
  __ := φ.toStrongDual.toLinearMap
  monotone' := hφ.2

@[simp] theorem bkVectorFunctional_apply
    {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A) :
    bkVectorFunctional π v a = ⟪v, π a v⟫_ℂ := rfl

def bkGNSVector
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) : f.GNS :=
  (f.toPreGNS (1 : A) : f.GNS)

theorem bkVectorFunctional_apply_star_mul_self
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A) :
    bkVectorFunctional π v (star a * a) = (‖π a v‖ ^ 2 : ℝ) := by
  rw [bkVectorFunctional_apply, map_mul, map_star]
  change ⟪v, (ContinuousLinearMap.adjoint (π a)) (π a v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow ‖π a v‖ 2).symm

theorem bkVectorFunctional_normalized
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (hv : v ≠ 0) :
    (‖v‖ ^ 2)⁻¹ • bkVectorFunctional π v ∈ bkStateSet A := by
  constructor
  · have hh : ‖v‖ ^ 2 ≠ 0 := by positivity
    change (↑((‖v‖ ^ 2)⁻¹) : ℂ) * bkVectorFunctional π v 1 = _
    rw [bkVectorFunctional_apply, map_one]
    change (↑((‖v‖ ^ 2)⁻¹) : ℂ) * ⟪v, v⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K]
    erw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hh, Complex.ofReal_one]
  · apply (monotone_iff_map_nonneg _).mpr
    intro a ha
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    change 0 ≤ ((‖v‖ ^ 2)⁻¹ : ℝ) • bkVectorFunctional π v (star b * b)
    rw [bkVectorFunctional_apply_star_mul_self]
    exact smul_nonneg (by positivity) (by positivity)

theorem bkGNSVector_apply
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.gnsStarAlgHom a (bkGNSVector f) = (f.toPreGNS a : f.GNS) := by
  change f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1 : f.GNS) = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  simp

theorem bkGNSVector_inner
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪bkGNSVector f, (f.toPreGNS a : f.GNS)⟫_ℂ = f a := by
  rw [bkGNSVector, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
  simp

theorem bk_pure_cyclic_rep_irreducible
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (hv : ‖v‖ = 1)
    (hcyc : DenseRange (fun a : A => π a v))
    (hφ : bkVectorFunctional π v ∈ (bkStateSet A).extremePoints ℝ)
    (W : Submodule ℂ H) (hW : IsClosed (W : Set H))
    (hinv : ∀ a x, x ∈ W → π a x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have : CompleteSpace W := hW.completeSpace_coe
  let p := W.starProjection v
  let q := v - p
  have hp : p ∈ W := W.starProjection_apply_mem _
  have hq : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
  have hsum : p + q = v := add_sub_cancel _ _
  have hinv' (a : A) (x : H) (hx : x ∈ Wᗮ) : π a x ∈ Wᗮ := by
    refine (Submodule.mem_orthogonal W _).mpr fun y hy => ?_
    have h := (Submodule.mem_orthogonal W _).mp hx _ (hinv (star a) y hy)
    rw [map_star] at h
    exact (ContinuousLinearMap.adjoint_inner_left (π a) x y).symm.trans h
  have hall (U : Submodule ℂ H) (hU : IsClosed (U : Set H))
      (h : ∀ a : A, π a v ∈ U) : U = ⊤ := by
    have hc := closure_minimal (range_subset_iff.mpr h) hU
    rw [hcyc.closure_range] at hc
    exact top_unique fun _ _ => hc (mem_univ _)
  by_cases hp0 : p = 0
  · have hv' : v ∈ Wᗮ := by simpa [q, hp0] using hq
    have ht := hall Wᗮ (Submodule.isClosed_orthogonal W) fun a => hinv' a _ hv'
    left
    exact le_antisymm (fun x hx => by
      have hh := (Submodule.mem_orthogonal W x).mp (ht ▸ Submodule.mem_top) x hx
      simpa using inner_self_eq_zero.mp hh) bot_le
  by_cases hq0 : q = 0
  · have hv' : v ∈ W := by
      rw [hq0, add_zero] at hsum
      rwa [← hsum]
    exact Or.inr (hall W hW fun a => hinv a _ hv')
  let t := ‖p‖ ^ 2
  let s := ‖q‖ ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hts : t + s = 1 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p q
      ((Submodule.mem_orthogonal W q).mp hq p hp)
    rw [hsum, hv, one_mul] at hh
    simpa [t, s, sq] using hh.symm
  let φp := t⁻¹ • bkVectorFunctional π p
  let φq := s⁻¹ • bkVectorFunctional π q
  have hseg : bkVectorFunctional π v ∈ openSegment ℝ φp φq := by
    refine ⟨t, s, ht, hs, hts, ?_⟩
    apply DFunLike.ext
    intro a
    change (t : ℂ) * ((↑(t⁻¹) : ℂ) * bkVectorFunctional π p a) +
      (s : ℂ) * ((↑(s⁻¹) : ℂ) * bkVectorFunctional π q a) = bkVectorFunctional π v a
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
      one_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one,
      one_mul]
    rw [bkVectorFunctional_apply, bkVectorFunctional_apply, bkVectorFunctional_apply, ← hsum,
      map_add, inner_add_left, inner_add_right, inner_add_right,
      (Submodule.mem_orthogonal W _).mp (hinv' a _ hq) p hp,
      (Submodule.mem_orthogonal' W _).mp hq _ (hinv a _ hp), add_zero, zero_add]
  have hpeq := hφ.2 (bkVectorFunctional_normalized π p hp0)
    (bkVectorFunctional_normalized π q hq0) hseg
  have hinner (a : A) : ⟪p, π a v⟫_ℂ = ⟪(t : ℂ) • v, π a v⟫_ℂ := by
    have hh := congrArg (fun φ : WeakDual ℂ A => φ a) hpeq
    change (↑(t⁻¹) : ℂ) * bkVectorFunctional π p a = bkVectorFunctional π v a at hh
    rw [bkVectorFunctional_apply, bkVectorFunctional_apply, Complex.ofReal_inv] at hh
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hh' : ⟪p, π a p⟫_ℂ = (t : ℂ) * ⟪v, π a v⟫_ℂ := by
      rw [← hh, ← mul_assoc, mul_inv_cancel₀ htc, one_mul]
    rw [inner_smul_left, Complex.conj_ofReal, ← hh']
    conv_lhs => rw [← hsum, map_add, inner_add_right,
      (Submodule.mem_orthogonal W _).mp (hinv' a _ hq) p hp, add_zero]
  have hpv : p = (t : ℂ) • v := by
    apply ext_inner_right ℂ
    intro x
    refine hcyc.induction_on x (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) hinner
  have hvW : v ∈ W := by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [hpv] at hp
    have hx := W.smul_mem ((t : ℂ)⁻¹) hp
    rwa [smul_smul, inv_mul_cancel₀ htc, one_smul] at hx
  have hqW : q ∈ W := W.sub_mem hvW hp
  exact False.elim (hq0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal W q).mp hq q hqW)))

theorem bkGNS_of_extremeState
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : WeakDual ℂ A) (hφ : φ ∈ (bkStateSet A).extremePoints ℝ) :
    let f := bkStatePositive φ hφ.1
    let π := f.gnsStarAlgHom
    let v := bkGNSVector f
    ‖v‖ = 1 ∧ bkVectorFunctional π v = φ ∧
      ∀ W : Submodule ℂ f.GNS, IsClosed (W : Set f.GNS) →
        (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  dsimp only
  set f := bkStatePositive φ hφ.1
  have heq : bkVectorFunctional f.gnsStarAlgHom (bkGNSVector f) = φ := by
    apply DFunLike.ext
    intro a
    rw [bkVectorFunctional_apply, bkGNSVector_apply, bkGNSVector_inner]
    rfl
  have hv : ‖bkGNSVector f‖ = 1 := by
    have hh := bkGNSVector_inner f 1
    change ⟪bkGNSVector f, bkGNSVector f⟫_ℂ = φ 1 at hh
    rw [hφ.1.1] at hh
    have hn := congrArg Complex.re hh
    erw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hn.trans (one_pow 2).symm)
  refine ⟨hv, heq, bk_pure_cyclic_rep_irreducible _ _ hv ?_ (heq ▸ hφ)⟩
  intro x
  have he : Set.range (fun a : A => f.gnsStarAlgHom a (bkGNSVector f)) =
      Set.range ((↑) : f.PreGNS → f.GNS) := by
    simp_rw [bkGNSVector_apply]
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f.toPreGNS a, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨f.ofPreGNS z, by simp⟩
  rw [he]
  exact UniformSpace.Completion.denseRange_coe x

private theorem bk_extreme_state_above
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) {r : ℝ} (hr : 0 ≤ r) (ha : r < ‖π a‖) :
    ∃ φ ∈ (bkStateSet A).extremePoints ℝ, r ^ 2 < (φ (star a * a)).re := by
  obtain ⟨v, hv⟩ : ∃ v, r * ‖v‖ < ‖π a v‖ := by
    by_contra! h
    exact ha.not_ge (ContinuousLinearMap.opNorm_le_bound _ hr h)
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simp at hv
  let ψ := (‖v‖ ^ 2)⁻¹ • bkVectorFunctional π v
  have hψ : ψ ∈ bkStateSet A := bkVectorFunctional_normalized π v hv₀
  obtain ⟨φ, hφ, hcmp⟩ := bkStateSet_exists_extreme_ge (star a * a) hψ
  refine ⟨φ, hφ, ?_⟩
  change ((↑((‖v‖ ^ 2)⁻¹) : ℂ) * bkVectorFunctional π v (star a * a)).re ≤ _ at hcmp
  rw [bkVectorFunctional_apply_star_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re] at hcmp
  have hvp : 0 < ‖v‖ ^ 2 := by positivity
  have hs : (r * ‖v‖) ^ 2 < ‖π a v‖ ^ 2 := by
    have hh : 0 ≤ r * ‖v‖ := mul_nonneg hr (norm_nonneg _)
    exact (sq_lt_sq₀ hh (norm_nonneg _)).mpr hv
  rw [mul_pow] at hs
  have h₁ : r ^ 2 < (‖v‖ ^ 2)⁻¹ * ‖π a v‖ ^ 2 := by
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ hvp).mpr hs
  exact h₁.trans_le hcmp

theorem bk_pureGNS_preserves_norm_below
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) {r : ℝ} (hr : 0 ≤ r) (ha : r < ‖π a‖) :
    ∃ (φ : WeakDual ℂ A) (hφ : φ ∈ (bkStateSet A).extremePoints ℝ),
      r < ‖(bkStatePositive φ hφ.1).gnsStarAlgHom a‖ := by
  obtain ⟨φ, hφ, hcmp⟩ := bk_extreme_state_above π a hr ha
  let f := bkStatePositive φ hφ.1
  let w := bkGNSVector f
  obtain ⟨hw, hφeq, _⟩ := bkGNS_of_extremeState φ hφ
  change ‖w‖ = 1 at hw
  change bkVectorFunctional f.gnsStarAlgHom w = φ at hφeq
  refine ⟨φ, hφ, ?_⟩
  change r < ‖f.gnsStarAlgHom a‖
  rw [← hφeq, bkVectorFunctional_apply_star_mul_self, Complex.ofReal_re] at hcmp
  have h₂ : ‖f.gnsStarAlgHom a w‖ ≤ ‖f.gnsStarAlgHom a‖ := by
    simpa only [hw, mul_one] using (ContinuousLinearMap.le_opNorm (f.gnsStarAlgHom a) w)
  exact ((sq_lt_sq₀ hr (norm_nonneg _)).mp hcmp).trans_le h₂

end Kontorovich.ApollonianLocalGlobal
