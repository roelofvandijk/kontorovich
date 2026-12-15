module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-cover normalization for the ground matrix coefficient in BK
Lemmas 5.1 and 5.3. The trace is the sum over the sheets of the cover.
The Hilbert-space statements apply to quotient measures for which the
sheet sum is adjoint to pullback. -/

public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace

/-- Inversion indexes the right cosets by the left quotient. Summing the
periodized centered bump over the sheets gives the base periodization
for every center `c` in the discrete group. For evaluation at a point
`g` in the ambient group, specialize `f γ = ψ (γ * g)`. -/
private theorem centered_periodization_trace {G : Type*} [Group G]
    (H : Subgroup G) (c : G) (f : G → ℂ) (hf : Summable f) :
    (∑' i : G ⧸ H, ∑' h : H, f (c * (h : G) * (Quotient.out i)⁻¹)) = ∑' g, f g := by
  let toG (p : (G ⧸ H) × H) : G := Quotient.out p.1 * (p.2 : G)
  have hmk (i : G ⧸ H) (h : H) :
      QuotientGroup.mk (toG (i, h)) = i := by
    change QuotientGroup.mk (Quotient.out i * (h : G)) = i
    rw [QuotientGroup.mk_mul_of_mem _ h.property]
    exact Quotient.out_eq i
  have hbij : Function.Bijective toG := by
    constructor
    · rintro ⟨i, h⟩ ⟨j, k⟩ he
      have hij := congrArg (QuotientGroup.mk (s := H)) he
      rw [hmk, hmk] at hij
      subst j
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro g
      let i : G ⧸ H := QuotientGroup.mk g
      have hm : (Quotient.out i)⁻¹ * g ∈ H :=
        QuotientGroup.eq.mp (Quotient.out_eq i)
      exact ⟨(i, ⟨(Quotient.out i)⁻¹ * g, hm⟩), by simp [toG]⟩
  let e : (G ⧸ H) × H ≃ G :=
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv H)).trans
      (Equiv.ofBijective toG hbij)).trans ((Equiv.inv G).trans (Equiv.mulLeft c))
  have he (i : G ⧸ H) (h : H) : e (i, h) = c * (h : G) * (Quotient.out i)⁻¹ := by
    change c * (Quotient.out i * ((h⁻¹ : H) : G))⁻¹ = _
    simp [mul_assoc]
  have hs : Summable (fun x => f (e x)) := hf.comp_injective e.injective
  rw [← e.tsum_eq f, hs.tsum_prod]
  simp only [he]

section Hilbert

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Counting the sheets in trace-after-pullback gives the scaling of the
inner product. The quotient measures have mass `d` over the same base
set under the cover of degree `d`. -/
private theorem cover_inner_pullback (J : V →ₗ[ℂ] W) (Tr : W →ₗ[ℂ] V) (d : ℝ)
    (htrace : ∀ v, Tr (J v) = (d : ℂ) • v)
    (hadj : ∀ v w, ⟪J v, w⟫_ℂ = ⟪v, Tr w⟫_ℂ) (u v : V) :
    ⟪J u, J v⟫_ℂ = d • ⟪u, v⟫_ℂ := by
  rw [hadj, htrace]; erw [inner_smul_real_right]

/-- Characterize the orthogonal projections by their range and the
orthogonality of their residual. The projection of a cover vector to
the pulled-back base ground space is the pullback of the projection of
its trace, scaled by the reciprocal degree. -/
private theorem cover_ground_projection (J : V →ₗ[ℂ] W) (Tr : W →ₗ[ℂ] V)
    (d : ℝ) (hd : 0 < d)
    (htrace : ∀ v, Tr (J v) = (d : ℂ) • v)
    (hadj : ∀ v w, ⟪J v, w⟫_ℂ = ⟪v, Tr w⟫_ℂ)
    (S : Submodule ℂ V) (x q : W) (p : V) (hp : p ∈ S) (hq : q ∈ S.map J)
    (hpTest : ∀ v ∈ S, ⟪v, p⟫_ℂ = ⟪v, Tr x⟫_ℂ)
    (hqTest : ∀ v ∈ S, ⟪J v, q⟫_ℂ = ⟪J v, x⟫_ℂ) :
    q = J ((↑d⁻¹ : ℂ) • p) := by
  let a : ℂ := ↑d⁻¹
  have ha : (d : ℂ) * a = 1 := by
    simpa [a] using congrArg (fun r : ℝ => (r : ℂ)) (mul_inv_cancel₀ hd.ne')
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hq
  have ht (w : V) (hw : w ∈ S) : ⟪J w, J z⟫_ℂ = ⟪J w, J (a • p)⟫_ℂ := by
    rw [hqTest w hw, hadj w x, hadj w (J (a • p)), htrace,
      smul_smul, ha, one_smul, hpTest w hw]
  let k := z - a • p
  have hk : k ∈ S := S.sub_mem hz (S.smul_mem a hp)
  have hz0 : ⟪J k, J k⟫_ℂ = 0 := by
    change ⟪J k, J (z - a • p)⟫_ℂ = 0
    simp only [map_sub, inner_sub_right, ht k hk, sub_self]
  simpa only [k, map_sub, sub_eq_zero] using inner_self_eq_zero.mp hz0

/-- The two projected vectors each have a reciprocal index, while the
inner product upstairs has a factor of the index. The net reciprocal
index is the one used by `smoothing_cover_compare`. -/
private theorem cover_projected_coefficient (J : V →ₗ[ℂ] W) (Tr : W →ₗ[ℂ] V)
    (d : ℝ) (hd : 0 < d)
    (htrace : ∀ v, Tr (J v) = (d : ℂ) • v)
    (hadj : ∀ v w, ⟪J v, w⟫_ℂ = ⟪v, Tr w⟫_ℂ)
    (U : V →ₗ[ℂ] V) (Uq : W →ₗ[ℂ] W) (hU : ∀ v, Uq (J v) = J (U v))
    (p₁ p₂ : V) (q₁ q₂ : W)
    (hq₁ : q₁ = J ((↑d⁻¹ : ℂ) • p₁)) (hq₂ : q₂ = J ((↑d⁻¹ : ℂ) • p₂)) :
    ⟪Uq q₁, q₂⟫_ℂ = d⁻¹ • ⟪U p₁, p₂⟫_ℂ := by
  rw [hq₁, hq₂, hU, map_smul, cover_inner_pullback J Tr d htrace hadj]
  erw [inner_smul_real_left, inner_smul_real_right]
  change d • (d⁻¹ • (d⁻¹ • ⟪U p₁, p₂⟫_ℂ)) = _
  rw [smul_smul d d⁻¹, mul_inv_cancel₀ hd.ne', one_smul]

end Hilbert

open MeasureTheory

/-- Integrate the ground identity against the counting test. Bounds for
the two unprojected remainders produce the sum of errors in the `mix`
hypothesis of `smoothing_coset_power`. -/
theorem cover_integrated_mixing {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (d : ℝ) (f fullq full₁ groundq ground₁ : G → ℂ) (Mq M₁ : G → ℝ)
    (hcoeff : ∀ g, groundq g = d⁻¹ • ground₁ g)
    (hfullq : Integrable (fun g => f g * fullq g) μ)
    (hfull₁ : Integrable (fun g => f g * full₁ g) μ)
    (hground : Integrable (fun g => f g * ground₁ g) μ)
    (hMq : Integrable Mq μ) (hM₁ : Integrable M₁ μ)
    (hmixq : ∀ᵐ g ∂μ, ‖f g * (fullq g - groundq g)‖ ≤ Mq g)
    (hmix₁ : ∀ᵐ g ∂μ, ‖f g * (full₁ g - ground₁ g)‖ ≤ M₁ g) :
    let Hq := ∫ g, f g * fullq g ∂μ
    let H₁ := ∫ g, f g * full₁ g ∂μ
    let B := ∫ g, f g * ground₁ g ∂μ
    ‖Hq - d⁻¹ • B‖ + ‖H₁ - B‖ ≤ (∫ g, Mq g ∂μ) + (∫ g, M₁ g ∂μ) := by
  dsimp only
  have hp : (fun g => f g * groundq g) = d⁻¹ • (fun g => f g * ground₁ g) := by
    funext g
    rw [Pi.smul_apply, hcoeff, Algebra.mul_smul_comm]
  have hgroundq : Integrable (fun g => f g * groundq g) μ := by
    rw [hp]
    exact hground.smul d⁻¹
  have he : (∫ g, f g * groundq g ∂μ) = d⁻¹ • (∫ g, f g * ground₁ g ∂μ) :=
    (congrArg (integral μ) hp).trans
      (integral_smul (μ := μ) d⁻¹ (fun g : G => f g * ground₁ g))
  rw [← he, ← integral_sub hfullq hgroundq, ← integral_sub hfull₁ hground]
  apply add_le_add
  · exact norm_integral_le_of_norm_le hMq (by simpa only [mul_sub] using hmixq)
  · exact norm_integral_le_of_norm_le hM₁ (by simpa only [mul_sub] using hmix₁)

end Kontorovich.ApollonianLocalGlobal
