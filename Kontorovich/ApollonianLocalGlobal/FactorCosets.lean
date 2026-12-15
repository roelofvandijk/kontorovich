module
public import Kontorovich.ApollonianLocalGlobal.SpinList

/-! BK (5.1)–(5.16). One sided annular estimates suffice for both
the vector and the row, by transporting the stabilizer. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical

theorem spin_move_stabilizer (q : ℕ) (H : Subgroup bkAppendixGroup)
    (hk : (spinProject q).ker ≤ H) (hm : spinMinus ∈ H) (a : bkAppendixGroup) :
    ∃ S : Subgroup bkAppendixGroup, (spinProject q).ker ≤ S ∧ spinMinus ∈ S ∧
      S.index = H.index ∧ ∀ g : bkAppendixGroup, a⁻¹*g ∈ S ↔ g*a⁻¹ ∈ H := by
  let c : bkAppendixGroup →* bkAppendixGroup := (MulAut.conj a).toMonoidHom
  refine ⟨H.comap c,?_,?_,H.index_comap_of_surjective (MulAut.conj a).surjective,?_⟩
  · intro b hb
    apply Subgroup.mem_comap.mpr
    apply hk
    change spinProject q b = 1 at hb
    change spinProject q (a*b*a⁻¹) = 1
    simp [hb]
  · have he : c spinMinus = spinMinus := by
      apply Subtype.ext
      change a.val*(-1)*a.val⁻¹ = (-1 : BKGaussianSL2)
      simp
    exact Subgroup.mem_comap.mpr (he.symm ▸ hm)
  · intro g
    change a*(a⁻¹*g)*a⁻¹ ∈ H ↔ _
    rw [mul_inv_cancel_left]

private theorem spin_vector_section (q : ℕ) [NeZero q] (v : Quad)
    (x : Fin 4 → ZMod q) (hx : x ∈ evenRingOrbit (reduceQuad q v)) :
    ∃ (H : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ H ∧ spinMinus ∈ H ∧
      H.index = (evenRingOrbit (reduceQuad q v)).card ∧
      ∀ g : bkAppendixGroup, a⁻¹*g ∈ H ↔ spinVector q v (spinProject q g) = x := by
  obtain ⟨H,hk,hi,he⟩ := spinVector_cosets q v
  rw [← spinVector_image] at hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  have hm : spinMinus ∈ H := by
    have hu := he 1 spinMinus
    rw [inv_one,one_mul] at hu
    apply hu.mpr
    apply congrArg (reduceQuad q)
    apply spinForm_injective
    rw [← (spinWord_spec _).2,← (spinWord_spec _).2]
    exact spinAct_neg 1 _
  refine ⟨H,spinRep q b,hk,hm,hi,?_⟩
  intro g
  rw [he, spinVector_project]
  rfl

/-- BK Lemma 5.1, (5.2)–(5.3), for the annulus used in Lemma 5.2.
Let N count the lifts in Y ≤ ‖g‖² < 2Y once modulo sign, and N(aS)
those in the left coset aS. With d = [Γ : S], the proof first obtains
|N(aS) − N/d| ≤ e, where e may be taken to be a constant times Y^(δ−ε/11).
The row and vector counts use the upper half of this discrepancy bound.
The constant is uniform in q, S and a. The comparison at level 4q comes
from the sharp annulus estimate in shell_family_of_regular_counts. -/
theorem spin_annulus_counts {φ : BKH3Coordinates → ℝ} (Θ C : ℝ) (hC : 0 < C)
    (decay : ∀ (k : ℕ) [NeZero k] (P : ProjectedBumps k φ) (L η : ℝ), 0 < η →
      P.size ≤ L*η^(-(5:ℝ)) → ∀ g,
      ‖P.coefficient g‖ ≤ (C*L*L)*η^(-(10:ℝ))*bkMixingDecay Θ g)
    (Y : ℝ) (L : SpinList Y) (r δ ε CS M D e : ℝ)
    (hy : 1 ≤ Y) (hr : 0 < r) (he : 0 ≤ ε)
    (hs : 0 ≤ CS) (hm : 0 ≤ M) (hl : 0 ≤ D)
    (herr : (CS + 2*C*D^2*M)*(r+1+r^(-(10:ℝ))) * Y^(δ-ε/11) ≤ e)
    (data : ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ r →
      ∃ (P : ProjectedBumps (4*q) φ) (Q : ProjectedBumps 1 φ) (μ : Measure BKSpinGroup)
        (ground : BKSpinGroup → ℂ),
        let f := fun g => (spinAnnulus Y g : ℂ)
        let F g := f g * ((S.index:ℝ)⁻¹ • ground g + P.coefficient g)
        let F₁ g := f g * (ground g + Q.coefficient g)
        let B := L.indices.filter fun i => a⁻¹ * L.lift i ∈ S
        Measure.IsHaarMeasure μ ∧ P.size ≤ D*ξ^(-(5:ℝ)) ∧ Q.size ≤ D*ξ^(-(5:ℝ)) ∧
        Integrable (fun g => spinAnnulus Y g * bkMixingDecay Θ g) μ ∧
        (∫ g, spinAnnulus Y g * bkMixingDecay Θ g ∂μ) ≤ M * Y^(δ-ε) ∧
        Integrable (fun g => f g * ground g) μ ∧ Integrable F μ ∧ Integrable F₁ μ ∧
        ‖(B.card:ℂ) - ∫ g, F g ∂μ‖ + ‖(L.indices.card:ℂ) - ∫ g, F₁ g ∂μ‖ ≤
          CS*(ξ*Y^δ + Y^(δ-ε))) :
    ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      |((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) -
        (L.indices.card:ℝ)/S.index| ≤ e := by
  intro q hq S a hk hn hi
  let B := L.indices.filter fun i => a⁻¹ * L.lift i ∈ S
  have hd : 1 ≤ (S.index:ℝ) := by exact_mod_cast hi
  have h := projected_coset_smoothing Θ C hC decay (4*q) B.card L.indices.card S.index
    Y 1 r δ ε CS M D hd hy le_rfl hr he hs hm hl
  have h' : ‖(B.card:ℂ) - (S.index:ℝ)⁻¹ • (L.indices.card:ℂ)‖ ≤ e := by
    refine le_trans (h ?_) (by simpa using herr)
    intro ξ hξ hξ'
    obtain ⟨P,Q,μ,ground,_,hp,hq',hw,hvol,hg,hf,hf₁,hsharp⟩ :=
      data q S a hk hn hi ξ hξ hξ'
    refine ⟨P,Q,μ,fun g => (spinAnnulus Y g : ℂ),ground,spinAnnulus Y,hp,hq',?_,
      hw,hvol,hg,hf,hf₁,?_⟩
    · exact Filter.Eventually.of_forall fun g => by simp [spinAnnulus,abs_ite]
    · simpa only [mul_one] using hsharp
  have hr' : ‖((B.card : ℝ) - (L.indices.card : ℝ) / S.index : ℝ)‖ ≤ e := by
    rw [← Complex.norm_real]
    simpa [Complex.real_smul, div_eq_mul_inv, mul_comm] using h'
  exact (Real.norm_eq_abs _ ▸ hr' : |(B.card:ℝ) - (L.indices.card:ℝ)/S.index| ≤ e)

theorem SpinList.vector_bound {Y : ℝ} (L : SpinList Y) (A e : ℝ)
    (ha : (L.indices.card:ℝ) ≤ A)
    (count : ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      ((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) ≤
        (L.indices.card:ℝ)/S.index + e)
    (q : ℕ) [NeZero q] (v : Quad) (x : Fin 4 → ZMod q)
    (hx : x ∈ evenRingOrbit (reduceQuad q v)) :
    ((L.indices.filter fun i => spinVector q v (spinProject q (L.lift i)) = x).card:ℝ) ≤
      A/(evenRingOrbit (reduceQuad q v)).card + e := by
  obtain ⟨H,a,hk,hm,hi,he⟩ := spin_vector_section q v x hx
  have hp : 1 ≤ H.index := hi.symm ▸ Finset.card_pos.mpr ⟨x,hx⟩
  have h := count q H a hk hm hp
  simp only [he,hi] at h
  exact h.trans (add_le_add_left (div_le_div_of_nonneg_right ha (by positivity)) _)

end Kontorovich.ApollonianLocalGlobal
