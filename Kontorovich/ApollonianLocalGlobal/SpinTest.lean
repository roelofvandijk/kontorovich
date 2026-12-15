module
public import Kontorovich.ApollonianLocalGlobal.ProjectedBumps
public import Kontorovich.ApollonianLocalGlobal.InnerCells

/-! BK (5.22). The phase is evaluated after the first factor, while
the radial restriction is on the second factor alone. The real offset
is the representative of the tent argument nearest to zero. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory CircleMethod AddCircle
open scoped Classical

def spinAnnulus (Y : ℝ) (g : BKSpinGroup) : ℝ :=
  if Y ≤ bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < 2*Y then 1 else 0

def spinTest (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) (g : BKSpinGroup) : ℂ :=
  let m := bkAppendixSpinEmbedding a.val * g
  if T/100 < spinQuad s.bend m (σ 0) then
    (spinAnnulus Y g : ℂ) * stdExp (-(spinCellValue s σ p m * β))
  else 0

private theorem spin_offset (t : AddCircle (1:ℝ)) :
    ∃ β : ℝ, (β : AddCircle (1:ℝ)) = t ∧ |β| = ‖t‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
  change ∃ β : ℝ, (β : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) ∧ |β| = ‖(x : AddCircle (1:ℝ))‖
  refine ⟨x - round x • (1:ℝ),?_,?_⟩
  · rw [AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]
  · simp [AddCircle.norm_eq,zsmul_eq_mul]

theorem spinTest_le (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) (g : BKSpinGroup) :
    ‖spinTest s σ T Y p β a g‖ ≤ spinAnnulus Y g := by
  unfold spinTest
  dsimp only
  split
  · rw [norm_mul]
    simp [stdExp_def,Complex.norm_exp,Complex.mul_re,Complex.mul_im,spinAnnulus, abs_ite]
  · unfold spinAnnulus
    split <;> simp

private theorem spinTest_word (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a b : bkAppendixGroup)
    (hb : spinAnnulus Y (bkAppendixSpinEmbedding b.val) = 1) :
    spinTest s σ T Y p β a (bkAppendixSpinEmbedding b.val) =
      spinSharp s σ T p (β : AddCircle (1:ℝ)) a b := by
  obtain ⟨ha,hv⟩ := spin_cell_value s σ p a b _ (Or.inl rfl)
  unfold spinTest spinSharp
  dsimp only at ha hv ⊢
  rw [ha,hv,hb,Complex.ofReal_one,one_mul]
  simp only [frame,Function.comp_apply]
  split
  · rw [fourier_coe_apply,stdExp_def]
    congr 1
    push_cast
    ring
    field_simp; (bound)
  · ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); simp [*])

theorem spin_smoothed_bound {φ : BKH3Coordinates → ℝ} (Θ C : ℝ) (hC : 0 < C)
    (decay : ∀ (k : ℕ) [NeZero k] (P : ProjectedBumps k φ) (L η : ℝ), 0 < η →
      P.size ≤ L*η^(-(5:ℝ)) → ∀ g,
      ‖P.coefficient g‖ ≤ (C*L*L)*η^(-(10:ℝ))*bkMixingDecay Θ g)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ) (p : ℕ × ℕ)
    (a : bkAppendixGroup) (t : AddCircle (1:ℝ)) (width : ℝ) (ht : ‖t‖ ≤ width)
    (J : Finset ℕ) (H : ℕ → bkAppendixGroup) (S : Subgroup bkAppendixGroup)
    (b : bkAppendixGroup) (q : ℕ) [NeZero q] (Y K r δ ε CS M L : ℝ)
    (hd : 1 ≤ (S.index:ℝ)) (hy : 1 ≤ Y) (hk : 1 ≤ K) (hr : 0 < r) (he : 0 ≤ ε)
    (hs : 0 ≤ CS) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hJ : ∀ z ∈ J, spinAnnulus Y (bkAppendixSpinEmbedding (H z).val) = 1)
    (data : ∀ β : ℝ, |β| ≤ width → ∀ η : ℝ, 0 < η → η ≤ r →
      ∃ (P : ProjectedBumps q φ) (Q : ProjectedBumps 1 φ) (μ : Measure BKSpinGroup)
        (ground : BKSpinGroup → ℂ),
        let f := spinTest s σ T Y p β a
        let z i := f (bkAppendixSpinEmbedding (H i).val)
        let d := (S.index:ℝ)
        let F g := f g * (d⁻¹ • ground g + P.coefficient g)
        let F₁ g := f g * (ground g + Q.coefficient g)
        Measure.IsHaarMeasure μ ∧ P.size ≤ L*η^(-(5:ℝ)) ∧ Q.size ≤ L*η^(-(5:ℝ)) ∧
        Integrable (fun g => spinAnnulus Y g * bkMixingDecay Θ g) μ ∧
        (∫ g, spinAnnulus Y g * bkMixingDecay Θ g ∂μ) ≤ M * Y^(δ-ε) ∧
        Integrable (fun g => f g * ground g) μ ∧ Integrable F μ ∧ Integrable F₁ μ ∧
        ‖(∑ i ∈ J, if b⁻¹*H i ∈ S then z i else 0) - ∫ g, F g ∂μ‖ +
          ‖(∑ i ∈ J, z i) - ∫ g, F₁ g ∂μ‖ ≤ CS*(η*K*Y^δ + Y^(δ-ε))) :
    let f i := spinSharp s σ T p t a (H i)
    ‖(∑ i ∈ J, if b⁻¹*H i ∈ S then f i else 0) - (S.index:ℝ)⁻¹ • (∑ i ∈ J, f i)‖ ≤
      (CS + 2*C*L^2*M)*(r+1+r^(-(10:ℝ))) * (Y^(δ-ε/11)*K^((10:ℝ)/11)) := by
  obtain ⟨β,rfl,heq⟩ := spin_offset t
  intro f
  refine projected_coset_smoothing Θ C hC decay q _ _ S.index Y K r δ ε CS M L
    hd hy hk hr he hs hm hl ?_
  intro η hη hη'
  obtain ⟨P,Q,μ,ground,_,hp,hq,hw,hvol,hg,hf,hf₁,hsharp⟩ := data β (heq.trans_le ht) η hη hη'
  refine ⟨P,Q,μ,spinTest s σ T Y p β a,ground,spinAnnulus Y,hp,hq,
    Filter.Eventually.of_forall (spinTest_le s σ T Y p β a),hw,hvol,hg,hf,hf₁,?_⟩
  let z i := spinTest s σ T Y p β a (bkAppendixSpinEmbedding (H i).val)
  have he' (i) (hi : i ∈ J) : f i = z i := (spinTest_word s σ T Y p β a (H i) (hJ i hi)).symm
  have he₁ : (∑ i ∈ J, if b⁻¹*H i ∈ S then f i else 0) =
      ∑ i ∈ J, if b⁻¹*H i ∈ S then z i else 0 :=
    Finset.sum_congr rfl fun i hi => by rw [he' i hi]
  rw [he₁,Finset.sum_congr rfl he']
  exact hsharp

end Kontorovich.ApollonianLocalGlobal
