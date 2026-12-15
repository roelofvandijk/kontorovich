module
public import Kontorovich.ApollonianLocalGlobal.SpinCoset
public import Kontorovich.ApollonianLocalGlobal.RealWindow

/-! BK (5.23)–(5.24). A cell carries the first index and a radial
interval in the second spin group. Count the central signs explicitly
when converting a packing of cells into an inner-window lower bound. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical
variable {ι κ τ : Type*}

structure InnerCell (ι : Type*) where
  first : ι
  left : BisectorSphere
  right : BisectorSphere
  r : ℝ
  u : ℝ
  lo : ℝ
  hi : ℝ

/-- Cells retain both directions and the whole twist fibre. -/
abbrev InnerCell.arc (_ : InnerCell ι) := bisectorFullArc

def InnerCell.region (C : InnerCell ι) (A : BisectorCartan) :=
  bisectorShell (bkAppendixH3Subgroup 1) A (bisectorCap C.left C.r)
    (bisectorCap C.right C.u) C.arc C.lo C.hi

def InnerCell.main (C : InnerCell ι) (ν : Measure BisectorSphere) (δ : ℝ) :=
  (ν (bisectorCap C.left C.r)).toReal * (ν (bisectorCap C.right C.u)).toReal *
    C.arc.length * (C.hi^δ - C.lo^δ)

def InnerCell.error (C : InnerCell ι) (θ : ℝ) := C.hi^θ + C.lo^θ

theorem InnerCell.finite (C : InnerCell ι) (A : BisectorCartan) :
    (C.region A).Finite := by
  exact (spin_height_finite 1 C.hi).subset fun g hg =>
    ⟨hg.1.1,hg.1.2.2.2.2.2⟩

def InnerCell.points (C : InnerCell ι) (A : BisectorCartan) :=
  ({C.first} : Finset ι) ×ˢ (C.finite A).toFinset

private theorem InnerCell.points_card (C : InnerCell ι) (A : BisectorCartan) :
    (C.points A).card = (C.region A).ncard := by rw [InnerCell.points,card_product,card_singleton,one_mul,Set.ncard_eq_toFinset_card _ (C.finite A)]

private theorem spin_inner_packing (A : BisectorCartan) (S : Finset τ) (C : τ → InnerCell ι)
    (I : Finset ι) (J : Finset κ) (G : ι → bkAppendixGroup) (H : κ → bkAppendixGroup)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T R : ℝ) (p : ℕ × ℕ) (n : ℕ)
    (hd : (S : Set τ).PairwiseDisjoint (fun i => (C i).points A))
    (hc : ∀ i ∈ S, ∀ g ∈ (C i).region A,
      ∃ k ∈ J, (C i).first ∈ I ∧
        (g = bkAppendixSpinEmbedding (H k).val ∨ g = -bkAppendixSpinEmbedding (H k).val) ∧
        T/100 < (orbit s.bend (spinWord (H k) ++ spinWord (G (C i).first)) (σ 0):ℝ) ∧
        |(((spinShell I J G H).wordValue s σ p ((C i).first,k) - (n:ℤ):ℤ):ℝ)| < R) :
    (∑ i ∈ S, ((C i).region A).ncard) ≤
      (spinShell I J G H).innerCount s σ T R p n * 2 := by
  let P := spinShell I J G H
  let U := (P.indices s (σ 0) T).filter fun z =>
    |((P.wordValue s σ p z - (n:ℤ):ℤ):ℝ)| < R
  let f (z : (ι × κ) × Bool) : ι × BisectorSL2 :=
    (z.1.1, if z.2 then bkAppendixSpinEmbedding (H z.1.2).val else -bkAppendixSpinEmbedding (H z.1.2).val)
  have sub : S.biUnion (fun i => (C i).points A) ⊆ (U ×ˢ (univ : Finset Bool)).image f := by
    rintro ⟨j,g⟩ h
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp h
    obtain ⟨rfl,hg'⟩ : j = (C i).first ∧ g ∈ (C i).region A := by
      (have h_simpa_ := (hg); (simp [InnerCell.points] at h_simpa_ ⊢; (expose_names; exact (and_symm_left (C i).first j (g ∈ (C i).region A)).mp (id (And.symm h_simpa_)))))
    obtain ⟨k,hk,hj,he,hb,hr⟩ := hc i hi g hg'
    have hm : ((C i).first,k) ∈ U :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,hb⟩,hr⟩
    rcases he with rfl | rfl
    · exact mem_image.mpr ⟨(_,true),mem_product.mpr ⟨hm,mem_univ _⟩,rfl⟩
    · exact mem_image.mpr ⟨(_,false),mem_product.mpr ⟨hm,mem_univ _⟩,rfl⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_biUnion hd,card_product,card_univ,Fintype.card_bool] at hh
  simp only [InnerCell.points_card] at hh
  exact hh

def spinQuad (v : Quad) (g : BisectorSL2) : Fin 4 → ℝ :=
  let X := bisectorHyperbolicAction g (GaussianInt.toComplex.mapMatrix (spinForm v))
  let d := (X 0 1).im / 2
  let c := (X 1 1).re - d
  let b := (X 0 0).re / 4 - d
  ![b+c+d-(X 0 1).re,b,c,d]

private theorem spinQuad_embed (v : Quad) (g : bkAppendixGroup) :
    spinQuad v (bkAppendixSpinEmbedding g.val) = fun i => (orbit v (spinWord g) i:ℝ) := by
  have he : GaussianInt.toComplex.mapMatrix (Matrix.conjTranspose g.val.val) =
      Matrix.conjTranspose (bkAppendixSpinEmbedding g.val).val := by
    apply Matrix.ext
    intro i j
    change GaussianInt.toComplex (star (g.val j i)) = star (GaussianInt.toComplex (g.val j i))
    rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
    simp
    rfl
  have hh : bisectorHyperbolicAction (bkAppendixSpinEmbedding g.val)
      (GaussianInt.toComplex.mapMatrix (spinForm v)) =
      GaussianInt.toComplex.mapMatrix (spinForm (orbit v (spinWord g))) := by
    rw [← (spinWord_spec g).2,spinAct,map_mul,map_mul,he]
    rfl
  unfold spinQuad
  rw [hh]
  generalize orbit v (spinWord g) = x
  funext i
  fin_cases i <;> norm_num [spinForm,RingHom.mapMatrix_apply,GaussianInt.toComplex_def₂]

theorem spinQuad_neg (v : Quad) (g : BisectorSL2) : spinQuad v (-g) = spinQuad v g := by
  simp [spinQuad,bisectorHyperbolicAction]

def spinCellValue (s : Seed) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ)
    (g : BisectorSL2) := linearValue (2*(p.1:ℝ)) p.2 (spinQuad s.bend g ∘ σ)

theorem spin_cell_value (s : Seed) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ)
    (a b : bkAppendixGroup) (g : BisectorSL2)
    (he : g = bkAppendixSpinEmbedding b.val ∨ g = -bkAppendixSpinEmbedding b.val) :
    let w := spinWord b ++ spinWord a
    let m := bkAppendixSpinEmbedding a.val * g
    spinQuad s.bend m (σ 0) = (orbit s.bend w (σ 0):ℝ) ∧
      spinCellValue s σ p m = (shifted (frame s w σ) p.1 p.2 : ℝ) := by
  intro w m
  have hm : spinQuad s.bend m = fun i => (orbit s.bend w i:ℝ) := by
    have hh := spinQuad_embed s.bend (a*b)
    rw [Subgroup.coe_mul,map_mul,spinWord_mul] at hh
    unfold m
    rcases he with rfl | rfl
    · exact hh
    rw [mul_neg,spinQuad_neg]
    exact hh
  rw [spinCellValue,hm]
  exact ⟨rfl,linearValue_intCast (frame s w σ) p.1 p.2⟩

theorem spin_inner_window (A : BisectorCartan)
    (δ D α : ℝ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (cap : CapRate A δ D α ν) :
    ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧ θ = cap.θ ∧
    ∀ (I : Finset ι) (J : Finset κ) (G : ι → bkAppendixGroup) (H : κ → bkAppendixGroup)
      (s : Seed) (σ : Equiv.Perm (Fin 4)) (T R : ℝ) (p : ℕ × ℕ) (n : ℕ)
      (S : Finset τ) (C : τ → InnerCell ι),
      (S : Set τ).PairwiseDisjoint (fun i => (C i).points A) →
      (∀ i ∈ S, let X := C i
        X.first ∈ I ∧ 0 ≤ X.r ∧ X.r ≤ 2 ∧ 0 ≤ X.u ∧ X.u ≤ 2 ∧
        bisectorCapBoundaryBound ν D α X.left X.r ∧
        bisectorCapBoundaryBound ν D α X.right X.u ∧ T₀ ≤ X.lo ∧ X.lo ≤ X.hi) →
      (∀ i ∈ S, ∀ g ∈ (C i).region A,
        ∃ k ∈ J, g = bkAppendixSpinEmbedding (H k).val ∨ g = -bkAppendixSpinEmbedding (H k).val) →
      (∀ i ∈ S, ∀ g ∈ (C i).region A,
        let m := bkAppendixSpinEmbedding (G (C i).first).val * g
        T/100 < spinQuad s.bend m (σ 0) ∧ |spinCellValue s σ p m - n| < R) →
      c * (∑ i ∈ S, (C i).main ν δ) - B * (∑ i ∈ S, (C i).error θ) ≤
        2*((spinShell I J G H).innerCount s σ T R p n:ℝ) := by
  have h := cap.shells (spin_height_finite 1)
  rcases cap with ⟨c,θ,B,T₀,hc,hθ,hθ',hb,ht,hball⟩
  refine ⟨c,θ,B,T₀,hc,hθ,hθ',hb,ht,rfl,?_⟩
  intro I J G H s σ T R p n S C hd hcell hcover hhit
  have hp := spin_inner_packing A S C I J G H s σ T R p n hd (by
    intro i hi g hg
    obtain ⟨k,hk,he⟩ := hcover i hi g hg
    obtain ⟨ha,hv⟩ := spin_cell_value s σ p (G (C i).first) (H k) g he
    have hh := hhit i hi g hg
    dsimp only at hh
    rw [ha,hv] at hh
    exact ⟨k,hk,(hcell i hi).1,he,hh.1,by simpa only [WordShell.wordValue,spinShell,
      Function.comp_apply,Int.cast_sub,Int.cast_natCast] using hh.2⟩)
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine le_trans (b := ∑ i ∈ S, (((C i).region A).ncard:ℝ)) (sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨_,hr,hr',hu,hu',hl,hrb,hlo,hhi⟩ := hcell i hi
    have hh := (abs_le.mp (h _ _ _ _ hr hr' hu hu' hl hrb _ _ hlo hhi)).1
    unfold InnerCell.main InnerCell.error InnerCell.region
    linarith only [hh]
  rw [← Nat.cast_sum,mul_comm]
  exact_mod_cast hp

theorem inner_radial_gain (R K a b δ : ℝ) (hr : 0 < R) (hk : 0 < K)
    (hd : 1 < δ) (ha : R ≤ a) (hb : a + R/K ≤ b) :
    R^δ/K ≤ b^δ - a^δ := by
  have ha' := hr.trans_le ha
  have hab : a ≤ b := (le_add_of_nonneg_right (by positivity : 0 ≤ R/K)).trans hb
  have hb' := ha'.trans_le hab
  have he (x : ℝ) (hx : 0 < x) : x^δ = x*x^(δ-1) := by
    conv_lhs => rw [show δ = 1 + (δ-1) by ring,Real.rpow_add hx,Real.rpow_one]
  rw [he R hr,he a ha',he b hb']
  have h₁ := Real.rpow_le_rpow hr.le ha (sub_nonneg.mpr hd.le)
  have h₂ := Real.rpow_le_rpow ha'.le hab (sub_nonneg.mpr hd.le)
  calc
    _ = R/K*R^(δ-1) := by ring
    _ ≤ (b-a)*a^(δ-1) := mul_le_mul (by linarith) h₁ (by positivity) (by linarith)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₂ hb'.le]

def InnerCell.angular (C : InnerCell ι) (ν : Measure BisectorSphere) :=
  (ν (bisectorCap C.left C.r)).toReal * (ν (bisectorCap C.right C.u)).toReal * C.arc.length

theorem inner_cell_budget (ν : Measure BisectorSphere) (S : Finset τ) (C : τ → InnerCell ι)
    (c B R K δ θ : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hr : 0 < R)
    (hk : 0 < K) (hd : 1 < δ) (ht : 0 ≤ θ)
    (h : ∀ i ∈ S, R ≤ (C i).lo ∧ (C i).lo + R/K ≤ (C i).hi ∧ (C i).hi ≤ 2*R) :
    c*((∑ i ∈ S, (C i).angular ν)*(R^δ/K)) - B*(S.card*(2*(2*R)^θ)) ≤
      c * (∑ i ∈ S, (C i).main ν δ) - B * (∑ i ∈ S, (C i).error θ) := by
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_left _ hc
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have h₁ := (C i).arc.length_nonneg
    exact mul_le_mul_of_nonneg_left
      (inner_radial_gain R K _ _ δ hr hk hd (h i hi).1 (h i hi).2.1)
      (by unfold InnerCell.angular; positivity)
  · apply mul_le_mul_of_nonneg_left _ hb
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hm,hu⟩ := h i hi
    have hl' := hr.trans_le hl
    have hh : (C i).lo ≤ (C i).hi := (le_add_of_nonneg_right (by positivity : 0 ≤ R/K)).trans hm
    rw [two_mul]
    exact add_le_add (Real.rpow_le_rpow (hl'.le.trans hh) hu ht)
      (Real.rpow_le_rpow hl'.le (hh.trans hu) ht)

end Kontorovich.ApollonianLocalGlobal
