module
public import Kontorovich.ApollonianLocalGlobal.SpinReduction
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates

/-! The concrete base group and finite radial intervals in BK §4. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix
open scoped Matrix Classical

theorem spin_level_one :
    bkAppendixH3Subgroup 1 = bkAppendixGroup.map bkAppendixSpinEmbedding := by
  have he : (bkAppendixReduction 1).ker = ⊤ := by
    apply top_unique
    intro g _
    change bkAppendixReduction 1 g = 1
    have hh : bkGaussianLevelIdeal 1 = ⊤ := by simp [bkGaussianLevelIdeal]
    have : Subsingleton (BKGaussianResidue 1) := by
      unfold BKGaussianResidue
      rw [hh]
      infer_instance
    apply SpecialLinearGroup.ext
    intro i j
    exact Subsingleton.elim _ _
  rw [bkAppendixH3Subgroup,he,inf_top_eq]

theorem spin_base_center :
    ∃ g ∈ bkAppendixH3Subgroup 1, (g : BisectorMatrix) = -1 := by
  rw [spin_level_one]
  have hm : (-1 : BKGaussianSL2) ∈ bkAppendixGroup :=
    (spin_group_iff _).mpr ⟨[],Even.zero,fun v => (spinAct_neg _ _).trans (spinAct_one _)⟩
  refine ⟨bkAppendixSpinEmbedding (-1),⟨-1,hm,rfl⟩,?_⟩
  ext i j
  simp [bkAppendixSpinEmbedding,Matrix.one_apply]

private theorem spin_entry_size (g : BKGaussianSL2) (i j : Fin 2) :
    ((g i j).re:ℝ)^2 + ((g i j).im:ℝ)^2 ≤ bisectorFrobeniusSq (bkAppendixSpinEmbedding g) := by
  let m := bkAppendixSpinEmbedding g
  have he : Complex.normSq (m i j) = ((g i j).re:ℝ)^2 + ((g i j).im:ℝ)^2 := by
    change Complex.normSq ((g i j : GaussianInt):ℂ) = _
    rw [GaussianInt.toComplex_def₂,Complex.normSq_apply]
    simp [sq]
  rw [← he]
  exact (Finset.single_le_sum (f := fun k => Complex.normSq (m i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, Complex.normSq (m l k))
      (fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

theorem spin_height_finite (q : ℕ) (T : ℝ) :
    {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup q ∧ bisectorFrobeniusSq g < T}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|T|+1)
  let S := {g : BKGaussianSL2 | bisectorFrobeniusSq (bkAppendixSpinEmbedding g) < T}
  let R := ↥(Finset.Icc (-(N:ℤ)) (N:ℤ))
  have hb (a : ℤ) (ha : (a:ℝ)^2 < T) : a ∈ Finset.Icc (-(N:ℤ)) (N:ℤ) := by
    have hh : |(a:ℝ)| ≤ N := by
      have hh := sq_nonneg (|(a:ℝ)|-1)
      nlinarith [sq_abs (a:ℝ),le_abs_self T,abs_nonneg (a:ℝ)]
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
  have he (g : S) (i j : Fin 2) := (spin_entry_size g.val i j).trans_lt
    (show bisectorFrobeniusSq (bkAppendixSpinEmbedding g.val) < T from g.property)
  let key (g : S) (i j : Fin 2) : R × R :=
    (⟨(g.val i j).re,hb _ ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt (he g i j))⟩,
     ⟨(g.val i j).im,hb _ ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt (he g i j))⟩)
  have hi : Function.Injective key := by
    intro g h e
    apply Subtype.ext
    apply SpecialLinearGroup.ext
    intro i j
    have h' := congrFun (congrFun e i) j
    exact Zsqrtd.ext (congrArg (fun x : R × R => x.1.val) h')
      (congrArg (fun x : R × R => x.2.val) h')
  have hf : S.Finite := Finite.of_injective key hi
  refine (hf.image bkAppendixSpinEmbedding).subset ?_
  rintro g ⟨⟨m,_,rfl⟩,hm⟩
  exact ⟨m,hm,rfl⟩

def spinSize (v : Quad) : ℝ := ∑ i, ∑ j, ‖GaussianInt.toComplex (spinForm v i j)‖

private theorem spin_product_size (g : BKGaussianSL2) (v : Quad) (i j : Fin 2) :
    ‖GaussianInt.toComplex (spinAct g (spinForm v) i j)‖ ≤
      spinSize v * bisectorFrobeniusSq (bkAppendixSpinEmbedding g) := by
  let G := bkAppendixSpinEmbedding g
  let T := bisectorFrobeniusSq G
  have hb (a b : Fin 2) : ‖G a b‖^2 ≤ T := by
    rw [Complex.sq_norm]
    exact (Finset.single_le_sum (f := fun k => Complex.normSq (G a k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, Complex.normSq (G l k))
        (fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
  have hh (k l : Fin 2) : ‖G i k‖ * ‖G j l‖ ≤ T := by
    nlinarith only [hb i k,hb j l,sq_nonneg (‖G i k‖ - ‖G j l‖)]
  have he (z : GaussianInt) : GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := by
    rw [GaussianInt.toComplex_def₂,GaussianInt.toComplex_def₂]
    · simp; rfl
  simp only [spinAct,Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,map_mul,he,
    Finset.sum_mul,spinSize]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul,norm_star,mul_comm _ ‖GaussianInt.toComplex (spinForm v k l)‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh k l) (norm_nonneg _)

theorem spin_output_height (g : BKGaussianSL2) (w : List (Fin 4))
    (h : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w))
    (v : Quad) (i : Fin 4) :
    |(orbit v w i:ℝ)| ≤ 6*spinSize v * bisectorFrobeniusSq (bkAppendixSpinEmbedding g) := by
  have hh (a b : Fin 2) := spin_product_size g v a b
  simp only [h,GaussianInt.toComplex_def₂] at hh
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans (hh 0 0))
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans (hh 0 1))
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans (hh 0 1))
  have h₃ := abs_le.mp ((Complex.abs_re_le_norm _).trans (hh 1 1))
  simp [spinForm] at h₀ h₁ h₂ h₃
  fin_cases i <;> norm_num <;> apply abs_le.mpr <;> constructor <;> linarith

theorem spin_row_height (g : BKGaussianSL2) (w : List (Fin 4))
    (h : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w))
    (A : ℕ) (ha : ∀ i, 6*spinSize (Pi.single i 1) *
      bisectorFrobeniusSq (bkAppendixSpinEmbedding g) ≤ A) (j i : Fin 4) :
    |outputRow j w i| ≤ (A:ℤ) := by
  have hh := (spin_output_height g w h (Pi.single i 1) j).trans (ha i)
  rw [← outputRow_pair,dotProduct_single,mul_one] at hh
  exact_mod_cast hh

private theorem spin_total_height (g : BKGaussianSL2) (w : List (Fin 4))
    (h : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w))
    (v : Quad) (B : ℕ) (hb : 24*spinSize v * bisectorFrobeniusSq (bkAppendixSpinEmbedding g) ≤ B) :
    |total (orbit v w)| ≤ (B:ℤ) := by
  have hp (i : Fin 4) := abs_le.mp (spin_output_height g w h v i)
  have he : |(total (orbit v w):ℝ)| ≤ B := by
    unfold total
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [hp 0,hp 1,hp 2,hp 3,hb]
  exact_mod_cast he

theorem WordShell.spin_fibre {ι κ : Type*} (P : WordShell ι κ) (s : Seed)
    (j : Fin 4) (T : ℝ) (A B K : ℕ) (ht : 0 < T) (hk : 400*(A:ℝ)*B ≤ K*T)
    (hs : total s.bend ≤ K) (hp : ∀ i, |bendPair s.bend (bendProbe i)| ≤ K)
    (G : ι → BKGaussianSL2) (H : κ → BKGaussianSL2)
    (hG : ∀ i ∈ P.I, ∀ v, spinAct (G i) (spinForm v) = spinForm (orbit v (P.left i)))
    (hH : ∀ k ∈ P.J, ∀ v, spinAct (H k) (spinForm v) = spinForm (orbit v (P.right k)))
    (hinj : ∀ i ∈ P.J, ∀ k ∈ P.J, H i = H k ∨ H i = -H k → i = k)
    (hA : ∀ i ∈ P.I, ∀ l, 6*spinSize (Pi.single l 1) *
      bisectorFrobeniusSq (bkAppendixSpinEmbedding (G i)) ≤ A)
    (hB : ∀ k ∈ P.J, ∀ v : Quad, v = 1 ∨ (∃ i, v = bendProbe i) →
      24*spinSize v * bisectorFrobeniusSq (bkAppendixSpinEmbedding (H k)) ≤ B)
    (v : Quad) :
    ((P.active s j T).J.filter fun k => orbit s.bend (P.right k) = v).card ≤ (6*K^2+1)^16 := by
  exact P.active_fibre s j T A B K ht hk hs hp (spin_signed_section_injective P.J H P.right hH hinj)
    (fun i hi => spin_row_height _ _ (hG i hi) A (hA i hi) j)
    (fun k hk' => ⟨spin_total_height _ _ (hH k hk') 1 B (hB k hk' 1 (.inl rfl)),
      fun i => (le_abs_self _).trans (spin_total_height _ _ (hH k hk') _ B
        (hB k hk' _ (.inr ⟨i,rfl⟩)))⟩) v

end Kontorovich.ApollonianLocalGlobal
