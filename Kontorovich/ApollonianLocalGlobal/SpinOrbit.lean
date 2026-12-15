module
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Kontorovich.ApollonianLocalGlobal.BendFibres

/-! BK (2.18), Lemma 2.2, Appendix (A.2). Use the Hermitian model
after Varjú's change of basis. The determinant is minus the Descartes
form. The two central signs have exactly the same action. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix
open scoped Matrix

abbrev SpinHermitianMatrix := Matrix (Fin 2) (Fin 2) GaussianInt

def spinForm (v : Quad) : SpinHermitianMatrix :=
  let t := -v 0 + v 1 + v 2 + v 3
  !![⟨4*(v 1+v 3),0⟩, ⟨t,2*v 3⟩; ⟨t,-2*v 3⟩, ⟨v 2+v 3,0⟩]

def spinAct (g : BKGaussianSL2) (X : SpinHermitianMatrix) :=
  g.val * X * g.valᴴ

private theorem spinForm_det (v : Quad) : (spinForm v).det = -(descartes v : GaussianInt) := by
  rw [Matrix.det_fin_two]
  apply Zsqrtd.ext <;> simp [spinForm,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> (try unfold descartes total) <;> ring

theorem spinForm_injective : Function.Injective spinForm := by
  intro v w h
  have he (i j : Fin 2) := congrArg (fun M : SpinHermitianMatrix => M i j) h
  have h₀ := congrArg Zsqrtd.re (he 0 0)
  have h₁ := congrArg Zsqrtd.re (he 0 1)
  have h₂ := congrArg Zsqrtd.im (he 0 1)
  have h₃ := congrArg Zsqrtd.re (he 1 1)
  simp [spinForm] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i <;> norm_num <;> omega

private theorem spin_generator (i : Fin 3) (v : Quad) :
    spinAct (bkAppendixGenerator i) (spinForm v) =
      spinForm (reflect i.succ (reflect 0 v)) := by
  change bkAppendixMatrix i * spinForm v * (bkAppendixMatrix i)ᴴ = _
  apply Matrix.ext
  intro j k
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Zsqrtd.ext <;>
    norm_num [bkAppendixMatrix,spinForm,reflect,total,
      Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_star,Zsqrtd.im_star] <;> ring

theorem spinAct_one (X : SpinHermitianMatrix) : spinAct 1 X = X := by simp [spinAct]

theorem spinAct_mul (g h : BKGaussianSL2) (X : SpinHermitianMatrix) :
    spinAct (g*h) X = spinAct g (spinAct h X) := by simp [spinAct,Matrix.mul_assoc]

theorem spinAct_neg (g : BKGaussianSL2) (X : SpinHermitianMatrix) :
    spinAct (-g) X = spinAct g X := by simp [spinAct]

private theorem spin_reverse (g : BKGaussianSL2) (w : List (Fin 4))
    (h : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w)) (v : Quad) :
    spinAct g⁻¹ (spinForm v) = spinForm (orbit v w.reverse) := by
  have he : orbit (orbit v w.reverse) w = v := by
    simpa using orbit_reverse_cancel v w.reverse
  have hf := h (orbit v w.reverse)
  rw [he] at hf
  rw [← hf,← spinAct_mul,inv_mul_cancel,spinAct_one]

private theorem spin_generator_word (g : BKGaussianSL2) (hg : g ∈ bkAppendixGenerators) :
    ∃ w : List (Fin 4), Even w.length ∧
      ∀ v, spinAct g (spinForm v) = spinForm (orbit v w) := by
  obtain ⟨⟨i,b,d⟩,_,rfl⟩ := Finset.mem_image.mp hg
  have he (v : Quad) : spinAct (bkAppendixGenerator i) (spinForm v) =
      spinForm (orbit v [0,i.succ]) := spin_generator i v
  cases b <;> cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,spinAct_neg]
  · exact ⟨[0,i.succ],by change Even 2; decide,he⟩
  · exact ⟨[0,i.succ],by change Even 2; decide,he⟩
  · exact ⟨[0,i.succ].reverse,by change Even 2; decide,spin_reverse _ _ he⟩
  · exact ⟨[0,i.succ].reverse,by change Even 2; decide,spin_reverse _ _ he⟩

theorem spin_even_word (g : BKGaussianSL2) (hg : g ∈ bkAppendixGroup) :
    ∃ w : List (Fin 4), Even w.length ∧
      ∀ v, spinAct g (spinForm v) = spinForm (orbit v w) := by
  induction hg using Subgroup.closure_induction with
  | mem g h => exact spin_generator_word g h
  | one => exact ⟨[],Even.zero,fun v => spinAct_one _⟩
  | mul g h _ _ ig ih =>
    obtain ⟨u,hu,gu⟩ := ig
    obtain ⟨w,hw,gw⟩ := ih
    refine ⟨w ++ u,by rw [List.length_append]; exact hw.add hu,?_⟩
    intro v
    rw [spinAct_mul,gw,gu]
    simp only [orbit,List.foldl_append]
  | inv g _ ih =>
    obtain ⟨w,hw,h⟩ := ih
    exact ⟨w.reverse,by rwa [List.length_reverse],spin_reverse _ _ h⟩

private theorem spin_spoke (i : Fin 4) :
    ∃ g ∈ bkAppendixGroup, ∀ v, spinAct g (spinForm v) =
      spinForm (reflect i (reflect 0 v)) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact ⟨1,Subgroup.one_mem _,by simp [spinAct_one,reflect_twice]⟩
  refine ⟨bkAppendixGenerator k,Subgroup.subset_closure ?_,spin_generator k⟩
  exact Finset.mem_image.mpr ⟨(k,false,false),Finset.mem_univ _,rfl⟩

theorem spin_pair_lift (i j : Fin 4) :
    ∃ g ∈ bkAppendixGroup, ∀ v, spinAct g (spinForm v) =
      spinForm (reflect j (reflect i v)) := by
  obtain ⟨g,hg,h⟩ := spin_spoke i
  obtain ⟨k,hk,h'⟩ := spin_spoke j
  refine ⟨k*g⁻¹,bkAppendixGroup.mul_mem hk (bkAppendixGroup.inv_mem hg),?_⟩
  intro v
  have he : spinAct g⁻¹ (spinForm v) = spinForm (reflect 0 (reflect i v)) :=
    spin_reverse g [0,i] h v
  rw [spinAct_mul,he,h',reflect_twice]

theorem spin_lift_even (w : List (Fin 4)) (hw : Even w.length) :
    ∃ g ∈ bkAppendixGroup, ∀ v, spinAct g (spinForm v) = spinForm (orbit v w) := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨1,Subgroup.one_mem _,fun v => spinAct_one _⟩
  | singleton i => simp at hw
  | cons_cons i j w ih =>
    have he : Even w.length := by
      obtain ⟨n,hn⟩ := hw
      simp only [List.length_cons] at hn
      exact ⟨n-1,by omega⟩
    obtain ⟨g,hg,h⟩ := ih he
    obtain ⟨k,hk,h'⟩ := spin_pair_lift i j
    refine ⟨g*k,bkAppendixGroup.mul_mem hg hk,?_⟩
    intro v
    rw [spinAct_mul,h',h]
    rfl

private theorem spin_intertwine (g : BKGaussianSL2) (X : SpinHermitianMatrix)
    (h : spinAct g X = X) : g.val * X = X * (g⁻¹).valᴴ := by
  have he : (g⁻¹).val * g.val = 1 := by rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel]; rfl
  have hh := congrArg (fun M => M * (g⁻¹).valᴴ) h
  dsimp only [spinAct] at hh
  rwa [Matrix.mul_assoc (g.val * X), ← Matrix.conjTranspose_mul,he,
    Matrix.conjTranspose_one,Matrix.mul_one] at hh

theorem spin_kernel (g : BKGaussianSL2)
    (h : ∀ v, spinAct g (spinForm v) = spinForm v) : g = 1 ∨ g = -1 := by
  have h₀ := spin_intertwine g _ (h ![1,1,0,0])
  have h₁ := spin_intertwine g _ (h ![1,0,1,0])
  have h₂ := spin_intertwine g _ (h ![1,0,0,0])
  rw [show spinForm ![1,1,0,0] = !![4,0;0,0] by decide] at h₀
  rw [show spinForm ![1,0,1,0] = !![0,0;0,1] by decide] at h₁
  rw [show spinForm ![1,0,0,0] = !![0,-1;-1,0] by decide] at h₂
  have hb := congrArg (fun M : SpinHermitianMatrix => M 0 1) h₁
  have hc := congrArg (fun M : SpinHermitianMatrix => M 1 0) h₀
  have ha := congrArg (fun M : SpinHermitianMatrix => M 0 1) h₂
  have hd := congrArg (fun M : SpinHermitianMatrix => M 1 1) h₁
  simp [Matrix.mul_apply,Fin.sum_univ_two] at ha hb hc hd
  have he : g.val 0 0 = g.val 1 1 := ha.trans hd.symm
  have hdet := g.property
  rw [Matrix.det_fin_two,he,hb,zero_mul,sub_zero,← sq] at hdet
  rcases sq_eq_one_iff.mp hdet with h' | h'
  · left
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,he,h']
  · right
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,he,h']

theorem spin_action_eq_sign (g h : BKGaussianSL2)
    (he : ∀ v, spinAct g (spinForm v) = spinAct h (spinForm v)) :
    g = h ∨ g = -h := by
  have hh (v) : spinAct (h⁻¹*g) (spinForm v) = spinForm v := by
    rw [spinAct_mul,he,← spinAct_mul,inv_mul_cancel,spinAct_one]
  rcases spin_kernel _ hh with hp | hp
  · exact Or.inl (inv_mul_eq_one.mp hp).symm
  · right
    have hu := congrArg (fun x => h*x) hp
    simpa using hu

theorem spin_group_iff (g : BKGaussianSL2) :
    g ∈ bkAppendixGroup ↔ ∃ w : List (Fin 4), Even w.length ∧
      ∀ v, spinAct g (spinForm v) = spinForm (orbit v w) := by
  refine ⟨spin_even_word g,?_⟩
  rintro ⟨w,hw,he⟩
  obtain ⟨h,hh,hh'⟩ := spin_lift_even w hw
  rcases spin_action_eq_sign g h (fun v => (he v).trans (hh' v).symm) with rfl | rfl
  · exact hh
  have hm : -1 ∈ bkAppendixGroup := by
    have h₁ : bkAppendixGenerator 0 ∈ bkAppendixGroup :=
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(0,false,false),Finset.mem_univ _,rfl⟩)
    have h₂ : -bkAppendixGenerator 0 ∈ bkAppendixGroup :=
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(0,false,true),Finset.mem_univ _,rfl⟩)
    simpa using bkAppendixGroup.mul_mem h₂ (bkAppendixGroup.inv_mem h₁)
  simpa using bkAppendixGroup.mul_mem hm hh

end Kontorovich.ApollonianLocalGlobal
