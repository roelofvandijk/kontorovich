module

public import Kontorovich.ApollonianLocalGlobal.SpinList
public import Kontorovich.ApollonianLocalGlobal.SpinCoset
public import Kontorovich.ApollonianLocalGlobal.MediumWords
public import Kontorovich.ApollonianLocalGlobal.WordCollisions
public import Kontorovich.ApollonianLocalGlobal.Ellipticity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! BK §§7–9. The product spin heights and the bend cutoff furnish the
coefficient bounds and modulus scales for the three minor-arc ranges. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical Matrix.Norms.Frobenius

theorem bisectorFrobeniusSq_mul_le (g h : BisectorSL2) :
    bisectorFrobeniusSq (g*h) ≤ bisectorFrobeniusSq g * bisectorFrobeniusSq h := by
  have he (m : BisectorSL2) : ‖(m : BisectorMatrix)‖^2 = bisectorFrobeniusSq m := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
  rw [← he, ← he, ← he, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul (g : BisectorMatrix) (h : BisectorMatrix)) 2

private theorem spinShell_quad_height (s : Seed) (σ : Equiv.Perm (Fin 4))
    {Y₁ Y₂ : ℝ} (L₁ : SpinList Y₁) (L₂ : SpinList Y₂) (C T : ℝ)
    (hY₁ : 1 ≤ Y₁) (hprod : Y₁*Y₂ ≤ C*T) :
    let P := spinShell L₁.indices L₂.indices L₁.lift L₂.lift
    ∀ z ∈ P.indices s (σ 0) T, ∀ i, |(P.quadAt s σ z i : ℝ)| ≤ 24*spinSize s.bend*C*T := by
  dsimp only
  intro z hz i
  have hi := mem_product.mp (mem_filter.mp hz).1
  let G := L₁.lift z.1
  let H := L₂.lift z.2
  have hg := (L₁.inside z.1 hi.1).2.2.le
  have hh := (L₂.inside z.2 hi.2).2.2.le
  have hnonneg (m : BisectorSL2) : 0 ≤ bisectorFrobeniusSq m :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hgh : bisectorFrobeniusSq (bkAppendixSpinEmbedding (G*H).val) ≤ 4*(C*T) := by
    rw [Subgroup.coe_mul, map_mul]
    refine (bisectorFrobeniusSq_mul_le _ _).trans ((mul_le_mul hg hh (hnonneg _) ?_).trans ?_)
    · linarith
    · calc
        (2*Y₁)*(2*Y₂) = 4*(Y₁*Y₂) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by norm_num)
  change |(orbit s.bend (spinWord H ++ spinWord G) (σ i) : ℝ)| ≤ _
  rw [← spinWord_mul]
  calc
    _ ≤ 6*spinSize s.bend * bisectorFrobeniusSq (bkAppendixSpinEmbedding (G*H).val) :=
      spin_output_height _ _ (spinWord_spec (G*H)).2 _ _
    _ ≤ (6*spinSize s.bend)*(4*(C*T)) := mul_le_mul_of_nonneg_left hgh (by unfold spinSize; positivity)
    _ = _ := by ring

private theorem frame_form_height (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (M : ℝ) (hM : 1 ≤ M) :
    let v := frame s w σ
    0 < v 0 → (∀ i, |(v i : ℝ)| ≤ M) →
    0 < (form v).a ∧ 0 < (form v).c ∧ |((form v).a : ℝ)| ≤ 2*M ∧
    |(((form v).b/2 : ℤ) : ℝ)| ≤ 3*M ∧ |((form v).c : ℝ)| ≤ 2*M := by
  dsimp only
  intro hv h
  let v := frame s w σ
  have hh (i : Fin 4) := abs_le.mp (h i)
  obtain ⟨htr, _, hform⟩ := frame_ellipticity s w σ hv
  have hvR : (0 : ℝ) < v 0 := by exact_mod_cast hv
  have h₀ := (hform 1 0).1
  have h₁ := (hform 0 1).1
  norm_num at h₀ h₁
  have ha : (0 : ℝ) < (form v).a :=
    pos_of_mul_pos_right ((sq_pos_of_pos hvR).trans_le h₀) htr.le
  have hc : (0 : ℝ) < (form v).c :=
    pos_of_mul_pos_right ((sq_pos_of_pos hvR).trans_le h₁) htr.le
  have hab : |((form v).a : ℝ)| ≤ 2*M := by
    apply abs_le.mpr
    simp only [form, Int.cast_add]
    constructor <;> linarith [hh 0, hh 1]
  have hcb : |((form v).c : ℝ)| ≤ 2*M := by
    apply abs_le.mpr
    simp only [form, Int.cast_add]
    constructor <;> linarith [hh 0, hh 3]
  have hbb : |((form v).b : ℝ)| ≤ 4*M := by
    apply abs_le.mpr
    simp only [form, Int.cast_add, Int.cast_sub]
    constructor <;> linarith [hh 0, hh 1, hh 2, hh 3]
  let b := (form v).b
  have hr : 0 ≤ b % 2 ∧ b % 2 ≤ 1 := by omega
  have he := Int.emod_add_mul_ediv b 2
  have he' : ((b % 2 : ℤ) : ℝ) + 2 * ((b / 2 : ℤ) : ℝ) = b := by exact_mod_cast he
  have hr₀ : (0 : ℝ) ≤ ((b % 2 : ℤ) : ℝ) := by exact_mod_cast hr.1
  have hr₁ : (((b % 2 : ℤ) : ℝ)) ≤ 1 := by exact_mod_cast hr.2
  have hb : |((b/2 : ℤ) : ℝ)| ≤ 3*M := by
    have hh := abs_le.mp hbb
    change -(4*M) ≤ (b:ℝ) ∧ (b:ℝ) ≤ 4*M at hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hc, hab, hb, hcb⟩

theorem spinShell_form_bounds (s : Seed) (σ : Equiv.Perm (Fin 4))
    {Y₁ Y₂ : ℝ} (L₁ : SpinList Y₁) (L₂ : SpinList Y₂) (C T : ℝ) (J K₉ : ℕ)
    (hY₁ : 1 ≤ Y₁) (hY₂ : 1 ≤ Y₂) (hprod : Y₁*Y₂ ≤ C*T) (hT : 1 ≤ T)
    (hJ : 300*(1+24*spinSize s.bend*C) ≤ (J:ℝ)) (hK : 100*(J+1) ≤ K₉) :
    let P := spinShell L₁.indices L₂.indices L₁.lift L₂.lift
    let I := P.indices s (σ 0) T
    let Q := ⌈(J:ℝ)*T⌉₊
    let f := fun z => form (P.quadAt s σ z)
    let a := P.cutBend s (σ 0)
    (∀ z ∈ I, let v := P.quadAt s σ z
      |(v 0:ℝ)| ≤ J*T ∧
      4*(3:ℝ)*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ J*T) ∧
    (∀ z ∈ I, a z ≤ Q) ∧
    (∀ z ∈ I, a z ≤ Q ∧ (Q:ℤ)^2 ≤ (a z:ℤ)^2*(K₉:ℤ)^2 ∧
      0 ≤ (f z).a ∧ (f z).a ≤ Q ∧ 0 < (f z).c ∧ (f z).c ≤ Q ∧
      |(f z).b/2| ≤ (Q:ℤ)) := by
  dsimp only
  let P := spinShell L₁.indices L₂.indices L₁.lift L₂.lift
  let I := P.indices s (σ 0) T
  let Q := ⌈(J:ℝ)*T⌉₊
  let a := P.cutBend s (σ 0)
  let M := (1+24*spinSize s.bend*C)*T
  have hC : 0 ≤ C := by
    by_contra! h
    exact (not_lt_of_ge ((mul_pos (by linarith : 0 < Y₁) (by linarith : 0 < Y₂)).le.trans hprod))
      (mul_neg_of_neg_of_pos h (by linarith))
  have hs : 0 ≤ spinSize s.bend := by unfold spinSize; positivity
  have hmt : T ≤ M := by
    have hh : 0 ≤ (24*spinSize s.bend*C)*T := by positivity
    dsimp [M]
    linarith
  have hM : 1 ≤ M := hT.trans hmt
  have hMJ : 300*M ≤ (J:ℝ)*T := by
    calc
      _ = (300*(1+24*spinSize s.bend*C))*T := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by linarith)
  have hQlo : (J:ℝ)*T ≤ Q := Nat.le_ceil _
  have hQhi : (Q:ℝ) ≤ ((J:ℝ)+1)*T := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (J:ℝ)*T)).le
    dsimp [Q]
    linarith
  have hK' : (100:ℝ)*((J:ℝ)+1) ≤ K₉ := by exact_mod_cast hK
  have hbound (z : ℕ × ℕ) (hz : z ∈ I) :
      let v := P.quadAt s σ z
      (|(v 0:ℝ)| ≤ J*T ∧
        4*(3:ℝ)*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ J*T) ∧
      (a z ≤ Q ∧ (Q:ℤ)^2 ≤ (a z:ℤ)^2*(K₉:ℤ)^2 ∧
        0 ≤ (form v).a ∧ (form v).a ≤ Q ∧ 0 < (form v).c ∧ (form v).c ≤ Q ∧
        |(form v).b/2| ≤ (Q:ℤ)) := by
    let v := P.quadAt s σ z
    have hcut : T/100 < (v 0:ℝ) := (mem_filter.mp hz).2
    have hv : 0 < v 0 := by
      have hh : (0 : ℝ) < v 0 := (by positivity : 0 < T/100).trans hcut
      exact_mod_cast hh
    have hquad (i : Fin 4) : |(v i:ℝ)| ≤ M := by
      have hh := spinShell_quad_height s σ L₁ L₂ C T hY₁ hprod z hz i
      dsimp [M]
      linarith
    have hform := frame_form_height s (P.right z.2 ++ P.left z.1) σ M hM hv hquad
    obtain ⟨hA,hC',hA',hB',hC''⟩ := hform
    change |((form (P.quadAt s σ z)).a : ℝ)| ≤ 2*M at hA'
    change |(((form (P.quadAt s σ z)).b/2 : ℤ) : ℝ)| ≤ 3*M at hB'
    change |((form (P.quadAt s σ z)).c : ℝ)| ≤ 2*M at hC''
    have he : (a z:ℤ) = v 0 := (P.cutBend_pos_cast s (σ 0) T (by linarith) hz).2
    have heR : (a z:ℝ) = (v 0:ℝ) := by exact_mod_cast he
    have hle : |(v 0:ℝ)| ≤ (J:ℝ)*T := by linarith [hquad 0]
    have haQ : a z ≤ Q := by
      have hh : (a z:ℝ) ≤ Q := by rw [heR]; exact (le_abs_self _).trans (hle.trans hQlo)
      exact_mod_cast hh
    have hratio : (Q:ℝ) ≤ (a z:ℝ)*(K₉:ℝ) := by
      calc
        _ ≤ ((J:ℝ)+1)*T := hQhi
        _ ≤ ((K₉:ℝ)/100)*T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (T/100)*(K₉:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (heR.symm ▸ hcut.le) (Nat.cast_nonneg _)
    have hsq : (Q:ℤ)^2 ≤ (a z:ℤ)^2*(K₉:ℤ)^2 := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Q) hratio 2
      rw [mul_pow] at hh
      exact_mod_cast hh
    refine ⟨⟨hle, ?_⟩, haQ, hsq, hA.le, ?_, hC', ?_, ?_⟩
    · linarith
    · have hh : ((form (P.quadAt s σ z)).a:ℝ) ≤ Q := by linarith [le_abs_self ((form (P.quadAt s σ z)).a:ℝ)]
      exact_mod_cast hh
    · have hh : ((form (P.quadAt s σ z)).c:ℝ) ≤ Q := by linarith [le_abs_self ((form (P.quadAt s σ z)).c:ℝ)]
      exact_mod_cast hh
    · have hh : |(((form (P.quadAt s σ z)).b/2:ℤ):ℝ)| ≤ Q := by linarith
      exact_mod_cast hh
  exact ⟨fun z hz => (hbound z hz).1, fun z hz => (hbound z hz).2.1, fun z hz => (hbound z hz).2⟩

end Kontorovich.ApollonianLocalGlobal
