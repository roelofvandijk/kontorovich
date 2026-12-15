module
public import Kontorovich.ApollonianLocalGlobal.SpinOrbit

/-! BK (2.17)–(2.18), (5.14). Equality at spin level 4q
implies equality of the four output coordinates at level q.
The factor four clears the inverse Hermitian coordinate change. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix
open scoped Matrix

def spinReduce (q : ℕ) : SpinHermitianMatrix →+* Matrix (Fin 2) (Fin 2) (BKGaussianResidue q) :=
  (Ideal.Quotient.mk (bkGaussianLevelIdeal q)).mapMatrix

private theorem spin_reduce_entry (q : ℕ) (X Y : SpinHermitianMatrix)
    (he : spinReduce q X = spinReduce q Y) (i j : Fin 2) :
    (q:ℤ) ∣ (X i j).re - (Y i j).re ∧ (q:ℤ) ∣ (X i j).im - (Y i j).im := by
  have hh := congrArg (fun M => M i j) he
  change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (X i j) =
    Ideal.Quotient.mk (bkGaussianLevelIdeal q) (Y i j) at hh
  rwa [Ideal.Quotient.mk_eq_mk_iff_sub_mem,bkGaussianLevelIdeal,Ideal.mem_span_singleton,
    ← Int.cast_natCast q,Zsqrtd.intCast_dvd,Zsqrtd.re_sub,Zsqrtd.im_sub] at hh

private theorem spin_reduce_act (q : ℕ) (g h : BKGaussianSL2)
    (he : bkAppendixReduction q g = bkAppendixReduction q h) (X : SpinHermitianMatrix) :
    spinReduce q (spinAct g X) = spinReduce q (spinAct h X) := by
  have hh : spinReduce q g.val = spinReduce q h.val := congrArg Subtype.val he
  have hc : spinReduce q g.valᴴ = spinReduce q h.valᴴ := by
    apply Matrix.ext
    intro i j
    change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (g.valᴴ i j) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal q) (h.valᴴ i j)
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,bkGaussianLevelIdeal,Ideal.mem_span_singleton,
      ← Int.cast_natCast q,Zsqrtd.intCast_dvd,Zsqrtd.re_sub,Zsqrtd.im_sub]
    obtain ⟨ha,hb⟩ := spin_reduce_entry q _ _ hh j i
    simp only [Matrix.conjTranspose_apply,Zsqrtd.re_star,Zsqrtd.im_star]
    exact ⟨ha,by rw [neg_sub_neg, dvd_sub_comm]; exact hb⟩
  rw [spinAct,spinAct,map_mul,map_mul,map_mul,map_mul,hh,hc]

private theorem spin_reduce_form (q : ℕ) (v w : Quad)
    (he : spinReduce (4*q) (spinForm v) = spinReduce (4*q) (spinForm w)) :
    reduceQuad q v = reduceQuad q w := by
  obtain ⟨h₀,_⟩ := spin_reduce_entry _ _ _ he 0 0
  obtain ⟨h₁,h₂⟩ := spin_reduce_entry _ _ _ he 0 1
  obtain ⟨h₃,_⟩ := spin_reduce_entry _ _ _ he 1 1
  simp [spinForm] at h₀ h₁ h₂ h₃
  have div4 (x : ℤ) (hx : 4*(q:ℤ) ∣ 4*x) : (q:ℤ) ∣ x :=
    (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp hx
  have hd : (q:ℤ) ∣ v 3 - w 3 := div4 _ (by
    rw [show 4*(v 3-w 3) = 2*(2*v 3-2*w 3) by ring]
    exact dvd_mul_of_dvd_right h₂ _)
  have hc := dvd_sub ((dvd_mul_left (q:ℤ) 4).trans h₃) hd
  have hb := dvd_sub (div4 (v 1+v 3-(w 1+w 3)) (by rwa [mul_sub])) hd
  have ha := (dvd_mul_left (q:ℤ) 4).trans h₁
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd hc hb ha
  push_cast at hd hc hb ha
  funext i
  fin_cases i <;> norm_num [reduceQuad]
  · linear_combination hb + hc + hd - ha
  · linear_combination hb
  · linear_combination hc
  · exact sub_eq_zero.mp hd

theorem spin_vector_congruence (q : ℕ) (g h : BKGaussianSL2)
    (w w' : List (Fin 4))
    (hg : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w))
    (hh : ∀ v, spinAct h (spinForm v) = spinForm (orbit v w'))
    (he : bkAppendixReduction (4*q) g = bkAppendixReduction (4*q) h) (v : Quad) :
    reduceQuad q (orbit v w) = reduceQuad q (orbit v w') := by
  apply spin_reduce_form
  rw [← hg,← hh]
  exact spin_reduce_act _ _ _ he _

theorem spin_row_congruence (q : ℕ) (g h : BKGaussianSL2)
    (w w' : List (Fin 4))
    (hg : ∀ v, spinAct g (spinForm v) = spinForm (orbit v w))
    (hh : ∀ v, spinAct h (spinForm v) = spinForm (orbit v w'))
    (he : bkAppendixReduction (4*q) g = bkAppendixReduction (4*q) h) (j : Fin 4) :
    reduceQuad q (outputRow j w) = reduceQuad q (outputRow j w') := by
  funext i
  have hp := congrFun (spin_vector_congruence q g h w w' hg hh he (Pi.single i 1)) j
  simpa only [reduceQuad,← outputRow_pair,dotProduct_single,mul_one] using hp

theorem spin_signed_section_injective {κ : Type*} (J : Finset κ)
    (G : κ → BKGaussianSL2) (w : κ → List (Fin 4))
    (hg : ∀ k ∈ J, ∀ v, spinAct (G k) (spinForm v) = spinForm (orbit v (w k)))
    (hs : ∀ i ∈ J, ∀ j ∈ J, G i = G j ∨ G i = -G j → i = j) :
    Set.InjOn (fun k => fun x => orbit x (w k)) ↑J := by
  intro i hi j hj he
  exact hs i hi j hj (spin_action_eq_sign _ _ (fun v =>
    (hg i hi v).trans ((congrArg spinForm (congrFun he v)).trans (hg j hj v).symm)))

end Kontorovich.ApollonianLocalGlobal
