module
public import Kontorovich.ApollonianLocalGlobal.SmallArcMultiplier
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! BK (3.15)–(3.23). Cover the circle by reduced arcs of radius
1/(qM) without requiring disjointness. Integrate their translates on a
centered period so that the arc at zero includes both sides. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle MeasureTheory Finset
open scoped Classical

def fareyPiece (Z : Signal) (z : AddCircle (1:ℝ)) (r : ℝ) (x : AddCircle (1:ℝ)) :=
  if ‖x-z‖ ≤ r then ‖Z x‖^2 else 0

private theorem farey_cover (M : ℕ) (hm : 0 < M) (x : AddCircle (1:ℝ)) :
    ∃ q ∈ Icc 1 M, ∃ a ∈ (range q).filter (Nat.Coprime · q),
      ‖x - arcCenter q a‖ ≤ 1 / ((q:ℝ) * M) := by
  obtain ⟨t,_,rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨r,h,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le t hm
  let q := r.den
  let a := (r.num % (q:ℤ)).toNat
  let k := r.num / (q:ℤ)
  have hq' : 0 < q := r.pos
  have ha : (a:ℤ) = r.num % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hl : a < q := by have := Int.emod_lt_of_pos r.num (show 0 < (q:ℤ) by omega); omega
  have he : r.num = (a:ℤ) + k*q := by
    rw [ha,mul_comm]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hc : Nat.Coprime a q := by
    rw [← Nat.isCoprime_iff_coprime]
    have hc : IsCoprime r.num (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
      (by rw [Int.natAbs_natCast]; exact r.reduced)
    obtain ⟨u,v,hv⟩ := hc
    exact ⟨u,v+u*k,by linear_combination hv - u*he⟩
  refine ⟨q,mem_Icc.mpr ⟨hq',hq⟩,a,mem_filter.mpr ⟨mem_range.mpr hl,hc⟩,?_⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast hq'
  have he' : (r:ℝ) = (a:ℝ)/q + k := by
    have hh : (r:ℝ) = (r.num:ℝ)/q := by exact_mod_cast (Rat.num_div_den r).symm
    rw [hh,show (r.num:ℝ) = (a:ℝ) + k*q by exact_mod_cast he]
    field_simp
  rw [arcCenter,← AddCircle.coe_sub,AddCircle.norm_eq,inv_one,one_mul,mul_one,← Real.distInt_def]
  refine (Real.distInt_le_abs_sub_int _ k).trans ?_
  rw [← sub_add_eq_sub_sub,← he']
  refine h.trans (one_div_le_one_div_of_le (by positivity) ?_)
  change (q:ℝ)*M ≤ (M+1)*(q:ℝ)
  nlinarith

private theorem fareyPiece_integrable (Z : Signal) (z : AddCircle (1:ℝ)) (r : ℝ) :
    Integrable (fareyPiece Z z r) haarAddCircle := by
  have h : Continuous (fun x => ‖Z x‖^2) := by fun_prop
  exact (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (measurableSet_le (by fun_prop : Measurable fun x => ‖x-z‖) measurable_const)

private theorem fareyPiece_integral (Z : Signal) (z : AddCircle (1:ℝ)) (r : ℝ)
    (hr : r < 1/2) :
    (∫ x, fareyPiece Z z r x ∂haarAddCircle) =
      ∫ t in Set.Icc (-r) r, ‖Z (z+(t : AddCircle (1:ℝ)))‖^2 := by
  rw [← integral_add_left_eq_self (fareyPiece Z z r) z, integral_haarAddCircle,
    inv_one, one_smul, ← AddCircle.integral_preimage 1 (-1/2)]
  rw [← integral_indicator measurableSet_Icc]
  have sub : Set.Icc (-r) r ⊆ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1/2:ℝ) (-1/2+1))
    (f := (Set.Icc (-r) r).indicator (fun t : ℝ => ‖Z (z+(t : AddCircle (1:ℝ)))‖^2))
    (fun t ht => Set.indicator_of_notMem (fun h => ht (sub h)) _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have he : ‖(t : AddCircle (1:ℝ))‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
      rw [abs_one,abs_le]; constructor <;> linarith [ht.1,ht.2])
  simp only [fareyPiece,add_sub_cancel_left,he,abs_le,Set.indicator,Set.mem_Icc]

private theorem farey_energy_bound (Z : Signal) (M : ℕ) (hm : 2 < M) :
    signalEnergy Z ≤ ∑ q ∈ Icc 1 M, ∑ a ∈ (range q).filter (Nat.Coprime · q),
      ∫ t in Set.Icc (-(1 / ((q:ℝ)*M))) (1 / ((q:ℝ)*M)),
        ‖Z (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2 := by
  let F (q a : ℕ) := fareyPiece Z (arcCenter q a) (1/((q:ℝ)*M))
  let I (q : ℕ) := (range q).filter (Nat.Coprime · q)
  have hi (q a : ℕ) : Integrable (F q a) haarAddCircle := fareyPiece_integrable _ _ _
  have hn (q a : ℕ) (x : AddCircle (1:ℝ)) : 0 ≤ F q a x := by
    unfold F fareyPiece
    split <;> positivity
  have hh (q : ℕ) : Integrable (fun x => ∑ a ∈ I q, F q a x) haarAddCircle :=
    integrable_finsetSum _ (fun a _ => hi q a)
  have hc : Continuous (fun x => ‖Z x‖^2) := by fun_prop
  unfold signalEnergy
  refine (integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum (Icc 1 M) (fun q _ => hh q)) ?_).trans_eq ?_
  · intro x
    obtain ⟨q,hq,a,ha,hx⟩ := farey_cover M (by omega) x
    have he : ‖Z x‖^2 = F q a x := (ite_eq_left hx).symm
    exact he.le.trans ((single_le_sum (s := I q) (f := fun b => F q b x)
      (fun b _ => hn q b x) ha).trans (single_le_sum (s := Icc 1 M)
        (f := fun d => ∑ b ∈ I d, F d b x)
        (fun d _ => sum_nonneg fun b _ => hn d b x) hq))
  · rw [integral_finsetSum _ (fun q _ => hh q)]
    refine sum_congr rfl fun q hq => ?_
    rw [integral_finsetSum _ (fun a _ => hi q a)]
    refine sum_congr rfl fun a _ => fareyPiece_integral _ _ _ ?_
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    have hm' : (2:ℝ) < M := by exact_mod_cast hm
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

theorem farey_three_ranges (Z : Signal) (M Q X : ℕ) (hm : 2 < M)
    (hq : 1 ≤ Q) (hx : Q ≤ X) (hxm : X ≤ M+1) :
    let E := fun q : ℕ => ∑ a ∈ (range q).filter (Nat.Coprime · q),
      ∫ t in Set.Icc (-(1 / ((q:ℝ)*M))) (1 / ((q:ℝ)*M)),
        ‖Z (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2
    signalEnergy Z ≤ (∑ q ∈ Ico 1 Q, E q) + (∑ q ∈ Ico Q X, E q) +
      (∑ q ∈ Ico X (M+1), E q) := by
  intro E
  rw [sum_Ico_consecutive _ hq hx,sum_Ico_consecutive _ (hq.trans hx) hxm,]
  exact farey_energy_bound Z M hm

end Kontorovich.ApollonianLocalGlobal
