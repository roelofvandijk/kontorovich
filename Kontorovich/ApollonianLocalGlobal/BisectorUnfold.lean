module

public import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
public import Kontorovich.ApollonianLocalGlobal.SpinAverage
import Kontorovich.ApollonianLocalGlobal.SpinGrowthBridge
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Unfold the level-one bump over the full signed group. Both central
lifts occur in the count, so there is no factor of one half. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Classical
local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs (SecondCountableTopology SpinEntries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace SpinEntries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

private theorem bcr_correlation {Y : ℝ} (f : BKSpinGroup → ℂ) (hf : Measurable f)
    (hn : ∀ g, ‖f g‖ ≤ 1) (hs : ∀ g, f g ≠ 0 → bisectorFrobeniusSq g < 2*Y)
    (u : BKSpinGroup) :
    Integrable (fun g => ∫ y, K.correlation f u g y ∂μ) μ ∧
      (∫ g, ∫ y, K.correlation f u g y ∂μ ∂μ) = K.average f u := by
  let B := {g : BKSpinGroup | bisectorFrobeniusSq g ≤ 2*Y} ×ˢ K.B
  have hc : IsCompact B := (isCompact_spin_radial_le _).prod K.compact
  have hψ := K.ψ_continuous
  let w (p : BKSpinGroup × BKSpinGroup) := ‖K.ψ p.2*K.ψ (u⁻¹*(p.2*p.1))‖
  have hw : Continuous w := by unfold w; fun_prop
  have hi := (hw.continuousOn.integrableOn_compact (μ := μ.prod μ) hc).integrable_indicator hc.measurableSet
  have hm : Measurable (Function.uncurry (K.correlation f u)) :=
    (hf.comp measurable_fst).mul (hψ.measurable.comp measurable_snd |>.mul
      (hψ.measurable.comp (measurable_const.mul (measurable_snd.mul measurable_fst))))
  have h : Integrable (Function.uncurry (K.correlation f u)) (μ.prod μ) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with p
    rcases p with ⟨g,y⟩
    change ‖f g * (K.ψ y*K.ψ (u⁻¹*(y*g)))‖ ≤ _
    by_cases hz : f g * (K.ψ y*K.ψ (u⁻¹*(y*g))) = 0
    · rw [hz,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    have hy := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
    have hB : (g,y) ∈ B := ⟨(hs g (left_ne_zero_of_mul hz)).le,K.support _ (Complex.ofReal_ne_zero.mp hy)⟩
    rw [Set.indicator_of_mem hB,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hn g)
  refine ⟨h.integral_prod_left,?_⟩
  rw [integral_integral_swap h]
  unfold SpinKernel.average
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => K.correlation f u g y) (y⁻¹*u)]
  simp only [SpinKernel.correlation,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]

theorem bcr_signed_ball_integral {Y ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4096)
    (hK : K.B = spinSmallBall ε) {S : Set BKSpinGroup} (hs : MeasurableSet S)
    (hS : ∀ g ∈ S, bisectorFrobeniusSq g < 2*Y) :
    (∫ g in S, K.base.coefficient g ∂μ) =
      ∑ u ∈ spinSignedRange ⊤ 1 Y, K.average (S.indicator (fun _ => (1:ℂ))) u := by
  let f := S.indicator (fun _ => (1:ℂ))
  have hf : Measurable f := measurable_const.indicator hs
  have hn (g) : ‖f g‖ ≤ 1 := by by_cases h : g ∈ S <;> simp [f,h]
  have hzero (g) (hg : f g ≠ 0) : bisectorFrobeniusSq g < 2*Y :=
    hS g (by by_contra h; exact hg (indicator_of_notMem h _))
  have h := bcr_correlation K f hf hn hzero
  have hc (g u) : Integrable (K.correlation f u g) μ := by
    have hh : Continuous (K.correlation f u g) := by
      have hh := K.ψ_continuous
      unfold SpinKernel.correlation
      fun_prop
    apply hh.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact K.compact
    intro x hx
    apply K.support
    intro h
    exact hx (by simp [SpinKernel.correlation,SpinKernel.ψ,h])
  let J := spinSignedRange ⊤ 1 Y
  have he (g) : S.indicator K.base.coefficient g = ∑ u ∈ J, ∫ y, K.correlation f u g y ∂μ := by
    rw [show S.indicator K.base.coefficient g = f g * K.base.coefficient g by
      by_cases hg : g ∈ S <;> simp [hg,f],K.base_eq,← integral_const_mul,
      ← integral_finsetSum J (fun i _ => hc g i)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hg : f g = 0
    · simp [SpinKernel.correlation,hg]
    have hb : K.B = spinSmallBall (128*ε/128) := by rw [hK]; congr 1; ring
    rw [K.signed_finite (by positivity : 0 < 128*ε) (by linarith) hb 1 (hzero g hg),Finset.mul_sum]
    rfl
  rw [← integral_indicator hs,funext he,integral_finsetSum J (fun u _ => (h u).1)]
  exact Finset.sum_congr rfl fun u _ => (h u).2

theorem bcr_average_bounds (S : Set BKSpinGroup) (u : BKSpinGroup) :
    0 ≤ (K.average (S.indicator (fun _ => (1:ℂ))) u).re ∧
      (K.average (S.indicator (fun _ => (1:ℂ))) u).re ≤ 1 := by
  let L (g : BKSpinGroup) := K.F (bkSpinEntries g)
  let f := fun y x : BKSpinGroup => S.indicator (fun _ => (1:ℝ)) (y⁻¹*u*x) * (L y * L x)
  have he : K.average (S.indicator (fun _ => (1:ℂ))) u = ((∫ y, ∫ x, f y x ∂μ ∂μ : ℝ):ℂ) := by
    unfold SpinKernel.average
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : y⁻¹*u*x ∈ S <;> simp [f,L,h,SpinKernel.ψ]
  rw [he,Complex.ofReal_re]
  have hn (x) : 0 ≤ L x := K.nonneg _
  have hp (y x) : 0 ≤ f y x := mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (mul_nonneg (hn _) (hn _))
  have hb (y) : (∫ x, f y x ∂μ) ≤ L y := by
    by_cases hi : Integrable (f y) μ
    · have h := integral_mono hi (K.integrable.const_mul (L y)) (fun x =>
        show f y x ≤ L y * L x from mul_le_of_le_one_left (mul_nonneg (hn y) (hn x))
          (by by_cases hx : y⁻¹*u*x ∈ S <;> simp [hx]))
      rwa [integral_const_mul,K.mass,mul_one] at h
    rw [integral_undef hi]; exact hn _
  refine ⟨integral_nonneg (fun y => integral_nonneg (hp y)),?_⟩
  by_cases hi : Integrable (fun y => ∫ x, f y x ∂μ) μ
  · exact (integral_mono hi K.integrable hb).trans_eq K.mass
  rw [integral_undef hi]; exact zero_le_one

theorem bcr_small_radius (A : BisectorCartan)
    (hd : bisectorCriticalExponent (bkAppendixH3Subgroup 1) A < 2)
    (hp : 1 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 0 < R →
      ((spin_height_finite 1 R).toFinset.card : ℝ) ≤ B * R^2 := by
  let G := bkAppendixH3Subgroup 1
  let f (g : G) := Real.exp (-2*A.radial g.val)
  let S := {s : ℝ | Summable (fun g : G => Real.exp (-s * A.radial g.val))}
  have hne : S.Nonempty := by
    by_contra hn
    have h : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    change 1 < sInf S at hp
    rw [h, Real.sInf_empty] at hp
    linarith
  obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt hne hd
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun g => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) (A.radial_nonneg _))) hs
  refine ⟨∑' g, f g,tsum_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  intro R hR
  let J := (spin_height_finite 1 R).toFinset
  let e : ↥J ↪ G := ⟨fun g => ⟨g.val,((Set.Finite.mem_toFinset _).mp g.property).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : G => z.val) h)⟩
  have he (g : ↥J) : 1 ≤ f (e g) * R^2 := by
    have hr : bisectorFrobeniusSq g.val < R := ((Set.Finite.mem_toFinset _).mp g.property).2
    have hle := (Growth.radial_frobenius A g.val).1.trans hr.le
    change 1 ≤ Real.exp (-2*A.radial g.val) * R^2
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _),one_mul,
      two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => he g)
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← Finset.sum_map (f := f) (s := Finset.univ) (e := e)]
  exact hf.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

private theorem bcr_range_count (A : BisectorCartan) (x y : BisectorSphere)
    (r u : ℝ) {T : ℝ} (hT : 0 < T) :
    ((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u)
      bisectorFullArc T).ncard : ℝ) =
    ∑ g ∈ spinSignedRange ⊤ 1 T, (bisectorAmbientBall A (bisectorCap x r)
      (bisectorCap (sphereNeg y) u) T).indicator (fun _ => (1:ℝ)) g := by
  let B := bisectorAmbientBall A (bisectorCap x r) (bisectorCap (sphereNeg y) u) T
  have he : bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u)
      bisectorFullArc T = ↑((spinSignedRange ⊤ 1 T).filter (· ∈ B)) := by
    ext g
    rw [bisectorBall_fullArc_iff,Finset.mem_coe,Finset.mem_filter]
    have hc : sphereNeg ⁻¹' bisectorCap y u = bisectorCap (sphereNeg y) u := by
      ext z
      exact ⟨fun h => sphereNeg_cap h,fun h => by
        simpa [sphereNeg_invol] using (sphereNeg_cap (x := sphereNeg z) (y := sphereNeg y)
          (r := u) (by simpa [sphereNeg_invol] using h))⟩
    rw [hc]
    constructor
    · rintro ⟨hg,hb⟩
      refine ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hg,?_⟩,?_⟩,hb⟩
      · linarith [hb.2.2.2]
      · rw [spin_level_one] at hg
        obtain ⟨a,ha,rfl⟩ := hg
        exact ⟨⟨a,ha⟩,Subgroup.mem_top _,rfl⟩
    · rintro ⟨hg,hb⟩
      exact ⟨spin_signed_mem (Finset.mem_filter.mp hg).2,hb⟩
  rw [he,Set.ncard_coe_finset]
  simp [B,Set.indicator]

omit [μ.IsHaarMeasure] in
theorem bcr_average_constant (S : Set BKSpinGroup) (_hs : MeasurableSet S)
    (u : BKSpinGroup) (c : ℂ)
    (hc : ∀ y ∈ K.B, ∀ x ∈ K.B, S.indicator (fun _ => (1:ℂ)) (y⁻¹*u*x) = c) :
    K.average (S.indicator (fun _ => (1:ℂ))) u = c := by
  unfold SpinKernel.average
  have he (y x : BKSpinGroup) :
      S.indicator (fun _ => (1:ℂ)) (y⁻¹*u*x) * (K.ψ y*K.ψ x) = c * (K.ψ y*K.ψ x) := by
    by_cases h : K.ψ y*K.ψ x = 0
    · simp [h]
    rw [hc y (K.support _ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h))) x
      (K.support _ (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h)))]
  have hm : (∫ x, K.ψ x ∂μ) = 1 := by
    unfold SpinKernel.ψ
    rw [integral_complex_ofReal,K.mass,Complex.ofReal_one]
  simp_rw [he,integral_const_mul,hm,mul_one]
  rw [hm,mul_one]

/-- A smoothing inequality uniform in the two caps. The excluded inner ball
is charged once on each side, even when either shrunken cap is empty. -/
theorem bcr_sharp_sandwich (A : BisectorCartan) {T R ε : ℝ} (hT : 0 < T)
    (hR : 4 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1/4096) (hK : K.B = spinSmallBall ε)
    (x y : BisectorSphere) (r u : ℝ) :
    let S := fun d t => bisectorAmbientBall A (bisectorCap x (r+d))
      (bisectorCap (sphereNeg y) (u+d)) t
    let d := 600 * (ε + R⁻¹)
    let L := S (-d) ((1-80*ε)*T)
    let U := S d ((1+80*ε)*T)
    let N := ((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u)
      bisectorFullArc T).ncard : ℝ)
    let E := ((spin_height_finite 1 R).toFinset.card : ℝ)
    MeasurableSet L → MeasurableSet U →
    (∫ g in L, K.base.coefficient g ∂μ).re ≤ N + E ∧
      N ≤ (∫ g in U, K.base.coefficient g ∂μ).re + E := by
  intro S d L U N E hL hU
  let J := spinSignedRange ⊤ 1 T
  let I := (spin_height_finite 1 R).toFinset
  let e (g : BKSpinGroup) := if g ∈ I then (1:ℝ) else 0
  let B := bisectorAmbientBall A (bisectorCap x r) (bisectorCap (sphereNeg y) u) T
  let χ := B.indicator (fun _ => (1:ℝ))
  let av (Q : Set BKSpinGroup) (g : BKSpinGroup) :=
    (K.average (Q.indicator (fun _ => (1:ℂ))) g).re
  have he : ∑ g ∈ J, e g ≤ E := by
    change ∑ g ∈ J, (if g ∈ I then (1:ℝ) else 0) ≤ (I.card : ℝ)
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast Finset.card_le_card (show J.filter (· ∈ I) ⊆ I from
      fun _ h => (Finset.mem_filter.mp h).2)
  have he0 (g) : 0 ≤ e g := by unfold e; split <;> norm_num
  have hn : N = ∑ g ∈ J, χ g := bcr_range_count A x y r u hT
  have hL' (g) (hg : g ∈ L) : bisectorFrobeniusSq g < 2*T :=
    hg.2.2.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) hT.le)
  have hU' (g) (hg : g ∈ U) : bisectorFrobeniusSq g < 2*T :=
    hg.2.2.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) hT.le)
  have hpoint (g) (hg : g ∈ J) : av L g ≤ χ g + e g ∧ χ g ≤ av U g + e g := by
    have hlo : av L g ≤ 1 := (bcr_average_bounds K L g).2
    have hhi : 0 ≤ av U g := (bcr_average_bounds K U g).1
    by_cases h : R ≤ bisectorFrobeniusSq g
    · by_cases hb : g ∈ B
      · have h1 : av U g = 1 := by
          unfold av
          rw [bcr_average_constant K U hU g 1,Complex.one_re]
          intro v hv w hw
          rw [hK] at hv hw
          exact indicator_of_mem (bisectorAmbientBall_thick_upper A hε.le (by linarith)
            hR (spinSmallBall_inv hε.le hv) hw h hb) _
        rw [show χ g = 1 from indicator_of_mem hb _,h1]
        exact ⟨hlo.trans (le_add_of_nonneg_right (he0 g)),le_add_of_nonneg_right (he0 g)⟩
      · have h0 : av L g = 0 := by
          unfold av
          rw [bcr_average_constant K L hL g 0,Complex.zero_re]
          intro v hv w hw
          rw [hK] at hv hw
          apply indicator_of_notMem
          intro hmem
          apply hb
          apply bisectorAmbientBall_thick_lower A hε.le (by linarith) hR
            (spinSmallBall_inv hε.le hv) hw h
          simpa only [L,S,d,sub_eq_add_neg] using hmem
        rw [show χ g = 0 from indicator_of_notMem hb _,h0]
        exact ⟨le_add_of_nonneg_right (he0 g),add_nonneg hhi (he0 g)⟩
    have hmem : g ∈ I := (Set.Finite.mem_toFinset _).mpr
      ⟨spin_signed_mem (Finset.mem_filter.mp hg).2,lt_of_not_ge h⟩
    rw [show e g = 1 from ite_eq_left hmem]
    by_cases hb : g ∈ B
    · rw [show χ g = 1 from indicator_of_mem hb _]
      constructor <;> linarith
    rw [show χ g = 0 from indicator_of_notMem hb _]
    constructor <;> linarith
  rw [bcr_signed_ball_integral K hε hε' hK hL hL',
    bcr_signed_ball_integral K hε hε' hK hU hU',Complex.re_sum,Complex.re_sum,hn]
  constructor
  · have h := Finset.sum_le_sum (s := J) (fun g hg => (hpoint g hg).1)
    rw [Finset.sum_add_distrib] at h
    exact h.trans (add_le_add le_rfl he)
  · have h := Finset.sum_le_sum (s := J) (fun g hg => (hpoint g hg).2)
    rw [Finset.sum_add_distrib] at h
    exact h.trans (add_le_add le_rfl he)

end Kontorovich.ApollonianLocalGlobal
