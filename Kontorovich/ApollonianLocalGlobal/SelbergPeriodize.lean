module

public import Kontorovich.ApollonianLocalGlobal.RellichTiles
public import Kontorovich.ApollonianLocalGlobal.SelbergGapData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Compact Fourier tests for the positive-frequency weak equation in the
Selberg input to Appendix A. Only finitely many parabolic cosets meet
a fixed small box. Their translates unfold to one period strip. -/

@[expose] public section
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff MatrixGroups Pointwise Real Topology

def selbergModeSeed (N m : ℕ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (p.1 : ℂ)) * (φ p.2 : ℂ)

def selbergModePeriod (N m : ℕ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ∑' q : Quotient (gammaInfSetoid N),
    selbergModeSeed N m φ (mobiusAct (cosetRep N q : SL(2,ℤ)) p)

theorem selbergModeSeed_smooth (N m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (selbergModeSeed N m φ) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (φ p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)
  exact ((contDiff_const.mul h1).cexp).mul h2

theorem selbergModeSeed_periodic (N m : ℕ) [NeZero N] (φ : ℝ → ℝ) (τ : gammaInfPlus N) (z : ℍ) :
    selbergModeSeed N m φ (ofUHP ((τ : SL(2,ℤ)) • z)) = selbergModeSeed N m φ (ofUHP z) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp τ.2
  have he : (((τ : SL(2,ℤ)) • z : ℍ) : ℂ) = (z : ℂ) + ((N : ℤ) * k : ℤ) := by
    rw [← hk, ← zpow_mul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.coe_T_zpow, -map_zpow]
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [UpperHalfPlane.coe_re, Complex.add_re, Complex.intCast_re] at hr
  simp only [UpperHalfPlane.coe_im, Complex.add_im, Complex.intCast_im, add_zero] at hi
  simp only [selbergModeSeed, ofUHP, hr, hi]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha : 2 * Real.pi * Complex.I * ((m : ℂ) / N) * ((z.re + (((N : ℤ) * k : ℤ) : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((m : ℂ) / N) * (z.re : ℂ) +
        (((m : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hn]
  rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma selbergMode_range {φ : ℝ → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ ∀ y, φ y ≠ 0 → y ∈ Icc a b := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a, ha, hlo⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨b, hb, hhi⟩ := hc.exists_isMaxOn hn continuousOn_id
    exact ⟨a,b,hs ha, fun y hy => ⟨hlo (subset_tsupport φ hy), hhi (subset_tsupport φ hy)⟩⟩
  · exact ⟨1,1,one_pos,fun y hy => (hn ⟨y,subset_tsupport φ hy⟩).elim⟩

private lemma selbergMode_row_bound {a l u X : ℝ} (ha : 0 < a) (hl : 0 < l)
    {p : ℝ × ℝ} (hx : |p.1| ≤ X) (hy : l ≤ p.2) (hy' : p.2 ≤ u)
    {g : SL(2,ℤ)} (hg : a ≤ (mobiusAct g p).2) :
    |(g 1 0 : ℝ)| ≤ (u/a)/l^2 + 1 ∧ |(g 1 1 : ℝ)| ≤ u/a + 1 + ((u/a)/l^2 + 1)*X := by
  let c : ℝ := g 1 0
  let d : ℝ := g 1 1
  have hdpos : 0 < mobiusDenom g p := by
    have hn : mobiusDenom g p ≠ 0 := by
      intro hzero
      change a ≤ p.2 / mobiusDenom g p at hg
      rw [hzero, div_zero] at hg
      exact ha.not_ge hg
    exact lt_of_le_of_ne (by unfold mobiusDenom; positivity) (Ne.symm hn)
  have he : (c*p.1+d)^2 + (c*p.2)^2 ≤ u/a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact ((le_div_iff₀ hdpos).mp hg).trans hy'
  have hc : c^2 ≤ (u/a)/l^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    calc c^2 * l^2 ≤ c^2 * p.2^2 := by gcongr
         _ = (c*p.2)^2 := by ring
         _ ≤ u/a := (le_add_of_nonneg_left (sq_nonneg _)).trans he
  have hc' : |c| ≤ (u/a)/l^2 + 1 := by nlinarith [sq_abs c]
  have hd : |c*p.1+d| ≤ u/a + 1 := by nlinarith [sq_abs (c*p.1+d), sq_nonneg (c*p.2)]
  have he' := abs_sub (c*p.1+d) (c*p.1)
  rw [add_sub_cancel_left, abs_mul] at he'
  exact ⟨hc', he'.trans (add_le_add hd (mul_le_mul hc' hx (abs_nonneg _) ((abs_nonneg _).trans hc')))⟩

theorem selbergModePeriod_finite (N m : ℕ) {φ : ℝ → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ upperHalfPlaneSet) :
    ∃ (U : Set (ℝ × ℝ)) (F : Finset (Quotient (gammaInfSetoid N))),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ upperHalfPlaneSet ∧ ∀ p ∈ U, ∀ q ∉ F,
        selbergModeSeed N m φ (mobiusAct (cosetRep N q : SL(2,ℤ)) p) = 0 := by
  obtain ⟨a,b,ha,hbounds⟩ := selbergMode_range hc hs
  have hy : 0 < p₀.2 := hp₀
  let C := (2*p₀.2/a)/(p₀.2/2)^2 + 1
  let D := 2*p₀.2/a + 1 + C*(|p₀.1|+1)
  let row : Quotient (gammaInfSetoid N) → ℤ × ℤ := fun q =>
    ((cosetRep N q : SL(2,ℤ)) 1 0, (cosetRep N q : SL(2,ℤ)) 1 1)
  have hi : Function.Injective row := by
    intro q r h
    apply gammaInfSetoid_bottom_row_injective N
    rw [← Quotient.out_eq q, ← Quotient.out_eq r]
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hfin := ((finite_Icc (-⌈C⌉ : ℤ) ⌈C⌉).prod (finite_Icc (-⌈D⌉ : ℤ) ⌈D⌉)).preimage hi.injOn
  refine ⟨Ioo (p₀.1-1) (p₀.1+1) ×ˢ Ioo (p₀.2/2) (2*p₀.2), hfin.toFinset,
    isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩,
    fun p hp => by show 0 < p.2; linarith [hp.2.1], ?_⟩
  intro p hp q hq
  by_contra hn
  have hne : φ (mobiusAct (cosetRep N q : SL(2,ℤ)) p).2 ≠ 0 := by
    intro he
    exact hn (by simp [selbergModeSeed,he])
  have hx : |p.1| ≤ |p₀.1| + 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1.1,hp.1.2,neg_abs_le p₀.1,le_abs_self p₀.1]
  obtain ⟨h1,h2⟩ := selbergMode_row_bound ha (half_pos hy) hx hp.2.1.le hp.2.2.le (hbounds _ hne).1
  apply hq
  rw [hfin.mem_toFinset]
  have hi' {x : ℤ} {R : ℝ} (hx : |(x : ℝ)| ≤ R) : x ∈ Icc (-⌈R⌉ : ℤ) ⌈R⌉ := by
    exact abs_le.mp (by exact_mod_cast hx.trans (Int.le_ceil R))
  exact ⟨hi' h1,hi' h2⟩

private lemma selbergModePeriod_smooth (N m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ContDiffOn ℝ ∞ (selbergModePeriod N m φ) upperHalfPlaneSet := by
  intro x hx
  obtain ⟨U,F,ho,hxU,hsub,hfin⟩ := selbergModePeriod_finite N m hc hs hx
  have hsum : ContDiffOn ℝ ∞ (fun p => ∑ q ∈ F,
      selbergModeSeed N m φ (mobiusAct (cosetRep N q : SL(2,ℤ)) p)) U :=
    ContDiffOn.sum fun q _ => (selbergModeSeed_smooth N m hφ).comp_contDiffOn
      ((mobiusAct_contDiff _).mono hsub)
  have heq : EqOn (selbergModePeriod N m φ) (fun p => ∑ q ∈ F,
      selbergModeSeed N m φ (mobiusAct (cosetRep N q : SL(2,ℤ)) p)) U :=
    fun p hp => tsum_eq_sum (hfin p hp)
  exact ((hsum.congr heq).contDiffAt (ho.mem_nhds hxU)).contDiffWithinAt

private lemma selbergModePeriod_invariant (N m : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N)
    (p : ℝ × ℝ) (hp : p ∈ upperHalfPlaneSet) :
    selbergModePeriod N m φ (mobiusAct γ p) = selbergModePeriod N m φ p := by
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  let δ : CongruenceSubgroup.Gamma N := ⟨γ,hγ⟩
  let e : Quotient (gammaInfSetoid N) ≃ Quotient (gammaInfSetoid N) :=
    { toFun := Quotient.map (fun α => α * δ) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ)
        rw [hk, mul_assoc])
      invFun := Quotient.map (fun α => α * δ⁻¹) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ⁻¹ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ⁻¹)
        rw [hk, mul_assoc])
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | h α => simp [Quotient.map_mk]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | h α => simp [Quotient.map_mk] }
  change selbergModePeriod N m φ (mobiusAct γ (ofUHP z)) = selbergModePeriod N m φ (ofUHP z)
  rw [mobiusAct_ofUHP, selbergModePeriod, selbergModePeriod, ← e.tsum_eq (fun q =>
      selbergModeSeed N m φ (mobiusAct (cosetRep N q : SL(2,ℤ)) (ofUHP z)))]
  refine tsum_congr fun q => ?_
  have hq : Quotient.mk (gammaInfSetoid N) (cosetRep N q * δ) = e q := by
    change e (Quotient.mk (gammaInfSetoid N) q.out) = e q
    rw [Quotient.out_eq]
  obtain ⟨k,hk⟩ := (show (gammaInfSetoid N).r (cosetRep N q * δ) (cosetRep N (e q)) from
    Quotient.exact (hq.trans (Quotient.out_eq (e q)).symm))
  change (cosetRep N q : SL(2,ℤ)) * γ = _ at hk
  rw [mobiusAct_ofUHP, mobiusAct_ofUHP, ← mul_smul, hk, mul_smul]
  exact selbergModeSeed_periodic N m φ
    ⟨ModularGroup.T ^ ((N : ℤ)*k), by rw [zpow_mul]; exact Subgroup.zpow_mem_zpowers _ k⟩ _

private lemma selbergModePeriod_cusp (N m : ℕ) {φ : ℝ → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ g : SL(2,ℤ), ∀ p : ℝ × ℝ, R ≤ p.2 →
      selbergModePeriod N m φ (mobiusAct g p) = 0 := by
  obtain ⟨a,b,ha,hbounds⟩ := selbergMode_range hc hs
  refine ⟨max b a⁻¹ + 1, by linarith [le_max_right b a⁻¹, inv_pos.mpr ha], ?_⟩
  intro g p hp
  have hbig : a⁻¹ < p.2 := by linarith [le_max_right b a⁻¹]
  have hpos : 0 < p.2 := (inv_pos.mpr ha).trans hbig
  let z : ℍ := ⟨⟨p.1,p.2⟩,hpos⟩
  change selbergModePeriod N m φ (mobiusAct g (ofUHP z)) = 0
  rw [mobiusAct_ofUHP]
  rw [selbergModePeriod]
  refine (tsum_eq_sum (s := ∅) ?_).trans (by simp)
  intro q _
  rw [mobiusAct_ofUHP, ← mul_smul, ← mobiusAct_ofUHP]
  let M := (cosetRep N q : SL(2,ℤ)) * g
  have hz : φ (mobiusAct M p).2 = 0 := by
    by_contra hn
    obtain ⟨hlo,hhi⟩ := hbounds _ hn
    by_cases h : M 1 0 = 0
    · have hdet := M.property
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
      have hw : (mobiusAct M p).2 = p.2 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
          simp [mobiusAct,mobiusDenom,h,hw]
      linarith [le_max_left b a⁻¹]
    · have hc1 : (1 : ℝ) ≤ |(M 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have hc2 : (1 : ℝ) ≤ (M 1 0 : ℝ)^2 := by nlinarith [sq_abs (M 1 0 : ℝ)]
      have hd : p.2 ^ 2 ≤ mobiusDenom M p := by
        unfold mobiusDenom
        rw [mul_pow (M 1 0 : ℝ) p.2]
        exact (le_mul_of_one_le_left (sq_nonneg _) hc2).trans (le_add_of_nonneg_left (sq_nonneg _))
      have ht : a * mobiusDenom M p ≤ p.2 := (le_div_iff₀ ((sq_pos_of_pos hpos).trans_le hd)).mp hlo
      have ht' : 1 < p.2 * a := (div_lt_iff₀ ha).mp (by rwa [one_div])
      nlinarith [mul_le_mul_of_nonneg_left hd ha.le, mul_lt_mul_of_pos_right ht' hpos]
  change selbergModeSeed N m φ (mobiusAct M p) = 0
  rw [selbergModeSeed,hz,Complex.ofReal_zero,mul_zero]

theorem selbergModeSeed_integrable (N m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    IntegrableOn (fun z : ℍ => selbergModeSeed N m φ (ofUHP z)) (stripSet N) volume := by
  obtain ⟨a,b,ha,hbounds⟩ := selbergMode_range hc hs
  let s := Icc (0:ℝ) N ×ˢ Icc a b
  let g (p : s) : ℍ := ⟨⟨p.val.1,p.val.2⟩, ha.trans_le p.property.2.1⟩
  have hgc : Continuous g := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hK := isCompact_range hgc
  let f (z : ℍ) := selbergModeSeed N m φ (ofUHP z)
  have hcont : Continuous f := (selbergModeSeed_smooth N m hφ).continuous.comp
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
  have hi := hcont.continuousOn.integrableOn_compact (μ := volume) hK
  apply (hi.integrable_indicator hK.measurableSet).integrableOn.congr_fun _ (measurableSet_stripSet N)
  intro z hz
  change (range g).indicator f z = f z
  by_cases hn : φ z.im = 0
  · have hf : f z = 0 := by simp [f,selbergModeSeed,ofUHP,hn]
    simp [Set.indicator,hf]
  · have hm : z ∈ range g := by
      refine ⟨⟨ofUHP z,⟨⟨hz.1.le,hz.2⟩, hbounds _ hn⟩⟩,?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext <;> rfl
    exact Set.indicator_of_mem hm _

private lemma selbergModeSeed_period_integral {N m : ℕ} [NeZero N] (hm : 1 ≤ m) :
    (∫ x in Ioc (0:ℝ) N, Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (x : ℂ))) = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I * ((m : ℂ) / N)
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (div_ne_zero hm' hn)
  have he : c * (N : ℂ) = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [c]; push_cast; field_simp [hn]
  change (∫ x in Ioc (0:ℝ) N, Complex.exp (c * (x : ℂ))) = 0
  rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N), integral_exp_mul_complex hc]; erw [he, Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem selbergModePeriod_zero {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    (∫ z in fundDom N, selbergModePeriod N m φ (ofUHP z) ∂volume) = 0 := by
  let ψ := fun z : ℍ => selbergModeSeed N m φ (ofUHP z)
  have hmeas : Measurable ψ :=
    ((selbergModeSeed_smooth N m hφ).continuous.comp
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)).measurable
  have hi : IntegrableOn ψ (stripSet N) volume := selbergModeSeed_integrable N m hφ hc hs
  have hp (z : ℍ) : selbergModePeriod N m φ (ofUHP z) =
      ∑' q : Quotient (gammaInfSetoid N), ψ ((cosetRep N q : SL(2,ℤ)) • z) :=
    tsum_congr fun q => by rw [mobiusAct_ofUHP]
  simp_rw [hp]
  rw [integral_fundDom_tsum_eq_strip h4 hmeas (selbergModeSeed_periodic N m φ) hi,
    integral_stripSet_eq_iterated ψ hi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hy' : 0 < y := hy
  simp only [hy',dite_true]
  change (∫ x in Ioc (0:ℝ) N, Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (x : ℂ)) *
    (φ y : ℂ) / (y : ℂ)^2) = 0
  rw [integral_div, integral_mul_const, selbergModeSeed_period_integral hm, zero_mul, zero_div]

/-- The nonzero frequency gives mean zero. Compact support in height
ensures simultaneous cusp cutoff for all translates. -/
theorem selbergModePeriod_test {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    IsTestFn N (selbergModePeriod N m φ) := by
  exact ⟨selbergModePeriod_smooth N m hφ hc hs, selbergModePeriod_invariant N m φ,
    selbergModePeriod_cusp N m hc hs, selbergModePeriod_zero h4 hm hφ hc hs⟩

end Kontorovich.ApollonianLocalGlobal
