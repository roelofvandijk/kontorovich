module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeMass
public import Kontorovich.ApollonianLocalGlobal.SelbergSeedGreen
import Mathlib.Tactic
import Mathlib.Analysis.Distribution.TestFunction

/-! Unfold the weak Laplacian on compactly supported Fourier tests. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace MatrixGroups

lemma selbergMode_box {φ : ℝ → ℝ} (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a, ha, hlo⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨b, hb, hhi⟩ := hc.exists_isMaxOn hn continuousOn_id
    have ha' : 0 < a := hs ha
    have hab : a ≤ b := hlo hb
    refine ⟨a/2,b+1,by linarith,by linarith,fun y hy => ?_⟩
    have : a ≤ y := hlo hy
    have : y ≤ b := hhi hy
    constructor <;> linarith
  exact ⟨1,2,one_pos,by norm_num,fun y hy => (hn ⟨y,hy⟩).elim⟩

lemma selbergMode_restrict {N : ℕ} {a b : ℝ} (ha : 0 < a)
    (F : ℍ → ℂ) (hF : IntegrableOn F (stripSet N) volume)
    (G : ℝ → ℝ → ℂ)
    (he : ∀ x y, ∀ hy : 0 < y, F ⟨⟨x,y⟩,hy⟩ / (y : ℂ)^2 = G x y)
    (hz : ∀ x y, y ∉ Ioc a b → G x y = 0) :
    (∫ z in stripSet N, F z ∂volume) =
      ∫ y in Ioc a b, ∫ x in Ioc (0 : ℝ) N, G x y := by
  rw [integral_stripSet_eq_iterated F hF]
  trans ∫ y in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) N, G x y
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp only [dite_eq_left (show 0 < y from hy), he]
  have hzero (y : ℝ) (hy : y ∉ Ioc a b) :
      (∫ x in Ioc (0 : ℝ) N, G x y) = 0 := by
    simp [fun x => hz x y hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hzero y fun h => hy (ha.trans h.1))

lemma selbergMode_period_v {N : ℕ} {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ∀ y : ℝ, 0 < y → v (N,y) = v (0,y) := by
  let g : SL(2, ℤ) := ⟨!![1, (N:ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [g]
  intro y hy
  simpa [mobiusAct,mobiusDenom,g] using hv.2.1 g hg (0,y) hy

theorem selbergMode_green_strip {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    let a := 2 * Real.pi * ((m : ℝ) / N)
    (∫ z in stripSet N, hypGradInner (selbergModeSeed N m φ) v (ofUHP z) ∂volume) =
      ∫ z in stripSet N, star (selbergModeSeed N m (selbergModeLap a φ) (ofUHP z)) *
        v (ofUHP z) ∂volume := by
  intro a
  let c := 2 * Real.pi * Complex.I * ((m : ℂ) / N)
  let E := fun x : ℝ => Complex.exp (c * (x : ℂ))
  let S := selbergModeSeed N m φ
  obtain ⟨l,r,hl,hlr,hr⟩ := selbergMode_box hc hs
  have hd (y : ℝ) (hy : y ∉ Ioo l r) : deriv φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hr (tsupport_deriv_subset h)))
  have hp : Complex.exp (c * ((N : ℝ) : ℂ)) = 1 := by
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have he : c * ((N : ℝ) : ℂ) = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; field_simp [hn]
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  have hc2 : -(c ^ 2) = (a : ℂ)^2 := by
    dsimp [c,a]
    push_cast
    simp only [mul_pow, Complex.I_sq]
    ring
  have hi := (selberg_seed_mass_test h4 hm (selbergModeLap_smooth a hφ)
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (selbergModeLap_support a φ))
    ((selbergModeLap_support a φ).trans hs) hv).1
  have hz (y : ℝ) (hy : y ∉ Ioc l r) : y ∉ Ioo l r :=
    fun h => hy ⟨h.1,h.2.le⟩
  trans ∫ y in Ioc l r, ∫ x in Ioc (0 : ℝ) N,
      star (partialX S (x,y)) * partialX v (x,y) + star (partialY S (x,y)) * partialY v (x,y)
  · refine selbergMode_restrict hl _ (selbergMode_gradient_integrable m hφ hc hs hv) _ ?_ ?_
    · intro x y hy
      change ((y ^ 2 : ℝ) : ℂ) * _ / (y : ℂ)^2 = _
      (rw [Complex.ofReal_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))]; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); (expose_names;
                                                                                                                                                                                                                                    exact
                                                                                                                                                                                                                                      (add_left_inj
                                                                                                                                                                                                                                            ((starRingEnd ℂ)
                                                                                                                                                                                                                                                (partialY (selbergModeSeed N m φ) (ofUHP { coe := { re := x, im := y }, coe_im_pos := hy })) *
                                                                                                                                                                                                                                              partialY v (ofUHP { coe := { re := x, im := y }, coe_im_pos := hy }))).mpr
                                                                                                                                                                                                                                        rfl))
    · intro x y hy
      have h := selberg_seed_partials c hφ x y
      change partialX S (x,y) = _ ∧ partialY S (x,y) = _ at h
      simp [h.1,h.2,hd y (hz y hy), image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from fun h => hz y hy (hr h))]
  refine (selberg_seed_green (Nat.cast_nonneg N) hl hlr c hp hφ
    (hd l (by simp)) (hd r (by simp)) hv.1 (selbergMode_period_v hv)).trans ?_
  symm
  refine selbergMode_restrict hl _ hi _ ?_ ?_
  · intro x y hy
    change star (E x * ((selbergModeLap a φ y : ℝ) : ℂ)) * v (x,y) / (y : ℂ)^2 =
      star (E x * (-(c^2) * (φ y : ℂ) - ((deriv (deriv φ) y : ℝ) : ℂ))) * v (x,y)
    rw [hc2]
    simp only [selbergModeLap, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      star_mul, star_sub, star_pow, Complex.star_def, Complex.conj_ofReal]
    have hn := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp
  · intro x y hy
    have hn : y ∉ tsupport φ := fun h => hz y hy (hr h)
    have hdd : y ∉ tsupport (deriv (deriv φ)) :=
      fun h => hn (tsupport_deriv_subset (tsupport_deriv_subset h))
    simp [image_eq_zero_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hdd]

theorem selbergMode_variation {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {lam : ℝ} (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    let a := 2 * Real.pi * ((m : ℝ) / N)
    let U := fun y : ℝ => ∫ x in Ioc (0 : ℝ) N,
      (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))
    (∫ y in Ioi (0 : ℝ), ((selbergModeLap a φ y / y ^ 2 : ℝ) : ℂ) * U y) =
      (lam : ℂ) * ∫ y in Ioi (0 : ℝ), ((φ y / y ^ 2 : ℝ) : ℂ) * U y := by
  intro a U
  have hp := selbergModeLap_smooth a hφ
  have hcp : HasCompactSupport (selbergModeLap a φ) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (selbergModeLap_support a φ)
  have hsp := (selbergModeLap_support a φ).trans hs
  let X := embedTest N _ (selbergModePeriod_test h4 hm hφ hc hs)
  let Y := embedTest N _ (selbergModePeriod_test h4 hm hp hcp hsp)
  let K := {v : AmbH N | ⟪X 1,v 1⟫_ℂ + ⟪X 2,v 2⟫_ℂ = ⟪Y 0,v 0⟫_ℂ}
  have hK : IsClosed K := isClosed_eq
    ((continuous_const.inner (PiLp.continuous_apply 2 _ 1)).add
      (continuous_const.inner (PiLp.continuous_apply 2 _ 2)))
    (continuous_const.inner (PiLp.continuous_apply 2 _ 0))
  have ht : (testSubmodule N : Set (AmbH N)) ⊆ K := by
    rintro _ ⟨v,hv,rfl⟩
    exact (selbergMode_gradient_inner h4 hm hφ hc hs hv).trans
      ((selbergMode_green_strip h4 hm hφ hc hs hv).trans
        (selberg_seed_mass_test h4 hm hp hcp hsp hv).2.symm)
  have hh : ⟪X 1,u.1 1⟫_ℂ + ⟪X 2,u.1 2⟫_ℂ = ⟪Y 0,u.1 0⟫_ℂ := closure_minimal ht hK u.2
  exact ((selbergMode_mass_inner h4 hm hp hcp hsp u).trans
    (selbergMode_mass_fourier h4 m hp hcp hsp u)).symm.trans
    (hh.symm.trans ((selberg_minimizer_test hray hu (selbergModePeriod_test h4 hm hφ hc hs)).trans
      (congrArg (fun z : ℂ => (lam : ℂ) * z) ((selbergMode_mass_inner h4 hm hφ hc hs u).trans
        (selbergMode_mass_fourier h4 m hφ hc hs u)))))

theorem selbergMode_distribution {a lam : ℝ} {U : ℝ → ℂ}
    (hU : LocallyIntegrableOn U (Ioi 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (h : (∫ y in Ioi (0 : ℝ), ((selbergModeLap a φ y / y ^ 2 : ℝ) : ℂ) * U y) =
      (lam : ℂ) * ∫ y in Ioi (0 : ℝ), ((φ y / y ^ 2 : ℝ) : ℂ) * U y) :
    (∫ y, deriv (deriv φ) y • U y) =
      ∫ y, φ y • (((a ^ 2 - lam / y ^ 2 : ℝ) : ℂ) * U y) := by
  have hp := selbergModeLap_smooth a hφ
  have hcp : HasCompactSupport (selbergModeLap a φ) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (selbergModeLap_support a φ)
  have hsp := (selbergModeLap_support a φ).trans hs
  let W := fun y : ℝ => ((1 / y^2 : ℝ) : ℂ) * U y
  have hq : ContinuousOn (fun y : ℝ => ((1 / y^2 : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div
      (continuousOn_id.pow 2) (fun y hy => pow_ne_zero _ (show 0 < y from hy).ne'))
  have hw : LocallyIntegrableOn W (Ioi 0) := hU.continuousOn_mul hq isOpen_Ioi.isLocallyClosed
  have hi (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (hgs : tsupport g ⊆ Ioi 0) : IntegrableOn (fun y => ((g y / y^2 : ℝ) : ℂ) * U y) (Ioi 0) := by
    have hh : Integrable (fun y => g y • W y) := TestFunction.integrable_smul
      (Ω := ⟨Ioi 0,isOpen_Ioi⟩) ⟨g,hg,hgc,hgs⟩ hw
    convert hh.integrableOn (s := Ioi 0) using 1
    ext y : 1
    simp [W,Complex.real_smul, div_eq_mul_inv,mul_assoc]
  have hdd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hd : Integrable (fun y => deriv (deriv φ) y • U y) := TestFunction.integrable_smul
    (Ω := ⟨Ioi 0,isOpen_Ioi⟩) ⟨_,hdd,hc.deriv.deriv,
      tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs)⟩ hU
  have hz (y : ℝ) (hy : y ∉ Ioi (0 : ℝ)) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
  have hz' (y : ℝ) (hy : y ∉ Ioi (0 : ℝ)) : deriv (deriv φ) y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs (tsupport_deriv_subset (tsupport_deriv_subset h))))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (f := fun y => deriv (deriv φ) y • U y) (fun y hy => by simp [hz' y hy]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (f := fun y => φ y • (((a^2-lam/y^2:ℝ):ℂ)*U y)) (fun y hy => by simp [hz y hy])]
  rw [← integral_const_mul] at h
  have he := sub_eq_zero.mpr h
  rw [← integral_sub (hi _ hp hcp hsp) ((hi _ hφ hc hs).const_mul (lam : ℂ))] at he
  rw [← add_zero (∫ y in Ioi (0:ℝ), deriv (deriv φ) y • U y), ← he]; erw [← integral_add hd.integrableOn ((hi _ hp hcp hsp).sub ((hi _ hφ hc hs).const_mul (lam : ℂ)))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hn := Complex.ofReal_ne_zero.mpr (show 0 < y from hy).ne'
  simp only [selbergModeLap,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub]
  ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); field_simp; ring)

end Kontorovich.ApollonianLocalGlobal
