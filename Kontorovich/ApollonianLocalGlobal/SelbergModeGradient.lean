module
public import Kontorovich.ApollonianLocalGlobal.SelbergPeriodize

public import Kontorovich.ApollonianLocalGlobal.RellichTiles
public import Kontorovich.ApollonianLocalGlobal.SelbergGapData
public import Kontorovich.ApollonianLocalGlobal.SelbergGapMode
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! Selberg's Fourier test. The complex hyperbolic Dirichlet pairing
is invariant under the Möbius chart. Local finiteness permits differentiation
before unfolding the test to the full period strip. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Topology

private lemma modeGrad_translate {N : ℕ} {u v : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : IsTestFn N v) (g : CongruenceSubgroup.Gamma N)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    hypGradInner u v (mobiusAct g.val p) =
      hypGradInner (fun x => u (mobiusAct g.val x)) v p := by
  have hp' := mobiusAct_mem_uhp g.val hp
  have hu' := hu.differentiable (by simp) (mobiusAct g.val p)
  have hv' := (hv.1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds hp')
  rw [hypGradInner_comp_mobius g.val u v hp hu' hv']
  have he : (fun x => v (mobiusAct g.val x)) =ᶠ[𝓝 p] v :=
    Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds hp) (hv.2.1 g.val g.property)
  unfold hypGradInner partialX partialY
  rw [he.fderiv_eq]

private lemma modeGrad_sum {ι : Type*} (f : ι → ℝ × ℝ → ℂ)
    (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hd : ∀ i, DifferentiableAt ℝ (f i) p) (S : Finset ι)
    (hl : ∀ᶠ x in 𝓝 p, ∀ i ∉ S, f i x = 0) :
    hypGradInner (fun x => ∑' i, f i x) v p = ∑' i, hypGradInner (f i) v p := by
  have he : (fun x => ∑' i, f i x) =ᶠ[𝓝 p] (fun x => ∑ i ∈ S, f i x) :=
    hl.mono fun _ hx => tsum_eq_sum hx
  have hz (i) (hi : i ∉ S) : hypGradInner (f i) v p = 0 := by
    have hfi : f i =ᶠ[𝓝 p] (fun _ => 0) := hl.mono fun _ hx => hx i hi
    unfold hypGradInner partialX partialY
    rw [hfi.fderiv_eq]
    simp
  rw [tsum_eq_sum hz]
  unfold hypGradInner partialX partialY
  rw [he.fderiv_eq, fderiv_fun_sum (fun i (_ : i ∈ S) => hd i)]
  simp only [sum_apply, star_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum]

private lemma modeGrad_pointwise {N : ℕ} {u v : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : IsTestFn N v)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet)
    (hl : ∃ (U : Set (ℝ × ℝ)) (F : Finset (Quotient (gammaInfSetoid N))),
      IsOpen U ∧ p ∈ U ∧ U ⊆ upperHalfPlaneSet ∧
        ∀ x ∈ U, ∀ q ∉ F, u (mobiusAct (cosetRep N q).val x) = 0) :
    hypGradInner (fun x => ∑' q, u (mobiusAct (cosetRep N q).val x)) v p =
      ∑' q, hypGradInner u v (mobiusAct (cosetRep N q).val p) := by
  obtain ⟨U, F, hU, hpU, _, hF⟩ := hl
  have hd (q : Quotient (gammaInfSetoid N)) :
      DifferentiableAt ℝ (fun x => u (mobiusAct (cosetRep N q).val x)) p :=
    (hu.differentiable (by simp) _).comp p
      (((mobiusAct_contDiff _).differentiableOn (by simp)).differentiableAt
        (isOpen_uhp_local.mem_nhds hp))
  rw [modeGrad_sum (fun q x => u (mobiusAct (cosetRep N q).val x)) v p hd F
    (Filter.eventually_of_mem (hU.mem_nhds hpU) hF)]
  exact tsum_congr fun q => (modeGrad_translate hu hv (cosetRep N q) hp).symm

lemma modeGrad_cont {u v : ℝ × ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u upperHalfPlaneSet) (hv : ContDiffOn ℝ ∞ v upperHalfPlaneSet) :
    Continuous (fun z : ℍ => hypGradInner u v (ofUHP z)) := by
  have hd {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet)
      (w : ℝ × ℝ) : Continuous (fun z : ℍ => fderiv ℝ f (ofUHP z) w) :=
    ((hf.continuousOn_fderiv_of_isOpen isOpen_uhp_local (by simp)).clm_apply
      continuousOn_const).comp_continuous (continuous_re.prodMk continuous_im) ofUHP_mem_uhp
  exact (Complex.continuous_ofReal.comp (continuous_im.pow 2)).mul
    (((hd hu (1,0)).star.mul (hd hv (1,0))).add ((hd hu (0,1)).star.mul (hd hv (0,1))))

private lemma modeGrad_periodic {N : ℕ} {u v : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : IsTestFn N v)
    (hper : ∀ τ : gammaInfPlus N, ∀ z : ℍ, u (ofUHP (τ.val • z)) = u (ofUHP z))
    (τ : gammaInfPlus N) (z : ℍ) :
    hypGradInner u v (ofUHP (τ.val • z)) = hypGradInner u v (ofUHP z) := by
  let g : CongruenceSubgroup.Gamma N := ⟨τ.val, gammaInfPlus_le_gamma N τ.2⟩
  rw [← mobiusAct_ofUHP, modeGrad_translate hu hv g (ofUHP_mem_uhp z)]
  have he : (fun x => u (mobiusAct g.val x)) =ᶠ[𝓝 (ofUHP z)] u := by
    refine Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z)) fun p hp => ?_
    let w : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    change u (mobiusAct τ.val (ofUHP w)) = u (ofUHP w)
    rw [mobiusAct_ofUHP, hper]
  unfold hypGradInner partialX partialY
  rw [he.fderiv_eq]

lemma modeGrad_int {N : ℕ} {u v : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : IsTestFn N v)
    {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (hzero : ∀ p : ℝ × ℝ, p.2 ∉ S → u p = 0) :
    IntegrableOn (fun z : ℍ => hypGradInner u v (ofUHP z)) (stripSet N) volume := by
  let K := Icc (0 : ℝ) N ×ˢ S
  let g (p : K) : ℍ := ⟨⟨p.val.1,p.val.2⟩, hs p.property.2⟩
  have hgc : Continuous g := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hS)
  have hK : IsCompact (range g) := isCompact_range hgc
  let F (z : ℍ) := hypGradInner u v (ofUHP z)
  have hF : Continuous F := modeGrad_cont hu.contDiffOn hv.1
  have hi := (hF.continuousOn.integrableOn_compact (μ := volume) hK).integrable_indicator hK.measurableSet
  refine hi.integrableOn.congr_fun ?_ (measurableSet_stripSet N)
  intro z hz
  by_cases h : z.im ∈ S
  · have hm : z ∈ range g := ⟨⟨ofUHP z, ⟨⟨hz.1.le, hz.2⟩, h⟩⟩, rfl⟩
    simp [hm, F]
  · have he : u =ᶠ[𝓝 (ofUHP z)] (fun _ => 0) :=
      Filter.eventually_of_mem ((hS.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show ofUHP z ∈ Prod.snd ⁻¹' Sᶜ from h)) fun p hp => hzero p hp
    have hz0 : F z = 0 := by
      unfold F hypGradInner partialX partialY
      rw [he.fderiv_eq]
      simp
    change _ = F z
    by_cases hz' : z ∈ range g <;> simp [hz', hz0]

theorem selberg_gradient_inner {N : ℕ} [NeZero N] {u v : ℝ × ℝ → ℂ}
    (hu : IsTestFn N u) (hv : IsTestFn N v) :
    ⟪(embedTest N u hu) 1, (embedTest N v hv) 1⟫_ℂ +
      ⟪(embedTest N u hu) 2, (embedTest N v hv) 2⟫_ℂ =
        ∫ z in fundDom N, hypGradInner u v (ofUHP z) ∂volume := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)
      (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hu).2.1, MemLp.coeFn_toLp (isTestFn_memLp hu).2.2,
    MemLp.coeFn_toLp (isTestFn_memLp hv).2.1, MemLp.coeFn_toLp (isTestFn_memLp hv).2.2]
    with z hux huy hvx hvy
  change ⟪((isTestFn_memLp hu).2.1.toLp _) z, ((isTestFn_memLp hv).2.1.toLp _) z⟫_ℂ +
    ⟪((isTestFn_memLp hu).2.2.toLp _) z, ((isTestFn_memLp hv).2.2.toLp _) z⟫_ℂ = _
  rw [hux, huy, hvx, hvy, RCLike.inner_apply', RCLike.inner_apply']
  simp only [hypGradInner, ofUHP, RCLike.star_def, Complex.ofReal_pow]
  · simp; field_simp

lemma modeGrad_mass_integrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (u : Lp ℂ 2 (hypMeas N)) {f : ℍ → ℂ} (hf : Continuous f)
    {S : Set ℝ} (hS : IsCompact S) (hs : S ⊆ Ioi 0)
    (hzero : ∀ z : ℍ, z.im ∉ S → f z = 0) :
    IntegrableOn (fun z : ℍ => star (f z) * extendGamma N u z) (stripSet N) volume := by
  let K := Icc (0 : ℝ) N ×ˢ S
  let g (p : K) : ℍ := ⟨⟨p.val.1,p.val.2⟩, hs p.property.2⟩
  have hgc : Continuous g := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hS)
  have hK : IsCompact (range g) := isCompact_range hgc
  let U := extendGamma N u
  have hUm : Measurable U := extendGamma_measurable h4 u
  have hUlp : MemLp U 2 (hypMeas N) := (Lp.memLp u).ae_eq (extendGamma_ae h4 u).symm
  have hUi : IntegrableOn (fun z => ‖U z‖ ^ 2) (range g) volume :=
    selberg_integrable_on_compact h4 _ (hUm.norm.pow_const 2) ((memLp_two_iff_integrable_sq_norm hUlp.aestronglyMeasurable).mp hUlp)
      (fun γ hγ z => by unfold U; rw [extendGamma_invariant h4 u ⟨γ,hγ⟩ z]) hK
  have hU' : MemLp U 2 (volume.restrict (range g)) :=
    (memLp_two_iff_integrable_sq_norm hUm.aestronglyMeasurable).mpr hUi
  have hfl : MemLp (fun z => star (f z)) 2 (volume.restrict (range g)) :=
    (memLp_two_iff_integrable_sq_norm hf.star.aestronglyMeasurable).mpr
      ((hf.star.norm.pow 2).continuousOn.integrableOn_compact hK)
  have hiK : IntegrableOn (fun z => star (f z) * U z) (range g) volume := hfl.integrable_mul hU'
  have hi := hiK.integrable_indicator hK.measurableSet
  refine hi.integrableOn.congr_fun ?_ (measurableSet_stripSet N)
  intro z hz
  by_cases h : z.im ∈ S
  · have hm : z ∈ range g := ⟨⟨ofUHP z, ⟨⟨hz.1.le, hz.2⟩, h⟩⟩, rfl⟩
    simp [hm, U]
  · by_cases hm : z ∈ range g <;> simp [hzero z h, hm]

private lemma modeGrad_unfold_mass {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (u : Lp ℂ 2 (hypMeas N)) {f : ℍ → ℂ} (hf : Continuous f)
    (hper : ∀ τ : gammaInfPlus N, ∀ z : ℍ, f (τ.val • z) = f z)
    (hi : IntegrableOn (fun z : ℍ => star (f z) * extendGamma N u z) (stripSet N) volume) :
    (∫ z in fundDom N, star (∑' q, f ((cosetRep N q).val • z)) * u z ∂volume) =
      ∫ z in stripSet N, star (f z) * extendGamma N u z ∂volume := by
  let ψ := fun z => star (f z) * extendGamma N u z
  have hm : Measurable ψ := hf.star.measurable.mul (extendGamma_measurable h4 u)
  have hinv : ∀ τ : gammaInfPlus N, ∀ z : ℍ, ψ (τ.val • z) = ψ z := by
    intro τ z
    unfold ψ
    rw [hper]
    exact congrArg (fun x => star (f z) * x)
      (extendGamma_invariant h4 u ⟨τ.val, gammaInfPlus_le_gamma N τ.2⟩ z)
  rw [← integral_fundDom_tsum_eq_strip h4 hm hinv hi]
  apply integral_congr_ae
  filter_upwards [extendGamma_ae h4 u] with z hz
  simp only [ψ, extendGamma_invariant h4 u, hz]
  rw [tsum_star, tsum_mul_right]

theorem selberg_mass_inner {N : ℕ} [NeZero N] {v : ℝ × ℝ → ℂ}
    (hv : IsTestFn N v) (u : SobH N) :
    ⟪(embedTest N v hv) 0, u.1 0⟫_ℂ =
      ∫ z in fundDom N, star (v (ofUHP z)) * (u.1 0) z ∂volume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z hz
  change ⟪((isTestFn_memLp hv).1.toLp _) z, (u.1 0) z⟫_ℂ = _
  rw [hz, RCLike.inner_apply']; rfl

theorem selbergMode_gradient_pointwise {N m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) (z : ℍ) :
    hypGradInner (selbergModePeriod N m φ) v (ofUHP z) =
      ∑' q, hypGradInner (selbergModeSeed N m φ) v (ofUHP ((cosetRep N q).val • z)) := by
  have he := modeGrad_pointwise (selbergModeSeed_smooth N m hφ) hv (ofUHP_mem_uhp z)
    (selbergModePeriod_finite N m hc hs (ofUHP_mem_uhp z))
  unfold selbergModePeriod
  rw [he]
  exact tsum_congr fun q => by rw [mobiusAct_ofUHP]

theorem selbergMode_gradient_integrable {N : ℕ} (m : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    IntegrableOn (fun z : ℍ => hypGradInner (selbergModeSeed N m φ) v (ofUHP z))
      (stripSet N) volume := by
  refine modeGrad_int (selbergModeSeed_smooth N m hφ) hv hc hs ?_
  intro p hp
  have hz : φ p.2 = 0 := by_contra fun h => hp (subset_tsupport φ h)
  simp [selbergModeSeed, hz]

theorem selbergMode_gradient_unfold {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (_hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    (∫ z in fundDom N, hypGradInner (selbergModePeriod N m φ) v (ofUHP z) ∂volume) =
      ∫ z in stripSet N, hypGradInner (selbergModeSeed N m φ) v (ofUHP z) ∂volume := by
  have hsm := selbergModeSeed_smooth N m hφ
  have hm := (modeGrad_cont hsm.contDiffOn hv.1).measurable
  have hinv := modeGrad_periodic hsm hv (selbergModeSeed_periodic N m φ)
  rw [← integral_fundDom_tsum_eq_strip h4 hm hinv (selbergMode_gradient_integrable m hφ hc hs hv)]
  exact integral_congr_ae (Filter.Eventually.of_forall (selbergMode_gradient_pointwise hφ hc hs hv))

theorem selbergMode_gradient_inner {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ⟪(embedTest N _ (selbergModePeriod_test h4 hm hφ hc hs)) 1, (embedTest N v hv) 1⟫_ℂ +
      ⟪(embedTest N _ (selbergModePeriod_test h4 hm hφ hc hs)) 2, (embedTest N v hv) 2⟫_ℂ =
      ∫ z in stripSet N, hypGradInner (selbergModeSeed N m φ) v (ofUHP z) ∂volume := by
  rw [selberg_gradient_inner]
  exact selbergMode_gradient_unfold h4 hm hφ hc hs hv

theorem selbergMode_mass_integrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (m : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (u : SobH N) :
    IntegrableOn (fun z : ℍ => star (selbergModeSeed N m φ (ofUHP z)) * extendGamma N (u.1 0) z)
      (stripSet N) volume := by
  have hct : Continuous (fun z : ℍ => selbergModeSeed N m φ (ofUHP z)) :=
    (selbergModeSeed_smooth N m hφ).continuous.comp (continuous_re.prodMk continuous_im)
  refine modeGrad_mass_integrable h4 _ hct hc hs ?_
  intro z hz
  have hzero : φ z.im = 0 := by_contra fun h => hz (subset_tsupport φ h)
  simp [selbergModeSeed, ofUHP, hzero]

theorem selbergMode_mass_inner {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (u : SobH N) :
    ⟪(embedTest N _ (selbergModePeriod_test h4 hm hφ hc hs)) 0, u.1 0⟫_ℂ =
      ∫ z in stripSet N, star (selbergModeSeed N m φ (ofUHP z)) * extendGamma N (u.1 0) z ∂volume := by
  have hct : Continuous (fun z : ℍ => selbergModeSeed N m φ (ofUHP z)) :=
    (selbergModeSeed_smooth N m hφ).continuous.comp (continuous_re.prodMk continuous_im)
  rw [selberg_mass_inner, ← modeGrad_unfold_mass h4 _ hct
    (selbergModeSeed_periodic N m φ) (selbergMode_mass_integrable h4 m hφ hc hs u)]
  simp only [selbergModePeriod, mobiusAct_ofUHP]

theorem selbergMode_mass_fourier {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (m : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (u : SobH N) :
    (∫ z in stripSet N, star (selbergModeSeed N m φ (ofUHP z)) * extendGamma N (u.1 0) z ∂volume) =
      ∫ y in Ioi (0 : ℝ), ((φ y / y ^ 2 : ℝ) : ℂ) *
        ∫ x in Ioc (0 : ℝ) N,
          (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ)) := by
  rw [integral_stripSet_eq_iterated _ (selbergMode_mass_integrable h4 m hφ hc hs u)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [dite_eq_left (show 0 < y from hy)]
  simp only [selbergModeSeed, ofUHP, UpperHalfPlane.re, UpperHalfPlane.im, RCLike.star_def,
    map_mul, ← Complex.exp_conj, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [show (2 : ℂ) * Real.pi * -Complex.I * (m / (N : ℂ)) * (x : ℂ) =
    -2 * Real.pi * Complex.I * (m / (N : ℂ)) * (x : ℂ) by ring]
  ring

end Kontorovich.ApollonianLocalGlobal
