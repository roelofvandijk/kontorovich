module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! The Fourier pairing of the absolutely convergent Poincaré series for the
principal congruence subgroup. Its right variable is linear. The conjugate
exponent on the left keeps the pairing holomorphic in the spectral parameter. -/

@[expose] public section
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical InnerProductSpace MatrixGroups Pointwise Real Topology

private instance : Countable SL(2, ℤ) :=
  Function.Injective.countable
    (f := fun g : SL(2, ℤ) => ((g 0 0, g 0 1), (g 1 0, g 1 1)))
    (fun g₁ g₂ h => by
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [Prod.mk.injEq])

private instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private instance : MeasurableConstSMul SL(2, ℤ) ℍ where
  measurable_const_smul g := (continuous_const_smul g).measurable

theorem extendGamma_on_translate {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (f : Lp ℂ 2 (hypMeas N)) (γ : CongruenceSubgroup.Gamma N) (z : ℍ)
    (hz : (γ : SL(2, ℤ)) • z ∈ fundDom N) :
    extendGamma N f z = f ((γ : SL(2, ℤ)) • z) := by
  have hex : ∃ δ : CongruenceSubgroup.Gamma N, (δ : SL(2, ℤ)) • z ∈ fundDom N := ⟨γ,hz⟩
  have he : hex.choose = γ := by
    by_contra hne
    have hd := fundDom_disjoint h4 (show hex.choose⁻¹ ≠ γ⁻¹ from fun h => hne (inv_injective h))
    exact Set.disjoint_left.mp hd
      (show z ∈ hex.choose⁻¹ • fundDom N from ⟨hex.choose • z, hex.choose_spec, inv_smul_smul _ _⟩)
      ⟨γ • z, hz, inv_smul_smul _ _⟩
  rw [extendGamma, dite_eq_left hex, he]

theorem extendGamma_ae {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (f : Lp ℂ 2 (hypMeas N)) :
    extendGamma N f =ᵐ[hypMeas N] f := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) (measurableSet_fundDom N)] with z hz
  simpa using extendGamma_on_translate h4 f 1 z (by simpa using hz)

theorem extendGamma_invariant {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (f : Lp ℂ 2 (hypMeas N))
    (γ : CongruenceSubgroup.Gamma N) (z : ℍ) :
    extendGamma N f ((γ : SL(2, ℤ)) • z) = extendGamma N f z := by
  by_cases h : ∃ δ : CongruenceSubgroup.Gamma N, (δ : SL(2, ℤ)) • z ∈ fundDom N
  · have hmul : ((h.choose * γ⁻¹ : CongruenceSubgroup.Gamma N) : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • z) =
        (h.choose : SL(2, ℤ)) • z := by rw [← mul_smul]; simp
    rw [extendGamma_on_translate h4 f (h.choose * γ⁻¹) _ (hmul.symm ▸ h.choose_spec),
      hmul, extendGamma_on_translate h4 f h.choose z h.choose_spec]
  · have h' : ¬∃ δ : CongruenceSubgroup.Gamma N, (δ : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • z) ∈ fundDom N := by
      rintro ⟨δ,hδ⟩
      exact h ⟨δ * γ, by simpa [mul_smul] using hδ⟩
    rw [extendGamma, dite_eq_right h', extendGamma, dite_eq_right h]

theorem extendGamma_measurable {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (f : Lp ℂ 2 (hypMeas N)) :
    Measurable (extendGamma N f) := by
  intro s hs
  let U (γ : CongruenceSubgroup.Gamma N) : Set ℍ :=
    (fun z : ℍ => (γ : SL(2, ℤ)) • z) ⁻¹' fundDom N
  have hU (γ) : MeasurableSet (U γ) :=
    (measurableSet_fundDom N).preimage (measurable_const_smul _)
  let V (γ : CongruenceSubgroup.Gamma N) : Set ℍ :=
    U γ ∩ (fun z : ℍ => f ((γ : SL(2, ℤ)) • z)) ⁻¹' s
  have hV (γ) : MeasurableSet (V γ) :=
    (hU γ).inter (hs.preimage ((Lp.stronglyMeasurable f).measurable.comp (measurable_const_smul _)))
  have he : extendGamma N f ⁻¹' s = (⋃ γ, V γ) ∪ ((⋃ γ, U γ)ᶜ ∩ (fun _ : ℍ => (0 : ℂ)) ⁻¹' s) := by
    ext z
    constructor
    · intro hz
      by_cases h : ∃ γ : CongruenceSubgroup.Gamma N, (γ : SL(2, ℤ)) • z ∈ fundDom N
      · exact Or.inl (mem_iUnion.mpr ⟨h.choose, h.choose_spec,
          show f ((h.choose : SL(2, ℤ)) • z) ∈ s from
            (extendGamma_on_translate h4 f _ _ h.choose_spec) ▸ (show extendGamma N f z ∈ s from hz)⟩)
      · exact Or.inr ⟨fun hm => h (mem_iUnion.mp hm), by
          change extendGamma N f z ∈ s at hz
          rwa [extendGamma, dite_eq_right h] at hz⟩
    · rintro (hz | ⟨hz,hm⟩)
      · obtain ⟨γ,hγ,hm⟩ := mem_iUnion.mp hz
        change extendGamma N f z ∈ s
        rw [extendGamma_on_translate h4 f γ _ hγ]
        exact hm
      · change extendGamma N f z ∈ s
        rw [extendGamma]; erw [dite_eq_right (fun h => hz (mem_iUnion.mpr h))]
        exact hm
  rw [he]
  exact (MeasurableSet.iUnion hV).union
    ((MeasurableSet.iUnion hU).compl.inter (hs.preimage measurable_const))

def selbergPoincareSeed (N m : ℕ) (w : ℂ) (z : ℍ) : ℂ :=
  ((z.im : ℝ) : ℂ) ^ w * Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (z : ℂ))

theorem selbergPoincareSeed_periodic (N m : ℕ) (w : ℂ) (τ : gammaInfPlus N) (z : ℍ) :
    selbergPoincareSeed N m w ((τ : SL(2, ℤ)) • z) = selbergPoincareSeed N m w z := by
  let γ : CongruenceSubgroup.Gamma N := ⟨τ.val, gammaInfPlus_le_gamma N τ.2⟩
  have he : Quotient.mk (gammaInfSetoid N) γ = Quotient.mk (gammaInfSetoid N) 1 := by
    apply Quotient.sound
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp τ.2
    exact ⟨k, by rw [← zpow_mul] at hk; simpa [γ] using hk.symm⟩
  change poincareCosetTerm N m w z (Quotient.mk (gammaInfSetoid N) γ) = _
  rw [he]
  change selbergPoincareSeed N m w ((1 : SL(2, ℤ)) • z) = _
  rw [one_smul]

theorem selbergPoincareSeed_coset (N m : ℕ) (w : ℂ) (z : ℍ)
    (q : Quotient (gammaInfSetoid N)) :
    selbergPoincareSeed N m w ((cosetRep N q : SL(2, ℤ)) • z) = poincareCosetTerm N m w z q := by
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

theorem selbergPoincareSeed_measurable (N m : ℕ) (w : ℂ) :
    Measurable (selbergPoincareSeed N m w) := by
  unfold selbergPoincareSeed
  fun_prop

theorem selbergPoincare_unfold {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (m : ℕ) {w : ℂ}
    (_hw : 1 < w.re) (f : Lp ℂ 2 (hypMeas N))
    (hi : IntegrableOn (fun z => star (selbergPoincareSeed N m w z) * extendGamma N f z)
      (stripSet N) volume) :
    (∫ z in fundDom N, star (poincareSeries N m w z) * f z ∂volume) =
      ∫ z in stripSet N, star (selbergPoincareSeed N m w z) * extendGamma N f z ∂volume := by
  let ψ := fun z => star (selbergPoincareSeed N m w z) * extendGamma N f z
  have hm : Measurable ψ := (continuous_star.measurable.comp (selbergPoincareSeed_measurable N m w)).mul (extendGamma_measurable h4 f)
  have hinv : ∀ τ : gammaInfPlus N, ∀ z : ℍ, ψ ((τ : SL(2, ℤ)) • z) = ψ z := by
    intro τ z
    let γ : CongruenceSubgroup.Gamma N := ⟨τ.val, gammaInfPlus_le_gamma N τ.2⟩
    unfold ψ
    rw [selbergPoincareSeed_periodic]
    exact congrArg (fun u => star (selbergPoincareSeed N m w z) * u) (extendGamma_invariant h4 f γ z)
  rw [← integral_fundDom_tsum_eq_strip h4 hm hinv hi]
  apply integral_congr_ae
  filter_upwards [extendGamma_ae h4 f] with z hz
  simp only [ψ, selbergPoincareSeed_coset, extendGamma_invariant h4 f, hz, poincareSeries]
  rw [tsum_star, tsum_mul_right]

theorem selbergPoincareSeed_fourier (N m : ℕ) (s x y : ℝ) (hy : 0 < y) :
    star (selbergPoincareSeed N m ((s : ℂ) + 1) ⟨⟨x, y⟩, hy⟩) / (y : ℂ)^2 =
      ((y ^ (s - 1) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ)) := by
  have hp : (y : ℂ) ^ ((s : ℂ) + 1) = ((y ^ (s - 1) : ℝ) : ℂ) * (y : ℂ) ^ 2 := by
    rw [Complex.ofReal_cpow hy.le, ← Complex.cpow_natCast (y : ℂ) 2,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
    congr 1; push_cast; ring
  have heq : (⟨⟨x, y⟩, hy⟩ : ℍ).coe = (x : ℂ) + y * Complex.I := by
    exact (Complex.re_add_im (⟨x, y⟩ : ℂ)).symm
  unfold selbergPoincareSeed
  rw [heq]
  change star ((y : ℂ) ^ ((s : ℂ) + 1) * Complex.exp
    (2 * Real.pi * Complex.I * ((m : ℂ) / N) * ((x : ℂ) + y * Complex.I))) / (y : ℂ)^2 = _
  rw [hp, RCLike.star_def, map_mul, ← Complex.exp_conj, map_mul, map_pow,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc ((y ^ (s - 1) : ℝ) : ℂ) (Complex.exp _) _,
    ← Complex.exp_add]
  have he : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((m : ℂ) / N) * ((x : ℂ) + y * Complex.I)) =
      ((-2 * Real.pi * ((m : ℝ) / N) * y : ℝ) : ℂ) +
        -2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ) := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_div₀, map_natCast, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    linear_combination 2 * (Real.pi : ℂ) * ((m : ℂ) / N) * (y : ℂ) * Complex.I_sq
  rw [he]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

theorem selbergPoincare_fourier_pairing {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (m : ℕ)
    (s : ℝ) (hs : 0 < s) (f : Lp ℂ 2 (hypMeas N))
    (hi : IntegrableOn (fun z => star (selbergPoincareSeed N m ((s : ℂ) + 1) z) *
      extendGamma N f z) (stripSet N) volume) :
    (∫ z in fundDom N, star (poincareSeries N m ((s : ℂ) + 1) z) * f z ∂volume) =
      ∫ y in Ioi (0 : ℝ),
        ((y ^ (s - 1) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
          ∫ x in Ioc (0 : ℝ) N,
            (if hy : 0 < y then extendGamma N f ⟨⟨x, y⟩, hy⟩ else 0) *
              Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ)) := by
  have hw : 1 < ((s : ℂ) + 1).re := by simp [hs]
  rw [selbergPoincare_unfold h4 m hw f hi, integral_stripSet_eq_iterated _ hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [dite_eq_left (show 0 < y from hy)]
  rw [mul_div_right_comm, selbergPoincareSeed_fourier]
  ring

theorem poincareSeries_spectral_differentiable (N m : ℕ) [NeZero N] (z : ℍ) :
    DifferentiableOn ℂ (fun w => poincareSeries N m (w+1) z) {w : ℂ | 0 < w.re} := by
  intro w hw
  change 0 < w.re at hw
  let a := w.re / 2
  let b := w.re + 1
  let U := {u : ℂ | a < u.re ∧ u.re < b}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hwU : w ∈ U := by change a < w.re ∧ w.re < b; unfold a b; constructor <;> linarith
  let T (q : Quotient (gammaInfSetoid N)) (u : ℂ) := poincareCosetTerm N m (u+1) z q
  have ha := (poincareSeries_summable (NeZero.pos N) m
    (show 1 < ((a : ℂ)+1).re by simp [a,hw]) z).norm
  have hb := (poincareSeries_summable (NeZero.pos N) m
    (show 1 < ((b : ℂ)+1).re by simp [b]; linarith) z).norm
  have hd : ∀ q, DifferentiableOn ℂ (T q) U := by
    intro q
    simp only [T, ← selbergPoincareSeed_coset, selbergPoincareSeed]
    have hn := Complex.ofReal_ne_zero.mpr (((cosetRep N q : SL(2, ℤ)) • z).im_pos.ne')
    exact ((differentiableOn_id.add_const (1 : ℂ)).const_cpow (Or.inl hn)).mul_const _
  have hm : ∀ q, ∀ u ∈ U, ‖T q u‖ ≤ ‖T q a‖ + ‖T q b‖ := by
    intro q u hu
    let y := ((cosetRep N q : SL(2, ℤ)) • z).im
    have hy : 0 < y := UpperHalfPlane.im_pos _
    simp only [T, ← selbergPoincareSeed_coset, selbergPoincareSeed, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (UpperHalfPlane.im_pos _), Complex.add_re, Complex.ofReal_re, Complex.one_re]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases le_total y 1 with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hy h
        (add_le_add_left hu.1.le _)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h (add_le_add_left hu.2.le _))
  exact ((Complex.differentiableOn_tsum_of_summable_norm (ha.add hb) hd ho hm).differentiableAt
    (ho.mem_nhds hwU)).differentiableWithinAt


/-- The mass component of a Sobolev vector. -/
def selbergMass (N : ℕ) [NeZero N] : SobH N →L[ℂ] Lp ℂ 2 (hypMeas N) :=
  (PiLp.proj 2 (fun _ : Fin 3 => Lp ℂ 2 (hypMeas N)) 0).comp (SobH N).subtypeL

def selbergMassLift (N : ℕ) [NeZero N] : Lp ℂ 2 (hypMeas N) →L[ℂ] SobH N :=
  (selbergMass N).adjoint

theorem selbergMassLift_inner (N : ℕ) [NeZero N] (f : Lp ℂ 2 (hypMeas N)) (v : SobH N) :
    ⟪selbergMassLift N f, v⟫_ℂ = ∫ z in fundDom N, star (f z) * (v.1 0) z ∂volume := by
  rw [selbergMassLift, ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with z
  change ⟪f z, (v.1 0) z⟫_ℂ = _
  exact RCLike.inner_apply' _ _

theorem selberg_conjugate_dual_differentiable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℂ → H} (hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.re}) :
    DifferentiableOn ℂ (fun w => InnerProductSpace.toDual ℂ H (F (star w)))
      {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw' : star w ∈ {u : ℂ | 0 < u.re} := by simpa [RCLike.star_def] using hw
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := (hF.differentiableAt (hopen.mem_nhds hw')).hasDerivAt
  have ht : Tendsto (fun u : ℂ => star u) (𝓝[≠] w) (𝓝[≠] (star w)) := by
    exact (continuous_star.continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun z hz => fun h => hz (star_injective h))
  have hl := ((InnerProductSpace.toDual ℂ H).continuous.tendsto _).comp
    ((hasDerivAt_iff_tendsto_slope.mp hd).comp ht)
  suffices hh : HasDerivAt (fun z => InnerProductSpace.toDual ℂ H (F (star z)))
      (InnerProductSpace.toDual ℂ H (deriv F (star w))) w from hh.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope]
  apply hl.congr'
  filter_upwards with z
  simp [slope_def_module, map_smulₛₗ, RCLike.star_def]

/-- The non-oscillatory periodization of the absolute seed controls absolute
unfolding against every square-integrable test by Cauchy–Schwarz. -/
theorem selbergPoincare_strip_integrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (m : ℕ)
    {w : ℂ} (hw : 1 < w.re) (f : Lp ℂ 2 (hypMeas N))
    (habs : MemLp (fun z => ∑' q, ‖poincareCosetTerm N m w z q‖) 2 (hypMeas N)) :
    IntegrableOn (fun z => star (selbergPoincareSeed N m w z) * extendGamma N f z)
      (stripSet N) volume := by
  let ψ := fun z => star (selbergPoincareSeed N m w z) * extendGamma N f z
  have hm : Measurable ψ :=
    (continuous_star.measurable.comp (selbergPoincareSeed_measurable N m w)).mul
      (extendGamma_measurable h4 f)
  have hinv : ∀ τ : gammaInfPlus N, ∀ z : ℍ, ψ ((τ : SL(2, ℤ)) • z) = ψ z := by
    intro τ z
    let γ : CongruenceSubgroup.Gamma N := ⟨τ.val, gammaInfPlus_le_gamma N τ.2⟩
    unfold ψ
    rw [selbergPoincareSeed_periodic]
    exact congrArg (fun u => star (selbergPoincareSeed N m w z) * u) (extendGamma_invariant h4 f γ z)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in stripSet N, ‖ψ z‖ₑ ∂volume) < ⊤
  rw [← lintegral_fundDom_tsum_eq_strip h4 _ hm.eNorm (fun τ z => by rw [hinv τ z])]
  have hi := habs.integrable_mul (Lp.memLp f).norm
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.2
  filter_upwards [extendGamma_ae h4 f] with z hz
  have hs := (poincareSeries_summable (NeZero.pos N) m hw z).norm
  simp only [ψ, selbergPoincareSeed_coset, extendGamma_invariant h4 f, hz, Pi.mul_apply, eNorm_mul,
    ENNReal.tsum_mul_right, Real.eNorm_of_nonneg (norm_nonneg _)]
  rw [Real.eNorm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
  simp only [← ofReal_norm, norm_star]

/-- Sobolev-side analytic data from the periodized mass. Only the mass
needs a vector-valued holomorphic extension to the right half-plane.
The weak PDE is used on the smaller half-plane of absolute convergence. -/
theorem selbergPoincare_data_of_mass (N m : ℕ) [NeZero N] (h4 : 4 ∣ N)
    (U : ℂ → Lp ℂ 2 (hypMeas N))
    (hU : DifferentiableOn ℂ U {w : ℂ | 0 < w.re})
    (hcoe : ∀ w : ℂ, 0 < w.re → ⇑(U w) =ᵐ[hypMeas N] poincareSeries N m (w+1))
    (habs : ∀ s : ℝ, 0 < s →
      MemLp (fun z => ∑' q, ‖poincareCosetTerm N m ((s : ℂ)+1) z q‖) 2 (hypMeas N))
    (hpde : ∀ w : ℂ, 1 < w.re → ∃ P : SobH N,
      (1 - (1 + w * (1 - w)) • gramM N) P =
        (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • selbergMassLift N (U w) ∧
      (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) * (P.1 0) z ∂volume) =
        selbergPoincareZeta N m w) :
    ∃ (F : ℂ → SobH N) (L : ℂ → (SobH N →L[ℂ] ℂ)),
      DifferentiableOn ℂ F {w : ℂ | 0 < w.re} ∧
      DifferentiableOn ℂ L {w : ℂ | 0 < w.re} ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N, L (s : ℂ) v = ⟪F (s : ℂ), v⟫_ℂ) ∧
      (∀ w : ℂ, 1 < w.re → ∃ P : SobH N,
        (1 - (1 + w * (1 - w)) • gramM N) P = (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • F w ∧
        L w P = selbergPoincareZeta N m w) ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N,
        L (s : ℂ) v = ∫ y in Ioi (0 : ℝ),
          ((y ^ (s - 1) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
            ∫ x in Ioc (0 : ℝ) N,
              (if hy : 0 < y then extendGamma N (v.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
                Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ))) := by
  let F := fun w => selbergMassLift N (U w)
  let L := fun w => InnerProductSpace.toDual ℂ (SobH N) (F (star w))
  have hd : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} :=
    (selbergMassLift N).differentiable.comp_differentiableOn hU
  have he (w : ℂ) (hw : 0 < w.re) (P : SobH N) :
      ⟪F w, P⟫_ℂ =
        ∫ z in fundDom N, star (poincareSeries N m (w + 1) z) * (P.1 0) z ∂volume := by
    rw [show F w = selbergMassLift N (U w) from rfl, selbergMassLift_inner]
    apply integral_congr_ae
    filter_upwards [hcoe w hw] with z hz
    rw [hz]
  have hr (s : ℝ) (P : SobH N) : L (s : ℂ) P = ⟪F (s : ℂ), P⟫_ℂ := by
    simp [L, RCLike.star_def]
  refine ⟨F,L,hd,selberg_conjugate_dual_differentiable hd,fun s _ => hr s,?_,?_⟩
  · intro w hw
    obtain ⟨P,hP,hval⟩ := hpde w hw
    refine ⟨P,hP,?_⟩
    exact (he (star w) (by simpa [RCLike.star_def] using (zero_lt_one.trans hw)) P).trans hval
  · intro s hs P
    rw [hr, he _ hs]
    exact selbergPoincare_fourier_pairing h4 m s hs (P.1 0)
      (selbergPoincare_strip_integrable h4 m (by simp [hs]) (P.1 0) (habs s hs))


/- Pointwise holomorphy with a local L² majorant gives holomorphy in L².
We test the difference quotients for the Cauchy property in L². This
avoids choosing a simultaneously pointwise version of their derivative. -/
theorem selbergL2_hasDeriv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℂ → α → ℂ) (F : ℂ → Lp ℂ 2 μ) (w : ℂ) {r : ℝ} (hr : 0 < r)
    (B : α → ℝ) (hB : MemLp B 2 μ)
    (he : ∀ u ∈ Metric.ball w (2*r), ⇑(F u) =ᵐ[μ] f u)
    (hf : ∀ z, DifferentiableOn ℂ (fun u => f u z) (Metric.ball w (2*r)))
    (hb : ∀ u ∈ Metric.ball w (2*r), ∀ z, ‖f u z‖ ≤ B z) :
    DifferentiableAt ℂ F w := by
  let D := Metric.ball w r
  let l := 𝓝[≠] w
  have hw : w ∈ D := Metric.mem_ball_self hr
  have hD : D ⊆ Metric.ball w (2*r) := Metric.ball_subset_ball (by linarith)
  have he' : ∀ᶠ u in l, u ∈ D ∧ u ≠ w :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hr)) self_mem_nhdsWithin
  have hd (z) (u) (hu : u ∈ D) : DifferentiableAt ℂ (fun x => f x z) u :=
    (hf z).differentiableAt (Metric.isOpen_ball.mem_nhds (hD hu))
  have hd' (z) (u) (hu : u ∈ D) : ‖deriv (fun x => f x z) u‖ ≤ B z / r := by
    have hc : Metric.closedBall u r ⊆ Metric.ball w (2*r) := by
      intro v hv
      have h := dist_triangle v u w
      exact Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hv, Metric.mem_ball.mp hu])
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hf z).diffContOnCl_ball hc)
    exact fun v hv => hb v (hc (Metric.sphere_subset_closedBall hv)) z
  let Q := fun u z => slope (fun x => f x z) w u
  have hq (u) (hu : u ∈ D) (hne : u ≠ w) (z) : ‖Q u z‖ ≤ B z / r := by
    have hn := (convex_ball w r).norm_image_sub_le_of_norm_deriv_le (hd z) (hd' z) hw hu
    simp only [Q, slope_def_module, norm_smul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), mul_comm]
    exact hn
  have hsl (u) (hu : u ∈ D) : ⇑(slope F w u) =ᵐ[μ] Q u := by
    simp only [Q, slope_def_module]
    filter_upwards [Lp.coeFn_smul ((u-w)⁻¹) (F u - F w), Lp.coeFn_sub (F u) (F w),
      he u (hD hu), he w (hD hw)] with z hz hs h1 h2
    simpa only [Pi.smul_apply, hs, Pi.sub_apply, h1, h2] using hz
  let A (p : ℂ × ℂ) := slope F w p.1 - slope F w p.2
  let G (p : ℂ × ℂ) (z : α) := ‖Q p.1 z - Q p.2 z‖^2
  have hpair := Filter.Eventually.prod_mk he' he'
  have hag (p : ℂ × ℂ) (hp : p.1 ∈ D ∧ p.2 ∈ D) :
      G p =ᵐ[μ] fun z => ‖A p z‖^2 := by
    filter_upwards [hsl p.1 hp.1, hsl p.2 hp.2, Lp.coeFn_sub (slope F w p.1) (slope F w p.2)]
      with z h1 h2 hs
    simp only [G, A, hs, Pi.sub_apply, h1, h2]
  have hlim : Tendsto (fun p => ∫ z, G p z ∂μ) (l ×ˢ l) (𝓝 0) := by
    have hi : Integrable (fun z => (B z / r + B z / r)^2) μ := by
      have hb' : MemLp (fun z => B z / r) 2 μ := by
        simpa only [div_eq_inv_mul] using hB.const_mul r⁻¹
      exact (hb'.add hb').integrable_sq
    rw [← integral_zero α ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards [hpair] with p hp
      exact ((Lp.memLp (A p)).norm.integrable_sq.aestronglyMeasurable).congr
        (hag p ⟨hp.1.1,hp.2.1⟩).symm
    · filter_upwards [hpair] with p hp
      exact Eventually.of_forall fun z => by
        unfold G
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hq _ hp.1.1 hp.1.2 z) (hq _ hp.2.1 hp.2.2 z))) 2
    · refine Eventually.of_forall fun z => ?_
      have ht := hasDerivAt_iff_tendsto_slope.mp (hd z w hw).hasDerivAt
      simpa only [G, Q, l, Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using!
        (((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).norm.pow 2)
  have hdist : Tendsto (fun p : ℂ × ℂ => ‖A p‖^2) (l ×ˢ l) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [hpair] with p hp
    rw [integral_congr_ae (hag p ⟨hp.1.1,hp.2.1⟩)]
    have hi := congrArg (RCLike.re : ℂ → ℝ) (MeasureTheory.L2.inner_def (𝕜 := ℂ) (A p) (A p))
    rw [inner_self_eq_norm_sq_to_K, ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (A p) (A p))] at hi
    simp [inner_self_eq_norm_sq_to_K] at hi
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hi.symm
  have hC : Cauchy (l.map (slope F w)) := by
    rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    filter_upwards [hdist.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p hp
    change dist (slope F w p.1) (slope F w p.2) < ε
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hp
  obtain ⟨a,ha⟩ := cauchy_map_iff_exists_tendsto.mp hC
  exact (hasDerivAt_iff_tendsto_slope.mpr (show Tendsto (slope F w) (𝓝[≠] w) (𝓝 a) from ha)).differentiableAt

end Kontorovich.ApollonianLocalGlobal
