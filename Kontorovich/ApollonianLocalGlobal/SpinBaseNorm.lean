module
public import Kontorovich.ApollonianLocalGlobal.SpinKernel
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Convert pointwise derivative control against a unit-mass density
to a Sobolev bound for the base pair. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff InnerProductSpace
local instance spinBaseBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

def SpinKernel.ambient (K : SpinKernel μ) (z : SpinEntries) := (K.F z : ℂ)

omit [μ.IsHaarMeasure] in
theorem SpinKernel.integrable : Integrable (fun g => K.F (bkSpinEntries g)) μ := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans K.mass)

private theorem SpinKernel.base_norm (G : SpinEntries → ℂ) (hg : ContDiff ℝ ∞ G)
    (hs : ∀ x, G (bkSpinEntries x) ≠ 0 → x ∈ K.B) (v : SpinLp 1 μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain 1)] spinPeriod 1 (G ∘ bkSpinEntries))
    (A : ℝ) (ha : 0 ≤ A) (hh : ∀ g, ‖G (bkSpinEntries g)‖^2 ≤ A^2*K.F (bkSpinEntries g)) :
    ‖v‖ ≤ A := by
  let f := G ∘ bkSpinEntries
  have hc : Continuous f := hg.continuous.comp spinEntries_closed.continuous
  have ht : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact K.compact
    (fun x hx => hs x hx)
  have hl : MemLp f 2 μ := hc.memLp_of_hasCompactSupport ht
  have hu (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1)
      (hk : f (k.val*g) ≠ 0) (hl : f (l.val*g) ≠ 0) : k = l :=
    K.patch g k l (K.sub (hs _ hk)) (K.sub (hs _ hl))
  have hp := spinPeriod_memLp 1 μ f hc.measurable hl hu
  have he : v = hp.toLp _ := Lp.ext (hv.trans hp.coeFn_toLp.symm)
  rw [he,spinPeriod_norm 1 μ f hc.measurable hl hu]
  have hi := (memLp_two_iff_integrable_sq_norm hc.measurable.aestronglyMeasurable).mp hl
  have hb : (∫ g, ‖f g‖^2 ∂μ) ≤ A^2 := by
    refine (integral_mono hi (K.integrable.const_mul (A^2)) hh).trans_eq ?_
    rw [integral_const_mul,K.mass,mul_one]
  have hn : ‖hl.toLp f‖^2 = ∫ g, ‖f g‖^2 ∂μ := by
    have hh := MeasureTheory.L2.inner_def (𝕜 := ℂ) (hl.toLp f) (hl.toLp f)
    rw [inner_self_eq_norm_sq_to_K] at hh
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]; erw [hh,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with g hg
    rw [hg,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  exact le_of_sq_le_sq (hn.trans_le hb) ha

theorem SpinKernel.size_le (A : ℝ) (ha : 0 ≤ A)
    (hh : ∀ g, let z := bkSpinEntries g
      ‖K.ambient z‖^2 ≤ A^2*K.F z ∧
      (∀ i, ‖spinKD i K.ambient z‖^2 ≤ A^2*K.F z) ∧
      ∀ i j, ‖spinKD i (spinKD j K.ambient) z‖^2 ≤ A^2*K.F z) :
    K.base.size ≤ 13*A := by
  obtain ⟨D,E,hd,_,_,_,he,_⟩ := K.data 1 ⊤ 1
  have hv := D.base
  rw [hd] at hv
  have hf : ContDiff ℝ ∞ K.ambient := Complex.ofRealCLM.contDiff.comp K.smooth
  have hs (g) (hg : K.ambient (bkSpinEntries g) ≠ 0) : g ∈ K.B :=
    K.support g (Complex.ofReal_ne_zero.mp hg)
  let v := K.base.x.v
  let ρ := spinRegular 1 μ
  have h₀ : ‖v‖ ≤ A := K.base_norm _ hf hs _ hv A ha (fun g => (hh g).1)
  have he' (i) := spinPeriod_deriv i 1 μ K.ambient hf v hv K.U K.B K.isOpen K.compact K.sub hs K.patch
  have h₁ (i) : ‖bkKDerivative ρ i v‖ ≤ A :=
    K.base_norm _ (spinKD_smooth i hf) (spinKD_support i K.compact hs) _ (he' i) A ha
      (fun g => (hh g).2.1 i)
  have h₂ (i j) : ‖bkKDerivative ρ i (bkKDerivative ρ j v)‖ ≤ A := by
    have ht := spinKD_support j K.compact hs
    have hu := spinPeriod_deriv i 1 μ _ (spinKD_smooth j hf) _ (he' j)
      K.U K.B K.isOpen K.compact K.sub ht K.patch
    exact K.base_norm _ (spinKD_smooth i (spinKD_smooth j hf)) (spinKD_support i K.compact ht)
      _ hu A ha (fun g => (hh g).2.2 i j)
  rw [SpinSmoothPair.size,← he,max_self,bkSobolevTwo]
  refine (add_le_add (add_le_add h₀ (Finset.sum_le_sum (fun i _ => h₁ i)))
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h₂ i j)))).trans_eq ?_
  simp
  ring

end Kontorovich.ApollonianLocalGlobal
