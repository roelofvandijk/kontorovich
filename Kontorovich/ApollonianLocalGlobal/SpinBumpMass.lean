module
public import Kontorovich.ApollonianLocalGlobal.SpinProfile
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A six-dimensional approximation to the identity for (5.10). -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology
local instance spinApproxBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def spinBumpShape : ContDiffBump (0 : SpinEntries) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def spinBumpMass (μ : Measure BKSpinGroup) (r : ℝ) :=
  ∫ g, spinProfile spinBumpShape r (bkSpinEntries g) ∂μ

private theorem spinBumpShape_bound : (∀ z, ‖spinBumpShape z‖ ≤ 1) ∧
    ∀ z, spinBumpShape z ≠ 0 → ‖z‖ ≤ 1 := by
  constructor
  · intro z
    rw [Real.norm_eq_abs,abs_of_nonneg spinBumpShape.nonneg]
    exact spinBumpShape.le_one
  intro z hz
  have hh : z ∈ Function.support spinBumpShape := hz
  rw [spinBumpShape.support_eq,Metric.mem_ball,dist_zero_right] at hh
  exact hh.le

private theorem spinProfile_support {r : ℝ} (hr : 0 < r)
    (g : BKSpinGroup) (hg : spinProfile spinBumpShape r (bkSpinEntries g) ≠ 0) :
    g ∈ spinSmallBall r := by
  have hh := spinBumpShape_bound.2 (spinZoom r (bkSpinEntries g))
    (fun h => hg (by unfold spinProfile; rw [h]; norm_num))
  rw [spinZoom,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one] at hh
  exact hh

private theorem spinBumpMass_lower (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^6 ≤ spinBumpMass μ r := by
  obtain ⟨c,hc,h⟩ := spin_small_volume μ
  refine ⟨c/64,by positivity,?_⟩
  intro r hr hr'
  let G := fun g => spinProfile spinBumpShape r (bkSpinEntries g)
  have hc' : Continuous G := by
    have hh : Continuous (spinZoom r) := by unfold spinZoom; fun_prop
    exact (spinBumpShape.continuous.comp (hh.comp spinEntries_closed.continuous)).pow 4
  have ht : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact
    (spinSmallBall_compact r) (spinProfile_support hr)
  have hi := hc'.integrable_of_hasCompactSupport (μ := μ) ht
  have hs : ∀ g ∈ spinSmallBall (r/2), G g = 1 := by
    intro g hg
    have he : spinZoom r (bkSpinEntries g) ∈ Metric.closedBall 0 spinBumpShape.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,spinZoom,norm_smul,
        Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr]
      change _ ≤ r*(1/2)
      simpa only [div_eq_mul_inv,one_mul] using (show ‖bkSpinEntries g-bkSpinEntries 1‖ ≤ r/2 from hg)
    unfold G spinProfile
    rw [spinBumpShape.one_of_mem_closedBall he,one_pow]
  calc
    _ = c*(r/2)^6 := by ring
    _ ≤ μ.real (spinSmallBall (r/2)) := h _ (by positivity) (by linarith)
    _ = ∫ g in spinSmallBall (r/2), G g ∂μ := by
      rw [setIntegral_congr_fun (spinSmallBall_compact _).measurableSet
        (show Set.EqOn G (fun _ => 1) (spinSmallBall (r/2)) from fun g hg => hs g hg)]
      simp
    _ ≤ spinBumpMass μ r := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun g => show 0 ≤ G g from by unfold G spinProfile; positivity)

private theorem spin_radius_patch :
    ∃ (U : Set BKSpinGroup) (r₀ : ℝ), IsOpen U ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
        k.val*g ∈ U → l.val*g ∈ U → k = l) ∧
      ∀ r : ℝ, r ≤ r₀ → spinSmallBall r ⊆ U := by
  obtain ⟨U,hu,h1,hi⟩ := spin_injective_patch
  obtain ⟨W,hw,he⟩ := spinEntries_closed.isEmbedding.isOpen_iff.mp hu
  have hn : W ∈ 𝓝 (bkSpinEntries 1) := hw.mem_nhds (show (1 : BKSpinGroup) ∈ bkSpinEntries ⁻¹' W by
    rwa [he])
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨U,min δ 1,hu,by positivity,min_le_right _ _,hi,?_⟩
  intro r hr g hg
  rw [← he]
  exact hd (show bkSpinEntries g ∈ Metric.closedBall (bkSpinEntries 1) δ by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_trans hg (hr.trans (min_le_left _ _)))

theorem spin_bump_order_five (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ K : SpinKernel μ, K.B = spinSmallBall r ∧
        K.base.size ≤ C*r^(-(5:ℝ)) ∧ ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup)
          (a : bkAppendixGroup), (K.level q S a).size = K.base.size := by
  obtain ⟨U,r₀,ho,h₀,h₁,hi,hu⟩ := spin_radius_patch
  obtain ⟨c,hc,h⟩ := spinBumpMass_lower μ
  obtain ⟨C,hC,hsize⟩ := spin_profile_size spinBumpShape spinBumpShape.contDiff
    spinBumpShape_bound.1 spinBumpShape_bound.2 μ
  have hc' : 0 < C := by linarith
  refine ⟨13*16*C^2/Real.sqrt c,r₀,by positivity,h₀,h₁,?_⟩
  intro r hr hr'
  let M := spinBumpMass μ r
  have hm : c*r^6 ≤ M := h r hr (hr'.trans h₁)
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  let K : SpinKernel μ := {
    F := fun z => M⁻¹ * spinProfile spinBumpShape r z
    smooth := contDiff_const.mul ((spinBumpShape.contDiff.comp
      (show ContDiff ℝ ∞ (spinZoom r) by unfold spinZoom; fun_prop)).pow 4)
    nonneg := fun z => by unfold spinProfile; positivity
    mass := by rw [integral_const_mul]; exact inv_mul_cancel₀ hp.ne'
    U := U
    B := spinSmallBall r
    isOpen := ho
    compact := spinSmallBall_compact r
    sub := hu r hr'
    support := fun g hg => spinProfile_support hr g (right_ne_zero_of_mul hg)
    patch := hi }
  refine ⟨K,rfl,(hsize r hr (hr'.trans h₁) M hp K rfl).trans ?_,?_⟩
  · have hh : Real.sqrt c*r^3 ≤ Real.sqrt M := by
      apply (Real.le_sqrt (by positivity) hp.le).mpr
      rw [mul_pow,Real.sq_sqrt hc.le,← pow_mul]
      exact hm
    calc
      _ ≤ 13 * (16 * (r⁻¹*C)^2/(Real.sqrt c*r^3)) := by gcongr
      _ = _ := by
        rw [Real.rpow_neg hr.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        ring
  intro q hq S a
  obtain ⟨_,_,_,_,_,_,_,he⟩ := K.data q S a
  exact he

end Kontorovich.ApollonianLocalGlobal
