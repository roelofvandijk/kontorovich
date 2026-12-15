module
public import Kontorovich.ApollonianLocalGlobal.SpinDirectionForm
public import Kontorovich.ApollonianLocalGlobal.SpinBandCost
public import Kontorovich.ApollonianLocalGlobal.SpinVariableNet
public import Kontorovich.ApollonianLocalGlobal.SpinCapRadius
public import Kontorovich.ApollonianLocalGlobal.SpinPhaseBox

/-! BK (5.22)–(5.23). The moving bend layer is counted with the same sharp T/100 cutoff as in the paper. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

/-- The extra angular hypothesis is an upper bound on the mass of small
caps. The selected radii then share one boundary constant at every scale.
The exponent loss 7α absorbs the six powers lost by covering both spheres. -/
theorem spin_bend_band_count (A : BisectorCartan) (δ D κ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hd : 1 < δ) (hd' : δ < 2) (cap : CapRate A δ D κ ν)
    (hbound : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ t ∈ Set.Icc r (2*r), bisectorCapBoundaryBound ν D κ x t)
    : ∃ θ : ℝ, 0 < θ ∧ θ < δ ∧ θ = cap.θ ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ J R : ℝ, 0 < J ∧ 2 ≤ R ∧
    ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (T Y ξ α K : ℝ),
      0 < T → 1 ≤ Y → 400*L*R ≤ Y → spinBendScale s a * Y ≤ L*T →
      0 < ξ → 4800*L*ξ ≤ 1 → 0 < α → α ≤ 1 → θ ≤ δ-7*α → 1 ≤ K →
      ((spinBendBand s σ a T Y ξ).card:ℝ) ≤ J*(ξ*K*Y^δ + Y^(δ-α)) := by
  obtain ⟨c,θ,B,R,hc,ht,ht',hb,hR,heq,hcount⟩ :=
    spin_bend_sector_count A δ D κ ν hd hd' cap
  refine ⟨θ, ht, ht', heq, ?_⟩
  intro L hl
  have hl' := zero_lt_one.trans_le hl
  refine ⟨32*1000000*c*L*729^2 + 512^2*32*B,R,by positivity,hR,?_⟩
  intro s σ a T Y ξ α K hT hy hmin hm hξ hs ha ha' hθ hk
  let r := Y^(-α)
  have hy' := zero_lt_one.trans_le hy
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
  have hr₀ : 0 < R := by linarith
  have hry : R ≤ 4*Y := by linarith only [mul_le_mul_of_nonneg_right hl hr₀.le,hmin,hy]
  obtain ⟨hw,hcut,hwidth,hscale⟩ := spin_sector_width s a T Y ξ r R L hT hy' hξ hr hr₀ hl hm hmin hs
  choose ρ hρ hgood using fun x => hbound x r hr hr'
  obtain ⟨S,V,hcover,hv,hmass,hcard⟩ := exists_spin_variable_net A ν r hr hr' ρ hρ
  have hrad (i) (hi : i ∈ S) : (V i).r ≤ 2*r ∧ (V i).u ≤ 2*r := by
    rw [(hv i hi).1,(hv i hi).2]
    exact ⟨(hρ _).2,(hρ _).2⟩
  have height (g) (hg : g ∈ spinBendBand s σ a T Y ξ) :
      2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g ≤ 4*Y :=
    ⟨hR.trans_lt (spinBendBand_height s σ a hcut hg),
      ((Set.Finite.mem_toFinset (spin_height_finite 1 (4*Y))).mp (mem_filter.mp hg).1).2.le⟩
  refine (hcount s σ a T Y ξ _ S V hT hry hξ hw hcut hwidth (fun g _ => hcover g) ?_ ?_).trans ?_
  · intro i hi
    dsimp only
    rw [(hv i hi).1,(hv i hi).2]
    have hrange (x) : 0 ≤ ρ x ∧ ρ x ≤ 2 :=
      ⟨hr.le.trans (hρ x).1,(hρ x).2.trans (by linarith)⟩
    exact ⟨(hrange _).1,(hrange _).2,(hrange _).1,(hrange _).2,hgood _,hgood _⟩
  · intro i hi g hg hgi u hu hui
    exact (spin_bend_cross_cap A s σ a (V i) hy' hr (hrad i hi).1 (hrad i hi).2 g u hgi hui
      (height g hg).1 (height g hg).2 (height u hu).1 (height u hu).2).trans hscale
  · exact (add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans
        (spin_band_cost Y δ θ α ξ K c L B hy hθ ha' hξ hk hc hl hb)

end Kontorovich.ApollonianLocalGlobal
