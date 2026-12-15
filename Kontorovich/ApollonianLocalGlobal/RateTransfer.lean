module
import Kontorovich.ApollonianLocalGlobal.MixingDecay

public import Kontorovich.ApollonianLocalGlobal.CountingInputs

public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff InnerProductSpace
attribute [local instance] ProjectedBumps.normed ProjectedBumps.ip ProjectedBumps.complete

/-- BK (4.6)–(4.8) with explicit loss from the scalar parameter to Θ. -/
private theorem BKCountingInputs.projected (b : BKCountingInputs) :
    let m := min ((b.δ-1)/2) (b.scalarGap/4)
    let Θ := b.δ - m/2
    1 < Θ ∧ Θ < b.δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (P : ProjectedBumps q b.φ) (L η : ℝ), 0 < η →
        P.size ≤ L*η^(-(5:ℝ)) → ∀ g,
        ‖P.coefficient g‖ ≤ (C*L*L)*η^(-(10:ℝ))*bkMixingDecay Θ g := by
  intro m Θ
  let τ := b.δ - m
  have hm : 0 < m := lt_min (by linarith only [b.lo]) (by linarith only [b.posgap])
  have hu : m ≤ (b.δ-1)/2 := min_le_left _ _
  have ht : 1 < τ := by unfold τ; linarith only [hu,b.lo]
  have ht' : τ < Θ := by unfold τ Θ; linarith only [hm]
  have hΘ : Θ < b.δ := by unfold Θ; linarith only [hm]
  obtain ⟨C,hC,h⟩ := bk_mixing_with_gap.{0} τ Θ ht ht' (hΘ.trans b.hi)
  refine ⟨ht.trans ht',hΘ,C,hC,?_⟩
  intro q _ P L η hη hs
  have hex := bk_spherical_exclusion_at.{0} b.δ b.scalarGap b.lo b.hi b.posgap
    b.φ b.smooth b.scalar q P.domain P.action P.model
  exact bk_bump_coefficient_envelope P.action P.left P.right Θ η C L L hη hC.le
    ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs)
    (fun g => h P.action hex P.left P.right g P.smooth_left P.smooth_right)

/-- The cap exponents are shared exactly. Fixed caps handle both radial
boundaries. Variable caps handle the bend band and inner sectors. -/
theorem BKApprox.rates_with_dimension {b : BKCountingInputs} (e : BKApprox b) :
    ∃ rates : BKRateData e.margin, rates.δ = b.δ := by
  let _ : IsProbabilityMeasure b.ν := b.prob
  obtain ⟨hg,hdg,hlap,hf,hm⟩ := e.margin_spec
  obtain ⟨c,θ,B,T,hc,hθ,hθ',hb,ht,hθe,hcells⟩ :=
    spin_inner_window (ι := ℕ) (κ := ℕ) (τ := ℕ) b.A b.δ b.D b.κ b.ν b.moving
  obtain ⟨hΘ,hΘ',C,hC,hdecay⟩ := b.projected
  obtain ⟨C₄,θ₄,Y₄,hC₄,hθ₄,hθ₄',hY₄,h4,hboundary⟩ :=
    spin_boundary_count b.A b.δ b.ν b.lo b.hi b.fixed
  obtain ⟨C₆,B₆,θ₆,Y₆,hC₆,hB₆,hθ₆,hθ₆',hY₆,h6,hweighted⟩ :=
    spin_weighted_count b.A b.δ b.ν b.lo b.hi b.fixed
  obtain ⟨θ₇,hθ₇,hθ₇',h7,hbend⟩ :=
    spin_bend_band_count b.A b.δ b.D b.κ b.ν b.lo b.hi b.moving b.radii
  let m := min ((b.δ-1)/2) (b.scalarGap/4)
  have hu : 2*(22*(e.margin:ℝ)) ≤ m := le_min (by linarith only [hdg]) (by linarith only [hlap])
  exact ⟨⟨b.A,b.δ,b.D,b.κ,b.ν,b.prob,b.lo,b.hi,b.posD,b.posκ,
    b.radii,b.support,b.fixed,b.moving,hg,by linarith only [hdg,b.lo],
    ⟨c,θ,B,T,hc,hθ,hθ',hb,ht,by rwa [hθe],hcells⟩,
    ⟨b.φ,b.smooth,b.invariant,b.positive,b.norm,b.eigen,b.δ-m/2,C,hΘ,hΘ',hC,
      by linarith only [hu],hdecay⟩,
    ⟨C₄,θ₄,Y₄,hC₄,hθ₄,hθ₄',hY₄,by rwa [h4],hboundary⟩,
    ⟨C₆,B₆,θ₆,Y₆,hC₆,hB₆,hθ₆,hθ₆',hY₆,by rwa [h6],hweighted⟩,
    ⟨θ₇,hθ₇,hθ₇',by rwa [h7],hbend⟩⟩,rfl⟩

theorem BKApprox.rates {b : BKCountingInputs} (e : BKApprox b) :
    Nonempty (BKRateData e.margin) := by
  obtain ⟨rates,_⟩ := e.rates_with_dimension
  exact ⟨rates⟩

/-- Qualitative corollary only. The executable route accepts lower
approximations directly and never calls this existence proof. -/
theorem BKCountingInputs.hasApprox (b : BKCountingInputs) : Nonempty (BKApprox b) := by
  have mk (x : ℝ) (hx : 0 < x) : Nonempty (LowerApprox x) := by
    obtain ⟨r,h,h'⟩ := exists_rat_btwn hx
    exact ⟨⟨fun _ => r, fun _ => h'.le, ⟨0, by exact_mod_cast h⟩⟩⟩
  obtain ⟨y⟩ := mk _ b.posgap
  obtain ⟨z⟩ := mk _ (sub_pos.mpr b.common.lt)
  exact ⟨b.fromGaps y z⟩

end Kontorovich.ApollonianLocalGlobal
