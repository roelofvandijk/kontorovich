module
public import Kontorovich.ApollonianLocalGlobal.MixingBoostDeriv
public import Kontorovich.ApollonianLocalGlobal.MixingSmoothK
import Kontorovich.ApollonianLocalGlobal.MixingRadialMaximum
import Kontorovich.ApollonianLocalGlobal.MixingRadialSupport
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

open Filter Topology

omit [CompleteSpace V] in
theorem bk_continuous_boost_pair {X : Type*} [TopologicalSpace X]
    (t : X → ℝ) (ht : Continuous t) (v : X → V) (hv : Continuous v)
    (hs : ∀ x, bkSmoothVector ρ (v x)) :
    Continuous (fun x => ρ.operator (bkBoost 0 (t x)) (v x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : Continuous (fun s => ρ.operator (bkBoost 0 s) (v x)) :=
    continuous_iff_continuousAt.mpr fun s => (bkBoost_orbit_hasDerivAt ρ (hs x) 0 s).continuousAt
  have ha := (h.comp ht).continuousAt (x := x)
  have hb : Tendsto (fun y => ρ.operator (bkBoost 0 (t y)) (v y - v x)) (𝓝 x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    simpa using (hv.continuousAt (x := x) |>.sub (continuousAt_const (y := v x)) |>.norm).tendsto
  unfold ContinuousAt
  simpa [Function.comp_def,map_sub] using hb.add ha.tendsto

omit [CompleteSpace V] in
theorem bk_real_boost_deriv {v : V} (hv : bkSmoothVector ρ v) (w : V) (t : ℝ) :
    HasDerivAt (fun r => (⟪ρ.operator (bkBoost 0 r) v,w⟫_ℂ).re)
      (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 0 v),w⟫_ℂ).re t := by
  have h := (bkBoost_orbit_hasDerivAt ρ hv 0 t).inner ℂ (hasDerivAt_const t w)
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h


public theorem bk_radial_bound (n : ℕ)
    [Module.Finite ℂ (LinearMap.range (bkKTypeProj ρ n).toLinearMap)]
    (hc : ∀ (t : ℝ) (_ht : 0 < t) (v w : V)
    (_hv : v ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap)
    (_hw : w ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap)
    (_hv1 : ‖v‖ = 1) (_hw1 : ‖w‖ = 1)
    (_hmax : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      ∀ y ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap, ‖x‖ = 1 → ‖y‖ = 1 →
      (⟪ρ.operator (bkBoost 0 t) x,y⟫_ℂ).re ≤ (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re)
    (_hD : 0 < (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re) ,
    (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 0 v),w⟫_ℂ).re ≤
      -2 * Real.tanh t * (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re)
    (t : ℝ) (ht : 0 ≤ t) (v w : V) (hp : bkKTypeProj ρ n v = v)
    (hq : bkKTypeProj ρ n w = w) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ‖ ≤ 1 / Real.cosh t ^ 2 := by
  let W := LinearMap.range (bkKTypeProj ρ n).toLinearMap
  let : ProperSpace W := FiniteDimensional.proper ℂ W
  let S := Metric.sphere (0 : W) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u : S → V := fun x => x.val.val
  have hu : Continuous u := continuous_subtype_val.comp continuous_subtype_val
  have un (x : S) : ‖u x‖ = 1 := by
    change ‖x.val‖ = 1
    simp [S]
  have mk (x : V) (hx : x ∈ W) (hn : ‖x‖ = 1) : ∃ z : S, u z = x := by
    refine ⟨⟨⟨x,hx⟩,?_⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    exact hn
  let f (s : ℝ) (p : S × S) := (⟪ρ.operator (bkBoost 0 s) (u p.1), u p.2⟫_ℂ).re
  have hf : Continuous (Function.uncurry f) := by
    have hh := bk_continuous_boost_pair ρ (fun x : ℝ × (S × S) => x.1) continuous_fst
      (fun x => u x.2.1) (hu.comp continuous_snd.fst)
      (fun x => bkSmoothVector_of_mem_kTypeProj_range ρ n x.2.1.val.property)
    exact Complex.continuous_re.comp (hh.inner (𝕜 := ℂ) (hu.comp continuous_snd.snd))
  have hz (p : S × S) : f 0 p ≤ 1 := by
    unfold f
    rw [bkBoost_zero,ρ.map_one]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [un,un,one_mul]))
  refine bk_matrixCoefficient_norm_le_of_re_le W _ _ ?_ (show v ∈ W from ⟨v,hp⟩)
    (show w ∈ W from ⟨w,hq⟩) hv hw
  intro x hx y hy hxn hyn
  obtain ⟨a,rfl⟩ := mk x hx hxn
  obtain ⟨b,rfl⟩ := mk y hy hyn
  refine radial_le_inv_cosh_sq_of_contact_deriv f hf hz ?_ t ht (a,b)
  intro r p hr hm hd
  refine ⟨_,bk_real_boost_deriv ρ (bkSmoothVector_of_mem_kTypeProj_range ρ n p.1.val.property)
    (u p.2) r,hc r hr (u p.1) (u p.2) p.1.val.property p.2.val.property (un _) (un _) ?_ hd⟩
  intro x hx y hy hx1 hy1
  obtain ⟨c,rfl⟩ := mk x hx hx1
  obtain ⟨d,rfl⟩ := mk y hy hy1
  exact hm (c,d)

end Kontorovich.ApollonianLocalGlobal
