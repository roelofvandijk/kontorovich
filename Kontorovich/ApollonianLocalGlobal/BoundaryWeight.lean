module

public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-! BK (4.3). The exponential displacement in the orbital measure tends
to the Poisson multiplier when the orbit point approaches the boundary. -/
noncomputable section
@[expose] public section
open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Kontorovich.ApollonianLocalGlobal

/-- An orbit point for the basepoint used in BK's normalized orbital sums. -/
def boundaryShiftPoint (u : BisectorSL2) : BKH3Coordinates := bkH3Act u (0, 1)

/-- The exponential of the increase in radial displacement after reindexing
by the inverse left translation. -/
def boundaryShiftRatio (A : BisectorCartan) (u g : BisectorSL2) : ℝ :=
  Real.exp (A.radial (u⁻¹ * g) - A.radial g)

theorem boundary_uniform_distance_limit
    {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L : Filter ι} {K : Set X} (hK : IsCompact K)
    (F : X → Y) (hF : ∀ x ∈ K, ContinuousAt F x)
    (a b : ι → X) (ha : ∀ i, a i ∈ K)
    (h : Tendsto (fun i => dist (a i) (b i)) L (𝓝 0)) :
    Tendsto (fun i => dist (F (a i)) (F (b i))) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt F hF (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendsto_nhds.mp h η hη] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hi ⊢
  exact @hsmall (a i) (b i) hi (ha i)

theorem boundary_spinLine_continuous : Continuous spinLine := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm, NNReal.coe_ofNat] using spinLine_sub_norm_le x y

/-- After reindexing an orbit by left translation, the exponential radial
shift approaches the reciprocal Poisson kernel at the angular direction. -/
theorem boundary_shift_ratio_limit
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (u : Γ) :
    Tendsto (fun g : Γ => boundaryShiftRatio A u.val g.val -
      orbitalPair (boundaryShiftPoint u.val) (spinLine (A.left g.val))) cofinite (𝓝 0) := by
  let o : BKH3Coordinates := (0, 1)
  have ho : o ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  let p := boundaryShiftPoint u.val
  let D (g : Γ) := orbitalDirection A g.val
  let P (g : Γ) := spinLine (A.left g.val)
  let q (g : Γ) := orbitalPair o (D (u⁻¹ * g))
  let b (g : Γ) := boundaryShiftRatio A u.val g.val
  have hd : Tendsto (fun g : Γ => dist (P g) (D g)) cofinite (𝓝 0) := by
    have H := (orbitalDirection_limit Γ A hfin).norm
    convert H using 1
    · ext g
      exact (dist_comm _ _).trans (dist_eq_norm _ _)
    · rw [norm_zero]
  have hp (x : BKH3Coordinates) :
      Tendsto (fun g : Γ => orbitalPair x (D g) - orbitalPair x (P g)) cofinite (𝓝 0) := by
    have H := boundary_uniform_distance_limit (isCompact_range boundary_spinLine_continuous)
      (orbitalPair x) (fun _ _ => (orbitalPair_continuous x).continuousAt)
      P D (fun g => ⟨A.left g.val, rfl⟩) hd
    apply squeeze_zero_norm' _ H
    exact .of_forall fun g => by rw [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm]
  have hline (z : BisectorSphere) : orbitalPair o (spinLine z) = 1 := by
    rw [orbitalPair_line o ho]
    norm_num [o, psQ, psCoord]
    ring
  have hbase : Tendsto (fun g : Γ => orbitalPair o (D g)) cofinite (𝓝 1) := by
    have H := (hp o).add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [P, hline] using H
  have hi : Function.Injective (fun g : Γ => u⁻¹ * g) := fun _ _ h => mul_left_cancel h
  have hq : Tendsto q cofinite (𝓝 1) := hbase.comp hi.tendsto_cofinite
  have hshift (g : Γ) : b g * q g = orbitalPair p (D g) := by
    have H := orbitalPair_shift o ho u.val (u⁻¹ * g).val
    have hm : u.val * (u⁻¹ * g).val = g.val := by
      change (u * (u⁻¹ * g)).val = g.val
      simp
    rw [hm] at H
    change Real.exp (A.radial (u⁻¹ * g).val - A.radial g.val) *
      orbitalPair o (orbitalDirection A (u⁻¹ * g).val) =
        orbitalPair (bkH3Act u.val o) (orbitalDirection A g.val)
    simp only [orbitalDirection, orbitalPair_scale, H]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let C := Real.exp (Real.log (2 * bisectorFrobeniusSq u.val⁻¹))
  have hb (g : Γ) : b g ≤ C := by
    have H := boundary_radial_mul_le A u.val⁻¹ g.val
    change Real.exp (A.radial (u.val⁻¹ * g.val) - A.radial g.val) ≤
      Real.exp (Real.log (2 * bisectorFrobeniusSq u.val⁻¹))
    exact Real.exp_le_exp.mpr (by linarith only [H])
  have hzero : Tendsto (fun g : Γ => b g * (q g - 1)) cofinite (𝓝 0) := by
    have H := (hq.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.const_mul C
    simp only [sub_self, abs_zero, mul_zero] at H
    apply squeeze_zero_norm' _ H
    filter_upwards with g
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ b g from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hb g) (abs_nonneg _)
  have H := (hp p).sub hzero
  simp only [sub_zero] at H
  refine H.congr ?_
  intro g
  change orbitalPair p (D g) - orbitalPair p (P g) - b g * (q g - 1) =
    b g - orbitalPair p (P g)
  rw [← hshift g]
  ring

/-- The convergence of the Poisson multiplier is uniform in the product
filter of the exponents and the orbit elements. -/
theorem boundary_poisson_multiplier_limit
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (u : Γ) {L : Filter ℝ} {δ : ℝ} (hs : Tendsto id L (𝓝 δ)) :
    Tendsto (fun q : ℝ × Γ => boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
      psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val) (L ×ˢ cofinite) (𝓝 0) := by
  let z := boundaryShiftPoint u.val
  have hz : z ∈ bkH3 := bkH3Act_mem u.val (show (0, 1) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  let c (v : BisectorSphere) := (orbitalPair z (spinLine v), δ)
  let p (q : ℝ × Γ) := c (A.left q.2.val)
  let r (q : ℝ × Γ) := (boundaryShiftRatio A u.val q.2.val, q.1)
  let F (v : ℝ × ℝ) := |v.1| ^ (-v.2)
  have hc : Continuous c :=
    ((orbitalPair_continuous z).comp boundary_spinLine_continuous).prodMk continuous_const
  have hpos (v : BisectorSphere) : 0 < (c v).1 := by
    change 0 < orbitalPair z (spinLine v)
    rw [orbitalPair_line z hz]
    exact div_pos (ps_q_pos v hz) hz
  have hF (v) (hv : v ∈ Set.range c) : ContinuousAt F v := by
    obtain ⟨x, rfl⟩ := hv
    exact continuousAt_fst.abs.rpow continuousAt_snd.neg
      (Or.inl (abs_pos.mpr (hpos x).ne').ne')
  have hp : Tendsto (fun q : ℝ × Γ => dist (p q).1 (r q).1) (L ×ˢ cofinite) (𝓝 0) := by
    have H := ((boundary_shift_ratio_limit Γ A hfin u).abs.comp
      (tendsto_snd : Tendsto (Prod.snd : ℝ × Γ → Γ) (L ×ˢ cofinite) cofinite))
    simpa [p, r, c, z, Real.dist_eq, abs_sub_comm, Function.comp_def] using H
  have ht : Tendsto (fun q : ℝ × Γ => dist (p q).2 (r q).2) (L ×ˢ cofinite) (𝓝 0) := by
    simpa only [p, r, c, dist_self, Function.comp_def, id_eq] using
      (tendsto_const_nhds (x := δ)).dist (hs.comp
        (tendsto_fst : Tendsto (Prod.fst : ℝ × Γ → ℝ) (L ×ˢ cofinite) L))
  have hd : Tendsto (fun q : ℝ × Γ => dist (p q) (r q)) (L ×ˢ cofinite) (𝓝 0) := by
    simpa only [Prod.dist_eq, max_self] using hp.max ht
  have H := boundary_uniform_distance_limit (isCompact_range hc) F hF p r
    (fun q => ⟨A.left q.2.val, rfl⟩) hd
  apply squeeze_zero_norm' _ H
  refine .of_forall fun q => ?_
  have hP : F (p q) = psKernel δ z (A.left q.2.val).val := orbitalPair_ratio z hz _ _
  have hR : F (r q) = boundaryShiftRatio A u.val q.2.val ^ (-q.1) := by
    change |boundaryShiftRatio A u.val q.2.val| ^ (-q.1) =
      boundaryShiftRatio A u.val q.2.val ^ (-q.1)
    rw [boundaryShiftRatio, abs_of_pos (Real.exp_pos _)]
  rw [Real.dist_eq, hP, hR, Real.norm_eq_abs, abs_sub_comm]

theorem boundary_poisson_continuous
    (δ : ℝ) (z : BKH3Coordinates) (hz : z ∈ bkH3) :
    Continuous (fun v : BisectorSphere => psKernel δ z v.val) := by
  simp_rw [← orbitalPair_ratio z hz]
  apply ((orbitalPair_continuous z).comp boundary_spinLine_continuous).abs.rpow_const
  intro v
  apply Or.inl
  rw [Function.comp_apply, orbitalPair_line z hz]
  exact (abs_pos.mpr (div_pos (ps_q_pos v hz) hz).ne').ne'

end Kontorovich.ApollonianLocalGlobal
