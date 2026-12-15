module
public import Kontorovich.ApollonianLocalGlobal.SpinDoubleApprox
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! BK (5.23). A common cap radius controls all leading bend coordinates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_double_quad_near (s : Seed) (z t x y : BisectorSphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      ∀ z' ∈ bisectorCap z R, ∀ t' ∈ bisectorCap t R,
        ∀ x' ∈ bisectorCap x R, ∀ y' ∈ bisectorCap y R, ∀ i : Fin 4,
          |spinDoubleQuad s z' t' x' y' i - spinDoubleQuad s z t x y i| ≤ ε := by
  let C := BisectorSphere × BisectorSphere × BisectorSphere × BisectorSphere
  let q : C := (z,t,x,y)
  let F (u : C) := spinDoubleQuad s u.1 u.2.1 u.2.2.1 u.2.2.2
  have hc : ContinuousAt F q := (spin_double_quad_continuous s).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro z' hz t' ht x' hx y' hy i
  have h (u v : BisectorSphere) (hu : u ∈ bisectorCap v (min δ 1)) : dist u v < δ :=
    (show dist u v < min δ 1 from hu).trans_le (min_le_left _ _)
  have hq : dist ((z',t',x',y') : C) q < δ := by
    simp only [q, Prod.dist_eq, max_lt_iff]
    exact ⟨h _ _ hz, h _ _ ht, h _ _ hx, h _ _ hy⟩
  have hi := (dist_pi_lt_iff hε).mp (hd hq) i
  exact (by simpa only [F, q, Real.dist_eq] using hi :
    |spinDoubleQuad s z' t' x' y' i - spinDoubleQuad s z t x y i| < ε).le

end Kontorovich.ApollonianLocalGlobal
