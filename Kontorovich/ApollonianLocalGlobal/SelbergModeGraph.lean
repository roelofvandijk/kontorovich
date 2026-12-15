module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeGreen
public import Kontorovich.ApollonianLocalGlobal.SelbergBruhat
import Mathlib.Tactic

/-! Compact Fourier tests realize the graph of the hyperbolic Laplacian.
The adjoint of the mass map turns convergence of both L² components into
strong convergence in the form domain. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped ContDiff InnerProductSpace MatrixGroups Topology

theorem selbergMode_graph {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    let a := 2 * Real.pi * ((m : ℝ) / N)
    ∃ f g : Lp ℂ 2 (hypMeas N),
      (⇑f =ᵐ[hypMeas N] fun z => selbergModePeriod N m φ (ofUHP z)) ∧
      (⇑g =ᵐ[hypMeas N] fun z => selbergModePeriod N m (selbergModeLap a φ) (ofUHP z)) ∧
      selbergMass N (selbergMassLift N (f + g)) = f := by
  intro a
  have hp := selbergModeLap_smooth a hφ
  have hcp : HasCompactSupport (selbergModeLap a φ) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (selbergModeLap_support a φ)
  have hsp := (selbergModeLap_support a φ).trans hs
  have hx := selbergModePeriod_test h4 hm hφ hc hs
  have hy := selbergModePeriod_test h4 hm hp hcp hsp
  let X : SobH N := ⟨embedTest N _ hx, (testSubmodule N).le_topologicalClosure ⟨_,hx,rfl⟩⟩
  let Y := embedTest N _ hy
  refine ⟨X.1 0,Y 0,(isTestFn_memLp hx).1.coeFn_toLp,(isTestFn_memLp hy).1.coeFn_toLp,?_⟩
  suffices hh : selbergMassLift N (X.1 0 + Y 0) = X by rw [hh]; rfl
  apply ext_inner_right ℂ
  intro u
  let K := {v : AmbH N | ⟪X.1 1,v 1⟫_ℂ + ⟪X.1 2,v 2⟫_ℂ = ⟪Y 0,v 0⟫_ℂ}
  have hK : IsClosed K := isClosed_eq
    ((continuous_const.inner (PiLp.continuous_apply 2 _ 1)).add
      (continuous_const.inner (PiLp.continuous_apply 2 _ 2)))
    (continuous_const.inner (PiLp.continuous_apply 2 _ 0))
  have ht : (testSubmodule N : Set (AmbH N)) ⊆ K := by
    rintro _ ⟨v,hv,rfl⟩
    exact (selbergMode_gradient_inner h4 hm hφ hc hs hv).trans
      ((selbergMode_green_strip h4 hm hφ hc hs hv).trans
        (selberg_seed_mass_test h4 hm hp hcp hsp hv).2.symm)
  have hh : ⟪X.1 1,u.1 1⟫_ℂ + ⟪X.1 2,u.1 2⟫_ℂ = ⟪Y 0,u.1 0⟫_ℂ := closure_minimal ht hK u.2
  rw [selbergMassLift, ContinuousLinearMap.adjoint_inner_left, inner_add_left]
  change ⟪X.1 0,u.1 0⟫_ℂ + ⟪Y 0,u.1 0⟫_ℂ = ⟪X.1,u.1⟫_ℂ
  rw [PiLp.inner_apply,Fin.sum_univ_three,add_assoc,hh]

theorem selbergMode_graph_limit {N : ℕ} [NeZero N]
    {f g : ℕ → Lp ℂ 2 (hypMeas N)} {F G : Lp ℂ 2 (hypMeas N)}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (h : ∀ i, selbergMass N (selbergMassLift N (f i + g i)) = f i) :
    selbergMass N (selbergMassLift N (F + G)) = F := by
  have ht := ((selbergMass N).continuous.tendsto _).comp
    (((selbergMassLift N).continuous.tendsto _).comp (hf.add hg))
  exact tendsto_nhds_unique ht (hf.congr (fun i => (h i).symm))

theorem selbergMode_graph_resolvent {N : ℕ} [NeZero N]
    (F G : Lp ℂ 2 (hypMeas N)) (b c : ℂ)
    (h : selbergMass N (selbergMassLift N (F + (b • F + c • G))) = F) :
    ∃ P : SobH N, selbergMass N P = F ∧
      (1 - (1 + b) • gramM N) P = c • selbergMassLift N G := by
  let P := selbergMassLift N (F + (b • F + c • G))
  refine ⟨P,h,?_⟩
  have he : gramM N P = selbergMassLift N F := by
    apply ext_inner_left ℂ
    intro x
    rw [inner_gramM, selbergMassLift, ContinuousLinearMap.adjoint_inner_right]
    change ⟪selbergMass N x,selbergMass N P⟫_ℂ = _
    rw [show selbergMass N P = F from h]
  change P - (1 + b) • gramM N P = _
  rw [he]
  unfold P
  rw [map_add,map_add,map_smul,map_smul,add_smul,one_smul]
  abel

end Kontorovich.ApollonianLocalGlobal
