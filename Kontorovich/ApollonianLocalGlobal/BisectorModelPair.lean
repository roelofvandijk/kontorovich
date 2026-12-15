module

public import Kontorovich.ApollonianLocalGlobal.BisectorModelTransfer
public import Kontorovich.ApollonianLocalGlobal.BisectorRiesz
import all Kontorovich.ApollonianLocalGlobal.BisectorModelTransfer
import all Kontorovich.ApollonianLocalGlobal.BisectorRiesz
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Identify the Hilbert pairing of cyclic vectors in the sphere realization of BK (4.7). -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Classical Topology
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : BKUnitaryAction V) {e : V} {s : ℝ}

theorem bcr_sphInner_flip (f h : BisectorSphere → ℂ) :
    star (sphInner f h) = sphInner h f := by
  unfold sphInner
  rw [Complex.star_def,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

theorem bcr_graph_functional {v w : V} {F : C(BisectorSphere, ℂ)}
    (h : (v,F) ∈ bcrOrbitGraph ρ e s) (H : BisectorSphere → ℂ) (hH : Continuous H)
    (ht : ∀ a, ⟪w,ρ.operator a e⟫_ℂ = sphInner H (bcrOrbitFunction s a)) :
    ⟪w,v⟫_ℂ = sphInner H F := by
  let L : C(BisectorSphere,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun G => sphInner H G
    map_add' := by
      intro G J
      have hi (A : C(BisectorSphere,ℂ)) : Integrable (fun x => star (H x) * A x) liftSphereProb :=
        (hH.star.mul A.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [sphInner,ContinuousMap.add_apply,mul_add,integral_add (hi G) (hi J)]
    map_smul' := by
      intro a G
      simp only [sphInner,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring) }
  let H' : C(BisectorSphere,ℂ) := ⟨H,hH⟩
  have hb (G : C(BisectorSphere,ℂ)) : ‖L G‖ ≤ ‖H'‖ * ‖G‖ := by
    change ‖∫ x, star (H x) * G x ∂liftSphereProb‖ ≤ _
    simpa using (norm_integral_le_of_norm_le_const (μ := liftSphereProb)
      (f := fun x => star (H x) * G x) (C := ‖H'‖ * ‖G‖) (Eventually.of_forall fun x => by
        rw [norm_mul,norm_star]; exact mul_le_mul (H'.norm_coe_le_norm x) (G.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _)))
  let T := ((innerSL ℂ w).comp (ContinuousLinearMap.fst ℂ V C(BisectorSphere,ℂ))) -
    ((L.mkContinuous _ hb).comp (ContinuousLinearMap.snd ℂ V C(BisectorSphere,ℂ)))
  have ht' : bcrOrbitGraph ρ e s ≤ T.ker := by
    apply Submodule.topologicalClosure_minimal _ _ T.isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact sub_eq_zero.mpr (ht a)
  exact sub_eq_zero.mp (show ⟪w,v⟫_ℂ - sphInner H F = 0 from ht' h)

theorem bcr_graph_generator {v : V} {F : C(BisectorSphere, ℂ)}
    (hs : 1 < s) (hs' : s < 2)
    (hcoeff : ∀ a, ⟪ρ.operator a e,e⟫_ℂ = bkSphericalCoefficient s a)
    (h : (v,F) ∈ bcrOrbitGraph ρ e s) (g : BKSpinGroup) :
    ⟪ρ.operator g v,e⟫_ℂ = sphInner (psActSph (s:ℂ) g F) (fun _ => 1) := by
  let H := psActSph (2-star (s:ℂ)) g⁻¹ (fun _ => 1)
  have hc : Continuous H := psActSph_continuous _ _ continuous_const
  rw [bkUnitaryAction_inner_inv,psActSph_inner_adjoint _ _ F.continuous continuous_const,
    ← bcr_sphInner_flip,← inner_conj_symm]
  apply congrArg (starRingEnd ℂ)
  apply bcr_graph_functional ρ h H hc
  intro a
  rw [← inner_conj_symm,← bcr_sphInner_flip,← bkUnitaryAction_inner_inv,← ρ.map_mul,hcoeff]
  have ha : ⇑(bcrOrbitFunction s a) = psActSph (s:ℂ) a (fun _ => 1) := by
    funext x; rw [bcr_action_identify,mul_one]; rfl
  rw [ha]
  unfold H
  rw [← psActSph_inner_adjoint _ _ (psActSph_continuous _ _ continuous_const) continuous_const,
    ← funext (psActSph_mul _ _ _ _),psActSph_spherical_comp hs hs']
  rfl

public theorem bcr_model_pair {v w : V} {F G : C(BisectorSphere, ℂ)}
    (hs : 1 < s) (hs' : s < 2)
    (hcoeff : ∀ a, ⟪ρ.operator a e,e⟫_ℂ = bkSphericalCoefficient s a)
    (hv : (v,F) ∈ bcrOrbitGraph ρ e s) (hw : (w,G) ∈ bcrOrbitGraph ρ e s) (g : BKSpinGroup) :
    ⟪ρ.operator g v,w⟫_ℂ =
      ∫ x, bcrRiesz s G x * (star (F (bkBoundaryAction g⁻¹ x)) *
        (psKernel s (spinFoot g) x.val : ℂ)) ∂bkSphereArea := by
  let A := psActSph (s:ℂ) g F
  have hc : Continuous A := psActSph_continuous _ _ F.continuous
  have ht : Continuous (compIntertwiner s A) := by
    rw [← funext (bcrRiesz_eq_compIntertwiner s A)]
    exact bcrRiesz_continuous hs hs' hc
  have hu (a : BKSpinGroup) : ⟪ρ.operator g v,ρ.operator a e⟫_ℂ =
      sphInner (compIntertwiner s A) (bcrOrbitFunction s a) := by
    have ha : ⇑(bcrOrbitFunction s a) = psActSph (s:ℂ) a (fun _ => 1) := by
      funext x; rw [bcr_action_identify,mul_one]; rfl
    have he : ⟪ρ.operator g v,ρ.operator a e⟫_ℂ = ⟪ρ.operator (a⁻¹*g) v,e⟫_ℂ := by
      rw [ρ.map_mul,bkUnitaryAction_inner_inv ρ a⁻¹,inv_inv]
    rw [he,bcr_graph_generator ρ hs hs' hcoeff hv,ha,
      compIntertwiner_symm hs hs' hc (psActSph_continuous _ _ continuous_const),
      funext (compIntertwiner_intertwine hs hs' a continuous_const),
      funext (compIntertwiner_one hs hs'),funext (psActSph_mul _ a⁻¹ g _),
      psActSph_inner_adjoint _ _ hc continuous_const,inv_inv]
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_ofNat,A]
  rw [bcr_graph_functional ρ hw _ ht hu,compIntertwiner_symm hs hs' hc G.continuous,
    sphInner,← bcrRiesz_area_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [A]
  rw [bcr_action_identify,bcrRiesz_eq_compIntertwiner,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

public theorem bcr_model_test {v : V} {F : C(BisectorSphere, ℂ)}
    (hs : 1 < s) (hs' : s < 2)
    (hcoeff : ∀ a, ⟪ρ.operator a e,e⟫_ℂ = bkSphericalCoefficient s a)
    (hv : (v,F) ∈ bcrOrbitGraph ρ e s) (g : BKSpinGroup) :
    ⟪ρ.operator g e,v⟫_ℂ =
      ∫ x, (psKernel s (spinFoot g) x.val : ℂ) * bcrRiesz s F x ∂bkSphereArea := by
  have h : (e,(1:C(BisectorSphere,ℂ))) ∈ bcrOrbitGraph ρ e s := by
    have hh : (ρ.operator 1 e,bcrOrbitFunction s 1) ∈ bcrOrbitGraph ρ e s :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self 1))
    have h1 : bcrOrbitFunction s 1 = 1 := by
      ext x
      have hh := bcr_action_identify (s := s) 1 (fun _ => 1) x
      rw [psActSph_one,mul_one] at hh
      exact hh.symm
    rw [ρ.map_one,h1] at hh
    exact hh
  rw [bcr_model_pair ρ hs hs' hcoeff h hv]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

end Kontorovich.ApollonianLocalGlobal
