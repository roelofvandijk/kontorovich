module
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

noncomputable section
@[expose] public section
open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology
namespace Kontorovich.ApollonianLocalGlobal

/-- The trace-one matrix of an interior orbit point in the projective
compactification. -/
def boundaryOrbitMatrix (g : BisectorSL2) : BisectorMatrix :=
  (bisectorFrobeniusSq g : ℂ)⁻¹ • bisectorHyperbolicAction g 1

/-- The extended action is conjugation followed by trace normalization. -/
def boundaryProjectorAction (u : BisectorSL2) (P : BisectorMatrix) : BisectorMatrix :=
  let X := bisectorHyperbolicAction u P
  X.trace⁻¹ • X

private theorem boundary_conjugate_mul (u g : BisectorSL2) (P : BisectorMatrix) :
    bisectorHyperbolicAction u (bisectorHyperbolicAction g P) =
      bisectorHyperbolicAction (u * g) P := by
  simp [bisectorHyperbolicAction, Matrix.mul_assoc, Matrix.conjTranspose_mul]

private theorem boundary_conjugate_smul (u : BisectorSL2) (c : ℂ) (P : BisectorMatrix) :
    bisectorHyperbolicAction u (c • P) = c • bisectorHyperbolicAction u P := by
  simp [bisectorHyperbolicAction]

private theorem boundary_orbit_trace (g : BisectorSL2) :
    (bisectorHyperbolicAction g 1).trace = (bisectorFrobeniusSq g : ℂ) := by
  have hz (z : ℂ) : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj z
  simp [bisectorHyperbolicAction, bisectorFrobeniusSq, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hz]

/-- Trace normalization preserves exact left equivariance on orbit points. -/
theorem boundary_projector_action_orbit (u g : BisectorSL2) :
    boundaryProjectorAction u (boundaryOrbitMatrix g) = boundaryOrbitMatrix (u * g) := by
  have hpos (v : BisectorSL2) : (bisectorFrobeniusSq v : ℂ) ≠ 0 := by
    have hn : (v : BisectorMatrix) ≠ 0 := by
      intro he
      have hd : (v : BisectorMatrix).det = 1 := v.property
      simp [he] at hd
    have hnorm : ‖(v : BisectorMatrix)‖ ^ 2 = bisectorFrobeniusSq v := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
    have hh : 0 < bisectorFrobeniusSq v := hnorm ▸ sq_pos_of_pos (norm_pos_iff.mpr hn)
    exact_mod_cast hh.ne'
  simp only [boundaryProjectorAction, boundaryOrbitMatrix, boundary_conjugate_smul,
    boundary_conjugate_mul, Matrix.trace_smul, smul_eq_mul, boundary_orbit_trace, smul_smul]
  congr 1
  field_simp [hpos g, hpos (u * g)]

/-- The projective action is continuous at any point whose conjugate trace is
nonzero. -/
private theorem boundary_projector_action_continuousAt (u : BisectorSL2) (P : BisectorMatrix)
    (hP : (bisectorHyperbolicAction u P).trace ≠ 0) :
    ContinuousAt (boundaryProjectorAction u) P := by
  have hact : Continuous (bisectorHyperbolicAction u) := by
    unfold bisectorHyperbolicAction
    fun_prop
  have htrace : Continuous (fun X => (bisectorHyperbolicAction u X).trace) := by
    simp only [Matrix.trace]
    fun_prop
  exact (htrace.continuousAt.inv₀ hP).smul hact.continuousAt

/-- Every boundary projector lies in the continuity domain of the extended
action. Invertibility preserves the nonzero spinor spanning its line. -/
theorem boundary_projector_action_continuousAt_line (u : BisectorSL2) (z : BisectorSphere) :
    ContinuousAt (boundaryProjectorAction u) (spinLine z) := by
  apply boundary_projector_action_continuousAt
  let E := bisectorEulerSection z
  let B := (u : BisectorMatrix) * E
  let J : BisectorMatrix := !![1, 0; 0, 0]
  have hB : bisectorHyperbolicAction u (spinLine z) = B * J * Bᴴ := by
    rw [← bisectorEulerSection_projector z]
    simp [bisectorHyperbolicAction, B, E, J, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htrace : (B * J * Bᴴ).trace =
      ((Complex.normSq (B 0 0) + Complex.normSq (B 1 0) : ℝ) : ℂ) := by
    have hz (x : ℂ) : x * (starRingEnd ℂ) x = (Complex.normSq x : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj x
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, J, hz]
  rw [hB, htrace]
  intro ht
  have he : Complex.normSq (B 0 0) + Complex.normSq (B 1 0) = 0 := by exact_mod_cast ht
  have h₀ : B 0 0 = 0 := Complex.normSq_eq_zero.mp (by
    linarith only [he, Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
  have h₁ : B 1 0 = 0 := Complex.normSq_eq_zero.mp (by
    linarith only [he, Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
  have hinv : ((u⁻¹ : BisectorSL2) : BisectorMatrix) * (u : BisectorMatrix) = 1 := by
    change ((u⁻¹ * u : BisectorSL2) : BisectorMatrix) = ((1 : BisectorSL2) : BisectorMatrix)
    exact congrArg (fun m : BisectorSL2 => (m : BisectorMatrix)) (inv_mul_cancel u)
  have hzero (i : Fin 2) : E i 0 = 0 := by
    calc
      E i 0 = (((u⁻¹ : BisectorSL2) : BisectorMatrix) * B) i 0 := by
        dsimp only [B]
        rw [← Matrix.mul_assoc, hinv, one_mul]
      _ = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁]
  have hu : Eᴴ * E = 1 := (bisectorEulerSection_unitary z).2
  have hcontr := congrArg (fun M : BisectorMatrix => M 0 0) hu
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hzero] at hcontr

private theorem boundary_projector_cofinite (Γ : Subgroup BisectorSL2)
    (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite) :
    Tendsto (fun g : Γ => dist (spinLine (A.left g.val)) (boundaryOrbitMatrix g.val))
      cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := 32 * ‖(1 : BisectorMatrix)‖
  let T := max 3 (C / ε + 1)
  let S := {g : Γ | bisectorFrobeniusSq g.val < T}
  have hf : S.Finite := ((hfin T).preimage Subtype.val_injective.injOn).subset
    (fun g hg => ⟨g.property, hg⟩)
  filter_upwards [hf.compl_mem_cofinite] with g hg
  have hT : T ≤ bisectorFrobeniusSq g.val := le_of_not_gt hg
  have hthree : 3 ≤ bisectorFrobeniusSq g.val := (le_max_left _ _).trans hT
  have hheight : C / ε < bisectorFrobeniusSq g.val :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans hT)
  have hpos : 0 < bisectorFrobeniusSq g.val := by linarith
  have he := boundary_orbit_projector_error A g.val (by linarith only [hthree])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact he.trans_lt ((div_lt_iff₀ hpos).mpr (by
    have h := (div_lt_iff₀ hε).mp hheight
    simpa [C, mul_comm] using h))

/-- Outside a finite set of orbit elements the angular coordinate of a left
translate agrees arbitrarily closely with projective translation of the
original angular coordinate. -/
theorem boundary_projector_transport_error (Γ : Subgroup BisectorSL2)
    (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (u : Γ) :
    Tendsto (fun g : Γ => dist (boundaryProjectorAction u.val (spinLine (A.left g.val)))
      (spinLine (A.left (u * g).val))) cofinite (𝓝 0) := by
  let P (g : Γ) := spinLine (A.left g.val)
  let O (g : Γ) := boundaryOrbitMatrix g.val
  let a := boundaryProjectorAction u.val
  have hc : Continuous spinLine := by
    apply LipschitzWith.continuous (K := 4)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using spinLine_sub_norm_le x y
  have hK : IsCompact (Set.range spinLine) := isCompact_range hc
  have ha (X : BisectorMatrix) (hX : X ∈ Set.range spinLine) : ContinuousAt a X := by
    obtain ⟨z, rfl⟩ := hX
    exact boundary_projector_action_continuousAt_line _ _
  have hco (r : ℝ) (hr : 0 < r) : ∀ᶠ g : Γ in cofinite, dist (P g) (O g) < r := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
      Metric.tendsto_nhds.mp (boundary_projector_cofinite Γ A hfin) r hr
  have hinj : Function.Injective (fun g : Γ => u * g) := fun _ _ h => mul_left_cancel h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt a ha (Metric.dist_mem_uniformity hε₂))
  filter_upwards [hco η hη, hinj.tendsto_cofinite.eventually (hco (ε / 2) hε₂)]
    with g hg hgu
  have hp := @hsmall (P g) (O g) hg (show P g ∈ Set.range spinLine from ⟨A.left g.val, rfl⟩)
  have he : a (O g) = O (u * g) := boundary_projector_action_orbit u.val g.val
  change dist (a (P g)) (a (O g)) < ε / 2 at hp
  rw [he] at hp
  change dist (P (u * g)) (O (u * g)) < ε / 2 at hgu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle (a (P g)) (O (u * g)) (P (u * g))).trans_lt (by
    rw [dist_comm (O (u * g))]
    linarith only [hp, hgu])

end Kontorovich.ApollonianLocalGlobal
