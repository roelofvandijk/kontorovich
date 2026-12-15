module

public import Kontorovich.ApollonianLocalGlobal.BisectorGroundModel
import Kontorovich.ApollonianLocalGlobal.BisectorEigenBound
import Kontorovich.ApollonianLocalGlobal.BisectorSobolev
import Mathlib.Analysis.Convex.Integral
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! BK (4.7) and (4.10). The normalized ground generator has a single
complementary spectral atom. Realize its cyclic span on the sphere. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Classical Topology
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V) {e : V} {s : ℝ}

theorem bcr_action_identify (g : BKSpinGroup) (f : BisectorSphere → ℂ) (x : BisectorSphere) :
    psActSph (s : ℂ) g f x =
      (psKernel s (spinFoot g) x.val : ℂ) * f (bkBoundaryAction g⁻¹ x) := by
  have ha : boundarySphereAction g⁻¹ x = bkBoundaryAction g⁻¹ x := by
    apply spinLine_injective
    rw [spinLine_boundarySphereAction,spinLine_bkBoundaryAction]
  have hc : orbitalPair (spinFoot g) (spinLine x) = sphCocycle g⁻¹ x :=
    orbitalPair_eq_trace_inv g x
  rw [psActSph,ha,← orbitalPair_ratio _ (spinFoot_mem g),hc,abs_of_pos (sphCocycle_pos _ _),
    ← Complex.ofReal_neg,← Complex.ofReal_cpow (sphCocycle_pos _ _).le]

theorem bcr_dirac_transfer (hs : 1 < s) (hs' : s < 2) (he : ‖e‖ = 1)
    (hcoeff : ∀ g, ⟪ρ.operator g e,e⟫_ℂ = bkSphericalCoefficient s g)
    {ι κ : Type} (I : Finset ι) (J : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (gi : ι → BKSpinGroup) (hj : κ → BKSpinGroup) (m n : ℕ) (g : BKSpinGroup) :
    let v := ∑ i ∈ I, a i • ρ.operator (gi i) e
    let w := ∑ j ∈ J, b j • ρ.operator (hj j) e
    let F := fun x => ∑ i ∈ I, a i * psActSph (s : ℂ) (gi i) (fun _ => 1) x
    let G := fun x => ∑ j ∈ J, b j * psActSph (s : ℂ) (hj j) (fun _ => 1) x
    ⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ =
      sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m F))) (sphKProj n G) := by
  let rep : BKSphericalSpectralRep ρ e := {
    ν_temp := 0
    ν_comp := Measure.dirac s
    finite_temp := inferInstance
    finite_comp := inferInstance
    comp_support := by simp [Measure.dirac_apply',hs,hs'.le]
    total_mass := by simp [Measure.real,he]
    coeff_eq := fun g => by simp [hcoeff] }
  have hx : rep.ν_comp (Ioc s 2) = 0 := by simp [rep,Measure.dirac_apply']
  have h := (bkCyclic_finset_transfer ρ rep hs' hx I J a b gi hj m n g).1
  simpa only [rep,integral_zero_measure,zero_add,integral_dirac] using h

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
local instance (priority := low) bcrReal {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W

@[expose] public def bcrOrbitFunction (s : ℝ) (g : BKSpinGroup) : C(BisectorSphere, ℂ) :=
  ⟨fun x => (psKernel s (spinFoot g) x.val : ℂ),
    Complex.continuous_ofReal.comp (bcr_kernel_continuous s g)⟩

/-- Closed graph of the map from ground translates to their Poisson kernels.
We use its two coordinates together to keep the exact Hilbert pairing. -/
@[expose] public def bcrOrbitGraph (e : V) (s : ℝ) : Submodule ℂ (V × C(BisectorSphere, ℂ)) :=
  (Submodule.span ℂ (Set.range fun g => (ρ.operator g e, bcrOrbitFunction s g))).topologicalClosure

omit [CompleteSpace V] in
theorem bcr_rotate_graph {v : V} {F : C(BisectorSphere, ℂ)}
    (h : (v,F) ∈ bcrOrbitGraph ρ e s) (k : bkRayleighCompactSubgroup) :
    (ρ.operator k.val v, F.comp ⟨boundarySphereAction k.val⁻¹,
      boundarySphereAction_continuous _⟩) ∈ bcrOrbitGraph ρ e s := by
  let k' : C(BisectorSphere,BisectorSphere) :=
    ⟨boundarySphereAction k.val⁻¹,boundarySphereAction_continuous _⟩
  let L := ((ρ.operator k.val).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
    (ContinuousMap.compCLM ℂ k' (M := ℂ))
  have hs : bcrOrbitGraph ρ e s ≤ (bcrOrbitGraph ρ e s).comap L.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      change (ρ.operator k.val (ρ.operator g e), (bcrOrbitFunction s g).comp k') ∈ bcrOrbitGraph ρ e s
      have hx : (bcrOrbitFunction s g).comp k' = bcrOrbitFunction s (k.val*g) := by
        ext x
        have ha (a : BKSpinGroup) (y : BisectorSphere) :
            bcrOrbitFunction s a y = psActSph (s : ℂ) a (fun _ => 1) y := by
          rw [bcr_action_identify,mul_one]; rfl
        rw [ContinuousMap.comp_apply,ha,ha,psActSph_mul,psActSph_k]
        rfl
      rw [hx,← ρ.map_mul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (k.val*g)))
    exact (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact hs h

theorem bcr_kproj_graph {v : V} {F : C(BisectorSphere, ℂ)}
    (h : (v,F) ∈ bcrOrbitGraph ρ e s) (m : ℕ) :
    (sphProj ρ m v, (⟨sphKProj m F, sphKProj_continuous m F.continuous⟩ : C(BisectorSphere, ℂ))) ∈
      bcrOrbitGraph ρ e s := by
  let R (k : bkRayleighCompactSubgroup) := F.comp (⟨boundarySphereAction k.val⁻¹,
    boundarySphereAction_continuous _⟩ : C(BisectorSphere,BisectorSphere))
  have hc : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc := (liftKAction_continuous_prod 1).comp
      (continuous_swap : Continuous (Prod.swap : bkRayleighCompactSubgroup × BisectorSphere → _))
    simp only [inv_one,boundarySphereAction_one,Function.comp_def] at hc
    exact F.continuous.comp hc
  let P := fun k : bkRayleighCompactSubgroup =>
    (bkSU2Char m k : ℂ) • (ρ.operator k.val v, R k)
  have hi : Integrable P liftKHaar :=
    ((liftSU2Char_continuous m).smul (((ρ.strong_continuous v).comp continuous_subtype_val).prodMk hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : (∫ k, P k ∂liftKHaar) ∈ bcrOrbitGraph ρ e s :=
    ((bcrOrbitGraph ρ e s).restrictScalars ℝ).convex.integral_mem
      (Submodule.isClosed_topologicalClosure _)
      (Eventually.of_forall fun k => (bcrOrbitGraph ρ e s).smul_mem _ (bcr_rotate_graph ρ h k)) hi
  have he : (∫ k, P k ∂liftKHaar) =
      (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar,
       ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • R k ∂liftKHaar) :=
    Prod.ext (fst_integral hi) (snd_integral hi)
  rw [he] at hh
  have h2 := (bcrOrbitGraph ρ e s).smul_mem ((m:ℂ)+1) hh
  convert h2 using 1
  apply Prod.ext
  · rfl
  · ext x
    change sphKProj m F x = ((m:ℂ)+1) * (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • R k ∂liftKHaar) x
    rw [ContinuousMap.integral_apply (show Integrable (fun k => (bkSU2Char m k : ℂ) • R k) liftKHaar from hi.snd)]
    rfl

omit [CompleteSpace V] in
theorem bcr_projected_size (hs : 1 < s) (hs' : s < 2)
    {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hl : ∀ l : ℕ, ((l:ℝ)+1)^(-2*p) ≤ C * compEig s l)
    {F : BisectorSphere → ℂ} (hf : Continuous F) (m : ℕ) {u : V}
    (hu : ⟪u,u⟫_ℂ = sphInner (compIntertwiner s (psActSph (s:ℂ) 1 (sphKProj m F))) (sphKProj m F))
    (x : BisectorSphere) :
    ‖sphKProj m F x‖ ≤ Real.sqrt C * ((m:ℝ)+1)^(p+1/2) * ‖u‖ := by
  rcases Nat.even_or_odd m with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [← two_mul l] at hu ⊢
    let D := 2*(l:ℝ)+1
    let A := ∫ z, ‖sphKProj (2*l) F z‖ ^ 2 ∂liftSphereProb
    have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hD : 0 < D := by unfold D; positivity
    have hu' : ‖u‖^2 = compEig s l * A := by
      have hh := congrArg Complex.re hu
      change RCLike.re ⟪u,u⟫_ℂ = _ at hh
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hh
      have h1 : sphInner (compIntertwiner s (sphKProj (2*l) F)) (sphKProj (2*l) F) =
          ((compEig s l * A : ℝ):ℂ) := by
        unfold sphInner A
        simp_rw [compIntertwiner_on_sphKProj hs hs' l hf, star_mul, Complex.star_def, Complex.conj_ofReal]
        rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [mul_comm (starRingEnd ℂ (sphKProj (2*l) F z)) (compEig s l : ℂ), mul_assoc,
          Complex.conj_mul', Complex.ofReal_pow]
      rw [show psActSph (s:ℂ) 1 (sphKProj (2*l) F) = sphKProj (2*l) F from funext (psActSph_one _ _),h1] at hh
      simpa using hh
    have hb : D^(-2*p) ≤ C * compEig s l :=
      (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (l:ℝ)+1) (by unfold D; linarith) (by linarith)).trans (hl l)
    have hA' : A ≤ D^(2*p)*(C*‖u‖^2) := by
      rw [hu',← mul_assoc C,← mul_assoc]
      have h := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hD.le (2*p))
      rw [← Real.rpow_add hD,show 2*p + -2*p = 0 by ring,Real.rpow_zero] at h
      exact le_mul_of_one_le_left hA h
    refine (sphKProj_sup_le l hf x).trans ?_
    push_cast
    change Real.sqrt D * Real.sqrt A ≤ Real.sqrt C * D^(p+1/2) * ‖u‖
    have h := Real.sqrt_le_sqrt hA'
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hC.le,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_eq_rpow (D^(2*p)),← Real.rpow_mul hD.le,show 2*p*(1/2)=p by ring] at h
    rw [Real.rpow_add hD,← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by ring)
  · rw [sphKProj_odd_eq_zero l hf,norm_zero]
    positivity

theorem bcr_projected_span_bound (hs : 1 < s) (hs' : s < 2) (he : ‖e‖ = 1)
    (hcoeff : ∀ g, ⟪ρ.operator g e,e⟫_ℂ = bkSphericalCoefficient s g)
    {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hl : ∀ l : ℕ, ((l:ℝ)+1)^(-2*p) ≤ C * compEig s l)
    {y : V × C(BisectorSphere, ℂ)}
    (hy : y ∈ Submodule.span ℂ (Set.range fun g => (ρ.operator g e, bcrOrbitFunction s g)))
    (m : ℕ) (x : BisectorSphere) :
    ‖sphKProj m y.2 x‖ ≤ Real.sqrt C * ((m:ℝ)+1)^(p+1/2) * ‖sphProj ρ m y.1‖ := by
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_span_set.mp hy
  let G (i : V × C(BisectorSphere,ℂ)) := if h : i ∈ a.support then Classical.choose (ha h) else 1
  have hG (i) (hi : i ∈ a.support) : (ρ.operator (G i) e, bcrOrbitFunction s (G i)) = i := by
    simpa only [G,dite_eq_left hi] using Classical.choose_spec (ha hi)
  have heq : a.sum (fun i z => z • i) =
      ∑ i ∈ a.support, a i • (ρ.operator (G i) e, bcrOrbitFunction s (G i)) := by
    rw [Finsupp.sum]; exact Finset.sum_congr rfl fun i hi => by rw [hG i hi]
  rw [heq]
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]
  have h := bcr_dirac_transfer ρ hs hs' he hcoeff a.support a.support a a G G m m 1
  dsimp only at h
  rw [ρ.map_one] at h
  have heq' : ⇑(∑ i ∈ a.support, a i • bcrOrbitFunction s (G i)) =
      fun x => ∑ i ∈ a.support, a i * psActSph (s:ℂ) (G i) (fun _ => 1) x := by
    funext z
    simp [ContinuousMap.sum_apply,bcr_action_identify,bcrOrbitFunction]
  rw [heq']
  exact bcr_projected_size hs hs' hp hC hl
    (continuous_finsetSum _ fun _ _ => continuous_const.mul (psActSph_continuous _ _ continuous_const)) m h x

theorem bcr_projected_model (hs : 1 < s) (hs' : s < 2) (he : ‖e‖ = 1)
    (hcoeff : ∀ g, ⟪ρ.operator g e,e⟫_ℂ = bkSphericalCoefficient s g)
    {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hl : ∀ l : ℕ, ((l:ℝ)+1)^(-2*p) ≤ C * compEig s l)
    {v : V} (hv : v ∈ (⨆ g : BKSpinGroup, ℂ ∙ ρ.operator g e).topologicalClosure) (m : ℕ) :
    ∃ F : C(BisectorSphere, ℂ), (sphProj ρ m v,F) ∈ bcrOrbitGraph ρ e s ∧
      ‖F‖ ≤ Real.sqrt C * ((m:ℝ)+1)^(p+1/2) * ‖sphProj ρ m v‖ := by
  let S := Submodule.span ℂ (Set.range fun g => (ρ.operator g e,bcrOrbitFunction s g))
  let D := Real.sqrt C * ((m:ℝ)+1)^(p+1/2)
  have hD : 0 < D := by unfold D; positivity
  have hm : (⨆ g : BKSpinGroup, ℂ ∙ ρ.operator g e) ≤ S.map (LinearMap.fst ℂ V C(BisectorSphere,ℂ)) := by
    refine iSup_le fun g => (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    exact ⟨_,Submodule.subset_span (Set.mem_range_self g),rfl⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_seq_limit.mp
    (show v ∈ closure (↑(⨆ g : BKSpinGroup, ℂ ∙ ρ.operator g e) : Set V) from hv)
  choose Y hY hY' using fun n => (show ∃ z ∈ S, z.1 = y n from hm (hy n))
  let U := fun n => sphProj ρ m (y n)
  let F : ℕ → C(BisectorSphere,ℂ) := fun n => ⟨sphKProj m (Y n).2,
    sphKProj_continuous m (Y n).2.continuous⟩
  have ht : Tendsto U atTop (𝓝 (sphProj ρ m v)) := ((sphProj ρ m).continuous.tendsto _).comp hy'
  have hb (i j : ℕ) : dist (F i) (F j) ≤ D * dist (U i) (U j) := by
    rw [dist_eq_norm,dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have h := bcr_projected_span_bound ρ hs hs' he hcoeff hp hC hl (S.sub_mem (hY i) (hY j)) m x
    have H (n : ℕ) : Integrable (fun k : bkRayleighCompactSubgroup =>
        (bkSU2Char m k : ℂ) * (Y n).2 (boundarySphereAction k.val⁻¹ x)) liftKHaar :=
      ((liftSU2Char_continuous m).mul ((Y n).2.continuous.comp
        (by simpa only [Function.comp_def,inv_one,boundarySphereAction_one] using
          (liftKAction_continuous_prod 1).comp (continuous_const.prodMk continuous_id :
            Continuous (fun k : bkRayleighCompactSubgroup => (x,k)))))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
    simp only [Prod.fst_sub,Prod.snd_sub,hY',map_sub,sphKProj,ContinuousMap.sub_apply,
      mul_sub,integral_sub (H i) (H j)] at h
    exact h
  have hF : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/D) (div_pos hε hD)
    exact ⟨N,fun i hi j hj => lt_of_le_of_lt (hb i j) ((lt_div_iff₀' hD).mp (hN i hi j hj))⟩
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨G,?_,?_⟩
  · apply (show IsClosed (bcrOrbitGraph ρ e s : Set _) from Submodule.isClosed_topologicalClosure _).mem_of_tendsto (ht.prodMk_nhds hG)
    refine Eventually.of_forall fun n => ?_
    have h := bcr_kproj_graph ρ (v := (Y n).1) (F := (Y n).2) (e := e) (s := s)
      (S.le_topologicalClosure (hY n)) m
    rw [hY'] at h
    exact h
  · apply le_of_tendsto_of_tendsto hG.norm (ht.norm.const_mul D)
    refine Eventually.of_forall fun n => (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have h := bcr_projected_span_bound ρ hs hs' he hcoeff hp hC hl (hY n) m x
    rw [hY'] at h
    exact h

/-- Smooth vectors in the cyclic ground representation have continuous sphere
representatives. The bound is uniform over the representation and vector. -/
public theorem bcr_smooth_model (hs : 1 < s) (hs' : s < 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
      [CompleteSpace W] (τ : BKUnitaryAction W) (u : W), ‖u‖ = 1 →
      (∀ g, ⟪τ.operator g u,u⟫_ℂ = bkSphericalCoefficient s g) →
      ∀ v : W, v ∈ (⨆ g : BKSpinGroup, ℂ ∙ τ.operator g u).topologicalClosure →
      bkSmoothVector τ v →
      ∃ F : C(BisectorSphere, ℂ), (v,F) ∈ bcrOrbitGraph τ u s ∧ ‖F‖ ≤ D * bkSobolevTwo τ v := by
  obtain ⟨p,C,hp,hp',hC,hl⟩ := bisectorEigenBound hs hs'
  obtain ⟨A,hA,hA'⟩ := bkIsotypic_rpow_summable_and_tsum_le_sobolevTwo (p+1/2) (by linarith)
  refine ⟨Real.sqrt C * A,by positivity,?_⟩
  intro W _ _ _ τ u hu hcoeff v hv hsm
  choose F hF hb using bcr_projected_model τ hs hs' hu hcoeff hp hC hl hv
  obtain ⟨hsum,hb'⟩ := hA' τ v (fun m => sphProj τ m v) (sphProj_pairwise_orth τ v)
    (sphProj_casimir_eq τ hsm)
  have hle (m : ℕ) : ‖F m‖ ≤ Real.sqrt C * (((m:ℝ)+1)^(p+1/2) * ‖sphProj τ m v‖) :=
    (hb m).trans_eq (mul_assoc _ _ _)
  have htot := hsum.mul_left (Real.sqrt C)
  have hf := Summable.of_norm_bounded htot hle
  have hfn : Summable (fun m => ‖F m‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle htot
  refine ⟨∑' m, F m,?_,?_⟩
  · have hpair := (sphProj_hasSum τ v).prodMk hf.hasSum
    exact (show IsClosed (bcrOrbitGraph τ u s : Set _) from Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      hpair (Eventually.of_forall fun I => (bcrOrbitGraph τ u s).sum_mem fun i _ => hF i)
  · refine (norm_tsum_le_tsum_norm hfn).trans ((Summable.tsum_le_tsum hle hfn htot).trans ?_)
    rw [tsum_mul_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)

end Kontorovich.ApollonianLocalGlobal
