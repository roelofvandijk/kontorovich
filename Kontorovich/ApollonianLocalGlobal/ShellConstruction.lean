module
public import Kontorovich.ApollonianLocalGlobal.ShellRegular
public import Kontorovich.ApollonianLocalGlobal.ShellExponents
public import Kontorovich.ApollonianLocalGlobal.ShellPower
public import Kontorovich.ApollonianLocalGlobal.ShellDyadicScale
public import Kontorovich.ApollonianLocalGlobal.ShellFibreScale
public import Kontorovich.ApollonianLocalGlobal.ShellFrequencies
public import Kontorovich.ApollonianLocalGlobal.ShellMajorScale
public import Kontorovich.ApollonianLocalGlobal.ShellModularScale
public import Kontorovich.ApollonianLocalGlobal.ShellSmallScale
public import Kontorovich.ApollonianLocalGlobal.ShellMediumCost
public import Kontorovich.ApollonianLocalGlobal.ShellLargeCost
public import Kontorovich.ApollonianLocalGlobal.ShellBlockTotals
public import Kontorovich.ApollonianLocalGlobal.ShellInnerScale
public import Kontorovich.ApollonianLocalGlobal.ShellVolumeScale
public import Kontorovich.ApollonianLocalGlobal.SpinInnerCells
public import Kontorovich.ApollonianLocalGlobal.SpinFirstBand
public import Kontorovich.ApollonianLocalGlobal.SpinFramePole
public import Kontorovich.ApollonianLocalGlobal.SpinSeedPole
public import Kontorovich.ApollonianLocalGlobal.SpinDoubleNear
public import Kontorovich.ApollonianLocalGlobal.SpinSlopeRange
public import Kontorovich.ApollonianLocalGlobal.SpinPoleValue
public import Kontorovich.ApollonianLocalGlobal.SpinSlopePerturb
public import Kontorovich.ApollonianLocalGlobal.SpinInnerError
public import Kontorovich.ApollonianLocalGlobal.SpinBoundaryData
public import Kontorovich.ApollonianLocalGlobal.SpinFrameCusp
public import Kontorovich.ApollonianLocalGlobal.SpinPoleCusp

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! The three inputs to the last application of shell_family_of_regular_counts.
The geometry statement includes the identification of the boundary measure.
The real-window statement is uniform in the target and spatial point.
Only the numerical selection depends on all the analytic constants. -/

/-- BK §4, (4.1)–(4.3). Construct Cartan coordinates, identify the exponent
and angular weak limit, and show that the six parabolic directions lie in its
support. Apply the global measure formula with depth ≤ t and rank ≤ 2.
The three geometric inputs are isolated in SpinBoundaryData. -/
theorem shell_base_geometry :
    ∃ (A : BisectorCartan) (δ M : ℝ) (ν : Measure BisectorSphere),
      IsProbabilityMeasure ν ∧
      δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A ∧ 1 < δ ∧ δ < 2 ∧
      bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν ∧ 0 < M ∧
      (∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
        rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
          M*(Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)))) ∧
      ∀ z : BisectorSphere, z = spinNorth ∨ z = spinSouth ∨
        (∃ (σ : Equiv.Perm (Fin 4)) (t : ℝ), 1 ≤ t ∧ t ≤ 9 ∧
          (t:ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ)) →
        ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal := by
  obtain ⟨A⟩ := apollonian_spin_cartan
  let δ := bisectorCriticalExponent (bkAppendixH3Subgroup 1) A
  obtain ⟨hd,hδ⟩ := apollonian_critical_exponent_bounds A
  obtain ⟨M,ν,hprob,hν,hM,hglobal,hpar⟩ :=
    spin_boundary_probability_and_cap_bound A δ rfl hd hδ
  refine ⟨A,δ,M,ν,hprob,rfl,hd,hδ,hν,hM,hglobal,?_⟩
  intro z hz
  apply hpar
  rcases hz with h | h | ⟨σ,t,ht,_,he⟩
  · exact exists_spin_pole_cusp z (Or.inl h)
  · exact exists_spin_pole_cusp z (Or.inr h)
  obtain ⟨u,hu,hu',hpow,hfix⟩ := exists_spin_frame_cusp σ
  refine ⟨u,hu,hu',hpow,?_⟩
  rw [← he,Matrix.mul_smul] at hfix
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht).ne'
  simpa only [inv_smul_smul₀ hn] using congrArg (fun X : BisectorMatrix => (t:ℂ)⁻¹ • X) hfix

/-- BK Lemma 5.4. Choose the frame ray (1,0,1,0), a seed pole and two
matching middle directions. Restrict the first height using spin_slope_range.
Use spinFirstBand_count and spin_inner_cells with r proportional to 1/K.
The two cap nets cost six powers of K. -/
theorem shell_window_data (s : Seed) (A₀ : BisectorCartan) (δ₀ D₀ α₀ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hd₁ : 1 < δ₀) (hd₂ : δ₀ < 2)
    (fixed : CapRate A₀ δ₀ 8 (1/2) ν)
    (moving : CapRate A₀ δ₀ D₀ α₀ ν)
    (hρ : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ t ∈ Set.Icc r (2*r), bisectorCapBoundaryBound ν D₀ α₀ x t)
    (hpoles : ∀ z : BisectorSphere, z = spinNorth ∨ z = spinSouth ∨
      (∃ (σ : Equiv.Perm (Fin 4)) (t : ℝ), 1 ≤ t ∧ t ≤ 9 ∧
        (t:ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ)) →
      ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal)
    (σ : Equiv.Perm (Fin 4)) :
    ∃ C m P : ℝ, 1/9 ≤ C ∧ 0 < m ∧ 1 ≤ P ∧
    ∀ (T₀ Y₁ Y₂ T X N K : ℝ), P ≤ Y₁ → P*K ≤ Y₂ → T₀ ≤ Y₂ → 2 < Y₂ →
      0 < T → 100 ≤ X → 0 < N → 1 ≤ K → Y₁*Y₂ = T →
      C*T*X^2 = (81/1000)*(2*N) →
    ∀ (n : ℕ), N ≤ n → (n:ℝ) ≤ 2*N → ∀ p : ℕ × ℕ,
      2*(p.1:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) →
      (p.2:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) →
      let L₁ := (spinList_exists Y₁).some
      let I₁ := L₁.indices
      let G₁ := L₁.lift
      let Ω := m*Y₁^δ₀
      let B := P*Y₁^δ₀*K^6
      let F := (80000:ℝ)
      ∃ (S : Finset ℕ) (V : ℕ → InnerCell ℕ),
      (S : Set ℕ).PairwiseDisjoint (fun i => (V i).points A₀) ∧
      (∀ i ∈ S, let X₀ := V i
      X₀.first ∈ I₁ ∧ 0 ≤ X₀.r ∧ X₀.r ≤ 2 ∧ 0 ≤ X₀.u ∧ X₀.u ≤ 2 ∧
      bisectorCapBoundaryBound ν D₀ α₀ X₀.left X₀.r ∧
      bisectorCapBoundaryBound ν D₀ α₀ X₀.right X₀.u ∧ T₀ ≤ X₀.lo ∧ X₀.lo ≤ X₀.hi) ∧
      (∀ i ∈ S, Y₂ ≤ (V i).lo ∧ (V i).lo + Y₂/(F*K) ≤ (V i).hi ∧ (V i).hi ≤ 2*Y₂) ∧
      (∀ i ∈ S, ∀ g ∈ (V i).region A₀,
      let m := bkAppendixSpinEmbedding (G₁ (V i).first).val * g
      T/100 < spinQuad s.bend m (σ 0) ∧ |spinCellValue s σ p m - n| < 2*N/K) ∧
      Ω ≤ (∑ i ∈ S, (V i).angular ν) ∧ (S.card:ℝ) ≤ B := by
  obtain ⟨z,y,C,hz,hy,hC,hquad⟩ := spin_double_pole s σ
  have hc : 0 < C := by linarith
  obtain ⟨R,hR,hR',hnear⟩ := spin_double_quad_near s z spinNorth spinNorth y
    (by positivity : 0 < C/4000000)
  have hr₂ : 0 < R/2 := by positivity
  have hr₂' : R/2 ≤ 1 := by linarith
  obtain ⟨u,hu,hbu⟩ := hρ z _ hr₂ hr₂'
  obtain ⟨v,hv,hbv⟩ := hρ (sphereNeg spinNorth) _ hr₂ hr₂'
  have hu₀ := hr₂.trans_le hu.1
  have hv₀ := hr₂.trans_le hv.1
  have hu₁ : u ≤ R := by linarith [hu.2]
  have hv₁ : v ≤ R := by linarith [hv.2]
  have hN := hpoles spinNorth (Or.inl rfl)
  have hnorth : sphereNeg spinNorth = spinSouth := by
    ext i
    fin_cases i <;> norm_num [sphereNeg, spinNorth, spinSouth]
  have hsouth : sphereNeg spinSouth = spinNorth := by
    rw [← hnorth, sphereNeg_invol]
  have hN' := hpoles (sphereNeg spinNorth) (Or.inr (Or.inl hnorth))
  have hy' := hpoles (sphereNeg y) (by
    rcases hy with rfl | rfl
    · exact Or.inr (Or.inl hnorth)
    · exact Or.inl hsouth)
  have hz' := hpoles z (Or.inr (Or.inr ⟨σ,hz⟩))
  obtain ⟨c,Y₀,hc₀,hy₀,hfirst⟩ := spinFirstBand_count A₀ δ₀ D₀ α₀ ν
    hd₁ hd₂ moving z (sphereNeg spinNorth) u v hu₀.le (by linarith) hv₀.le (by linarith)
    hbu hbv (hz' _ hu₀) (hN' _ hv₀)
  obtain ⟨C₃,Y₃,hC₃,hY₃,hcard⟩ := spinList_card_le_rpow A₀ δ₀ ν fixed
  obtain ⟨L,hL,herrors⟩ := spin_inner_errors s hR
  let m := min ((ν (bisectorCap spinNorth (R/2))).toReal/4913)
    ((ν (bisectorCap (sphereNeg y) (R/2))).toReal/4913)
  have hm : 0 < m := lt_min (div_pos (hN _ hr₂) (by norm_num)) (div_pos (hy' _ hr₂) (by norm_num))
  let Z := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  let P := max (max Y₀ Y₃) (max L (max (8192000000*‖Z‖/C) (C₃*512^2*L^6)))
  have hP : 1 ≤ P := hL.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C,c*m^2,P,hC,by positivity,hP,?_⟩
  intro T₀ Y₁ Y₂ T X N K h₁ h₂ hT₀ hy₂ hT hX hn hk hprod hscale n hlo hhi p hx hyx
  have hK := zero_lt_one.trans_le hk
  have hY₁ := zero_lt_one.trans_le (hP.trans h₁)
  have hY₂ : 0 < Y₂ := by linarith
  have hLP : L ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hL₀ := zero_lt_one.trans_le hL
  let G := (spinList_exists Y₁).some
  let r := 1/(L*K)
  obtain ⟨hr,hr',hrR,he,he'⟩ := herrors Y₁ Y₂ T X N C K G p hY₁ hY₂ hT hX hn hC hk hprod hscale
    ((mul_le_mul_of_nonneg_right hLP hK.le).trans h₂) hx hyx
  obtain ⟨a,b,ha,hab,hb,hgap,hslope⟩ := spin_slope_range hX hT hn hc hscale hlo hhi hx hyx
  obtain ⟨S,hS,hsize,hband⟩ := hfirst Y₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h₁))
    a b ha.le hab hb.le hgap G
  have hgood (i) (hi : i ∈ S) (x) (hxm : x ∈ bisectorCap spinNorth R)
      (w) (hwm : w ∈ bisectorCap y R) :
      let f := spinInnerSlope s σ (G.lift i) p x w
      T/50 < Y₂*spinInnerQuad s (G.lift i) x w (σ 0) ∧ 0 < f ∧
        (1+1/10000)*Y₂ ≤ (n:ℝ)/f ∧ (n:ℝ)/f ≤ (2-1/10000)*Y₂ := by
    intro f
    obtain ⟨g,hg,hge⟩ := hband i hi
    let H := bisectorFrobeniusSq g
    have hu' : A₀.left g ∈ bisectorCap z R :=
      lt_of_lt_of_le (show dist (A₀.left g) z < u from hg.1.2.2.1) hu₁
    have hv' : A₀.right g ∈ bisectorCap spinNorth R :=
      by
        have h : sphereNeg (A₀.right g) ∈ bisectorCap (sphereNeg spinNorth) v := hg.1.2.2.2.1
        have hm := sphereNeg_cap h
        rw [sphereNeg_invol] at hm
        exact lt_of_lt_of_le (show dist (A₀.right g) spinNorth < v from hm) hv₁
    have hH : H/Y₁ ∈ Set.Icc a b :=
      ⟨(le_div_iff₀ hY₁).mpr hg.2,(div_le_iff₀ hY₁).mpr hg.1.2.2.2.2.2.le⟩
    have ht := ha.trans_le hH.1
    have hH₁ : Y₁ < H := by simpa using (lt_div_iff₀ hY₁).mp ht
    have hH₂ : H ≤ 2*Y₁ := (div_le_iff₀ hY₁).mp (hH.2.trans hb.le)
    have hH₀ := (hy₀.trans_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h₁))).trans hH₁
    have hclose (j : Fin 4) :
        |(spinInnerQuad s (G.lift i) x w ∘ σ) j - H/Y₁*Y₁*C*(![1,0,1,0] : RealQuad) j| ≤ Y₁*C/1000000 := by
      have hdbl := spin_double_quad_signed A₀ s (G.lift i) x w g hge hH₀ (σ j)
      dsimp only at hdbl
      have he₁ := hdbl.trans (mul_le_mul_of_nonneg_left (spin_leading_line_norm_le Z x w) (by norm_num))
      have he₂ := hnear _ hu' _ hv' _ hxm _ hwm (σ j)
      rw [hquad j] at he₂
      have hh := mul_le_mul_of_nonneg_left he₂ (hY₁.trans hH₁).le
      have hHa : |H| = H := abs_of_pos (hY₁.trans hH₁)
      rw [← hHa,← abs_mul,hHa] at hh
      change |spinInnerQuad s (G.lift i) x w (σ j) - H * spinDoubleQuad s (A₀.left g) (A₀.right g) x w (σ j)| ≤ 128*(32*‖Z‖) at he₁
      have hZ : 8192000000*‖Z‖ ≤ Y₁*C :=
        (div_le_iff₀ hc).mp (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) h₁)))
      rw [Function.comp_apply,div_mul_cancel₀ _ hY₁.ne']
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp he₁).1,(abs_le.mp he₁).2,
        (abs_le.mp hh).1,(abs_le.mp hh).2,hZ,mul_le_mul_of_nonneg_right hH₂ hc.le]
    have hsp := spin_slope_perturb _ p hC hX hY₁ hY₂ ht.le hclose hx hyx (by rw [hprod]; exact hscale)
    dsimp only at hsp
    rw [hprod] at hsp
    obtain ⟨hf,hl,hr₀⟩ := hslope _ hH (Y₂*f) hsp.2
    have hf' : 0 < f := pos_of_mul_pos_right hf hY₂.le
    have hdiv : (n:ℝ)/(Y₂*f) = (n:ℝ)/f/Y₂ := by field_simp
    rw [hdiv] at hl hr₀
    exact ⟨hsp.1,hf',(le_div_iff₀ hY₂).mp hl,(div_le_iff₀ hY₂).mp hr₀⟩
  obtain ⟨J,V,hdisj,hvalid,hwidth,hhit,hmass,hbound⟩ :=
    spin_inner_cells A₀ ν s σ p G.indices G.lift S hS spinNorth y D₀ α₀ R T₀ Y₂ T N n K
      10000 r m hy₂ hT₀ hT hn hlo hhi hk (by norm_num) hr hr' hrR hm.le (min_le_left _ _)
      (min_le_right _ _) (fun x => hρ x r hr hr') (fun i hi => he i (hS hi))
      (fun i hi => he' i (hS hi)) hgood
  refine ⟨J,V,hdisj,hvalid,?_,hhit,?_,hbound.trans ?_⟩
  · norm_num at hwidth
    exact hwidth
  · exact (show c*m^2*Y₁^δ₀ = c*Y₁^δ₀*m^2 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans hmass)
  · have hs := (Nat.cast_le.mpr (card_le_card hS) : (S.card:ℝ) ≤ G.indices.card).trans
      (hcard Y₁ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h₁)) G)
    have hP' : C₃*512^2*L^6 ≤ P :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hrpow : r^(-3:ℝ) = (L*K)^3 := by
      rw [Real.rpow_neg (by positivity : 0 ≤ r), Real.rpow_ofNat]
      simp [r]
      (simp [DivisionCommMonoid.mul_comm]; field_simp)
    rw [hrpow]
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    exact (show _ = C₃*512^2*L^6*Y₁^δ₀*K^6 by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP' (by positivity)) (by positivity))

/-- BK §§3, 5–9. Select a single tuple after all constants have been fixed.
The normalization of X absorbs the value of the leading form at the frame ray.
The small, medium and large bounds each have allowance N/(3R). -/
theorem shell_scale_selection (s : Seed) (δ₀ : ℝ) (hd₁ : 1 < δ₀) (hd₂ : δ₀ < 2)
    (g : ℚ) (hg₀ : 0 < (g:ℝ)) (hgδ : 22*(g:ℝ) ≤ δ₀-1)
    (shape mass cutoff : Equiv.Perm (Fin 4) → ℝ)
    (hc : ∀ σ, 1/9 ≤ shape σ) (hm : ∀ σ, 0 < mass σ) (hp : ∀ σ, 1 ≤ cutoff σ) :
      ∀ C₃ Y₃ : ℝ, 0 < C₃ → 2 < Y₃ →
      ∀ Θ Cₘ : ℝ, 1 < Θ → Θ < δ₀ → 0 < Cₘ → 22*(g:ℝ) ≤ δ₀-Θ →
      ∀ C₄ θ₄ Y₄ : ℝ, 0 < C₄ → 0 < θ₄ → θ₄ < δ₀ → 2 < Y₄ → 22*(g:ℝ) ≤ δ₀-θ₄ →
      ∀ C₆ B₆ θ₆ Y₆ : ℝ, 0 < C₆ → 0 < B₆ → 0 < θ₆ → θ₆ < δ₀ → 2 < Y₆ → 22*(g:ℝ) ≤ δ₀-θ₆ →
      ∀ J₆ θ₇ R₇ : ℝ, 0 < J₆ → 0 < θ₇ → θ₇ < δ₀ → 2 ≤ R₇ → 22*(g:ℝ) ≤ δ₀-θ₇ →
      let L₇ := 1+8*‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖
      ∀ μ : Measure BKSpinGroup, ∀ [_hμ : μ.IsHaarMeasure],
      let M₅ := 1024*μ.real spinUnitBall
      ∀ D₅ ρ₀ : ℝ, 0 < D₅ → 0 < ρ₀ → ρ₀ ≤ 1 →
      ∃ (Ymin r₅ ε₅ : ℝ), Y₄ ≤ Ymin ∧ 0 < r₅ ∧ r₅ ≤ 1/32 ∧
        0 < ε₅ ∧ Θ ≤ δ₀-ε₅ ∧ θ₄ ≤ δ₀-ε₅ ∧ r₅ ≤ ρ₀ ∧
      -- The sharp annulus is supplied by SpinKernel.sharp_annulus.
      let err := fun Y : ℝ => (2*C₄ + 2*Cₘ*D₅^2*M₅)*(r₅+1+r₅^(-(10:ℝ))) * Y^(δ₀-ε₅/11)
      ∀ c θ B₀ T₀ : ℝ, 0 < c → 0 < θ → θ < δ₀ → 0 ≤ B₀ → 2 ≤ T₀ → 22*(g:ℝ) ≤ δ₀-θ →
      let η := (effectiveSaving g : ℝ)
      ∃ (J p K₉ : ℕ) (ε : ℝ), 0 < ε ∧ 0 < η ∧ η < 1 ∧
      ∀ C A₈ Z₈ D₈ : ℝ, 0 ≤ C → 0 < A₈ → 0 ≤ Z₈ → 0 < D₈ →
      ∀ A₉ B₉ C₉ Z₉ : Bool → ℝ, (∀ i, 0 < A₉ i) → (∀ i, 0 < B₉ i) →
        (∀ i, 0 < C₉ i) → (∀ i, 0 ≤ Z₉ i) → ∃ k₀ : ℕ,
      ∀ (j : Fin 4) (k : ℕ) (r : Fin 24), k₀ ≤ k →
      let _A := shell (labelBends s j) k r
      let N := (2:ℝ)^k
      let R := N^η
      ∃ (Y₁ Y₂ : ℝ) (σ : Equiv.Perm (Fin 4))
        (scale : ℝ) (_hs : 0 ≤ scale) (X : ℝ) (U Q₀ : ℕ) (hu : 0 < U) (w : ℝ) (hw₀ : 0 < w) (δ : ℝ),
        let D := bkSpatialBox X U Q₀ hu w hw₀
        let T := (2*N)^(1/100:ℝ)
        let A₁ := 16 * (C₃ * Y₁^δ₀)
        let A₂ := C₃ * Y₂^δ₀
        Y₃ ≤ Y₁ ∧ Y₃ ≤ Y₂ ∧ σ 3 = j ∧ 100000000 ≤ X ∧
        D.width ≤ 1/2 ∧ 0 ≤ δ ∧ R^4 ≤ (D.Q:ℝ) ∧
        R^4 ≤ D.U ∧ (D.X:ℝ)*D.Y*(A₁*A₂*scale) ≤ N*R^2 ∧
        (D.X:ℝ)*D.Y*((D.Q:ℝ)^6*(D.width*(A₁*δ)))*R ≤ 1 ∧
        (∃ K r₀ α L : ℝ,
          let CS := 2*C₆ + 4*(J₆+B₆)
          let M := M₅
          let Y := Y₂
          1 ≤ Y ∧ 1 ≤ K ∧ 0 < r₀ ∧ 0 < α ∧ Θ ≤ δ₀-α ∧ D₅ ≤ L ∧ r₀ ≤ ρ₀ ∧
          scale*((CS+2*Cₘ*L^2*M)*(r₀+1+r₀^(-(10:ℝ))) *
            (Y^(δ₀-α/11)*K^((10:ℝ)/11))) ≤ δ ∧
          r₀ ≤ 1/32 ∧ Y₆ ≤ Y ∧ θ₆ ≤ δ₀-α ∧
          α ≤ 1 ∧ θ₇ ≤ δ₀-7*α ∧ 400*L₇*R₇ ≤ Y ∧ 4800*L₇*r₀ ≤ 1 ∧ Y₁*Y ≤ T ∧
          (19008 * Real.pi * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖) *
            (w * X^2 * Y₁ * Y) ≤ K) ∧
        (∃ K : ℝ, let F := (80000:ℝ)
          let Ω := mass σ * Y₁^δ₀
          let B := cutoff σ * Y₁^δ₀ * K^6
          1 ≤ K ∧ D.width = K / (2 * (2*N)) ∧
          cutoff σ ≤ Y₁ ∧ cutoff σ*K ≤ Y₂ ∧ T₀ ≤ Y₂ ∧
          Y₁*Y₂ = T ∧ shape σ*T*X^2 = (81/1000)*(2*N) ∧
          4*B₀*B*(2*Y₂)^θ*(F*K) ≤ c*Ω*Y₂^δ₀ ∧
          1280000*N*R*F ≤ X^2*scale*c*Ω*Y₂^δ₀) ∧
        ∃ (M L : ℕ), (D.U:ℝ)*(D.Q:ℝ)^2 ≤ X ∧
          2 < M ∧ D.Q ≤ L ∧ L ≤ M+1 ∧ T*X ≤ M ∧ 2*D.Q ≤ M ∧
          2*D.width*(D.Q:ℝ)^2 ≤ 1 ∧
          (∃ Cₕ : ℝ, 1 ≤ T ∧ Y₁*Y₂ ≤ Cₕ*T ∧
            300*(1+24*spinSize s.bend*Cₕ) ≤ (J:ℝ) ∧ 100*(J+1) ≤ K₉) ∧
          D.Q * (2 * Real.pi * (scale * (A₁*A₂) *
            D.U^2 * C / T)^2 / D.width) ≤ N/(3*R) ∧
          (∃ (k₈ n H : ℕ) (Y α C₀ B : ℝ),
            let Q := ⌈(J:ℝ)*T⌉₊
            J ≤ k₈ ∧ 1 ≤ Y ∧ Y*L ≤ X*k₈ ∧ L ≤ 2^n*D.Q ∧ 0 < Q ∧
            0 < α ∧ 0 ≤ C₀ ∧ 0 ≤ B ∧
            (∃ (U : ℕ), α ≤ 1/12 ∧ C₀ = 64*A₁*A₂ ∧
              Ymin ≤ Y₁ ∧ Ymin ≤ Y₂ ∧
              (∀ l, 6*spinSize (Pi.single l 1) * (2*Y₁) ≤ U) ∧
              (24*(2*(U:ℝ))^4)^4 * err Y₂ ≤ A₂ ∧
              ∃ Z : ℝ, 5 ≤ Z ∧ (Q:ℝ)^α ≤ Z ∧ (3*Z)^3 * err Y₁ ≤ A₁) ∧
            (∀ m : ℕ, D.Q ≤ m → m < L →
              mediumBlockCost A₈ Z₈ X T Y ε scale α C₀ (D₈*(Q:ℝ)^ε) D.U k₈ M L p ⌈A₁*A₂⌉₊ Q H m ≤ B) ∧
            n*B ≤ N/(3*R)) ∧
          ∃ (U₁ U₂ K₀ n₉ : ℕ) (Y₉ E₉ : ℝ),
            let H₉ := ⌈(J:ℝ)*T⌉₊
            M+1 ≤ 2^n₉*L ∧ 1 ≤ Y₉ ∧ 0 ≤ E₉ ∧
            400*(U₁:ℝ)*U₂ ≤ K₀*T ∧ total s.bend ≤ K₀ ∧
            (∀ i, |bendPair s.bend (bendProbe i)| ≤ K₀) ∧
            (∀ l, 6*spinSize (Pi.single l 1) * (2*Y₁) ≤ U₁) ∧
            (∀ v : Quad, v = 1 ∨ (∃ i, v = bendProbe i) →
              24*spinSize v * (2*Y₂) ≤ U₂) ∧
            (∀ Q : ℕ, L ≤ Q → Q < M+1 → ∀ u ∈ Ico 1 D.U,
              let i := decide (2 ∣ u)
              ∃ m : ℕ, (u:ℝ)*J ≤ m ∧ Y₉*u*(2*(Q:ℝ)) ≤ X*m ∧
                largeDivisorCost (A₉ i) (B₉ i) (C₉ i) (Z₉ i) ε (D₈*(H₉:ℝ)^ε) X Y₉
                  (∫ z, ‖bkCutoff i z‖) Q u H₉ m ((6*K₀^2+1)^16) ⌈A₁*A₂⌉₊ ⌈A₁⌉₊ p M ≤ E₉) ∧
            n₉*(scale^2*D.U^2*E₉) ≤ N/(3*R) := by
  intro C₃ Y₃ hC₃ hY₃ Θ Cₘ hΘ hΘ' hCₘ gm C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4
    C₆ B₆ θ₆ Y₆ hC₆ hB₆ hθ₆ hθ₆' hY₆ g6 J₆ θ₇ R₇ hJ₆ hθ₇ hθ₇' hR₇ g7 L₇
    μ hμ M₅ D₅ ρ₀ hD₅ hρ hρ'
  have hM : 0 ≤ M₅ := mul_nonneg (by norm_num) measureReal_nonneg
  have hL : 0 < L₇ := by unfold L₇; positivity
  let r₅ := min ρ₀ (1/32)
  let ε₅ := min 1 (min (δ₀-Θ) (δ₀-θ₄))
  have hr₅ : 0 < r₅ := lt_min hρ (by norm_num)
  have he₅ : 0 < ε₅ := lt_min one_pos (lt_min (sub_pos.mpr hΘ') (sub_pos.mpr hθ₄'))
  have h5 : ε₅ ≤ 1 ∧ ε₅ ≤ δ₀-Θ ∧ ε₅ ≤ δ₀-θ₄ :=
    ⟨min_le_left _ _,min_le_iff.mpr (Or.inr (min_le_left _ _)),min_le_iff.mpr (Or.inr (min_le_right _ _))⟩
  refine ⟨Y₄,r₅,ε₅,le_rfl,hr₅,min_le_right _ _,he₅,by linarith only [h5.2.1],
    by linarith only [h5.2.2],min_le_left _ _,?_⟩
  intro err c θ B₀ T₀ hc₀ hθ hθ' hb₀ ht₀ gt
  let gap := ε₅/11
  let α := min gap (min (δ₀-θ₆) (min ((δ₀-θ₇)/7) (δ₀-θ)))
  have hg : 0 < gap := by unfold gap; positivity
  have hA : 0 < α := by
    exact lt_min hg (lt_min (sub_pos.mpr hθ₆') (lt_min (by linarith only [hθ₇']) (sub_pos.mpr hθ')))
  have hAs : α ≤ gap ∧ α ≤ δ₀-θ₆ ∧ α ≤ (δ₀-θ₇)/7 ∧ α ≤ δ₀-θ := by
    simp only [← le_min_iff]
    exact le_rfl
  have hgl : gap ≤ 1 := by unfold gap; linarith only [h5.1]
  have hgε : 22*(g:ℝ) ≤ ε₅ :=
    le_min (by linarith only [hgδ,hd₂]) (le_min gm g4)
  have hgα : 2*(g:ℝ) ≤ α := by
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · unfold gap
      linarith only [hgε]
    · linarith only [hg₀,g6]
    · linarith only [hg₀,g7]
    · linarith only [hg₀,gt]
  let f := (g:ℝ)/64
  let a := f*(g:ℝ)/6
  let q := (g:ℝ)/240
  obtain ⟨hf,hf',ha,ha',hq,hq',hfGap,haGap,hδf,hqGap⟩ :=
    effective_factors δ₀ α g hd₁ hd₂ hg₀ hgδ hgα
  change 0 < f at hf
  change f < 1/2 at hf'
  change 0 < a at ha
  change a ≤ 1/12 at ha'
  change 0 < q at hq
  change q ≤ 1/100 at hq'
  change 16*f < (1-f)*(α/2) at hfGap
  change 3*a < f*(α/2) at haGap
  change 1 + δ₀*f + q ≤ δ₀ at hδf
  change 120*q ≤ (1-f)*(α/2) at hqGap
  have hf₀ : 0 < 1-f := by linarith only [hf']
  have hqα : 120*q ≤ (1-f)*α := by linarith only [hqGap,mul_pos hf₀ hA]
  have hqg := hqα.trans (mul_le_mul_of_nonneg_left hAs.1 hf₀.le)
  have hqθ := hqα.trans (mul_le_mul_of_nonneg_left hAs.2.2.2 hf₀.le)
  have hfg : 32*f ≤ (1-f)*gap := by
    linarith only [hfGap,mul_le_mul_of_nonneg_left hAs.1 hf₀.le]
  have hag : 6*a ≤ f*gap := by
    linarith only [haGap,mul_le_mul_of_nonneg_left hAs.1 hf.le]
  let r := q*a^2/100/10
  let h := q*a/10
  obtain ⟨hr,hrh,hhq,hah,haq⟩ := shell_exponent_choices a q ha ha' hq hq'
  change 0 < r at hr
  change 100*r ≤ h at hrh
  change h ≤ q/100 at hhq
  have hrq : 10000*r ≤ q := by linarith only [hrh,hhq]
  have hra : r ≤ a := by
    have hh : h ≤ a := by unfold h; linarith only [mul_le_mul_of_nonneg_right hq' ha.le,ha]
    linarith only [hr,hrh,hh]
  let ε := r/1000
  let d := r/100000
  have hε : 0 < ε := by unfold ε; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdr : d ≤ r/100000 := le_rfl
  have hdF : d ≤ f := by linarith only [hdr,hra,hag,mul_le_of_le_one_right hf.le hgl,ha]
  have hdF' : d ≤ 1-f := by linarith only [hdF,hf']
  obtain ⟨p,hp₀⟩ := exists_nat_gt (100/ε)
  have horder : 100 ≤ ε*p := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hp₀).le
  obtain ⟨J,hJ⟩ := exists_nat_gt (300*(1+24*spinSize s.bend*1))
  have hJ₁ : 1 ≤ J := by
    have hn : 0 ≤ spinSize s.bend := by unfold spinSize; positivity
    have hj : (0:ℝ) < J := by linarith only [hn,hJ]
    exact_mod_cast hj
  have hrate : (effectiveSaving g : ℝ) = r/100 := effectiveSaving_cast g
  rw [hrate]
  refine ⟨J,p,100*(J+1),ε,hε,by positivity,by linarith only [hrq,hq'],?_⟩
  intro C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  obtain ⟨Bf,K₀,hBf,hseed,hprobe,hfib⟩ := shell_fibre_scale s
  let collision : ℕ := (6*K₀^2+1)^16
  let phase := 19008 * Real.pi * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖
  let r₀ := min r₅ (1/(4800*L₇))
  have hr₀ : 0 < r₀ := lt_min hr₅ (by positivity)
  have hr₀' : r₀ ≤ r₅ := min_le_left _ _
  have hsmall : 4800*L₇*r₀ ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 4800*L₇)).mp (min_le_right _ _)
  let Eb := (2*C₄ + 2*Cₘ*D₅^2*M₅)*(r₅+1+r₅^(-(10:ℝ)))
  let Ew := (2*C₆ + 4*(J₆+B₆)+2*Cₘ*D₅^2*M₅)*(r₀+1+r₀^(-(10:ℝ)))
  have hEb₀ : 0 < Eb := by unfold Eb; positivity
  have hEw₀ : 0 < Ew := by unfold Ew; positivity
  -- A single threshold absorbs every fixed coefficient, for both parities
  -- and all frame choices. In particular it precedes the choice of j.
  let bounds (z : Equiv.Perm (Fin 4) × Bool) : ℝ :=
    let σ := z.1
    let i := z.2
    max (100000000) (max (Y₃) (max (Y₄) (max (Y₆) (max (400*L₇*R₇) (max (T₀) (max (100*shape σ) (max (cutoff σ) (max ((mass σ)⁻¹) (max (c⁻¹) (max (C₃⁻¹) (max (B₀) (max (16*C₃) (max (16*C₃*C₃) (max (64*16*C₃*C₃) (max ((J:ℝ)) (max ((collision:ℝ)) (max (Bf) (max (phase) (max (Eb) (max (Ew) (max (C) (max (A₈) (max (Z₈) (max (D₈) (max (A₉ i) (max (B₉ i) (max (C₉ i) (max (Z₉ i) ((∫ z, ‖bkCutoff i z‖))))))))))))))))))))))))))))))
  obtain ⟨B,hB⟩ := (Set.finite_range bounds).bddAbove
  obtain ⟨k₀,hlarge⟩ := shell_dyadic_scale d r hd hr hdr B
  refine ⟨k₀,?_⟩
  intro j k res hk targets N R
  let T := (2*N)^(1/100:ℝ)
  let σ := Equiv.swap (3:Fin 4) j
  have hn : 0 < N := by unfold N; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨ht,hbt,h4,hk',hnl,hnu,hrl,hru⟩ := hlarge k hk
  change 1 < T at ht
  change B ≤ T^d at hbt
  have ht₀ := zero_lt_one.trans ht
  have hall (i : Bool) : bounds (σ,i) ≤ T^d := (hB (Set.mem_range_self _)).trans hbt
  simp only [bounds,max_le_iff] at hall
  obtain ⟨hbig,hY3,hY4,hY6,hR7,hT0,hshape,hcut,hmass,hcinv,hCinv,hB0,hCu,hCu₂,hCu₃,hJup,hCost,hBF,hphase,hEb,hEw,hCsmall,hA8,hZ8,hD8,_⟩ := hall false
  have h100 : 100 ≤ T^d := (by norm_num : (100:ℝ) ≤ 100000000).trans hbig
  have h2 : 2 ≤ T^d := (by norm_num : (2:ℝ) ≤ 100).trans h100
  have hlow {x : ℝ} (hx : 0 < x) (hi : x⁻¹ ≤ T^d) : ShellLo T x (-d) := by
    refine ⟨?_⟩
    rw [Real.rpow_neg ht₀.le]
    exact (inv_anti₀ (by positivity) hi).trans_eq (inv_inv x)
  obtain ⟨X,hX,hshapeX,hxl,hxu⟩ := shell_spatial_scale hd ht (hc σ) hshape h100 hnl hnu
  have hNu : ShellUp T N 100 := ⟨hn.le,hnu⟩
  have hNl : ShellLo T N (100-d) := ⟨hnl⟩
  have hRu : ShellUp T R r := ⟨hR.le,hru⟩
  have hRl : ShellLo T R (r-d) := ⟨hrl⟩
  have hXu : ShellUp T X (99/2+d) := ⟨hX.le,hxu⟩
  have hXl : ShellLo T X (99/2-d) := ⟨hxl⟩
  have hXbig : 100000000 ≤ X := hbig.trans ((Real.rpow_le_rpow_of_exponent_le ht.le
    (by linarith only [hdF,hf'] : d ≤ 99/2-d)).trans hxl)
  let Y₁ := T^f
  let Y₂ := T^(1-f)
  have hy₁ : T^d ≤ Y₁ := Real.rpow_le_rpow_of_exponent_le ht.le hdF
  have hy₂ : T^d ≤ Y₂ := Real.rpow_le_rpow_of_exponent_le ht.le hdF'
  have hy₀ : 1 ≤ T^d := Real.one_le_rpow ht.le hd.le
  have hprod : Y₁ * Y₂ = T := by
    unfold Y₁ Y₂
    rw [← Real.rpow_add ht₀,show f+(1-f) = 1 by ring,Real.rpow_one]
  let A₁ := 16*(C₃*Y₁^δ₀)
  let A₂ := C₃*Y₂^δ₀
  let scale := T^(1-δ₀+3*r/2)
  let w := T^(2*q)/(2*(2*N))
  let U := ⌈T^(10*r)⌉₊
  let Q₀ := ⌈T^q⌉₊
  let H := ⌈T^h⌉₊
  let M := ⌈T*X⌉₊
  let L := ⌊X/T^ε⌋₊
  let Q := ⌈(J:ℝ)*T⌉₊
  have hU₀ : 0 < U := Nat.ceil_pos.mpr (by positivity)
  have hQ₀ : 0 < Q₀ := Nat.ceil_pos.mpr (by positivity)
  have up (u : ℝ) : ShellUp T (T^u) u := ⟨by positivity,le_rfl⟩
  have hU : ShellUp T (U:ℝ) (10*r+d) := (up _).ceil h2 ht.le (by positivity)
  have hQu : ShellUp T (Q₀:ℝ) (q+d) := (up _).ceil h2 ht.le hq.le
  have hQl : ShellLo T (Q₀:ℝ) q := ⟨Nat.le_ceil _⟩
  have hHu : ShellUp T (H:ℝ) (h+d) := (up _).ceil h2 ht.le (by unfold h; positivity)
  have hJu : ShellUp T (J:ℝ) d := ⟨Nat.cast_nonneg _,hJup⟩
  have hC₂ : ShellUp T (16*C₃*C₃) d := ⟨by positivity,hCu₂⟩
  have hC₁ : ShellUp T (16*C₃) d := ⟨by positivity,hCu⟩
  have hε₁ : ε ≤ 1 := by unfold ε; linarith only [hrq,hq']
  obtain ⟨hQpos,hQt,hQup,hDu,hC₈,hV,hI⟩ :=
    shell_volume_scale T δ₀ f d C₃ D₈ ε J ht hd h2 hd₁ hf hf' hC₃ hD₈ hε hε₁ hJ₁
      hJu ⟨hD₈.le,hD8⟩ hC₁ hC₂ ⟨by positivity,hCu₃⟩
  obtain ⟨hw,hqcut,hucut,hux,hwq,hsmallB⟩ :=
    shell_small_scale T d r q δ₀ N R X C₃ C f U Q₀ ht hd hdr hr hrq hq' ⟨hd₁,hd₂⟩
      h100 hNu hNl hR hRu hXu hXl hC₃ hC₂ ⟨hC,hCsmall⟩ hQu hQl hU ⟨Nat.le_ceil _⟩
  let K := T^(2*q+5*d)
  let δ := scale*(Ew*(Y₂^(δ₀-α/11)*K^((10:ℝ)/11)))
  obtain ⟨hK,hfreq,hmassB,herrB⟩ :=
    shell_major_scale T d r q f α δ₀ N R X C₃ phase Ew Q₀ ht hd hdr hr hrq hq' hf hf' hA
      (hAs.1.trans hgl) hqα hd₁ hd₂ h100 hNu hNl hRu hRl hXu hX hC₃.le hC₂ hC₁
      ⟨by unfold phase; positivity,hphase⟩ ⟨hEw₀.le,hEw⟩ hQu
  have hδ : 0 ≤ δ := by unfold δ scale Y₂ K; positivity
  refine ⟨Y₁,Y₂,σ,scale,by unfold scale; positivity,X,U,Q₀,hU₀,w,by unfold w; positivity,
    δ,hY3.trans hy₁,hY3.trans hy₂,Equiv.swap_apply_left _ _,hXbig,hw,hδ,hqcut,hucut,hmassB,herrB,?_,?_,?_⟩
  · exact ⟨K,r₀,α,D₅,hy₀.trans hy₂,hK,hr₀,hA,by linarith only [hAs.1,hgl,h5.2.1,hg,
      show gap = ε₅/11 from rfl],le_rfl,hr₀'.trans (min_le_left _ _),le_rfl,
      hr₀'.trans (min_le_right _ _),hY6.trans hy₂,by linarith only [hAs.2.1],
      hAs.1.trans hgl,by linarith only [hAs.2.2.1],hR7.trans hy₂,hsmall,hprod.le,hfreq⟩
  · obtain ⟨hkw,hcov₁,hcov₂,hcost,hgain⟩ :=
      shell_inner_scale T d r q f δ₀ θ N R X c B₀ (mass σ) (cutoff σ) ht hd hdr hr hrq hq'
        hd₁ hd₂ hθ hθ' hf hf' hdF hqθ ((by norm_num : (1280000:ℝ) ≤ 100000000).trans hbig)
        hNu hR hRu hXl hc₀ (hlow hc₀ hcinv) hb₀ ⟨hb₀,hB0⟩ (hm σ) (hlow (hm σ) hmass)
        (hp σ) ⟨zero_le_one.trans (hp σ),hcut⟩
    exact ⟨T^(2*q),hkw,rfl,hcov₁,hcov₂,hT0.trans hy₂,hprod,hshapeX,hcost,hgain⟩
  · obtain ⟨hm₂,hql,hlm,htx,hqm,hyl,hLu,hMl,hMu,hfreq₉⟩ :=
      shell_frequency_cutoffs T X r d ε q ht hd hdr hrq hq' rfl h4 hXu hXl U Q₀ J hU hQu hJ₁ hJu
    obtain ⟨hc₈,hcover₉,hB₈,hE₉⟩ := shell_block_totals T N R δ₀ r d k M L Q₀ U ht hd hdr hr
      (hrq.trans hq') h4 rfl hk' hR hRu hNl hMu hQ₀ hql hlm hU
    obtain ⟨U₁,U₂,hU₁,hpair,hleft,hright⟩ :=
      hfib Y₁ Y₂ T (hy₀.trans hy₁) (hy₀.trans hy₂) hprod
    have hU₁' : ShellUp T (U₁:ℝ) (f+d) := by
      refine ⟨Nat.cast_nonneg _,hU₁.trans ?_⟩
      rw [add_comm f,Real.rpow_add ht₀]
      exact mul_le_mul_of_nonneg_right hBF (by unfold Y₁; positivity)
    obtain ⟨hmod,hZ⟩ := shell_modular_scale U₁ Q ht hd hdr hr hrq hq' ha ha' hf hf' hg hgl
      hqg hfg hag hra hd₁ hd₂ ((by norm_num : (24:ℝ) ≤ 100).trans h100)
      hU₁' hQup hC₃ hEb₀ (hlow hC₃ hCinv) ⟨hEb₀.le,hEb⟩
    have htail : 1 ≤ T^ε := Real.one_le_rpow ht.le hε.le
    refine ⟨M,L,hux,hm₂,hql,hlm,htx,hqm,hwq,⟨1,ht.le,by rw [hprod,one_mul],hJ.le,le_rfl⟩,
      hsmallB,?_,?_⟩
    · refine ⟨J,k,H,T^ε,a,64*A₁*A₂,T^(100-2*r),le_rfl,htail,hyl,hc₈,hQpos,
        ha,hC₈.nn,by positivity,⟨U₁,ha',rfl,hY4.trans hy₁,hY4.trans hy₂,hleft,hmod,hZ⟩,?_,hB₈⟩
      intro m hqm' hml
      obtain ⟨t,hqt,htm,he⟩ := shell_log_power ht
        (show ShellLo T (m:ℝ) q from ⟨hQl.le.trans (Nat.cast_le.mpr hqm')⟩)
        (show ShellUp T (m:ℝ) (99/2+d) from ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hml.le).trans hLu.le⟩)
      exact shell_medium_cost A₈ Z₈ X T (T^ε) ε scale a (64*A₁*A₂) _ U J M L p _ Q H m
        ht.le h2 hd hdr hr hrh hhq hq' hah haq ha ha' hd₁ hd₂ rfl horder
        ⟨hA₈.le,hA8⟩ ⟨hZ₈,hZ8⟩ hJu hXu hXl rfl (up _) hC₈ hDu hU hMl hLu hV hQt hHu
        ⟨Nat.le_ceil _⟩ hqt htm he
    · refine ⟨U₁,U₂,K₀,k,T^ε,T^(100-2*r-(2*(1-δ₀+3*r/2)+2*(10*r+d))),hcover₉,
        htail,by positivity,hpair,hseed,hprobe,hleft,hright,?_,hE₉⟩
      intro Q' hl hu u hui i
      obtain ⟨t,v,htl,htu,hQt',hvl,hvu,hvu',m,hjm,hxm,hmu⟩ := hfreq₉ Q' hl hu u hui
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hA9,hB9,hC9,hZ9,hW9⟩ := hall i
      refine ⟨m,hjm,hxm,?_⟩
      exact shell_large_cost (A₉ i) (B₉ i) (C₉ i) (Z₉ i) ε _ X (T^ε) _ Q' u Q m collision _ _ p M
        T d r q δ₀ f t v ht.le h2 hd hdr hr hrq hq' hd₁ hd₂ hf hf' hδf rfl horder
        htl htu hQt' hvu' hvl hvu ⟨(ha₉ i).le,hA9⟩ ⟨(hb₉ i).le,hB9⟩ ⟨(hc₉ i).le,hC9⟩
        ⟨hz₉ i,hZ9⟩ ⟨integral_nonneg (fun _ => norm_nonneg _),hW9⟩ ⟨Nat.cast_nonneg _,hCost⟩
        hXu hXl rfl hDu hMl hV hI hQup hmu

end Kontorovich.ApollonianLocalGlobal
