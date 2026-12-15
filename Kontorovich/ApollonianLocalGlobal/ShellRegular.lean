module
public import Kontorovich.ApollonianLocalGlobal.RateData
public import Kontorovich.ApollonianLocalGlobal.SpinBendBand
public import Kontorovich.ApollonianLocalGlobal.ShellBudget

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-- BK §§4–5. The annular and weighted tests use the quotient action.
The upper bound for the boundary mass of small caps controls the moving bend
cutoff. Each coefficient contains 1/2 because SpinList counts one lift per sign pair. -/

theorem shell_family_of_regular_counts (s : Seed)
    {g : ℚ} (rates : BKRateData g)
    (large :
      let A₀ := rates.A
      let δ₀ := rates.δ
      let D₀ := rates.D
      let α₀ := rates.α
      let ν := rates.ν
      ∀ C₃ Y₃ : ℝ, 0 < C₃ → 2 < Y₃ →
      let D₁ := h3BaseDomain 1
      ∀ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ bkH3 →
        bkH3Invariant (bkAppendixH3Subgroup 1) φ → (∀ z ∈ bkH3, 0 < φ z) →
        bkH3ScalarProduct D₁ φ φ = 1 → (∀ z ∈ bkH3, bkH3Laplace φ z = δ₀*(2-δ₀)*φ z) →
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
      let A := shell (labelBends s j) k r
      let N := (2:ℝ)^k
      let R := N^η
      ∃ (Y₁ Y₂ : ℝ) (σ : Equiv.Perm (Fin 4))
        (scale : ℝ) (hs : 0 ≤ scale) (X : ℝ) (U Q₀ : ℕ) (hu : 0 < U) (w : ℝ) (hw₀ : 0 < w) (δ : ℝ),
        let L₁ := (spinList_exists Y₁).some
        let L₂ := (spinList_exists Y₂).some
        let I₁ := L₁.indices
        let I₂ := L₂.indices
        let G₁ := L₁.lift
        let G₂ := L₂.lift
        let D := bkSpatialBox X U Q₀ hu w hw₀
        let P := spinShell I₁ I₂ G₁ G₂
        let T := (2*N)^(1/100:ℝ)
        let E := P.box s σ T scale hs D
        let W := E.window
        let A₁ := 16 * (C₃ * Y₁^δ₀)
        let A₂ := C₃ * Y₂^δ₀
        Y₃ ≤ Y₁ ∧ Y₃ ≤ Y₂ ∧ E.labels 3 = j ∧ 100000000 ≤ X ∧
        W.width ≤ 1/2 ∧ 0 ≤ δ ∧ R^4 ≤ (W.Q:ℝ) ∧
        R^4 ≤ E.U ∧ (E.X:ℝ)*E.Y*(A₁*A₂*scale) ≤ N*R^2 ∧
        (E.X:ℝ)*E.Y*((E.Q:ℝ)^6*(W.width*(A₁*δ)))*R ≤ 1 ∧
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
        (∃ (K F Ω B : ℝ), 0 < K ∧ 0 < F ∧ 0 ≤ Ω ∧ D.width = K / (2 * (2*N)) ∧
          (∀ n ∈ A, n ≠ 2^k → ∀ p ∈ D.primitive,
            2*(p.1:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) →
            (p.2:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) →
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
              Ω ≤ (∑ i ∈ S, (V i).angular ν) ∧ (S.card:ℝ) ≤ B) ∧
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
            n₉*(scale^2*D.U^2*E₉) ≤ N/(3*R)) :
    let η := (effectiveSaving g : ℝ)
    0 < η ∧ η < 1 ∧ ∃ k₀ : ℕ, ∀ j k r, k₀ ≤ k → Nonempty (PaperShell s j k r η rates.δ) := by
  apply shell_family_of_word_counts s rates
  let δ₀ := rates.δ
  have hh := large
  intro _ _ _ _ _ C₃ Y₃ hC₃ hY₃ D₁ φ hφ hiv hpos hnorm₀ heig Θ Cₘ hΘ hΘ' hCₘ gm C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4 μ hμ M₅
  let _ : μ.IsHaarMeasure := hμ
  obtain ⟨D₅,ρ₀,hd₅,hρ,hρ',hkernel⟩ := spin_kernel_scaled μ
  obtain ⟨C₆,B₆,θ₆,Y₆,hC₆,hB₆,hθ₆,hθ₆',hY₆,g6,hweighted⟩ := rates.weighted
  let L₇ := 1+8*‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖
  have hL₇ : 1 ≤ L₇ := le_add_of_nonneg_right (by positivity)
  obtain ⟨θ₇,hθ₇,hθ₇',g7,hbendAll⟩ := rates.bend
  obtain ⟨J₆,R₇,hJ₆,hR₇,hbend⟩ := hbendAll L₇ hL₇
  obtain ⟨Ymin,r₅,ε₅,hmin,hr₅,hr₅',hε₅,he₅,ht₅,hr₅₀,hrest⟩ :=
    hh C₃ Y₃ hC₃ hY₃ φ hφ hiv hpos hnorm₀ heig Θ Cₘ hΘ hΘ' hCₘ gm C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4 C₆ B₆ θ₆ Y₆ hC₆ hB₆ hθ₆ hθ₆' hY₆ g6 J₆ θ₇ R₇ hJ₆ hθ₇ hθ₇' hR₇ g7 μ D₅ ρ₀ hd₅ hρ hρ'
  refine ⟨Ymin,r₅,ε₅,D₅,hmin,hr₅,hr₅',hε₅,he₅,ht₅,hd₅.le,?_,?_⟩
  · intro Y hY L q hq S a hk hn hi ξ hξ hξ'
    obtain ⟨Z,hZ,hQ⟩ := hkernel ξ hξ (hξ'.trans hr₅₀)
    have H := Z.sharp_annulus L (by linarith only [hY₄,hmin,hY]) hξ (hξ'.trans hr₅') hZ q S a hk hn
    obtain ⟨P',Q',G,hP',hQ',hG,hcP,hcQ⟩ :=
      Z.half_coefficients q S a hk φ hφ.continuousOn hiv hpos hnorm₀
    refine ⟨P',Q',G,hP'.trans hQ,hQ'.trans hQ,?_⟩
    let f := fun g => (spinAnnulus Y g : ℂ)
    have hI (w : BKSpinGroup → ℂ) (hw : Continuous w) := spin_annular_integrable μ Y f w (Complex.continuous_ofReal.measurable.comp (spinAnnulus_measurable Y)) (spinAnnulus_norm Y) hw
    refine ⟨hI _ hG,?_,?_,?_⟩
    · simp only [hcP]
      exact hI _ (continuous_const.mul (Z.level q S a).coefficient_continuous)
    · simp only [hcQ]
      exact hI _ (continuous_const.mul Z.base.coefficient_continuous)
    simpa only [hcP,hcQ] using H
  intro err c θ B₀ T₀ hc hθ hθ' hb₀ ht₀ gt
  obtain ⟨J,p,K₉,ε,hε,hη,hη',hthreshold⟩ := hrest c θ B₀ T₀ hc hθ hθ' hb₀ ht₀ gt
  refine ⟨J,p,K₉,ε,hε,hη,hη',?_⟩
  intro C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  obtain ⟨k₀,h⟩ := hthreshold C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  refine ⟨k₀,?_⟩
  intro j k r hk A N R
  obtain ⟨Y₁,Y₂,σ,scale,hs,X,U₀,Q₀,hu,w,hw₀,δ,hdata⟩ := h j k r hk
  refine ⟨Y₁,Y₂,σ,scale,hs,X,U₀,Q₀,hu,w,hw₀,δ,?_⟩
  obtain ⟨hY₁,hY₂,hj,hX₀,htent,hδ,hcut,hU,hMass,hErr,hcoset,hmain,hminor⟩ := hdata
  refine ⟨hY₁,hY₂,hj,hX₀,htent,hδ,hcut,hU,hMass,hErr,?_,hmain,hminor⟩
  obtain ⟨K',r₀,α,L,hy,hk',hr₀,hα,heα,hl,hr₀',hbound,hrsmall,hy₆,ht₆,ha₁,ht₇,hr₇,hsmall,hprod,hphase⟩ := hcoset
  refine ⟨K',r₀,α,2*C₆+4*(J₆+B₆),L,hy,hk',hr₀,hα,heα,by positivity,hd₅.le.trans hl,hbound,?_⟩
  intro t ht d hd U a hu' hm i hi β hβ ξ hξ hξ'
  obtain ⟨Z,hZ,hQ₀⟩ := hkernel ξ hξ (hξ'.trans hr₀')
  have hQ := hQ₀.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  have hy₂ : 0 < Y₂ := zero_lt_one.trans_le hy
  have hT : 0 < (2*N)^(1/100:ℝ) := by unfold N; positivity
  have hfreq := (spin_phase_box s (by linarith only [hX₀] : 1 ≤ X)
    (by linarith only [hY₃,hY₁] : 0 < Y₁) hy₂ U₀ Q₀ hu w hw₀ (p := t) ht
    (spinList_exists Y₁).some i hi).trans hphase
  have hsc := spin_sector_list_scale s (spinList_exists Y₁).some i hi hy₂ hT hprod
  have hbd := hbend s σ _ _ _ ξ α K' hT hy hr₇ hsc hξ
    ((mul_le_mul_of_nonneg_left hξ' (by unfold L₇; positivity : 0 ≤ 4800*L₇)).trans hsmall)
    hα ha₁ ht₇ hk'
  have H := (Z.sharp_weighted (spinList_exists Y₂).some (by linarith only [hy]) hξ
    (hξ'.trans hrsmall) hZ s σ ((2*N)^(1/100:ℝ)) t β ((spinList_exists Y₁).some.lift i)
    (d+1) U a hu' hm).trans (hweighted s σ _ _ _ _ α K' J₆ t β _ hy₆ hξ
      (hξ'.trans hrsmall) hk' ht₆ hβ hfreq hbd)
  obtain ⟨P',Q',G,hP',hQ',hG,hcP,hcQ⟩ :=
    Z.half_coefficients (d+1) U a hu' φ hφ.continuousOn hiv hpos hnorm₀
  refine ⟨P',Q',G,hP'.trans hQ,hQ'.trans hQ,?_⟩
  let f := spinTest s σ ((2*N)^(1/100:ℝ)) Y₂ t β ((spinList_exists Y₁).some.lift i)
  have hI (w : BKSpinGroup → ℂ) (hw : Continuous w) := spin_annular_integrable μ Y₂ f w (spinTest_measurable _ _ _ _ _ _ _) (spinTest_le _ _ _ _ _ _ _) hw
  refine ⟨hI _ hG,?_,?_,?_⟩
  · simp only [hcP]
    exact hI _ (continuous_const.mul (Z.level (d+1) U a).coefficient_continuous)
  · simp only [hcQ]
    exact hI _ (continuous_const.mul Z.base.coefficient_continuous)
  simpa only [hcP,hcQ] using! H

end Kontorovich.ApollonianLocalGlobal
