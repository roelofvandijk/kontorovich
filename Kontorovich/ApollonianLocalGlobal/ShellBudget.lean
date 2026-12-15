module
public import Kontorovich.ApollonianLocalGlobal.RateData
public import Kontorovich.ApollonianLocalGlobal.SpinVolume
public import Kontorovich.ApollonianLocalGlobal.SpinLayer
public import Kontorovich.ApollonianLocalGlobal.SectorMass
public import Kontorovich.ApollonianLocalGlobal.ShellSizes
public import Kontorovich.ApollonianLocalGlobal.SpinFormBounds
public import Kontorovich.ApollonianLocalGlobal.SpinBandCount
public import Kontorovich.ApollonianLocalGlobal.SpinRadialMoment
public import Kontorovich.ApollonianLocalGlobal.SpinRowSize
public import Kontorovich.ApollonianLocalGlobal.FactorRows
public import Kontorovich.ApollonianLocalGlobal.SpinList
public import Kontorovich.ApollonianLocalGlobal.H3Domain
public import Kontorovich.ApollonianLocalGlobal.ChamberDomain
public import Kontorovich.ApollonianLocalGlobal.SpinTest
public import Kontorovich.ApollonianLocalGlobal.InnerCells
public import Kontorovich.ApollonianLocalGlobal.SpatialBox
public import Kontorovich.ApollonianLocalGlobal.SpinCoset
public import Kontorovich.ApollonianLocalGlobal.LargeBlocks
public import Kontorovich.ApollonianLocalGlobal.MinorRanges
public import Kontorovich.ApollonianLocalGlobal.RealWindow
public import Kontorovich.ApollonianLocalGlobal.WordDiscrepancy
public import Kontorovich.ApollonianLocalGlobal.WordShell
public import Kontorovich.ApollonianLocalGlobal.ShellBounds
public import Kontorovich.ApollonianLocalGlobal.LocalBounds

/-! BK §§3,6. R = (2^k)^η measures the saving after normalizing the
representation function. The scale of the word weights is common to the
truncated and untruncated sums. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ContDiff

private theorem shell_card_bound (B : Set ℤ) (k : ℕ) (r : Fin 24) :
    ((shell B k r).card:ℝ) ≤ 2 * (2:ℝ)^k := by
  have sub : shell B k r ⊆ range (2^(k+1)) := by
    intro n hn
    have hi := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    exact mem_range.mpr (by omega)
  have hc := card_le_card sub
  rw [card_range,pow_succ'] at hc
  exact_mod_cast hc

private theorem shell_budget (X Y U M N R d A P : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hm : 0 ≤ M) (hn : 0 < N) (hr : 1 ≤ R)
    (hd : 0 ≤ d) (ha : 0 ≤ A) (ha' : A ≤ 2*N) (hp : P ≤ X*Y)
    (hu : R^4 ≤ U) (hM : X*Y*M ≤ N*R^2) (hE : X*Y*d*R ≤ 1) :
    P * (A*d) ≤ 2*N/R ∧
    4*X*Y/U * (A*d + (1+16*R)*M) ≤ 76*N/R := by
  have hr' : 0 < R := by linarith
  have hu' : 0 < U := (pow_pos hr' 4).trans_le hu
  have he : X*Y*(A*d)*R ≤ 2*N := by
    calc
      _ = A * (X*Y*d*R) := by ring
      _ ≤ A*1 := mul_le_mul_of_nonneg_left hE ha
      _ ≤ _ := by linarith
  have h1 : 1 ≤ R^4 := one_le_pow₀ hr
  constructor
  · rw [le_div_iff₀ hr']
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
      hr'.le).trans (he.trans (by linarith))
  · rw [le_div_iff₀ hr',div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hu']
    have hmass : (1+16*R)*(X*Y*M)*R ≤ 17*N*R^4 := by
      calc
        _ ≤ (17*R)*(N*R^2)*R := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hM (by positivity)
            (by positivity)) hr'.le
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 hn.le
    have h3 := mul_le_mul_of_nonneg_left hu hn.le
    linarith only [he,hmass,h2,h3]

private theorem shell_main_product (R S w m : ℝ) (hr : 1 ≤ R)
    (hs : 1/R ≤ S) (hm : 8*R ≤ w*m) :
    0 ≤ S ∧ 2 ≤ S * (w/4 * m) := by
  have hp : 0 < R := by linarith
  have hh : 0 ≤ S := le_trans (by positivity) hs
  refine ⟨hh, ?_⟩
  have h := (div_le_iff₀ hp).mp hs
  linarith [mul_le_mul_of_nonneg_left hm hh]

/-- The three Farey sums for one and the same normalized signal.
Q is the major denominator cutoff and L is the second transition. -/
structure ShellRanges (Z : Signal) (Q : ℕ) (B : ℝ) where
  M : ℕ
  L : ℕ
  order : 2 < M
  first : 1 ≤ Q
  middle : Q ≤ L
  last : L ≤ M + 1
  small : (∑ q ∈ Ico 1 Q, arcEnergy Z M q) ≤ B
  medium : (∑ q ∈ Ico Q L, arcEnergy Z M q) ≤ B
  large : (∑ q ∈ Ico L (M+1), arcEnergy Z M q) ≤ B

/-- All estimates retained before summing the three Farey ranges or
averaging the major term over the shell. These data are constructed by
`shell_family_of_word_counts` and specialized without hypotheses in
`paper_shell_exists`. -/
structure PaperShell (s : Seed) (j : Fin 4) (k : ℕ) (r : Fin 24) (η d : ℝ) where
  E : BoxEnsemble
  label : E.labels 3 = j
  hw : E.window.width ≤ 1
  δ : ℝ
  nonneg : 0 ≤ δ
  even : ∀ x ∈ E.window.rows, Even (x.rightWord ++ x.leftWord).length
  localBound : ∀ p ∈ E.box, ∀ n ∈ shell (labelBends s j) k r,
    |pairSeries s E.window p n| ≤ ((2:ℝ)^k)^η
  cosets : ∀ p ∈ E.box, ∀ n ∈ shell (labelBends s j) k r, ∀ d ∈ Finset.range (E.Q-1),
    ∀ v ∈ localOrbit s E.labels (d+1),
      |cosetMass s E.window p n (d+1) v -
        realAtPair s E.window (realKernel E.window) p n /
        (localOrbit s E.labels (d+1)).card| ≤ δ
  main : ∀ n ∈ shell (labelBends s j) k r, 0 ≤ coordinateSeries s E.window n ∧
    (n ≠ 2^k → 2 ≤ coordinateSeries s E.window n * (E.width / 4 * innerMass s E.window n))
  pointError : (E.primitive.card : ℝ) * ((E.Q:ℝ)^6 * δ) * ((2:ℝ)^k)^η ≤ 1
  error : 2 + (E.primitive.card : ℝ) *
    ((shell (labelBends s j) k r).card * ((E.Q:ℝ)^6 * δ)) ≤ 76*(2:ℝ)^k / ((2:ℝ)^k)^η
  tail : 4 * (E.X:ℝ) * E.Y / E.U *
    ((shell (labelBends s j) k r).card * ((E.Q:ℝ)^6 * δ) +
      (1 + 16 * ((2:ℝ)^k)^η) * E.mass) ≤ 76*(2:ℝ)^k / ((2:ℝ)^k)^η
  ranges : ShellRanges (minorSignal s E.window (minorMultiplier E.window hw))
    E.Q ((2:ℝ)^k / (3*((2:ℝ)^k)^η))
  P : WordShell ℕ ℕ
  σ : Equiv.Perm (Fin 4)
  T : ℝ
  A₁ : ℝ
  A₂ : ℝ
  Q : ℕ
  α : ℝ
  pos : 0 < α
  count : ∀ d : ℕ, 0 < d → d ≤ Q → ∀ b : ℤ,
    (((P.indices s (σ 0) T).filter fun iz =>
      (d:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) (σ 0) - b).card:ℝ) ≤
      64*A₁*A₂/(d:ℝ)^α
  realization : ∃ (D : BoxEnsemble) (scale : ℝ) (hs : 0 ≤ scale),
    E = P.box s σ T scale hs D ∧ (P.I.card:ℝ) ≤ A₁ ∧ (P.J.card:ℝ) ≤ A₂ ∧
      T = (2*((2:ℝ)^k))^(1/100:ℝ) ∧ T ≤ Q
  annulus : ∃ (Ymin C ε : ℝ), 0 < ε ∧ 1 < d ∧ d < 2 ∧
    ∀ Y : ℝ, Ymin ≤ Y → ∀ L : SpinList Y,
    ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      |((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) -
        (L.indices.card:ℝ)/S.index| ≤ C * Y^(d-ε/11)

/-- Lemma 5.2 on the two annular lists. The vector estimate controls
small moduli and the row estimate controls the auxiliary primes. -/
private theorem shell_modular_count (s : Seed) (j : Fin 4) (T : ℝ)
    {Y₁ Y₂ : ℝ} (L₁ : SpinList Y₁) (L₂ : SpinList Y₂)
    (A₁ A₂ : ℝ) (hA₁ : 16 * (L₁.indices.card:ℝ) ≤ A₁)
    (ha₂ : (L₂.indices.card:ℝ) ≤ A₂)
    (Ymin : ℝ) (err : ℝ → ℝ) (hy₁ : Ymin ≤ Y₁) (hy₂ : Ymin ≤ Y₂)
    (he₁ : 0 ≤ err Y₁) (he₂ : 0 ≤ err Y₂)
    (ann : ∀ Y : ℝ, Ymin ≤ Y → ∀ L : SpinList Y,
      ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      |((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) -
        (L.indices.card:ℝ)/S.index| ≤ err Y)
    (U Q : ℕ) (α Z : ℝ) (hα : 0 < α) (hα' : α ≤ 1/12)
    (hrow : ∀ l, 6*spinSize (Pi.single l 1) * (2*Y₁) ≤ U)
    (hsm₀ : (24*(2*(U:ℝ))^4)^4 * err Y₂ ≤ A₂)
    (hZ : 5 ≤ Z) (hZQ : (Q:ℝ)^α ≤ Z) (hbal : (3*Z)^3 * err Y₁ ≤ A₁) :
    let P := spinShell L₁.indices L₂.indices L₁.lift L₂.lift
    ∀ d : ℕ, 0 < d → d ≤ Q → ∀ b : ℤ,
      (((P.indices s j T).filter fun iz =>
        (d:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) j - b).card:ℝ) ≤
        64*A₁*A₂/(d:ℝ)^α := by
  intro P
  have ha₁ : (L₁.indices.card:ℝ) ≤ A₁ :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans hA₁
  have upper (Y : ℝ) (hy : Ymin ≤ Y) (L : SpinList Y)
      (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
      (hk : (spinProject q).ker ≤ S) (hn : spinMinus ∈ S) (hi : 1 ≤ S.index) :
      ((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) ≤
        (L.indices.card:ℝ)/S.index + err Y := by
    exact (sub_le_iff_le_add'.mp (abs_le.mp (ann Y hy L q S a hk hn hi)).2)
  have hb₁ := upper Y₁ hy₁ L₁
  have hb₂ := upper Y₂ hy₂ L₂
  have hm (p : ℕ) (hp : p.Prime) (hp₁ : Z ≤ (p:ℝ)) (_hp₂ : (p:ℝ) ≤ 3*Z) :
      ∀ x, ((L₁.indices.filter fun i => reduceQuad p (outputRow j (spinWord (L₁.lift i))) = x).card:ℝ)
        ≤ A₁/(p:ℝ)^3 + err Y₁ := by
    let _ : Fact p.Prime := ⟨hp⟩
    exact L₁.row_bound A₁ (err Y₁) hA₁ he₁ hb₁ p j
      (spinRowOrbit_card_lower (p := p) (by exact_mod_cast (show (5:ℝ) ≤ p from hZ.trans hp₁)) j)
  intro d hd hd' b
  let _ : NeZero d := ⟨hd.ne'⟩
  have hYd : (d:ℝ)^α ≤ Z := (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hd') hα.le).trans hZQ
  apply P.modular_count s j T d b U
    (fun i hi => spin_row_height _ _ (spinWord_spec (L₁.lift i)).2 U (fun l => (L₁.height i hi (6 * spinSize (Pi.single l 1)) (by unfold spinSize; positivity)).trans (hrow l)) j)
    α A₁ A₂ (err Y₁) (err Y₂) Z hα' ha₁ ha₂ he₁ he₂ _ ((by norm_num : (3:ℝ) ≤ 5).trans hZ) hYd hbal hm
  intro hd₀
  have hdu : (d:ℝ) ≤ 24*(2*(U:ℝ))^4 := by exact_mod_cast hd₀
  refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdu 4) he₂).trans hsm₀,?_⟩
  have hh := L₂.vector_bound A₂ (err Y₂) ha₂ hb₂ d s.bend
  simp only [spinVector_project] at hh
  exact hh

/-- Normalize the representation sum with R = (2^k)^η. Indexing the two factors
separately preserves the multiplicity of each product after the bend cutoff.
The finite series and its Rankin tail are compared with the density modulo Q!.
The discrepancy δ in the second factor contributes at most the window width
times the size of the first list times δ.

`shell_family_of_regular_counts` supplies the two sharp comparisons through
`SpinKernel.sharp_annulus` and `SpinKernel.sharp_weighted`. The intermediate
range uses the residue counts of BK Lemma 5.2 on each dyadic block. The large
range uses the multiplicity bound from the matrix heights for the same lists. -/
theorem shell_family_of_word_counts (s : Seed)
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
      ∀ μ : Measure BKSpinGroup, μ.IsHaarMeasure →
      let M₅ := 1024*μ.real spinUnitBall
      ∃ (Ymin r₅ ε₅ D₅ : ℝ), Y₄ ≤ Ymin ∧ 0 < r₅ ∧ r₅ ≤ 1/32 ∧
        0 < ε₅ ∧ Θ ≤ δ₀-ε₅ ∧ θ₄ ≤ δ₀-ε₅ ∧ 0 ≤ D₅ ∧
        (∀ (Y : ℝ), Ymin ≤ Y → ∀ L : SpinList Y,
          ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
            (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
            ∀ ξ : ℝ, 0 < ξ → ξ ≤ r₅ →
            ∃ (P : ProjectedBumps (4*q) φ) (Q : ProjectedBumps 1 φ)
              (ground : BKSpinGroup → ℂ),
              let f := fun g => (spinAnnulus Y g : ℂ)
              let F g := f g * ((S.index:ℝ)⁻¹ • ground g + P.coefficient g)
              let F₁ g := f g * (ground g + Q.coefficient g)
              let B := L.indices.filter fun i => a⁻¹ * L.lift i ∈ S
              P.size ≤ D₅*ξ^(-(5:ℝ)) ∧ Q.size ≤ D₅*ξ^(-(5:ℝ)) ∧
              Integrable (fun g => f g * ground g) μ ∧ Integrable F μ ∧ Integrable F₁ μ ∧
              ‖(B.card:ℂ) - ∫ g, F g ∂μ‖ + ‖(L.indices.card:ℂ) - ∫ g, F₁ g ∂μ‖ ≤
                2*spinBoundary Y ξ) ∧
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
        (∃ K r₀ α CS L : ℝ,
          let M := M₅
          let Y := Y₂
          1 ≤ Y ∧ 1 ≤ K ∧ 0 < r₀ ∧ 0 < α ∧ Θ ≤ δ₀-α ∧ 0 ≤ CS ∧ 0 ≤ L ∧
          scale*((CS+2*Cₘ*L^2*M)*(r₀+1+r₀^(-(10:ℝ))) *
            (Y^(δ₀-α/11)*K^((10:ℝ)/11))) ≤ δ ∧
          ∀ p ∈ E.box, ∀ d ∈ range (E.Q-1),
          ∀ (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
            (spinProject (d+1)).ker ≤ S → spinMinus ∈ S →
            ∀ i ∈ I₁, ∀ β : ℝ, |β| ≤ W.width → ∀ ξ : ℝ, 0 < ξ → ξ ≤ r₀ →
            ∃ (P₁ : ProjectedBumps (4*(d+1)) φ) (P₂ : ProjectedBumps 1 φ)
              (ground : BKSpinGroup → ℂ),
              let f := spinTest s σ T Y p β (G₁ i)
              let z k := f (bkAppendixSpinEmbedding (G₂ k).val)
              let F g := f g * ((S.index:ℝ)⁻¹ • ground g + P₁.coefficient g)
              let F₁ g := f g * (ground g + P₂.coefficient g)
              P₁.size ≤ L*ξ^(-(5:ℝ)) ∧ P₂.size ≤ L*ξ^(-(5:ℝ)) ∧
              Integrable (fun g => f g * ground g) μ ∧ Integrable F μ ∧ Integrable F₁ μ ∧
              ‖(∑ k ∈ I₂, if a⁻¹*G₂ k ∈ S then z k else 0) - ∫ g, F g ∂μ‖ +
                ‖(∑ k ∈ I₂, z k) - ∫ g, F₁ g ∂μ‖ ≤ CS*(ξ*K*Y^δ₀ + Y^(δ₀-α))) ∧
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
  let η := (effectiveSaving g : ℝ)
  let A₀ := rates.A
  let δ₀ := rates.δ
  let ν := rates.ν
  have hh := large
  let _ : IsProbabilityMeasure ν := rates.prob
  obtain ⟨c,θ,B₀,T₀,hc,hθ,hθ',hb₀,ht₀,gt,hcells⟩ := rates.inner
  obtain ⟨C₃,Y₃,hC₃,hY₃,hband⟩ :=
    spinList_card_le_rpow A₀ δ₀ ν rates.fixed
  obtain ⟨φ,hφ,hiv,hpos,hnorm₀,heig,Θ,Cₘ,hΘ,hΘ',hCₘ,gm,hdecay⟩ := rates.decay
  obtain ⟨C₄,θ₄,Y₄,hC₄,hθ₄,hθ₄',hY₄,g4,hboundary⟩ := rates.boundary
  have hδ₁ := rates.lo
  have hδ₂ := rates.hi
  obtain ⟨μ,hμ⟩ := spin_haar_exists
  let _ : μ.IsHaarMeasure := hμ
  let M₅ := 1024*μ.real spinUnitBall
  have hm₅ : 0 ≤ M₅ := mul_nonneg (by norm_num) measureReal_nonneg
  obtain ⟨Ymin,r₅,ε₅,D₅,hmin,hr₅,hr₅',hε₅,he₅,ht₅,hd₅,hbump,hrest⟩ :=
    hh C₃ Y₃ hC₃ hY₃ φ hφ hiv hpos hnorm₀ heig Θ Cₘ hΘ hΘ' hCₘ gm
      C₄ θ₄ Y₄ hC₄ hθ₄ hθ₄' hY₄ g4 μ hμ
  have hymin : 1 ≤ Ymin := by linarith only [hY₄,hmin]
  let err := fun Y : ℝ => (2*C₄ + 2*Cₘ*D₅^2*M₅)*(r₅+1+r₅^(-(10:ℝ))) * Y^(δ₀-ε₅/11)
  obtain ⟨J,p,K₉,ε,hε,hη,hη',hthreshold⟩ :=
    hrest c θ B₀ T₀ hc hθ hθ' hb₀ ht₀ gt
  obtain ⟨C,hC,hsmallarc⟩ := WordShell.energy_of_ranges (ι := ℕ) (κ := ℕ) bkCutoff bkCutoff_contDiff bkCutoff_hasCompactSupport 3 (by norm_num) bkCutoff_tsupport_subset J
  obtain ⟨A₈,Z₈,hA₈,hZ₈,hmed⟩ := WordShell.medium_range (ι := ℕ) (κ := ℕ) bkCutoff bkCutoff_contDiff bkCutoff_hasCompactSupport 3 (by norm_num) bkCutoff_tsupport_subset p ε hε
  obtain ⟨D₈,hD₈,hdiv⟩ := medium_divisor_envelope ε hε
  obtain ⟨A₉,B₉,C₉,Z₉,ha₉,hb₉,hc₉,hz₉,hlarge⟩ :=
    WordShell.large_range (ι := ℕ) (κ := ℕ) bkCutoff bkCutoff_contDiff bkCutoff_hasCompactSupport 3 (by norm_num) bkCutoff_tsupport_subset p K₉ ε hε
  obtain ⟨k₀,h⟩ := hthreshold C A₈ Z₈ D₈ hC hA₈ hZ₈ hD₈ A₉ B₉ C₉ Z₉ ha₉ hb₉ hc₉ hz₉
  obtain ⟨l₀,hlocal⟩ := local_shell_estimates η hη
  refine ⟨hη,hη',max k₀ l₀,?_⟩
  intro j k r hk
  let A := shell (labelBends s j) k r
  let N := (2:ℝ)^k
  let R := N^η
  have hn : 0 < N := by unfold N; positivity
  have hr : 1 ≤ R := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hη.le
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨Y₁,Y₂,σ,scale,hs,X,U₀,Q₀,hu,w,hw₀,δ,hdata⟩ := h j k r (le_of_max_le_left hk)
  let L₁ := (spinList_exists Y₁).some
  let L₂ := (spinList_exists Y₂).some
  let I₁ := L₁.indices
  let I₂ := L₂.indices
  let G₁ := L₁.lift
  let G₂ := L₂.lift
  let D := bkSpatialBox X U₀ Q₀ hu w hw₀
  let P := spinShell I₁ I₂ G₁ G₂
  let T := (2*N)^(1/100:ℝ)
  let E := P.box s σ T scale hs D
  let W := E.window
  let A₁ := 16 * (C₃ * Y₁^δ₀)
  let A₂ := C₃ * Y₂^δ₀
  obtain ⟨hY₁,hY₂,hj,hX₀,htent,hδ,hcut,hU,hMass,hErr,hcoset,hmain,hminor⟩ := hdata
  have hA₁ : 16 * (I₁.card:ℝ) ≤ A₁ :=
    mul_le_mul_of_nonneg_left (hband Y₁ hY₁ L₁) (by norm_num)
  have ha₁ : (I₁.card:ℝ) ≤ A₁ := by linarith only [hA₁, Nat.cast_nonneg (α := ℝ) I₁.card]
  have ha₂ : (I₂.card:ℝ) ≤ A₂ := hband Y₂ hY₂ L₂
  have hM : (E.X:ℝ)*E.Y*((P.I.card:ℝ)*P.J.card*scale) ≤ N*R^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hs)
      (mul_nonneg (Nat.cast_nonneg E.X) (Nat.cast_nonneg E.Y))) hMass
    exact mul_le_mul ha₁ ha₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha₁)
  have hE : (E.X:ℝ)*E.Y*((E.Q:ℝ)^6*(W.width*(P.I.card*δ)))*R ≤ 1 := by
    have hw₁ : 0 ≤ W.width := W.width_pos.le
    refine le_trans ?_ hErr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ha₁ hδ) hw₁) (by positivity)) (by positivity)) hr'.le
  have hw : W.width ≤ 1 := htent.trans (by norm_num)
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) hX₀
  obtain ⟨hwt,hoff⟩ := bkSpatialBox_grid X U₀ Q₀ hu w hw₀ hX
  obtain ⟨S,hS,hsp,hcard⟩ := bkSpatialBox_core X U₀ Q₀ hu w hw₀ hX₀
  obtain ⟨K,F,Ω,B',hK,hF,hΩ,hwidth,hpair,habsorb,hgain⟩ := hmain
  have hY₂' : 0 < Y₂ := by linarith only [hY₃,hY₂]
  let H := c*Ω*Y₂^δ₀/(4*(F*K))
  have hH : 0 ≤ H := by unfold H; positivity
  have hnorm : 8*R ≤ D.width * (X^2/10000*scale*H) := by
    rw [hwidth]
    exact inner_mass_scale N R X scale c Ω Y₂ K F δ₀ hn hK hF hgain
  have hn' : 8*R ≤ D.width*((S.card:ℝ)*1*scale*H) := by
    rw [mul_one]
    exact hnorm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hs) hH) D.width_pos.le)
  have hmain := P.normalized_innerMass s σ T scale hs D S (A.erase (2^k))
    (2*N) K 1 H R (by positivity) hK hH hS (fun p hp => (hsp p hp).1.symm.le) hwidth
    (by
      intro n hne p₀ hp₀
      obtain ⟨V,Z,hd,hz,hcover,hhit,hang,hnum⟩ :=
        hpair n (mem_erase.mp hne).2 (mem_erase.mp hne).1 p₀ (hS hp₀)
          (hsp p₀ hp₀).2.1 (hsp p₀ hp₀).2.2
      have hlower := inner_angular_count ν V Z c B₀ Y₂ (F*K) δ₀ θ Ω B' hc.le hb₀ hY₂'
        (mul_pos hF hK) hδ₁ hθ.le hcover hang hnum habsorb
      exact le_of_mul_le_mul_left (hlower.trans (hcells I₁ I₂ G₁ G₂ s σ T (2*N/K) p₀ n V Z
        hd hz (fun i hi => L₂.cell A₀ (Z i) (hcover i hi).1 (hcover i hi).2.2) hhit)) (by norm_num : (0:ℝ) < 2)) hn'
  let m := W.Q.factorial
  let : NeZero m := ⟨(Nat.factorial_pos _).ne'⟩
  have hd : ∀ d ∈ Ico 1 W.Q, d ∣ m := by
    intro d hd
    exact Nat.dvd_factorial (mem_Ico.mp hd).1 (mem_Ico.mp hd).2.le
  have hQ : 0 < W.Q := by
    have hc : R^4 ≤ (W.Q:ℝ) := hcut
    exact Nat.cast_pos.mp ((pow_pos hr' 4).trans_le hc)
  have hl (n : ℕ) (ha : n ∈ A) := hlocal k (le_of_max_le_right hk) s W n m
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    (by
        have hu : n ≤ 2^(k+1)-1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
        have hpos : 0 < (2:ℕ)^(k+1) := by positivity
        exact lt_of_le_of_lt hu (Nat.sub_lt hpos (by decide)))
    (by
      change n ∈ admissible (labelBends s (E.labels 3))
      rw [hj]
      exact (mem_filter.mp (mem_filter.mp ha).1).2) hcut
  have hmod : ∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ R :=
    fun p _ n ha => (hl n ha).1 p
  have hm₀ : 0 ≤ E.mass := by
    unfold E
    rw [WordShell.box_mass]
    exact mul_nonneg (Nat.cast_nonneg _) hs
  have hP : (E.primitive.card:ℝ) ≤ (E.X:ℝ)*E.Y := by
    have hc : E.primitive.card ≤ E.box.card := card_filter_le _ _
    simpa [BoxEnsemble.box,Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hc
  have hM' : (E.X:ℝ)*E.Y*E.mass ≤ N*R^2 :=
    (mul_le_mul_of_nonneg_left (P.box_mass_le s σ T scale hs D) (by positivity)).trans hM
  have hδw := mul_nonneg W.width_pos.le (mul_nonneg (Nat.cast_nonneg P.I.card) hδ)
  obtain ⟨h₁,h₂⟩ := shell_budget E.X E.Y E.U E.mass N R ((E.Q:ℝ)^6*(W.width*(P.I.card*δ)))
    A.card E.primitive.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm₀ hn hr
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hδw) (Nat.cast_nonneg _) (shell_card_bound _ _ _) hP hU hM' hE
  obtain ⟨M,L,hsm,hM₀,hLmin,hlm,htx,hsep,hwq,hform,hsmall₀,hmid,hbig⟩ := hminor
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨Cₕ,hT,hprod₀,hJ,hK₉⟩ := hform
  have h₁₃ : 1 ≤ Y₁ := by linarith only [hY₃,hY₁]
  have h₂₃ : 1 ≤ Y₂ := by linarith only [hY₃,hY₂]
  obtain ⟨hsize,hheight,hheight₉⟩ :=
    spinShell_form_bounds s σ L₁ L₂ Cₕ T J K₉ h₁₃ h₂₃ hprod₀ hT hJ hK₉
  let Q := ⌈(J:ℝ)*T⌉₊
  have hV := P.indices_le_product s (σ 0) T A₁ A₂ ha₁ ha₂
  have hVV : (P.indices s (σ 0) T).card ≤ ⌈A₁*A₂⌉₊ :=
    Nat.cast_le.mp (hV.trans (Nat.le_ceil _))
  have hII : P.I.card ≤ ⌈A₁⌉₊ := Nat.cast_le.mp (ha₁.trans (Nat.le_ceil _))
  have hsmall : D.Q * (2 * Real.pi * (scale * (P.indices s (σ 0) T).card *
      D.U^2 * C / T)^2 / D.width) ≤ N/(3*R) := by
    have hu₂ := pow_nonneg (Nat.cast_nonneg (α := ℝ) D.U) 2
    have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hs) hu₂) hC) ht.le
    have hv₀ := div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) (P.indices s (σ 0) T).card)) hu₂) hC) ht.le
    exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hv 2)
        (mul_nonneg (by norm_num) Real.pi_pos.le)) D.width_pos.le) (Nat.cast_nonneg _)) hsmall₀
  obtain ⟨k₈,n,H₈,Y,α,C₀,B₈,hk₈,hy,hyl,hn₈,hq₈,hα,hc₀,hb₈,hmodData,hcost,hsum⟩ := hmid
  obtain ⟨U,hα',hc',hy₁,hy₂,hrow,hsm₀,Z,hZ,hZQ,hbal⟩ := hmodData
  have ann (Y : ℝ) (hy : Ymin ≤ Y) (L : SpinList Y) :=
    spin_annulus_counts Θ Cₘ hCₘ hdecay Y L r₅ δ₀ ε₅ (2*C₄) M₅ D₅ (err Y)
      (hymin.trans hy) hr₅ hε₅.le (by positivity) hm₅ hd₅ le_rfl (by
        intro q hq S a hk hn hi ξ hξ hξ'
        obtain ⟨P₁,P₂,g,hs₁,hs₂,hg,hf,hf₁,hsharp⟩ :=
          hbump Y hy L q S a hk hn hi ξ hξ hξ'
        have hv := spin_haar_moment μ (hΘ'.trans hδ₂).le (hymin.trans hy) he₅
        have he := spin_boundary_absorb C₄ θ₄ δ₀ ε₅ Y ξ hC₄ (hymin.trans hy) ht₅
          (hboundary Y ξ (hmin.trans hy) hξ (hξ'.trans hr₅'))
        exact ⟨P₁,P₂,μ,g,hμ,hs₁,hs₂,hv.1,hv.2,hg,hf,hf₁,hsharp.trans he⟩)
  have he₁ : 0 ≤ err Y₁ := by
    have := zero_lt_one.trans_le (hymin.trans hy₁)
    unfold err
    positivity
  have he₂ : 0 ≤ err Y₂ := by
    have := zero_lt_one.trans_le (hymin.trans hy₂)
    unfold err
    positivity
  have hcount := shell_modular_count s (σ 0) T L₁ L₂ A₁ A₂ hA₁ ha₂ Ymin err
    hy₁ hy₂ he₁ he₂ ann U Q α Z hα hα' hrow hsm₀ hZ hZQ hbal
  rw [hc'] at hcost
  have hmid := (hmed P s σ D k₈ M L n Q H₈ X T Y α (64*A₁*A₂) (D₈*(Q:ℝ)^ε) B₈ hX ht
    scale hs hw hwq hy htx hyl hQ hn₈ hq₈ hα.le (hc' ▸ hc₀) (by positivity) hb₈
    (fun z hz => (hsize z hz).2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk₈) ht.le)) hwt hoff hheight (hdiv Q) hcount (fun m hq hl' =>
      (mediumBlockCost_mono_card _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hA₈.le hZ₈ hX.le ht.le (by linarith only [hy]) (hc' ▸ hc₀) (by positivity) hVV).trans
          (hcost m hq hl'))).trans hsum
  let H₉ := Q
  obtain ⟨U₁,U₂,K₀,n₉,Y₉,E₉,hn₉,hy₉,he₉,hprod,hseed,hp,hleft,hright,
    hcost₉,hsum₉⟩ := hbig
  have hl₉ := P.spin_fibre s (σ 0) T U₁ U₂ K₀ ht hprod hseed hp
    (fun i => (G₁ i).val) (fun z => (G₂ z).val)
    (fun i _ => (spinWord_spec (G₁ i)).2) (fun z _ => (spinWord_spec (G₂ z)).2)
    L₂.unique (fun i hi l => (L₁.height i hi (6 * spinSize (Pi.single l 1)) (by unfold spinSize; positivity)).trans (hleft l))
    (fun z hz v hv => (L₂.height z hz (24 * spinSize v) (by unfold spinSize; positivity)).trans (hright v hv))
  have hact := hlarge (P.active s (σ 0) T) s σ D L H₉ ((6*K₀^2+1)^16) M n₉ X T Y₉
    (D₈*(H₉:ℝ)^ε) J E₉ scale hs hw (hQ.trans_le hLmin) hn₉ hX ht (Nat.cast_nonneg _)
    hy₉ htx hwq he₉ (by positivity) (hdiv H₉) hl₉
  simp only [P.active_indices,P.active_box] at hact
  have hbig := (hact (fun z hz => (hsize z hz).2) hwt hoff hheight₉ (by
    intro q hq hq' u hu'
    obtain ⟨m,hm,hm',hc⟩ := hcost₉ q hq hq' u hu'
    let i := decide (2 ∣ u)
    exact ⟨m,hm,hm',(largeDivisorCost_mono_card _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (ha₉ i).le (hb₉ i).le (hc₉ i).le (hz₉ i) (by positivity) hX.le
      (by linarith only [hy₉]) hVV hII).trans hc⟩)).trans hsum₉
  have h₇ := (hsmallarc P s σ T scale hs D htent M L X hX ht hsm hM₀ hQ hLmin hlm
    htx hsep hwq hsize hwt hoff).1.trans hsmall
  have hpoint : (E.primitive.card : ℝ) * ((E.Q:ℝ)^6 * (W.width*(P.I.card*δ))) * R ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP
      (mul_nonneg (by positivity) hδw)) hr'.le).trans hE
  have htQ : T ≤ (Q:ℝ) := by
    have hj₀ : J ≠ 0 := by
      intro hj₀
      simp [hj₀] at hq₈
    have hj₁ : (1:ℝ) ≤ J := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj₀)
    exact (le_mul_of_one_le_left ht.le hj₁).trans (Nat.le_ceil _)
  refine ⟨⟨E,hj,hw,W.width*(P.I.card*δ),hδw,P.box_even s σ T scale hs D,hmod,?_,?_,
    hpoint,?_,h₂,⟨M,L,hM₀,hQ,hLmin,hlm,h₇,hmid,hbig⟩,P,σ,T,A₁,A₂,Q,α,hα,?_,
    ⟨D,scale,hs,rfl,ha₁,ha₂,rfl,htQ⟩,?_⟩⟩
  · intro p hp n _ d hd v hv
    apply P.cosetMass_of_rightSum s σ T scale hs D p hp n (d+1) v δ htent
    intro t ht i hi
    obtain ⟨U,a,hu,hm,hidx,he⟩ := spin_right_coset I₁ I₂ G₁ G₂ s σ T scale hs D p (d+1) v hv t i
    obtain ⟨K',r₀,α,CS,L,hy,hk',hr₀,hα,heα,hcs,hl,hbound,hdata⟩ := hcoset
    let Y := Y₂
    have hann := L₂.annulus
    have hu' : 1 ≤ (U.index:ℝ) := by
      rw [hidx]
      exact_mod_cast (show 0 < (localOrbit s σ (d+1)).card from card_pos.mpr ⟨v,hv⟩)
    have hsharp := spin_smoothed_bound Θ Cₘ hCₘ hdecay s σ T p (G₁ i) t W.width ht
      I₂ G₂ U a (4*(d+1)) Y K' r₀ δ₀ α CS M₅ L hu' hy hk' hr₀ hα.le hcs hm₅ hl hann
      (by
        intro β hβ ξ hξ hξ'
        obtain ⟨P₁,P₂,g,hs₁,hs₂,hrest⟩ := hdata p hp d hd U a hu hm i hi β hβ ξ hξ hξ'
        have hv := spin_haar_moment μ (hΘ'.trans hδ₂).le hy heα
        exact ⟨P₁,P₂,μ,g,hμ,hs₁,hs₂,hv.1,hv.2,hrest⟩)
    refine (congrArg norm he).trans_le ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (D.spatial_nonneg p) hs)]
    exact (mul_le_mul (mul_le_of_le_one_left hs (D.spatial_le p hp)) hsharp (norm_nonneg _) hs).trans hbound
  · intro n hn'
    obtain ⟨_,hdens,htail⟩ := hl n hn'
    have hc := (le_abs_self _).trans ((coordinateSeries_cutoff_rankin s W n m hd hQ).trans htail)
    change 2/R ≤ orbitDensity s W.labels n m at hdens
    change orbitDensity s W.labels n m - coordinateSeries s W n ≤ 1 / R at hc
    rw [show (2:ℝ)/R = 1/R+1/R by ring] at hdens
    have hs' : 1/R ≤ coordinateSeries s W n :=
      le_of_add_le_add_left (hdens.trans (sub_le_iff_le_add.mp hc))
    exact ⟨le_trans (by positivity) hs', fun hne =>
      (shell_main_product R _ _ _ hr hs' (hmain n (mem_erase.mpr ⟨hne,hn'⟩))).2⟩
  · have hRN : R ≤ N := by
      have hh : 1 ≤ N := one_le_pow₀ (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le hh hη'.le).trans_eq (Real.rpow_one N)
    refine (add_le_add (le_refl (2:ℝ)) h₁).trans ?_
    rw [le_div_iff₀ hr', add_mul, div_mul_cancel₀ _ hr'.ne']
    linarith only [hRN,hn]
  · exact hcount
  · exact ⟨Ymin,(2*C₄ + 2*Cₘ*D₅^2*M₅)*(r₅+1+r₅^(-(10:ℝ))),ε₅,hε₅,hδ₁,hδ₂,ann⟩

end Kontorovich.ApollonianLocalGlobal
