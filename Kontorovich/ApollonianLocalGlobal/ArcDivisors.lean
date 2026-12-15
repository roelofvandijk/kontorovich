module
public import Kontorovich.ApollonianLocalGlobal.MediumSignal
public import Kontorovich.ApollonianLocalGlobal.ArcUnits
public import Kontorovich.ApollonianLocalGlobal.MinorGlobal

/-! BK (8.1) and (9.3). Apply Cauchy in the Möbius divisor only.
The different words are kept together until after the numerator sum. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle CircleMethod MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ContDiff
variable {ι κ : Type*}

def WordShell.divisorSignal (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T : ℝ) (D : BoxEnsemble) (u : ℕ) : Signal :=
  ∑ z ∈ P.indices s (σ 0) T, ∑ p ∈ divisibleBox D u,
    (D.spatial p:ℂ) • fourier (shifted (P.quadAt s σ z) p.1 p.2)

theorem WordShell.divisorSignal_apply (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T : ℝ) (D : BoxEnsemble) (u : ℕ) (t : AddCircle (1:ℝ)) :
    P.divisorSignal s σ T D u t =
      ∑ z ∈ P.indices s (σ 0) T, spatialSignal D (P.quadAt s σ z) u t := by
  simp only [divisorSignal, spatialSignal, ContinuousMap.sum_apply, ContinuousMap.smul_apply,smul_eq_mul]

private theorem WordShell.minor_divisor_point (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (hw : D.width ≤ 1) (hsp : 2*D.width*(D.Q:ℝ)^2 ≤ 1) (t : AddCircle (1:ℝ)) :
    let W := (P.box s σ T scale hs D).window
    ‖minorSignal s W (minorMultiplier W hw) t‖^2 ≤
      scale^2*D.U*∑ u ∈ Ico 1 D.U, ‖P.divisorSignal s σ T D u t‖^2 := by
  intro W
  rw [minorSignal_factor,ContinuousMap.mul_apply,norm_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (minorMultiplier_norm_le_one W hw hsp t)) 2).trans ?_
  rw [P.truncatedSignal_eq s σ T scale hs D t, norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hs,mul_pow,mul_assoc,sum_comm]
  simp_rw [← mul_sum, ← P.divisorSignal_apply]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply minor_divisor_cauchy
  · rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  · intro u _
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u)

theorem WordShell.minor_arc_divisors (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (hw : D.width ≤ 1) (hsp : 2*D.width*(D.Q:ℝ)^2 ≤ 1) (M c : ℕ) [NeZero c] :
    let W := (P.box s σ T scale hs D).window
    arcEnergy (minorSignal s W (minorMultiplier W hw)) M c ≤
      scale^2*D.U*∑ u ∈ Ico 1 D.U, arcEnergy (P.divisorSignal s σ T D u) M c := by
  intro W
  let r := 1 / ((c:ℝ)*M)
  let A := Set.Icc (-r) r
  let F (Z : Signal) (t : ℝ) := ∑ b : (ZMod c)ˣ,
    ‖Z (arcCenter c (b:ZMod c).val + (t : AddCircle (1:ℝ)))‖^2
  let G (u : ℕ) := F (P.divisorSignal s σ T D u)
  have hg (u : ℕ) (_ : u ∈ Ico 1 D.U) : IntegrableOn (G u) A :=
    arc_unit_sum_integrableOn_Icc _ c _ _
  simp_rw [arcEnergy_eq_integral_units]
  change (∫ t in A, F _ t) ≤ scale^2*D.U*∑ u ∈ Ico 1 D.U, ∫ t in A, G u t
  rw [← integral_finsetSum _ hg, ← integral_const_mul]
  refine setIntegral_mono_on (arc_unit_sum_integrableOn_Icc _ c _ _)
    ((integrable_finsetSum _ hg).const_mul _) measurableSet_Icc ?_
  intro t _
  dsimp only [G,F]
  rw [sum_comm (s := Ico 1 D.U),mul_sum]
  exact sum_le_sum fun b _ => P.minor_divisor_point s σ T scale hs D hw hsp _

private theorem medium_cost (K L Z X T Y V W ε : ℝ) (N k u c F : ℕ) [NeZero c]
    (hK : 0 < K) (hL : 0 < L) (hZ : 0 ≤ Z) (hx : 0 < X) (ht : 0 < T)
    (hy : 1 ≤ Y) (hv : 0 ≤ V) (hw : 0 ≤ W) (hu : 0 < u) (hf : 0 < F) :
    let q := minorDenominator c u
    let x := X * ((u:ℝ)*q)⁻¹
    let J := Icc (fun _ : Fin 2 => -((k*u:ℕ):ℤ)) (fun _ => ((k*u:ℕ):ℤ))
    let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
    2*((K * (c:ℝ)^ε * ((c:ℝ)/q)^2 / (c:ℝ)^(5/4:ℝ)) * (J.card:ℝ)^2 * W) *
      (2*(L*X^2/(u:ℝ)^2)^2*Real.pi/(X^2*T)) +
      2*(1/((c:ℝ)*F))*(2*Fintype.card (ZMod c)ˣ*(V*E)^2) ≤
    (4*Real.pi*K*L^2*(2*(k:ℝ)+1)^4*X^2/T) * (u:ℝ)^4 *
      ((c:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
      4/(F:ℝ)*(V*Z*u*(c:ℝ)^3/(X*Y^N))^2 := by
  intro q x J E
  have hc : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  let _ : NeZero q := minorDenominator_neZero c u
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq : (q:ℝ) ≤ c := by exact_mod_cast Nat.div_le_self c ((u^2).gcd c)
  have he : (u^2).gcd c * q = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq' : (c:ℝ)/q ≤ (u:ℝ)^2 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast he.symm.le.trans (Nat.mul_le_mul_right q
      (Nat.le_of_dvd (pow_pos hu _) (Nat.gcd_dvd_left _ c)))
  have hj : (J.card:ℝ) ≤ ((2*(k:ℝ)+1)*u)^2 := by
    unfold J
    rw [minor_frequency_box_card]
    push_cast
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
    gcongr
    linarith
  have hh : (Fintype.card (ZMod c)ˣ:ℝ) ≤ c := by
    exact_mod_cast (Fintype.card_le_of_injective (fun z : (ZMod c)ˣ => (z:ZMod c))
      (fun _ _ h => Units.ext h)).trans_eq (ZMod.card c)
  have hy' := zero_lt_one.trans_le hy
  have hE : E = Z*u*(q:ℝ)^3/(X*Y^N) := by
    unfold E x
    field_simp
  apply add_le_add
  · have hb := mul_le_mul_of_nonneg_right
      (show 2*((K * (c:ℝ)^ε * ((c:ℝ)/q)^2 / (c:ℝ)^(5/4:ℝ)) * (J.card:ℝ)^2 * W) ≤
         2*((K * (c:ℝ)^ε * ((u:ℝ)^2)^2 / (c:ℝ)^(5/4:ℝ)) * (((2*(k:ℝ)+1)*u)^2)^2 * W)
       by gcongr) (show 0 ≤ 2*(L*X^2/(u:ℝ)^2)^2*Real.pi/(X^2*T) by positivity)
    refine hb.trans_eq ?_
    field_simp; ring
  · rw [hE]
    calc
      _ ≤ 2*(1/((c:ℝ)*F))*(2*(c:ℝ)*(V*(Z*u*(c:ℝ)^3/(X*Y^N)))^2) := by gcongr
      _ = _ := by field_simp; ring

private theorem WordShell.medium_divisor_arc (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A Z : ℝ, 0 < A ∧ 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (c : ℕ) [NeZero c] (u k F : ℕ) (X T Y : ℝ),
      0 < X → 0 < T → 0 < u → 1 ≤ Y →
      T*X ≤ F → Y*c ≤ X*k →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ k*T) →
      (∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let a := P.cutBend s (σ 0)
      let W := ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c
      arcEnergy (P.divisorSignal s σ T D u) F c ≤
        (A*(2*(k:ℝ)+1)^4*X^2/T) * (u:ℝ)^4 * ((c:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
        4/(F:ℝ)*((I.card:ℝ)*Z*u*(c:ℝ)^3/(X*Y^N))^2 := by
  obtain ⟨K,L,Z,hK,hL,hZ,h⟩ :=
    WordShell.medium_integral (ι := ι) (κ := κ) χ hχ hc R hR hsupp N ε hε
  refine ⟨4*Real.pi*K*L^2,Z,by positivity,hZ,?_⟩
  intro P s σ D c _ u k F X T Y hx ht hu hy hf hm hs hw ho I a W
  have hc' : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hf' := (mul_pos ht hx).trans_le hf
  let r := 1/((c:ℝ)*F)
  have hr : r*T*X*c ≤ 1 := by
    unfold r
    field_simp
    linarith
  have hj : Y*u*c ≤ X*((k*u:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg u : (0:ℝ) ≤ u)]
  have hw' : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => medium_weight_nonneg _ _ _
  rw [arcEnergy_eq_integral_units]
  simp_rw [P.divisorSignal_apply]
  exact (h P s σ D c u (k*u) X T r k Y hx ht hu (by positivity) hy (by unfold r; positivity)
    hr (by push_cast; exact le_of_eq (mul_comm _ _)) hj hs hw ho).trans
      (medium_cost K L Z X T Y I.card W ε N k u c F hK hL hZ hx ht hy
        (Nat.cast_nonneg _) hw' hu (by exact_mod_cast hf'))

theorem WordShell.medium_arc (χ : Bool → OscillatoryPlane → ℂ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 R)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A Z : ℝ, 0 < A ∧ 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (c : ℕ) [NeZero c] (k F : ℕ) (X T Y : ℝ),
      0 < X → 0 < T → ∀ (scale : ℝ) (hs : 0 ≤ scale) (hw : D.width ≤ 1),
      2*D.width*(D.Q:ℝ)^2 ≤ 1 → 1 ≤ Y →
      T*X ≤ F → Y*c ≤ X*k →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ k*T) →
      (∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u, χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let a := P.cutBend s (σ 0)
      let W := ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c
      let V := (P.box s σ T scale hs D).window
      arcEnergy (minorSignal s V (minorMultiplier V hw)) F c ≤ scale^2*D.U^2 * (
        (A*(2*(k:ℝ)+1)^4*X^2/T) * (D.U:ℝ)^4 * ((c:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
        4/(F:ℝ)*((I.card:ℝ)*Z*D.U*(c:ℝ)^3/(X*Y^N))^2) := by
  choose A Z hA hZ h using fun i => WordShell.medium_divisor_arc (ι := ι) (κ := κ)
    (χ i) (hχ i) (hc i) R hR (hsupp i) N ε hε
  let K := max (A false) (A true)
  let L := max (Z false) (Z true)
  have hk : 0 < K := (hA false).trans_le (le_max_left _ _)
  have hl : 0 ≤ L := (hZ false).trans (le_max_left _ _)
  refine ⟨K,L,hk,hl,?_⟩
  intro P s σ D c _ k F X T Y hx ht scale hs hw hsp hy hf hm hb hg ho I a W V
  have hw' : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => medium_weight_nonneg _ _ _
  have hy' := zero_lt_one.trans_le hy
  let B := (K*(2*(k:ℝ)+1)^4*X^2/T) * (D.U:ℝ)^4 * ((c:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
        4/(F:ℝ)*((I.card:ℝ)*L*D.U*(c:ℝ)^3/(X*Y^N))^2
  have hn : 0 ≤ B := by unfold B; positivity
  have hu (u : ℕ) (hu : u ∈ Ico 1 D.U) : arcEnergy (P.divisorSignal s σ T D u) F c ≤ B := by
    let i := decide (2 ∣ u)
    have ha : A i ≤ K := by unfold K; cases i <;> simp
    have hz : Z i ≤ L := by unfold L; cases i <;> simp
    have ha' := hA i
    have hz' := hZ i
    have hu' := (mem_Ico.mp hu).2.le
    refine (h i P s σ D c u k F X T Y hx ht (mem_Ico.mp hu).1 hy hf hm hb (hg u hu) (ho u hu)).trans ?_
    change (A i*(2*(k:ℝ)+1)^4*X^2/T) * (u:ℝ)^4 * ((c:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
        4/(F:ℝ)*((I.card:ℝ)*Z i*u*(c:ℝ)^3/(X*Y^N))^2 ≤ B
    unfold B
    gcongr
  refine (P.minor_arc_divisors s σ T scale hs D hw hsp F c).trans ?_
  have hsum : (∑ u ∈ Ico 1 D.U, arcEnergy (P.divisorSignal s σ T D u) F c) ≤ D.U*B := by
    refine (sum_le_sum hu).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn
  refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ scale^2*D.U by positivity)).trans_eq ?_
  change _ = scale^2*D.U^2*B
  ring

end Kontorovich.ApollonianLocalGlobal
