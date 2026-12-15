module
public import Kontorovich.ApollonianLocalGlobal.LargeCases
public import Kontorovich.ApollonianLocalGlobal.MediumBlocks

/-! BK (9.6)–(9.12). Keep the length of the real arc in the bound,
then sum paired factors over c before bounding frequency collisions. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ContDiff
variable {ι κ : Type*}

def largeMassCost (A B C ε D : ℝ) (Q u H M L V I : ℕ) :=
  let r := ((2*M+1:ℕ):ℝ)
  (V:ℝ)*((V:ℝ)*r^4*largeOrdinaryCost A B ε D Q u H M +
    ((I:ℝ)*L)*(C*((H:ℝ)*r)^ε*(r^2+H*r))*(32*(u:ℝ)^2*D))

def largeDivisorCost (A B C Z ε D X Y W : ℝ) (Q u H M L V I N F : ℕ) :=
  4/((Q:ℝ)*F)*(W*X^2/(u:ℝ)^2)^2*largeMassCost A B C ε D Q u H M L V I +
  Q*(4/(F:ℝ)*((V:ℝ)*Z*u*(2*(Q:ℝ))^3/(X*Y^N))^2)

private theorem large_arc_cost (X Z Y V B G : ℝ) (u N Q c F : ℕ) [NeZero c]
    (hx : 0 < X) (hz : 0 ≤ Z) (hy : 1 ≤ Y) (hv : 0 ≤ V) (hg : 0 ≤ G)
    (hu : 0 < u) (hq : 0 < Q) (hc : c ∈ Ico Q (2*Q)) (hf : 0 < F) :
    let q := minorDenominator c u
    let x := X * ((u:ℝ)*q)⁻¹
    let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
    2*(1/((c:ℝ)*F)) * (2*(B^2 * G) + 2*Fintype.card (ZMod c)ˣ*(V*E)^2) ≤
      4/((Q:ℝ)*F)*B^2*G + 4/(F:ℝ)*(V*Z*u*(2*(Q:ℝ))^3/(X*Y^N))^2 := by
  intro q x E
  let _ : NeZero q := minorDenominator_neZero c u
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc' : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hqc : (Q:ℝ) ≤ c := by exact_mod_cast (mem_Ico.mp hc).1
  have hq' : (q:ℝ) ≤ 2*(Q:ℝ) := by
    exact_mod_cast (Nat.div_le_self c ((u^2).gcd c)).trans (mem_Ico.mp hc).2.le
  have hh : (Fintype.card (ZMod c)ˣ:ℝ) ≤ c := by
    exact_mod_cast (Fintype.card_le_of_injective (fun z : (ZMod c)ˣ => (z:ZMod c))
      (fun _ _ h => Units.ext h)).trans_eq (ZMod.card c)
  have hy' := zero_lt_one.trans_le hy
  have hE : E = Z*u*(q:ℝ)^3/(X*Y^N) := by
    unfold E x
    field_simp
  rw [mul_add,hE]
  apply add_le_add
  · calc
      _ ≤ 2*(1/((Q:ℝ)*F)) * (2*(B^2*G)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(1/((c:ℝ)*F))*(2*(c:ℝ)*(V*(Z*u*(2*(Q:ℝ))^3/(X*Y^N)))^2) := by gcongr
      _ = _ := by field_simp; ring

private theorem WordShell.large_block_divisor (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A B C Z : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (Q u H M L F : ℕ) (S : Finset ℕ) (X T Y Δ J : ℝ),
      0 < Q → 0 < u → S ⊆ Ico Q (2*Q) → 0 < X → 0 < T → 0 ≤ J → 1 ≤ Y →
      T*X ≤ F → (u:ℝ)*J ≤ M → Y*u*(2*(Q:ℝ)) ≤ X*M → 0 ≤ Δ →
      (∀ v : ℕ, 0 < v → v ≤ H^3 → (v.divisors.card:ℝ) ≤ Δ) →
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ J*T) →
      (∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let f := fun z => form (P.quadAt s σ z)
      let b := P.cutBend s (σ 0)
      (∀ z ∈ I, b z ≤ H ∧ (H:ℤ)^2 ≤ (b z:ℤ)^2*(K:ℤ)^2 ∧
        0 ≤ (f z).a ∧ (f z).a ≤ H ∧ 0 < (f z).c ∧ (f z).c ≤ H ∧
        |(f z).b/2| ≤ (H:ℤ)) →
      (∑ c ∈ S, arcEnergy (P.divisorSignal s σ T D u) F c) ≤
        largeDivisorCost A B C Z ε Δ X Y (∫ z, ‖χ z‖) Q u H M L I.card P.I.card N F := by
  obtain ⟨A,B,C,ha,hb,hc',h⟩ := WordShell.large_block_mass (ι := ι) (κ := κ) K ε hε
  obtain ⟨Z,hz,harc⟩ := WordShell.large_divisor_arc (ι := ι) (κ := κ) χ hχ hc R hR hsupp N
  refine ⟨A,B,C,Z,ha,hb,hc',hz,?_⟩
  intro P s σ D Q u H M L F S X T Y Δ J hq hu hS hx ht hj hy hf hm hm' hd hτ hl hs hw ho I f b hh
  have hf' : 0 < F := by exact_mod_cast (mul_pos ht hx).trans_le hf
  let G (c : S) :=
    letI : NeZero c.val := ⟨(hq.trans_le (mem_Ico.mp (hS c.property)).1).ne'⟩
    P.largeMass s σ T u M c.val
  let W := (∫ z, ‖χ z‖) * X^2/(u:ℝ)^2
  let E := 4/(F:ℝ)*((I.card:ℝ)*Z*u*(2*(Q:ℝ))^3/(X*Y^N))^2
  have hp (c : S) (_ : c ∈ S.attach) : arcEnergy (P.divisorSignal s σ T D u) F c.val ≤
      4/((Q:ℝ)*F)*W^2*G c + E := by
    have hc₀ := hS c.property
    let _ : NeZero c.val := ⟨(hq.trans_le (mem_Ico.mp hc₀).1).ne'⟩
    have hlim : (c.val:ℝ) ≤ 2*(Q:ℝ) := by exact_mod_cast (mem_Ico.mp hc₀).2.le
    have hy' := zero_lt_one.trans_le hy
    have hmc : Y*u*c.val ≤ X*M := (mul_le_mul_of_nonneg_left hlim (by positivity : 0 ≤ Y*u)).trans hm'
    have hg : 0 ≤ G c := by
      unfold G WordShell.largeMass
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => norm_nonneg _
    exact (harc P s σ D c.val u M F X T J Y hx ht hu hj hy hf hm hmc hs hw ho).trans
      (large_arc_cost X Z Y I.card W (G c) u N Q c.val F hx hz hy (Nat.cast_nonneg _) hg hu hq hc₀ hf')
  rw [← sum_attach]
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_attach]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (h P s σ T Q u H M L hq hu S hS Δ ht.le hd hτ hl hh)
      (by positivity)
  · have hcard := card_le_card hS
    rw [Nat.card_Ico] at hcard
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : S.card ≤ Q))
      (by unfold E; positivity)

/-- BK §9. For q ≤ c ≤ F the total energy is at most n·scale²·U²·E.
Here q is the first large denominator, F is the Farey order, and n dyadic
blocks cover this interval. L bounds the number of second factors giving
one quadruple. The frequency radius M may depend on both the block Q
and the divisor u, while E must work for all such choices. -/
theorem WordShell.large_range (χ : Bool → OscillatoryPlane → ℂ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 R)
    (N K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A B C Z : Bool → ℝ, (∀ i, 0 < A i) ∧ (∀ i, 0 < B i) ∧ (∀ i, 0 < C i) ∧ (∀ i, 0 ≤ Z i) ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (q H L F n : ℕ) (X T Y Δ J E scale : ℝ)
      (hs : 0 ≤ scale) (hw : D.width ≤ 1),
      0 < q → F+1 ≤ 2^n*q → 0 < X → 0 < T → 0 ≤ J → 1 ≤ Y →
      T*X ≤ F → 2*D.width*(D.Q:ℝ)^2 ≤ 1 → 0 ≤ E → 0 ≤ Δ →
      (∀ v : ℕ, 0 < v → v ≤ H^3 → (v.divisors.card:ℝ) ≤ Δ) →
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ J*T) →
      (∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u, χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let f := fun z => form (P.quadAt s σ z)
      let b := P.cutBend s (σ 0)
      let V := (P.box s σ T scale hs D).window
      (∀ z ∈ I, b z ≤ H ∧ (H:ℤ)^2 ≤ (b z:ℤ)^2*(K:ℤ)^2 ∧
        0 ≤ (f z).a ∧ (f z).a ≤ H ∧ 0 < (f z).c ∧ (f z).c ≤ H ∧
        |(f z).b/2| ≤ (H:ℤ)) →
      (∀ Q : ℕ, q ≤ Q → Q < F+1 → ∀ u ∈ Ico 1 D.U,
        let i := decide (2 ∣ u)
        ∃ M : ℕ, (u:ℝ)*J ≤ M ∧ Y*u*(2*(Q:ℝ)) ≤ X*M ∧
          largeDivisorCost (A i) (B i) (C i) (Z i) ε Δ X Y (∫ z, ‖χ i z‖)
            Q u H M L I.card P.I.card N F ≤ E) →
      (∑ c ∈ Ico q (F+1), arcEnergy (minorSignal s V (minorMultiplier V hw)) F c) ≤
        n*(scale^2*D.U^2*E) := by
  choose A B C Z hA hB hC hZ h using fun i => WordShell.large_block_divisor
    (ι := ι) (κ := κ) (χ i) (hχ i) (hc i) R hR (hsupp i) N K ε hε
  refine ⟨A,B,C,Z,hA,hB,hC,hZ,?_⟩
  intro P s σ D q H L F n X T Y Δ J E scale hs hw hq hn hx ht hj hy hf hsp he hd
    hτ hl hsize hg ho I f b V hh hcost
  apply medium_blocks _ _ _ _ _ (by positivity) hn
  intro Q hQ hQ'
  let S := Ico Q (min (F+1) (2*Q))
  have sub : S ⊆ Ico Q (2*Q) := fun c hc =>
    mem_Ico.mpr ⟨(mem_Ico.mp hc).1,(mem_Ico.mp hc).2.trans_le (min_le_right _ _)⟩
  have hp := hq.trans_le hQ
  have ht' (c : ℕ) (h' : c ∈ S) :
      arcEnergy (minorSignal s V (minorMultiplier V hw)) F c ≤
      scale^2*D.U*∑ u ∈ Ico 1 D.U, arcEnergy (P.divisorSignal s σ T D u) F c := by
    let _ : NeZero c := ⟨(hp.trans_le (mem_Ico.mp h').1).ne'⟩
    exact P.minor_arc_divisors s σ T scale hs D hw hsp F c
  have hu (u) (hu : u ∈ Ico 1 D.U) :
      (∑ c ∈ S, arcEnergy (P.divisorSignal s σ T D u) F c) ≤ E := by
    obtain ⟨M,hm,hm',hE⟩ := hcost Q hQ hQ' u hu
    exact (h (decide (2 ∣ u)) P s σ D Q u H M L F S X T Y Δ J hp (mem_Ico.mp hu).1 sub
      hx ht hj hy hf hm hm' hd hτ hl hsize (hg u hu) (ho u hu) hh).trans hE
  refine (sum_le_sum ht').trans ?_
  rw [← mul_sum,sum_comm]
  have hs' := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hs'
  have hu' := hs'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le D.U 1)) he)
  exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ scale^2*D.U)).trans_eq (by ring)

end Kontorovich.ApollonianLocalGlobal
