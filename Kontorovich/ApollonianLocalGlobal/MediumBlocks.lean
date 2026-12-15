module
public import Kontorovich.ApollonianLocalGlobal.ArcDivisors
public import Kontorovich.ApollonianLocalGlobal.MediumWordsDivisors

/-! BK §8. The last dyadic block may end before twice its left endpoint. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical ContDiff
variable {ι κ : Type*}

theorem medium_blocks (f : ℕ → ℝ) (Q L n : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (hl : L ≤ 2^n*Q)
    (h : ∀ M : ℕ, Q ≤ M → M < L → (∑ c ∈ Ico M (min L (2*M)), f c) ≤ B) :
    (∑ c ∈ Ico Q L, f c) ≤ n*B := by
  induction n generalizing Q with
  | zero =>
    simp only [pow_zero,one_mul] at hl
    simp [Ico_eq_empty_of_le hl]
  | succ n ih =>
    by_cases hq : Q < L
    · have hp : L ≤ 2^n*(2*Q) := by rw [← mul_assoc,← pow_succ]; exact hl
      have hh := ih (2*Q) hp (fun M hm => h M (by omega))
      have he : (∑ c ∈ Ico Q L, f c) = (∑ c ∈ Ico Q (min L (2*Q)), f c) +
          ∑ c ∈ Ico (2*Q) L, f c := by
        rcases le_total L (2*Q) with ha | ha
        · simp [min_eq_left ha,Ico_eq_empty_of_le ha]
        rw [min_eq_right ha,sum_Ico_consecutive _ (by omega) ha]
      rw [he,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
      exact add_le_add (h Q le_rfl hq) hh
    · rw [Ico_eq_empty_of_le (le_of_not_gt hq),sum_empty]
      positivity

private theorem medium_block_energy {α : Type*} (I : Finset α) (a : α → ℕ)
    (M L : ℕ) (hm : 0 < M) (f : ℕ → ℝ) (A B E : ℝ)
    (ha : 0 ≤ A) (he : 0 ≤ E)
    (hs : (∑ i ∈ I, ∑ j ∈ I, ∑ c ∈ Icc 1 (2*M), mediumWeight (a i) (a j) c) ≤ B)
    (hf : ∀ c ∈ Ico M (min L (2*M)), f c ≤
      A*((∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c)/(c:ℝ)^(5/4:ℝ)) + E) :
    (∑ c ∈ Ico M (min L (2*M)), f c) ≤ A*(B/(M:ℝ)^(5/4:ℝ)) + M*E := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ha
    refine le_trans (b := ∑ c ∈ Ico M (2*M),
      (∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c)/(c:ℝ)^(5/4:ℝ)) ?_ ?_
    · apply sum_le_sum_of_subset_of_nonneg
      · exact fun c hc => mem_Ico.mpr ⟨(mem_Ico.mp hc).1, (mem_Ico.mp hc).2.trans_le (min_le_right _ _)⟩
      intro c _ _
      exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        medium_weight_nonneg _ _ _) (by positivity)
    · simp_rw [sum_div]
      rw [sum_comm]
      simp_rw [sum_comm (s := Ico M (2*M)) (t := I)]
      exact medium_dyadic_sum_le I a M hm B hs
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he

def mediumPartnerCost (η C D : ℝ) (V Q H m : ℕ) : ℝ :=
  (V:ℝ) * ((C/(Q:ℝ)^η + D*(C/((H+1:ℕ):ℝ)^η)) *
    (((2*m:ℕ):ℝ)^(1/4:ℝ)*(2*m:ℕ)*(2*D)) +
    V*((H:ℝ)^2*((2*m:ℕ)*(2*D))))

def mediumBlockCost (A Z X T Y ε scale η C D : ℝ) (U k F L N V Q H m : ℕ) : ℝ :=
  scale^2*U^2*((A*(2*(k:ℝ)+1)^4*X^2/T)*(U:ℝ)^4*(L:ℝ)^ε) *
    (mediumPartnerCost η C D V Q H m/(m:ℝ)^(5/4:ℝ)) +
  m*(scale^2*U^2*(4/(F:ℝ)*((V:ℝ)*Z*U*(L:ℝ)^3/(X*Y^N))^2))

/-- BK §8. Write Q₀ = D.Q. The integral over Q₀ ≤ c < L is at most nB,
where L ≤ 2^n Q₀ and each dyadic block starting at m costs at most B.
Here Q bounds the bends, not the denominators. The modular hypothesis
bounds the number of retained pairs in one residue class by C/d^η.
It is supplied by WordShell.modular_count (Lemma 5.2). -/
theorem WordShell.medium_range (χ : Bool → OscillatoryPlane → ℂ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 R)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A Z : ℝ, 0 < A ∧ 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (k F L n Q H : ℕ) (X T Y η C D₀ B : ℝ),
      0 < X → 0 < T → ∀ (scale : ℝ) (hs : 0 ≤ scale) (hw : D.width ≤ 1),
      2*D.width*(D.Q:ℝ)^2 ≤ 1 → 1 ≤ Y →
      T*X ≤ F → Y*L ≤ X*k → 0 < D.Q → L ≤ 2^n*D.Q →
      0 < Q → 0 ≤ η → 0 ≤ C → 0 ≤ D₀ → 0 ≤ B →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ k*T) →
      (∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u, χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let a := P.cutBend s (σ 0)
      let V := (P.box s σ T scale hs D).window
      (∀ i ∈ I, a i ≤ Q) →
      (∀ v : ℕ, 0 < v → v ≤ Q^3 → (v.divisors.card : ℝ) ≤ D₀) →
      (∀ d : ℕ, 0 < d → d ≤ Q → ∀ b : ℤ,
        ((I.filter fun iz =>
          (d:ℤ) ∣ orbit s.bend (P.right iz.2 ++ P.left iz.1) (σ 0) - b).card:ℝ) ≤ C/(d:ℝ)^η) →
      (∀ m : ℕ, D.Q ≤ m → m < L →
        mediumBlockCost A Z X T Y ε scale η C D₀ D.U k F L N I.card Q H m ≤ B) →
      (∑ c ∈ Ico D.Q L, arcEnergy (minorSignal s V (minorMultiplier V hw)) F c) ≤ n*B := by
  obtain ⟨A,Z,ha,hz,h⟩ := WordShell.medium_arc (ι := ι) (κ := κ) χ hχ hc R hR hsupp N ε hε
  refine ⟨A,Z,ha,hz,?_⟩
  intro P s σ D k F L n Q H X T Y η C D₀ B hx ht scale hs hw hsp hy hf hk hq hn hQ hη hC hd hb
    hsize hg ho I a V hh hτ hmod hcost
  apply medium_blocks _ _ _ _ _ hb hn
  intro m hm ml
  have hm' := hq.trans_le hm
  have hy' := zero_lt_one.trans_le hy
  have hp := P.medium_sum_of_modular_bound s (σ 0) T ht.le (2*m) H Q hQ η C D₀ hη hC hd hh hτ hmod
  refine le_trans ?_ (hcost m hm ml)
  unfold mediumBlockCost
  refine medium_block_energy I a m L hm' _ _ _ _ (by positivity) (by positivity) hp ?_
  intro c hc'
  obtain ⟨hl,hu⟩ := mem_Ico.mp hc'
  have hu' := (lt_min_iff.mp hu).1.le
  let _ : NeZero c := ⟨(hm'.trans_le hl).ne'⟩
  have hh' : Y*c ≤ X*k := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu') hy'.le).trans hk
  let W := ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c
  have hw' : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => medium_weight_nonneg _ _ _
  refine (h P s σ D c k F X T Y hx ht scale hs hw hsp hy hf hh' hsize hg ho).trans ?_
  calc
    _ ≤ scale^2*D.U^2 * (
        (A*(2*(k:ℝ)+1)^4*X^2/T) * (D.U:ℝ)^4 * ((L:ℝ)^ε * W / (c:ℝ)^(5/4:ℝ)) +
        4/(F:ℝ)*((I.card:ℝ)*Z*D.U*(L:ℝ)^3/(X*Y^N))^2) := by
          dsimp only [W,I,a] at hw' ⊢
          gcongr
    _ = _ := by unfold W; ring

end Kontorovich.ApollonianLocalGlobal
