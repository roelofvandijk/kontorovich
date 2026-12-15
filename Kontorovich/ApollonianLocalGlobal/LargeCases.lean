module
public import Kontorovich.ApollonianLocalGlobal.LargeSignal
public import Kontorovich.ApollonianLocalGlobal.LargeBudget
public import Kontorovich.ApollonianLocalGlobal.LargeExact
public import Kontorovich.ApollonianLocalGlobal.LargeUnequal

/-! BK Propositions 9.2–9.4. Separate the two signed differences
before averaging the arithmetic factors over a dyadic block. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset CircleMethod
open scoped Classical
variable {ι κ : Type*}

def largeBlockPair (Q u : ℕ) (S : Finset ℕ) (hQ : 0 < Q) (hS : S ⊆ Ico Q (2*Q))
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (w w' : List (Fin 4)) (n m : Fin 2 → ℤ) :=
  ∑ c ∈ S.attach,
    letI : NeZero c.val := ⟨(hQ.trans_le (mem_Ico.mp (hS c.property)).1).ne'⟩
    largePair u (minor_conductor_unit c.val u).1 (largeUnit u c.val) s σ w w' n m

def largeOrdinaryCost (A B ε D : ℝ) (Q u H M : ℕ) :=
  A * (2*(Q:ℝ))^ε * (u:ℝ)^4 * (2*(Q:ℝ)) * (H:ℝ)^2 * D / (Q:ℝ)^(5/4:ℝ) +
  B * (u:ℝ)^10 * (2*(Q:ℝ)) * D / (Q:ℝ)^(9/8:ℝ) *
    (18*(H:ℝ)*(M:ℝ)^2)^(1/2:ℝ)

def frameDual (s : Seed) (σ : Equiv.Perm (Fin 4)) (w : List (Fin 4)) (u : ℕ) (n : Fin 2 → ℤ) :=
  let f := form (frame s w σ)
  largeDualValue u f.a (f.b/2) f.c (n 0) (n 1)

private theorem large_block_cases (ε : ℝ) (hε : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ (Q u H M : ℕ) (hQ : 0 < Q) (_hu : 0 < u) (S : Finset ℕ) (hS : S ⊆ Ico Q (2*Q))
      (s : Seed) (σ : Equiv.Perm (Fin 4)) (w w' : List (Fin 4)) (n m : Fin 2 → ℤ)
      (a b : ℕ) (D : ℝ), 0 ≤ D → 0 < a → 0 < b → a ≤ H → b ≤ H →
      frame s w σ 0 = (a:ℤ) → frame s w' σ 0 = (b:ℤ) →
      (∀ v : ℕ, 0 < v → v ≤ H^3 → (v.divisors.card:ℝ) ≤ D) →
      let d := frameDual s σ w' u m - frameDual s σ w u n
      (d.natAbs:ℝ) ≤ 18*(H:ℝ)*(M:ℝ)^2 →
      let G := largeBlockPair Q u S hQ hS s σ w w' n m
      let C := largeOrdinaryCost A B ε D Q u H M
      (b ≠ a → G ≤ C) ∧ (b = a → d ≠ 0 → G ≤ C) ∧
        (b = a → d = 0 → G ≤ 32*(u:ℝ)^2*D) := by
  obtain ⟨A,hA,hne⟩ := large_unequal_modulus_sum ε hε
  obtain ⟨B,hB,hdual⟩ := large_dual_modulus_sum
  refine ⟨A,B,hA,hB,?_⟩
  intro Q u H M hQ hu S hS s σ w w' n m a b D hd ha hb hah hbh he he' hτ d hsize G C
  have hp := framePhase_data s w σ 1 0 0
  have hp' := framePhase_data s w' σ 1 0 0
  let f := form (frame s w σ)
  let g := form (frame s w' σ)
  have hdet : f.a*f.c-(f.b/2)^2 = (a:ℤ)^2 := hp.2.trans (congrArg (fun x : ℤ => x^2) he)
  have hdet' : g.a*g.c-(g.b/2)^2 = (b:ℤ)^2 := hp'.2.trans (congrArg (fun x : ℤ => x^2) he')
  have ha' : (a:ℤ) ≠ 0 := by omega
  have hta : (((a:ℤ)^2).natAbs.divisors.card:ℝ) ≤ D := by
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    refine hτ _ (by positivity) ?_
    have h₁ : 1 ≤ H := by omega
    calc
      _ ≤ H^2 := by gcongr
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold G largeBlockPair largePair C largeOrdinaryCost
  simp only [he,he']
  constructor
  · intro hn
    have hg := (Nat.gcd_le_left b ha).trans hah
    have hdiff : ((a:ℤ)-b).natAbs ≤ H := by omega
    have hta' := hτ (a*b*((a:ℤ)-b).natAbs) (by
      have hpos : 0 < ((a:ℤ)-b).natAbs := by omega
      positivity) (by rw [pow_succ,sq]; gcongr)
    refine (hne Q u hQ hu S hS s w w' σ σ a b ha hb (Ne.symm hn) he he'
      (n 0) (n 1) (m 0) (m 1) (largeUnit u)).trans ?_
    apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
  constructor
  · rintro rfl h
    simp only [sub_self]
    refine (hdual Q u hQ hu S hS f.a (f.b/2) f.c g.a (g.b/2) g.c _
      (n 0) (n 1) (m 0) (m 1) ha' hp.1 hp'.1 hdet hdet' (largeUnit u) h).trans ?_
    apply le_add_of_nonneg_of_le (by positivity)
    bound
  · rintro rfl _
    simp only [sub_self]
    exact (large_equal_bend_modulus_sum Q u hQ hu S hS f.a (f.b/2) f.c g.a (g.b/2) g.c _
      (n 0) (n 1) (m 0) (m 1) ha' hp.1 hp'.1 hdet hdet' (largeUnit u)).trans
        (mul_le_mul_of_nonneg_left hta (by positivity))

theorem WordShell.large_block_mass (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ)
      (Q u H M L : ℕ) (hQ : 0 < Q) (_hu : 0 < u) (S : Finset ℕ) (hS : S ⊆ Ico Q (2*Q))
      (D : ℝ), 0 ≤ T → 0 ≤ D →
      (∀ v : ℕ, 0 < v → v ≤ H^3 → (v.divisors.card:ℝ) ≤ D) →
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      let I := P.indices s (σ 0) T
      let F := fun z => form (P.quadAt s σ z)
      let b := P.cutBend s (σ 0)
      let r := ((2*M+1:ℕ):ℝ)
      (∀ z ∈ I, b z ≤ H ∧ (H:ℤ)^2 ≤ (b z:ℤ)^2*(K:ℤ)^2 ∧
        0 ≤ (F z).a ∧ (F z).a ≤ H ∧ 0 < (F z).c ∧ (F z).c ≤ H ∧
        |(F z).b/2| ≤ (H:ℤ)) →
      (∑ c ∈ S.attach,
        letI : NeZero c.val := ⟨(hQ.trans_le (mem_Ico.mp (hS c.property)).1).ne'⟩
        P.largeMass s σ T u M c.val) ≤
        I.card * ((I.card:ℝ)*r^4*largeOrdinaryCost A B ε D Q u H M +
          ((P.I.card:ℝ)*L) * (C * ((H : ℝ)*r)^ε * (r^2 + H*r))*(32*(u:ℝ)^2*D)) := by
  obtain ⟨A,B,hA,hB,hcases⟩ := large_block_cases ε hε
  obtain ⟨C,hC,hb⟩ := WordShell.large_budget (ι := ι) (κ := κ) K ε hε
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro P s σ T Q u H M L hQ hu S hS D ht hd hτ hl I F b r hf
  let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
  let w (z : ι × κ) := P.right z.2 ++ P.left z.1
  let G (i j : ι × κ) := largeBlockPair Q u S hQ hS s σ (w i) (w j)
  have he (z) (hz : z ∈ I) : frame s (w z) σ 0 = (b z:ℤ) :=
    (P.cutBend_pos_cast s (σ 0) T ht hz).2.symm
  have hh (z) (hz : z ∈ I) (n) (hn : n ∈ J) :
      |(frameDual s σ (w z) u n : ℝ)| ≤ 9 * (H:ℝ) * (M:ℝ)^2 := by
    obtain ⟨_,_,ha,hah,hc,hch,hbh⟩ := hf z hz
    have hfreq (i : Fin 2) : |(n i:ℝ)| ≤ M := by
      have h' : |n i| ≤ (M:ℤ) := abs_le.mpr ⟨(mem_Icc.mp hn).1 i,(mem_Icc.mp hn).2 i⟩
      exact_mod_cast h'
    exact large_dual_value_le u (F z).a ((F z).b/2) (F z).c _ _ _ _
      (by exact_mod_cast (abs_of_nonneg ha).trans_le hah) (by exact_mod_cast hbh)
      (by exact_mod_cast (abs_of_pos hc).trans_le hch) (hfreq 0) (hfreq 1)
  have h := hb P s σ T u H M L hl ht (fun z hz => by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hf z hz
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩) G (largeOrdinaryCost A B ε D Q u H M)
      (32*(u:ℝ)^2*D) (by unfold largeOrdinaryCost; positivity) (by positivity)
  have hm : (∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J, G i j n m) ≤
      I.card * ((I.card:ℝ)*(J.card:ℝ)^2*largeOrdinaryCost A B ε D Q u H M +
      ((P.I.card:ℝ)*L) * (C * ((H:ℝ)*r)^ε * (r^2+H*r))*(32*(u:ℝ)^2*D)) := by
    apply h
    intro i hi j hj n hn m hm
    obtain ⟨h₁,h₂,h₃⟩ := hcases Q u H M hQ hu S hS s σ (w i) (w j) n m (b i) (b j) D hd
      (P.cutBend_pos_cast s (σ 0) T ht hi).1 (P.cutBend_pos_cast s (σ 0) T ht hj).1
      (hf i hi).1 (hf j hj).1 (he i hi) (he j hj) hτ (by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
        refine (abs_sub _ _).trans ?_
        linarith only [hh i hi n hn,hh j hj m hm])
    exact ⟨h₁,fun he' hd' => h₂ he' (sub_ne_zero.mpr hd'),
      fun he' hd' => h₃ he' (sub_eq_zero.mpr hd')⟩
  have hj : (J.card:ℝ)^2 = r^4 := by
    unfold J r
    rw [minor_frequency_box_card,Nat.cast_pow,← pow_mul]
  rw [hj] at hm
  unfold WordShell.largeMass
  simp only
  simp_rw [sum_comm (s := S.attach)]
  exact hm

end Kontorovich.ApollonianLocalGlobal
