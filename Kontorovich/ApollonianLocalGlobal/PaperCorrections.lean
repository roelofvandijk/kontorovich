module

public import Kontorovich.ApollonianLocalGlobal.MinorDual
public import Kontorovich.ApollonianLocalGlobal.VarjuKernelWord

public import Kontorovich.ApollonianLocalGlobal.PrimeAction
public import Kontorovich.ApollonianLocalGlobal.PrimeConeCount
public import Kontorovich.ApollonianLocalGlobal.PrimePaired
public import Kontorovich.ApollonianLocalGlobal.SpinOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

/-! Local checks for the comparisons in math_deviations.md. Some witnesses
clarify a convention or an omitted case rather than refute a statement. -/
public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix
open scoped Matrix

/-- At modulus two, x²=x. The linear frequencies cancel the diagonal
terms and the mixed term vanishes. The general upper bound 2/q for
the squared norm is sharp here. -/
theorem complete_two_matched (A B C : ℤ) :
    complete 2 A B C 1 A C = 1 ∧
    ¬ ‖complete 2 A B C 1 A C‖ ^ 2 ≤ (1 : ℝ) / 2 := by
  have hz : ∀ a b c : ZMod 2, ∀ z : ZMod 2 × ZMod 2,
      quadPhase a b c 1 a c z = 0 := by decide +kernel
  have he : complete 2 A B C 1 A C = 1 := by
    unfold complete
    simp_rw [hz]
    norm_num [AddChar.map_zero_eq_one, Fintype.card_prod, ZMod.card]
  exact ⟨he, by rw [he]; norm_num⟩

/-- A primitive Descartes frame with form x² + 4y². Its odd-u pullback
has content four. The zero frequency has both possible preimages at q=2. -/
theorem minor_dilation_witness :
    ∃ s : Seed, s.bend = ![2,-1,3,2] ∧
      form s.bend = ⟨1,0,4⟩ ∧
      Int.gcd (Int.gcd 1 0 : ℤ) 4 = 1 ∧
      (let f := PhaseData.ofMinor 1 1 0 4 (0 : ZMod 2 × ZMod 2)
       Int.gcd (Int.gcd f.A f.B : ℤ) f.C = 4) ∧
      (minorPreimages 1 (0 : ZMod 2 × ZMod 2)).card = 2 := by
  let s : Seed := ⟨![2,-1,3,2], by decide, by decide, by
    intro d hd
    have h : (d : ℤ) ∣ -1 := hd 1
    have h' : (d : ℤ) ∣ 1 := by simpa using h
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h'))⟩
  refine ⟨s,rfl,?_,by decide,by decide,?_⟩
  · norm_num [s,form]
  · have he : minorPreimages 1 (0 : ZMod 2 × ZMod 2) =
        {(0,0),(1,0)} := by
      ext w
      simp only [minorPreimages,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton]
      revert w
      decide +kernel
    rw [he]
    simp

/-- Reduction modulo four of the unsigned subgroup has diagonal (1,1).
The signed generators on p. 54 also generate the central element −I. -/
theorem varju_unsigned_omits_center :
    (-1 : VarjuRealSL) ∉ Subgroup.closure ({varjuUpper 4, varjuLower 1} : Set VarjuRealSL) ∧
    (-1 : VarjuRealSL) ∈ varjuRealGenerated := by
  refine ⟨?_, (varjuRealGenerated_elementary 0).2.2⟩
  intro hn
  let red := sl2CongruenceReduction 4
  have h : ∃ t : ZMod 4, (red (-1)).val = !![1,0;t,1] := by
    generalize (-1 : VarjuRealSL) = g at hn ⊢
    induction hn using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact ⟨0, by unfold red; decide⟩
      · exact ⟨1, by unfold red; decide⟩
    | one => exact ⟨0, by unfold red; decide⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b, ?_⟩
      rw [map_mul, SpecialLinearGroup.coe_mul, ha, hb, Matrix.mul_fin_two]
      simp
    | inv x _ hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨-a, ?_⟩
      rw [map_inv, SpecialLinearGroup.SL2_inv_expl]
      simp [ha]
  obtain ⟨t,ht⟩ := h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) => M 0 0) ht
  exact (by unfold red; decide : (red (-1)).val 0 0 ≠ 1) h00

/-- The fifth dyadic display at m=n+8 has the imaginary entry in the
lower-left position. The separate trace check concerns a comparison
matrix with a lower-right entry, which does not appear in the paper. -/
theorem dyadic_fifth_identity (n : ℕ) :
    let R := BKGaussianResidue (2^(n+8))
    let i := varjuGaussianI (2^(n+8))
    let C := dyadicConjugator i
    let D := dyadicInverseConjugator i
    let X : Matrix (Fin 2) (Fin 2) R := !![-4,0;3,4]
    let Y : Matrix (Fin 2) (Fin 2) R := !![0,0;1,0]
    (2:R)^(n+5) • (X + C * Y * D) = (2:R)^(n+7) • !![0,0;i,0] ∧
      ((2:R)^(n+7) • (!![0,0;0,i] : Matrix (Fin 2) (Fin 2) R)).trace ≠ 0 := by
  intro R i C D X Y
  have hi : i ^ 2 = -1 := varjuGaussianI_sq _
  have hz : (2:R)^(n+8) = 0 := varju_kernel_pow_zero _
  have hu : (2:R)^(n+7) ≠ 0 := by
    let : CharP R (2^(n+8)) := varjuResidue_charP _
    have he : (2:R)^(n+7) = ((2^(n+7):ℕ) : R) := by simp
    rw [he, ne_eq, CharP.cast_eq_zero_iff R (2^(n+8))]
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  constructor
  · have h8 : (2:R)^(n+5) * 8 = 0 := by
      rw [show (8:R) = 2^3 by norm_num, ← pow_add]
      exact hz
    have h4 : (2:R)^(n+7) = (2:R)^(n+5)*4 := by
      rw [show (4:R) = 2^2 by norm_num, ← pow_add]
    have he : X + C * Y * D =
        (4:R) • (!![0,0;i,0] : Matrix (Fin 2) (Fin 2) R) +
        (8:R) • (!![-i,-2;-i,i] : Matrix (Fin 2) (Fin 2) R) := by
      dsimp only [X,Y,C,D,dyadicConjugator,dyadicInverseConjugator]
      rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [smul_eq_mul] <;> ring_nf; simp [hi]; ring
    rw [he,smul_add,smul_smul,smul_smul,h8,zero_smul,add_zero,h4]
  · simp only [Matrix.trace_smul,Matrix.trace_fin_two_of,zero_add,smul_eq_mul]
    intro h
    apply hu
    have he := congrArg (fun z : R => z * i) h
    simpa only [mul_assoc, ← sq, hi, mul_neg_one,zero_mul, neg_eq_zero] using he


/-- The nontrivial block of (2.6) acts by pullback. Test the order on T₁,T₂. -/
theorem spin_pullback_order :
    let ρ := fun g : Matrix (Fin 2) (Fin 2) ℤ =>
      !![g 0 0 ^ 2, 2*g 0 0*g 1 0, g 1 0 ^ 2;
         g 0 0*g 0 1, g 0 0*g 1 1 + g 0 1*g 1 0, g 1 0*g 1 1;
         g 0 1 ^ 2, 2*g 0 1*g 1 1, g 1 1 ^ 2]
    let x := !![1,2;0,1]
    let y := !![1,0;2,1]
    ρ (x*y) = ρ y * ρ x ∧ ρ (x*y) ≠ ρ x * ρ y := by decide +kernel

/-- Lemma 2.2, (A.1) and (A.2). The second printed generator has
the opposite central sign in (A.1). Conjugate first by A, then multiply
the upper and lower off-diagonal entries by −i and i respectively. -/
theorem lemma_2_2_generators :
    let i : GaussianInt := ⟨0, 1⟩
    let A : SpinHermitianMatrix := !![1, i; 0, 1]
    let B : SpinHermitianMatrix := !![1, -i; 0, 1]
    let G : Fin 3 → SpinHermitianMatrix :=
      ![!![1, 4*i; 0, 1], !![-2, i; i, 0], !![2+2*i, 4+3*i; -i, -2*i]]
    let changeBasis := fun g : SpinHermitianMatrix =>
      let h := B * g * A
      !![h 0 0, -i * h 0 1; i * h 1 0, h 1 1]
    A*B = 1 ∧ B*A = 1 ∧ ∀ j : Fin 3, (G j).det = 1 ∧
      changeBasis (G j) = if j = 1 then -bkAppendixMatrix j else bkAppendixMatrix j := by
  decide +kernel

/-- Lemma 2.3(3) with the naive residue-ring isometry group.
The diagonal (9,9,1,1) preserves F modulo 16, but no integral first
column reducing to (9,0,0,0) can have F-value one. -/
theorem dyadic_nonlift :
    (9 : ℤ) ≡ 1 [ZMOD 8] ∧ (9 : ℤ)^2 ≡ 1 [ZMOD 16] ∧
    (∀ x y z t : ℤ, descartes ![9*x,9*y,z,t] ≡ descartes ![x,y,z,t] [ZMOD 16]) ∧
    ∀ x y z t : ℤ, descartes ![9+16*x,16*y,16*z,16*t] ≠ 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x y z t
    rw [Int.modEq_iff_dvd]
    refine ⟨(x+y)*(z+t) - 5*(x-y)^2, ?_⟩
    simp [descartes,total]
    ring
  · intro x y z t h
    have e : descartes ![9+16*x,16*y,16*z,16*t] =
        81 + 32*(9*(x-y-z-t)+8*descartes ![x,y,z,t]) := by
      simp [descartes,total]
      ring
    omega

/-- Count the vector orbit in (5.14) by summing the fibres of the last coordinate, including the zero slice. -/
theorem vector_orbit_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) :
    (localOrbit s σ p).card = p^2 - 1 +
      (p-1) * (p*(p-1) + p * Fintype.card {b : ZMod p // b^2 = -1}) := by
  classical
  rw [localOrbit_eq_primitiveCone s σ hp]
  let S := primitiveCone (ZMod p)
  have he : S.card = ∑ t : ZMod p, (S.filter (fun v => v 3 = t)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    card_primitiveCone_coord_three_zero (by omega)]
  congr 1
  rw [Finset.sum_congr rfl (fun t ht =>
    card_primitiveCone_coord_three_ne_zero (by omega : p ≠ 2) (Finset.mem_erase.mp ht).1)]
  simp [Finset.card_erase_of_mem, ZMod.card]


/-- With the extra factor of 2 in (5.32) and (5.34), the printed support condition excludes a paired sum of 2/3.
The dual values for (1,2) and (4,2) are distinct over the integers. -/
theorem paired_support_three :
    descartes ![3,2,-1,2] = 0 ∧ form ![3,2,-1,2] = ⟨5,8,5⟩ ∧
    (3 : ℤ) ∣ 5*1-4*2 ∧ ¬ (3 : ℤ) ∣ 5*1-2*4*2 ∧
    (5*2^2-2*4*2*1+5*1^2 : ℤ) = 9 ∧ (5*2^2-2*4*2*4+5*4^2 : ℤ) = 36 ∧
    paired (q := 3) ⟨5,4,5,1,2⟩ ⟨5,4,5,4,2⟩ 1 0 = 2/3 := by
  refine ⟨by decide, by norm_num [form], by decide, by decide, by decide, by decide, ?_⟩
  let χ := ZMod.stdAddChar (N := 3)
  have he (r : (ZMod 3)ˣ) :
      complete 3 5 4 5 r 1 2 = (6 + 3 * χ r) / 9 := by
    let f := quadPhase (q := 3) 5 4 5 r 1 2
    have hc : ∀ a : (ZMod 3)ˣ,
        (Finset.univ.filter (fun z => quadPhase 5 4 5 a.val 1 2 z = 0)).card = 6 ∧
        ∀ z, quadPhase 5 4 5 a.val 1 2 z ≠ 0 → quadPhase 5 4 5 a.val 1 2 z = a.val := by
      decide +kernel
    change (∑ z, χ (f z)) / (3 : ℂ)^2 = _
    have hcard : (Finset.univ.filter (fun z => f z = 0)).card = 6 := (hc r).1
    have hsum : ∀ z, χ (f z) = χ r + if f z = 0 then 1 - χ r else 0 := by
      intro z
      split
      · rename_i h
        rw [h,AddChar.map_zero_eq_one]
        ring
      · rename_i h
        rw [show f z = r.val from (hc r).2 z h, add_zero]
    simp_rw [hsum]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, hcard]
    norm_num [Fintype.card_prod,ZMod.card]
    ring
  have hh (r : (ZMod 3)ˣ) : χ r + star (χ r) = -1 ∧ χ r * star (χ r) = 1 := by
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← χ.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one]
    refine ⟨?_,rfl⟩
    have hu : ∀ a : (ZMod 3)ˣ, (Finset.univ : Finset (ZMod 3)) = {0,a.val,-a.val} ∧
        a.val ≠ -a.val := by decide +kernel
    have hn : χ ≠ 0 := by
      intro h
      have e := DFunLike.congr_fun h (1 : ZMod 3)
      exact one_ne_zero (ZMod.injective_stdAddChar (show χ 1 = χ 0 by simpa using e))
    have hz := χ.sum_eq_ite
    rw [ite_eq_right hn, (hu r).1, Finset.sum_insert (by simp [Ne.symm r.ne_zero]),
      Finset.sum_insert (by simp [(hu r).2]), Finset.sum_singleton, AddChar.map_zero_eq_one] at hz
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  have h4 : (4 : ZMod 3) = 1 := by decide
  simp only [paired, PhaseData.sum, h4, mul_one, zero_mul, AddChar.map_zero_eq_one, he]
  trans ∑ _ : (ZMod 3)ˣ, (1:ℂ)/3
  · apply Finset.sum_congr rfl
    intro r _
    obtain ⟨h,k⟩ := hh r
    simp only [star_div₀, star_add, star_mul, star_ofNat]
    linear_combination 2/9 * h + 1/9 * k
  · rw [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient]
    norm_num [show Nat.totient 3 = 2 by decide]


/-- Under the full determinant-one isometry interpretation of (2.19),
−I is missing at 7. Two Hermitian probes suffice to rule out a lift. -/
theorem even_omits_neg_identity_seven (w : List (Fin 4)) (hw : Even w.length) :
    ¬ ∀ v : Quad, ∀ i, (7 : ℤ) ∣ orbit v w i + v i := by
  intro hn
  obtain ⟨g,_,hg⟩ := spin_lift_even w hw
  have aux (v : Quad) : ∃ E : SpinHermitianMatrix,
      g.val * spinForm v + spinForm v * (g⁻¹).valᴴ = (7 : GaussianInt) • E := by
    choose e he using hn v
    have H : spinAct g (spinForm v) + spinForm v = (7 : GaussianInt) • spinForm e := by
      rw [hg]
      have hv (i) : orbit v w i = 7 * e i - v i := by have := he i; omega
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext <;>
        simp [spinForm,hv] <;> ring
    refine ⟨spinForm e * (g⁻¹).valᴴ, ?_⟩
    have hi : (g⁻¹).val * g.val = 1 := by rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel]; rfl
    rw [← Matrix.smul_mul, ← H, Matrix.add_mul]
    unfold spinAct
    rw [Matrix.mul_assoc (g.val * spinForm v), ← Matrix.conjTranspose_mul,hi,
      Matrix.conjTranspose_one,Matrix.mul_one]
  obtain ⟨E,h⟩ := aux ![1,0,1,0]
  obtain ⟨D,k⟩ := aux ![-1,0,0,0]
  rw [show spinForm ![1,0,1,0] = !![0,0;0,1] by decide] at h
  rw [show spinForm ![-1,0,0,0] = !![0,1;1,0] by decide] at k
  have hb := congrArg (fun M : SpinHermitianMatrix => M 0 1) h
  have hd := congrArg (fun M : SpinHermitianMatrix => M 1 1) h
  have ha := congrArg (fun M : SpinHermitianMatrix => M 0 1) k
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at ha hb hd
  simp [SpecialLinearGroup.SL2_inv_expl,smul_eq_mul] at ha hb hd
  have ht := g.property
  rw [Matrix.det_fin_two, hb, show g.val 1 1 = _ from eq_sub_of_add_eq hd] at ht
  have hu := congrArg Zsqrtd.re ht
  have hv := congrArg Zsqrtd.re ha
  norm_num [Zsqrtd.re_mul] at hu hv
  have mod7 (x : ℤ) := (show ∀ z : ZMod 7, z*z ≠ -1 by decide) x
  apply mod7 (g.val 0 0).im
  have hr := congrArg (fun x : ℤ => (x : ZMod 7)) hv
  have hs := congrArg (fun x : ℤ => (x : ZMod 7)) hu
  norm_num [show (7 : ZMod 7) = 0 by decide] at hr hs
  have h0 : ((g.val 0 0).re : ZMod 7) = 0 := by
    grind only
  rw [h0] at hs
  grind only

/-- At conductor one the reduction of units has two lifts here, not three. -/
theorem unit_fibre_three :
    Fintype.card (ZMod 3)ˣ = 2 ∧ Fintype.card (ZMod 1)ˣ = 1 := by rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient]; decide

/-- The square completion after (5.42) and the root condition in (5.44) use the
determinant. The form [5,8,5] distinguishes the two congruences. -/
theorem determinant_normalization (A B C a u v : ℤ) (h : A*C-B^2 = a^2) :
    C*(A*u^2+2*B*u*v+C*v^2) = (C*v+B*u)^2 + a^2*u^2 ∧
    B^2 ≡ -a^2 [ZMOD A] ∧ ¬ (4 : ℤ)^2 ≡ -4*3^2 [ZMOD 5] := by
  refine ⟨?_,?_,by decide⟩
  · linear_combination u^2 * h
  · rw [Int.modEq_iff_dvd]
    exact ⟨-C, by linear_combination h⟩


/-- In (5.7)–(5.8), conjugating a fixed diagonal perturbation by
upper unipotents of step 4i gives unbounded entries, even along
multiples of an arbitrary positive period. -/
theorem smoothing_conjugation_unbounded (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (R : ℝ) :
    ∃ n : ℕ, d ∣ n ∧
      let c : Matrix (Fin 2) (Fin 2) ℂ := !![1, 4*n*Complex.I; 0, 1]
      let b : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(4*n*Complex.I); 0, 1]
      let u : Matrix (Fin 2) (Fin 2) ℂ := !![Real.exp (-t), 0; 0, Real.exp t]
      c*b = 1 ∧ R < ((c*u*b) 0 1).im := by
  have he : 0 < Real.exp t - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hp : 0 < 4 * (d : ℝ) * (Real.exp t - Real.exp (-t)) := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (R / (4 * (d : ℝ) * (Real.exp t - Real.exp (-t))))
  refine ⟨d*k, dvd_mul_right _ _, ?_⟩
  dsimp only
  constructor
  · rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [-Complex.ofReal_exp]
    linarith only [(div_lt_iff₀ hp).mp hk]

/-- At β = 1/4 and a′−a = 1 the two signs in (9.4) give distinct phases. -/
theorem minor_phase_sign_witness :
    CircleMethod.stdExp (1/4) ≠ CircleMethod.stdExp (-(1/4)) := by
  intro h
  have he := congrArg (fun z : ℂ => z * CircleMethod.stdExp (1/4)) h
  simp only [← CircleMethod.stdExp_add, neg_add_cancel, CircleMethod.stdExp_zero] at he
  rw [CircleMethod.stdExp_def] at he
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((↑((1:ℝ) / 4 + 1 / 4)) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [e, Complex.exp_pi_mul_I] at he
  norm_num at he

/-- The coset identity in (5.22), solved for the second factor and for
the subgroup element in an arbitrary group. -/
theorem smoothing_coset_order {G : Type*} [Group G] (a b c h : G) :
    (a*b = c*h ↔ b = a⁻¹*c*h) ∧ (a*b = c*h → c⁻¹*a*b = h) := by
  simp only [mul_assoc]
  constructor
  · exact (eq_inv_mul_iff_mul_eq).symm
  · intro e
    rw [e, inv_mul_cancel_left]

/-- At frequency one the transform in (3.17) vanishes. -/
theorem tent_transform_zero : (Real.sin Real.pi / Real.pi)^2 = 0 := by simp

/-- The fifth correction at m = 8. The congruence h ≡ I modulo four
alone does not remove the mixed term in the determinant. The second
conjunct checks the arithmetic of the primitive-column count. -/
theorem dyadic_induction_checks :
    (let h : Matrix (Fin 2) (Fin 2) ℤ := !![1,4;0,1]
     let X := (32 : ℤ) • (!![-4,0;3,4] : Matrix (Fin 2) (Fin 2) ℤ)
     h.det = 1 ∧ X.trace = 0 ∧ (h+X).det ≡ 129 [ZMOD 256] ∧
       ¬ (h+X).det ≡ 1 [ZMOD 256]) ∧
    ((16384^2-8192^2)*16384 : ℕ) = 48*64^6 ∧ (48*64^6 : ℕ) ≠ 46*64^6 := by decide +kernel

end Kontorovich.ApollonianLocalGlobal
