module

public import Kontorovich.ApollonianLocalGlobal.SelbergEnvelope
import Mathlib.Tactic

/-! Discrete Bruhat reindexing for the Selberg Poincaré pairing.
The left quotient remembers the signed bottom row. Right translation by
T^(Nk) preserves the first coordinate and changes the second by Nkc.
Taking the positive modulus leaves both signs in the Kloosterman sum. -/

public section
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open UpperHalfPlane
open scoped MatrixGroups

abbrev SelbergModulus (N : ℕ) := {c : ℕ // 1 ≤ c ∧ N ∣ c}

abbrev SelbergResidue (N : ℕ) (c : SelbergModulus N) (e : Bool) :=
  {d : (ZMod (N * c.1))ˣ //
    ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (d : ZMod (N * c.1)) =
      ((if e then (1 : ℤ) else -1) : ZMod N)}

abbrev SelbergBruhatIndex (N : ℕ) :=
  Option (Σ c : SelbergModulus N, Σ e : Bool, SelbergResidue N c e × ℤ)

variable {N : ℕ} [NeZero N]

private def bruhatSigned (e : Bool) (x : ℤ) : ℤ := if e then x else -x

private def bruhatEntry (c : SelbergModulus N) {e : Bool}
    (d : SelbergResidue N c e) (k : ℤ) : ℤ :=
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
  ((d.1 : ZMod (N * c.1)).val : ℤ) + ((N * c.1 : ℕ) : ℤ) * k

private def bruhatRow : SelbergBruhatIndex N → ℤ × ℤ
  | none => (0, 1)
  | some ⟨c, e, d, k⟩ => (bruhatSigned e c.1, bruhatSigned e (bruhatEntry c d k))

private theorem bruhatEntry_injective (c : SelbergModulus N) (e : Bool)
    (d d' : SelbergResidue N c e) (k k' : ℤ)
    (h : bruhatEntry c d k = bruhatEntry c d' k') :
    d = d' ∧ k = k' := by
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
  have he (u : SelbergResidue N c e) (j : ℤ) :
      ((bruhatEntry c u j : ℤ) : ZMod (N * c.1)) = (u.1 : ZMod (N * c.1)) := by
    simp only [bruhatEntry, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]
  have hdd : d = d' := by
    apply Subtype.ext
    apply Units.ext
    rw [← he d k, ← he d' k', h]
  subst d'
  refine ⟨rfl, ?_⟩
  simp only [bruhatEntry] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne (N * c.1))) (add_left_cancel h)

private theorem bruhatRow_injective : Function.Injective (bruhatRow (N := N)) := by
  rintro (_|⟨c,e,d,k⟩) (_|⟨c',e',d',k'⟩) h
  · rfl
  · have hc := c'.2.1
    cases e' <;> simp [bruhatRow, bruhatSigned] at h <;> omega
  · have hc := c.2.1
    cases e <;> simp [bruhatRow, bruhatSigned] at h <;> omega
  · have hrow := congrArg Prod.fst h
    change bruhatSigned e c.1 = bruhatSigned e' c'.1 at hrow
    have hc := c.2.1
    have hc' := c'.2.1
    have hcc : c = c' := by
      apply Subtype.ext
      cases e <;> cases e' <;> simp [bruhatSigned] at hrow <;> omega
    subst c'
    have hee : e = e' := by
      cases e <;> cases e' <;> simp [bruhatSigned] at hrow ⊢ <;> omega
    subst e'
    have hdk : bruhatEntry c d k = bruhatEntry c d' k' := by
      cases e <;> simpa [bruhatRow, bruhatSigned] using h
    obtain ⟨rfl,rfl⟩ := bruhatEntry_injective c e d d' k k' hdk
    rfl

private theorem bruhatEntry_exists (c : SelbergModulus N) (e : Bool) {D : ℤ}
    (hcop : IsCoprime (c.1 : ℤ) D)
    (hD : (D : ZMod N) = ((if e then (1 : ℤ) else -1) : ZMod N)) :
    ∃ (d : SelbergResidue N c e) (k : ℤ), bruhatEntry c d k = D := by
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (by have := c.2.1; omega)⟩
  have hND : IsCoprime (N : ℤ) D := by
    obtain ⟨t, ht⟩ := c.2.2
    have htc : (c.1 : ℤ) = N * (t : ℤ) := by exact_mod_cast ht
    obtain ⟨x,y,hxy⟩ := hcop
    refine ⟨x*t, y, ?_⟩
    rw [htc] at hxy
    linear_combination hxy
  have hcop' : IsCoprime ((N * c.1 : ℕ) : ℤ) D := by
    rw [Nat.cast_mul]
    exact hND.mul_left hcop
  obtain ⟨x,y,hxy⟩ := hcop'
  have hy : (y : ZMod (N * c.1)) * (D : ZMod (N * c.1)) = 1 := by
    have he := congrArg (fun z : ℤ => (z : ZMod (N * c.1))) hxy
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      zero_add, Int.cast_one] using he
  let u : (ZMod (N * c.1))ˣ := ⟨D,y,by (conv_lhs => rw [mul_comm]); exact hy,hy⟩
  let d : SelbergResidue N c e := ⟨u, by
    change ZMod.castHom (dvd_mul_right N c.1) (ZMod N) (D : ZMod (N * c.1)) = _
    rw [map_intCast,hD]⟩
  let v : ℤ := ((d.1 : ZMod (N * c.1)).val : ℤ)
  have he : (v : ZMod (N * c.1)) = (D : ZMod (N * c.1)) := by
    rw [show v = ((d.1 : ZMod (N * c.1)).val : ℤ) from rfl, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact ⟨d,k,show v + ((N * c.1 : ℕ) : ℤ) * k = D by omega⟩

private theorem bruhatRow_diagonal (h4 : 4 ∣ N) {D : ℤ} (hc : IsCoprime (0 : ℤ) D)
    (hD : (D : ZMod N) = 1) : D = 1 := by
  obtain ⟨x,y,hxy⟩ := hc
  have hdvd : D ∣ (1 : ℤ) := ⟨y,by simpa [mul_comm] using hxy.symm⟩
  have hsmall := Int.natAbs_le_of_dvd_ne_zero hdvd one_ne_zero
  have he : (((1 : ℤ) : ZMod N)) = (D : ZMod N) := by simpa using hD.symm
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hlarge := Nat.le_of_dvd (NeZero.pos N) h4
  by_contra hne
  have hsize := Int.natAbs_le_of_dvd_ne_zero hdiv (by omega)
  omega

private theorem bruhatRow_exists (h4 : 4 ∣ N) {C D : ℤ} (hn : (N : ℤ) ∣ C)
    (hc : IsCoprime C D) (hD : (D : ZMod N) = 1) :
    ∃ i : SelbergBruhatIndex N, bruhatRow i = (C,D) := by
  by_cases hz : C = 0
  · subst C
    exact ⟨none,by rw [bruhatRow_diagonal h4 hc hD]; rfl⟩
  let c : SelbergModulus N := ⟨C.natAbs, Int.natAbs_pos.mpr hz, Int.natCast_dvd.mp hn⟩
  rcases lt_or_gt_of_ne hz with hneg|hpos
  · have he : (c.1 : ℤ) = -C := by change (C.natAbs : ℤ) = -C; omega
    have hcop : IsCoprime (c.1 : ℤ) (-D) := by rw [he]; exact hc.neg_left.neg_right
    obtain ⟨d,k,hk⟩ := bruhatEntry_exists c false hcop (by simp [hD])
    exact ⟨some ⟨c,false,d,k⟩,by simp [bruhatRow,bruhatSigned,hk,he]⟩
  · have he : (c.1 : ℤ) = C := by change (C.natAbs : ℤ) = C; omega
    have hcop : IsCoprime (c.1 : ℤ) D := by rw [he]; exact hc
    obtain ⟨d,k,hk⟩ := bruhatEntry_exists c true hcop (by simp [hD])
    exact ⟨some ⟨c,true,d,k⟩,by simp [bruhatRow,bruhatSigned,hk,he]⟩

private def bruhatMatrix : SelbergBruhatIndex N → SL(2, ℤ)
  | none => 1
  | some ⟨c, e, d, k⟩ =>
      liftGammaNCoset N (offDiagCosetRep N c e d) * ModularGroup.T ^ ((N : ℤ) * k)

private theorem bruhatMatrix_mem (i : SelbergBruhatIndex N) :
    bruhatMatrix i ∈ CongruenceSubgroup.Gamma N := by
  rcases i with _|⟨c,e,d,k⟩
  · exact (CongruenceSubgroup.Gamma N).one_mem
  · apply (CongruenceSubgroup.Gamma N).mul_mem (liftGammaNCoset_mem_gamma N _)
    apply gammaInfPlus_le_gamma N
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,by rw [← zpow_mul]⟩

private theorem bruhatMatrix_row (i : SelbergBruhatIndex N) :
    (bruhatMatrix i 1 0, bruhatMatrix i 1 1) = bruhatRow i := by
  rcases i with _|⟨c,e,d,k⟩
  · simp [bruhatMatrix,bruhatRow]
  · have hb := liftGammaNCoset_bottom N (offDiagCosetRep N c e d)
    simp only [bruhatMatrix,Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow,
      Matrix.mul_apply,Fin.sum_univ_two,hb.1,hb.2]
    cases e <;> simp [bruhatRow,bruhatEntry,bruhatSigned,offDiagCosetRep] <;> ring

private def bruhatCoset (i : SelbergBruhatIndex N) : Quotient (gammaInfSetoid N) :=
  Quotient.mk _ ⟨bruhatMatrix i, bruhatMatrix_mem i⟩

private theorem bruhatCoset_bijective (h4 : 4 ∣ N) :
    Function.Bijective (bruhatCoset (N := N)) := by
  constructor
  · intro i j h
    have hr : ∃ k : ℤ, bruhatMatrix i = ModularGroup.T ^ ((N : ℤ) * k) * bruhatMatrix j :=
      Quotient.exact h
    have he := (exists_T_pow_mul_iff_bottom_eq N (bruhatMatrix_mem i) (bruhatMatrix_mem j)).mp hr
    apply bruhatRow_injective
    rw [← bruhatMatrix_row, ← bruhatMatrix_row, he.1, he.2]
  · intro q
    induction q using Quotient.inductionOn with
    | h γ =>
      obtain ⟨hn,hc,hD⟩ := gamma_bottom_mem N γ.property
      obtain ⟨i,hi⟩ := bruhatRow_exists h4 hn hc hD
      refine ⟨i,Quotient.sound ?_⟩
      exact (exists_T_pow_mul_iff_bottom_eq N (bruhatMatrix_mem i) γ.property).mpr
        (Prod.mk.inj ((bruhatMatrix_row i).trans hi))

/-- Decomposition of the left quotient. The diagonal contributes once
because the negative central element does not lie in Γ(N) when 4 ∣ N. -/
def selbergBruhatEquiv (N : ℕ) [NeZero N] (h4 : 4 ∣ N) :
    SelbergBruhatIndex N ≃ Quotient (gammaInfSetoid N) :=
  Equiv.ofBijective bruhatCoset (bruhatCoset_bijective h4)

theorem selbergBruhat_none (h4 : 4 ∣ N) (m : ℕ) (w : ℂ) (z : ℍ) :
    poincareCosetTerm N m w z (selbergBruhatEquiv N h4 none) =
      selbergPoincareSeed N m w z := by
  change selbergPoincareSeed N m w ((1 : SL(2,ℤ)) • z) = _
  rw [one_smul]

theorem selbergBruhat_some (h4 : 4 ∣ N) (m : ℕ) (w : ℂ) (z : ℍ)
    (c : SelbergModulus N) (e : Bool) (d : SelbergResidue N c e) (k : ℤ) :
    poincareCosetTerm N m w z (selbergBruhatEquiv N h4 (some ⟨c,e,d,k⟩)) =
      selbergPoincareSeed N m w
        (liftGammaNCoset N (offDiagCosetRep N c e d) • (ModularGroup.T ^ ((N : ℤ) * k) • z)) := by
  rw [← mul_smul]
  rfl



open Complex Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology Classical

private instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume where
  measure_preimage_smul g _ hs := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact SMulInvariantMeasure.measure_preimage_smul gR hs

private instance (H : Subgroup SL(2, ℤ)) : SMulInvariantMeasure H ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (g : SL(2, ℤ)) hs

private instance (H : Subgroup SL(2, ℤ)) : MeasurableConstSMul H ℍ where
  measurable_const_smul g := (continuous_const_smul (g : SL(2, ℤ))).measurable

private def bruhatPeriod (N : ℕ) (k : ℤ) : gammaInfPlus N :=
  ⟨(ModularGroup.T ^ (N : ℤ)) ^ k, Subgroup.zpow_mem_zpowers _ k⟩

private theorem bruhatPeriod_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (bruhatPeriod N) := by
  constructor
  · intro j k h
    have hh := congrArg (fun γ : gammaInfPlus N => (γ.val : SL(2,ℤ)) 0 1) h
    simp only [bruhatPeriod, ← zpow_mul, ModularGroup.coe_T_zpow, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hh
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) hh
  · intro g
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    exact ⟨k, Subtype.ext hk⟩

private theorem bruhat_sum_option {α : Type*} (F : Option α → ℂ) (h : Summable F) :
    (∑' i, F i) = F none + ∑' i : α, F (some i) := by
  rw [h.tsum_eq_add_tsum_ite none]
  congr 1
  let G (i : Option α) := if i = none then (0 : ℂ) else F i
  have hsub : Function.support G ⊆ Set.range (some : α → Option α) := by
    rintro (_|i) hi
    · exact (hi (by simp [G])).elim
    · exact ⟨i,rfl⟩
  have hinj : Function.Injective (some : α → Option α) := fun _ _ h => Option.some.inj h
  change (∑' i, G i) = _
  rw [← hinj.tsum_eq hsub]
  simp [G]

omit [NeZero N] in
private theorem bruhat_sum_index (F : SelbergBruhatIndex N → ℂ) (h : Summable F) :
    (∑' i, F i) = F none + ∑' c : SelbergModulus N,
      ∑ e : Bool, ∑' d : SelbergResidue N c e, ∑' k : ℤ, F (some ⟨c,e,d,k⟩) := by
  rw [bruhat_sum_option F h]
  have hs := h.comp_injective (show Function.Injective (@some (Σ c : SelbergModulus N,
    Σ e : Bool, SelbergResidue N c e × ℤ)) from fun _ _ h => Option.some.inj h)
  congr 1
  refine hs.tsum_sigma.trans (tsum_congr fun c => ?_)
  rw [(hs.sigma_factor c).tsum_sigma, tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  exact ((hs.sigma_factor c).sigma_factor e).tsum_prod

private theorem bruhat_sum_translates (F : ℍ → ℂ) (hf : Measurable F)
    (hi : ∀ k : ℤ, IntegrableOn (fun z => F (bruhatPeriod N k • z)) (stripSet N) volume)
    (hs : Summable (fun k : ℤ => ∫ z in stripSet N, ‖F (bruhatPeriod N k • z)‖ ∂volume)) :
    Integrable F volume ∧
      (∑' k : ℤ, ∫ z in stripSet N, F (bruhatPeriod N k • z) ∂volume) =
        ∫ z, F z ∂volume := by
  let e : ℤ ≃ gammaInfPlus N := Equiv.ofBijective _ (bruhatPeriod_bijective N)
  let _ : Countable (gammaInfPlus N) := Countable.of_equiv ℤ e
  have hfdom := isFundamentalDomain_stripSet N
  have hfull : Integrable F volume := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    change (∫⁻ z : ℍ, ‖F z‖ₑ ∂volume) < ⊤
    rw [hfdom.lintegral_eq_tsum'', ← e.tsum_eq]
    have he (k : ℤ) : (∫⁻ z in stripSet N, ‖F (e k • z)‖ₑ ∂volume) =
        ENNReal.ofReal (∫ z in stripSet N, ‖F (bruhatPeriod N k • z)‖ ∂volume) :=
      (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hi k)).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfull,?_⟩
  rw [hfdom.integral_eq_tsum'' F hfull, ← e.tsum_eq]
  rfl

private theorem bruhat_plane (F : ℍ → ℂ) (hF : Integrable F volume) :
    (∫ z, F z ∂volume) =
      ∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
        (if hy : 0 < y then F ⟨⟨x, y⟩, hy⟩ / (y : ℂ) ^ 2 else 0) := by
  suffices hh : (∫ z in (univ : Set ℍ), F z ∂volume) =
      ∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
        (if hy : 0 < y then F ⟨⟨x, y⟩, hy⟩ / (y : ℂ) ^ 2 else 0) by simpa using hh
  have hFi : IntegrableOn F (univ : Set ℍ) volume := hF.integrableOn
  rw [integral_uhp_eq_realProd (univ : Set ℍ) MeasurableSet.univ]
  have him : ofUHP '' (univ : Set ℍ) = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨z, _, h⟩; cases h; exact ⟨Set.mem_univ _, z.im_pos⟩
    · rintro ⟨_, hy⟩; exact ⟨⟨⟨x, y⟩, hy⟩, Set.mem_univ _, rfl⟩
  rw [him]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (p.2 ^ 2)⁻¹ • (if hp : 0 < p.2 then F ⟨⟨p.1, p.2⟩, hp⟩ else 0))
      ((volume.restrict (univ : Set ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← him]
    have h1 : (volume : Measure ℍ).restrict (univ : Set ℍ) =
        ((volume.comap UpperHalfPlane.coe).restrict (univ : Set ℍ)).withDensity
          fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
      rw [UpperHalfPlane.volume_def, restrict_withDensity MeasurableSet.univ]
    have hF' : Integrable F (((volume.comap UpperHalfPlane.coe).restrict (univ : Set ℍ)).withDensity
        fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2)) := by
      rw [← h1]; exact hFi
    have hdens_meas : Measurable (fun z : ℍ => (↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) : ENNReal)) := by
      have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
        (ENNReal.continuous_ofReal.comp
          ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
      convert hmeas using 1; ext z
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
    have h2 := (integrable_withDensity_iff_integrable_smul₀' hdens_meas.aemeasurable
      (Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top)).mp hF'
    have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    have h3 : IntegrableOn (fun z : ℂ => if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • F ⟨z, hz⟩ else 0)
        (UpperHalfPlane.coe '' (univ : Set ℍ)) volume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
        ← (hmp.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe (univ : Set ℍ)).integrable_comp_emb
          UpperHalfPlane.measurableEmbedding_coe]
      exact h2.congr (Filter.Eventually.of_forall fun z => by simp [z.im_pos, one_div])
    have heq : ofUHP '' (univ : Set ℍ) = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' (univ : Set ℍ)) := by
      ext p; simp [ofUHP, Set.image_eq_range]
    change Integrable _ (volume.restrict (ofUHP '' (univ : Set ℍ)))
    rw [heq, ← (Complex.volume_preserving_equiv_real_prod.restrict_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding _).integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    exact h3.congr (Filter.Eventually.of_forall fun z => by simp)
  rw [show (volume : Measure (ℝ × ℝ)).restrict ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict (univ : Set ℝ)).prod (volume.restrict (Ioi (0 : ℝ))) from
    (Measure.prod_restrict _ _).symm, integral_prod_symm _ hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hy' : 0 < y := hy
  simp only [hy', dite_true, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl

private def bruhatKernel (N m : ℕ) (w : ℂ) (γ : SL(2,ℤ)) (y x : ℝ) : ℂ :=
  ((y / ((γ 1 0 : ℝ) ^ 2 * y ^ 2 + ((γ 1 0 : ℝ) * x + (γ 1 1 : ℝ)) ^ 2) : ℝ) : ℂ) ^ w *
    Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) *
      (((γ 0 0 : ℂ) * (x + y * Complex.I) + γ 0 1) /
        ((γ 1 0 : ℂ) * (x + y * Complex.I) + γ 1 1))) *
  ((y : ℂ) ^ (w + 1) *
    Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x - y * Complex.I))) /
  ((y : ℂ) ^ 2)

private theorem bruhat_plane_kernel (N m : ℕ) (w : ℂ) (γ : SL(2,ℤ)) (x y : ℝ) (hy : 0 < y) :
    let z : ℍ := ⟨⟨x,y⟩,hy⟩
    star (selbergPoincareSeed N m (star w + 1) z) *
      selbergPoincareSeed N m w (γ • z) / (y : ℂ) ^ 2 =
        bruhatKernel N m w γ y x := by
  intro z
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hz : (z : ℂ) = (x : ℂ) + y * Complex.I := (Complex.re_add_im (⟨x,y⟩ : ℂ)).symm
  have him : (γ • z).im = y / ((γ 1 0 : ℝ) ^ 2 * y ^ 2 + ((γ 1 0 : ℝ) * x + (γ 1 1 : ℝ)) ^ 2) := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (g := (γ : Matrix.GeneralLinearGroup (Fin 2) ℝ)) z
    have h2 : (γ • z).im = y / Complex.normSq ((γ 1 0 : ℂ) * (z : ℂ) + γ 1 1) := by
      simpa [UpperHalfPlane.denom, z] using h1
    rw [h2]
    congr 1
    simp [Complex.normSq_apply,z]
    ring
  have hstar_pow : star ((y : ℂ) ^ (star w + 1)) = (y : ℂ) ^ (w + 1) := by
    rw [RCLike.star_def, Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hy.le, Complex.conj_ofReal,
      map_add, map_one, ← RCLike.star_def, star_star]
  have hstar_exp : star (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / N) * ((x : ℂ) + y * Complex.I))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℂ) / N) * ((x : ℂ) - y * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_add, map_div₀, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    congr 1; ring
  unfold selbergPoincareSeed bruhatKernel
  rw [him, show z.im = y from rfl, UpperHalfPlane.coe_specialLinearGroup_apply, hz,
    star_mul', hstar_pow, hstar_exp, mul_comm (a := (y : ℂ) ^ (w+1) * _)]
  simp

private theorem bruhat_block {m : ℕ} (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) (c : SelbergModulus N) (e : Bool)
    (d : SelbergResidue N c e) :
    (∑' k : ℤ, ∫ z in stripSet N, star (selbergPoincareSeed N m (star w + 1) z) *
        poincareCosetTerm N m w z (selbergBruhatEquiv N h4 (some ⟨c,e,d,k⟩)) ∂volume) =
      ∫ y in Ioi (0 : ℝ), ∫ x : ℝ,
        bruhatKernel N m w (liftGammaNCoset N (offDiagCosetRep N c e d)) y x := by
  let γ := liftGammaNCoset N (offDiagCosetRep N c e d)
  let F (z : ℍ) := star (selbergPoincareSeed N m (star w + 1) z) * selbergPoincareSeed N m w (γ • z)
  let Q (k : ℤ) := selbergBruhatEquiv N h4 (some ⟨c,e,d,k⟩)
  have he (k : ℤ) (z : ℍ) :
      star (selbergPoincareSeed N m (star w+1) z) * poincareCosetTerm N m w z (Q k) =
        F (bruhatPeriod N k • z) := by
    unfold F Q
    change _ = star (selbergPoincareSeed N m (star w+1) ((bruhatPeriod N k : SL(2,ℤ)) • z)) *
      selbergPoincareSeed N m w (γ • ((bruhatPeriod N k : SL(2,ℤ)) • z))
    rw [selbergPoincareSeed_periodic,selbergBruhat_some]
    simp only [bruhatPeriod, ← zpow_mul, γ]
  have hi (k : ℤ) : IntegrableOn (fun z => F (bruhatPeriod N k • z)) (stripSet N) volume := by
    simpa only [he] using selbergPoincare_pair_coset_integrable h4 hm hw (Q k)
  have hinj : Function.Injective Q := by
    intro i j h
    have hh := (selbergBruhatEquiv N h4).injective h
    simpa using hh
  have hs : Summable (fun k : ℤ => ∫ z in stripSet N, ‖F (bruhatPeriod N k • z)‖ ∂volume) := by
    simpa only [Function.comp_def, he] using (selbergPoincare_pair_summable_norm h4 hm hw).comp_injective hinj
  have hf : Measurable F :=
    (continuous_star.measurable.comp (selbergPoincareSeed_measurable N m _)).mul
      ((selbergPoincareSeed_measurable N m w).comp (continuous_const_smul γ).measurable)
  obtain ⟨hiF,hfull⟩ := bruhat_sum_translates F hf hi hs
  change (∑' k : ℤ, ∫ z in stripSet N, star (selbergPoincareSeed N m (star w+1) z) *
    poincareCosetTerm N m w z (Q k) ∂volume) = _
  simp_rw [he]
  rw [hfull, bruhat_plane F hiF]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [dite_eq_left (show 0 < y from hy)]
  exact bruhat_plane_kernel N m w γ x y hy

/-- The absolutely convergent pairing of the shifted and unshifted Poincaré
series is the identity term plus the signed Kloosterman series. -/
theorem selbergPoincare_pair_eq {m : ℕ} (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) *
      poincareSeries N m w z ∂volume) = selbergPoincareZeta N m w := by
  let E := selbergBruhatEquiv N h4
  let F (i : SelbergBruhatIndex N) := ∫ z in stripSet N, star (selbergPoincareSeed N m (star w + 1) z) *
    poincareCosetTerm N m w z (E i) ∂volume
  have hsum : HasSum F (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) *
      poincareSeries N m w z ∂volume) :=
    E.hasSum_iff.mpr (selbergPoincare_pair_unfold h4 hm hw)
  have hd : F none = selbergPoincareDiag N m w := by
    unfold F E
    simp_rw [selbergBruhat_none]
    exact selbergPoincare_pair_diagonal h4 hm hw
  rw [← hsum.tsum_eq, bruhat_sum_index F hsum.summable, hd, selbergPoincareZeta, kloostermanSeries]
  congr 1
  refine tsum_congr fun c => ?_
  let _ : NeZero c.1 := ⟨by have := c.2.1; omega⟩
  let _ : NeZero (N * c.1) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne c.1)⟩
  refine Eq.trans ?_ (sum_offDiag_coset_eq_kloostermanTerm N m hm c (w := w) (by linarith))
  apply Finset.sum_congr rfl
  intro e _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro d _
  exact bruhat_block h4 hm hw c e d

end Kontorovich.ApollonianLocalGlobal
