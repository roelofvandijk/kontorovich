module
public import Kontorovich.ApollonianLocalGlobal.WordCollisions
public import Kontorovich.ApollonianLocalGlobal.WordDiscrepancy
public import Kontorovich.ApollonianLocalGlobal.MinorSmall
public import Kontorovich.ApollonianLocalGlobal.SmallArcMultiplier

/-! BK (3.5), (7.1). Reindex the word pairs without changing the weights,
the bend restriction or the multiplicity of each product. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle CircleMethod
open scoped Classical ArithmeticFunction.Moebius ContDiff
variable {ι κ : Type*}

def divisibleBox (D : BoxEnsemble) (u : ℕ) :=
  D.box.filter fun p => u ∣ 2*p.1 ∧ u ∣ p.2

def spatialSignal (D : BoxEnsemble) (v : Quad) (u : ℕ) (t : AddCircle (1:ℝ)) :=
  ∑ p ∈ divisibleBox D u, (D.spatial p : ℂ) * fourier (shifted v p.1 p.2) t

def truncatedSignal (s : Seed) (W : Window) : Signal :=
  (W.rows.map (rowSignal s W)).sum

theorem minorSignal_factor (s : Seed) (W : Window) (m : Signal) :
    minorSignal s W m = m * truncatedSignal s W := by
  unfold minorSignal truncatedSignal
  induction W.rows with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem spatial_mobius (D : BoxEnsemble) (v : Quad) (t : AddCircle (1:ℝ)) :
    (∑ p ∈ D.box, (D.spatial p:ℂ) *
      (∑ d ∈ (Nat.gcd (2*p.1) p.2).divisors.filter (· < D.U), (μ d : ℂ)) *
      fourier (shifted v p.1 p.2) t) =
    ∑ d ∈ Ico 1 D.U, (μ d:ℂ) * spatialSignal D v d t := by
  unfold spatialSignal divisibleBox
  simp_rw [sum_filter (s := D.box),mul_sum]
  rw [sum_comm (s := Ico 1 D.U)]
  refine sum_congr rfl fun p hp => ?_
  have hpos : 0 < p.2 := (mem_Icc.mp (mem_product.mp hp).2).1
  have he : (Nat.gcd (2*p.1) p.2).divisors.filter (· < D.U) =
      (Ico 1 D.U).filter fun d => d ∣ 2*p.1 ∧ d ∣ p.2 := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Ico,Nat.dvd_gcd_iff]
    have hn := (Nat.gcd_pos_of_pos_right (2*p.1) hpos).ne'
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,_⟩,hd⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hy hpos,hd⟩,hx,hy⟩
    · exact fun h => ⟨⟨h.2,hn⟩,h.1.2⟩
  rw [he,sum_mul,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

theorem WordShell.truncatedSignal_eq (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (t : AddCircle (1:ℝ)) :
    truncatedSignal s (P.box s σ T scale hs D).window t =
      (scale : ℂ) * ∑ z ∈ P.indices s (σ 0) T,
        ∑ u ∈ Ico 1 D.U, (μ u:ℂ) * spatialSignal D (P.quadAt s σ z) u t := by
  unfold truncatedSignal
  simp only [box, BoxEnsemble.window, rectangularRows, word_flat_sum, words, List.map_map,
    sum_map_toList, ContinuousMap.sum_apply]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← spatial_mobius,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply,rowSignal,ContinuousMap.smul_apply,smul_eq_mul,
    truncatedWeight,value,quadAt,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast]
  ring

/-- Integer parameters of a point with u dividing both 2x and y. -/
def minorParameter (u : ℕ) (p : ℕ × ℕ) : Fin 2 → ℤ :=
  ![(if 2 ∣ u then (2*p.1/u:ℕ) else (p.1/u:ℕ) : ℕ), (p.2/u:ℕ)]

def minorGrid (u : ℕ) (t : Fin 2 → ℤ) : ℤ × ℤ :=
  ((u:ℤ)*minorFirstScale u*t 0, (u:ℤ)*t 1)

theorem minor_grid_parameter (D : BoxEnsemble) (u : ℕ)
    (p : ℕ × ℕ) (hp : p ∈ divisibleBox D u) :
    minorGrid u (minorParameter u p) = (2*(p.1:ℤ), (p.2:ℤ)) := by
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hp
  simp only [minorGrid,minorParameter,Matrix.cons_val_zero,Matrix.cons_val_one,Prod.mk.injEq]
  refine ⟨?_,by exact_mod_cast Nat.mul_div_cancel' hy⟩
  unfold minorFirstScale
  split
  · rw [mul_one]
    exact_mod_cast Nat.mul_div_cancel' hx
  · rename_i hodd
    have hc : Nat.Coprime u 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    have hh := Nat.mul_div_cancel' (hc.dvd_of_dvd_mul_left hx)
    rw [mul_comm (u:ℤ), mul_assoc]
    exact_mod_cast congrArg (fun x : ℕ => 2*x) hh

private theorem minor_parameter_inj (D : BoxEnsemble) (u : ℕ) :
    Set.InjOn (minorParameter u) (divisibleBox D u : Set (ℕ × ℕ)) := by
  intro p hp z hz he
  have hh := congrArg (minorGrid u) he
  rw [minor_grid_parameter D u p hp,minor_grid_parameter D u z hz,Prod.mk.injEq] at hh
  exact Prod.ext (by omega) (by omega)

theorem spatialSignal_lattice (D : BoxEnsemble) (v : Quad) (u : ℕ) (X θ : ℝ)
    (χ : OscillatoryPlane → ℂ) (B : ℤ) (hb : (form v).b = 2*B)
    (hw : ∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
      (D.spatial p : ℂ))
    (hs : ∀ n ∉ (divisibleBox D u).image (minorParameter u),
      χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) :
    spatialSignal D v u (θ : AddCircle (1:ℝ)) =
      ∑' t : Fin 2 → ℤ, χ (X⁻¹ • ((u:ℝ) • integerCoordinates t)) *
        stdExp (θ * ((minorLatticeQuadratic (form v).a B (form v).c
          ((u:ℤ)*minorFirstScale u*t 0) ((u:ℤ)*t 1) - v 0 : ℤ) : ℝ)) := by
  rw [tsum_eq_sum (s := (divisibleBox D u).image (minorParameter u))
    (fun n hn => by rw [hs n hn,zero_mul]), sum_image (minor_parameter_inj D u)]
  unfold spatialSignal
  refine sum_congr rfl fun p hp => ?_
  have h := minor_grid_parameter D u p hp
  rw [minorGrid,Prod.mk.injEq] at h
  rw [hw p hp,h.1,h.2,shifted,TauCeti.BinaryQuadraticForm.eval_def,hb,minorLatticeQuadratic]
  rw [fourier_coe_apply,stdExp_def]
  congr 2
  push_cast
  ring

private theorem WordShell.truncatedSignal_bound (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (t : AddCircle (1:ℝ)) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ z ∈ P.indices s (σ 0) T, ∀ u ∈ Ico 1 D.U,
      ‖spatialSignal D (P.quadAt s σ z) u t‖ ≤ B*u) :
    ‖truncatedSignal s (P.box s σ T scale hs D).window t‖ ≤
      scale * (P.indices s (σ 0) T).card * D.U^2 * B := by
  rw [P.truncatedSignal_eq s σ T scale hs D t, norm_mul, Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs).trans ?_
  have hi (z) (hz : z ∈ P.indices s (σ 0) T) :
      ‖∑ u ∈ Ico 1 D.U, (μ u:ℂ) * spatialSignal D (P.quadAt s σ z) u t‖ ≤
        (D.U:ℝ)^2*B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B*D.U) ?_).trans ?_)
    · intro u hu
      rw [norm_mul]
      have hm : ‖(μ u:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u)
      exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans ((h z hz u hu).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ico.mp hu).2.le) hb))
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      have he : ((D.U-1:ℕ):ℝ) ≤ D.U := Nat.cast_le.mpr (Nat.sub_le _ _)
      exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ B * D.U)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hi) hs).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

/-- The two small-arc contributions with all word occurrences and the
Möbius truncation already summed. -/
private theorem WordShell.small_arc_energy (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (hw : D.width ≤ 1/2) (A : ℕ → ℕ → Set ℝ) (hA : ∀ q a, MeasurableSet (A q a))
    (K : ℝ) (hK : 0 ≤ K) (hT : 0 < T)
    (harc : ∀ q ∈ Ico 1 D.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, D.width + |t| ≤ 1 / ((q:ℝ)*D.Q))
    (hz : ∀ q ∈ Ico 1 D.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, t ≠ 0 → ∀ z ∈ P.indices s (σ 0) T, ∀ u ∈ Ico 1 D.U,
      ‖spatialSignal D (P.quadAt s σ z) u (arcCenter q a + (t : AddCircle (1:ℝ)))‖ ≤
        K * u / (Real.sqrt q * |t| * T)) :
    let W := (P.box s σ T scale hs D).window
    let m := minorMultiplier W (show W.width ≤ 1 from hw.trans (by norm_num))
    (∑ q ∈ Ico 1 D.Q, ∑ a ∈ (range q).filter (Nat.Coprime · q),
      ∫ t in A q a, ‖minorSignal s W m (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2) ≤
      D.Q * (2 * Real.pi * (scale * (P.indices s (σ 0) T).card * D.U^2 * K / T)^2 / D.width) := by
  intro W m
  rw [minorSignal_factor]
  simp only [ContinuousMap.mul_apply]
  refine Kontorovich.ApollonianLocalGlobal.small_arc_energy W hw A hA (truncatedSignal s W)
    (scale * (P.indices s (σ 0) T).card * D.U^2 * K / T) (by positivity) harc ?_
  intro q hq a ha t ht hn
  refine (P.truncatedSignal_bound s σ T scale hs D _ (K / (Real.sqrt q * |t| * T))
    (by positivity) ?_).trans_eq ?_
  · intro z hz' u hu
    exact (hz q hq a ha t ht hn z hz' u hu).trans_eq (by ring)
  · rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring

/-- Theorem 7.3 with explicit scale and cutoff hypotheses. The constant
depends only on the two parity cutoffs, their support radius and the
coefficient-height constant. -/
theorem WordShell.small_arc_bound (χ : Bool → OscillatoryPlane → ℂ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 R)
    (H : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (hw : D.width ≤ 1/2) (A : ℕ → ℕ → Set ℝ) (hA : ∀ q a, MeasurableSet (A q a))
    (X : ℝ) (hX : 0 < X) (hT : 0 < T)
    (hsmall : (D.U:ℝ) * (D.Q:ℝ)^2 ≤ X)
    (hβ : ∀ q ∈ Ico 1 D.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, |t| * T * X * q ≤ 1)
    (harc : ∀ q ∈ Ico 1 D.Q, ∀ a ∈ (range q).filter (Nat.Coprime · q),
      ∀ t ∈ A q a, D.width + |t| ≤ 1 / ((q:ℝ)*D.Q))
    (hsize : ∀ z ∈ P.indices s (σ 0) T,
      let v := P.quadAt s σ z
      |(v 0:ℝ)| ≤ H*T ∧
      4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ H*T)
    (hweight : ∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u,
      χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ))
    (hoff : ∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
      χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0),
    let W := (P.box s σ T scale hs D).window
    let m := minorMultiplier W (show W.width ≤ 1 from hw.trans (by norm_num))
    (∑ q ∈ Ico 1 D.Q, ∑ a ∈ (range q).filter (Nat.Coprime · q),
      ∫ t in A q a, ‖minorSignal s W m (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2) ≤
      D.Q * (2 * Real.pi * (scale * (P.indices s (σ 0) T).card * D.U^2 * K / T)^2 / D.width) := by
  choose L hL h using fun i => minor_small_arc_estimate (χ i) (hχ i) (hc i) R hR (hsupp i) H
  refine ⟨max (L false) (L true), (hL false).trans (le_max_left _ _),?_⟩
  intro P s σ T scale hs D hw A hA X hX hT hsmall hβ harc hsize hweight hoff
  apply P.small_arc_energy s σ T scale hs D hw A hA _ ((hL false).trans (le_max_left _ _)) hT harc
  intro q hq a ha t ht hn z hz u hu
  let : NeZero q := ⟨(show 0 < q from (mem_Ico.mp hq).1).ne'⟩
  have ha' := mem_range.mp (mem_filter.mp ha).1
  let r := ZMod.unitOfCoprime a (mem_filter.mp ha).2
  have hr : (r:ZMod q).val = a := ZMod.val_natCast_of_lt ha'
  let v := P.quadAt s σ z
  let w := P.right z.2 ++ P.left z.1
  let B := (form v).b / 2
  have hb : (form v).b = 2*B := by
    obtain ⟨b,hb,_⟩ := frame_form_primitive s w σ
    change (form v).b = 2*b at hb
    unfold B
    omega
  have hp := framePhase_data s w σ 1 0 0
  have ha0 : T/100 ≤ |(v 0:ℝ)| :=
    le_trans (show T/100 < (v 0:ℝ) from (mem_filter.mp hz).2).le (le_abs_self _)
  have he : (u:ℝ) * (q:ℝ)^2 ≤ X := by
    have hu' := (mem_Ico.mp hu).2.le
    have hq' := (mem_Ico.mp hq).2.le
    exact le_trans (by gcongr) hsmall
  let i := decide (2 ∣ u)
  have hc' := h i r X T u (form v).a B (form v).c (v 0) t hX hT (mem_Ico.mp hu).1 ha0 hn
    hp.2 hp.1 he (hβ q hq a ha t ht) (hsize z hz).1 (hsize z hz).2
  rw [hr] at hc'
  rw [arcCenter,← AddCircle.coe_add,spatialSignal_lattice D v u X _ (χ i) B hb
    (hweight u hu) (hoff u hu)]
  have hi : L i ≤ max (L false) (L true) := by cases i <;> simp
  exact hc'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)) (by positivity))

end Kontorovich.ApollonianLocalGlobal
