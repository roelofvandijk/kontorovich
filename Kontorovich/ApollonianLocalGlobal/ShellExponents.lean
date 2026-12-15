module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK §§6–9. Powers relative to T, so X has power 99/2 and M has
power 101/2. These inequalities concern exponents only. The estimates
providing the constants and the passage to rounded cutoffs are separate. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem shell_exponent_choices (a q : ℝ) (ha : 0 < a) (ha' : a ≤ 1/12)
    (hq : 0 < q) (_hq' : q ≤ 1/100) :
    let h := q*a/10
    let u := q*a^2/100
    let r := u/10
    0 < r ∧ 100*r ≤ h ∧ h ≤ q/100 ∧ a*h = 100*r ∧ a*q = 10*h := by
  dsimp only
  have hh : 0 < q*a := by positivity
  have hi := mul_le_mul_of_nonneg_left ha' hh.le
  refine ⟨by positivity, ?_, ?_, by ring, by ring⟩
  · nlinarith
  · linarith [mul_le_mul_of_nonneg_left ha' hq.le]

private theorem shell_medium_exponents (a q h r t : ℝ) (hr : 0 < r)
    (hu : 100*r ≤ h) (hh : h ≤ q/100) (hah : a*h = 100*r)
    (haq : a*q = 10*h) (ht : q ≤ t) :
    let u := 10*r
    let ε := r/1000
    let common := 3*r + 6*u + (99/2)*ε
    common + ε - a*q < -2*r ∧ common + 2*ε - a*h < -2*r ∧
    common + ε + 2*h - t/4 < -2*r := by
  dsimp only
  constructor
  · linarith
  constructor <;> linarith

private theorem shell_small_major_exponents (q r gap : ℝ) (hr : 0 < r)
    (hu : 10000*r ≤ q) (hq : q ≤ 1/100) (hg : 120*q ≤ gap) :
    let u := 10*r
    let k := 2*q
    4*r < u ∧ 4*r < q ∧ u+2*q < 99/2 ∧ k+2*q < 100 ∧
    3*r + q + 4*u - k < -2*r ∧
    3*r/2 + 6*q + k + (10*k-gap)/11 + r < 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem shell_large_exponents (q r t δ f : ℝ) (hr : 0 < r)
    (hu : 10000*r ≤ q) (hq : q ≤ 1/100) (hf : 1 + δ*f + q ≤ δ)
    (ht : 99/2-r/1000 ≤ t) (ht' : t ≤ 101/2) :
    let u := 10*r
    let ε := r/1000
    let b := u + ε + max 0 (t-99/2)
    let common := 3*r + 99/2 - t
    common + 2*u + 4*b + (101/2+1)*ε + 2 - t/4 < -2*r ∧
    common + 8*u + 5*b + ε + 1/2 - t/8 < -2*r ∧
    common + δ*f - δ + 4*ε + 2*b < -2*r ∧
    common + δ*f - δ + 4*ε + 1 + b < -2*r := by
  dsimp only
  rcases le_total 0 (t-99/2) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem shell_tail_exponents (q r : ℝ) (hr : 0 < r)
    (hu : 10000*r ≤ q) (hq : q ≤ 1/100) :
    ∃ p : ℕ, ∀ t : ℝ, t ≤ 101/2 → 2 + 3*r + 4*(10*r) + 7*t - 101/2 - 99 - 100 -
      2*(r/1000)*p < -2*r := by
  obtain ⟨p,hp⟩ := exists_nat_gt (100/(r/1000))
  have he := (div_lt_iff₀ (by positivity : 0 < r/1000)).mp hp
  exact ⟨p, fun t ht => by linarith⟩

private theorem shell_factor_exponents (δ gap : ℝ) (hd : 1 < δ) (hg : 0 < gap) :
    ∃ f a q : ℝ, 0 < f ∧ f < 1/2 ∧ 0 < a ∧ a ≤ 1/12 ∧ 0 < q ∧ q ≤ 1/100 ∧
      16*f < (1-f)*gap ∧ 3*a < f*gap ∧ 1 + δ*f + q ≤ δ ∧ 120*q ≤ (1-f)*gap := by
  let f := min (1/4) (min (gap/64) ((δ-1)/(4*δ)))
  have hd' : 0 < δ := by linarith
  have hf : 0 < f := by unfold f; positivity
  have hf₁ : f ≤ 1/4 := min_le_left _ _
  have hf₂ : f ≤ gap/64 := (min_le_right _ _).trans (min_le_left _ _)
  have hf₃ : f ≤ (δ-1)/(4*δ) := (min_le_right _ _).trans (min_le_right _ _)
  have he := (le_div_iff₀ (by positivity : 0 < 4*δ)).mp hf₃
  let a := min (1/12) (f*gap/6)
  let q := min (1/100) (min ((δ-1)/4) (gap/240))
  have ha : a ≤ f*gap/6 := min_le_right _ _
  have hq₁ : q ≤ (δ-1)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hq₂ : q ≤ gap/240 := (min_le_right _ _).trans (min_le_right _ _)
  have hfg := mul_le_mul_of_nonneg_right hf₁ hg.le
  refine ⟨f,a,q,hf,by linarith,by unfold a; positivity,min_le_left _ _,
    by unfold q; positivity,min_le_left _ _,?_,?_,?_,?_⟩ <;> linarith [mul_pos hf hg]

/-- Simultaneous power test for ShellBudget. The input gap is the minimum
saving in the factor counts and the pre-optimization smoothing estimate.
Use Y₁=T^f, Y₂=T^(1-f), Q₀=T^q, K₀=Q₀², U=T^u, H=T^h, R=T^r.
The weight scale is T^(1-δ+3r/2). With full mass T^δ and inner count
T^δ/K₀ this puts both normalized mass powers strictly between r and 2r.
The medium breakpoint is X/T^ε. The large dual radius has exponent b.
The tail uses t at the upper endpoint of the medium range or at the
individual large block. This checks powers, without assuming the counts. -/
theorem shell_joint_exponents (δ gap : ℝ) (hd : 1 < δ) (hg : 0 < gap) :
    ∃ (f a q r : ℝ) (p : ℕ),
      0 < f ∧ f < 1/2 ∧ 0 < a ∧ a ≤ 1/12 ∧ 0 < q ∧ q ≤ 1/100 ∧
      16*f < (1-f)*gap ∧ 3*a < f*gap ∧ 0 < r ∧ 10*r = q*a^2/100 ∧
      r < 3*r/2 ∧ 3*r/2 < 2*r ∧
      (let u := 10*r
    let k := 2*q
    4*r < u ∧ 4*r < q ∧ u+2*q < 99/2 ∧ k+2*q < 100 ∧
    3*r + q + 4*u - k < -2*r ∧
    3*r/2 + 6*q + k + (10*k-(1-f)*gap)/11 + r < 0) ∧
      (∀ t : ℝ, q ≤ t → let h := q*a/10
    let u := 10*r
    let ε := r/1000
    let common := 3*r + 6*u + (99/2)*ε
    common + ε - a*q < -2*r ∧ common + 2*ε - a*h < -2*r ∧
    common + ε + 2*h - t/4 < -2*r) ∧
      (∀ t : ℝ, 99/2-r/1000 ≤ t → t ≤ 101/2 →
    let u := 10*r
    let ε := r/1000
    let b := u + ε + max 0 (t-99/2)
    let common := 3*r + 99/2 - t
    common + 2*u + 4*b + (101/2+1)*ε + 2 - t/4 < -2*r ∧
    common + 8*u + 5*b + ε + 1/2 - t/8 < -2*r ∧
    common + δ*f - δ + 4*ε + 2*b < -2*r ∧
    common + δ*f - δ + 4*ε + 1 + b < -2*r) ∧
      (∀ t : ℝ, t ≤ 101/2 → 2 + 3*r + 4*(10*r) + 7*t - 101/2 - 99 - 100 -
      2*(r/1000)*p < -2*r) := by
  obtain ⟨f,a,q,hf,hf',ha,ha',hq,hq',hf₁,ha₁,hf₂,hg₁⟩ :=
    shell_factor_exponents δ gap hd hg
  let r := q*a^2/100/10
  have hc := shell_exponent_choices a q ha ha' hq hq'
  obtain ⟨hr,hu,hh,hah,haq⟩ := hc
  have hu' : 10000*r ≤ q := by unfold r; linarith
  obtain ⟨p,hp⟩ := shell_tail_exponents q r hr hu' hq'
  refine ⟨f,a,q,r,p,hf,hf',ha,ha',hq,hq',hf₁,ha₁,hr,by unfold r; ring,
    ?_,?_,shell_small_major_exponents q r _ hr hu' hq' hg₁,
    fun t ht => shell_medium_exponents a q _ r t hr hu hh hah haq ht,
    fun t ht ht' => shell_large_exponents q r t δ f hr hu' hq' hf₂ ht ht',hp⟩ <;>
    unfold r <;> linarith

/-- Eliminate the common factor weight between the two mass requirements
in shell_family_of_word_counts. B is the rounded box area and V counts
all ordered factor pairs before the bend cut. -/
private theorem shell_scale_iff (N R X B V K H : ℝ) (hn : 0 < N) (hr : 0 < R)
    (hx : 0 < X) (hb : 0 < B) (hv : 0 < V) (hk : 0 < K) (hh : 0 ≤ H) :
    (∃ w : ℝ, 0 ≤ w ∧ B*(V*w) ≤ N*R^2 ∧
      8*R ≤ K/(2*(2*N)) * (X^2/10000*w*H)) ↔
    320000*B*V ≤ K*H*X^2*R := by
  have he (w : ℝ) : 8*R ≤ K/(2*(2*N)) * (X^2/10000*w*H) ↔
      320000*N*R ≤ K*H*X^2*w := by
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨w,_,hm,hi⟩
    have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ K*H*X^2 by positivity)
    have hl := mul_le_mul_of_nonneg_right ((he w).mp hi) (show 0 ≤ B*V by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < N*R by positivity)
    linarith only [hu,hl]
  · intro h
    refine ⟨N*R^2/(B*V),by positivity,?_,(he _).mpr ?_⟩
    · field_simp
      exact le_rfl
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N*R by positivity)]

private theorem shell_inner_required (R X B V K H : ℝ) (hx : 0 < X) (hv : 0 ≤ V)
    (hb : 2*X^2 ≤ B) (h : 320000*B*V ≤ K*H*X^2*R) :
    640000*V ≤ K*H*R := by
  apply le_of_mul_le_mul_left _ (show 0 < X^2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right hb hv]

private theorem shell_required_count (N R X V K H : ℝ) (hn : 0 < N) (hr : 0 < R)
    (hx : 0 < X) (hv : 0 < V) (hk : 0 < K) (hh : 0 ≤ H)
    (h : ∃ w : ℝ, 0 ≤ w ∧ (⌈X⌉₊:ℝ)*⌈2*X⌉₊*(V*w) ≤ N*R^2 ∧
      8*R ≤ K/(2*(2*N)) * (X^2/10000*w*H)) :
    640000*V ≤ K*H*R := by
  have hb : 2*X^2 ≤ (⌈X⌉₊:ℝ)*⌈2*X⌉₊ := by
    rw [show 2*X^2 = X*(2*X) by ring]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  have hp := lt_of_lt_of_le (by positivity : 0 < 2*X^2) hb
  exact shell_inner_required R X _ V K H hx hv.le hb
    ((shell_scale_iff N R X _ V K H hn hr hx hp hv hk hh).mp h)

end Kontorovich.ApollonianLocalGlobal
