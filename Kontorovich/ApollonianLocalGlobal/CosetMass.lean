module

public import Kontorovich.ApollonianLocalGlobal.Ramanujan
public import Kontorovich.ApollonianLocalGlobal.SincMass

/-! BK (6.6). Split the signed major sum by orbit vector. Sum the error over
the orbit and then over the unit numerators. The spatial pair need not be primitive. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod
open scoped Classical

def frameMod (s : Seed) (W : Window) (r : Sample) (q : ℕ) : Fin 4 → ZMod q :=
  fun i => (frame s (r.rightWord ++ r.leftWord) W.labels i : ZMod q)

def cosetMass (s : Seed) (W : Window) (p : ℕ × ℕ) (n q : ℕ)
    (v : Fin 4 → ZMod q) : ℝ :=
  (W.rows.map fun r => if (r.x,r.y) = p ∧ frameMod s W r q = v then
    r.weight * realKernel W (value s W r - n) else 0).sum

private theorem frameMod_mem (s : Seed) (W : Window) (r : Sample) (q : ℕ) [NeZero q]
    (he : Even (r.rightWord ++ r.leftWord).length) :
    frameMod s W r q ∈ localOrbit s W.labels q := by
  let w := r.rightWord ++ r.leftWord
  simp only [localOrbit, evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨w.map W.labels.symm, by simpa only [List.length_map] using he, ?_⟩
  change ringOrbit (fun i => ((s.bend ∘ W.labels) i : ZMod q)) _ = _
  rw [ringOrbit_intCast, orbit_relabel]
  rfl

private theorem majorKernel_expansion (W : Window) (b : ℤ) (n : ℕ) :
    majorKernel W (b - n) = realKernel W (b - n) *
      ∑ d ∈ Finset.range (W.Q-1), localRamanujan (d+1) n (b : ZMod (d+1)) := by
  rw [majorKernel_eq_realKernel_mul, Finset.sum_Ico_eq_sum_range]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.add_comm 1 d, localRamanujan]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := stdExp_div_eq_stdAddChar (q := d+1) ((a:ℤ)*(b-n))
  push_cast at h ⊢
  rw [h]

def localTest (p : ℕ × ℕ) (n q : ℕ) [NeZero q] (v : Fin 4 → ZMod q) : ℝ :=
  localRamanujan q n (linearValue (2 * (p.1 : ZMod q)) p.2 v)

private theorem majorAtPair_cosets (s : Seed) (W : Window) (p : ℕ × ℕ) (n : ℕ)
    (he : ∀ r ∈ W.rows, Even (r.rightWord ++ r.leftWord).length) :
    majorAtPair s W p n =
      ∑ d ∈ Finset.range (W.Q-1), ∑ v ∈ localOrbit s W.labels (d+1),
        localTest p n (d+1) v * cosetMass s W p n (d+1) v := by
  unfold majorAtPair cosetMass
  generalize hw : W.rows = rows at he ⊢
  clear hw
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hr := he r (List.mem_cons_self ..)
    have hrs : ∀ t ∈ rs, Even (t.rightWord ++ t.leftWord).length :=
      fun t ht => he t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih hrs]
    apply congrArg (· + _)
    by_cases h : (r.x,r.y) = p
    · subst p
      simp only [ite_true, true_and]
      rw [majorKernel_expansion, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left (frameMod_mem s W r (d+1) hr)]
      have hx : linearValue (2 * (r.x : ZMod (d+1))) r.y (frameMod s W r (d+1)) =
          (value s W r : ZMod (d+1)) := by
        (have h_simpa_ := ((linearValue_intCast (R := ZMod (d+1))
            (frame s (r.rightWord ++ r.leftWord) W.labels) r.x r.y)); (simp only [Int.cast_natCast] at h_simpa_ ⊢; dsimp only [Kontorovich.ApollonianLocalGlobal.linearValue]; assumption))
      rw [localTest, hx, mul_comm]
    · simp [h]

theorem coset_discrepancy_le (s : Seed) (W : Window) (p : ℕ × ℕ) (n : ℕ)
    (he : ∀ r ∈ W.rows, Even (r.rightWord ++ r.leftWord).length)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ d ∈ Finset.range (W.Q-1), ∀ v ∈ localOrbit s W.labels (d+1),
      |cosetMass s W p n (d+1) v - realAtPair s W (realKernel W) p n /
        (localOrbit s W.labels (d+1)).card| ≤ δ) :
    |majorAtPair s W p n - pairSeries s W p n * realAtPair s W (realKernel W) p n| ≤
      (W.Q : ℝ)^6 * δ := by
  let R := realAtPair s W (realKernel W) p n
  let S := fun d : ℕ => localOrbit s W.labels (d+1)
  have size (d : ℕ) (hd : d ∈ Finset.range (W.Q-1)) :
      ((S d).card : ℝ) ≤ (W.Q : ℝ)^4 := by
    have hd' := Finset.mem_range.mp hd
    have hcard := Finset.card_le_univ (S d)
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
    exact_mod_cast hcard.trans (Nat.pow_le_pow_left (by omega : d+1 ≤ W.Q) 4)
  rw [majorAtPair_cosets s W p n he, pairSeries, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Finset.range (W.Q-1), (W.Q:ℝ)^4 * (W.Q * δ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      change |(∑ v ∈ S d, localTest p n (d+1) v * cosetMass s W p n (d+1) v) -
        (∑ v ∈ S d, localTest p n (d+1) v) / (S d).card * R| ≤ _
      rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ S d, (W.Q:ℝ) * δ := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [← mul_sub, abs_mul]
          apply mul_le_mul _ (hc d hd v hv) (abs_nonneg _) (by positivity)
          have hh := Finset.mem_range.mp hd
          exact (abs_localRamanujan_le_totient _ _ _).trans (by
            exact_mod_cast (Nat.totient_le (d+1)).trans (by omega : d+1 ≤ W.Q))
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (size d hd) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le W.Q 1) : ((W.Q-1:ℕ):ℝ) ≤ W.Q) (by positivity)).trans_eq ?_
      ring

end Kontorovich.ApollonianLocalGlobal
