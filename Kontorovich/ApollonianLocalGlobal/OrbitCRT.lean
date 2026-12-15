module
public import Kontorovich.ApollonianLocalGlobal.Density
import Mathlib.Data.List.Induction

/-! BK Lemma 2.3(1) on the even orbit. Use the power formula between
(2.6) and (2.7). This does not identify the image in (2.19).
A reflection pair is unipotent. Its integral polynomial
in the repetition count lets an even word act on one CRT component alone. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

variable {R : Type*} [CommRing R]

def pairWord (i j : Fin 4) : ℕ → List (Fin 4)
  | 0 => []
  | n+1 => pairWord i j n ++ [i,j]

def otherSum (i j : Fin 4) (v : Fin 4 → R) : R :=
  (v 0 + v 1 + v 2 + v 3) - v i - v j

private theorem otherSum_reflect (i j : Fin 4) (h : i ≠ j) (v : Fin 4 → R) :
    otherSum i j (ringReflect i v) = otherSum i j v := by
  fin_cases i <;> fin_cases j <;> norm_num [otherSum, ringReflect] at * <;> ring

theorem pairWord_action (i j : Fin 4) (h : i ≠ j) (v : Fin 4 → R) (n : ℕ) :
    let w := ringOrbit v (pairWord i j n)
    let t := otherSum i j v
    otherSum i j w = t ∧
    w i = v i + 2*n*(v j-v i) + (4*(n:R)^2-2*n)*t ∧
    w j = v j + 2*n*(v j-v i) + (4*(n:R)^2+2*n)*t ∧
    ∀ k, k ≠ i → k ≠ j → w k = v k := by
  induction n with
  | zero => simp [pairWord, ringOrbit]
  | succ n ih =>
    obtain ⟨ht,hi,hj,hk⟩ := ih
    let x := ringOrbit v (pairWord i j n)
    have step (a b : Fin 4) (z : Fin 4 → R) :
        ringReflect a z a = 2 * otherSum a b z + 2 * z b - z a := by
      simp only [ringReflect, ite_true, otherSum]
      ring
    have symm (z : Fin 4 → R) : otherSum j i z = otherSum i j z := by
      unfold otherSum
      ring
    have h₁ := otherSum_reflect i j h x
    have h₂ := otherSum_reflect j i h.symm (ringReflect i x)
    rw [symm, symm] at h₂
    have he : ringOrbit v (pairWord i j (n+1)) = ringReflect j (ringReflect i x) := by
      rw [pairWord, ringOrbit, List.foldl_append]
      rfl
    dsimp only
    rw [he]
    change otherSum i j x = _ at ht
    change x i = _ at hi
    change x j = _ at hj
    have hj' : ringReflect i x j = x j := ite_eq_right h.symm
    have hi' : ringReflect j (ringReflect i x) i = ringReflect i x i := ite_eq_right h
    refine ⟨h₂.trans (h₁.trans ht), ?_, ?_, ?_⟩
    · rw [hi', step i j, ht, hi, hj, Nat.cast_succ]
      ring
    · rw [step j i, symm, h₁, step i j, hj', ht, hi, hj, Nat.cast_succ]
      ring
    · intro k hki hkj
      simpa only [ringReflect, ite_eq_right hki, ite_eq_right hkj] using
        (show x k = v k from hk k hki hkj)

private theorem pairWord_congr (i j : Fin 4) (v : Fin 4 → R) (m n : ℕ)
    (he : (m:R) = (n:R)) :
    ringOrbit v (pairWord i j m) = ringOrbit v (pairWord i j n) := by
  by_cases h : i = j
  · subst j
    have hx (d : ℕ) : ringOrbit v (pairWord i i d) = v := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [pairWord, ringOrbit, List.foldl_append]
        exact (ringReflect_twice i _).trans ih
    rw [hx,hx]
  obtain ⟨_,hm₁,hm₂,hm⟩ := pairWord_action i j h v m
  obtain ⟨_,hn₁,hn₂,hn⟩ := pairWord_action i j h v n
  funext k
  by_cases hi : k = i
  · subst k
    rw [hm₁, hn₁, he]
  by_cases hj : k = j
  · subst k
    rw [hm₂, hn₂, he]
  exact (hm k hi hj).trans (hn k hi hj).symm

theorem pairWord_even (i j : Fin 4) (m : ℕ) : Even (pairWord i j m).length := by
  induction m with
  | zero => simp [pairWord]
  | succ n ih =>
    rw [pairWord, List.length_append]
    exact ih.add (show Even (2:ℕ) by decide)

private theorem isolate_word {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (w : List (Fin 4)) (hw : Even w.length) :
    ∃ t : List (Fin 4), Even t.length ∧
      (∀ v : Fin 4 → ZMod a, ringOrbit v t = ringOrbit v w) ∧
      (∀ v : Fin 4 → ZMod b, ringOrbit v t = v) := by
  let z := (ZMod.chineseRemainder h).symm (1,0)
  have he : ((z.val : ZMod a), (z.val : ZMod b)) = (1,0) := by
    have hz : ZMod.chineseRemainder h (z.val : ZMod (a*b)) = (1,0) := by
      rw [ZMod.natCast_zmod_val]
      exact (ZMod.chineseRemainder h).apply_symm_apply _
    rw [map_natCast] at hz
    exact hz
  induction w using List.twoStepInduction with
  | nil => exact ⟨[], by simp, fun _ => rfl, fun _ => rfl⟩
  | singleton i => simp at hw
  | cons_cons i j w ih _ =>
    have hw' : Even w.length := by
      simp only [List.length_cons, Nat.even_iff] at hw ⊢
      omega
    obtain ⟨t,ht,ha,hb⟩ := ih hw'
    refine ⟨pairWord i j z.val ++ t, by rw [List.length_append]; exact (pairWord_even ..).add ht, ?_, ?_⟩
    · intro v
      have h₁ := pairWord_congr i j v z.val 1 (by simpa using congrArg Prod.fst he)
      change ringOrbit v _ = _
      rw [show ringOrbit v (pairWord i j z.val ++ t) = ringOrbit (ringOrbit v (pairWord i j z.val)) t from List.foldl_append,
        ha, h₁]
      rfl
    · intro v
      have h₀ := pairWord_congr i j v z.val 0 (by simpa using congrArg Prod.snd he)
      rw [show ringOrbit v (pairWord i j z.val ++ t) = ringOrbit (ringOrbit v (pairWord i j z.val)) t from List.foldl_append,
        hb, h₀]
      rfl

private theorem combine_words {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (u w : List (Fin 4)) (hu : Even u.length) (hw : Even w.length) :
    ∃ t : List (Fin 4), Even t.length ∧
      (∀ v : Fin 4 → ZMod a, ringOrbit v t = ringOrbit v u) ∧
      (∀ v : Fin 4 → ZMod b, ringOrbit v t = ringOrbit v w) := by
  obtain ⟨x,hx,xa,xb⟩ := isolate_word h u hu
  obtain ⟨y,hy,yb,ya⟩ := isolate_word h.symm w hw
  refine ⟨x ++ y, by rw [List.length_append]; exact hx.add hy, ?_, ?_⟩
  · intro v
    rw [show ringOrbit v (x ++ y) = ringOrbit (ringOrbit v x) y from List.foldl_append, ya, xa]
  · intro v
    rw [show ringOrbit v (x ++ y) = ringOrbit (ringOrbit v x) y from List.foldl_append, xb, yb]

theorem localOrbit_words (s : Seed) (σ : Equiv.Perm (Fin 4)) (q : ℕ) [NeZero q]
    (v : Fin 4 → ZMod q) :
    v ∈ localOrbit s σ q ↔ ∃ w : List (Fin 4), Even w.length ∧
      (fun i => (orbit (s.bend ∘ σ) w i : ZMod q)) = v := by
  simp only [localOrbit, evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∃ w : List (Fin 4), Even w.length ∧
    ringOrbit (fun i => ((s.bend ∘ σ) i : ZMod q)) w = v) ↔ _
  simp only [ringOrbit_intCast]

theorem localOrbit_crt (s : Seed) (σ : Equiv.Perm (Fin 4))
    {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    (localOrbit s σ (a*b)).image (fun v =>
      (fun i => (ZMod.chineseRemainder h (v i)).1,
       fun i => (ZMod.chineseRemainder h (v i)).2)) =
       (localOrbit s σ a) ×ˢ (localOrbit s σ b) := by
  ext ⟨x,y⟩
  rw [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨t,ht,rfl⟩ := (localOrbit_words s σ _ v).mp hv
    simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast, Prod.mk.injEq] at he
    exact ⟨(localOrbit_words ..).mpr ⟨t,ht,he.1⟩, (localOrbit_words ..).mpr ⟨t,ht,he.2⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨u,hu,rfl⟩ := (localOrbit_words s σ _ x).mp hx
    obtain ⟨w,hw,rfl⟩ := (localOrbit_words s σ _ y).mp hy
    obtain ⟨t,ht,ha,hb⟩ := combine_words h u w hu hw
    refine ⟨_,(localOrbit_words s σ _ _).mpr ⟨t,ht,rfl⟩,?_⟩
    specialize ha (fun i => ((s.bend ∘ σ) i : ZMod a))
    specialize hb (fun i => ((s.bend ∘ σ) i : ZMod b))
    simp only [ringOrbit_intCast] at ha hb
    simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast, Prod.mk.injEq]
    exact ⟨ha,hb⟩

theorem orbitTerm_mul (s : Seed) (σ : Equiv.Perm (Fin 4)) (n a b : ℕ) (h : a.Coprime b) :
    orbitTerm s σ n (a*b) = orbitTerm s σ n a * orbitTerm s σ n b := by
  by_cases ha : a = 0
  · simp [ha, orbitTerm]
  by_cases hb : b = 0
  · simp [hb, orbitTerm]
  let : NeZero a := ⟨ha⟩
  let : NeZero b := ⟨hb⟩
  exact orbitTerm_mul_of_crt s σ n h (localOrbit_crt s σ h)

end Kontorovich.ApollonianLocalGlobal
