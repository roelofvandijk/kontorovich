module
public import Kontorovich.ApollonianLocalGlobal.WordShell
public import Kontorovich.ApollonianLocalGlobal.Ellipticity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! BK (3.3) and (9.12). Control the second-word fibres on the part
that survives the cut. Equal images need not imply a trivial stabilizer.
The Lorentz pairing bounds the relative action on four null vectors. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

def bendPair (x y : Quad) := total x * total y - 2 * (x ⬝ᵥ y)

private theorem bendPair_orbit (x y : Quad) (w : List (Fin 4)) :
    bendPair (orbit x w) (orbit y w) = bendPair x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    refine (ih (reflect i x) (reflect i y)).trans ?_
    fin_cases i <;> norm_num [reflect,bendPair,dotProduct,Fin.sum_univ_four,total] <;> ring

theorem orbit_reverse_cancel (v : Quad) (w : List (Fin 4)) :
    orbit (orbit v w) w.reverse = v := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons]
    simp only [orbit,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih,reflect_twice]

private theorem bendPair_time_bound (z y : Quad) (hy : descartes y = 0) (ht : 0 < total y) :
    bendPair z z * total y ≤ 2 * total z * bendPair z y := by
  have he : 2 * (y ⬝ᵥ y) = total y ^ 2 := by
    simp only [dotProduct,Fin.sum_univ_four]
    unfold descartes at hy
    linear_combination hy
  have hh : (z ⬝ᵥ y)^2 ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ z y
  apply le_of_mul_le_mul_right _ ht
  have hs := sq_nonneg (bendPair z y)
  unfold bendPair at hs ⊢
  linear_combination 4 * hh + 2 * (z ⬝ᵥ z) * he + hs

private theorem bendPair_center (t : ℤ) (v y : Quad) :
    bendPair (1 + t • v) y = 2*total y + t*bendPair v y := by
  simp [bendPair,total,dotProduct,Fin.sum_univ_four]
  ring

private theorem bendPair_center_sq (v : Quad) (h : descartes v = 0) :
    bendPair (1 + total v • v) (1 + total v • v) = 8 + 4*(total v)^2 := by
  rw [bendPair_center]
  have hv : bendPair v v = 0 := by
    unfold descartes at h
    simp only [bendPair,dotProduct,Fin.sum_univ_four]
    linear_combination -h
  have he : bendPair v (1 + total v • v) = bendPair (1 + total v • v) v := by
    unfold bendPair
    rw [dotProduct_comm,mul_comm (total v)]
  rw [he,bendPair_center,hv]
  simp [total]
  ring

private theorem bend_relative_total (s : Seed) (w w' : List (Fin 4)) (p : Quad) (K : ℤ)
    (hp : descartes p = 0) (ht : 0 < total p) (hk : 0 ≤ K)
    (hs : total s.bend ≤ K) (hb : |bendPair s.bend p| ≤ K)
    (he : orbit s.bend w = orbit s.bend w')
    (h₁ : |total (orbit 1 w)| ≤ K * total (orbit s.bend w))
    (h₂ : total (orbit p w') ≤ K * total (orbit s.bend w')) :
    total (orbit (orbit p w') w.reverse) ≤ 3*K^2 := by
  let v := orbit s.bend w
  let t := total v
  let z := orbit (1 + t • v) w.reverse
  let y := orbit (orbit p w') w.reverse
  have hv : descartes v = 0 := (orbit_cone _ _).trans s.cone
  have ht' : 0 < t := orbit_total_pos _ _ s.cone s.oriented
  have hy : descartes y = 0 := (orbit_cone _ _).trans ((orbit_cone _ _).trans hp)
  have hy' : 0 < total y := orbit_total_pos _ _ ((orbit_cone _ _).trans hp)
    (orbit_total_pos _ _ hp ht)
  have hz : bendPair z z = 8 + 4*t^2 :=
    (bendPair_orbit _ _ _).trans (bendPair_center_sq v hv)
  have he₁ (x : Quad) : bendPair x 1 = 2*total x := by
    simpa [bendPair,total,dotProduct,Fin.sum_univ_four] using
      (show (x 0+x 1+x 2+x 3)*4-2*(x 0+x 1+x 2+x 3) = 2*(x 0+x 1+x 2+x 3) by ring)
  have hz₁ : total z = total (orbit 1 w) + t * total s.bend := by
    have e := bendPair_orbit (1 + t • v) (orbit 1 w) w.reverse
    rw [orbit_reverse_cancel,he₁,bendPair_center] at e
    unfold v at e
    rw [bendPair_orbit,he₁] at e
    unfold z v
    linarith
  have hz₂ : bendPair z y = 2 * total (orbit p w') + t * bendPair s.bend p := by
    unfold z y
    rw [bendPair_orbit,bendPair_center,show v = orbit s.bend w' from he,bendPair_orbit]
  rw [← he] at h₂
  have hu : |total z| ≤ 2*K*t := by
    rw [hz₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ht',abs_of_pos s.oriented]
    change |total (orbit 1 w)| ≤ K*t at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left hs ht'.le]
  have hv' : |bendPair z y| ≤ 3*K*t := by
    rw [hz₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (orbit_total_pos _ w' hp ht),abs_mul,abs_of_pos ht',abs_of_pos (by decide : (0:ℤ)<2)]
    change total (orbit p w') ≤ K*t at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left hb ht'.le]
  have h := bendPair_time_bound z y hy hy'
  rw [hz] at h
  change total y ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 4*t^2 by positivity)
  have hm := mul_le_mul hu hv' (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hm
  linarith only [hy',h,(le_abs_self _).trans hm]

def bendProbe (i : Fin 4) : Quad :=
  ![![1,1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]] i

private theorem bendProbe_null (i : Fin 4) :
    descartes (bendProbe i) = 0 ∧ 0 < total (bendProbe i) := by
  fin_cases i <;> decide

private theorem bendProbe_separates (w w' : List (Fin 4))
    (h : ∀ i, orbit (bendProbe i) w = orbit (bendProbe i) w') :
    (fun x => orbit x w) = (fun x => orbit x w') := by
  funext x j
  have he (i : Fin 4) : outputRow j w ⬝ᵥ bendProbe i = outputRow j w' ⬝ᵥ bendProbe i := by
    rw [outputRow_pair,outputRow_pair,h]
  have hr : outputRow j w = outputRow j w' := by
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have h₃ := he 3
    simp [dotProduct,Fin.sum_univ_four,bendProbe] at h₀ h₁ h₂ h₃
    funext k
    fin_cases k <;> norm_num <;> omega
  rw [← outputRow_pair,← outputRow_pair,hr]

private theorem bend_coordinate_le_total (x : Quad) (hc : descartes x = 0) (ht : 0 < total x)
    (i : Fin 4) : |x i| ≤ total x := by
  have hh : 2*x i^2 ≤ total x^2 := by
    unfold descartes at hc
    fin_cases i <;> norm_num <;>
      nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  exact (sq_le_sq₀ (abs_nonneg _) ht.le).mp (by rw [sq_abs]; nlinarith)

private theorem bend_fibre_bound {κ : Type*} (s : Seed) (J : Finset κ)
    (w : κ → List (Fin 4)) (K : ℕ)
    (hs : total s.bend ≤ K) (hp : ∀ i, |bendPair s.bend (bendProbe i)| ≤ K)
    (hinj : Set.InjOn (fun j => fun x => orbit x (w j)) ↑J)
    (h₁ : ∀ j ∈ J, |total (orbit 1 (w j))| ≤ K * total (orbit s.bend (w j)))
    (h₂ : ∀ j ∈ J, ∀ i, total (orbit (bendProbe i) (w j)) ≤ K * total (orbit s.bend (w j)))
    (v : Quad) :
    (J.filter fun j => orbit s.bend (w j) = v).card ≤ (6*K^2+1)^16 := by
  let S := J.filter fun j => orbit s.bend (w j) = v
  by_cases hn : S.Nonempty
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨hj₀,hj₁⟩ := mem_filter.mp hj
    let y (k : S) (i : Fin 4) := orbit (orbit (bendProbe i) (w k)) (w j).reverse
    have hy (k : S) (i l : Fin 4) : |y k i l| ≤ 3*(K:ℤ)^2 := by
      obtain ⟨hk₀,hk₁⟩ := mem_filter.mp k.property
      obtain ⟨hc,ht⟩ := bendProbe_null i
      have hc' := (orbit_cone (bendProbe i) (w k)).trans hc
      have ht' := orbit_total_pos _ (w k) hc ht
      exact (bend_coordinate_le_total _ ((orbit_cone _ (w j).reverse).trans hc')
        (orbit_total_pos _ _ hc' ht') l).trans (bend_relative_total s (w j) (w k)
          (bendProbe i) K hc ht (by positivity) hs (hp i) (hj₁.trans hk₁.symm)
          (h₁ j hj₀) (h₂ k hk₀ i))
    let key (k : S) (i l : Fin 4) : Fin (6*K^2+1) :=
      ⟨(y k i l + 3*(K:ℤ)^2).toNat,by
        have h := abs_le.mp (hy k i l)
        have h' : (y k i l + 3*(K:ℤ)^2).toNat < (6*(K:ℤ)^2+1) := by omega
        exact_mod_cast h'⟩
    have hi : Function.Injective key := by
      intro k k' he
      apply Subtype.ext
      apply hinj (mem_filter.mp k.property).1 (mem_filter.mp k'.property).1
      apply bendProbe_separates
      intro i
      have he' : y k i = y k' i := by
        funext l
        have hh := congrArg Fin.val (congrFun (congrFun he i) l)
        change (y k i l + 3*(K:ℤ)^2).toNat = (y k' i l + 3*(K:ℤ)^2).toNat at hh
        have h := abs_le.mp (hy k i l)
        have h' := abs_le.mp (hy k' i l)
        omega
      have he'' := congrArg (fun x => orbit x (w j)) he'
      dsimp only [y] at he''
      have hrev (x : Quad) : orbit (orbit x (w j).reverse) (w j) = x := by
        simpa using orbit_reverse_cancel x (w j).reverse
      simpa only [hrev] using he''
    have hcard := Fintype.card_le_of_injective key hi
    simpa [S,Fintype.card_fun,← pow_mul] using hcard
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

variable {ι κ : Type*}

noncomputable def WordShell.active (P : WordShell ι κ) (s : Seed) (j : Fin 4) (T : ℝ) : WordShell ι κ :=
  { P with
    J := (P.indices s j T).image Prod.snd
    evenRight := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact P.evenRight _ (mem_product.mp (mem_filter.mp hx).1).2 }

theorem WordShell.active_indices (P : WordShell ι κ) (s : Seed) (j : Fin 4) (T : ℝ) :
    (P.active s j T).indices s j T = P.indices s j T := by
  ext z
  constructor
  · intro hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨y,hy,he⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,he ▸ (mem_product.mp (mem_filter.mp hy).1).2⟩,hc⟩
  · intro hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h).1,mem_image_of_mem _ hz⟩,hc⟩

theorem WordShell.active_box (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble) :
    (P.active s (σ 0) T).box s σ T scale hs D = P.box s σ T scale hs D := by
  unfold box words
  rw [P.active_indices]
  rfl

private theorem cut_height (s : Seed) (j : Fin 4) (w w' : List (Fin 4)) (A : ℕ)
    (h : ∀ i, |outputRow j w i| ≤ (A:ℤ)) :
    orbit s.bend (w' ++ w) j ≤ 4*A*total (orbit s.bend w') := by
  let v := orbit s.bend w'
  have hv : descartes v = 0 := (orbit_cone _ _).trans s.cone
  have ht := orbit_total_pos _ w' s.cone s.oriented
  have hi (i : Fin 4) : outputRow j w i * v i ≤ A * total v := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (h i) (bend_coordinate_le_total v hv ht i) (abs_nonneg _) (by positivity)
  rw [show orbit s.bend (w' ++ w) = orbit v w from List.foldl_append,← outputRow_pair]
  change (∑ i, outputRow j w i * v i) ≤ 4*A*total v
  exact (sum_le_sum (s := univ) (fun i _ => hi i)).trans_eq (by simp; ring)

theorem WordShell.active_fibre (P : WordShell ι κ) (s : Seed) (j : Fin 4)
    (T : ℝ) (A B K : ℕ) (ht : 0 < T) (hk : 400*(A:ℝ)*B ≤ K*T)
    (hs : total s.bend ≤ K) (hp : ∀ i, |bendPair s.bend (bendProbe i)| ≤ K)
    (hinj : Set.InjOn (fun k => fun x => orbit x (P.right k)) ↑P.J)
    (hleft : ∀ i ∈ P.I, ∀ l, |outputRow j (P.left i) l| ≤ (A:ℤ))
    (hright : ∀ k ∈ P.J, |total (orbit 1 (P.right k))| ≤ B ∧
      ∀ i, total (orbit (bendProbe i) (P.right k)) ≤ B)
    (v : Quad) :
    (((P.active s j T).J.filter fun k => orbit s.bend (P.right k) = v).card ≤ (6*K^2+1)^16) := by
  let S := (P.active s j T).J
  have sub : S ⊆ P.J := by
    intro k hk'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk'
    exact (mem_product.mp (mem_filter.mp hx).1).2
  have hh (k) (hk' : k ∈ S) : (B:ℤ) ≤ K * total (orbit s.bend (P.right k)) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk'
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    have hu := cut_height s j (P.left x.1) (P.right x.2) A (hleft x.1 (mem_product.mp hm).1)
    have hu' : T/100 < 4*(A:ℝ)*total (orbit s.bend (P.right x.2)) :=
      hc.trans_le (by exact_mod_cast hu)
    have ha : 0 < (A:ℝ) := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg _)] at hu'
      linarith
    have hk₀ : 0 < K := by have := s.oriented; omega
    have ht' : (0:ℝ) < K := by exact_mod_cast hk₀
    have he : (B:ℝ) ≤ K * (total (orbit s.bend (P.right x.2)):ℝ) := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [hk,mul_lt_mul_of_pos_left hu' ht']
    exact_mod_cast he
  exact bend_fibre_bound s S P.right K hs hp (fun _ hx _ hy => hinj (sub hx) (sub hy))
    (fun k hk' => (hright k (sub hk')).1.trans (hh k hk'))
    (fun k hk' i => ((hright k (sub hk')).2 i).trans (hh k hk')) v

end Kontorovich.ApollonianLocalGlobal
