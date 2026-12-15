module
public import Mathlib.Data.Pi.Interval
public import Kontorovich.ApollonianLocalGlobal.LargeDual
public import Kontorovich.ApollonianLocalGlobal.WordCollisions

/-! BK (9.9)–(9.12). Transport the adjugate equality to the original
forms without losing frequency multiplicity at either parity. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset CircleMethod
open scoped Classical
variable {ι κ : Type*}

def largeFrequency (u : ℕ) (n : Fin 2 → ℤ) : ℤ × ℤ :=
  (minorFirstScale u * n 1, -n 0)

private theorem largeFrequency_injective (u : ℕ) : Function.Injective (largeFrequency u) := by
  intro n m h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have he : minorFirstScale u ≠ 0 := by unfold minorFirstScale; split <;> decide
  funext i
  fin_cases i
  · exact neg_injective h₂
  · exact mul_left_cancel₀ he h₁

private theorem largeFrequency_box (u M : ℕ) :
    (Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))).image (largeFrequency u) ⊆
      (Ioo (-((2*M+1:ℕ):ℤ)) ((2*M+1:ℕ):ℤ)).product
        (Ioo (-((2*M+1:ℕ):ℤ)) ((2*M+1:ℕ):ℤ)) := by
  intro y hy
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have h₀ : -(M:ℤ) ≤ n 0 := ha 0
  have h₁ : -(M:ℤ) ≤ n 1 := ha 1
  have h₂ : n 0 ≤ M := hb 0
  have h₃ : n 1 ≤ M := hb 1
  simp only [largeFrequency,minorFirstScale]
  · simp; omega

private theorem largeFrequency_eval (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (u : ℕ) (n : Fin 2 → ℤ) :
    let f := form (frame s w σ)
    f.eval (largeFrequency u n).1 (largeFrequency u n).2 =
      largeDualValue u f.a (f.b/2) f.c (n 0) (n 1) := by
  intro f
  obtain ⟨b,hb,_⟩ := frame_form_primitive s w σ
  change f.b = 2*b at hb
  rw [TauCeti.BinaryQuadraticForm.eval_def,largeDualValue,show f.b/2 = b by omega,hb]
  unfold largeFrequency
  dsimp only
  ring

theorem WordShell.large_collision_count (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : WordShell ι κ) (s : Seed)
      (σ : Equiv.Perm (Fin 4)) (T : ℝ) (u a H M L : ℕ), a ≠ 0 → a ≤ H →
      (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2 →
      (∀ v : Quad, (P.J.filter fun k => orbit s.bend (P.right k) = v).card ≤ L) →
      let I := P.bendIndices s σ T a
      let F := fun z => form (P.quadAt s σ z)
      let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let d z (n : Fin 2 → ℤ) := largeDualValue u (F z).a ((F z).b/2) (F z).c (n 0) (n 1)
      let r := ((2*M+1:ℕ):ℝ)
      (∀ z ∈ I, 0 ≤ (F z).a ∧ (F z).a ≤ H ∧ 0 < (F z).c ∧ (F z).c ≤ H) →
      ∀ z ∈ I, (∑ n ∈ J,
        (((I.product J).filter fun y => d y.1 y.2 = d z n).card : ℝ)) ≤
        ((P.I.card:ℝ)*L) * (D * ((H : ℝ)*r)^ε * (r^2 + H*r)) := by
  obtain ⟨D,hD,h⟩ := WordShell.collision_count (ι := ι) (κ := κ) K ε hε
  refine ⟨D,hD,?_⟩
  intro P s σ T u a H M L ha hah hk hl I F J d r hb z hz
  let W := J.image (largeFrequency u)
  let A := (F z).a
  let B := (F z).b/2
  let C := (F z).c
  let g (x : ℤ × ℤ) : ℝ := ((I.product W).filter fun y =>
    (F y.1).eval y.2.1 y.2.2 = A*x.1^2+2*B*x.1*x.2+C*x.2^2).card
  have hp := framePhase_data s (P.right z.2 ++ P.left z.1) σ 1 0 0
  have hd : A*C-B^2 = (a:ℤ)^2 :=
    hp.2.trans (congrArg (fun x : ℤ => x^2) (mem_filter.mp hz).2)
  obtain ⟨ha₀,ha₁,hc₀,hc₁⟩ := hb z hz
  have hi := h P s σ T W A B C a H (2*M+1) L ha hah (by omega)
    ha₀ ha₁ hc₀ hc₁ hp.1 hd hk hl (fun i h' => by
      obtain ⟨p,q,v,w⟩ := hb i h'
      exact ⟨p,q,v.le,w⟩)
  refine le_trans (b := ∑ x ∈ W, g x) ?_ ((sum_le_sum_of_subset_of_nonneg
    (largeFrequency_box u M) (fun x _ _ => by unfold g; positivity)).trans hi)
  unfold W
  rw [sum_image (largeFrequency_injective u).injOn]
  apply sum_le_sum
  intro n hn
  unfold g
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (y.1,largeFrequency u y.2))
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy₁,mem_image_of_mem _ hy₂⟩,?_⟩
    refine (largeFrequency_eval s (P.right y.1.2 ++ P.left y.1.1) σ u y.2).trans (he.trans ?_)
    dsimp [d,largeDualValue,largeFrequency,A,B,C]
    ring
  · intro y _ y' _ he
    exact Prod.ext (Prod.mk.inj he).1 (largeFrequency_injective u (Prod.mk.inj he).2)

end Kontorovich.ApollonianLocalGlobal
