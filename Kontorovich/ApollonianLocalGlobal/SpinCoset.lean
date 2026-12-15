module
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
public import Kontorovich.ApollonianLocalGlobal.SpinVector
public import Kontorovich.ApollonianLocalGlobal.WordDiscrepancy

/-! BK (5.14), (5.22) and (6.6). Pull the prescribed output vector
back through the first action. The index is the orbit size, not the
order of the principal quotient. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle
open scoped Classical
variable {ι κ : Type*}

def spinShell (I : Finset ι) (J : Finset κ)
    (G : ι → bkAppendixGroup) (H : κ → bkAppendixGroup) : WordShell ι κ :=
  ⟨I,J,spinWord ∘ G,spinWord ∘ H,fun i _ => (spinWord_spec (G i)).1,fun k _ => (spinWord_spec (H k)).1⟩

theorem spinWord_mul (g h : bkAppendixGroup) (v : Quad) :
    orbit v (spinWord (g*h)) = orbit v (spinWord h ++ spinWord g) := by
  apply spinForm_injective
  rw [← (spinWord_spec _).2,Subgroup.coe_mul,spinAct_mul,
    (spinWord_spec h).2,(spinWord_spec g).2]
  simp [orbit,List.foldl_append]

private theorem localOrbit_image (s : Seed) (σ : Equiv.Perm (Fin 4)) (q : ℕ) [NeZero q] :
    localOrbit s σ q = (evenRingOrbit (reduceQuad q s.bend)).image (fun x => x ∘ σ) := by
  ext x
  rw [localOrbit_words,mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨reduceQuad q (orbit s.bend (w.map σ)),?_,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,w.map σ,by simpa using hw,ringOrbit_intCast _ _⟩
    have hh := orbit_relabel s.bend (w.map σ) σ
    simp [List.map_map,Function.comp_def] at hh
    funext i
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true }) [Function.comp]); simp [reduceQuad,hh])
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨_,w,hw,rfl⟩ := mem_filter.mp hy
    refine ⟨w.map σ.symm,by simpa using hw,?_⟩
    rw [orbit_relabel]
    unfold reduceQuad
    rw [ringOrbit_intCast]
    rfl

def spinMinus : bkAppendixGroup :=
  ⟨-1,(spin_group_iff _).mpr ⟨[],Even.zero,fun _v => (spinAct_neg _ _).trans (spinAct_one _)⟩⟩

private theorem spin_local_coset (s : Seed) (σ : Equiv.Perm (Fin 4)) (q : ℕ) [NeZero q]
    (x : Fin 4 → ZMod q) (hx : x ∈ localOrbit s σ q) (g : bkAppendixGroup) :
    ∃ (H : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ H ∧ spinMinus ∈ H ∧ H.index = (localOrbit s σ q).card ∧
      ∀ b : bkAppendixGroup, a⁻¹*b ∈ H ↔
        reduceQuad q (orbit s.bend (spinWord b ++ spinWord g)) ∘ σ = x := by
  obtain ⟨H,hk,hi,he⟩ := spinVector_cosets q s.bend
  rw [localOrbit_image,mem_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [← spinVector_image] at hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  let c := spinRep q z
  have hinj : Function.Injective (fun y : Fin 4 → ZMod q => y ∘ σ) := by
    intro y y' h
    funext j
    simpa using congrFun h (σ.symm j)
  have hm : spinMinus ∈ H := by
    have hu := he 1 spinMinus
    rw [inv_one,one_mul] at hu
    apply hu.mpr
    apply congrArg (reduceQuad q)
    apply spinForm_injective
    rw [← (spinWord_spec _).2,← (spinWord_spec _).2]
    exact spinAct_neg 1 _
  refine ⟨H,g⁻¹*c,hk,hm,?_,?_⟩
  · rw [localOrbit_image,card_image_of_injective _ hinj,hi]
  intro b
  rw [mul_inv_rev,mul_assoc,he,spinWord_mul]
  · simp; tauto

def spinSharp (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ)
    (p : ℕ × ℕ) (t : AddCircle (1:ℝ)) (g b : bkAppendixGroup) : ℂ :=
  let v := frame s (spinWord b ++ spinWord g) σ
  if T/100 < (v 0:ℝ) then fourier (-(shifted v p.1 p.2)) t else 0

theorem spin_right_coset (I : Finset ι) (J : Finset κ)
    (G : ι → bkAppendixGroup) (H : κ → bkAppendixGroup)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale)
    (D : BoxEnsemble) (p : ℕ × ℕ) (q : ℕ) [NeZero q]
    (x : Fin 4 → ZMod q) (hx : x ∈ localOrbit s σ q)
    (t : AddCircle (1:ℝ)) (i : ι) :
    let P := spinShell I J G H
    let W := (P.box s σ T scale hs D).window
    let f k := spinSharp s σ T p t (G i) (H k)
    ∃ (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S ∧ spinMinus ∈ S ∧ S.index = (localOrbit s σ q).card ∧
      P.rightSum s σ T scale hs D p (cosetWeightError s W p q x) t i =
        ((D.spatial p*scale:ℝ):ℂ) * ((∑ k ∈ J, if a⁻¹*H k ∈ S then f k else 0) -
          (S.index:ℝ)⁻¹ • (∑ k ∈ J, f k)) := by
  intro P W f
  obtain ⟨S,a,hS,hm,hi,he⟩ := spin_local_coset s σ q x hx (G i)
  refine ⟨S,a,hS,hm,hi,?_⟩
  rw [hi,WordShell.rightSum,Finset.smul_sum,← sum_sub_distrib,mul_sum]
  change (∑ k ∈ J, _) = _
  apply sum_congr rfl
  intro k _
  let v := frame s (spinWord (H k) ++ spinWord (G i)) σ
  let z := fourier (-(shifted v p.1 p.2)) t
  let r := P.sampleAt D p scale hs i k
  have hh : a⁻¹*H k ∈ S ↔ frameMod s W r q = x := he (H k)
  have hf : f k = if T/100 < (v 0:ℝ) then z else 0 := rfl
  change (if T/100 < (v 0:ℝ) then (cosetWeightError s W p q x r:ℂ)*z else 0) = _
  rw [hf,if_congr hh rfl rfl]
  have hr : (r.x,r.y) = p := rfl
  have hr' : r.weight = D.spatial p*scale := rfl
  have he' : localOrbit s W.labels q = localOrbit s σ q := rfl
  simp only [cosetWeightError,hr,hr',he',true_and,ite_true,Complex.real_smul]
  split_ifs <;> push_cast <;> ring

end Kontorovich.ApollonianLocalGlobal
