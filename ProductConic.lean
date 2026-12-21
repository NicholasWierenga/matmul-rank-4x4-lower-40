module

public import WeightedGrowth
public import Parametrize

@[expose] public section

/-! A three-dimensional word space multiplying a ten-dimensional
second conductor into twelve dimensions must be parametrized by
quadratics. The resulting product is a weighted polynomial code. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Rank38

variable (M Z B : Submodule K (I → K))

theorem point_overlap (u : I → Three K) (T : Three K →ₗ[K] I → K)
    (inj : Function.Injective T) (valT : ∀ a i, T a i = a ⬝ᵥ u i)
    (hz : finrank K Z = 10) (hb : finrank K B = 12)
    (eq : T.range*Z = B) (nz : ∀ x ∈ T.range, ∀ y ∈ Z, x*y = 0 → x = 0 ∨ y = 0) :
    meetAll u := by
  intro a b ha hb'
  let L (x : Three K) := Z.map (times (T x))
  have size (x : Three K) (hx : x ≠ 0) : finrank K (L x) = 10 := by
    have hn : T x ≠ 0 := fun e => hx (inj (e.trans (map_zero T).symm))
    have hi : Function.Injective ((times (T x)).domRestrict Z) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y he
      exact Subtype.ext ((nz _ ⟨x,rfl⟩ _ y.property he).resolve_left hn)
    unfold L
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi,hz]
  have sub (x) : L x ≤ B := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← eq]
    exact Submodule.mul_mem_mul ⟨x,rfl⟩ hy
  have hn : L a ⊓ L b ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L b)
    have le := Submodule.finrank_mono (sup_le (sub a) (sub b))
    rw [e,finrank_bot,size a ha,size b hb'] at h
    omega
  obtain ⟨x,hx,h0⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
  have hp (y) (hy : x ∈ L y) : y ⬝ᵥ u i ≠ 0 := by
    obtain ⟨z,_,he⟩ := hy
    intro hv
    apply hi
    rw [← he]
    change T y i * z i = 0
    rw [valT,hv,zero_mul]
  exact ⟨i,hp a hx.1,hp b hx.2⟩

omit [Fintype I] in
theorem active_before (eq : M*Z = B) (i : I) (hi : active B i) : active Z i := by
  by_contra h
  have sub : M*Z ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x _ z hz
    change x i * z i = 0
    exact mul_eq_zero_of_right _ (by_contra fun hn => h ⟨_,hz,hn⟩)
  obtain ⟨x,hx,hn⟩ := hi
  rw [eq] at sub
  exact hn (sub hx)

theorem product_conic [Infinite K] (u : I → Three K) (T : Three K →ₗ[K] I → K)
    (inj : Function.Injective T) (valT : ∀ a i, T a i = a ⬝ᵥ u i)
    (nz : ∀ i, u i ≠ 0) (dist : distinctDirections u) (one : (1 : I → K) ∈ T.range)
    (count : 2 ≤ Fintype.card I) (hz : finrank K Z = 10) (hb : finrank K B = 12)
    (eq : T.range*Z = B) (live : ∀ i, active B i)
    (no : ∀ x ∈ T.range, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0) :
    ∃ t w : I → K, Function.Injective t ∧ (∀ i, w i ≠ 0) ∧ onConic u t ∧ carries t w B := by
  have sub : Z ≤ B := by rw [← eq]; exact le_mul_of_one_mem _ _ one
  have hn := fun x hx y (hy : y ∈ Z) => no x hx y (sub hy)
  have none (A : Set I) (ha : A.ncard ≤ 6) : ¬ detects u A := by
    intro off
    have h := strict_second _ _ ha off T inj valT one Z (by omega)
      (fun i _ => active_before _ _ _ eq i (live i)) hn
      (fun x hx y hy => no x hx y (eq.le hy))
    rw [eq] at h
    omega
  have meet := point_overlap Z B u T inj valT hz hb eq hn
  obtain ⟨t,ht,hc⟩ := parametrize u meet nz dist none
  have rows (φ : Three K →ₗ[K] K) : (fun i => φ (u i)) ∈ T.range := by
    let a := (dotProductEquiv K (Fin 3)).symm φ
    refine ⟨a,?_⟩
    funext i
    rw [valT]
    exact DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) _
  obtain ⟨w,hw,m0,m1,m2⟩ := conic_weights _ _ u hc rows
  obtain ⟨f,hf,rep⟩ := weighted_growth t w _ _ _ ht hw m0 m1 m2 hz hb eq.le no count live
  exact ⟨t,f,ht,hf,hc,rep⟩

end
end Rank39
