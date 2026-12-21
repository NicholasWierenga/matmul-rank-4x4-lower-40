module

public import ConicPolar

@[expose] public section

/-! A linear reading of a family of vectors, with quadratic values
on a detecting subset, has rank at least six. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

omit [Fintype I] in
theorem detector_size (p : I → P3 K) (A : Set I) (detect : detects p A)
    (z : I → K) (live : ∀ i ∈ A, z i ≠ 0)
    (T : I → X) (F : P3 K → P3 K →ₗ[K] Dual K X)
    (eval : ∀ x y i, F x y (T i) = z i * ((x ⬝ᵥ p i) * (y ⬝ᵥ p i)))
    (S : Submodule K X) (hs : ∀ u v, F u v ∈ S.dualAnnihilator) :
    finrank K S + 6 ≤ finrank K X := by
  obtain ⟨r,rn⟩ := exists_ne (0 : P3 K)
  obtain ⟨i,hi,l⟩ := detects_sep p A detect r rn
  let p₀ := p i
  let W := (dotProductBilin K K p₀).ker
  have dim : 2 ≤ finrank K W := by
    have t := (dotProductBilin K K p₀).finrank_range_add_finrank_ker
    have d := (dotProductBilin K K p₀).range.finrank_le
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at t
    rw [finrank_self] at d
    unfold W
    omega
  obtain ⟨x,hx,y,hy,ind⟩ := independent_in W dim
  obtain ⟨q,hq⟩ := reads_independent p A detect _ _ ind
  let G := (F x).comp (LinearMap.fst K (P3 K) (P3 K)) -
    (F y).comp (LinearMap.snd K (P3 K) (P3 K))
  let H := (dotProductBilin K K q).comp ((LinearMap.fst K (P3 K) (P3 K)).comp G.ker.subtype)
  have ge (a b : P3 K) (j : I) : G (a,b) (T j) =
      z j * ((x ⬝ᵥ p j)*(a ⬝ᵥ p j)-(y ⬝ᵥ p j)*(b ⬝ᵥ p j)) := by
    change F x a (T j) - F y b (T j) = _
    rw [eval,eval,mul_sub]
  have inj : Function.Injective H := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨a,b⟩,hab⟩ h
    have h1 (j : I) (hj : j ∈ A) :
        (x ⬝ᵥ p j)*(a ⬝ᵥ p j) = (y ⬝ᵥ p j)*(b ⬝ᵥ p j) := by
      have e : G (a,b) (T j) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hab) _
      rw [ge] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (live j hj))
    have aq : a ⬝ᵥ q = 0 := (dotProduct_comm a q).trans h
    have b0 := hq a b h1 aq
    exact Subtype.ext (Prod.ext b0.1 b0.2)
  have low : 5 ≤ finrank K G.range := by
    have hi := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_self] at hi
    have he := G.finrank_range_add_finrank_ker
    rw [finrank_prod,show finrank K (P3 K) = 3 by simp [P3]] at he
    omega
  have extra : F r r ∉ G.range := by
    rintro ⟨⟨a,b⟩,h⟩
    have e := ge a b i
    have ax : x ⬝ᵥ p i = 0 := (dotProduct_comm x _).trans hx
    have by' : y ⬝ᵥ p i = 0 := (dotProduct_comm y _).trans hy
    rw [h,eval,ax,by',zero_mul,zero_mul,sub_self,mul_zero] at e
    exact mul_ne_zero (live i hi) (mul_ne_zero l l) e
  have sub : G.range ⊔ Submodule.span K {F r r} ≤ S.dualAnnihilator := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (hs _ _))
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Submodule.sub_mem _ (hs x a) (hs y b)
  have lo := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton extra] at lo
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  omega

end
end Square39
