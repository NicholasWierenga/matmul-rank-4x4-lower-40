module

public import RegularEdge40

@[expose] public section

/-! The defect forms fill the three-dimensional space. This forces a rank-three
form into a space whose members have rank at most two. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


namespace Edge
variable (E : Edge a η r)

def pencil : V K →ₗ[K] V K →ₗ[K] Dual K (V K) where
  toFun f := - E.h.smulRight (dotProductBilin K K f) - (dotProductBilin K K f).smulRight E.h
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro t
    change -(E.h x * ((f+g) ⬝ᵥ t)) - ((f+g) ⬝ᵥ x) * E.h t =
      (-(E.h x * (f ⬝ᵥ t)) - (f ⬝ᵥ x) * E.h t) +
      (-(E.h x * (g ⬝ᵥ t)) - (g ⬝ᵥ x) * E.h t)
    rw [add_dotProduct,add_dotProduct]
    ring
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro t
    change -(E.h x * ((c • f) ⬝ᵥ t)) - ((c • f) ⬝ᵥ x) * E.h t =
      c * (-(E.h x * (f ⬝ᵥ t)) - (f ⬝ᵥ x) * E.h t)
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring

theorem pencil_action (f x t : V K) :
    E.pencil f x t = -((f ⬝ᵥ t) * E.h x + (f ⬝ᵥ x) * E.h t) := by
  change -(E.h x * (f ⬝ᵥ t)) - (f ⬝ᵥ x) * E.h t = _
  ring

theorem pencil_inj [CharZero K] : Function.Injective E.pencil := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨p,hp⟩ := E.active
  change E.h p ≠ 0 at hp
  have eq (t) : (f ⬝ᵥ t) * E.h p + (f ⬝ᵥ p) * E.h t = 0 := by
    apply neg_eq_zero.mp
    rw [← E.pencil_action,hf]
    rfl
  have zero : f ⬝ᵥ p = 0 := by
    apply (mul_eq_zero.mp (show (f ⬝ᵥ p) * E.h p = 0 from ?_)).resolve_right hp
    exact (mul_eq_zero.mp (show 2 * ((f ⬝ᵥ p) * E.h p) = 0 by rw [two_mul];exact eq p)).resolve_left
      two_ne_zero
  apply dotProduct_eq_zero_iff.mp
  intro t
  have e := eq t
  rw [zero,zero_mul,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right hp

theorem pencil_into : E.kernel.map E.pencil ≤ (E.P E.v).ker.map E.bil := by
  rintro _ ⟨f,hf,rfl⟩
  by_cases fn : f = 0
  · rw [fn,map_zero];exact Submodule.zero_mem _
  obtain ⟨y,d,F,off,zero⟩ := E.carry f hf
  refine ⟨d,zero,?_⟩
  exact LinearMap.ext fun x => LinearMap.ext fun t =>
    (E.identity fn F off x t).trans (E.pencil_action _ _ _).symm

theorem kernel_bound : finrank K (E.P E.v).ker ≤ 3 := by
  have mem : E.P E.v (E.τ r) = E.τ E.v := by
    rw [E.exchange,E.unit]
  have nz := (map_ne_zero_iff E.τ E.τ.injective).mpr E.vn
  have pos := Submodule.one_le_finrank_iff.mpr ((E.P E.v).range.ne_bot_iff.mpr ⟨_,⟨_,mem⟩,nz⟩)
  have d := (E.P E.v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  omega


end Edge

omit [Fintype I] in
theorem equality_in_three {Y : Type*} [AddCommGroup Y] [Module K Y]
    (F G : V K →ₗ[K] Y) (L M : Submodule K (V K)) (inj : Function.Injective F)
    (dl : finrank K L = 3) (dm : finrank K M ≤ 3) (sub : L.map F ≤ M.map G) :
    (∀ d ∈ M, ∃ v ∈ L, F v = G d) ∧ (∀ d ∈ M, G d = 0 → d = 0) := by
  have dim : finrank K (L.map F) = 3 :=
    (Submodule.equivMapOfInjective F inj L).finrank_eq.symm.trans dl
  have bound := (Submodule.finrank_map_le G M).trans dm
  have same := Submodule.eq_of_le_of_finrank_le sub (bound.trans_eq dim.symm)
  have rank := count_kernel G M
  rw [← same,dim] at rank
  have size := (show ∀ x y : ℕ, 3+x=y → y ≤ 3 → x=0 by omega) _ _ rank dm
  have bot := Submodule.finrank_eq_zero.mp size
  exact ⟨fun d hd => same.ge ⟨d,hd,rfl⟩,fun d hd hz => bot.le ⟨hd,hz⟩⟩

namespace Edge
variable (E : Edge a η r)

theorem fills [CharZero K] :
    (∀ d ∈ (E.P E.v).ker, ∃ f ∈ E.kernel, E.pencil f = E.bil d) ∧
    (∀ d ∈ (E.P E.v).ker, E.bil d = 0 → d = 0) :=
  equality_in_three (Y:=V K →ₗ[K] Dual K (V K))
    E.pencil E.bil E.kernel (E.P E.v).ker E.pencil_inj E.dim E.kernel_bound E.pencil_into

end Edge

namespace Edge
variable (E : Edge a η r) [CharZero K]

theorem rank_obstruction (f : V K) (same : E.pencil f = E.bil E.b) (x : V K)
    (fx : f ⬝ᵥ x = 0) (hx : E.h x = 0) : E.P x E.b = 0 := by
  have kill (t : V K) : E.l (E.P t (E.P x E.b)) = 0 := by
    change E.bil E.b x t = 0
    rw [← same,E.pencil_action,hx,fx,zero_mul,mul_zero,zero_add,neg_zero]
  apply E.fills.2
  · have bv : E.P E.v E.b = 0 := E.line.ge (Submodule.mem_span_singleton_self _)
    change E.P E.v (E.P x E.b) = 0
    rw [E.commute,bv,map_zero]
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro t
  change E.l (E.P t (E.P y (E.P x E.b))) = 0
  rw [← E.multiplied t y,kill]

include E in
theorem impossible : False := by
  have bv : E.b ∈ (E.P E.v).ker := E.line.ge (Submodule.mem_span_singleton_self _)
  obtain ⟨f,hf,same⟩ := E.fills.1 E.b bv
  have sub : coordinateHyperplane f ⊓ E.h.ker ≤ (E.P.flip E.b).ker :=
    fun x h => E.rank_obstruction f same x h.1 h.2
  have upper := Submodule.finrank_mono sub
  rw [E.line,finrank_span_singleton E.vn] at upper
  have low (l : Dual K (V K)) : 3 ≤ finrank K l.ker := by
    have cap := l.range.finrank_le
    rw [finrank_self] at cap
    have rank := l.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at rank
    omega
  have first : 3 ≤ finrank K (coordinateHyperplane f) := low _
  have second := low E.h
  have bound := (coordinateHyperplane f ⊔ E.h.ker).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at bound
  have cost := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane f) E.h.ker
  exact (show ∀ a b c d : ℕ, a+b=c+d → a ≤ 4 → b ≤ 1 → 3 ≤ c → 3 ≤ d → False
    by omega) _ _ _ _ cost bound upper first second

end Edge

theorem RegularCase.impossible [IsAlgClosed K] [CharZero K] (A : RegularCase a η S)
    (rect : RectBound K 3 33) (gen : Polar.Generic a η) : False := by
  obtain ⟨_,⟨E⟩⟩ := A.edge rect gen
  exact E.impossible

end
end Length39.Three

#print axioms Length39.Three.RegularCase.impossible

