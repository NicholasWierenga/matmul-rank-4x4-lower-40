module

public import RegularCyclic40

@[expose] public section

/-! Defect rows with multiplication rank at most two give a forbidden family of supported lifts. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


namespace CyclicAction
variable (T : CyclicAction a η r)
variable {H : Submodule K (V K)} {q y z : I → K} {b d e l : V K}

def Fits (q : I → K) (b f : V K) (y : I → K) (d : V K) :=
  ∀ x : V K, ∃ C : M4 K,
    words a η x * y = a.toCoefficients.gamma C + (f ⬝ᵥ x) • q ∧
    ∀ t : V K, t ᵥ* C = T.P x (T.P t d + (f ⬝ᵥ t) • b)

theorem Fits.sub {T : CyclicAction a η r} (F : T.Fits q b f y d) (G : T.Fits q b g z e)
    (k : K) : T.Fits q b (f-k • g) (y-k • z) (d-k • e) := by
  intro x
  obtain ⟨C,hC,c⟩ := F x
  obtain ⟨D,hD,j⟩ := G x
  refine ⟨C-k • D,?_,?_⟩
  · rw [mul_sub,mul_smul_comm,hC,hD,map_sub,map_smul,smul_add,sub_dotProduct,
      smul_dotProduct,smul_eq_mul,sub_smul,mul_smul]
    abel
  intro t
  rw [vecMul_sub,vecMul_smul,c,j,← map_smul,← map_sub]
  apply congrArg (T.P x)
  rw [smul_add,map_sub,map_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_smul,mul_smul]
  abel

theorem Fits.adjusted {T : CyclicAction a η r} (F : T.Fits q b f y d)
    (k : K) : T.Fits q b f (y-k • T.w) (d-k • T.τ r) := by
  intro x
  obtain ⟨C,hC,c⟩ := F x
  obtain ⟨D,hD,j⟩ := T.base x
  refine ⟨C-k • D,?_,?_⟩
  · rw [mul_sub,mul_smul_comm,hC,hD,map_sub,map_smul]
    abel
  intro t
  rw [vecMul_sub,vecMul_smul,c,j,map_sub,map_smul,T.exchange t r,T.unit,
    sub_add_eq_add_sub,map_sub,map_smul,T.exchange x t]

theorem Fits.shift {T : CyclicAction a η r} (F : T.Fits q b f y d)
    (k : K) (hb : T.P x b = 0) (fx : f ⬝ᵥ x = 0) (matchAt : T.P x d = k • T.τ x) :
    ∃ w c, T.Fits q b f w c ∧ words a η x * w = 0 ∧ T.P x c = 0 := by
  have G := F.adjusted k
  have van : T.P x (d-k • T.τ r) = 0 := by
    rw [map_sub,map_smul,T.exchange x r,T.unit,matchAt,sub_self]
  refine ⟨_,_,G,?_,van⟩
  obtain ⟨C,hC,eq⟩ := G x
  have zero : C = 0 := by
    apply rowLinearEquiv.injective
    rw [map_zero,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro t
    rw [vecMulLinear_apply,eq,map_add,map_smul,T.commute x t,van,hb,map_zero,smul_zero,add_zero]
    rfl
  rw [hC,fx,zero_smul,zero,map_zero,add_zero]

theorem Fits.supported {T : CyclicAction a η r} (F : T.Fits q b f y d)
    (avoid : ∀ i, words a η x i = 0 → pts a η i ∈ H)
    (zero : words a η x * y = 0) :
    supportedLift a η f (directed a η H) q := by
  refine ⟨y,?_,?_⟩
  · intro i hi
    exact (mul_eq_zero.mp (congrFun zero i)).resolve_left (fun e => hi (avoid i e))
  intro u
  obtain ⟨C,hC,_⟩ := F u
  exact ⟨C,eq_sub_of_add_eq hC.symm⟩

end CyclicAction

variable {H : Submodule K (V K)} {q : I → K} {b : V K}

omit [Fintype I] in
theorem generic_vector [Infinite K] {ι : Type*} [Finite ι] (D : Submodule K (V K))
    (d : finrank K D = 2) (u : ι → V K) :
    ∃ x ∈ D, x ≠ 0 ∧ ∀ i, x ⬝ᵥ u i = 0 → u i ∈ coordinateOrthogonal D := by
  let J := {i | u i ∉ coordinateOrthogonal D}
  let L : (J ⊕ Unit) → Submodule K D :=
    Sum.elim (fun i => (((dotProductBilin K K).flip (u i.val)).domRestrict D).ker) (fun _ => ⊥)
  have proper : ∀ i, L i ≠ ⊤ := by
    rintro (i|i) h
    · apply i.property
      intro x hx
      exact h.ge (show (⟨x,hx⟩ : D) ∈ (⊤ : Submodule K D) from trivial)
    change (⊥ : Submodule K D) = ⊤ at h
    have := congrArg (fun Q : Submodule K D => finrank K Q) h
    rw [finrank_bot,finrank_top,d] at this
    contradiction
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L proper
  exact ⟨x.val,x.property,fun e => hx (Sum.inr ()) (show x = 0 from Subtype.ext e),
    fun i h => by_contra (fun no => hx (Sum.inl ⟨i,no⟩) h)⟩

theorem supportedLift.forced (out : q ∉ a.toCoefficients.gamma.range)
    (lift : supportedLift a η f (directed a η H) q) : f ∈ H := by
  by_contra outside
  obtain ⟨v,nz,off⟩ := separate_row _ f outside
  obtain ⟨y,hy,eq⟩ := lift
  have zero : words a η v * y = 0 := by
    funext i
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases h : pts a η i ∈ H
    · rw [words_apply,dotProduct_comm,off _ h,zero_mul]
    rw [hy i h,mul_zero]
  have mem := eq v
  rw [zero,zero_sub,Submodule.neg_mem_iff,Submodule.smul_mem_iff _ nz] at mem
  exact out mem

omit [Fintype I] in
theorem line_plus {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (M : Submodule K E) (dim : finrank K M = 2)
    {u v : E} (hu : u ∈ M) (un : u ≠ 0) (hv : v ∈ M)
    (out : v ∉ Submodule.span K {u}) (z : E) (hz : z ∈ M) :
    ∃ k l : K, k • u + l • v = z := by
  have eq := Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
    (by rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton un,dim])
  obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp (eq.ge hz)
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨l,rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨_,_,h⟩

namespace CyclicAction
variable [IsAlgClosed K] (T : CyclicAction a η r) {q : I → K} {b : V K}

theorem one_kernel (rect : RectBound K 3 33) (A : Data a η S 3)
    (out : q ∉ a.toCoefficients.gamma.range) (coords : Coordinates T.toFullAction q b)
    (bad : ¬ Function.Injective (T.P.flip b)) :
    finrank K (T.P.flip b).ker = 1 := by
  have ne : (T.P.flip b).ker ≠ ⊥ := mt LinearMap.ker_eq_bot.mp bad
  apply le_antisymm _ (Submodule.one_le_finrank_iff.mpr ne)
  by_contra! high
  obtain ⟨D,sub,st,dim⟩ := invariant_two T.product T.product_comm _ (T.ker_stable b) high
  let H := coordinateOrthogonal D
  have dh : finrank K H = 2 := by unfold H;rw [finrank_coordinateOrthogonal,Fintype.card_fin,dim]
  obtain ⟨x,hx,xn,avoid⟩ := generic_vector D dim (pts a η)
  have pick (i) (h : words a η x i = 0) : pts a η i ∈ H := avoid i (by rwa [words_apply] at h)
  have kill : T.P x b = 0 := sub hx
  have larger : ¬ coordinateHyperplane x ≤ H := by
    intro le
    have bound := Submodule.finrank_mono le
    have := hyper_dim x xn
    omega
  obtain ⟨g,hg,go⟩ := Set.not_subset.mp larger
  have gx := (dotProduct_comm g x).trans hg
  obtain ⟨z,e,fit⟩ := coords g
  have G : T.Fits q b g z e := fit
  have far : T.P x e ∉ Submodule.span K {T.τ x} := by
    intro mem
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp mem
    obtain ⟨w,c,W,zero,_⟩ := G.shift k kill gx hk.symm
    exact go ((W.supported pick zero).forced out)
  have non : T.τ x ≠ 0 := (map_ne_zero_iff T.τ T.τ.injective).mpr xn
  let N := D.map T.τ.toLinearMap
  have dn : finrank K N = 2 := (LinearEquiv.finrank_map_eq T.τ D).trans dim
  apply no_plane_lifts rect A out dh
  intro f hf
  obtain ⟨y,d,hit⟩ := coords f
  have F : T.Fits q b f y d := hit
  obtain ⟨k,l,eq⟩ := line_plus N dn ⟨x,hx,rfl⟩ non (T.inside st hx e) far _ (T.inside st hx d)
  have fx : f ⬝ᵥ x = 0 := (dotProduct_comm f x).trans (hf _ hx)
  have fg : (f - l • g) ⬝ᵥ x = 0 := by rw [sub_dotProduct,smul_dotProduct,gx,fx,smul_zero,sub_zero]
  have val : T.P x (d - l • e) = k • T.τ x := by rw [map_sub,map_smul,← eq,add_sub_cancel_right];rfl
  obtain ⟨w,c,W,zero,_⟩ := (F.sub G l).shift k kill fg val
  have lit := W.supported pick zero
  have off : f - l • g ∈ H := lit.forced out
  have lz : l = 0 := by
    by_contra ln
    exact go ((Submodule.smul_mem_iff _ ln).mp ((H.sub_mem_iff_right hf).mp off))
  rwa [lz,zero_smul,sub_zero] at lit

end CyclicAction

end
end Length39.Three

#print axioms Length39.Three.CyclicAction.one_kernel

