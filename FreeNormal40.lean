module

public import Strip40

@[expose] public section

/-! A generic normal cuts the physical space injectively. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable (H : Submodule K (M4 K))

theorem strip_bound (cap : rowCap H) (s : V K) (sn : s ≠ 0)
    (mem : ∀ x, vecMulVec x s ∈ H) : finrank K H ≤ 4 := by
  let L : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip s
  have hi : Function.Injective L :=
    assembled_inj (fun _ => s) (fun _ => sn)
  have le : H ≤ L.range := by
    intro C hc
    let N := Submodule.span K {s}
    let h : V K →ₗ[K] (V K ⧸ N) := N.mkQ.comp C.vecMulLinear
    have hd : finrank K (V K ⧸ N) < finrank K (V K) := by
      have e := N.finrank_quotient_add_finrank
      rw [show finrank K N = 1 from finrank_span_singleton sn] at e
      omega
    obtain ⟨u,hu,un⟩ := h.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt hd)
    have us : u ᵥ* C ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp (LinearMap.mem_ker.mp hu)
    obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp us
    obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ un
    have val : u ᵥ* L (c • r) = u ᵥ* C := by
      change u ᵥ* vecMulVec (c • r) s = _
      rw [vecMul_vecMulVec,dotProduct_smul,dotProduct_comm u r,hr,smul_eq_mul,mul_one,ec]
    have vanished (x : V K) (hx : u ⬝ᵥ x = 0) : u ᵥ* L x = 0 := by
      change u ᵥ* vecMulVec x s = _
      rw [vecMul_vecMulVec,hx,zero_smul]
    have he : u ᵥ* (C - L (c • r)) = 0 := by rw [vecMul_sub,val,sub_self]
    obtain ⟨x,hx⟩ := exhausted H cap un L hi mem vanished (H.sub_mem hc (mem _)) he
    exact ⟨x+c • r,by rw [map_add,hx]; exact sub_add_cancel C (L (c • r))⟩
  have dim := Submodule.finrank_mono le
  rwa [LinearMap.finrank_range_of_inj hi,show finrank K (V K) = 4 by simp [V]] at dim

def isFree (f : V K) : Prop := ∀ s : V K, vecMulVec f s ∈ H → s = 0

theorem exists_free (cap : rowCap H) (high : 5 ≤ finrank K H) :
    ∃ f, isFree H f := by
  by_contra! h
  obtain ⟨u,un,hu⟩ := whole_strip H cap (by
    intro f
    have hf := h f
    unfold isFree at hf
    push Not at hf
    obtain ⟨s,hs,sn⟩ := hf
    exact ⟨s,sn,hs⟩)
  have := strip_bound H cap u un hu
  omega

def liftedPair : V K →ₗ[K] V K →ₗ[K] (M4 K ⧸ H) where
  toFun f := H.mkQ.comp (vecMulVecBilin K K f)
  map_add' := by
    intro f g
    rw [map_add,LinearMap.comp_add]
  map_smul' := by
    intro c f
    rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

theorem free_open : OpenLine K {f | isFree H f} := by
  have eq : {f | isFree H f} = {f | finrank K (liftedPair H f).ker ≤ 0} := by
    ext f
    change isFree H f ↔ finrank K (liftedPair H f).ker ≤ 0
    rw [Nat.le_zero,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot']
    exact ⟨fun h s e => h s ((Submodule.Quotient.mk_eq_zero H).mp e),
           fun h s hs => h s ((Submodule.Quotient.mk_eq_zero H).mpr hs)⟩
  rw [eq]
  exact kernel_open _ _

end
end Length39.Small

#print axioms Length39.Small.exists_free
#print axioms Length39.Small.free_open
