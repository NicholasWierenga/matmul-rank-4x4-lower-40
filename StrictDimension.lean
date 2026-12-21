module

public import Rank36

@[expose] public section

/-! Count the loss from the common kernel after projection away from the
normalizing line. The argument applies to both physical test spaces. -/
namespace Projection44
open MMRank Module
noncomputable section

variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

private theorem counting {p s h t i j k l : ℕ}
    (small : k < p) (ht : 4*p + 3*h ≤ t) (hq : i + 3*t ≤ 3*s)
    (hk : j ≤ k) (hd : i + j + l = 4*p) (hl : l ≤ h) :
    15*p + 1 + 8*h ≤ 3*s := by omega

def lineKernel (η : V K) (S : Submodule K (X →ₗ[K] V K)) :=
  ⨅ q : S, (Submodule.span K {η}).comap q.val

omit [FiniteDimensional K X] in
theorem lineKernel_iff (η : V K) (S : Submodule K (X →ₗ[K] V K)) (x : X) :
    x ∈ lineKernel η S ↔ ∀ q ∈ S, q x ∈ Submodule.span K {η} := by
  rw [lineKernel,Submodule.mem_iInf]
  exact ⟨fun h q hq => h ⟨q,hq⟩,fun h q => h q.val q.property⟩

theorem strict_dimension (p : ℕ) (hX : finrank K X = 4*p) (hY : finrank K Y = 4*p)
    (b : Y →ₗ[K] X →ₗ[K] K) (hb : Function.Injective b)
    (H : Submodule K Y) (S : Submodule K (X →ₗ[K] V K)) (η : V K) (hη : η ≠ 0)
    (hline : ∀ y, separableMap b η y ∈ S)
    (hall : ∀ y ∈ H, ∀ θ : V K, separableMap b θ y ∈ S)
    (small : finrank K (lineKernel η S) < p) :
    15*p + 1 + 8 * finrank K H ≤ 3 * finrank K S := by
  let _ : AddCommGroup S := Submodule.addCommGroup (R := K) (M := X →ₗ[K] V K) S
  let L := Submodule.span K {η}
  let trH := (b.comp H.subtype).flip
  let T : Submodule K (X →ₗ[K] V K) :=
    S ⊓ ⨅ x : trH.ker, L.comap (LinearMap.applyₗ x.val)
  have line (y : Y) : separableMap b η y ∈ T := by
    refine ⟨hline y,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    exact L.smul_mem (b y x.val) (Submodule.subset_span (Set.mem_singleton η))
  have all (y : Y) (hy : y ∈ H) (θ : V K) : separableMap b θ y ∈ T := by
    refine ⟨hall y hy θ,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    have hz : b y x.val = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) ⟨y,hy⟩
    change b y x.val • θ ∈ L
    rw [hz,zero_smul]
    exact L.zero_mem
  have td := finrank_le_of_separable_maps_and_line b hb H T η hη line all
  rw [hY,Fintype.card_fin] at td
  let U := T.comap S.subtype
  have du : finrank K U = finrank K T := by
    rw [← Submodule.finrank_map_subtype_eq S U]
    have he : U.map S.subtype = T := by
      rw [show U = T.comap S.subtype from rfl,Submodule.map_comap_eq,
        Submodule.range_subtype,inf_eq_right.mpr (show T ≤ S from inf_le_left)]
    rw [he]
  let q : trH.ker →ₗ[K] S →ₗ[K] ((V K) ⧸ L) :=
    { toFun x := L.mkQ.comp ((LinearMap.applyₗ x.val).comp S.subtype)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have kill : ∀ A : q.range, U ≤ A.val.ker := by
    rintro ⟨_,x,rfl⟩ t ht
    change L.mkQ (t.val x.val) = 0
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    have hm : t.val ∈ T := ht
    exact (Submodule.mem_iInf _).mp hm.2 x
  let _ : AddCommGroup q.range := Submodule.addCommGroup (R := K)
    (M := S →ₗ[K] ((V K) ⧸ L)) q.range
  have hc := finrank_le_annihilator_capacity (K := K) (V := ↥S) (W := (V K) ⧸ L)
    (Z := ↥q.range) U ⊤ q.range.subtype q.range.subtype_injective (fun _ => le_top) kill
  have hL : finrank K ((V K) ⧸ L) = 3 := by
    rw [Submodule.finrank_quotient,show finrank K L = 1 from finrank_span_singleton hη]
    simp [V]
  rw [finrank_top,hL,du] at hc
  have hle : q.ker.map trH.ker.subtype ≤ lineKernel η S := by
    rintro _ ⟨x,hx,rfl⟩
    apply (lineKernel_iff _ _ _).mpr
    intro a ha
    exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun
      (LinearMap.mem_ker.mp hx) ⟨a,ha⟩)
  have hker := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq] at hker
  have qd := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥trH.ker)
    (V₂ := S →ₗ[K] ((V K) ⧸ L)) q
  have hd := trH.finrank_range_add_finrank_ker
  have hl := trH.range.finrank_le
  rw [Module.finrank_linearMap,finrank_self,mul_one] at hl
  have ht : finrank K T ≤ finrank K S := Submodule.finrank_mono inf_le_left
  have he : finrank K S - finrank K T + finrank K T = finrank K S := Nat.sub_add_cancel ht
  have hc' := Nat.add_le_add_right hc (finrank K T * 3)
  rw [← Nat.add_mul,he] at hc'
  rw [Nat.mul_comm _ 3,Nat.mul_comm _ 3] at hc'
  rw [hX,Nat.add_comm] at hd
  exact counting small td hc' hker (by rw [qd]; exact hd) hl

end
end Projection44
