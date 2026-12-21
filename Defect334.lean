module

public import Cases334

@[expose] public section

/-! A large kernel of symmetrizer evaluation forces an extra vanishing
on the second-conductor side. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section

variable {K : Type*} [Field K]

theorem extend_single (u : P K) (un : u ≠ 0) :
    ∃ v w : P K, ∀ Q : Submodule K (P K), u ∈ Q → v ∈ Q → w ∈ Q → Q = ⊤ := by
  let U := Submodule.span K {u}
  have h : finrank K U = 1 := finrank_span_singleton un
  have pn : finrank K (P K) = 3 := by simp [P]
  have proper : ¬ (⊤ : Submodule K (P K)) ≤ U := by
    intro le
    have d := Submodule.finrank_mono le
    rw [finrank_top,pn,h] at d
    omega
  obtain ⟨v,_,vn⟩ := Set.not_subset.mp proper
  let V := U ⊔ Submodule.span K {v}
  have hv : finrank K V = 2 := by
    unfold V
    rw [Submodule.finrank_sup_span_singleton vn,h]
  have pt : ¬ (⊤ : Submodule K (P K)) ≤ V := by
    intro le
    have d := Submodule.finrank_mono le
    rw [finrank_top,pn,hv] at d
    omega
  obtain ⟨w,_,wn⟩ := Set.not_subset.mp pt
  refine ⟨v,w,?_⟩
  intro Q hu hv' hw
  have top : V ⊔ Submodule.span K {w} = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Submodule.finrank_sup_span_singleton wn,hv,pn])
  apply top_unique
  rw [← top]
  exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv'))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)

section
variable {A F : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  (B : A →ₗ[K] P K →ₗ[K] S K →ₗ[K] F)

def defect (L : Submodule K (S K)) (v w : P K) :
    A →ₗ[K] (L × L) →ₗ[K] F where
  toFun z := ((B z v).domRestrict L).comp (LinearMap.snd K L L) -
    ((B z w).domRestrict L).comp (LinearMap.fst K L L)
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro p
    change B (a+b) v p.2.val - B (a+b) w p.1.val =
      (B a v p.2.val - B a w p.1.val) + (B b v p.2.val - B b w p.1.val)
    simp only [map_add,LinearMap.add_apply]
    abel
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro p
    change B (c • a) v p.2.val - B (c • a) w p.1.val =
      c • (B a v p.2.val - B a w p.1.val)
    simp only [map_smul,LinearMap.smul_apply,smul_sub]

omit [FiniteDimensional K A] in
theorem blocked_cap (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (da : 3 ≤ finrank K A) (df : finrank K F = 2) (u : P K) (un : u ≠ 0) :
    finrank K (blocked B u) ≤ 2 := by
  have inj : Function.Injective (B.flip u) := by
    intro x y e
    apply sub_eq_zero.mp
    exact (nz (x-y) u (by rw [map_sub,LinearMap.sub_apply];exact sub_eq_zero.mpr e)).resolve_right un
  have hi := finrank_le_annihilator_capacity (blocked B u) ⊤ (B.flip u) inj
    (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
  rw [finrank_top,df,show finrank K (S K) = 4 by simp [S]] at hi
  omega

theorem large_lift (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
    (da : 3 ≤ finrank K A) (df : finrank K F = 2) (u : P K) (un : u ≠ 0)
    (Y : Submodule K (P K →ₗ[K] S K)) (hy : Y ≤ jointSymmetrizer B)
    (yu : ∀ C ∈ Y, C u = 0) (dy : 3 ≤ finrank K Y) :
    finrank K (blocked B u) = 2 ∧ ∃ X : Submodule K A,
      finrank K A ≤ finrank K X + 2 ∧ ∀ z ∈ X, ∀ v, blocked B u ≤ (B z v).ker := by
  obtain ⟨v,w,top⟩ := extend_single u un
  let L := blocked B u
  have into (C : Y) (t : P K) : C.val t ∈ L :=
    range_blocked (hy C.property) (yu _ C.property) ⟨t,rfl⟩
  let T : Y →ₗ[K] (L × L) :=
    { toFun C := (⟨C.val v,into C v⟩,⟨C.val w,into C w⟩)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have inj : Function.Injective T := by
    intro C D e
    have ev : C.val v = D.val v := congrArg (fun p : L × L => p.1.val) e
    have ew : C.val w = D.val w := congrArg (fun p : L × L => p.2.val) e
    have ker : (C.val - D.val).ker = ⊤ := top _
      (by rw [LinearMap.mem_ker,LinearMap.sub_apply,yu _ C.property,yu _ D.property,sub_self])
      (by rw [LinearMap.mem_ker,LinearMap.sub_apply,ev,sub_self])
      (by rw [LinearMap.mem_ker,LinearMap.sub_apply,ew,sub_self])
    exact Subtype.ext (sub_eq_zero.mp (LinearMap.ker_eq_top.mp ker))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod] at d
  have le : finrank K L ≤ 2 := blocked_cap B nz da df u un
  have eq : finrank K L = 2 := by omega
  let G := defect B L v w
  have kill (g : G.range) : T.range ≤ g.val.ker := by
    obtain ⟨_,z,rfl⟩ := g
    rintro _ ⟨C,rfl⟩
    exact sub_eq_zero.mpr (hy C.property z v w)
  let _ : AddCommGroup G.range :=
    Submodule.addCommGroup (R := K) (M := (L × L) →ₗ[K] F) _
  have cap := finrank_le_annihilator_capacity (K := K) (V := L × L) (W := F) (Z := ↥G.range)
    T.range ⊤ G.range.subtype G.range.subtype_injective (fun _ => le_top) kill
  rw [finrank_top,Module.finrank_prod,LinearMap.finrank_range_of_inj inj,eq,df] at cap
  have h := G.finrank_range_add_finrank_ker
  refine ⟨eq,G.ker,by omega,?_⟩
  intro z hz t x hx
  have ev := DFunLike.congr_fun (LinearMap.mem_ker.mp hz : G z = 0) (0,⟨x,hx⟩)
  have ew := DFunLike.congr_fun (LinearMap.mem_ker.mp hz : G z = 0) (⟨x,hx⟩,0)
  change B z v x - B z w 0 = 0 at ev
  change B z v 0 - B z w x = 0 at ew
  rw [map_zero,sub_zero] at ev
  rw [map_zero,zero_sub,neg_eq_zero] at ew
  have ker := top ((B z).flip x).ker (mem_blocked.mp hx z) ev ew
  have ht : t ∈ ((B z).flip x).ker := by rw [ker];trivial
  exact ht

end

end
end Rank334

#print axioms Rank334.large_lift

