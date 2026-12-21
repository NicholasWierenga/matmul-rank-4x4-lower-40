module

public import NoLine334
public import Kill334

@[expose] public section

/-! When the parameter space has dimension four, two independent
arguments cannot share a two-plane in their blocked spaces. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K A F : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  (B : A →ₗ[K] P K →ₗ[K] S K →ₗ[K] F)
  (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
  (da : finrank K A = 4) (df : finrank K F = 2)

include nz da df in
theorem no_common_plane (L : Submodule K (S K)) (dl : 2 ≤ finrank K L)
    (W : Submodule K (P K)) (dw : 2 ≤ finrank K W)
    (kill : ∀ z, ∀ u ∈ W, L ≤ (B z u).ker) : False := by
  let V : Submodule K (S K →ₗ[K] F) := ⨅ y : L, (LinearMap.applyₗ y.val).ker
  let _ : AddCommGroup V := Submodule.addCommGroup (R := K) (M := S K →ₗ[K] F) _
  have dv : finrank K V ≤ 4 := by
    have h := finrank_le_annihilator_capacity (K := K) (V := S K) (W := F) (Z := ↥V)
      L ⊤ V.subtype V.subtype_injective (fun _ => le_top)
      (fun g y hy => (Submodule.mem_iInf _).mp g.property ⟨y,hy⟩)
    rw [finrank_top,df,show finrank K (S K) = 4 by simp [S]] at h
    omega
  have into (z : A) (u : W) : B z u.val ∈ V :=
    (Submodule.mem_iInf _).mpr fun y => kill z u.val u.property y.property
  let G : A →ₗ[K] W →ₗ[K] V :=
    { toFun z := ((B z).domRestrict W).codRestrict V (into z)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_add B z w) u.val
      map_smul' := by
        intro c z
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_smul B c z) u.val }
  have gn (z : A) (u : W) (h : G z u = 0) : z = 0 ∨ u = 0 := by
    rcases nz z u.val (congrArg Subtype.val h) with e | e
    · exact Or.inl e
    · exact Or.inr (Subtype.ext e)
  let _ : Nontrivial W := finrank_pos_iff.mp (by omega : 0 < finrank K W)
  obtain ⟨u,un⟩ := exists_ne (0 : W)
  have inj : Function.Injective (G.flip u) := by
    intro x y h
    exact sub_eq_zero.mp ((gn (x-y) u (by
      change G x u = G y u at h
      rw [map_sub,LinearMap.sub_apply,h,sub_self])).resolve_right un)
  have dd := LinearMap.finrank_le_finrank_of_injective inj
  have eq : finrank K A = finrank K V := by omega
  let _ : Nontrivial A := finrank_pos_iff.mp (by omega : 0 < finrank K A)
  have small := finrank_right_le_one_of_nonsingular_bilinear eq G gn
  omega

section
variable (L : Submodule K (S K)) (dl : finrank K L = 2)
  (u : P K) (un : u ≠ 0)
  (H : Submodule K (P K →ₗ[K] S K)) (hs : H ≤ jointSymmetrizer B)
  (dh : 4 ≤ finrank K H) (hr : ∀ C ∈ H, C.range ≤ L)
  (hu : ∀ C ∈ H, C u = 0)

include dl un dh hr hu in
omit [IsAlgClosed K] in
theorem fill_plane (C : P K →ₗ[K] S K) (into : C.range ≤ L) (zero : C u = 0) : C ∈ H := by
  let G := H ⊔ Submodule.span K {C}
  have range : ∀ D ∈ G, D.range ≤ L := by
    intro D hD
    obtain ⟨V,hV,R,hR,rfl⟩ := Submodule.mem_sup.mp hD
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hR
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply]
    exact L.add_mem (hr _ hV ⟨x,rfl⟩) (L.smul_mem _ (into ⟨x,rfl⟩))
  have vanish : G ≤ (LinearMap.applyₗ u : (P K →ₗ[K] S K) →ₗ[K] S K).ker :=
    sup_le (fun D hD => hu D hD) ((Submodule.span_singleton_le_iff_mem _ _).mpr zero)
  let _ : AddCommGroup G := Submodule.addCommGroup (R := K) (M := P K →ₗ[K] S K) G
  have cap := finrank_le_annihilator_capacity (K := K) (V := P K) (W := S K) (Z := ↥G)
    (Submodule.span K {u}) L G.subtype G.subtype_injective
    (fun D => range _ D.property)
    (fun D => (Submodule.span_singleton_le_iff_mem _ _).mpr (vanish D.property))
  rw [finrank_span_singleton un,dl,show finrank K (P K) = 3 by simp [P]] at cap
  have eq : H = G := Submodule.eq_of_le_of_finrank_le le_sup_left (cap.trans dh)
  rw [eq]
  exact (show Submodule.span K {C} ≤ G from le_sup_right) (Submodule.subset_span (Set.mem_singleton _))

include hs dl un dh hr hu in
omit [IsAlgClosed K] [FiniteDimensional K A] [FiniteDimensional K F] in
theorem all_blocked : ∀ z t, L ≤ (B z t).ker := by
  intro z t y hy
  let q := (dotProductBilin K K u).prod (dotProductBilin K K t)
  have hn : q.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simp [Module.finrank_prod])
  obtain ⟨x,hx,xn⟩ := q.ker.ne_bot_iff.mp hn
  have eq : u ⬝ᵥ x = 0 ∧ t ⬝ᵥ x = 0 :=
    ⟨congrArg Prod.fst (LinearMap.mem_ker.mp hx),congrArg Prod.snd (LinearMap.mem_ker.mp hx)⟩
  let C := ((dotProductBilin K K).flip x).smulRight y
  have into : C.range ≤ L := by rintro _ ⟨v,rfl⟩; exact L.smul_mem _ hy
  have zero : C u = 0 := by change (u ⬝ᵥ x) • y = 0;rw [eq.1,zero_smul]
  have joint := hs (fill_plane L dl u un H dh hr hu C into zero)
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ xn
  have h := joint z t v
  change B z t ((v ⬝ᵥ x) • y) = B z v ((t ⬝ᵥ x) • y) at h
  rw [hv,one_smul,eq.2,zero_smul,map_zero] at h
  exact h

end

end
end Rank334

#print axioms Rank334.all_blocked

