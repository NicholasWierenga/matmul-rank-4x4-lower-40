module

public import TightBound40

@[expose] public section

/-! A six-dimensional space of charts evaluating onto every row has
at most one independent rank-one member for each prescribed factor. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]

def fills (H : Submodule K (Chart K)) : Prop :=
  ∀ u : P3 K, u ≠ 0 → ∀ y : V K, ∃ C ∈ H, u ᵥ* C = y

abbrev rowStrip (H : Submodule K (Chart K)) (x : P3 K) :=
  H.comap (vecMulVecBilin K K x)

abbrev colStrip (H : Submodule K (Chart K)) (s : V K) :=
  H.comap ((vecMulVecBilin K K).flip s)

variable (H : Submodule K (Chart K))

theorem strip_dimension [IsAlgClosed K] (dh : finrank K H = 6) (full : fills H)
    (A : Submodule K (P3 K)) (B : Submodule K (V K)) (P : Submodule K H)
    (ab : (finrank K A = 2 ∧ finrank K B = 4) ∨ (finrank K A = 3 ∧ finrank K B = 3))
    (kill : ∀ u ∈ A, ∀ x ∈ B, ∀ C ∈ P, (u ᵥ* C.val) ⬝ᵥ x = 0) :
    finrank K P ≤ 1 := by
  by_contra! high
  let F : A →ₗ[K] B →ₗ[K] Dual K H :=
    { toFun := fun u =>
        { toFun := fun x => (dotProductBilin K K x.val).comp ((vecMulBilin K K u.val).domRestrict H)
          map_add' := by intros; rw [Submodule.coe_add,map_add,LinearMap.add_comp]
          map_smul' := by intros; rw [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_comp];rfl }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro C
        change x.val ⬝ᵥ ((u.val+v.val) ᵥ* C.val) =
          x.val ⬝ᵥ (u.val ᵥ* C.val) + x.val ⬝ᵥ (v.val ᵥ* C.val)
        rw [add_vecMul,dotProduct_add]
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro C
        change x.val ⬝ᵥ ((c • u.val) ᵥ* C.val) = c • (x.val ⬝ᵥ (u.val ᵥ* C.val))
        rw [smul_vecMul,dotProduct_smul] }
  have mem (u : A) (x : B) : F u x ∈ P.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro C hc
    change x.val ⬝ᵥ (u.val ᵥ* C.val) = 0
    rw [dotProduct_comm]
    exact kill _ u.property _ x.property _ hc
  let T : A →ₗ[K] B →ₗ[K] P.dualAnnihilator :=
    { toFun := fun u => (F u).codRestrict _ (mem u)
      map_add' := by intro x y; apply LinearMap.ext; intro z; exact Subtype.ext (DFunLike.congr_fun (map_add F x y) z)
      map_smul' := by intro c x; apply LinearMap.ext; intro z; exact Subtype.ext (DFunLike.congr_fun (map_smul F c x) z) }
  have nz (u : A) (x : B) (e : T u x = 0) : u = 0 ∨ x = 0 := by
    by_cases un : u = 0
    · exact Or.inl un
    right
    by_contra xn
    obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ (show x.val ≠ 0 from fun h => xn (Subtype.ext h))
    obtain ⟨C,hc,h⟩ := full u.val (fun h => un (Subtype.ext h)) y
    have eq : x.val ⬝ᵥ (u.val ᵥ* C) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val e) ⟨C,hc⟩
    rw [h,dotProduct_comm,hy] at eq
    exact one_ne_zero eq
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  have cap : finrank K P.dualAnnihilator ≤ 4 := by omega
  rcases ab with ⟨da,db⟩ | ⟨da,db⟩
  · let _ : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K A)
    let _ : Nontrivial B := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K B)
    obtain ⟨u,un⟩ := exists_ne (0 : A)
    have inj : Function.Injective (T u) :=
      fun x y e => sub_eq_zero.mp ((nz u (x-y) (by rw [map_sub,e,sub_self])).resolve_left un)
    have lo := LinearMap.finrank_le_finrank_of_injective (R:=K) (M:=↥B) (M':=↥P.dualAnnihilator) inj
    have bad := finrank_right_le_one_of_nonsingular_bilinear (K:=K) (T:=↥B) (U:=↥A) (V:=↥P.dualAnnihilator) (by omega :
      finrank K B = finrank K P.dualAnnihilator) T.flip (fun x u e => (nz u x e).symm)
    omega
  obtain ⟨u,un,x,xn,e⟩ := rank_drop (Y:=↥P.dualAnnihilator) da db cap T
  exact xn ((nz u x e).resolve_left un)

theorem rowStrip_dim [IsAlgClosed K] (dh : finrank K H = 6) (full : fills H)
    (l : P3 K) (ln : l ≠ 0) : finrank K (rowStrip H l) ≤ 1 := by
  let P : rowStrip H l →ₗ[K] H :=
    ((vecMulVecBilin K K l).domRestrict (rowStrip H l)).codRestrict H (fun s => s.property)
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    exact Subtype.ext (((outerProduct_eq_zero_iff _ _).mp
      (show vecMulVec l s.val = 0 from congrArg Subtype.val hs)).resolve_left ln)
  have h := finrank_coordinateHyperplane_add_one l ln
  rw [← LinearMap.finrank_range_of_inj inj]
  apply strip_dimension H dh full (coordinateHyperplane l) ⊤ P.range
    (Or.inl ⟨Nat.add_right_cancel h,by simp [V]⟩)
  rintro u hu x _ _ ⟨s,rfl⟩
  change (u ᵥ* vecMulVec l s.val) ⬝ᵥ x = 0
  rw [vecMul_vecMulVec,dotProduct_comm u l,show l ⬝ᵥ u = 0 from hu,zero_smul,zero_dotProduct]

theorem colStrip_dim [IsAlgClosed K] (dh : finrank K H = 6) (full : fills H)
    (s : V K) (sn : s ≠ 0) : finrank K (colStrip H s) ≤ 1 := by
  let P : colStrip H s →ₗ[K] H :=
    (((vecMulVecBilin K K).flip s).domRestrict (colStrip H s)).codRestrict H (fun l => l.property)
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    exact Subtype.ext (((outerProduct_eq_zero_iff _ _).mp
      (show vecMulVec l.val s = 0 from congrArg Subtype.val hl)).resolve_right sn)
  rw [← LinearMap.finrank_range_of_inj inj]
  apply strip_dimension H dh full ⊤ (coordinateHyperplane s) P.range
    (Or.inr ⟨by simp [P3],Nat.add_right_cancel (hyper_dim _ sn)⟩)
  rintro u _ x hx _ ⟨l,rfl⟩
  change (u ᵥ* vecMulVec l.val s) ⬝ᵥ x = 0
  rw [vecMul_vecMulVec,smul_dotProduct,show s ⬝ᵥ x = 0 from hx,smul_zero]

end
end Length39.Small

#print axioms Length39.Small.rowStrip_dim
#print axioms Length39.Small.colStrip_dim



