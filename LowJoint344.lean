module

public import FirstRegular344
public import QuotientSmall
public import NoCommon38
public import PlaneAlternative
public import CollapseKernel

@[expose] public section

/-! Joint-symmetry constraints for four, five and six second words. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}

abbrev B (a : Rect K I) (η : V K) := a.secondConductorIntoFamily η

theorem at_two (n : Normal a η) (lo : 4 ≤ finrank K (Z a η)) (u : Three K) (un : u ≠ 0) :
    finrank K (blocked (B a η) u) ≤ 2 := by
  have nz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have inj : Function.Injective ((B a η).flip u) := by
    intro x y h
    apply sub_eq_zero.mp
    apply Or.resolve_right _ un
    apply nz
    have e := congrArg (fun z => B a η z u) (show x - y + y = x by abel)
    change B a η x u = B a η y u at h
    change B a η (x - y + y) u = B a η x u at e
    rw [map_add,LinearMap.add_apply,h] at e
    apply LinearMap.ext
    intro v
    exact add_eq_right.mp (show B a η (x-y) u v + B a η y u v = B a η y u v from
      DFunLike.congr_fun e v)
  have e := finrank_le_annihilator_capacity (blocked (B a η) u) ⊤ ((B a η).flip u) inj
    (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
  have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
  rw [finrank_top,hf,show finrank K (V K) = 4 by simp [V]] at e
  change finrank K (Z a η) ≤ _ at e
  omega

theorem fixed_cap (n : Normal a η) (L : Submodule K (V K))
    (fixed : ∀ u, L ≤ blocked (B a η) u) :
    finrank K (M a η * Z a η) ≤ (4 - finrank K L)*3 := by
  let S := Rank38.smallRows η L
  have sub : M a η * Z a η ≤ S.map (a.betaOnLinearInto (coordinateHyperplane η)) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨A,hA,rfl⟩ z hz
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η n.nonzero ⟨A,hA⟩
    let t : Z a η := ⟨z,hz⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    refine ⟨a.secondConductorIntoFamily η t u,?_,a.betaOnLinearInto_secondConductor η t u⟩
    change a.secondConductorIntoFamily η t u ∈ Rank38.smallRows η L
    rw [Rank38.smallRows,Submodule.mem_iInf]
    intro v
    exact mem_blocked.mp (fixed u v.property) t
  exact (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans (Rank38.smallRows_dim η n.nonzero L))

theorem fixed_one (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (L : Submodule K (V K)) (fixed : ∀ u, L ≤ blocked (B a η) u) :
    finrank K L ≤ 1 := by
  have cap := fixed_cap n L fixed
  have lo := second_lower a η n (by omega)
  omega


theorem no_common [IsAlgClosed K] (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (he : 5 ≤ finrank K (E a η))
    (L : Submodule K (V K)) (hl : finrank K L = 1) :
    ¬ ∀ u, L ≤ blocked (B a η) u := by
  intro common
  have hu : finrank K (Three K) = 3 := by simp [Three]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η n.nonzero
    omega
  have bnz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have cap := reduced_cap4 (B a η) L common bnz hs hf (show 4 ≤ finrank K (Z a η) by omega) hl
  have free := reduced_free (B a η) L common hl (fixed_one n hz)
  have hs' : finrank K (V K ⧸ L) = 3 := by rw [Submodule.finrank_quotient,hs,hl]
  have small := Five39.quotient_small hu hs' _ cap free _ (reduced_joint _ L common)
  let G := jointSymmetrizer (B a η)
  let _ : AddCommGroup G := Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _
  let T := (moduloLine (Three K) L).domRestrict G
  have lo : 5 ≤ finrank K G := by
    apply le_trans _ (Submodule.finrank_mono (H_sym a η n.nonzero))
    rw [Rank344.dim_H]
    exact he
  have hi : finrank K T.range ≤ 1 := by
    rw [show T = (moduloLine (Three K) L).domRestrict G from rfl,LinearMap.range_domRestrict]
    exact small
  have sub (C) (hC : C ∈ T.ker.map G.subtype) : C.range ≤ L := by
    obtain ⟨M,hM,rfl⟩ := hC
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hM) x)
  have ker := range_in_line_dim sub
  rw [Submodule.finrank_map_subtype_eq,hu,hl] at ker
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=G) (V₂:=Three K →ₗ[K] (V K ⧸ L)) T
  omega

theorem every_two [IsAlgClosed K] (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (he : 5 ≤ finrank K (E a η)) (u : Three K) (un : u ≠ 0) :
    finrank K (blocked (B a η) u) = 2 := by
  have cap := at_two n (show 4 ≤ finrank K (Z a η) by omega)
  by_contra ne
  have lo := cap u un
  let H := Rank344.H a η
  have hh : 4 < finrank K H := by rw [show H = Rank344.H a η from rfl,Rank344.dim_H];exact he
  let _ : AddCommGroup H := Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _
  let T : Three K →ₗ[K] H →ₗ[K] V K := H.subtype.flip
  apply Coupled.impossible (X:=H) (B a η) T
  exact ⟨by simp,by simp,fun x => H_sym _ _ n.nonzero x.property,
    fun _ _ h => Subtype.ext h,no_common n hz he,⟨u,un,by omega⟩,cap,fun _ _ _ => hh⟩

end
end Rect33.Low

#print axioms Rect33.Low.every_two

