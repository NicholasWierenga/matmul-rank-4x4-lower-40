module

public import Cofactor40

@[expose] public section

/-! The singular pure table meets every plane of second factors. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}

namespace Cofactor
variable {A Z : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

omit [Fintype I] in
theorem plane [IsAlgClosed K] (P : Submodule K A) (dp : 2 ≤ finrank K P)
    (F : A →ₗ[K] D →ₗ[K] Z) (four : finrank K D = 4) (small : finrank K Z ≤ 3) :
    ∃ h ∈ P, h ≠ 0 ∧ ∃ d ∈ (F h).ker, d ≠ (0 : D) ∧
      ∃ u : V K, u ≠ 0 ∧ d.val u = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra no
  have narrow (h : A) (hp : h ∈ P) (hn : h ≠ 0) :
      finrank K (F h).ker = 1 ∧ finrank K Z = 3 := by
    have low : ¬ 2 ≤ finrank K (F h).ker :=
      fun e => no ⟨h,hp,hn,singular_in _ e⟩
    have top := (F h).range.finrank_le
    have dim := (F h).finrank_range_add_finrank_ker
    rw [four] at dim
    omega
  obtain ⟨t,ht,tn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K P by omega))
  let b : V K := Pi.single 0 1
  let G := coordinateHyperplane b
  have bg : b ≠ 0 := by intro h;simpa [b] using congrFun h 0
  have dg : finrank K G = 3 := Nat.add_right_cancel (hyper_dim _ bg)
  let e := LinearEquiv.ofFinrankEq Z G ((narrow t ht tn).2.trans dg.symm)
  let u := LinearEquiv.ofFinrankEq (V K) D (by rw [four];simp [V])
  let T : A →ₗ[K] (V K →ₗ[K] V K) :=
    ((G.subtype.comp e.toLinearMap).compRight K).comp
      ((F.flip.comp u.toLinearMap).flip)
  let M : A →ₗ[K] M4 K := LinearMap.toMatrix'.toLinearMap.comp T
  let L : V K →ₗ[K] M4 K := LinearMap.toMatrix'.toLinearMap.comp
    (D.subtype.comp u.toLinearMap)
  have eq (h : A) (x : V K) : M h *ᵥ x = (e (F h (u x))).val :=
    LinearMap.toMatrix'_mulVec (T h) x
  have row (h : A) (i : Fin 4) : M h 0 i = 0 := by
    have z : b ⬝ᵥ (M h *ᵥ Pi.single i 1) = 0 := by
      rw [eq]
      exact (e _).property
    simpa [b] using z
  have mem (h : A) (x : V K) (z : M h *ᵥ x = 0) : u x ∈ (F h).ker := by
    rw [eq] at z
    exact LinearMap.mem_ker.mpr (e.injective ((Subtype.ext z).trans (map_zero e).symm))
  obtain ⟨h,hp,hn,hz⟩ := root P dp (test M L) (by rw [test,map_zero,column_zero,map_zero,det_zero])
    (test_poly M L)
  obtain ⟨d,hd,dn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
    (narrow h hp hn).1.ge)
  have line : Submodule.span K {d} = (F h).ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
      ((narrow h hp hn).1.le.trans_eq (finrank_span_singleton dn).symm)
  have live : minorColumn (M h) ≠ 0 := by
    apply column_ne _ (row h) (u.symm d) (by simpa using dn)
    intro y hy
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge (mem h y hy))
    exact ⟨c,u.injective (by rw [map_smul,u.apply_symm_apply,hc])⟩
  let x := minorColumn (M h)
  have ux : u x ≠ 0 := fun e => live (u.injective (e.trans (map_zero u).symm))
  have inj : Function.Injective (L x).mulVec := by
    intro v w eq
    by_contra ne
    apply no
    refine ⟨h,hp,hn,u x,mem _ _ (column_ker _ (row h)),ux,v-w,sub_ne_zero.mpr ne,?_⟩
    exact (LinearMap.toMatrix'_mulVec (u x).val (v-w)).symm.trans
      (show L x *ᵥ (v-w) = 0 by rw [mulVec_sub,eq,sub_self])
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero hz

end Cofactor
end
end Length39.Section
#print axioms Length39.Section.Cofactor.plane
