module

public import LargeRowSpan40

@[expose] public section

/-! The eight-space obtained after a lost point is impossible.
There are at least seven tables killed by a wide label.
One is pure, so all four tables with that second factor are
killed, exceeding the capacity of the annihilator. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}


omit [Fintype I] in
theorem seven_table [IsAlgClosed K] (hn : η ≠ 0) (four : finrank K D = 4)
    (U : Submodule K (Table K)) (sub : U ≤ tables η D) (high : 7 ≤ finrank K U) :
    ∃ h : coordinateHyperplane η, h ≠ 0 ∧ ∃ d : D, d ≠ 0 ∧ simpleTable D h.val d ∈ U := by
  let F := coordinateHyperplane η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let Q := (tables η D).map U.mkQ
  let A : F →ₗ[K] D →ₗ[K] Q :=
    { toFun := fun h => (U.mkQ.comp (simpleTable D h.val)).codRestrict Q
        (fun d => ⟨_,simple_in h d,rfl⟩)
      map_add' := by
        intro g h
        apply LinearMap.ext
        intro d
        apply Subtype.ext
        change U.mkQ (simpleTable D (g.val+h.val) d) =
          U.mkQ (simpleTable D g.val d) + U.mkQ (simpleTable D h.val d)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c h
        apply LinearMap.ext
        intro d
        apply Subtype.ext
        change U.mkQ (simpleTable D (c • h.val) d) = c • U.mkQ (simpleTable D h.val d)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have low : finrank K Q ≤ 5 := by
    have k := count_kernel U.mkQ (tables η D)
    rw [Submodule.ker_mkQ,inf_eq_right.mpr sub] at k
    have h := k.le.trans (tables_size hn four)
    change finrank K Q + finrank K U ≤ 12 at h
    omega
  have dh : finrank K F = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  obtain ⟨h,hn,d,dn,e⟩ := bigger_drop dh four low A
  exact ⟨h,hn,d,dn,(Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val e)⟩

namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)

theorem not_eight [IsAlgClosed K] (hn : η ≠ 0)
    (rigid : ∀ w u, u ≠ 0 → L.T w u = 0 → L.T w = 0)
    (four : finrank K D = 4) (i : I) (off : L.q i = 0)
    (hi : 2 ≤ finrank K (middle a η i).range) :
    finrank K L.T.range ≤ 7 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra! high
  let U := L.T.range ⊓ (label a i).ker
  let W := tables η D ⊓ (label a i).ker
  have low : 7 ≤ finrank K U := by
    have dim := count_kernel (label a i) L.T.range
    have lim := L.label_line i off
    unfold U
    omega
  have small : finrank K W ≤ 8 := by
    have cap := (count_kernel (label a i) (tables η D)).le.trans (tables_size hn four)
    rw [L.label_full rigid hn (by omega) i hi,finrank_top,Subspace.dual_finrank_eq,
      show finrank K (V K) = 4 by simp [V]] at cap
    unfold W
    omega
  obtain ⟨h,h0,d,dn,z⟩ := seven_table hn four U (inf_le_left.trans L.sub_table) low
  have hk := L.killed_normal rigid h0 dn z.1 (LinearMap.mem_ker.mp z.2)
  let E := simpleTable D h.val
  have hv : h.val ≠ 0 := fun e => h0 (Subtype.ext e)
  have de : finrank K E.range = 4 := (LinearMap.finrank_range_of_inj (simple_inj hv)).trans four
  have incl : E.range ≤ W := by
    rintro _ ⟨t,rfl⟩
    refine ⟨simple_in h t,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro u
    change label a i (simpleTable D h.val t) u = 0
    rw [simple_label,hk,zero_dotProduct]
  have both : U ⊓ E.range ≤ (L.T.range.comap E).map E := by
    rintro _ ⟨hx,⟨t,rfl⟩⟩
    exact ⟨t,hx.1,rfl⟩
  have tiny := (Submodule.finrank_mono both).trans
    ((Submodule.finrank_map_le _ _).trans (L.one_normal rigid _ hv))
  have le : U ⊔ E.range ≤ W := sup_le (inf_le_inf_right _ L.sub_table) incl
  have upper := (Submodule.finrank_mono le).trans small
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U E.range
  rw [de] at eq
  omega

end Representation
end
end Length39.Section
#print axioms Length39.Section.Representation.not_eight
