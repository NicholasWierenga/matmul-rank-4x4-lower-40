module

public import PointWords40

@[expose] public section

/-! If a three-dimensional operator space contains a rank-one operator, each hyperplane has a row where all evaluations and that line together fit in two dimensions. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)} {C : Common a η}

omit [Fintype I] in
theorem drop_mod_line [IsAlgClosed K] (d : finrank K D = 3)
    (L : Submodule K (V K)) (dl : finrank K L = 1)
    (A : D) (an : A ≠ 0) (into : ∀ u : V K, A.val u ∈ L)
    (H : Submodule K (V K)) (dh : finrank K H = 3) :
    ∃ u ∈ H, u ≠ (0 : V K) ∧ finrank K (L ⊔ (evalAt D u).range : Submodule K (V K)) ≤ 2 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let Y := Submodule.span K {A}
  obtain ⟨U,hU⟩ := Y.exists_isCompl
  let _ : AddCommGroup U := Submodule.addCommGroup (R:=K) (M:=D) _
  have du : finrank K U = 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq Y U
    rw [hU.sup_eq_top,hU.inf_eq_bot,finrank_top,finrank_bot,
      show finrank K Y = 1 from finrank_span_singleton an,d] at e
    omega
  let T : U →ₗ[K] H →ₗ[K] (V K ⧸ L) :=
    { toFun := fun F => L.mkQ.comp (F.val.val.domRestrict H)
      map_add' := by
        intro F G
        apply LinearMap.ext
        intro u
        exact L.mkQ.map_add (F.val.val u.val) (G.val.val u.val)
      map_smul' := by
        intro c F
        apply LinearMap.ext
        intro u
        exact L.mkQ.map_smul c (F.val.val u.val) }
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (show 0 < finrank K H by omega)
  obtain ⟨F,fn,u,un,z⟩ := some_singular T du.ge
    (by rw [Submodule.finrank_quotient,dh,dl,show finrank K (V K) = 4 by simp [V]])
  let R := L.mkQ.comp (evalAt D u.val)
  have join : Y ⊔ Submodule.span K {F.val} ≤ R.ker := by
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr (into u.val))
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr z
  have out : F.val ∉ Y := fun h => fn (Subtype.ext
    (Submodule.disjoint_def.mp hU.disjoint _ h F.property))
  have size := Submodule.finrank_mono join
  rw [Submodule.finrank_sup_span_singleton out,
    show finrank K Y = 1 from finrank_span_singleton an] at size
  have cap : finrank K R.range ≤ 1 :=
    (show ∀ x y z : ℕ, x+y=z → 1+1≤y → z=3 → x≤1 by omega) _ _ _
      R.finrank_range_add_finrank_ker size d
  let W := L ⊔ (evalAt D u.val).range
  have sub : W.map L.mkQ ≤ R.range := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨l,hl,_,⟨B,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,show L.mkQ l = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hl,zero_add]
    exact ⟨B,rfl⟩
  have cost := count_kernel L.mkQ W
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show L ≤ W from le_sup_left),dl] at cost
  exact ⟨u.val,u.property,fun e => un (Subtype.ext e),
    cost.ge.trans (Nat.add_le_add_right ((Submodule.finrank_mono sub).trans cap) 1)⟩

namespace Pivot
variable (P : Pivot C D)
include P

theorem corrected_line [IsAlgClosed K] :
    ∃ B : M4 K, B *ᵥ η = 0 ∧ a.toCoefficients.beta B = P.rep.q - P.x ∧
      ∃ s : V K, s ≠ 0 ∧ (∀ b, B *ᵥ b ∈ Submodule.span K {s}) ∧
        ∃ F : D, F ≠ 0 ∧ ∀ u, F.val u ∈ Submodule.span K {s} := by
  obtain ⟨B,nil,eq,law⟩ := P.change_word
  have nonzero : B ≠ 0 := by
    intro z
    have kill : P.rep.T P.w = 0 := LinearMap.ext fun u => by rw [law,z,smul_zero];rfl
    have wn : P.w = 0 := (LinearMap.ker_eq_bot.mp (table_inj P.rep P.prep P.three P.full))
      (kill.trans (map_zero _).symm)
    exact P.nz (P.member.symm.trans (by rw [wn,map_zero]))
  have ex : ∃ b, B *ᵥ b ≠ 0 := by
    by_contra! bad
    exact nonzero (Rank38.matrix_ext (by intro b;rw [bad,zero_mulVec]))
  obtain ⟨b,bn⟩ := ex
  let F := fun x : V K => (⟨_,P.rep.cols P.w x⟩ : D)
  have read (u x : V K) : (F x).val u = -(P.w.2 ⬝ᵥ u) • (B *ᵥ x) := by
    change P.rep.T P.w u *ᵥ x = _
    rw [law,smul_mulVec]
  obtain ⟨p,hp⟩ := unit_row P.prep
  have at_unit (x : V K) : (F x).val p = -(B *ᵥ x) := by
    rw [read,P.unit _ hp,neg_smul,one_smul]
  have fn : F b ≠ 0 := by
    intro h
    have z := at_unit b
    rw [h,Submodule.coe_zero,LinearMap.zero_apply] at z
    exact bn (neg_eq_zero.mp z.symm)
  have nz : P.w.2 ≠ 0 := fun e => zero_ne_one
    ((show P.w.2 ⬝ᵥ p = 0 by rw [e,zero_dotProduct]).symm.trans (P.unit _ hp))
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K (coordinateHyperplane P.w.2) by have := hyper_dim _ nz;omega))
  have ker (x : V K) : F x ∈ (evalAt D u).ker := by
    change (F x).val u = 0
    rw [read,show P.w.2 ⬝ᵥ u = 0 from hu,neg_zero,zero_smul]
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have small : finrank K (evalAt D u).ker ≤ 1 :=
    (show ∀ i j d : ℕ, i + j = d → 2 ≤ i → d = 3 → j ≤ 1 by omega) _ _ _
      (evalAt D u).finrank_range_add_finrank_ker (two_every P.prep P.full P.rep _ un) P.three
  have same := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (ker b))
    (small.trans_eq (finrank_span_singleton fn).symm)
  refine ⟨B,nil,eq,B *ᵥ b,bn,?_,F b,fn,fun u => ?_⟩
  · intro x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (same.ge (ker x))
    have h : c • (F b).val p = (F x).val p := DFunLike.congr_fun (congrArg Subtype.val hc) p
    rw [at_unit,at_unit,smul_neg,neg_inj] at h
    exact Submodule.mem_span_singleton.mpr ⟨c,h⟩
  rw [read]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

end Pivot

end
end Length39.Four
