module

public import Bracket
public import PlaneFill

@[expose] public section

/-! When the distinguished kernel response has rank three, two
charts have identical operators along their common directions.
A third chart through that intersection compares the two expressions
for every row. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace TripleRead
variable [IsAlgClosed K] (T : TripleRead a η r S)

omit [IsAlgClosed K] in
theorem aside (big : 3 ≤ finrank K T.d.range) (fr : f ⬝ᵥ r = 0)
    (w : V K) (hw : T.d w = 0) : f ⬝ᵥ w = 0 := by
  have dim := T.d.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  have sub : Submodule.span K {r} ≤ T.d.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr T.unit
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton T.root.rn];omega)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge (LinearMap.mem_ker.mpr hw))
  rw [dotProduct_smul,fr,smul_zero]

theorem compare (big : 3 ≤ finrank K T.d.range)
    (hf : Here S r f) (hg : Here S r g) (out : g ∉ Submodule.span K {f})
    (F : Located a η f) (G : Located a η g) (ef : F.row = r) (eg : G.row = r)
    (x : V K) (fx : f ⬝ᵥ x = 0) (gx : g ⬝ᵥ x = 0) :
    F.ops x = G.ops x := by
  obtain ⟨t,tn,ht⟩ := T.root.win.line.line f hf.1 g
  let h := f+t • g
  have hx : h ⬝ᵥ x = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,zero_add]
  have hr : h ⬝ᵥ r = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,hf.2,hg.2,smul_zero,zero_add]
  obtain ⟨H,eh⟩ := T.root.locate h ht hr
  have no : g ∉ Submodule.span K {h} := by
    intro mem
    have le : Submodule.span K {f} ≤ Submodule.span K {h} := by
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have a : f = h - t • g := (add_sub_cancel_right _ _).symm
      rw [a]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_singleton _))
        (Submodule.smul_mem _ t mem)
    have eq := Submodule.eq_of_le_of_finrank_le le (by
      rw [finrank_span_singleton (T.root.win.center h ht).1,
        finrank_span_singleton (T.root.win.center _ hf.1).1])
    exact out (eq.ge mem)
  obtain ⟨y,gy,orth⟩ := separate_row _ g no
  have hy := orth _ (Submodule.subset_span (Set.mem_singleton _))
  have fy : f ⬝ᵥ y ≠ 0 := fun h0 => by
    unfold h at hy
    rw [add_dotProduct,smul_dotProduct,h0,zero_add] at hy
    exact smul_ne_zero tn gy hy
  obtain ⟨v,w,fv,gw,e⟩ := split_rows out y
  have gv : g ⬝ᵥ v ≠ 0 := fun hv => gy (by rw [← e,dotProduct_add,hv,gw,zero_add])
  have fw : f ⬝ᵥ w ≠ 0 := fun hw => fy (by rw [← e,dotProduct_add,fv,hw,zero_add])
  apply LinearMap.ext
  intro p
  have dif (u v : V K) (eq : T.Q r u = T.Q r v) : ∃ c : K, u-v = c • T.l := by
    have mem : u-v ∈ (T.Q r).ker := by rw [LinearMap.mem_ker,map_sub,eq,sub_self]
    rw [T.ker] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨c,hc.symm⟩
  obtain ⟨b,hb⟩ := dif (H.ops x p) (F.ops x p)
    (by rw [T.act _ eh _ hx,T.act _ ef _ fx])
  obtain ⟨c,hc⟩ := dif (H.ops x p) (G.ops x p)
    (by rw [T.act _ eh _ hx,T.act _ eg _ gx])
  obtain ⟨d,hd⟩ := dif (H.ops y p) (F.ops v p + G.ops w p)
    (by rw [map_add,T.act _ eh _ hy,T.act _ ef _ fv,T.act _ eg _ gw,
      ← e,map_add,LinearMap.add_apply])
  have zero : T.d (b • v + c • w - d • x) = 0 := by
    rw [map_sub,map_add,map_smul,map_smul,map_smul]
    change b • T.Q v T.l + c • T.Q w T.l - d • T.Q x T.l = 0
    rw [← map_smul,← map_smul,← map_smul,← hb,← hc,← hd,map_sub,map_sub,map_sub,map_add,
      T.local_rel F ef _ _ fv fx,T.local_rel G eg _ _ gw gx,
      T.local_rel H eh _ _ hx hy,← e,map_add,LinearMap.add_apply]
    abel
  have hz := T.aside big hg.2 _ zero
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    gw,gx,smul_zero,smul_zero,add_zero,sub_zero] at hz
  have hz' := T.aside big hf.2 _ zero
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    fv,fx,smul_zero,smul_zero,zero_add,sub_zero] at hz'
  rw [(smul_eq_zero.mp hz).resolve_right gv,zero_smul] at hb
  rw [(smul_eq_zero.mp hz').resolve_right fw,zero_smul] at hc
  exact (sub_eq_zero.mp hb).symm.trans (sub_eq_zero.mp hc)

end TripleRead
end
end Five39
