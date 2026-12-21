module

public import TripleRead

@[expose] public section

/-! The alternating obstruction takes values in the span of
the responses of a generator of the distinguished kernel. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace TripleRead
variable (T : TripleRead a η r S)

theorem coefficient (D : Located a η f) (e : D.row = r)
    (v : V K) (hv : f ⬝ᵥ v = 0) (x : V K) :
    ∃ c : K, D.ops v x = T.σ (T.Q v x) + c • T.l := by
  obtain ⟨c,h⟩ := T.adjust (D.ops v x)
  rw [T.act _ e v hv] at h
  exact ⟨c,h.symm⟩

theorem local_rel [IsAlgClosed K] (D : Located a η f) (e : D.row = r)
    (u v : V K) (hu : f ⬝ᵥ u = 0) (hv : f ⬝ᵥ v = 0) (x : V K) :
    T.Q u (D.ops v x) = T.Q v (D.ops u x) := by
  rw [← T.act D e _ hu,← T.act D e _ hv,D.common]

theorem bracket [IsAlgClosed K] (u v x : V K) :
    T.E u (T.Q v x) - T.E v (T.Q u x) ∈ T.d.range := by
  apply T.root.bilinear_fill (fun p q => T.E p (T.Q q x) - T.E q (T.Q p x) ∈ T.d.range)
  · intro p q s h k
    simp only [map_add,LinearMap.add_apply,add_sub_add_comm]
    exact T.d.range.add_mem h k
  · intro p q s h k
    simp only [map_add,LinearMap.add_apply,add_sub_add_comm]
    exact T.d.range.add_mem h k
  intro f hf p q hp hq
  obtain ⟨D,e⟩ := T.root.locate _ hf.1 hf.2
  obtain ⟨b,hb⟩ := T.coefficient D e p hp x
  obtain ⟨c,hc⟩ := T.coefficient D e q hq x
  have eq := T.local_rel D e p q hp hq x
  rw [hb,hc,map_add,map_add,map_smul,map_smul] at eq
  change T.E p (T.Q q x) + c • T.d p = T.E q (T.Q p x) + b • T.d q at eq
  have eq' : T.E p (T.Q q x) - T.E q (T.Q p x) = b • T.d q - c • T.d p := by
    rw [sub_eq_iff_eq_add',← add_sub_assoc,eq_sub_iff_add_eq]
    exact eq
  exact ⟨b • q - c • p,by rw [map_sub,map_smul,map_smul,eq']⟩

theorem stable_d [IsAlgClosed K] (u : V K) (hu : u ∈ T.d.ker) :
    T.d.range ≤ T.d.range.comap (T.E u) := by
  rintro _ ⟨v,rfl⟩
  have h : T.E u (T.d v) - T.E v (T.d u) ∈ T.d.range := T.bracket u v T.l
  rw [LinearMap.mem_ker.mp hu,map_zero,sub_zero] at h
  exact h

theorem comm_mod [IsAlgClosed K] (u v : V K) (x : P3 K) :
    T.E u (T.E v x) - T.E v (T.E u x) ∈ T.d.range := T.bracket u v (T.σ x)

theorem rank_E [IsAlgClosed K] (v : V K) (hv : v ∈ T.d.ker) (vn : v ≠ 0) :
    2 ≤ finrank K (T.E v).range := by
  have sub : (T.Q v).range ≤ (T.E v).range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,h⟩ := T.adjust x
    refine ⟨T.Q r x,?_⟩
    have e := congrArg (T.Q v) h
    rw [map_add,map_smul,show T.Q v T.l = 0 from hv,smul_zero,add_zero] at e
    exact e
  exact (T.rank _ vn).trans (Submodule.finrank_mono sub)

end TripleRead
end
end Five39
