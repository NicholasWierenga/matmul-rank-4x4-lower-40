module

public import ChartInj

@[expose] public section

/-! At projected dimension seven, the first conductor supplies
a two-space of parameters with a common blocked row. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {S : Set (V K)}

theorem singular_test [IsAlgClosed K] (T : P3 K →ₗ[K] P3 K →ₗ[K] V K)
    (tn : T ≠ 0) (sym : ∀ u v, T u v = T v u) :
    ∃ u, T u ≠ 0 ∧ ∃ v, v ≠ 0 ∧ T u v = 0 := by
  obtain ⟨u,un,v,vn,z⟩ := rank_drop (by simp [P3]) (by simp [P3]) (by simp [V]) T
  by_cases h : T u = 0
  · obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp tn
    exact ⟨x,hx,u,un,by rw [sym,h];rfl⟩
  exact ⟨u,h,v,vn,z⟩

theorem on_chart [IsAlgClosed K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (dim : finrank K (Z3 a η J) = 7) :
    ∃ b : V K, b ≠ 0 ∧ ∃ P : Submodule K (P3 K), finrank K P = 2 ∧
      ∀ u ∈ P, b ∈ blocked (family a η J) u := by
  have fr := rd.core
  have hi := rows_inj _ _ fr.hR
  have sum := (budget a η J fr.hη hi fr.h1 fr.hnz).1
  have ne := Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (D3 a η J))
  obtain ⟨x,hx,xn⟩ := (D3 a η J).ne_bot_iff.mp ne
  let d : D3 a η J := ⟨x,hx⟩
  let T := pencil a η J d
  have tn : T ≠ 0 := fun h =>
    xn (congrArg Subtype.val (pencil_faithful rd hr dim.le (h.trans (map_zero _).symm)))
  obtain ⟨u,cn,v,vn,z⟩ := singular_test T tn (pencil_sym a η J fr.hη _ ⟨d,rfl⟩)
  have jointC : T u ∈ jointSymmetrizer (family a η J) :=
    joint a η J fr.hη (pencil_into a η J _ ⟨d,rfl⟩ u)
  have df : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ fr.hη)
  have cap : HighRows a η J := capacity (family a η J) (family_nz a η J fr.hη hi fr.h1 fr.hnz)
    (by simp [V]) df dim.ge
  have dc := (singular_line cap jointC cn vn z).2
  have size := (T u).finrank_range_add_finrank_ker
  rw [dc,show finrank K (P3 K) = 3 by simp [P3]] at size
  obtain ⟨b,hb,bn⟩ := (T u).range.ne_bot_iff.mp (by intro h;rw [h,finrank_bot] at dc;omega)
  exact ⟨b,bn,(T u).ker,by omega,fun _ h => range_blocked jointC h hb⟩

theorem all_charts [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38)
    (hf : f ∈ S) : HasPlane (response a η) f := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  have dim := (projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim f hf)
  obtain ⟨b,bn,P,dp,kill⟩ := on_chart rd hr dim
  have sub : P.map J.vecMulLinear ≤ inside (response a η) f b := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← chart_image f fn J R rd.core.hR rd.hf]
      exact ⟨u,rfl⟩
    change response a η (u ᵥ* J) b = 0
    apply LinearMap.ext
    intro z
    have h := congrArg Subtype.val (mem_blocked.mp (kill u hu) (embed a η c J z))
    change b ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at h
    rw [compare_realize] at h
    exact h
  have lo := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective _ (rows_inj _ _ rd.core.hR) _).finrank_eq,dp] at lo
  exact ⟨b,bn,lo⟩

end
end High39.Planes
