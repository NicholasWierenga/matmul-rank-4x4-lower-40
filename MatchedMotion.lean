module

public import LinearMotion

@[expose] public section

/-! A linear family admitting enough projective matches agrees
with one operator on at least 24 labels. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (u v : I → Three K)

theorem fixed_set (W : Set K) (hw : W.Infinite)
    (rel : ∀ t ∈ W, ∃ S : Set I, 27 ≤ S.ncard ∧ relates u (interpolateRows u v t) S) :
    ∃ S : Set I, 27 ≤ S.ncard ∧ ∃ Y : Set K, Y.Infinite ∧
      ∀ t ∈ Y, relates u (interpolateRows u v t) S := by
  classical
  let slice (S : Set I) := {t | 27 ≤ S.ncard ∧ relates u (interpolateRows u v t) S}
  have ex : ∃ S, (slice S).Infinite := by
    by_contra! h
    apply hw
    apply (Set.finite_iUnion h).subset
    intro t ht
    obtain ⟨S,hs,he⟩ := rel t ht
    exact Set.mem_iUnion.mpr ⟨S,hs,he⟩
  obtain ⟨S,hs⟩ := ex
  obtain ⟨_,hn⟩ := hs.nonempty
  exact ⟨S,hn.1,_,hs,fun _ h => h.2⟩

theorem matched_motion [IsAlgClosed K]
    (hu : triples u) (hv : triples v) (nz : ∀ i, u i ≠ 0)
    (varies : ∀ S : Set I, 27 ≤ S.ncard → ∃ i ∈ S, v i ∉ Submodule.span K {u i})
    (W : Set K) (hw : W.Infinite)
    (rel : ∀ t ∈ W, ∃ S : Set I, 27 ≤ S.ncard ∧ relates u (interpolateRows u v t) S) :
    ∃ S : Set I, 24 ≤ S.ncard ∧ ∃ A : Square3 K, ∀ i ∈ S, A *ᵥ u i = v i := by
  classical
  obtain ⟨S,hs,Y,hy,hm⟩ := fixed_set u v W hw rel
  obtain ⟨T,p⟩ := frame_pencil _ _ _ (by omega : 4 ≤ S.ncard) hu hv Y hy hm
  obtain ⟨G,q⟩ := linear_pencil p hu nz hs
  obtain ⟨A,ha,m⟩ := q.comparison nz
  let B := {i ∈ S | A *ᵥ u i ≠ v i}
  have cap : B.ncard ≤ 3 := by
    by_contra! big
    obtain ⟨c,hc⟩ := eigen_four u hu B big A ha nz (fun _ h => (m _ h.1 h.2).1)
    obtain ⟨i,hi,hn⟩ := varies _ hs
    apply hn
    by_cases h : A *ᵥ u i = v i
    · rw [← h,hc,smul_mulVec,one_mulVec]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    exact (m i hi h).2
  have le := Set.ncard_le_ncard (show S ⊆ (S \ B) ∪ B from fun i h => by
    by_cases e : i ∈ B
    · exact Or.inr e
    · exact Or.inl ⟨h,e⟩)
  have bound := le.trans (Set.ncard_union_le _ _)
  exact ⟨S \ B,by omega,A,fun _ h => by_contra (fun e => h.2 ⟨h.1,e⟩)⟩

end
end Rank39
