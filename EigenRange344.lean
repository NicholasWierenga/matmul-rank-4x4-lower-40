module

public import HighBounds344

@[expose] public section

/-! A square pencil whose singular kernels are simple has enough
distinct singular directions. The induction runs inside one fixed space. -/
namespace Rect33
open Matrix Module MMRank
noncomputable section
open scoped Classical
variable {K X : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem simple_eigenvalues (F : Module.End K X)
    (small : ∀ t : K, finrank K (F - t • LinearMap.id).ker ≤ 1)
    (sep : ∀ (t : K) (x : X), x ≠ 0 → F x = t • x →
      x ∉ (F - t • LinearMap.id).range)
    (d : ℕ) (W : Submodule K X) (stable : ∀ x ∈ W, F x ∈ W) (low : d ≤ finrank K W) :
    ∃ S : Finset K, S.card = d ∧ ∀ t ∈ S, ∃ x ∈ W, x ≠ 0 ∧ F x = t • x := by
  induction d generalizing W with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ d ih =>
    let T : Module.End K W := (F.domRestrict W).codRestrict W (fun x => stable _ x.property)
    let _ : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K W)
    obtain ⟨s,hs⟩ := T.exists_eigenvalue
    obtain ⟨x,hx⟩ := hs.exists_hasEigenvector
    have xn : x.val ≠ 0 := fun e => hx.2 (Subtype.ext e)
    have ex : F x.val = s • x.val := congrArg Subtype.val hx.apply_eq_smul
    let A := F - s • LinearMap.id
    let U := W.map A
    have sub : U ≤ W := by
      rintro _ ⟨v,hv,rfl⟩
      exact W.sub_mem (stable _ hv) (W.smul_mem s hv)
    have below : U ≤ A.range := by
      rintro _ ⟨v,_,rfl⟩
      exact ⟨_,rfl⟩
    have inv (u : X) (hu : u ∈ U) : F u ∈ U := by
      obtain ⟨v,hv,rfl⟩ := hu
      refine ⟨F v,stable _ hv,?_⟩
      change F (F v) - s • F v = F (F v - s • v)
      rw [map_sub,map_smul]
    have count : d ≤ finrank K U := by
      have b := finrank_range_add_le_of_injective A W.subtype W.subtype_injective
      rw [LinearMap.range_comp,Submodule.range_subtype] at b
      have eq := A.finrank_range_add_finrank_ker
      have hi : finrank K A.ker ≤ 1 := small s
      unfold U
      omega
    obtain ⟨S,hS,good⟩ := ih U inv count
    have new : s ∉ S := by
      intro e
      obtain ⟨y,hy,yn,ye⟩ := good s e
      exact sep s y yn ye (below hy)
    refine ⟨insert s S,by rw [Finset.card_insert_of_notMem new,hS],?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact ⟨_,x.property,xn,ex⟩
    obtain ⟨y,hy,yn,ye⟩ := good t h
    exact ⟨y,sub hy,yn,ye⟩

end
end Rect33

#print axioms Rect33.simple_eigenvalues

