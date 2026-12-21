module

public import Pure39

@[expose] public section

/-! For a product with no zero divisors, the family of second
factors of a fixed word is projectively finite. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


variable (M Z : Submodule K (I → K))

theorem finite_lines (nz : ∀ m ∈ M, ∀ z ∈ Z, m*z = 0 → m = 0 ∨ z = 0)
    (q : I → K) :
    ∃ W : Set (I → K), W.Finite ∧ ∀ m ∈ M, m ≠ 0 → ∀ z ∈ Z, ∀ c : K, m*z = c • q →
      ∃ w ∈ W, z ∈ Submodule.span K {w} := by
  let X (i : I) := {p : M × Z // p.1 ≠ 0 ∧ p.1.val * p.2.val = p.1.val i • q}
  let m (i : I) (p : X i) := p.val.1
  let z (i : I) (p : X i) := p.val.2
  let F (i : I) := Subtype.val '' Set.range (z i)
  have fin (i : I) : (F i).Finite := by
    let L := (coordinateEval M i).smulRight q
    exact (finite_factors M Z nz (m i) (z i) (fun p => p.property.1) L
      (fun p => p.property.2)).image _
  refine ⟨insert 0 (⋃ i, F i),(Set.finite_iUnion fin).insert 0,?_⟩
  intro a ha an b hb c e
  by_cases cn : c = 0
  · rw [cn,zero_smul] at e
    rw [(nz a ha b hb e).resolve_left an]
    exact ⟨0,Set.mem_insert _ _,Submodule.zero_mem _⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp an
  have h : a i ≠ 0 := hi
  let t := a i / c
  have tn : t ≠ 0 := div_ne_zero h cn
  have eq : a * (t • b) = a i • q := by
    rw [mul_smul_comm,e,smul_smul,div_mul_cancel₀ _ cn]
  let p : X i := ⟨(⟨a,ha⟩,⟨t • b,Z.smul_mem _ hb⟩),fun h => an (congrArg Subtype.val h),eq⟩
  refine ⟨t • b,Set.mem_insert_of_mem 0 (Set.mem_iUnion.mpr ⟨i,?_⟩),?_⟩
  · exact ⟨_,⟨p,rfl⟩,rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,inv_smul_smul₀ tn b⟩

end
end Length39.Section
