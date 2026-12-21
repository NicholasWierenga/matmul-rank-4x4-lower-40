module

public import DataOnOpen40

@[expose] public section

/-! An invertible second column map identifies all the other column maps
with endomorphisms. Moving the arguments of a symmetric trilinear form
forces a common eigenvector when the radical has dimension at most one. -/
namespace Length39.Cubic
open Matrix Module MMRank Projection44
noncomputable section
variable {K X T : Type*} [Field K] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X]

theorem simultaneous [IsAlgClosed K] [Nontrivial X] (A : T → End K X)
    (swap : ∀ i j x, A i (A j x) = A j (A i x)) :
    ∃ x : X, x ≠ 0 ∧ ∀ i, ∃ c : K, A i x = c • x := by
  classical
  let stable := fun U : Submodule K X => U ≠ ⊥ ∧ ∀ i, ∀ x ∈ U, A i x ∈ U
  have ex : ∃ n : ℕ, ∃ U : Submodule K X, stable U ∧ finrank K U = n :=
    ⟨_,⊤,⟨top_ne_bot,fun _ _ _ => trivial⟩,rfl⟩
  obtain ⟨U,⟨un,s⟩,dim⟩ := Nat.find_spec ex
  obtain ⟨x,hx,xn⟩ := U.ne_bot_iff.mp un
  refine ⟨x,xn,?_⟩
  intro i
  let _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr un
  let F : End K U := ((A i).domRestrict U).codRestrict U (fun z => s i z.val z.property)
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  let W := U ⊓ (A i).eigenspace c
  have yes : stable W := by
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨y.val,⟨y.property,End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hy.apply_eq_smul)⟩,fun e => hy.2 (Subtype.ext e)⟩,?_⟩
    intro j z hz
    refine ⟨s _ _ hz.1,End.mem_eigenspace_iff.mpr ?_⟩
    rw [swap i j,End.mem_eigenspace_iff.mp hz.2,map_smul]
  have back : U ≤ W := (Submodule.eq_of_le_of_finrank_le
    (show W ≤ U from inf_le_left) (dim.le.trans (Nat.find_min' ex ⟨W,yes,rfl⟩))).ge
  exact ⟨c,End.mem_eigenspace_iff.mp (back hx).2⟩

theorem central [IsAlgClosed K] (A : T → End K (V K)) (B : End K (V K))
    (onto : Function.Surjective B)
    (C : V K →ₗ[K] M4 K) (cap : finrank K C.ker ≤ 1)
    (s : ∀ x y, x ᵥ* C y = y ᵥ* C x)
    (move : ∀ i x y, C (A i x) *ᵥ B y = C x *ᵥ B (A i y)) :
    ∃ x : V K, x ≠ 0 ∧ ∀ i, ∃ c : K, A i x = c • x := by
  have detect (x y : V K) (e : ∀ t, C x *ᵥ B t = C y *ᵥ B t) : C x = C y := by
    ext j k
    obtain ⟨t,ht⟩ := onto (Pi.single k 1)
    have h := e t
    rw [ht] at h
    simpa using congrFun h j
  by_cases nz : C.ker ≠ ⊥
  · obtain ⟨x,hx,xn⟩ := C.ker.ne_bot_iff.mp nz
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (cap.trans_eq (finrank_span_singleton xn).symm)
    refine ⟨x,xn,?_⟩
    intro i
    suffices A i x ∈ Submodule.span K {x} by
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp this
      exact ⟨c,hc.symm⟩
    rw [eq,LinearMap.mem_ker,← C.map_zero]
    apply detect
    intro t
    rw [move,LinearMap.mem_ker.mp hx,map_zero,zero_mulVec,zero_mulVec]
  apply simultaneous A
  intro i j x
  apply LinearMap.ker_eq_bot.mp (not_ne_iff.mp nz)
  apply detect
  intro t
  have adj (k : T) (u v w : V K) :
      u ⬝ᵥ (C (A k v) *ᵥ B w) = A k u ⬝ᵥ (C v *ᵥ B w) := by
    rw [move,dotProduct_mulVec,s u v,← dotProduct_mulVec,← move,
      dotProduct_mulVec,s v (A k u),← dotProduct_mulVec]
  funext j'
  let u : V K := Pi.single j' 1
  have step : u ⬝ᵥ (C (A i (A j x)) *ᵥ B t) =
      u ⬝ᵥ (C (A j (A i x)) *ᵥ B t) := by
    rw [move i,adj j u x (A i t),← move i,← adj j]
  simpa [u] using step

end
end Length39.Cubic
#print axioms Length39.Cubic.central
