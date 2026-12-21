module

public import IteratedRows

@[expose] public section

/-! A singular four-row observability matrix produces an eigenrow
in the initial hyperplane. -/
namespace Moving39
open Module MMRank Matrix Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K]


variable (T : End K (V K)) (f : V K)

def survive (n : ℕ) : Submodule K (V K) where
  carrier := {x | ∀ k : ℕ, k < n → stepRow T.toMatrix' f k ⬝ᵥ x = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := by
    intro x y hx hy k hk
    rw [dotProduct_add,hx k hk,hy k hk,add_zero]
  smul_mem' := by
    intro c x hx k hk
    rw [dotProduct_smul,hx k hk,smul_zero]

theorem survives [IsAlgClosed K] (n : ℕ) (ne : survive T f (n+1) ≠ ⊥)
    (eq : survive T f (n+1) = survive T f n) :
    ∃ u : V K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∃ c : K, T u = c • u := by
  let W := survive T f (n+1)
  have stable (x : W) : T x.val ∈ W := by
    apply eq.ge
    intro k hk
    have h : stepRow T.toMatrix' f (k+1) ⬝ᵥ x.val = 0 :=
      x.property (k+1) (Nat.succ_lt_succ hk)
    rwa [stepRow,← dotProduct_mulVec,LinearMap.toMatrix'_mulVec] at h
  let F : End K W := (T.domRestrict W).codRestrict W stable
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  exact ⟨x.val,fun h => hx.2 (Subtype.ext h),x.property 0 (Nat.zero_lt_succ _),
    c,congrArg Subtype.val hx.apply_eq_smul⟩

theorem eigen_on_hyperplane [IsAlgClosed K] (bad : (rows T.toMatrix' f).det = 0) :
    ∃ u : V K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∃ c : K, T u = c • u := by
  by_contra no
  have dim (n : ℕ) : finrank K (survive T f n) ≤ 4-n := by
    induction n with
    | zero =>
      exact (survive T f 0).finrank_le.trans_eq (by simp [V])
    | succ n ih =>
      by_cases ne : survive T f (n+1) = ⊥
      · rw [ne,finrank_bot];omega
      have sub : survive T f (n+1) ≤ survive T f n :=
        fun _ h k hk => h k (Nat.lt_succ_of_lt hk)
      have strict := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne sub (fun e => no (survives T f n ne e)))
      omega
  have zero : survive T f 4 = ⊥ := Submodule.finrank_eq_zero.mp
    (Nat.eq_zero_of_le_zero (dim 4))
  have inj : Function.Injective (rows T.toMatrix' f).mulVec := by
    intro x y e
    have mem : x-y ∈ survive T f 4 := by
      intro k hk
      have eq : (rows T.toMatrix' f) *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
      exact congrFun eq (⟨k,hk⟩ : Fin 4)
    rw [zero] at mem
    exact sub_eq_zero.mp mem
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero bad

end
end Moving39
