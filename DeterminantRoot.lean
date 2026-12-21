module

public import IteratedRows
public import CubicLine

@[expose] public section

/-! A polynomial function on a plane with a zero at the origin has
a nonzero zero over an algebraically closed field. Here one-variable
restrictions suffice. -/
namespace Moving39
open Module MMRank Matrix Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K]


theorem constant_poly [IsAlgClosed K] (p : K[X]) (h : ∀ t : K, p.eval t ≠ 0) :
    ∀ t : K, p.eval t = p.eval 0 := by
  have e : p.natDegree = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (fun e => hn (by rw [natDegree,e];rfl))
    exact h x hx
  intro t
  rw [eq_C_of_natDegree_eq_zero e,eval_C,eval_C]

theorem mark_zero (T : V K →ₗ[K] End K (V K)) : mark T 0 = 0 := by
  have z (n : ℕ) : stepRow (T 0).toMatrix' 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stepRow,ih,zero_vecMul]
  have e : rows (T 0).toMatrix' 0 = 0 := by
    ext i j
    exact congrFun (z i.val) j
  rw [mark,e,det_zero]

theorem mark_root [IsAlgClosed K] (P : Submodule K (V K)) (dp : 2 ≤ finrank K P)
    (T : V K →ₗ[K] End K (V K)) : ∃ f ∈ P, f ≠ 0 ∧ mark T f = 0 := by
  by_contra! bad
  have pn : P ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨g,hg,gn⟩ := P.ne_bot_iff.mp pn
  have ex : ¬ P ≤ Submodule.span K {g} := by
    intro le
    have d := Submodule.finrank_mono le
    rw [finrank_span_singleton gn] at d
    omega
  obtain ⟨f,hf,fn⟩ := Set.not_subset.mp ex
  have along (x y : V K) (hx : x ∈ P) (hy : y ∈ P) (ind : ∀ t : K, x+t • y ≠ 0)
      (t : K) : mark T (x+t • y) = mark T x := by
    obtain ⟨p,hp⟩ := mark_poly T x y
    have all (s : K) : p.eval s ≠ 0 := by
      rw [hp]
      exact bad _ (P.add_mem hx (P.smul_mem _ hy)) (ind s)
    simpa only [hp,zero_smul,add_zero] using constant_poly p all t
  have many (c : K) (cn : c ≠ 0) : mark T (c • f) = mark T g := by
    have act : c • f ∉ Submodule.span K {g} := fun h =>
      fn ((Submodule.smul_mem_iff _ cn).mp h)
    have a : ∀ t : K, c • f + t • g ≠ 0 := fun t e => act
      (Submodule.mem_span_singleton.mpr ⟨-t,by rw [neg_smul];exact (eq_neg_of_add_eq_zero_left e).symm⟩)
    have b : ∀ t : K, g+t • f ≠ 0 := by
      intro t e
      have tn : t ≠ 0 := fun h => gn (by rwa [h,zero_smul,add_zero] at e)
      exact fn ((Submodule.smul_mem_iff _ tn).mp
        (by rw [eq_neg_of_add_eq_zero_right e];exact Submodule.neg_mem _ (Submodule.subset_span (by simp))))
    have z := along _ _ (P.smul_mem c hf) hg a 1
    rw [one_smul,add_comm] at z
    exact z.symm.trans (along _ _ hg hf b c)
  obtain ⟨p,hp⟩ := mark_poly T 0 f
  have eq : p = C (mark T g) := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : K)).infinite_compl.mono ?_
    intro t ht
    change eval t p = eval t (C (mark T g))
    rw [hp,zero_add,eval_C,many t ht]
  have zero := hp 0
  rw [eq,eval_C,zero_smul,add_zero,mark_zero] at zero
  exact bad g hg gn zero

end
end Moving39
