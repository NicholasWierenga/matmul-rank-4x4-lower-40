module

public import OrbitStep344

@[expose] public section

/-! A cyclic operator with every left eigenfunctional nonzero
on the corresponding eigenspace has a basis of distinct roots. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

variable {X : End K W} {b : W}

structure Split (X : End K W) where
  B : Basis (Fin 4) K W
  c : Fin 4 → K
  inj : Function.Injective c
  eigen : ∀ j, X (B j) = c j • B j

theorem diagonalize [IsAlgClosed K] (h : Cyclic X b)
    (hit : ∀ l : Dual K W, l ≠ 0 → ∀ c : K, (∀ v, l (X v) = c * l v) →
      ∃ v : W, X v = c • v ∧ l v ≠ 0) : Nonempty (Split X) := by
  classical
  let S : Set W := {v | ∃ c : K, X v = c • v}
  let L := Submodule.span K S
  have all : L = ⊤ := by
    by_contra hn
    have size : finrank K L ≤ 3 := by
      have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
      rw [finrank_top,h.dim] at lt
      omega
    have stable : Stable X L := by
      change L ≤ L.comap X
      apply Submodule.span_le.mpr
      rintro v ⟨c,hc⟩
      change X v ∈ L
      rw [hc]
      exact L.smul_mem c (Submodule.subset_span (show v ∈ S from ⟨c,hc⟩))
    obtain ⟨c,le,d⟩ := cover h L stable size
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt
      (lt_top_iff_ne_top.mpr (show (minus X c).range ≠ ⊤ from by
        intro e;rw [e,finrank_top,h.dim] at d;omega))
    obtain ⟨l,ln,sub⟩ := Submodule.exists_le_ker_of_notMem hx
    have eig (v : W) : l (X v) = c * l v := by
      have e := LinearMap.mem_ker.mp (sub (show minus X c v ∈ (minus X c).range from ⟨v,rfl⟩))
      rwa [subtract,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
    obtain ⟨v,hv,vn⟩ := hit l (fun e => ln (DFunLike.congr_fun e x)) c eig
    exact vn (sub (le (Submodule.subset_span (show v ∈ S from ⟨c,hv⟩))))
  obtain ⟨A,inside,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (id : W → W)) (Set.empty_subset S)
  have indep : LinearIndependent K (fun i : A => i.val) := hi
  have span : ⊤ ≤ Submodule.span K (Set.range fun i : A => i.val) := by
    rw [← all,show (Set.range fun i : A => i.val) = A from Subtype.range_coe]
    apply Submodule.span_le.mpr
    simpa only [Set.image_id] using hs
  let B := Basis.mk indep span
  let _ : Finite A := indep.finite
  let _ := Fintype.ofFinite A
  have card : Fintype.card A = 4 := (finrank_eq_card_basis B).symm.trans h.dim
  let C := B.reindex (Fintype.equivFinOfCardEq card)
  have mem (i) : C i ∈ S := by
    unfold C B
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact inside (Subtype.property _)
  choose c hc using (show ∀ i, ∃ c : K, X (C i) = c • C i from mem)
  refine ⟨C,c,?_,hc⟩
  intro i j e
  by_contra ne
  have ci : C i ∈ (minus X (c i)).ker := by rw [LinearMap.mem_ker,subtract,hc,sub_self]
  have cj : C j ∈ (minus X (c i)).ker := by rw [LinearMap.mem_ker,subtract,hc,e,sub_self]
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ci)
    ((ray_dim h (c i)).trans_eq (finrank_span_singleton (C.ne_zero i)).symm)
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (eq.ge cj)
  have bad := congrArg (C.coord j) hk
  simp [Basis.coord_apply,ne] at bad

end
end Rect33.Orbit
#print axioms Rect33.Orbit.diagonalize

