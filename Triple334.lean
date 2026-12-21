module

public import Free334

@[expose] public section

/-! At z = 4 any two distinct atom word maps have kernels meeting
in dimension at most one. Consequently any three last directions are
independent, as are the corresponding first directions. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem separate_first (w : Window a η) (t s : a.PhysicalAtom) (ne : t.support ≠ s.support) :
    ∃ u, firstAt a t u ≠ 0 ∧ firstAt a s u = 0 := by
  obtain ⟨v,hv⟩ := first_onto a s
  by_contra! h
  apply distinct_first a η w t s ne
  apply Submodule.mem_span_singleton.mpr
  refine ⟨firstAt a t v,?_⟩
  funext i
  let x : P K := Pi.single i 1
  have he : firstAt a s (x - firstAt a s x • v) = 0 := by
    rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  have eq := (not_not.mp (mt (h _ ) (not_not.mpr he)))
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,mul_comm] at eq
  change x ⬝ᵥ t.first = firstAt a t v * (x ⬝ᵥ s.first) at eq
  simpa [x] using eq.symm

omit [IsAlgClosed K] in
theorem joint_zero (t s : a.PhysicalAtom) :
    ∃ u : P K, u ≠ 0 ∧ firstAt a t u = 0 ∧ firstAt a s u = 0 := by
  let T := (firstAt a t).prod (firstAt a s)
  have hn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [P,Module.finrank_prod])
  obtain ⟨u,h,un⟩ := T.ker.ne_bot_iff.mp hn
  exact ⟨u,un,congrArg Prod.fst (LinearMap.mem_ker.mp h),congrArg Prod.snd (LinearMap.mem_ker.mp h)⟩

theorem word_kernel_small (w : Window a η) (hz : finrank K (Z a η) = 4)
    (t s : a.PhysicalAtom) (ne : t.support ≠ s.support)
    (X : Submodule K (Z a η)) (ht : X ≤ (atomWord a η t).ker) (hs : X ≤ (atomWord a η s).ker) :
    finrank K X ≤ 1 := by
  let L := Submodule.span K {s.last} ⊔ Submodule.span K {t.last}
  have dl : finrank K L = 2 := by
    unfold L
    rw [Submodule.finrank_sup_span_singleton (different_last _ _ w hz t s ne),
      finrank_span_singleton s.last_ne_zero]
  let B := a.secondConductorIntoFamily η
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  obtain ⟨u,un,ut,us⟩ := joint_zero a t s
  have blocked_u (z : Z a η) : L ≤ (B z u).ker := by
    apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change a.secondConductorIntoFamily η z u s.last = 0
      rw [atom_rule a η w,us,zero_smul]
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change a.secondConductorIntoFamily η z u t.last = 0
      rw [atom_rule a η w,ut,zero_smul]
  have kill : ∀ z ∈ X, ∀ v, L ≤ (B z v).ker := by
    intro z h v
    apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change a.secondConductorIntoFamily η z v s.last = 0
      rw [atom_rule a η w,LinearMap.mem_ker.mp (hs h),smul_zero]
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change a.secondConductorIntoFamily η z v t.last = 0
      rw [atom_rule a η w,LinearMap.mem_ker.mp (ht h),smul_zero]
  by_contra! big
  let Y := H a η
  have sym : Y ≤ jointSymmetrizer B := H_sym a η w.nonzero
  have range (C) (hc : C ∈ Y) : C.range ≤ L :=
    kills_plane (A := ↥(Z a η)) B nz (dimF η w.nonzero) X big L dl kill C (sym hc)
  have zero (C) (hc : C ∈ Y) : C u = 0 := by
    apply free_four a η w hz
    intro z v
    change B z v (C u) = 0
    rw [sym hc z v u]
    exact blocked_u z (range C hc ⟨v,rfl⟩)
  have dy : 4 ≤ finrank K Y := w.dlow.trans (w.de.trans_eq (dim_H a η).symm)
  have all := all_blocked B L dl u un Y sym dy range zero
  exact no_common_plane B nz hz (dimF η w.nonzero) L dl.ge ⊤
    (by rw [finrank_top];simp [P]) (fun z u _ => all z u)

theorem third_outside (w : Window a η) (hz : finrank K (Z a η) = 4)
    (t s r : a.PhysicalAtom) (ts : t.support ≠ s.support)
    (rt : r.support ≠ t.support) (rs : r.support ≠ s.support) :
    r.last ∉ Submodule.span K {t.last} ⊔ Submodule.span K {s.last} := by
  intro hm
  obtain ⟨_,hx,_,hy,h⟩ := Submodule.mem_sup.mp hm
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have xn : x ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at h
    exact different_last a η w hz r s rs (Submodule.mem_span_singleton.mpr ⟨y,h⟩)
  have yn : y ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at h
    exact different_last a η w hz r t rt (Submodule.mem_span_singleton.mpr ⟨x,h⟩)
  let X := (atomWord a η r).ker
  have e (z : Z a η) (hX : z ∈ X) (u : P K) :
      x • (firstAt a t u • atomWord a η t z) + y • (firstAt a s u • atomWord a η s z) = 0 := by
    rw [← atom_rule a η w,← atom_rule a η w,← map_smul,← map_smul,← map_add,h,
      atom_rule a η w,LinearMap.mem_ker.mp hX,smul_zero]
  have small : finrank K X ≤ 1 := by
    apply word_kernel_small a η w hz t s ts
    · intro z hz'
      obtain ⟨u,ut,us⟩ := separate_first a η w t s ts
      have h := e z hz' u
      rw [us,zero_smul,smul_zero,add_zero] at h
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left xn)).resolve_left ut
    · intro z hz'
      obtain ⟨u,us,ut⟩ := separate_first a η w s t ts.symm
      have h := e z hz' u
      rw [ut,zero_smul,smul_zero,zero_add] at h
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left yn)).resolve_left us
  have hi := (atomWord a η r).range.finrank_le
  rw [dimF η w.nonzero] at hi
  have d := (atomWord a η r).finrank_range_add_finrank_ker
  unfold X at small
  omega

end
end Rank334

#print axioms Rank334.third_outside
