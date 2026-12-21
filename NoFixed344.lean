module

public import Unit344

@[expose] public section

/-! The dual span rules out every common blocked line as soon as
all nonzero evaluations have kernels of dimension at most one. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η b : V K}

omit [Fintype I] in
theorem diagonal_inj : Function.Injective (diagonal K) := by
  intro x y h
  have e := (map_sub (diagonal K) x y).trans (sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ ne
  obtain ⟨v,vn⟩ := exists_ne (0 : Three K)
  have z : ((x-y) ⬝ᵥ s) • v = 0 := DFunLike.congr_fun (DFunLike.congr_fun e v) s
  rw [dotProduct_comm,hs,one_smul] at z
  exact vn z

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

variable (bn : b ≠ 0) (kill : Entire a η b)
    (cap : ∀ u, u ≠ 0 → finrank K (response a η u).ker ≤ 1)
include bn kill cap

theorem exact_line (u : Three K) (un : u ≠ 0) :
    (response a η u).ker = Submodule.span K {b} := by
  symm
  exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (kill u)) ((cap u un).trans_eq (finrank_span_singleton bn).symm)

theorem read_inj (x : V K) (out : x ∉ Submodule.span K {b}) :
    Function.Injective ((normalizedRead a η).flip x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra n
  apply out
  rw [← exact_line bn kill cap v n,LinearMap.mem_ker]
  exact congrArg Subtype.val hv

theorem disjoint_diag (d : finrank K (planeValues a η) ≤ 5)
    (s : V K) (h : diagonal K s ∈ (probes a η).range) : s = 0 := by
  obtain ⟨R,hR⟩ := h
  have eq (u x) : R (normalizedRead a η u x) = (s ⬝ᵥ x) • u :=
    DFunLike.congr_fun (DFunLike.congr_fun hR u) x
  by_contra sn
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have onto : Function.Surjective R := by
    intro u
    exact ⟨_,(eq u x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η)
    (V₂:=Three K) R
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (Three K) = 3 by simp [Three]] at rd
  have out : ¬ coordinateHyperplane s ≤ Submodule.span K {b} := by
    intro sub
    have le := Submodule.finrank_mono sub
    rw [finrank_span_singleton bn] at le
    have hdim := hyper_dim s sn
    omega
  obtain ⟨v,hv,vn⟩ := Set.not_subset.mp out
  have sub : ((normalizedRead a η).flip v).range ≤ R.ker := by
    rintro _ ⟨u,rfl⟩
    change R (normalizedRead a η u v) = 0
    rw [eq,show s ⬝ᵥ v = 0 from hv,zero_smul]
  have lo := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (read_inj bn kill cap v vn),
    show finrank K (Three K) = 3 by simp [Three]] at lo
  omega

theorem no_entire [IsAlgClosed K] (n : Normal a η) (hr : Fintype.card I = 32) : False := by
  obtain ⟨r,one⟩ := show ∃ r, rectWord a η r = 1 by
    have h := n.one
    rw [← rectWord_range a η n.nonzero] at h
    exact h
  have bound := five_bound n.nonzero hr one bn kill
  let U := (probes a η).range
  let W := (coordinateHyperplane b).map (diagonal K)
  have eq : U ⊓ W = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,_,rfl⟩⟩
    rw [disjoint_diag bn kill cap bound s h,map_zero]
    exact Submodule.zero_mem _
  have sub : U ⊔ W ≤ inactive a η r b := by
    apply sup_le (silent_probes kill r)
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨diagonal_mem n.nonzero s,?_⟩
    change (s ⬝ᵥ b) • r = 0
    rw [dotProduct_comm,show b ⬝ᵥ s = 0 from hs,zero_smul]
  have high := (Submodule.finrank_mono sub).trans (inactive_upper n.nonzero hr one bn)
  have dw : finrank K W = 3 := by
    rw [show W = (coordinateHyperplane b).map (diagonal K) from rfl,
      ← (Submodule.equivMapOfInjective _ diagonal_inj _).finrank_eq]
    exact Nat.add_right_cancel (show finrank K (coordinateHyperplane b) + 1 = 3+1 from hyper_dim b bn)
  have du : finrank K U = 3 * finrank K (planeValues a η) := probe_size
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) U W
  rw [eq,finrank_bot,dw,du] at h
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ bn
  have yn : y ≠ 0 := fun e => zero_ne_one (by rw [← hy,e,zero_dotProduct])
  let H := coordinateHyperplane y
  let T := (normalizedRead a η).flip.domRestrict H
  have nz : ∀ x u, T x u = 0 → x = 0 ∨ u = 0 := by
    intro x u e
    by_cases un : u = 0
    · exact Or.inr un
    have mem : x.val ∈ (response a η u).ker := congrArg Subtype.val e
    rw [exact_line bn kill cap u un] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have z : y ⬝ᵥ x.val = 0 := x.property
    rw [← hc,dotProduct_smul,hy,smul_eq_mul,mul_one] at z
    exact Or.inl (Subtype.ext (hc.symm.trans (by rw [z,zero_smul];rfl)))
  have dh : 3 ≤ finrank K H := by unfold H;have := hyper_dim y yn;omega
  have lo := Rank334.nonsingular_target (K:=K) (A:=↥H) (T:=↥(planeValues a η)) dh T nz
  omega

omit bn kill cap in
theorem high_zero [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) :
    finrank K (D a η) = 0 ∧ 8 ≤ finrank K (Z a η) := by
  apply (large a η hr n z).resolve_right
  rintro ⟨_,_,_,_,_,L,d,fixed⟩
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp d.ge)
  have h : Entire a η x := by
    intro v
    rw [← LinearMap.mem_ker,response_kernel]
    exact fixed v hx
  apply no_entire xn h _ n hr
  intro u un
  rw [response_kernel]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η n.nonzero
    omega
  exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
    (show finrank K (V K) = 4 by simp [V]) hf z u un

end
end Rect33

#print axioms Rect33.high_zero
