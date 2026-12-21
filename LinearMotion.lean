module

public import ReduceFrame

@[expose] public section

/-! Linear transitions that move a projective configuration
determine a single operator on all but three of its points. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

omit [Fintype I] in
theorem track.linear {f : K → K} {a : K} (h : track 1 f a) (t : K) :
    f t = f 0 + t*a := by
  obtain ⟨p,hp,ha,ev⟩ := h
  rw [← ev t,← ev 0,← ha]
  have eq (x : K) : p.eval x = p.coeff 1*x + p.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
    simp
  rw [eq,eq]
  ring

omit [Fintype I] in
theorem moving_line (u v z : Three K) (hu : u ≠ 0) (W : Set K) (hw : W.Infinite)
    (move : ∀ t ∈ W, ∃ r : K, u+t • z = r • (u+t • v)) (h : z ≠ v) :
    z ∈ Submodule.span K {u} ∧ v ∈ Submodule.span K {u} := by
  let L := Submodule.span K {z-v}
  have on (t : K) (ht : t ∈ W) (hn : t ≠ 0) : u+t • v ∈ L := by
    obtain ⟨r,hr⟩ := move t ht
    have e : (r-1) • (u+t • v) = t • (z-v) := by
      rw [sub_smul,one_smul,← hr,smul_sub]
      abel
    have rn : r-1 ≠ 0 := fun he => smul_ne_zero hn (sub_ne_zero.mpr h)
      (by rw [← e,he,zero_smul])
    apply (L.smul_mem_iff rn).mp
    rw [e]
    exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨t,ht,ht0⟩ := (hw.sdiff (Set.finite_singleton (0 : K))).nonempty
  obtain ⟨s,hs,hst⟩ := (hw.sdiff (Set.toFinite {0,t})).nonempty
  have ht' := on t ht ht0
  have hs' := on s hs (fun e => hst (Or.inl e))
  have hv : v ∈ L := by
    apply (L.smul_mem_iff (sub_ne_zero.mpr
      (show s ≠ t from fun e => hst (Or.inr (Set.mem_singleton_iff.mpr e))))).mp
    rw [sub_smul,show s • v - t • v = (u+s • v)-(u+t • v) from by abel]
    exact L.sub_mem hs' ht'
  have ha : u ∈ L := (L.add_mem_iff_left (L.smul_mem t hv)).mp ht'
  have eq : Submodule.span K {u} = L :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
      (by unfold L;rw [finrank_span_singleton hu,finrank_span_singleton (sub_ne_zero.mpr h)])
  rw [eq]
  exact ⟨(L.sub_mem_iff_left hv).mp (Submodule.subset_span (Set.mem_singleton _)),hv⟩

omit [Fintype I] in
theorem Pencil.comparison {u v : I → Three K} {S : Set I} {T : K → Square3 K}
    (p : Pencil u v S 1 T) (nz : ∀ i, u i ≠ 0) :
    ∃ A : Square3 K, A.det ≠ 0 ∧ ∀ i ∈ S,
    A *ᵥ u i ≠ v i → A *ᵥ u i ∈ Submodule.span K {u i} ∧ v i ∈ Submodule.span K {u i} := by
  obtain ⟨D,hd,h⟩ := p.top
  obtain ⟨c,hc,e⟩ := p.base
  obtain ⟨W,hw,hm⟩ := p.motion
  refine ⟨c⁻¹ • D,?_,?_⟩
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) hd
  intro i hi
  apply moving_line _ _ _ (nz i) W hw
  intro t ht
  obtain ⟨r,hr⟩ := hm t ht i hi
  have eq : T t = c • 1 + t • D := by
    ext a b
    have he : T t a b = T 0 a b + t*D a b := (h a b).linear t
    rw [he,e]
    rfl
  refine ⟨c⁻¹*r,?_⟩
  rw [eq,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec] at hr
  rw [mul_smul,← hr,smul_add,inv_smul_smul₀ hc,smul_mulVec,smul_comm t]

theorem eigen_four (u : I → Three K) (hu : triples u) (S : Set I)
    (hs : 4 ≤ S.ncard) (A : Square3 K) (ha : A.det ≠ 0)
    (nz : ∀ i, u i ≠ 0) (all : ∀ i ∈ S, A *ᵥ u i ∈ Submodule.span K {u i}) :
    ∃ c : K, A = c • 1 := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,jk,li,lj,lk⟩ := select_four S hs
  have det := frameFor_nz u hu i j k l ij ik jk li lj lk
  have fixed (m) (hm : m ∈ S) : ∃ r : K, r ≠ 0 ∧ u m = r • (A *ᵥ u m) := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all _ hm)
    have inj := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha))
    have hn : c ≠ 0 := fun h => nz _ (inj (hc.symm.trans (by rw [h,zero_smul,mulVec_zero])))
    exact ⟨c⁻¹,inv_ne_zero hn,by rw [← hc,inv_smul_smul₀ hn]⟩
  obtain ⟨a,an,ea⟩ := fixed _ hi
  obtain ⟨b,bn,eb⟩ := fixed _ hj
  obtain ⟨c,cn,ec⟩ := fixed _ hk
  obtain ⟨d,dn,ed⟩ := fixed _ hl
  let r := a*b*c*d*A.det
  have rn : r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero an bn) cn) dn) ha
  let F := frameFor u i j k l
  have h : F = r • (A * F) := by
    have e := frame_map A (u i) (u j) (u k) (u l) a b c d
    rw [← ea,← eb,← ec,← ed] at e
    exact e
  have eq := congrArg (fun M => M * F⁻¹) h
  change F * F⁻¹ = (r • (A * F)) * F⁻¹ at eq
  rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr det),
    Matrix.mul_one] at eq
  exact ⟨r⁻¹,by rw [eq,inv_smul_smul₀ rn]⟩

end
end Rank39
