module

public import Triple334

@[expose] public section

/-! Every four distinct atoms have a basis of last directions.
The pair of word maps attached to any two in the frame is an
isomorphism from the second conductor to two copies of F. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

def threeLast (r s t : a.PhysicalAtom) :=
  (Submodule.span K {r.last} ⊔ Submodule.span K {s.last}) ⊔ Submodule.span K {t.last}

theorem dim_three (w : Window a η) (hz : finrank K (Z a η) = 4)
    (r s t : a.PhysicalAtom) (rs : r.support ≠ s.support)
    (rt : r.support ≠ t.support) (st : s.support ≠ t.support) :
    finrank K (threeLast a r s t) = 3 := by
  unfold threeLast
  rw [Submodule.finrank_sup_span_singleton
        (third_outside a η w hz r s t rs rt.symm st.symm),
      Submodule.finrank_sup_span_singleton (different_last a η w hz s r rs.symm),
      finrank_span_singleton r.last_ne_zero]

theorem last_blocks (w : Window a η) (t : a.PhysicalAtom) (u : P K) (hu : firstAt a t u = 0) :
    t.last ∈ blocked (a.secondConductorIntoFamily η) u := by
  apply mem_blocked.mpr
  intro z
  rw [atom_rule a η w,hu,zero_smul]

theorem first_triple (w : Window a η) (hz : finrank K (Z a η) = 4)
    (r s t : a.PhysicalAtom) (rs : r.support ≠ s.support)
    (rt : r.support ≠ t.support) (st : s.support ≠ t.support)
    (u : P K) (un : u ≠ 0) (ur : firstAt a r u = 0) (us : firstAt a s u = 0) :
    firstAt a t u ≠ 0 := by
  intro ut
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have sub : threeLast a r s t ≤ blocked (a.secondConductorIntoFamily η) u :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (last_blocks _ _ w _ _ ur))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (last_blocks _ _ w _ _ us)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (last_blocks _ _ w _ _ ut))
  have high := blocked_cap (K := K) (A := ↥(Z a η)) _ nz (by omega) (dimF η w.nonzero) u un
  have e := (Submodule.finrank_mono sub).trans high
  rw [dim_three a η w hz r s t rs rt st] at e
  omega

theorem word_triple (w : Window a η) (hz : finrank K (Z a η) = 4)
    (r s t : a.PhysicalAtom) (rs : r.support ≠ s.support)
    (rt : r.support ≠ t.support) (st : s.support ≠ t.support)
    (z : Z a η) (zr : atomWord a η r z = 0) (zs : atomWord a η s z = 0)
    (zt : atomWord a η t z = 0) : z = 0 := by
  by_contra zn
  let B := a.secondConductorIntoFamily η
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have inj : Function.Injective (B z) := by
    intro x y h
    exact sub_eq_zero.mp ((nz z (x-y) (by rw [map_sub,h,sub_self])).resolve_left zn)
  have vanish (q : a.PhysicalAtom) (h : atomWord a η q z = 0) (u : P K) :
      Submodule.span K {q.last} ≤ (B z u).ker := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change a.secondConductorIntoFamily η z u q.last = 0
    rw [atom_rule a η w,h,smul_zero]
  have kill (u : P K) : threeLast a r s t ≤ (B z u).ker :=
    sup_le (sup_le (vanish r zr u) (vanish s zs u)) (vanish t zt u)
  have high := finrank_le_annihilator_capacity (threeLast a r s t) ⊤ (B z)
    inj (fun _ => le_top) kill
  rw [dim_three a η w hz r s t rs rt st,finrank_top,dimF η w.nonzero,
    show finrank K (Fin 4 → K) = 4 by simp,show finrank K (Fin 3 → K) = 3 by simp] at high
  omega

theorem last_four (w : Window a η) (hz : finrank K (Z a η) = 4)
    (r s t q : a.PhysicalAtom) (rs : r.support ≠ s.support)
    (rt : r.support ≠ t.support) (st : s.support ≠ t.support)
    (qr : q.support ≠ r.support) (qs : q.support ≠ s.support) (qt : q.support ≠ t.support) :
    q.last ∉ threeLast a r s t := by
  intro h
  obtain ⟨_,h₀,_,hz',h⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  obtain ⟨_,hx,_,hy,rfl⟩ := Submodule.mem_sup.mp h₀
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have xn : x ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at h
    exact third_outside a η w hz s t q st qs qt
      (Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨y,rfl⟩,
        _,Submodule.mem_span_singleton.mpr ⟨z,rfl⟩,h⟩)
  have yn : y ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at h
    exact third_outside a η w hz r t q rt qr qt
      (Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨x,rfl⟩,
        _,Submodule.mem_span_singleton.mpr ⟨z,rfl⟩,h⟩)
  have zn : z ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at h
    exact third_outside a η w hz r s q rs qr qs
      (Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨x,rfl⟩,
        _,Submodule.mem_span_singleton.mpr ⟨y,rfl⟩,h⟩)
  have kn : (atomWord a η q).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [hz,dimF η w.nonzero]; decide)
  obtain ⟨v,hv,vn⟩ := (atomWord a η q).ker.ne_bot_iff.mp kn
  have eq (u : P K) :
      x • (firstAt a r u • atomWord a η r v) + y • (firstAt a s u • atomWord a η s v) +
      z • (firstAt a t u • atomWord a η t v) = 0 := by
    rw [← atom_rule a η w,← atom_rule a η w,← atom_rule a η w,← map_smul,← map_smul,
      ← map_smul,← map_add,← map_add,h,atom_rule a η w,LinearMap.mem_ker.mp hv,smul_zero]
  apply vn
  apply word_triple a η w hz r s t rs rt st
  · obtain ⟨u,un,us,ut⟩ := joint_zero a s t
    have ur := first_triple a η w hz s t r st rs.symm rt.symm u un us ut
    have e := eq u
    rw [us,ut,zero_smul,zero_smul,smul_zero,smul_zero,add_zero,add_zero] at e
    exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left xn)).resolve_left ur
  · obtain ⟨u,un,ur,ut⟩ := joint_zero a r t
    have us := first_triple a η w hz r t s rt rs st.symm u un ur ut
    have e := eq u
    rw [ur,ut,zero_smul,zero_smul,smul_zero,smul_zero,zero_add,add_zero] at e
    exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left yn)).resolve_left us
  · obtain ⟨u,un,ur,us⟩ := joint_zero a r s
    have ut := first_triple a η w hz r s t rs rt st u un ur us
    have e := eq u
    rw [ur,us,zero_smul,zero_smul,smul_zero,smul_zero,zero_add,zero_add] at e
    exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left zn)).resolve_left ut

end
end Rank334

#print axioms Rank334.last_four
