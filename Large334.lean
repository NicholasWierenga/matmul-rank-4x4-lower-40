module

public import RowBudget334

@[expose] public section

/-! At z = 3, three last directions are independent by the row
budget. Joint symmetry then gives three independent first directions
and four independent last directions. -/
namespace Rank334.Three
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem different_last (w : Window a η) (hz : finrank K (Z a η) = 3)
    (t s : a.PhysicalAtom) (ne : t.support ≠ s.support) :
    t.last ∉ Submodule.span K {s.last} := by
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨v,hv⟩ := first_onto a s
  let k := firstAt a t v
  have ex : ∃ u, firstAt a t u ≠ k * firstAt a s u := by
    by_contra! eq
    apply distinct_first a η w t s ne
    apply Submodule.mem_span_singleton.mpr
    refine ⟨k,?_⟩
    funext j
    have h := eq (Pi.single j 1)
    change Pi.single j (1 : K) ⬝ᵥ t.first = k * (Pi.single j (1 : K) ⬝ᵥ s.first) at h
    simpa using h.symm
  obtain ⟨u,hu⟩ := ex
  apply t.last_ne_zero
  have h := w.low
  have d := w.de
  apply no_common a η w (by omega) (by omega)
  intro z x
  have eq (y : P K) : firstAt a t y • atomWord a η t z =
      firstAt a s y • (c • atomWord a η s z) := by
    rw [← atom_rule a η w t z y,← hc,map_smul,atom_rule a η w s z y,smul_comm]
  have ev := eq v
  rw [hv,one_smul] at ev
  have e := eq u
  rw [← ev,smul_smul,mul_comm] at e
  have h : atomWord a η t z = 0 := by
    apply Subtype.ext
    funext j
    by_contra h0
    exact hu (mul_right_cancel₀ (show (atomWord a η t z).val j ≠ 0 from h0)
      (congrFun (congrArg Subtype.val e) j))
  rw [atom_rule a η w t z x,h,smul_zero]

theorem third_outside (w : Window a η) (hz : finrank K (Z a η) = 3)
    (t s r : a.PhysicalAtom) (ts : t.support ≠ s.support)
    (rt : r.support ≠ t.support) (rs : r.support ≠ s.support) :
    r.last ∉ Submodule.span K {t.last} ⊔ Submodule.span K {s.last} := by
  intro hm
  apply no_row_plane a w.length ![t,s,r] _ _ _ (L :=
    Submodule.span K {t.last} ⊔ Submodule.span K {s.last})
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ts h).elim
    · exact (rt h.symm).elim
    · exact (ts h.symm).elim
    · rfl
    · exact (rs h.symm).elim
    · exact (rt h).elim
    · exact (rs h).elim
    rfl
  · rw [Submodule.finrank_sup_span_singleton (different_last a η w hz s t ts.symm),
      finrank_span_singleton t.last_ne_zero]
  intro j
  fin_cases j
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact hm

theorem dim_three (w : Window a η) (hz : finrank K (Z a η) = 3)
    (r s t : a.PhysicalAtom) (rs : r.support ≠ s.support)
    (rt : r.support ≠ t.support) (st : s.support ≠ t.support) :
    finrank K (threeLast a r s t) = 3 := by
  unfold threeLast
  rw [Submodule.finrank_sup_span_singleton
        (third_outside a η w hz r s t rs rt.symm st.symm),
      Submodule.finrank_sup_span_singleton (different_last a η w hz s r rs.symm),
      finrank_span_singleton r.last_ne_zero]

theorem first_triple (w : Window a η) (hz : finrank K (Z a η) = 3)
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

theorem word_triple (w : Window a η) (hz : finrank K (Z a η) = 3)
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

theorem last_four (w : Window a η) (hz : finrank K (Z a η) = 3)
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

section
variable (t : Fin 4 → a.PhysicalAtom) (w : Window a η)
  (hz : finrank K (Z a η) = 3) (ht : Function.Injective (fun j => (t j).support))
include w hz ht
theorem last_total :
    (threeLast a (t 0) (t 1) (t 2)) ⊔ Submodule.span K {(t 3).last} = ⊤ := by
  have ne (i j : Fin 4) (h : i ≠ j) : (t i).support ≠ (t j).support := fun e => h (ht e)
  have out := last_four a η w hz (t 0) (t 1) (t 2) (t 3)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  apply Submodule.eq_top_of_finrank_eq
  rw [Submodule.finrank_sup_span_singleton out,dim_three a η w hz (t 0) (t 1) (t 2)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))]
  simp

theorem last_frame : Nonempty (LastFrame a t) := by
  let T := Fintype.linearCombination K (fun j => (t j).last)
  have basis (i : Fin 4) : T (Pi.single i 1) = (t i).last := by
    simp [T,Fintype.linearCombination_apply,Pi.single_apply]
  have sub (i : Fin 4) : Submodule.span K {(t i).last} ≤ T.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,basis i⟩
  have sur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← last_total a η t w hz ht]
    exact sup_le (sup_le (sup_le (sub 0) (sub 1)) (sub 2)) (sub 3)
  let e : S K ≃ₗ[K] S K := LinearEquiv.ofBijective T
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let y := fun j => (dotProductEquiv K (Fin 4)).symm
    ((LinearMap.proj j).comp e.symm.toLinearMap)
  have eval (x : S K) (j : Fin 4) : x ⬝ᵥ y j = e.symm x j :=
    (dotProduct_comm _ _).trans (DFunLike.congr_fun
      ((dotProductEquiv K (Fin 4)).apply_symm_apply ((LinearMap.proj j).comp e.symm.toLinearMap)) x)
  refine ⟨y,?_,?_⟩
  · intro i j
    rw [eval,← basis]
    change e.symm (e (Pi.single i 1)) j = _
    rw [LinearEquiv.symm_apply_apply]
    simp [Pi.single_apply,eq_comm]
  intro x
  simp_rw [eval]
  rw [← Fintype.linearCombination_apply]
  exact e.apply_symm_apply _

end

end
end Rank334.Three

#print axioms Rank334.Three.first_triple
#print axioms Rank334.Three.last_frame