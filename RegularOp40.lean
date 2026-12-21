module

public import RegularCase40
public import ColumnsThree40

@[expose] public section

/-! Evaluation coordinates for a regular projected four-space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}

structure RegularPoint (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) (u : P3 K) : Prop extends Regular a η J R f where
  un : u ≠ 0
  test : Function.Bijective (evalH a η J u)

namespace RegularPoint
open Five39.Corner
variable (c : RegularPoint a η J R f u)
include c

def coord : projected a η J ≃ₗ[K] V K :=
  LinearEquiv.ofBijective (evalH a η J u) c.test

def op : P3 K →ₗ[K] End K (V K) where
  toFun v := (evaluatedRows a η J v).comp c.coord.symm.toLinearMap
  map_add' v w := by rw [map_add,LinearMap.add_comp]
  map_smul' t v := by rw [map_smul,LinearMap.smul_comp];rfl

theorem eval_action (v : P3 K) (T : projected a η J) :
    c.op v (evalH a η J u T) = evalH a η J v T := by
  change evaluatedRows a η J v (c.coord.symm (c.coord T)) = _
  rw [LinearEquiv.symm_apply_apply,evaluatedRows_apply]

theorem unit (x : V K) : c.op u x = x := by
  obtain ⟨T,rfl⟩ := c.test.2 x
  exact c.eval_action u T

theorem base_inj : Function.Injective (base a η J u) := by
  have hk : finrank K (evalH a η J u).ker ≤ 1 := by
    rw [LinearMap.ker_eq_bot.mpr c.test.1,finrank_bot];decide
  exact c.test.1.comp (rank_injective a η J c.rd.core.hη c.loss u hk)

theorem codim : finrank K (base a η J u).range + 1 = finrank K (V K) := by
  rw [LinearMap.finrank_range_of_inj c.base_inj,c.d]
  simp [V]

theorem op_base (v : P3 K) (d : D3 a η J) :
    c.op v (base a η J u d) = evalH a η J u (Y a η J d v) := by
  change c.op v (evalH a η J u (Y a η J d u)) = _
  rw [eval_action,symY a η J c.rd.core.hη]

theorem commute_base (v w : P3 K) (x : V K) (hx : x ∈ (base a η J u).range) :
    c.op v (c.op w x) = c.op w (c.op v x) := by
  obtain ⟨d,rfl⟩ := hx
  rw [op_base,op_base,eval_action,eval_action,symY a η J c.rd.core.hη]

theorem wide_op (v : P3 K) (vn : v ≠ 0) : 0 < finrank K (c.op v).range := by
  have low := Rank38.row_cap a η J R c.rd.core v vn
  have up := chart_upper a η J c.rd.core.hη
  have high := c.cost
  have dim := (evalH a η J v).finrank_range_add_finrank_ker
  rw [c.b] at dim
  have sub : (evalH a η J v).range ≤ (c.op v).range := by
    rintro _ ⟨T,rfl⟩
    exact ⟨_,c.eval_action v T⟩
  exact (show 0 < finrank K (evalH a η J v).range from by omega).trans_le
    (Submodule.finrank_mono sub)

theorem avoids (v w : P3 K) (sl : Slice a η J u v w) :
    Avoids (c.op v) (c.op w) (base a η J u).range := by
  rintro _ ⟨d,rfl⟩ p q hv hw
  by_cases h : d = 0
  · rw [h,map_zero]
  have h1 : Y a η J d v = p • Y a η J d u := by
    apply c.test.1
    rw [map_smul,← c.op_base]
    exact hv
  have h2 : Y a η J d w = q • Y a η J d u := by
    apply c.test.1
    rw [map_smul,← c.op_base]
    exact hw
  have sub : (Y a η J d).range ≤ Submodule.span K {Y a η J d u} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,r,s,rfl⟩ := sl.all x
    rw [map_add,map_add,map_smul,map_smul,map_smul,h1,h2]
    have mem : Y a η J d u ∈ Submodule.span K {Y a η J d u} :=
      Submodule.subset_span (Set.mem_singleton _)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ mem)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem))
  have bad := (c.loss d h).trans (Submodule.finrank_mono sub)
  have nz : Y a η J d u ≠ 0 := fun he => h (c.base_inj
    (show base a η J u d = base a η J u 0 by
      rw [map_zero]; change evalH a η J u (Y a η J d u) = 0;rw [he,map_zero]))
  rw [finrank_span_singleton nz] at bad
  contradiction

variable [IsAlgClosed K]

theorem basis : ∃ v w, Slice a η J u v w := by
  have hle : ¬ (⊤ : Submodule K (P3 K)) ≤ Submodule.span K {u} := fun h => by
    have h' := Submodule.finrank_mono h
    simp [P3,finrank_span_singleton c.un] at h'
  obtain ⟨v,_,hout⟩ := Set.not_subset.mp hle
  exact ⟨v,slice_exists a η J u v c.rd.core.h1 ⟨c.un,hout⟩⟩

theorem commute (v w : P3 K) (x : V K) : c.op v (c.op w x) = c.op w (c.op v x) := by
  obtain ⟨b,d,sl⟩ := c.basis
  have hc := comm_of_avoids _ _ _ (c.avoids _ _ sl) c.codim (c.commute_base _ _)
  obtain ⟨p,q,r,rfl⟩ := sl.all v
  obtain ⟨s,t,l,rfl⟩ := sl.all w
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,c.unit,hc,smul_add,smul_smul,mul_comm]
  abel

omit [IsAlgClosed K] in
theorem no_scalar (v : P3 K) (ind : Independent u v) (p : K)
    (e : ∀ x, c.op v x = p • x) : False := by
  have nz : v - p • u ≠ 0 := fun he =>
    ind.out (Submodule.mem_span_singleton.mpr ⟨p,(sub_eq_zero.mp he).symm⟩)
  have h := c.wide_op _ nz
  have zero : c.op (v - p • u) = 0 := by
    apply LinearMap.ext
    intro x
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,e,c.unit,sub_self]
    rfl
  rw [zero,LinearMap.range_zero,finrank_bot] at h
  contradiction

theorem fill (v : P3 K) (ind : Independent u v) :
    (base a η J u).range ⊔ (base a η J u).range.map (c.op v) = ⊤ := by
  obtain ⟨b,d,sl⟩ := c.basis
  let A := (base a η J u).range
  have lt : A < A ⊔ A.map (c.op v) := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro sub
    have hi : ∀ x ∈ A, c.op v x ∈ A :=
      fun x hx => sub (Submodule.mem_sup_right ⟨x,hx,rfl⟩)
    obtain ⟨p,e⟩ := central_scalar _ _ _ (c.avoids b d sl) c.codim (c.commute _ _)
      (c.op v) (c.commute _ _) (c.commute _ _) hi
    exact c.no_scalar v ind p e
  have h := Submodule.finrank_lt_finrank_of_lt lt
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (c.codim.ge.trans h)

theorem plane_move {v : P3 K} (ind : Independent u v)
    {z : I → K} {B C : M4 K}
    (hb : a.toCoefficients.beta B = word a η J u * z)
    (hc : a.toCoefficients.beta C = word a η J v * z)
    (x : V K) : c.op v x ᵥ* B = x ᵥ* C := by
  have ok (d : D3 a η J) (p : P3 K) :
      c.op v (evalH a η J p (Y a η J d u)) ᵥ* B = evalH a η J p (Y a η J d u) ᵥ* C := by
    rw [symY a η J c.rd.core.hη d u p,c.eval_action,symY a η J c.rd.core.hη d p v,
      symY a η J c.rd.core.hη d p u]
    change p ᵥ* (J * first a η J d v) ᵥ* B = p ᵥ* (J * first a η J d u) ᵥ* C
    rw [vecMul_vecMul,vecMul_vecMul,Matrix.mul_assoc,Matrix.mul_assoc,mutual_pair _ hb hc]
  have h := (c.fill v ind).ge (show x ∈ (⊤ : Submodule K (V K)) from trivial)
  obtain ⟨_,⟨d,rfl⟩,_,⟨_,⟨e,rfl⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  have ev : c.op v (base a η J u e) = evalH a η J v (Y a η J e u) :=
    c.eval_action _ _
  rw [ev,map_add,add_vecMul,add_vecMul,ok e v]
  exact congrArg (· + _) (ok d u)

end RegularPoint
end
end Length39.Three

#print axioms Length39.Three.RegularPoint.plane_move
