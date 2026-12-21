module

public import Corner
public import Avoids

@[expose] public section

/-! All coordinate operators commute. Their centralizer is detected
by its image modulo the distinguished hyperplane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

namespace Corner
variable (c : Corner a η J u)
include c

theorem avoids (v w : P3 K) (sl : Slice a η J u v w) :
    Avoids (c.op v) (c.op w) (base a η J u).range := by
  rintro _ ⟨d,rfl⟩ p q hv hw
  by_cases h : d = 0
  · rw [h,map_zero]
  have h1 : Y a η J d v = p • Y a η J d u := by
    apply c.eval_inj
    rw [map_smul,← c.op_base]
    exact hv
  have h2 : Y a η J d w = q • Y a η J d u := by
    apply c.eval_inj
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
  exact ⟨v,slice_exists a η J u v c.one ⟨c.un,hout⟩⟩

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

end Corner
end
end Five39

#print axioms Five39.Corner.fill
