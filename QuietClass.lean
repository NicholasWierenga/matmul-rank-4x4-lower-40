module

public import OutputControl

@[expose] public section

/-! On a single multiplier class, quiet words occupy at most
one dimension. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


def Class (a : Square K I) (η : V K) (G : Set I) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, ∀ m ∈ Rank344.M a η, m i = m j

variable {G : Set I}

theorem class_of_rank (one : (1 : I → K) ∈ Rank344.M a η)
    (small : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 1) :
    Class a η G := by
  intro i hi j hj m hm
  let R := coordinateRestriction (Rank344.M a η) G
  let x := R ⟨1,one⟩
  have xn : x ≠ 0 := fun e => one_ne_zero (congrFun e ⟨i,hi⟩)
  have le : Submodule.span K {x} ≤ R.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (small.trans_eq (finrank_span_singleton xn).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge
    (show R ⟨m,hm⟩ ∈ R.range from ⟨_,rfl⟩))
  exact (congrFun hc ⟨i,hi⟩).symm.trans (congrFun hc ⟨j,hj⟩)

namespace Class
variable (same : Class a η G)
include same

theorem columns {i j : I} (hi : i ∈ G) (hj : j ∈ G) :
    a.U i *ᵥ η = a.U j *ᵥ η := by
  funext k
  have h := same i hi j hj _ (words_mem a η (Pi.single k 1))
  rw [words_apply,words_apply,single_dotProduct,single_dotProduct,one_mul,one_mul] at h
  exact h

theorem split [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 38)
    (i : I) (hi : i ∈ G) : (∀ j ∈ G, a.U j = a.U i) ∨ G.ncard ≤ 2 := by
  by_cases all : ∀ j ∈ G, a.U j = a.U i
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨j,hj,hne⟩ := all
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η prep.hη prep.h1
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i}
  have col (k) (hk : k ∈ G) (hne : a.U k ≠ a.U i) :
      (a.U k).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    have h := same.columns hk hi
    have pair := prep.hdir k i (by
      intro r s
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from h,mul_comm])
    exact common_columns _ _ η _ hp h rfl hne pair
  have cols : ∀ k ∈ G, (a.U k).transpose ∈ matricesInto (S := Fin 4) L := by
    intro k hk
    by_cases he : a.U k = a.U i
    · rw [he]; exact (col j hj hne).2
    exact (col k hk he).1

  exact line_count a prep.hn hr.le G L (finrank_span_singleton hp) cols

theorem quiet_cap [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 38)
    (N : Submodule K (I → K)) (sub : N ≤ quiet a η) (i : I) (hi : i ∈ G) :
    finrank K (coordinateSection K N G) ≤ 1 := by
  let T := coordinateEval (coordinateSection K N G) i
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    obtain ⟨yn,supp⟩ := mem_coordinateSection.mp y.property
    have yi : y.val i = 0 := hy
    by_contra nn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show y.val ≠ 0 from fun h => nn (Subtype.ext h))
    have act (k : I) (hk : y.val k ≠ 0) : k ∈ G \ {i} :=
      ⟨by_contra (fun e => hk (supp k e)),fun h => hk ((congrArg y.val h).trans yi)⟩
    have silent : gammaOut a y.val = 0 := by
      obtain ⟨r,ru⟩ := a.exists_normalizing_row η prep.hη prep.h1
      have e : words a η r = 1 := funext (fun k => (words_apply a η r k).trans (ru k))
      have h : gammaOut a (words a η r * y.val) = 0 := quiet_iff.mp (sub yn) r
      rwa [e,one_mul] at h
    apply no_redundancy hr y.val silent j hj
    intro k hk
    rcases same.split prep hr i hi with all|few
    · exact (all _ (act k hk).1).trans (all _ (act j hj).1).symm
    have tiny : (G \ {i}).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by
      rw [Set.ncard_sdiff_singleton_of_mem hi]; omega)
    exact congrArg a.U (tiny (act k hk) (act j hj))
  rw [← LinearMap.finrank_range_of_inj inj]
  exact T.range.finrank_le.trans_eq (finrank_self K)

end Class
end
end High39.Last
