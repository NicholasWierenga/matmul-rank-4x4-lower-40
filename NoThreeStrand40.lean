module

public import CorrectStrand40

@[expose] public section

/-! Saturation at a row of low rank forces the corrected word
to vanish in a chosen position. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System
open FiveVar
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}


namespace Restricted
variable [IsAlgClosed K] (A : FixedCharts a η S 5 D)
include A

theorem no_one (C : Common a η) (four : finrank K (fullZ a η) = 4) : False := by
  have top : angles C.q = ⊤ := top_unique (fun g _ => ⟨C.σ g,LinearMap.ext (C.law g)⟩)
  have dim : finrank K (angles C.q) = 4 := by rw [top,finrank_top];simp [V]
  obtain ⟨f,hf⟩ := A.base.data.win.live
  obtain ⟨w,wn,inc⟩ := correction A C.nonzero (by omega : 3 ≤ finrank K (angles C.q))
    ⟨f,hf,top.ge trivial⟩
  let p := A.base.data.win.prep
  obtain ⟨i,hi⟩ := Function.ne_iff.mp wn
  obtain ⟨u,un,off,drop⟩ := Twins.choose_drop p A.dim i
  let X := (strands C.q).map (LinearMap.mulLeft K (words a η u))
  have lo : 7 ≤ finrank K X := by
    have d := near_rank p (strands_le p (Submodule.mem_span_singleton_self C.q)) un
    rw [strands_dim p C.nonzero,dim,four,finrank_span_singleton C.nonzero] at d
    exact Nat.le_of_succ_le_succ d
  let B := smallCode a η (coordinateOrthogonal (evalAt D u).range)
  have hi' : finrank K (B ⊔ Submodule.span K {w} : Submodule K (I → K)) ≤ 7 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span K {w})
    rw [finrank_span_singleton wn] at h
    have six : finrank K B ≤ 6 := small_six p drop
    omega
  have eq := Submodule.eq_of_le_of_finrank_le (inc u) (hi'.trans lo)
  obtain ⟨x,_,e⟩ := eq.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  change words a η u * x = w at e
  exact hi ((congrFun e.symm i).trans (by rw [Pi.mul_apply,off,zero_mul];rfl))

theorem no_pair {q t : QuotB a η} {W : Submodule K (QuotB a η)}
    (four : finrank K (fullZ a η) = 4) (two : finrank K W = 2)
    (high : 11 ≤ finrank K (conductor (extensionBy a η W) (Rank344.M a η)))
    (hq : q ∈ W) (ht : t ∈ W) (qn : q ≠ 0) (out : t ∉ Submodule.span K {q})
    (liveq : (S ∩ (angles q : Set (V K))).Nonempty)
    (livet : (S ∩ (angles t : Set (V K))).Nonempty) : False := by
  let p := A.base.data.win.prep
  have tn : t ≠ 0 := fun e => out (e.symm ▸ Submodule.zero_mem _)
  have bq := small_loss p W two hq qn high
  have bt := small_loss p W two ht tn high
  have aq : 3 ≤ finrank K (angles q) := by
    rw [strands_dim p qn,four] at bq
    omega
  have at' : 3 ≤ finrank K (angles t) := by
    rw [strands_dim p tn,four] at bt
    omega
  obtain ⟨w,wn,hq'⟩ := correction A qn aq liveq
  obtain ⟨z,_,ht'⟩ := correction A tn at' livet
  obtain ⟨i,hi⟩ := Function.ne_iff.mp wn
  obtain ⟨u,un,off,drop⟩ := Twins.choose_drop p A.dim i
  let E := strands q ⊔ strands t
  have big : 10 ≤ finrank K E := by
    have ov := (Submodule.finrank_mono (strands_overlap p out)).trans four.le
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (strands q) (strands t)
    unfold E
    omega
  let X := E.map (LinearMap.mulLeft K (words a η u))
  have lo : 8 ≤ finrank K X := by
    have d := near_rank p (sup_le (strands_le p hq) (strands_le p ht)) un
    rw [two] at d
    exact (show ∀ x : ℕ,10 ≤ x+2 → 8 ≤ x by omega) _ (big.trans d)
  let B := smallCode a η (coordinateOrthogonal (evalAt D u).range)
  let L := B ⊔ (Submodule.span K {w} ⊔ Submodule.span K {z})
  have hi' : finrank K L ≤ 8 := (Twins.short_two_extra B w z).trans
    (Nat.add_le_add_right (small_six p drop) 2)
  have sub : X ≤ L := by
    unfold X E
    rw [Submodule.map_sup]
    exact sup_le ((hq' u).trans (sup_le_sup le_rfl le_sup_left))
      ((ht' u).trans (sup_le_sup le_rfl le_sup_right))
  have eq := Submodule.eq_of_le_of_finrank_le sub (hi'.trans lo)
  obtain ⟨x,_,e⟩ := eq.ge (Submodule.mem_sup_right
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w)))
  change words a η u * x = w at e
  exact hi ((congrFun e.symm i).trans (by rw [Pi.mul_apply,off,zero_mul];rfl))

theorem impossible (J : Case a η S v) : False := by
  by_cases one : finrank K (defects a η S v) = 1
  · obtain ⟨C⟩ := section_of_one J.toJump one
    exact no_one A C J.core_four
  have two : finrank K (defects a η S v) = 2 := by
    have pos := J.positive
    have cap := J.at_most_two
    omega
  have sub : pool a η S ≤ conductor (lifted a η S v) (Rank344.M a η) := fun _ hx =>
    mem_conductor.mpr (fun _ hm => J.prod_le (Submodule.mul_mem_mul hm hx))
  have high := (J.toJump.lower 2 le_rfl (by decide) two.ge).trans (Submodule.finrank_mono sub)
  rw [two] at high
  let Q := globalDefect a η
  have hit (g) (hg : g ∈ S) (q) (hq : q ∈ values Q v g) : g ∈ angles q := by
    obtain ⟨z,hz,e⟩ := hq
    refine ⟨(g ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change Q ((g ⬝ᵥ v) • z) u = (g ⬝ᵥ u) • q
    rw [← show Q z v = q from e,map_smul,LinearMap.smul_apply,
      fibre_value Q g z hz v (J.good g hg) u,smul_smul,mul_div_cancel₀ _ (J.good g hg)]
  obtain ⟨f,hf⟩ := J.window.live
  obtain ⟨q,hq,qn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (J.band.values_dim f hf).ge)
  obtain ⟨g,hg,out⟩ := Band.strict_value (Q:=Q) (v:=v) (S:=S) (Submodule.span K {q})
    ((finrank_span_singleton qn).trans_lt (by exact two.ge))
  obtain ⟨t,ht,apart⟩ := Set.not_subset.mp out
  exact no_pair A J.core_four two high (in_values hf hq) (in_values hg ht) qn apart
    ⟨f,hf,hit f hf q hq⟩ ⟨g,hg,hit g hg t ht⟩

end Restricted

theorem restrict_case [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (four : finrank K (fullZ a η) = 4) :
    ∃ T v, OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧ Case a η T v := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.win.center f hf).1
  let T := S ∩ {x | x ∉ coordinateHyperplane v}
  have ht : f ∈ T := ⟨hf,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  have op : OpenLine K T := A.win.line.inter (outside_open _)
  have sub : T ⊆ S := fun _ h => h.1
  exact ⟨T,v,op,⟨_,ht⟩,sub,⟨shrink A.win op ⟨_,ht⟩ sub,by rw [four],
    fun x h e => h.2 ((dotProduct_comm v x).trans e)⟩,A.size,A.triples,rect⟩

theorem no_three [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (four : finrank K (fullZ a η) = 4) (upper : ∀ f ∈ S, finrank K (projectedMaps a η f) ≤ 3) :
    False := by
  let P : FieldData a η S 5 := ⟨A,by decide,by omega,upper⟩
  obtain ⟨T,v,_,_,sub,J⟩ := restrict_case A rect four
  have F : Family a η T 5 v := ⟨J.toJump,A.size,by decide,
    fun _ h => (upper _ (sub h)).trans (by decide)⟩
  have dim := le_antisymm P.full_cap F.lower_three
  obtain ⟨T',B⟩ := P.stabilize le_rfl dim (fun f _ => mapped_full a η f)
  obtain ⟨U,w,op,ne,inc,L⟩ := restrict_case B.base.data rect four
  exact Restricted.impossible
    ⟨B.base.shrink_to op ne inc,fun f hf => B.fixed f (inc hf),B.sub,B.dim,
      fun f hf => B.exact_dim f (inc hf)⟩ L

end
end Length39.FiveJump
#print axioms Length39.FiveJump.no_three
