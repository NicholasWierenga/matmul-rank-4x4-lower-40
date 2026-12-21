module

public import FullEval40

@[expose] public section

/-! Generic restriction of a three-space is injective in this setting. A three-space that always restricts inside the physical space saturates it on a smaller open set. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
variable {D : Submodule K (Maps K)}

structure FieldData (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 4
  dim : 2 ≤ finrank K (fullZ a η)
  upper : ∀ f ∈ S, finrank K (projectedMaps a η f) ≤ 3

structure FixedCharts (a : Square K I) (η : V K) (S : Set (V K))
    (D : Submodule K (Maps K)) : Prop where
  base : FieldData a η S
  fixed : Settled a η S D
  sub : fullMaps a η ≤ D
  dim : finrank K D = 3
  exact_dim : ∀ f ∈ S, finrank K (projectedMaps a η f) = 3

namespace FieldData
variable (A : FieldData a η S)
include A

theorem shrink_to {T : Set (V K)} (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S) :
    FieldData a η T := ⟨⟨A.data.size,A.data.max,A.data.thin,A.data.triples,
      shrink A.data.win op ne sub⟩,A.dim,fun _ h => A.upper _ (sub h)⟩

theorem lower : 2 ≤ finrank K (fullMaps a η) :=
  full_two A.data.win.prep A.data.thin A.dim

theorem one (rn : r ≠ 0) : 1 ≤ finrank K (evalAt (fullMaps a η) r).range :=
  eval_one A.data.win.prep A.dim rn

theorem projected_two [Infinite K] (hf : f ∈ S)
    (u : coordinateHyperplane f) (un : u ≠ 0) :
    2 ≤ finrank K ((LinearMap.applyₗ u : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)).range := by
  let T := (LinearMap.applyₗ u : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units A.data.win A.data.size hf
  have rn : u.val ≠ 0 := fun h => un (Subtype.ext h)
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have bound := occupied A.data.win.prep (atZ a η f) rn live
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ u.property)
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ fp)
    (coordinateOrthogonal T.range) (fun z hz x hx =>
      blocked_matrix (fun y => hx _ ⟨⟨_,projected_in hz y⟩,rfl⟩))
  rw [A.data.win.dim _ hf,finrank_coordinateOrthogonal,Fintype.card_fin] at bound
  exact (show ∀ k : ℕ, 4 ≤ (4-(4-k))*3 → 2 ≤ k by omega) _ bound


variable [Infinite K]

theorem free_center (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 3) :
    ∃ f ∈ S, fibre (K:=K) (X:=D) (Y:=V K) D.subtype f = ⊥ := by
  by_contra! bad
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf⟩ := A.data.win.live
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.data.win A.data.size hf
  let P := coordinateHyperplane p
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,pf⟩
  have big := three_ker (D:=D) _ (covers_slice S A.data.win.line P dp live) p
    (fun g hg => (dotProduct_comm g p).trans hg.2) (fun g hg => bad _ hg.1)
  have le : (evalAt (fullMaps a η) p).range ≤ (evalAt D p).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  have high := (A.one pn).trans (Submodule.finrank_mono le)
  have eq := (evalAt D p).finrank_range_add_finrank_ker
  exact (show ∀ x y z : ℕ, 1 ≤ x → 3 ≤ y → x+y = z → z ≤ 3 → False by omega)
    _ _ _ high big eq small

theorem preserve (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 3) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (D.map (restrict f)) = finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf,free⟩ := A.free_center sub small
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.data.win.center f hf).1
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let P := {g | finrank K (W g).ker ≤ 0}
  have op : OpenLine K P := kernel_open W 0
  have eq (g : V K) (hg : g ∉ coordinateHyperplane v) : (W g).ker =
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (fun h => hg ((dotProduct_comm _ _).trans h))
  have fn : f ∉ coordinateHyperplane v := fun h => zero_ne_one ((show v ⬝ᵥ f = 0 from h).symm.trans hv)
  have fp : f ∈ P := by
    change finrank K (W f).ker ≤ 0
    rw [eq _ fn,free,finrank_bot]
  refine ⟨(S ∩ P) ∩ {g | g ∉ coordinateHyperplane v},
    (A.data.win.line.inter op).inter (outside_open _),⟨f,⟨hf,fp⟩,fn⟩,fun _ h => h.1.1,?_⟩
  rintro g ⟨⟨_,hp⟩,hg⟩
  have bot : (W g).ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
  rw [eq g hg] at bot
  have dim := loss_eq D g
  rwa [bot,finrank_bot,add_zero] at dim

theorem full_cap : finrank K (fullMaps a η) ≤ 3 := by
  by_contra! high
  let D := fullMaps a η
  have upper (f : V K) (hf : f ∈ S) : finrank K (D.map (restrict f)) ≤ 3 :=
    (Submodule.finrank_mono (mapped_full a η f)).trans (A.upper f hf)
  have ex : ∃ f ∈ S, finrank K (D.map (restrict f)) = 3 := by
    by_contra! bad
    obtain ⟨f,hf⟩ := A.data.win.live
    obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.data.win A.data.size hf
    have cost := loss_budget D A.data.win.line hf pn ((dotProduct_comm f p).trans pf) 2
      (fun g hg => Nat.le_of_lt_succ (lt_of_le_of_ne (upper g hg) (bad g hg)))
    exact (show ∀ d r : ℕ, 3 < d → 3 * (d - 2) + r ≤ d → False by omega) _ _ high cost
  obtain ⟨f,hf,ef⟩ := ex
  have same := Submodule.eq_of_le_of_finrank_le (mapped_full a η f) ((A.upper _ hf).trans ef.ge)
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.data.win A.data.size hf
  have fp := (dotProduct_comm f p).trans pf
  let w : coordinateHyperplane f := ⟨p,fp⟩
  have big : 2 ≤ finrank K (evalAt D p).range := by
    apply (A.projected_two hf w (fun e => pn (congrArg Subtype.val e))).trans
    apply Submodule.finrank_mono
    rintro _ ⟨F,rfl⟩
    obtain ⟨G,hG,e⟩ := same.ge F.property
    exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩
  have cost := loss_budget D A.data.win.line hf pn fp 3 upper
  exact (show ∀ d r : ℕ, 3 < d → 2 ≤ r → 3 * (d - 3) + r ≤ d → False by omega) _ _ high big cost

theorem stabilize (sub : fullMaps a η ≤ D) (d : finrank K D = 3)
    (all : ∀ f ∈ S, D.map (restrict f) ≤ projectedMaps a η f) :
    ∃ T : Set (V K), FixedCharts a η T D := by
  obtain ⟨T,op,ne,inc,good⟩ := A.preserve sub d.le
  have size (f : V K) (hf : f ∈ T) : finrank K (D.map (restrict f)) = 3 := (good f hf).trans d
  have fixed : Settled a η T D := fun f hf => Submodule.eq_of_le_of_finrank_le
    (all f (inc hf)) ((A.upper f (inc hf)).trans (size f hf).ge)
  exact ⟨T,A.shrink_to op ne inc,fixed,sub,d,fun f hf => by rw [← fixed f hf];exact size f hf⟩

end FieldData

end
end Length39.Four
