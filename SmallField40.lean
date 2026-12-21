module

public import FullEval40

@[expose] public section

/-! The two common sections argument in r40four applies whenever there are at least two full words and four projected words. -/

/-! Two independent defects give a space of at least ten lifted words. Correcting a single common column into two full maps would leave eight dimensions of conductor with growth at most two. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Last.Common
variable {b : V K}

structure Twins (a : Square K I) (η : V K) where
  prep : Prepared a η
  dim : finrank K (fullZ a η) ≥ 2
  C : Common a η
  D : Common a η
  apart : D.q ∉ Submodule.span K {C.q}

namespace Twins
variable (P : Twins a η)

abbrev Domain (a : Square K I) (η : V K) := Common.Domain a η × V K
def join : Domain a η →ₗ[K] (I → K) := P.C.merge.coprod P.D.σ

theorem law (w : Domain a η) (u : V K) :
    (B0 a η).mkQ (words a η u * P.join w) =
      (w.1.2 ⬝ᵥ u) • P.C.q + (w.2 ⬝ᵥ u) • P.D.q := by
  change (B0 a η).mkQ (words a η u * (P.C.merge w.1 + P.D.σ w.2)) = _
  rw [mul_add,map_add,P.C.merge_law,P.D.law]

theorem injective : Function.Injective P.join := by
  apply (injective_iff_map_eq_zero P.join).mpr
  rintro ⟨z,f⟩ h
  have zero : f = 0 := by
    by_contra fn
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
    have e := P.law (z,f) u
    change (B0 a η).mkQ (words a η u * P.join (z,f)) =
      (z.2 ⬝ᵥ u) • P.C.q + (f ⬝ᵥ u) • P.D.q at e
    rw [h,mul_zero,map_zero,dotProduct_comm f,hu,one_smul] at e
    exact P.apart (Submodule.mem_span_singleton.mpr
      ⟨-(z.2 ⬝ᵥ u),by rw [neg_smul,← eq_neg_of_add_eq_zero_right e.symm]⟩)
  subst f
  change P.C.merge z + P.D.σ 0 = 0 at h
  rw [map_zero,add_zero] at h
  exact Prod.ext (P.C.merge_inj (h.trans P.C.merge.map_zero.symm)) rfl

include P in
theorem ten : 10 ≤ finrank K (Domain a η) := by
  unfold Domain Common.Domain
  rw [Module.finrank_prod,Module.finrank_prod,show finrank K (V K) = 4 by simp [V]]
  have := P.dim
  omega

def measure (b s t : V K) : Domain a η →ₗ[K] Maps K :=
  (P.C.adjusted b s).coprod (P.D.read b - tensor.flip t)

theorem measure_small (b s t : V K) (hs : P.C.Corrected b s) (ht : P.D.Corrected b t) :
    (P.measure b s t).range ≤ fullMaps a η := by
  rintro _ ⟨w,rfl⟩
  exact Submodule.add_mem _ (P.C.adjusted_in b s hs w.1) (ht w.2)

theorem measure_eq (b s t : V K) (w : Domain a η) (h : P.measure b s t w = 0) (u : V K) :
    a.toCoefficients.beta.leftInverse (words a η u * P.join w) *ᵥ b =
      (w.1.2 ⬝ᵥ u) • s + (w.2 ⬝ᵥ u) • t := by
  have e := DFunLike.congr_fun h u
  change block a η (P.C.merge w.1) u *ᵥ b - (w.1.2 ⬝ᵥ u) • s +
    (block a η (P.D.σ w.2) u *ᵥ b - (w.2 ⬝ᵥ u) • t) = 0 at e
  change block a η (P.C.merge w.1 + P.D.σ w.2) u *ᵥ b = _
  rw [map_add,LinearMap.add_apply,add_mulVec]
  rw [← add_sub_add_comm] at e
  exact sub_eq_zero.mp e

theorem column_lift (out : b ∉ Submodule.span K {η}) (q : QuotB a η) (s : V K) :
    ∃ z : I → K, (B0 a η).mkQ z = q ∧ a.toCoefficients.beta.leftInverse z *ᵥ b = s := by
  obtain ⟨x,hx⟩ := (B0 a η).mkQ_surjective q
  obtain ⟨r,rb,re⟩ := unit_separate b η out
  let T := vecMulVec (a.toCoefficients.beta.leftInverse x *ᵥ b - s) r
  have inc : a.toCoefficients.beta T ∈ B0 a η := by
    refine ⟨T,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply]
    unfold T
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ ((dotProduct_comm _ _).trans re)
  refine ⟨x-a.toCoefficients.beta T,?_,?_⟩
  · rw [map_sub,hx,show (B0 a η).mkQ (a.toCoefficients.beta T) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr inc,sub_zero]
  rw [map_sub,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective),
    sub_mulVec]
  unfold T
  rw [vecMulVec_mulVec,rb,op_smul_eq_smul,one_smul,sub_sub_cancel]

end Twins

end
end Length39.FiveVar

/-! One common corrected column would force the conductor of a two-dimensional extension of the eight-dimensional core to have dimension at least eight. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


namespace Twins

variable {b : V K} (P : Twins a η)

theorem pair_target_small (hn : η ≠ 0) (out : b ∉ Submodule.span K {η}) :
    finrank K (pairTarget a η b) ≤ 8 := by
  obtain ⟨x,hx,xe⟩ := unit_separate b η out
  have strict : pairRows η b < coordinateHyperplane η := by
    apply lt_of_le_not_ge inf_le_left
    intro back
    have h : b ⬝ᵥ x = 0 := (back ((dotProduct_comm η x).trans xe)).2
    exact zero_ne_one (h.symm.trans ((dotProduct_comm _ _).trans hx))
  have lo := Submodule.finrank_lt_finrank_of_lt strict
  have h := hyper_dim η hn
  rw [pairTarget,a.finrank_betaInto,Fintype.card_fin]
  omega

theorem short_two_extra (B : Submodule K (I → K)) (y z : I → K) :
    finrank K (B ⊔ (Submodule.span K {y} ⊔ Submodule.span K {z}) : Submodule K (I → K))
      ≤ finrank K B + 2 := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span K {y} ⊔ Submodule.span K {z})
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {y}) (Submodule.span K {z})
  have one (w : I → K) : finrank K (Submodule.span K {w}) ≤ 1 := by
    by_cases h : w = 0
    · rw [Submodule.span_singleton_eq_bot.mpr h,finrank_bot];decide
    rw [finrank_span_singleton h]
  have hy := one y
  have hz := one z
  omega

theorem no_correction (small : finrank K (fullMaps a η) ≤ 2)
    (out : b ∉ Submodule.span K {η}) (s t : V K)
    (hs : P.C.Corrected b s) (ht : P.D.Corrected b t) : False := by
  obtain ⟨y,hy,ys⟩ := column_lift out P.C.q s
  obtain ⟨z,hz,zt⟩ := column_lift out P.D.q t
  let B := pairTarget a η b
  let L := B ⊔ (Submodule.span K {y} ⊔ Submodule.span K {z})
  let M := Rank344.M a η
  let D := conductor L M
  let T := P.measure b s t
  have inc : T.ker.map P.join ≤ D := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_conductor.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η P.prep.hη ⟨A,hA⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    let r₁ := w.1.2 ⬝ᵥ u
    let r₂ := w.2 ⬝ᵥ u
    let x := words a η u * P.join w
    have sub : x - (r₁ • y + r₂ • z) ∈ B0 a η := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (B0 a η).mkQ (x - (r₁ • y + r₂ • z)) = 0
      unfold x r₁ r₂
      rw [map_sub,map_add,map_smul,map_smul,hy,hz,P.law,sub_self]
    have pair : x - (r₁ • y + r₂ • z) ∈ B := by
      apply both_mem _ sub
      intro F hF
      have e := congrArg a.toCoefficients.beta.leftInverse hF
      rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective),
        map_sub,map_add,map_smul,map_smul] at e
      rw [e,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,ys,zt]
      exact sub_eq_zero.mpr (P.measure_eq b s t w (LinearMap.mem_ker.mp hw) u)
    have extra : r₁ • y + r₂ • z ∈ Submodule.span K {y} ⊔ Submodule.span K {z} :=
      Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨r₁,rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r₂,rfl⟩))
    change x ∈ L
    exact Submodule.mem_sup.mpr ⟨_,pair,_,extra,sub_add_cancel _ _⟩
  have low := Submodule.finrank_mono inc
  rw [← (Submodule.equivMapOfInjective _ P.injective _).finrank_eq] at low
  have rank : finrank K T.range ≤ 2 := (Submodule.finrank_mono (P.measure_small b s t hs ht)).trans small
  have dim := T.finrank_range_add_finrank_ker
  have ten := P.ten
  have big : 8 ≤ finrank K D := by omega
  have near : finrank K L ≤ finrank K B + 2 := short_two_extra _ _ _
  have cap : finrank K B ≤ 8 := pair_target_small P.prep.hη out
  have tiny : Short M L := by
    apply short_of_near M L B le_sup_left near
    rintro m hm _ ⟨A,hA,rfl⟩
    apply P.prep.hnz m hm
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    exact ((mem_matricesInto _ _).mp hA).trans inf_le_left
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ P.prep.hη),Fintype.card_fin]
  have bad : finrank K D ≤ 6 := small_conductor M L dm P.prep.h1 tiny (by
    change finrank K L ≤ finrank K D + 2
    omega)
  omega

end Twins

end
end Length39.FiveVar

/-! Generic restriction of a three-space is injective in this setting. A three-space that always restricts inside the physical space saturates it on a smaller open set. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {n : ℕ}
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
variable {D : Submodule K (Maps K)}

structure FieldData (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) : Prop where
  data : Data a η S n
  large : 4 ≤ n
  dim : finrank K (fullZ a η) ≥ 2
  upper : ∀ f ∈ S, finrank K (projectedMaps a η f) ≤ 3

structure FixedCharts (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ)
    (D : Submodule K (Maps K)) : Prop where
  base : FieldData a η S n
  fixed : Settled a η S D
  sub : fullMaps a η ≤ D
  dim : finrank K D = 3
  exact_dim : ∀ f ∈ S, finrank K (projectedMaps a η f) = 3

namespace FieldData
variable (A : FieldData a η S n)
include A

theorem shrink_to {T : Set (V K)} (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S) :
    FieldData a η T n := ⟨⟨A.data.size,A.data.max,A.data.thin,A.data.triples,
      shrink A.data.win op ne sub⟩,A.large,A.dim,fun _ h => A.upper _ (sub h)⟩

theorem lower : 2 ≤ finrank K (fullMaps a η) :=
  Four.full_two A.data.win.prep A.data.thin A.dim

theorem one (rn : r ≠ 0) : 1 ≤ finrank K (evalAt (fullMaps a η) r).range :=
  Four.eval_one A.data.win.prep A.dim rn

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
  exact (show ∀ k : ℕ, 4 ≤ (4-(4-k))*3 → 2 ≤ k by omega) _ (A.large.trans bound)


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
    ∃ T : Set (V K), FixedCharts a η T n D := by
  obtain ⟨T,op,ne,inc,good⟩ := A.preserve sub d.le
  have size (f : V K) (hf : f ∈ T) : finrank K (D.map (restrict f)) = 3 := (good f hf).trans d
  have fixed : Settled a η T D := fun f hf => Submodule.eq_of_le_of_finrank_le
    (all f (inc hf)) ((A.upper f (inc hf)).trans (size f hf).ge)
  exact ⟨T,A.shrink_to op ne inc,fixed,sub,d,fun f hf => by rw [← fixed f hf];exact size f hf⟩

end FieldData

end
end Length39.FiveVar

/-! On a fixed system of three maps, a pair of rows detects all maps. The two-row compatibility argument then supplies a simultaneous correction for each section. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {n : ℕ}
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section Length39.Section.System
variable {D : Submodule K (Maps K)}

namespace FixedCharts
variable [IsAlgClosed K] (A : FixedCharts a η S n D)
include A

theorem high (hf : f ∈ S) (u : V K) (un : u ≠ 0) (fu : f ⬝ᵥ u = 0) :
    2 ≤ finrank K (rowRead D u).range := by
  let w : coordinateHyperplane f := ⟨u,fu⟩
  have lo := A.base.projected_two hf w (fun e => un (congrArg Subtype.val e))
  apply lo.trans
  apply Submodule.finrank_mono
  rintro _ ⟨F,rfl⟩
  obtain ⟨G,hG,e⟩ := (A.fixed f hf).ge F.property
  exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩

omit [IsAlgClosed K] in
theorem detect (hf : f ∈ S) :
    Function.Injective ((restrict f).domRestrict D) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let T := (restrict f).domRestrict D
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=D)
    (V₂:=coordinateHyperplane f →ₗ[K] V K) T
  have high : finrank K T.range = 3 := by
    unfold T
    rw [LinearMap.range_domRestrict,A.fixed _ hf,A.exact_dim _ hf]
  rw [high,A.dim] at dim
  have bot : T.ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.add_left_cancel
    (show 3 + finrank K T.ker = 3 + 0 from dim))
  exact LinearMap.ker_eq_bot.mp bot


theorem two_rows (hf : f ∈ S) :
    ∃ p q : V K, p ≠ 0 ∧ q ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧
      Function.Injective (pair D p q) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.base.data.win A.base.data.size hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  by_cases empty : (rowRead D p).ker = ⊥
  · exact ⟨p,p,pn,pn,fp,fp,fun _ _ e => (LinearMap.ker_eq_bot.mp empty) (congrArg Prod.fst e)⟩
  obtain ⟨F,hF,fn⟩ := (Submodule.ne_bot_iff _).mp empty
  have low := A.high hf p pn fp
  have dim := (rowRead D p).finrank_range_add_finrank_ker
  rw [A.dim] at dim
  have tiny : finrank K (rowRead D p).ker ≤ 1 :=
    (show ∀ i k : ℕ, 2 ≤ i → i+k=3 → k≤1 by omega) _ _ low dim
  have sub : Submodule.span K {F} ≤ (rowRead D p).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hF
  have eq := Submodule.eq_of_le_of_finrank_le sub (tiny.trans_eq (finrank_span_singleton fn).symm)
  have ne : restrict f F.val ≠ 0 :=
    fun e => fn (A.detect hf (e.trans (map_zero ((restrict f).domRestrict D)).symm))
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ne
  have fw : F.val w.val ≠ 0 := hw
  refine ⟨p,w.val,pn,fun h => fw (by rw [h,map_zero]),fp,w.property,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro G h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show G ∈ (rowRead D p).ker from congrArg Prod.fst h))
  have e : c • F.val w.val = 0 := congrArg Prod.snd h
  rw [(smul_eq_zero.mp e).resolve_right fw,zero_smul]


theorem rich (hf : f ∈ S) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, ∃ p q b : V K, f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧ g ⬝ᵥ p = 0 ∧ g ⬝ᵥ q = 0 ∧
        Function.Injective (pair D p q) ∧ f ⬝ᵥ b = 0 ∧ g ⬝ᵥ b ≠ 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,q,pn,qn,fp,fq,inj⟩ := A.two_rows hf
  obtain ⟨g,hg,out,gp,gq⟩ := second_center A.base.data.win hf p q pn qn fp fq
  obtain ⟨b,bg,bf⟩ := unit_separate g f out
  let U := pencilTest D b p q
  let V₀ := {h : V K | finrank K (U h).ker ≤ 0}
  let T := (S ∩ {h | h ∉ coordinateHyperplane b}) ∩ V₀
  have op : OpenLine K T := (A.base.data.win.line.inter (outside_open _)).inter
    (kernel_open (K:=K) (X:=D) (Y:=V K × V K) U 0)
  have same (x : V K) (gx : g ⬝ᵥ x = 0) : rowProject b g x = x := by
    change (b ⬝ᵥ g) • x - (g ⬝ᵥ x) • b = x
    rw [bg,gx,one_smul,zero_smul,sub_zero]
  have gv : g ∈ V₀ := by
    change finrank K (pair D (rowProject b g p) (rowProject b g q)).ker ≤ 0
    rw [same p gp,same q gq,LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  refine ⟨T,op,⟨g,⟨hg,fun h => zero_ne_one ((show b ⬝ᵥ g = 0 from h).symm.trans bg)⟩,gv⟩,
    fun _ h => h.1.1,?_⟩
  intro h hh
  have nz : b ⬝ᵥ h ≠ 0 := hh.1.2
  have stay (x : V K) (fx : f ⬝ᵥ x = 0) : f ⬝ᵥ rowProject b h x = 0 := by
    change f ⬝ᵥ ((b ⬝ᵥ h) • x - (h ⬝ᵥ x) • b) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,fx,dotProduct_comm f b,bf,smul_zero,smul_zero,sub_zero]
  have inside (x : V K) : h ⬝ᵥ rowProject b h x = 0 :=
    (row_range b h nz).le ⟨x,rfl⟩
  exact ⟨_,_,b,stay p fp,stay q fq,inside p,inside q,
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh.2)),
    (dotProduct_comm _ _).trans bf,fun e => nz ((dotProduct_comm _ _).trans e)⟩


theorem uniform (F : V K →ₗ[K] Maps K)
    (valid : ∀ f ∈ S, restrict f (F f) ∈ projectedMaps a η f) :
    ∃ x : V K, ∀ g, F g - tensor g x ∈ D := by
  have choose (g : V K) (hg : g ∈ S) : ∃ x, F g - tensor g x ∈ D := by
    have m := (A.fixed _ hg).ge (valid _ hg)
    obtain ⟨x,hx⟩ := (simple_iff D (A.base.data.win.center _ hg).1 (F g)).mpr m
    refine ⟨x,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change D.mkQ (F g - tensor g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨f,hf⟩ := A.base.data.win.live
  obtain ⟨x,hx⟩ := choose f hf
  obtain ⟨T,op,ne,le,good⟩ := A.rich hf
  have on_T (g : V K) (hg : g ∈ T) : F g - tensor g x ∈ D := by
    obtain ⟨p,q,b,fp,fq,gp,gq,inj,fb,gb⟩ := good g hg
    obtain ⟨c,cn,hc⟩ := A.base.data.win.line.line f hf g
    obtain ⟨y,hy⟩ := choose g (le hg)
    obtain ⟨z,hz⟩ := choose _ hc
    have e := compatible F (A.base.data.win.center _ hf).1 fp fq gp gq inj fb gb cn hx hy hz
    rwa [e] at hy
  obtain ⟨p,hp⟩ := ne
  refine ⟨x,?_⟩
  intro g
  obtain ⟨t,tn,ht⟩ := op.line p hp g
  let L := F - tensor.flip x
  have h : L (p + t • g) ∈ D := on_T _ ht
  rw [map_add,map_smul] at h
  exact (Submodule.smul_mem_iff D tn).mp ((Submodule.add_mem_iff_right D
    (show L p ∈ D from on_T p hp)).mp h)

theorem simultaneous (C : Common a η) :
    ∃ B : M4 K, ∀ b f, C.read b f - tensor f (B *ᵥ b) ∈ D := by
  let F : V K →ₗ[K] V K →ₗ[K] Maps K := ((High39.Last.columns a η).comp C.σ).flip
  let U := (D.mkQ.compRight K).comp F
  let X := (simpleClass D).flip
  obtain ⟨L,hL⟩ := partial_inverse (K:=K) (X:=V K) (Y:=Maps K ⧸ D) X
  let B := LinearMap.toMatrix' (L.comp U)
  refine ⟨B,?_⟩
  intro b f
  have mem : U b ∈ X.range := by
    obtain ⟨s,hs⟩ := A.uniform (C.read b) (fun g _ => C.read_in g b)
    refine ⟨s,?_⟩
    apply LinearMap.ext
    intro g
    have z := (Submodule.Quotient.mk_eq_zero D).mpr (hs g)
    change D.mkQ (C.read b g - tensor g s) = 0 at z
    rw [map_sub] at z
    exact (sub_eq_zero.mp z).symm
  have e : B *ᵥ b = L (U b) := DFunLike.congr_fun (Matrix.toLin'_toMatrix' (L.comp U)) b
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQ (C.read b f - tensor f (B *ᵥ b)) = 0
  rw [e,map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (hL _ mem) f).symm


theorem representation (C : Common a η) :
    Nonempty (Representation C D) := by
  obtain ⟨B,hB⟩ := A.simultaneous C
  obtain ⟨q,hq⟩ := (B0 a η).mkQ_surjective C.q
  have cols (w : Common.Domain a η) (b : V K) : evaluate b (modify C B w) ∈ D := by
    rw [modify_column]
    change columns a η (w.1.val + C.σ w.2) b - tensor w.2 (B *ᵥ b) ∈ D
    rw [map_add,LinearMap.add_apply,add_sub_assoc]
    exact Submodule.add_mem _ (A.sub (full_in w.1.property b)) (hB b w.2)
  refine ⟨modify C B,_,fun w u => (modify_law hq B w u).1,cols,?_⟩
  let s := (a.toCoefficients.beta.leftInverse q - B) *ᵥ η
  obtain ⟨f,hf⟩ := A.base.data.win.live
  have mem : tensor f s ∈ D := by
    have eq : evaluate η (modify C B (0,f)) = tensor f s :=
      LinearMap.ext (fun u => (modify_law hq B (0,f) u).2)
    exact eq ▸ cols (0,f) η
  have e : tensor f s = 0 := congrArg Subtype.val (A.detect hf
    (show ((restrict f).domRestrict D) ⟨_,mem⟩ = ((restrict f).domRestrict D) 0 from
      (restrict_tensor f s).trans (map_zero _).symm))
  obtain ⟨u,h⟩ := exists_dotProduct_eq_one _ (A.base.data.win.center _ hf).1
  have z : (f ⬝ᵥ u) • s = 0 := DFunLike.congr_fun e u
  rw [dotProduct_comm,h,one_smul] at z
  intro w p
  rw [(modify_law hq B w p).2]
  change (w.2 ⬝ᵥ p) • s = 0
  rw [z,smul_zero]


end FixedCharts

end
end Length39.FiveVar

/-! A fixed three-space of physical maps drops rank on a hyperplane killing an active coordinate of the correction. This leaves room for fewer than eight dimensions of products. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {n : ℕ}
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
variable {D : Submodule K (Maps K)}

namespace Twins
variable (P : Twins a η)

theorem choose_drop [IsAlgClosed K] (prep : Prepared a η) (dim : finrank K D = 3) (i : I) :
    ∃ u : V K, u ≠ 0 ∧ words a η u i = 0 ∧ finrank K (evalAt D u).range ≤ 2 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let H := coordinateHyperplane (pts a η i)
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ (pts_nonzero prep i))
  obtain ⟨u,un,F,fn,z⟩ := rank_drop (K:=K) (A:=H) (X:=D) (Y:=V K) dh dim
    (by simp [V]) ((rowRead D).domRestrict H)
  have nz := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
    (show ∃ x ∈ (evalAt D u.val).ker, x ≠ 0 from ⟨F,z,fn⟩))
  refine ⟨u.val,fun e => un (Subtype.ext e),?_,?_⟩
  · rw [words_apply,dotProduct_comm];exact u.property
  exact (show ∀ r k d : ℕ, r+k=d → 1≤k → d=3 → r≤2 by omega)
    _ _ _ (evalAt D u.val).finrank_range_add_finrank_ker nz dim

omit [Fintype I] in
theorem into {B : M4 K} (nil : B *ᵥ η = 0) :
    B ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  change η ⬝ᵥ (x ᵥ* B) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,nil,dotProduct_zero]

theorem read_q {C : Common a η} (R : Representation C D) : (B0 a η).mkQ R.q = C.q := by
  obtain ⟨f,fn⟩ := exists_ne (0 : V K)
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  let w : Common.Domain a η := (0,f)
  have e := C.merge_law w u
  have b : a.toCoefficients.beta (R.T w u) ∈ B0 a η := ⟨_,into (R.nil w u),rfl⟩
  have z : (B0 a η).mkQ (a.toCoefficients.beta (R.T w u)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr b
  rw [R.law,map_add,z,zero_add,show w.2 = f from rfl,dotProduct_comm f,hu,one_smul,one_smul] at e
  exact e

theorem lower_at (u : V K) (un : u ≠ 0) :
    8 ≤ finrank K (P.join.range.map (LinearMap.mulLeft K (words a η u))) := by
  let Y := P.join.range
  let Q := (B0 a η).mkQ
  let W := Submodule.span K {P.C.q} ⊔ Submodule.span K {P.D.q}
  have bound : finrank K W ≤ 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {P.C.q})
      (Submodule.span K {P.D.q})
    rw [finrank_span_singleton P.C.nonzero,finrank_span_singleton P.D.nonzero] at e
    unfold W
    omega
  obtain ⟨r,ru⟩ := unit_row P.prep
  have sub : Y.map Q ≤ W := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have h := P.law w r
    rw [ru,one_mul] at h
    unfold Q
    rw [h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  let M := LinearMap.mulLeft K (words a η u)
  let L := Y ⊓ M.ker
  have ker : (L ⊓ Q.ker : Submodule K (I → K)) = ⊥ := by
    have wn : words a η u ≠ 0 := fun e =>
      un (words_injective a η P.prep.hη (e.trans (map_zero _).symm))
    apply eq_bot_iff.mpr
    intro x hx
    exact (P.prep.hnz _ (words_mem _ _ u) x
      ((Submodule.Quotient.mk_eq_zero _).mp hx.2) hx.1.2).resolve_left wn
  have cap := count_kernel Q L
  rw [ker,finrank_bot,add_zero] at cap
  have low : finrank K L ≤ 2 := cap.ge.trans
    ((Submodule.finrank_mono ((Submodule.map_mono (show L ≤ Y from inf_le_left)).trans sub)).trans bound)
  have dim := count_kernel M Y
  have size : 10 ≤ finrank K Y := P.ten.trans_eq (LinearMap.finrank_range_of_inj P.injective).symm
  exact (show ∀ a b c : ℕ, b ≤ 2 → a+b=c → 10 ≤ c → 8 ≤ a by omega) _ _ _ low dim size

theorem no_fixed [IsAlgClosed K] (dim : finrank K D = 3)
    (R : Representation P.C D) (U : Representation P.D D) : False := by
  have nz : R.q ≠ 0 := fun e => P.C.nonzero ((read_q R).symm.trans (by rw [e,map_zero]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨u,un,off,drop⟩ := choose_drop P.prep dim i
  let T : Domain a η →ₗ[K] M4 K :=
    ((LinearMap.applyₗ u).comp R.T).coprod
      (((LinearMap.applyₗ u).comp U.T).comp (LinearMap.inr K _ _))
  have eq (w : Domain a η) : T w = R.T w.1 u + U.T (0,w.2) u := rfl
  have nil (w : Domain a η) : T w ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) :=
    into (by rw [eq,add_mulVec,R.nil,U.nil,add_zero])
  let L := coordinateOrthogonal (evalAt D u).range
  have kill (w : Domain a η) (s : V K) (hs : s ∈ L) : s ᵥ* T w = 0 := by
    apply blocked_matrix
    intro y
    apply hs
    refine ⟨⟨_,Submodule.add_mem D (R.cols w.1 y) (U.cols (0,w.2) y)⟩,?_⟩
    rw [eq,add_mulVec]
    rfl
  have small : finrank K T.range ≤ 6 := by
    apply (image_bound P.prep.hη T.range.subtype T.range.subtype_injective
      (by rintro ⟨_,w,rfl⟩;exact nil w) L (by rintro ⟨_,w,rfl⟩;exact kill w)).trans
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ d : ℕ, d ≤ 2 → (4-(4-d))*3 ≤ 6 by omega) _ drop
  let E := T.range.map a.toCoefficients.beta ⊔ (Submodule.span K {R.q} ⊔ Submodule.span K {U.q})
  let X := P.join.range.map (LinearMap.mulLeft K (words a η u))
  have sub : X ≤ E := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have read : P.D.merge (0,w.2) = P.D.σ w.2 := by
      change (0 : I → K) + P.D.σ w.2 = _
      rw [zero_add]
    change words a η u * (P.C.merge w.1 + P.D.σ w.2) ∈ E
    rw [mul_add,← read,R.law,U.law,add_add_add_comm]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_,⟨w,rfl⟩,?_⟩)
      (Submodule.mem_sup_right (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))))
    rw [eq,map_add]
  have low : 8 ≤ finrank K X := P.lower_at _ un
  have high : finrank K E ≤ 8 := (short_two_extra _ _ _).trans
    (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans small) 2)
  have same := Submodule.eq_of_le_of_finrank_le sub (high.trans low)
  have mem : R.q ∈ E := Submodule.mem_sup_right
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  obtain ⟨x,_,e⟩ := same.ge mem
  change words a η u * x = R.q at e
  exact hi ((congrFun e.symm i).trans (by rw [Pi.mul_apply,off,zero_mul];rfl))

end Twins

theorem fixed_impossible [IsAlgClosed K] (P : Twins a η) (A : FixedCharts a η S n D) : False := by
  obtain ⟨R⟩ := A.representation P.C
  obtain ⟨U⟩ := A.representation P.D
  exact P.no_fixed A.dim R U

end
end Length39.FiveVar

/-! With two common defects the column space must have dimension two. Any nonzero correction of rank one would supply a fixed third map. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {n : ℕ}
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
namespace FieldData

variable [IsAlgClosed K] (A : FieldData a η S n) (P : Twins a η)
include A P

theorem two_maps : finrank K (fullMaps a η) = 2 := by
  have low := A.lower
  have high := A.full_cap
  by_contra ne
  have three : finrank K (fullMaps a η) = 3 := by omega
  obtain ⟨T,B⟩ := A.stabilize le_rfl three (fun f _ => mapped_full a η f)
  exact fixed_impossible P B

theorem no_extra_line
    (M : V K →ₗ[K] Maps K)
    (small : finrank K ((fullMaps a η).mkQ.comp M).range ≤ 1)
    (valid : ∀ f ∈ S, restrict f (M f) ∈ projectedMaps a η f) :
    ∀ g, M g ∈ fullMaps a η := by
  let D := fullMaps a η
  let F := D.mkQ.comp M
  intro g
  by_contra bad
  have gn : F g ≠ 0 := fun h => bad ((Submodule.Quotient.mk_eq_zero D).mp h)
  let E := D ⊔ Submodule.span K {M g}
  have dim : finrank K E = 3 := by
    unfold E D
    rw [Submodule.finrank_sup_span_singleton bad,A.two_maps P]
  let T := S ∩ {f | f ∉ F.ker}
  have op : OpenLine K T := A.data.win.line.inter (outside_open F.ker)
  have ne : T.Nonempty := meet_open _ _ A.data.win.line (outside_open F.ker)
    A.data.win.live ⟨g,gn⟩
  have sub : T ⊆ S := Set.inter_subset_left
  suffices all : ∀ f ∈ T, E.map (restrict f) ≤ projectedMaps a η f by
    obtain ⟨U,F⟩ := (A.shrink_to op ne sub).stabilize (show D ≤ E from le_sup_left) dim all
    exact fixed_impossible P F
  intro f hf
  have fn : F f ≠ 0 := hf.2
  have le : Submodule.span K {F f} ≤ F.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (small.trans_eq (finrank_span_singleton fn).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show F g ∈ F.range from ⟨_,rfl⟩))
  have inside : M g - c • M f ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQ (M g - c • M f) = 0
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr hc.symm
  apply Submodule.map_le_iff_le_comap.mpr
  have base := Submodule.map_le_iff_le_comap.mp (mapped_full a η f)
  apply sup_le base
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  have m : M f ∈ (projectedMaps a η f).comap (restrict f) := valid f hf.1
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c m)).mp (base inside)




theorem transverse :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      (∀ f ∈ T, finrank K (standard a η f) = 2) ∧
      ∀ f ∈ T, ∃ u, f ⬝ᵥ u = 0 ∧ Function.Injective (rowRead (fullMaps a η) u) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 2 := A.two_maps P
  obtain ⟨u,hu⟩ := Four.some_eval (D:=D) dim.ge (dim.le.trans (by decide : (2:ℕ) ≤ 3))
    (fun _ hn => A.one hn)
  have hi : Function.Injective (rowRead D u) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    exact (show ∀ x y z : ℕ, x+y=z → 2≤x → z=2 → y=0 by omega)
      _ _ _ (rowRead D u).finrank_range_add_finrank_ker hu dim
  obtain ⟨T,op,ne,le,full⟩ := A.preserve (show fullMaps a η ≤ D from le_rfl)
    (dim.le.trans (by decide : (2:ℕ) ≤ 3))
  obtain ⟨U,ou,nu,hit⟩ := transverse_open D ⟨u,hi⟩
  exact ⟨T ∩ U,op.inter ou,meet_open _ _ op ou ne nu,
    fun _ h => le h.1,fun f h => (full f h.1).trans dim,fun f h => hit f h.2⟩

variable (C : Common a η)
omit P [IsAlgClosed K] in
theorem linked
    (hf : f ∈ S) (dim : finrank K (standard a η f) = 2) (y z : V K) :
    Linked (simpleClass (fullMaps a η) f) (C.move y f) (C.move z f) := by
  have fn := (A.data.win.center _ hf).1
  by_cases inside : restrict f (C.read y f) ∈ standard a η f
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    exact (simple_iff _ fn _).mpr inside
  have small : finrank K (projectedMaps a η f) ≤ finrank K (standard a η f) + 1 := by
    rw [dim]
    exact A.upper _ hf
  have eq : standard a η f ⊔ Submodule.span K {restrict f (C.read y f)} =
      projectedMaps a η f := Submodule.eq_of_le_of_finrank_le
    (sup_le (mapped_full a η f) ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.read_in f y)))
    (by rw [Submodule.finrank_sup_span_singleton inside];exact small)
  obtain ⟨p,hp,w,hw,e⟩ := Submodule.mem_sup.mp (eq.ge (C.read_in f z))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : restrict f (C.read z f) - c • restrict f (C.read y f) ∈ standard a η f := by
    rw [← e,add_sub_cancel_right]
    exact hp
  refine ⟨-c,1,Or.inr one_ne_zero,?_⟩
  rw [one_smul,neg_smul,add_comm,← sub_eq_add_neg]
  have e : restrict f (C.read z f - c • C.read y f) ∈ standard a η f := by
    rw [map_sub,map_smul]
    exact hc
  have h := (simple_iff (fullMaps a η) fn _).mpr e
  rw [map_sub,map_smul] at h
  exact h


theorem remove
    (b y : V K) (c : K) (s : V K)
    (small : finrank K (C.move b - c • C.move y - (simpleClass (fullMaps a η)).flip s).range ≤ 1) :
    C.Corrected (b - c • y) s := by
  let M := C.read b - c • C.read y - tensor.flip s
  have eq : (fullMaps a η).mkQ.comp M =
      C.move b - c • C.move y - (simpleClass (fullMaps a η)).flip s := by
    apply LinearMap.ext
    intro f
    change (fullMaps a η).mkQ (C.read b f - c • C.read y f - tensor f s) =
      (fullMaps a η).mkQ (C.read b f) - c • (fullMaps a η).mkQ (C.read y f) -
        (fullMaps a η).mkQ (tensor f s)
    rw [map_sub,map_sub,map_smul]
  have sub (f : V K) (_ : f ∈ S) : restrict f (M f) ∈ projectedMaps a η f := by
    change restrict f (C.read b f - c • C.read y f - tensor f s) ∈ _
    rw [map_sub,map_sub,map_smul,restrict_tensor,sub_zero]
    exact Submodule.sub_mem _ (C.read_in f b) (Submodule.smul_mem _ _ (C.read_in f y))
  have good := A.no_extra_line P M (by rw [eq];exact small) sub
  intro f
  change columns a η (C.σ f) (b - c • y) - tensor f s ∈ _
  rw [map_sub,map_smul]
  exact good f



end FieldData

end
end Length39.FiveVar

/-! The quotient ratio lemma makes at least three columns correctable on each section, so some column independent of the normalization is correctable on both. -/
namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {n : ℕ}
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
namespace FieldData
variable [IsAlgClosed K] (A : FieldData a η S n) (P : Twins a η) (C : Common a η)
include A P

theorem direct_case {T : Set (V K)} (op : OpenLine K T) (ht : f ∈ T)
    (fn : f ≠ 0) (fu : f ⬝ᵥ v = 0) (inj : Function.Injective (rowRead (fullMaps a η) v))
    (inside : ∀ g ∈ T, ∀ b, restrict g (C.read b g) ∈ standard a η g)
    (ns : ∀ g ∈ T, g ≠ 0) (b : V K) : ∃ s, C.Corrected b s := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 2 := A.two_maps P
  have proper : (simpleClass D f).range ≠ ⊤ := by
    intro eq
    have hi := (simpleClass D f).finrank_range_le
    rw [eq,finrank_top,Submodule.finrank_quotient,dim] at hi
    rw [show finrank K (Maps K) = 16 by simp [Maps,V,Module.finrank_linearMap],
      show finrank K (V K) = 4 by simp [V]] at hi
    contradiction
  obtain ⟨q,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ fn
  let M := (dotProductBilin K K x).smulRight q
  have outside : M f ∉ (simpleClass D f).range := by
    change (x ⬝ᵥ f) • q ∉ _
    rw [hx,one_smul]
    exact out
  have solid (g : V K) (hg : g ∈ T) : C.move b g ∈ (simpleClass D g).range :=
    (simple_iff D (ns _ hg) (C.read b g)).mpr (inside g hg b)
  have every (g : V K) (hg : g ∈ T) : Linked (simpleClass D g) (M g) (C.move b g) := by
    refine ⟨0,1,Or.inr one_ne_zero,?_⟩
    rw [zero_smul,one_smul,zero_add]
    exact solid g hg
  have generic (u : V K) : Set.Finite {t : K |
      ¬ Linked (simpleClass D (f+t • u)) (M (f+t • u)) (C.move b (f+t • u))} :=
    (op f ht u).subset (fun _ h mem => h (every _ mem))
  obtain ⟨c,s,eq,low⟩ := quotient_rank (K:=K) (S:=V K) (D:=D) (A:=M) (L:=C.move b)
    inj fn fu outside (every f ht) generic
  have z : c = 0 := by
    by_contra cn
    have inc := solid f ht
    rw [eq] at inc
    exact outside ((Submodule.smul_mem_iff _ cn).mp
      ((Submodule.add_mem_iff_left _ (show simpleClass D f s ∈ (simpleClass D f).range from
        ⟨_,rfl⟩)).mp inc))
  rw [z,zero_smul,sub_zero] at low
  have h := A.remove P C b 0 0 s (by rw [zero_smul,sub_zero];exact low)
  rw [zero_smul,sub_zero] at h
  exact ⟨_,h⟩

theorem corrections :
    ∃ y : V K, ∀ b : V K, ∃ c : K, ∃ s : V K, C.Corrected (b - c • y) s := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨T,op,ne,le,dim,row⟩ := A.transverse P
  have ns (f : V K) (hf : f ∈ T) := (A.data.win.center f (le hf)).1
  by_cases inside : ∀ f ∈ T, ∀ b, restrict f (C.read b f) ∈ standard a η f
  · obtain ⟨f,hf⟩ := ne
    obtain ⟨u,fu,inj⟩ := row f hf
    refine ⟨0,fun b => ⟨0,?_⟩⟩
    rw [zero_smul,sub_zero]
    exact A.direct_case P C op hf (ns _ hf) fu inj inside ns b
  push Not at inside
  obtain ⟨f,hf,y,out⟩ := inside
  obtain ⟨u,fu,inj⟩ := row f hf
  have outside : C.move y f ∉ (simpleClass D f).range :=
    fun h => out ((simple_iff D (ns f hf) (C.read y f)).mp h)
  refine ⟨y,?_⟩
  intro b
  have at_all (g : V K) (hg : g ∈ T) :
      Linked (simpleClass D g) (C.move y g) (C.move b g) :=
    A.linked C (le hg) (dim g hg) y b
  have generic (x : V K) : Set.Finite {t : K |
      ¬ Linked (simpleClass D (f+t • x)) (C.move y (f+t • x)) (C.move b (f+t • x))} :=
    (op f hf x).subset (fun _ h mem => h (at_all _ mem))
  obtain ⟨c,s,_,low⟩ := quotient_rank (K:=K) (S:=V K) (D:=D) (A:=C.move y) (L:=C.move b)
    inj (ns f hf) fu outside (at_all f hf) generic
  exact ⟨c,s,A.remove P C b y c s low⟩

theorem three_corrected :
    ∃ H : Submodule K (V K), 3 ≤ finrank K H ∧ ∀ b ∈ H, ∃ s, C.Corrected b s := by
  let D := fullMaps a η
  let F : V K →ₗ[K] V K →ₗ[K] Maps K := ((High39.Last.columns a η).comp C.σ).flip
  let U := (D.mkQ.compRight K).comp F
  let X := (simpleClass D).flip
  let H := X.range.comap U
  obtain ⟨y,all⟩ := A.corrections P C
  have top : H ⊔ Submodule.span K {y} = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨c,s,h⟩ := all b
    refine Submodule.mem_sup.mpr ⟨b - c • y,?_,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
      sub_add_cancel _ _⟩
    refine ⟨s,?_⟩
    apply LinearMap.ext
    intro f
    have z := (Submodule.Quotient.mk_eq_zero D).mpr (h f)
    change D.mkQ (C.read (b-c • y) f - tensor f s) = 0 at z
    rw [map_sub] at z
    exact (sub_eq_zero.mp z).symm
  have d := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span K {y})
  rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
  have hi : finrank K (Submodule.span K {y}) ≤ 1 := by
    by_cases z : y = 0
    · rw [Submodule.span_singleton_eq_bot.mpr z,finrank_bot];decide
    rw [finrank_span_singleton z]
  refine ⟨H,by omega,?_⟩
  rintro b ⟨s,hs⟩
  refine ⟨s,fun f => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQ (C.read b f - tensor f s) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hs f).symm

theorem impossible : False := by
  obtain ⟨H,dh,h⟩ := A.three_corrected P P.C
  obtain ⟨L,dl,l⟩ := A.three_corrected P P.D
  have out : ¬ H ⊓ L ≤ Submodule.span K {η} := by
    intro sub
    have small := (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton P.prep.hη)
    have high := (H ⊔ L).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at high
    have d := Submodule.finrank_sup_add_finrank_inf_eq H L
    omega
  obtain ⟨b,hb,bn⟩ := Set.not_subset.mp out
  obtain ⟨s,hs⟩ := h _ hb.1
  obtain ⟨t,ht⟩ := l _ hb.2
  exact P.no_correction (A.two_maps P).le bn s t hs ht

end FieldData


theorem no_small_field [IsAlgClosed K] (A : Data a η S n) (hn : 4 ≤ n)
    (large : 2 ≤ finrank K (fullZ a η))
    (W : Submodule K (QuotB a η)) (dw : finrank K W = 2)
    (lifts : ∀ x y, y ∈ W → tensor x y ∈ (globalDefect a η).range)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S)
    (cap : ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3) : False := by
  let B : FieldData a η T n :=
    ⟨⟨A.size,A.max,A.thin,A.triples,shrink A.win op ne sub⟩,hn,large,cap⟩
  obtain ⟨q,hq,qn⟩ := W.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K W by omega))
  have notin : ¬W ≤ Submodule.span K {q} := by
    intro h
    have := (Submodule.finrank_mono h).trans_eq (finrank_span_singleton qn)
    omega
  obtain ⟨t,ht,out⟩ := Set.not_subset.mp notin
  have tn : t ≠ 0 := fun e => out (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨L,hL⟩ := partial_inverse (globalDefect a η)
  let C : Common a η := ⟨q,qn,L.comp (tensor.flip q),fun f u =>
    DFunLike.congr_fun (hL _ (lifts f q hq)) u⟩
  let D : Common a η := ⟨t,tn,L.comp (tensor.flip t),fun f u =>
    DFunLike.congr_fun (hL _ (lifts f t ht)) u⟩
  exact B.impossible ⟨A.win.prep,large,C,D,out⟩

end
end Length39.FiveVar
#print axioms Length39.FiveVar.no_small_field
