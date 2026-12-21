module

public import RankOneError40

@[expose] public section

/-! The quotient ratio lemma makes at least three columns correctable on each section, so some column independent of the normalization is correctable on both. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
namespace FieldData
variable [IsAlgClosed K] (A : FieldData a η S) (P : Twins a η) (C : Common a η)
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

theorem full_three [IsAlgClosed K] (A : Data a η S 4) (rect : RectBound K 3 33) :
    3 ≤ finrank K (fullZ a η) := by
  by_contra! low
  have few := Nat.le_of_lt_succ low
  obtain ⟨P⟩ := twins rect A few
  obtain ⟨T,op,ne,sub,cap⟩ := three_at_two rect A few
  have B : FieldData a η T :=
    ⟨⟨A.size,A.max,A.thin,A.triples,shrink A.win op ne sub⟩,P.dim.ge,cap⟩
  exact B.impossible P

end
end Length39.Four

#print axioms Length39.Four.full_three
