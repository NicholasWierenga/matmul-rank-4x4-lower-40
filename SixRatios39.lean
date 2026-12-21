module

public import AltSix39

@[expose] public section

/-! A second use of the quotient ratio theorem for the
three-dimensional full space on the variable six branch. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

variable (C : Common a η)
theorem linked_six (A : Family a η S 6 v)
    (hf : f ∈ S) (dim : finrank K (standard a η f) = 3) (y z : V K) :
    Linked (simpleClass (fullMaps a η) f) (C.move y f) (C.move z f) := by
  have fn := (A.window.center _ hf).1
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


theorem remove_six [IsAlgClosed K] (A : Family a η S 6 v)
    (three : finrank K (fullMaps a η) = 3) (nf : ¬ FixedSix a η v)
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
  have good := A.no_extra_six three nf M (by rw [eq];exact small) sub
  intro f
  change columns a η (C.σ f) (b - c • y) - tensor f s ∈ _
  rw [map_sub,map_smul]
  exact good f


theorem corrections_six [IsAlgClosed K] (A : Family a η S 6 v)
    (three : finrank K (fullMaps a η) = 3) (nf : ¬ FixedSix a η v) :
    ∃ y : V K, y ∉ Submodule.span K {η} ∧ ∀ b : V K, ∃ c : K, ∃ s : V K,
      C.Corrected (b - c • y) s := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨T,op,ne,le,dim,row⟩ := A.transverse_six three
  obtain ⟨f,hf,y,out⟩ := (A.narrow op ne le).find_outside C three nf
  obtain ⟨u,fu,inj⟩ := row f hf
  have fn := (A.window.center f (le hf)).1
  have outside : C.move y f ∉ (simpleClass D f).range :=
    fun h => out ((simple_iff D fn (C.read y f)).mp h)
  refine ⟨y,C.independent out,?_⟩
  intro b
  have at_all (g : V K) (hg : g ∈ T) :
      Linked (simpleClass D g) (C.move y g) (C.move b g) :=
    linked_six C A (le hg) (dim g hg) y b
  have generic (x : V K) : Set.Finite {t : K |
      ¬ Linked (simpleClass D (f+t • x)) (C.move y (f+t • x)) (C.move b (f+t • x))} :=
    (op f hf x).subset (fun _ h mem => h (at_all _ mem))
  obtain ⟨c,s,_,low⟩ := quotient_rank (K:=K) (S:=V K) (D:=D) (A:=C.move y) (L:=C.move b)
    inj fn fu outside (at_all f hf) generic
  exact ⟨c,s,remove_six C A three nf b y c s low⟩


end
end Length39.Section
