module

public import Transverse
public import LinkedMaps
public import NinePool

@[expose] public section

/-! Application of the quotient ratio lemma. A nonzero rank-one
correction would give a fixed fourth physical map. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}
open DefectRatio

namespace Common
variable (C : Common a η)

theorem remove [IsAlgClosed K] (A : Setting a η S v)
    (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1)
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
  have good := A.no_extra_line hr one M (by rw [eq];exact small) sub
  intro f
  change columns a η (C.σ f) (b - c • y) - tensor f s ∈ _
  rw [map_sub,map_smul]
  exact good f

theorem corrections [IsAlgClosed K] (A : Setting a η S v)
    (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) :
    ∃ y : V K, y ∉ Submodule.span K {η} ∧ ∀ b : V K, ∃ c : K, ∃ s : V K,
      C.Corrected (b - c • y) s := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨T,op,ne,le,dim,row⟩ := A.transverse hr one
  obtain ⟨f,hf,y,out⟩ := extra (A.narrow op ne le) hr (A.narrow_one one op ne le) C
  obtain ⟨u,fu,inj⟩ := row f hf
  have fn := (A.window.center f (le hf)).1
  have outside : C.move y f ∉ (simpleClass D f).range :=
    fun h => out ((simple_iff D fn (C.read y f)).mp h)
  refine ⟨y,C.independent out,?_⟩
  intro b
  have at_all (g : V K) (hg : g ∈ T) :
      Linked (simpleClass D g) (C.move y g) (C.move b g) :=
    C.linked A hr one (le hg) (dim g hg) y b
  have generic (x : V K) : Set.Finite {t : K |
      ¬ Linked (simpleClass D (f+t • x)) (C.move y (f+t • x)) (C.move b (f+t • x))} :=
    (op f hf x).subset (fun _ h mem => h (at_all _ mem))
  obtain ⟨c,s,_,low⟩ := quotient_rank (K:=K) (S:=V K) (D:=D) (A:=C.move y) (L:=C.move b)
    inj fn fu outside (at_all f hf) generic
  exact ⟨c,s,C.remove A hr one b y c s low⟩

end Common
end
end High39.Last
#print axioms High39.Last.Common.corrections
