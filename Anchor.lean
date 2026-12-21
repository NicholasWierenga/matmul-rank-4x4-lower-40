module

public import TransferEval
public import RangeLower

@[expose] public section

/-! Choose one physical row and preserve it while varying the
incident center. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {t : V K} [IsAlgClosed K]

theorem locate_same (G : Window a η S 5) (hr : Fintype.card I = 38) (mx : Maximal a η)
    (hf : f ∈ S) (rf : f ⬝ᵥ r = 0) (rn : r ≠ 0) (unit : ∀ i, words a η r i ≠ 0)
    (tn : t ⬝ᵥ f ≠ 0) (obs : observable (X:=NullRows r t) (Y:=AlternatingTarget K)
      (projectedTest a η t) (screen a η r t) f) :
    ∃ D : Located a η f, D.row = r := by
  obtain ⟨fn,h,J,R,_,rd,safe⟩ := G.center _ hf
  have hz := (projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim _ hf)
  have m := max_rescale _ _ mx h
  have inc : r ∈ J.vecMulLinear.range := by
    rw [chart_image _ fn _ _ rd.core.hR rd.hf]
    exact rf
  obtain ⟨v,rfl⟩ := inc
  have vn : v ≠ 0 := fun e => rn (by rw [e,map_zero])
  have inj := observed_inj (u:=v) rd fn tn obs
  have dim := (dimensions5 _ _ _ _ _ rd hr m safe hz).2.2
  have full : Function.Surjective (jRows (a.rescale h) η J v) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,dim]
    simp [V]
  have c := corner_of_test _ _ _ _ _ rd hr m safe hz vn ⟨inj,full⟩
  exact ⟨⟨h,J,R,rd,safe,v,c,unit⟩,rfl⟩

structure Anchor (a : Square K I) (η r : V K) (S : Set (V K)) : Prop where
  win : Window a η S 5
  rn : r ≠ 0
  unit : ∀ i, words a η r i ≠ 0
  cap : Captures a η r
  low : 4 ≤ finrank K (fullZ a η)
  live : ∃ f ∈ S, f ⬝ᵥ r = 0
  locate : ∀ f ∈ S, f ⬝ᵥ r = 0 → ∃ D : Located a η f, D.row = r

section Stable
variable {k Z W X Y U : Type*} [Field k]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [AddCommGroup U] [Module k U]

variable (T : U →ₗ[k] Z →ₗ[k] W) (L : U →ₗ[k] X →ₗ[k] Z →ₗ[k] Y)


def persistent (u : U) : Prop :=
  observable T L u → ∃ G : Set U, OpenLine k G ∧ u ∈ G ∧ ∀ v ∈ G,
      finrank k (T v).ker = finrank k (T u).ker → observable T L v
omit [FiniteDimensional k W] in
theorem persistent_here (u : U) : persistent T L u := stable_kernel T L u
end Stable
def visible (a : Square K I) (η r t f : V K) :=
  observable (X:=NullRows r t) (Y:=AlternatingTarget K)
    (projectedTest a η t) (screen a η r t) f

omit [IsAlgClosed K] in
theorem steady (h : visible a η r t f) :
    ∃ U : Set (V K), OpenLine K U ∧ f ∈ U ∧ ∀ g ∈ U,
      finrank K (projectedTest a η t g).ker = finrank K (projectedTest a η t f).ker →
      visible a η r t g := by
  have p := persistent_here (k:=K) (X:=NullRows r t) (Y:=AlternatingTarget K) (Z:=I → K) (U:=V K) (W:=V K →ₗ[K] QuotB a η) (projectedTest a η t) (screen a η r t) f
  obtain ⟨G,hg,hf,all⟩ := p h
  exact ⟨G,hg,hf,fun g hg hs => all g hg hs⟩

omit [IsAlgClosed K] in
theorem local_visible (G : Window a η S 5) (hf : f ∈ S)
    (tn : t ⬝ᵥ f ≠ 0) (h : visible a η r t f) :
    ∃ T, Window a η T 5 ∧ f ∈ T ∧ ∀ g ∈ T, t ⬝ᵥ g ≠ 0 ∧ visible a η r t g := by
  obtain ⟨U,op,fu,all⟩ := steady h
  let T := S ∩ U ∩ {g | g ∉ coordinateHyperplane t}
  have line : OpenLine K T := (G.line.inter op).inter (outside_open _)
  have ft : f ∈ T := ⟨⟨hf,fu⟩,tn⟩
  have win : Window a η T 5 :=
    ⟨G.prep,line,⟨_,ft⟩,fun _ h => G.center _ h.1.1,fun _ h => G.dim _ h.1.1⟩
  refine ⟨T,win,ft,?_⟩
  intro g hg
  have gn : t ⬝ᵥ g ≠ 0 := hg.2
  exact ⟨gn,all g hg.1.2 (by
    rw [projected_ker _ _ _ _ tn,projected_ker _ _ _ _ gn,win.dim _ ft,win.dim _ hg])⟩

theorem anchor_exists (G : Window a η S 5) (hr : Fintype.card I = 38) (mx : Maximal a η) :
    ∃ r T, Anchor a η r T := by
  obtain ⟨f,hf,D,capt⟩ := captures G hr mx
  have fn := (G.center _ hf).1
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ fn
  have tn : t ⬝ᵥ f ≠ 0 := by rw [ht];exact one_ne_zero
  obtain ⟨T,win,ft,all⟩ := local_visible G hf tn (D.observe fn tn)
  refine ⟨D.row,T,win,D.rn,D.unit,capt,four_full G hr mx,⟨f,ft,D.orth _⟩,?_⟩
  intro g hg orth
  exact locate_same win hr mx hg orth D.rn D.unit (all g hg).1 (all g hg).2

end
end Five39
