module

public import TwistFive40
public import FiveBlocked40

@[expose] public section

/-! On a generic chart with a jump in dimension five, a small full
dual span allows at most three projected column maps. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Tests Length39.Projected
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g : V K}

namespace FiveVar
namespace Panel
variable [IsAlgClosed K] (A : Panel a η S)
include A

theorem wide_patch (none : ¬ ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
    ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, WideCenter a η f := by
  obtain ⟨U,op,ne,out⟩ := output_open A.data.win.prep.hn
  obtain ⟨L,ol,nl,gen⟩ := pair_open A.data.win.prep
  let T := (S ∩ U) ∩ L
  have openT : OpenLine K T := (A.data.win.line.inter op).inter ol
  have live : T.Nonempty := meet_open _ _ (A.data.win.line.inter op) ol
    (meet_open _ _ A.data.win.line op A.data.win.live ne) nl
  have sub : T ⊆ S := fun _ h => h.1.1
  have ex : ∃ f ∈ T, 4 ≤ finrank K (projectedMaps a η f) := by
    by_contra! low
    exact none ⟨T,openT,live,sub,fun f hf => Nat.le_of_lt_succ (low f hf)⟩
  obtain ⟨f,hf,large⟩ := ex
  obtain ⟨Z,oz,nz,sz,high⟩ := A.high_open openT sub hf large
  refine ⟨Z,oz,nz,sz.trans sub,?_⟩
  intro x hx
  have ok := sz hx
  have reg := out x ok.1.2
  have free := gen x ok.2
  have cap := Projected.jump_at_good A.data.win A.data.size A.few
    (sub ok) reg free
  exact A.wide (sub ok) free reg (le_antisymm cap (high _ hx))

theorem impossible (none : ¬ ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
    ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3) : False := by
  obtain ⟨T,op,ne,sub,high⟩ := A.wide_patch none
  obtain ⟨H,dh,b,bn,w,wn,all⟩ := shared A op ne sub high
  let U := {f | f ∉ coordinateHyperplane w}
  have ou : OpenLine K U := outside_open _
  obtain ⟨l,hl⟩ := exists_dotProduct_eq_one _ wn
  have nu : U.Nonempty := ⟨l,fun e => zero_ne_one ((show w ⬝ᵥ l = 0 from e).symm.trans
    ((dotProduct_comm _ _).trans hl))⟩
  apply no_five_blocked_positive A.data A.rect (T ∩ U) (op.inter ou)
    (meet_open _ _ op ou ne nu) (fun _ h => sub h.1) H dh b bn
  rintro f ⟨hf,fw⟩
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.data.win.center f (sub hf)
  refine ⟨c,J,R,rd,A.positive f (sub hf) rd,(high _ hf).highRows fn rd,?_,?_⟩
  · intro u hu
    apply (observe_iff fn rd b u).mp
    exact all f hf (fun e => fw ((dotProduct_comm w f).trans e)) _ hu
      (by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  by_contra! no
  apply (high _ hf).free fn bn
  intro x hx
  obtain ⟨u,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge hx
  exact (observe_iff fn rd b u).mpr (no u)

end Panel
end FiveVar

theorem five_three_open_of_charts [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (small : ∀ f ∈ S, finrank K (chartSpan a η f) ≤ 25)
    (nz : ∀ f ∈ S, ∀ {c : I → Kˣ} {J : Chart K} {R : Test K},
      Ready (a.rescale c) η J R f → 0 < finrank K (D3 (a.rescale c) η J))
    (few : finrank K (fullZ a η) < 5) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3 := by
  by_contra none
  exact FiveVar.Panel.impossible ⟨A,rect,small,nz,few⟩ none

theorem five_three_open [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (low : finrank K (dualTest a η).range ≤ 25) (few : finrank K (fullZ a η) < 5) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3 := by
  refine five_three_open_of_charts A rect ?_ ?_ few
  · intro f _
    exact (Submodule.finrank_map_le _ _).trans low
  intro f _ c J R rd
  by_contra! no
  have e := DualGrowth.dual_twenty_six rd A.size (Nat.eq_zero_of_le_zero no)
  rw [same_dual] at e
  exact (by decide : ¬(26:ℕ) ≤ 25) (e.trans low)

end
end Length39
#print axioms Length39.five_three_open_of_charts
#print axioms Length39.five_three_open
