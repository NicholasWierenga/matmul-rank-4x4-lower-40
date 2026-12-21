module

public import GlobalCommon

@[expose] public section

/-! Two different regular charts with a blocked line must carry
the same blocked line. Hence an open family of regular charts
contains a chart with no common blocked line. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {n : ℕ}
theorem avoid_chart [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) :
    ∃ f ∈ S, RegularAt a η f ∧ ∀ b : V K, KilledChart a η f b → b = 0 := by
  obtain ⟨f,hf,wf⟩ := chart_cap G many
  have fn := (G.center f hf).1
  by_cases all : ∀ b : V K, KilledChart a η f b → b = 0
  · exact ⟨f,hf,wf,all⟩
  push Not at all
  obtain ⟨b,kill,bn⟩ := all
  let T := S ∩ {v | v ∉ Submodule.span K {f}}
  have ne : T.Nonempty := by
    obtain ⟨r,ro,hr,_⟩ := choose_axis fn fn fn
    have rn : r ≠ 0 := fun h => ro (by rw [h];exact Submodule.zero_mem _)
    obtain ⟨g,hg,out,_⟩ := second_center G hf _ _ rn rn hr hr
    exact ⟨g,hg,out⟩
  have H : Window a η T n := ⟨G.prep,G.line.inter (outside_open _),ne,
    fun g hg => G.center _ hg.1,fun g hg => G.dim _ hg.1⟩
  obtain ⟨g,hg,wg⟩ := chart_cap H many
  refine ⟨g,hg.1,wg,?_⟩
  intro c h
  by_contra cn
  exact no_entire G.prep hr fn wf b bn
    (join_killed fn (G.center g hg.1).1 hg.2 wf kill h cn)

def NoBlocked (a : Square K I) (η : V K) (J : Chart K) : Prop :=
  ∀ L : Submodule K (V K), finrank K L = 1 → ¬ ∀ u, L ≤ blocked (family a η J) u

theorem free_chart [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) :
    ∃ f ∈ S, ∃ c : I → Kˣ, ∃ J R, Ready (a.rescale c) η J R f ∧
      safeAmple (pts (a.rescale c) η) J ∧ finrank K (Z3 (a.rescale c) η J) = n ∧
      HighRows (a.rescale c) η J ∧ NoBlocked (a.rescale c) η J := by
  obtain ⟨f,hf,cap,free⟩ := avoid_chart G hr many
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := G.center _ hf
  have le (u : P3 K) :
      blocked (family (a.rescale c) η J) u ≤ (response a η (u ᵥ* J)).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    have e := congrArg Subtype.val (mem_blocked.mp hx (embed a η c J z))
    change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at e
    rw [compare_realize] at e
    exact e
  refine ⟨f,hf,c,J,R,rd,safe,(projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim _ hf),?_,?_⟩
  · intro u un
    have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
    have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    exact (Submodule.finrank_mono (le u)).trans (cap _ vn hv)
  intro L hl common
  obtain ⟨b,hb,bn⟩ := L.ne_bot_iff.mp (by intro h;rw [h,finrank_bot] at hl;omega)
  apply bn
  apply free
  intro v hv
  obtain ⟨u,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge
    (show v ∈ coordinateHyperplane f from hv)
  exact le u (common u hb)

end
end High39
