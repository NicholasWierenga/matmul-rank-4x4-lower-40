module

public import BlockedSpot

@[expose] public section

/-! At projected dimension seven and full dimension six there
are both a rank-two row and a live row with bijective response. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

variable [IsAlgClosed K]

theorem some_low (G : Window a η S 7) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) : (lowRows a η).Nonempty := by
  by_contra none
  have cap (v : V K) (vn : v ≠ 0) : finrank K (response a η v).ker ≤ 1 := by
    by_contra! big
    exact none ⟨v,vn,big⟩
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have small := small_if_four (K:=K) (Y:=planeValues a η) (normalizedRead a η)
    (value_four G hr many).le (fun v vn => by rw [normal_kernel];exact cap _ vn)
  have small' : Small (response a η) := by
    intro b bn
    have le : lineOf (response a η) b ≤ lineOf (normalizedRead a η) b := by
      intro v hv
      change b ∈ (normalizedRead a η v).ker
      rw [normal_kernel]
      exact hv
    exact (Submodule.finrank_mono le).trans (small b bn)
  obtain ⟨f,hf⟩ := G.live
  exact no_pencil (K:=K) (Y:=FullOutput a η) (response a η) G.line hf
    (fun x hx => (G.center _ hx).1) (fun v vn _ => cap v vn)
    (fun _ hg => all_charts G hr hg) small'

theorem live_onto (G : Window a η S 7) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) :
    ∃ p, Live a η p ∧ Function.Surjective (normalizedRead a η p) := by
  obtain ⟨f,hf,wide,free⟩ := avoid_chart G hr many
  obtain ⟨b,bn,db⟩ := all_charts G hr hf
  have no : ¬ coordinateHyperplane f ≤ lineOf (response a η) b :=
    fun inc => bn (free b (fun v hv => inc hv))
  obtain ⟨x,_,inj⟩ := chart_inj (response a η) wide bn db no
  let L := fun i => ((LinearMap.proj i).comp (words a η)).ker
  have proper (i : I) : L i ≠ ⊤ := by
    obtain ⟨p,hp⟩ := unit_row G.prep
    intro e
    have z : words a η p i = 0 := e.ge trivial
    rw [hp] at z
    exact one_ne_zero z
  obtain ⟨p,hi,out⟩ := open_rank (response a η) x L proper
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at hi
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  refine ⟨p,fun i => out i,LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq (K:=K) (V:=planeValues a η)
  have h := (response a η p).finrank_range_add_finrank_ker
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=planeValues a η)
    (normalizedRead a η p)
  rw [normal_kernel] at d
  rw [value_four G hr many]
  apply le_antisymm
  · exact (Submodule.finrank_le _).trans_eq (value_four G hr many)
  omega

omit [IsAlgClosed K] in
theorem low_table (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (hr : r ∈ lowRows a η) (T : Table a η) :
    ∃ z : fullZ a η, words a η r * z.val = a.toCoefficients.beta (fromTable a η r T) := by
  apply (full_onto prep six r hr).ge
  refine ⟨T.comp (normalizedRead a η r),?_,rfl⟩
  change T.comp (normalizedRead a η r) ∈ smallRows η (response a η r).ker
  rw [smallRows,Submodule.mem_iInf]
  intro p
  rw [LinearMap.mem_ker]
  change T (normalizedRead a η r p.val) = 0
  rw [show normalizedRead a η r p.val = 0 from Subtype.ext (LinearMap.mem_ker.mp p.property),map_zero]

end
end High39.Transfer
