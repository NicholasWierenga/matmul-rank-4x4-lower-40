module

public import MomentThree40
public import SevenLifts40

@[expose] public section

/-! The lower bound of seven on the full prolongation rules out
a full first conductor of dimension three. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}
variable {S : Set (V K)} {f : V K} {n : ℕ} {c : I → Kˣ}

theorem no_three_star (rect : RectBound K 3 33) (A : Data a η S n)
    (gen : Polar.Generic a η) (pos : 1 ≤ n) (G : Refined (a.rescale c) η J R f n)
    (d : finrank K (Rank344.D (a.rescale c) η) = 3)
    (e : finrank K (Rank344.E (a.rescale c) η) = 6)
    (b : finrank K (projected (a.rescale c) η J) = 6)
    (low : finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 22) : False := by
  have hi := G.prolong_three rect d e b low
  rw [phys_scale] at hi
  rw [first_dim_scale] at d
  rw [star_scale,LinearEquiv.finrank_map_eq] at e
  have lo := Second.seven_lifts A rect gen pos d e
  omega

theorem no_five (rect : RectBound K 3 33) (A : Data a η S n)
    (gen : Polar.Generic a η) (pos : 1 ≤ n) (G : Refined (a.rescale c) η J R f n) :
    finrank K (D3 (a.rescale c) η J) ≤ 4 := by
  by_contra! h
  obtain ⟨_,p,b,d,e⟩ := G.high_five rect h
  exact no_three_star rect A gen pos G d e b (by omega)

theorem pick_refined [Uncountable K] (rect : RectBound K 3 33)
    (bound : FullAtMost K I 3) (hn : a.toCoefficients.NonzeroTerms) (small : n ≤ 3)
    (chart : ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T, Data (a.rescale c) y T n) :
    ∃ η c S, Data (a.rescale c) η S n ∧ Polar.Generic (a.rescale c) η ∧
      ∃ f ∈ S, ∃ d J R, Refined ((a.rescale c).rescale d) η J R f n := by
  obtain ⟨W,op,ne,h⟩ := chart
  obtain ⟨T,ot,nt,good⟩ := Polar.generic_open a
  obtain ⟨η,⟨hw,ht⟩,hη⟩ := Three.free_open _ (entries_finite a.rotate.rotate) (W ∩ T)
    (op.inter ot) (meet_open _ _ op ot ne nt)
  obtain ⟨c,S,A⟩ := h η hw
  exact ⟨η,c,S,A,Polar.scale (good η ht) c,choose_refined A (dense_good rect bound hn hη A small)⟩

theorem no_one [Uncountable K] (rect : RectBound K 3 33)
    (bound : FullAtMost K I 3) (hn : a.toCoefficients.NonzeroTerms)
    (chart : ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T, Data (a.rescale c) y T 1) : False := by
  obtain ⟨_,_,_,A,gen,_,_,_,_,_,G⟩ := pick_refined rect bound hn (by decide : 1 ≤ 3) chart
  have hi := no_five rect A gen le_rfl G
  have lo := (G.one rect rfl).1
  omega


end
end Length39.Small

#print axioms Length39.Small.no_one

