module

public import PairSharp40

@[expose] public section

/-! For each coordinate, a row can be chosen whose zero coordinates all belong to its multiplier class. Such a class carries no supported tests. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests Length39.Projected
variable {n : ℕ}

theorem output_three [Infinite K] (rect : RectBound K 3 33) (A : Data a η S n)
    (reg : RegularOutput a f) {G : Set I} (L : Submodule K (V K)) (low : finrank K L ≤ 1)
    (inL : ∀ j ∈ G, a.W j *ᵥ f ∈ L) : G.ncard ≤ 3 := by
  rcases G.eq_empty_or_nonempty with blank|⟨i,hi⟩
  · rw [blank,Set.ncard_empty];omega
  have hn := A.win.prep.hn
  have nz : a.rotate.rotate.toCoefficients.NonzeroTerms :=
    fun i => ⟨(hn i).2.2,(hn i).1,(hn i).2.1⟩
  rcases output_split reg L low inL i hi with all|cols
  · exact proportional_three a.rotate.rotate rect nz A.size G _ all
  have pos := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨_,inL i hi,reg.live i⟩)
  exact (line_two a.rotate.rotate rect nz A.size.le G L (le_antisymm low pos) cols).trans (by decide)

theorem small_class [Infinite K] (rect : RectBound K 3 33) (A : Data a η S n)
    {G : Set I} (i : I) (hi : i ∈ G) (all : ∀ j ∈ G, same a η i j) :
    G.ncard ≤ 3 := by
  have cl : High39.Last.Class a η G := by
    intro j hj k hk m hm
    obtain ⟨B,hB,rfl⟩ := hm
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η A.win.prep.hη ⟨B,hB⟩
    rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
    exact (all j hj u).symm.trans (all k hk u)
  rcases split cl rect A.win.prep A.size i hi with eq|small
  · exact proportional_three a rect A.win.prep.hn A.size G (a.U i)
      (fun j hj => ⟨1,by rw [one_smul,eq j hj]⟩)
  exact small.trans (by decide)

theorem no_support {G : Set I} (a : Square K I)
    (bad : ∀ p ∈ groupCore a G, p = 0) : finrank K (a.toCoefficients.supportedTests G) = 0 := by
  have low := support_core a G
  have eq : groupCore a G = ⊥ := eq_bot_iff.mpr bad
  rw [eq,finrank_bot,zero_mul] at low
  exact Nat.eq_zero_of_le_zero low

theorem clean_cut [Infinite K] (rect : RectBound K 3 33) (A : Data a η S n)
    (hf : f ∈ S) (gen : PairFree a η f) (i : I) :
    ∃ w : coordinateHyperplane f, w ≠ 0 ∧ words a η w.val i = 0 ∧ testNumber a η w.val = 0 := by
  classical
  let H := coordinateHyperplane f ⊓ coordinateHyperplane (pts a η i)
  let X := {j : I | ¬ same a η i j}
  let T := fun j : X => (((LinearMap.proj j.val).comp (words a η)).domRestrict H).ker
  have fn := (A.win.center f hf).1
  have pn := pts_nonzero A.win.prep i
  obtain ⟨r,rx,rf,rp⟩ := choose_axis fn fn pn
  have rn : r ≠ 0 := fun e => rx (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨s,sx,sf,sp⟩ := choose_axis rn fn pn
  let M := Sum.elim T (fun _ : Unit => (⊥ : Submodule K H))
  have good : ∀ j, M j ≠ ⊤ := by
    rintro (j|j) eq
    · apply j.property
      have all (v : H) : v ∈ T j := (show T j = ⊤ from eq).ge trivial
      exact same_at A.win.prep gen rn sx rf sf i j.val
        (by rw [words_apply,dotProduct_comm];exact rp)
        (by rw [words_apply,dotProduct_comm];exact sp)
        (all ⟨r,rf,rp⟩) (all ⟨s,sf,sp⟩)
    · have h : (⟨r,rf,rp⟩ : H) ∈ (⊥ : Submodule K H) := (show (⊥ : Submodule K H) = ⊤ from eq).ge trivial
      exact rn (congrArg Subtype.val (show (⟨r,rf,rp⟩ : H) = 0 from h))
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top M good
  have vn : v.val ≠ 0 := fun e => hv (Sum.inr ()) (show v = 0 from Subtype.ext e)
  have vi : words a η v.val i = 0 := by
    rw [words_apply,dotProduct_comm];exact v.property.2
  refine ⟨⟨v.val,v.property.1⟩,fun e => vn (congrArg Subtype.val e),vi,?_⟩
  have tiny := small_class rect A (G:={j | words a η v.val j = 0}) i vi
    (fun j hj => by_contra (fun h => hv (Sum.inl ⟨j,h⟩) hj))
  exact no_support a (no_three a _ tiny)


end
end Length39.Four
