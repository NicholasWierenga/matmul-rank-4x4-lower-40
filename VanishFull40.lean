module

public import NarrowThree40

@[expose] public section

/-! Any invertible physical map rules out a nonzero full first conductor. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Three
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η f : V K} {S : Set (V K)}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}


open Length39.Cubic

theorem full_scale (a : Square K I) (η : V K) (hn : η ≠ 0) (c : I → Kˣ) :
    fullMaps a η ≤ fullMaps (a.rescale c) η := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,b,rfl⟩
  obtain ⟨j,hj⟩ := act_rescale c hn (a:=a) (⟨z,hz⟩,b)
  change act (a:=a) (η:=η) (⟨z,hz⟩,b) ∈ fullMaps (a.rescale c) η
  rw [← hj]
  exact full_in j.1.property j.2

theorem all_equiv (d : Rank344.D a η) (i : Maps K) (hi : i ∈ fullMaps a η) (u v : V K) :
    matrix a η d u *ᵥ i v = matrix a η d v *ᵥ i u := by
  induction hi using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,b,rfl⟩ := hx
    exact act_equiv d (⟨z,hz⟩,b) _ _
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply,LinearMap.add_apply,mulVec_add,mulVec_add,hx,hy]
  | smul c x _ hx => rw [LinearMap.smul_apply,LinearMap.smul_apply,mulVec_smul,mulVec_smul,hx]

theorem no_cubic [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J Q f)
    (hr : Fintype.card I = 39) (full : finrank K (fullZ a η) = 4)
    (B : Maps K) (mem : B ∈ fullMaps a η) (inj : Function.Injective B) :
    finrank K (Rank344.D a η) = 0 := by
  rw [Submodule.finrank_eq_zero]
  by_contra bad
  obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp bad
  let d : Rank344.D a η := ⟨w,hw⟩
  have dn : d ≠ 0 := fun e => wn (congrArg Subtype.val e)
  let A := fun i : fullMaps a η => B.leftInverse.comp i.val
  have eq (i) (x) : B (A i x) = i.val x := by
    obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp inj (i.val x)
    unfold A
    rw [LinearMap.comp_apply,← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  have move (i) (x y) : matrix a η d (A i x) *ᵥ B y = matrix a η d x *ᵥ B (A i y) := by
    rw [eq,all_equiv d B mem,eq,all_equiv d _ i.property]
  obtain ⟨x,xn,e⟩ := central A B (LinearMap.injective_iff_surjective.mp inj)
    (matrix a η d) (radical rect rd hr d dn) (symmetric a η rd.core.hη d) move
  have le : (evalAt (fullMaps a η) x).range ≤ Submodule.span K {B x} := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := e i
    exact Submodule.mem_span_singleton.mpr ⟨t,(by rw [← map_smul,← ht,eq];rfl)⟩
  have low := (full_evaluation (DualGrowth.preparation rd) full x xn).trans (Submodule.finrank_mono le)
  exact (by decide : ¬(2:ℕ) ≤ 1) (low.trans (finrank_span_le_card ({B x} : Set (V K))))

theorem Narrow.vanish [IsAlgClosed K] (A : Narrow a η S)
    (B : Maps K) (mem : B ∈ fullMaps a η) (inj : Function.Injective B) :
    finrank K (Rank344.D a η) = 0 := by
  obtain ⟨f,hf⟩ := A.data.win.live
  obtain ⟨fn,c,J,Q,_,rd,_⟩ := A.data.win.center f hf
  have z := no_cubic A.rect rd A.data.size ((full_dim_rescale a η rd.core.hη c).trans A.full)
    B (full_scale _ _ rd.core.hη c mem) inj
  rwa [Small.first_dim_scale] at z

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Narrow.vanish
