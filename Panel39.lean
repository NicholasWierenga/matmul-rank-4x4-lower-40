module

public import SixFamily39

@[expose] public section

/-! A high row and injective restriction give a two-row test. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

structure Panel (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    (D : Submodule K (Maps K)) : Prop where
  base : Family a η S 6 v
  fixed : ∀ f ∈ S, projectedMaps a η f ≤ D.map (restrict f)
  rank : ∀ f ∈ S, finrank K (D.map (restrict f)) = 4
  sub : fullMaps a η ≤ D
  dim : finrank K D = 4

namespace Panel
variable [IsAlgClosed K] (A : Panel a η S v D)
include A

omit [IsAlgClosed K] in
theorem detect (hf : f ∈ S) :
    Function.Injective ((restrict f).domRestrict D) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let T := (restrict f).domRestrict D
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=D)
    (V₂:=coordinateHyperplane f →ₗ[K] V K) T
  have high : finrank K T.range = 4 := by
    unfold T
    rw [LinearMap.range_domRestrict,A.rank _ hf]
  rw [high,A.dim] at dim
  have bot : T.ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.add_left_cancel
    (show 4 + finrank K T.ker = 4 + 0 from dim))
  exact LinearMap.ker_eq_bot.mp bot

open Length39.Section.System

theorem two_rows (hf : f ∈ S) :
    ∃ p q : V K, p ≠ 0 ∧ q ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧
      Function.Injective (pair D p q) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨w,wn,high⟩ := six_row A.base.window A.base.size hf
  let p := w.val
  have fp : f ⬝ᵥ p = 0 := w.property
  have pn : p ≠ 0 := fun e => wn (Subtype.ext e)
  have lo : 3 ≤ finrank K (rowRead D p).range := by
    apply high.trans
    apply Submodule.finrank_mono
    rintro _ ⟨F,rfl⟩
    obtain ⟨G,hG,e⟩ := A.fixed f hf F.property
    exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩
  by_cases empty : (rowRead D p).ker = ⊥
  · exact ⟨p,p,pn,pn,fp,fp,fun _ _ e => (LinearMap.ker_eq_bot.mp empty) (congrArg Prod.fst e)⟩
  obtain ⟨F,hF,fn⟩ := (Submodule.ne_bot_iff _).mp empty

  have dim := (rowRead D p).finrank_range_add_finrank_ker
  rw [A.dim] at dim
  have tiny : finrank K (rowRead D p).ker ≤ 1 :=
    (show ∀ i k : ℕ, 3 ≤ i → i+k=4 → k≤1 by omega) _ _ lo dim
  have sub : Submodule.span K {F} ≤ (rowRead D p).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hF
  have eq := Submodule.eq_of_le_of_finrank_le sub (tiny.trans_eq (finrank_span_singleton fn).symm)
  have ne : restrict f F.val ≠ 0 :=
    fun e => fn (A.detect hf (e.trans (map_zero ((restrict f).domRestrict D)).symm))
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ne
  have fw : F.val w.val ≠ 0 := hw
  refine ⟨p,w.val,pn,fun h => fw (by rw [h,map_zero]),fp,w.property,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro G h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show G ∈ (rowRead D p).ker from congrArg Prod.fst h))
  have e : c • F.val w.val = 0 := congrArg Prod.snd h
  rw [(smul_eq_zero.mp e).resolve_right fw,zero_smul]

theorem rich (hf : f ∈ S) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, ∃ p q b : V K, f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧ g ⬝ᵥ p = 0 ∧ g ⬝ᵥ q = 0 ∧
        Function.Injective (pair D p q) ∧ f ⬝ᵥ b = 0 ∧ g ⬝ᵥ b ≠ 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,q,pn,qn,fp,fq,inj⟩ := A.two_rows hf
  obtain ⟨g,hg,out,gp,gq⟩ := second_center A.base.window hf p q pn qn fp fq
  obtain ⟨b,bg,bf⟩ := unit_separate g f out
  let U := pencilTest D b p q
  let V₀ := {h : V K | finrank K (U h).ker ≤ 0}
  let T := (S ∩ {h | h ∉ coordinateHyperplane b}) ∩ V₀
  have op : OpenLine K T := (A.base.window.line.inter (outside_open _)).inter
    (kernel_open (K:=K) (X:=D) (Y:=V K × V K) U 0)
  have same (x : V K) (gx : g ⬝ᵥ x = 0) : rowProject b g x = x := by
    change (b ⬝ᵥ g) • x - (g ⬝ᵥ x) • b = x
    rw [bg,gx,one_smul,zero_smul,sub_zero]
  have gv : g ∈ V₀ := by
    change finrank K (pair D (rowProject b g p) (rowProject b g q)).ker ≤ 0
    rw [same p gp,same q gq,LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  refine ⟨T,op,⟨g,⟨hg,fun h => zero_ne_one ((show b ⬝ᵥ g = 0 from h).symm.trans bg)⟩,gv⟩,
    fun _ h => h.1.1,?_⟩
  intro h hh
  have nz : b ⬝ᵥ h ≠ 0 := hh.1.2
  have stay (x : V K) (fx : f ⬝ᵥ x = 0) : f ⬝ᵥ rowProject b h x = 0 := by
    change f ⬝ᵥ ((b ⬝ᵥ h) • x - (h ⬝ᵥ x) • b) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,fx,dotProduct_comm f b,bf,smul_zero,smul_zero,sub_zero]
  have inside (x : V K) : h ⬝ᵥ rowProject b h x = 0 :=
    (row_range b h nz).le ⟨x,rfl⟩
  exact ⟨_,_,b,stay p fp,stay q fq,inside p,inside q,
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hh.2)),
    (dotProduct_comm _ _).trans bf,fun e => nz ((dotProduct_comm _ _).trans e)⟩


end Panel
end
end Length39.Section
