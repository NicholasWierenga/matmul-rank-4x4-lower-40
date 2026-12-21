module

public import OutputJump40
public import SmallField40

@[expose] public section

/-! The three-map correction on a hyperplane of centers.
The first test row is fixed in its annihilator. Adapted from
the unrestricted correction in SmallField40. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System
open FiveVar
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}

namespace Restricted
variable [IsAlgClosed K] (A : FixedCharts a η S 5 D)
include A

theorem two_rows (hf : f ∈ S) (p : V K) (pn : p ≠ 0) (fp : f ⬝ᵥ p = 0) :
    ∃ q : V K, f ⬝ᵥ q = 0 ∧
      Function.Injective (pair D p q) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_cases empty : (rowRead D p).ker = ⊥
  · exact ⟨p,fp,fun _ _ e => (LinearMap.ker_eq_bot.mp empty) (congrArg Prod.fst e)⟩
  obtain ⟨F,hF,fn⟩ := (Submodule.ne_bot_iff _).mp empty
  have low := A.high hf p pn fp
  have dim := (rowRead D p).finrank_range_add_finrank_ker
  rw [A.dim] at dim
  have tiny : finrank K (rowRead D p).ker ≤ 1 :=
    (show ∀ i k : ℕ, 2 ≤ i → i+k=3 → k≤1 by omega) _ _ low dim
  have sub : Submodule.span K {F} ≤ (rowRead D p).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hF
  have eq := Submodule.eq_of_le_of_finrank_le sub (tiny.trans_eq (finrank_span_singleton fn).symm)
  have ne : restrict f F.val ≠ 0 :=
    fun e => fn (A.detect hf (e.trans (map_zero ((restrict f).domRestrict D)).symm))
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ne
  have fw : F.val w.val ≠ 0 := hw
  refine ⟨w.val,w.property,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro G h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show G ∈ (rowRead D p).ker from congrArg Prod.fst h))
  have e : c • F.val w.val = 0 := congrArg Prod.snd h
  rw [(smul_eq_zero.mp e).resolve_right fw,zero_smul]


theorem rich (dh : finrank K H = 3) (hf : f ∈ S) (fh : f ∈ H) :
    ∃ T : Set (V K), OpenLine K T ∧ (T ∩ (H : Set (V K))).Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, ∃ p q b : V K, f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧ g ⬝ᵥ p = 0 ∧ g ⬝ᵥ q = 0 ∧
        Function.Injective (pair D p q) ∧ f ⬝ᵥ b = 0 ∧ g ⬝ᵥ b ≠ 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have one : 1 ≤ finrank K (coordinateOrthogonal H) := by
    rw [finrank_coordinateOrthogonal,dh,Fintype.card_fin]
  obtain ⟨p,hp,pn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp one)
  have fp : f ⬝ᵥ p = 0 := hp f fh
  obtain ⟨q,fq,inj⟩ := two_rows A hf p pn fp
  let L := (dotProductBilin K K q)
  have high : 2 ≤ finrank K (H ⊓ L.ker : Submodule K (V K)) := by
    have e := count_kernel L H
    have hi := (H.map L).finrank_le
    rw [finrank_self] at hi
    rw [dh] at e
    exact (show ∀ m n : ℕ, m+n=3 → m≤1 → 2≤n by omega) _ _ e hi
  have fn := (A.base.data.win.center _ hf).1
  have bad : ¬ H ⊓ L.ker ≤ Submodule.span K {f} := by
    intro e
    have h := high.trans (Submodule.finrank_mono e)
    rw [finrank_span_singleton fn] at h
    contradiction
  obtain ⟨h,hh,ho⟩ := Set.not_subset.mp bad
  obtain ⟨t,tn,hg⟩ := A.base.data.win.line.line f hf h
  let g := f+t • h
  have gh : g ∈ H := H.add_mem fh (H.smul_mem _ hh.1)
  have gp : g ⬝ᵥ p = 0 := hp _ gh
  have gq : g ⬝ᵥ q = 0 := by
    rw [show g = f+t • h from rfl,add_dotProduct,smul_dotProduct,fq,dotProduct_comm h q,
      show q ⬝ᵥ h = 0 from hh.2,smul_zero,add_zero]
  have out : g ∉ Submodule.span K {f} := fun e => ho ((Submodule.smul_mem_iff _ tn).mp
    ((Submodule.add_mem_iff_right _ (Submodule.mem_span_singleton_self f)).mp e))
  obtain ⟨b,bg,bf⟩ := unit_separate g f out
  let U := pencilTest D b p q
  let V₀ := {h : V K | finrank K (U h).ker ≤ 0}
  let T := (S ∩ {h | h ∉ coordinateHyperplane b}) ∩ V₀
  have op : OpenLine K T := (A.base.data.win.line.inter (outside_open _)).inter
    (kernel_open (K:=K) (X:=D) (Y:=V K × V K) U 0)
  have same (x : V K) (gx : g ⬝ᵥ x = 0) : rowProject b g x = x := by
    change (b ⬝ᵥ g) • x - (g ⬝ᵥ x) • b = x
    rw [bg,gx,one_smul,zero_smul,sub_zero]
  have gv : g ∈ V₀ := by
    change finrank K (pair D (rowProject b g p) (rowProject b g q)).ker ≤ 0
    rw [same p gp,same q gq,LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  refine ⟨T,op,⟨g,⟨⟨hg,fun h => zero_ne_one ((show b ⬝ᵥ g = 0 from h).symm.trans bg)⟩,gv⟩,gh⟩,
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


theorem uniform (dh : 3 ≤ finrank K H) (live : (S ∩ (H : Set (V K))).Nonempty)
    (F : V K →ₗ[K] Maps K)
    (valid : ∀ f ∈ S, f ∈ H → restrict f (F f) ∈ projectedMaps a η f) :
    ∃ x : V K, ∀ g ∈ H, F g - tensor g x ∈ D := by
  by_cases top : H = ⊤
  · obtain ⟨x,hx⟩ := A.uniform F (fun f hf => valid _ hf (by rw [top];trivial))
    exact ⟨x,fun g _ => hx g⟩
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr top)
  rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at d
  have choose (g : V K) (hg : g ∈ S) (gh : g ∈ H) : ∃ x, F g - tensor g x ∈ D := by
    have m := (A.fixed _ hg).ge (valid _ hg gh)
    obtain ⟨x,hx⟩ := (simple_iff D (A.base.data.win.center _ hg).1 (F g)).mpr m
    refine ⟨x,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change D.mkQ (F g - tensor g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨f,hf,fh⟩ := live
  obtain ⟨x,hx⟩ := choose f hf fh
  obtain ⟨T,op,ne,le,good⟩ := rich A (by omega : finrank K H = 3) hf fh
  have on_T (g : V K) (hg : g ∈ T) (gh : g ∈ H) : F g - tensor g x ∈ D := by
    obtain ⟨p,q,b,fp,fq,gp,gq,inj,fb,gb⟩ := good g hg
    obtain ⟨c,cn,hc⟩ := A.base.data.win.line.line f hf g
    obtain ⟨y,hy⟩ := choose g (le hg) gh
    obtain ⟨z,hz⟩ := choose _ hc (H.add_mem fh (H.smul_mem _ gh))
    have e := compatible F (A.base.data.win.center _ hf).1 fp fq gp gq inj fb gb cn hx hy hz
    rwa [e] at hy
  obtain ⟨p,hp,ph⟩ := ne
  refine ⟨x,?_⟩
  intro g gh
  obtain ⟨t,tn,ht⟩ := op.line p hp g
  let L := F - tensor.flip x
  have h : L (p + t • g) ∈ D := on_T _ ht (H.add_mem ph (H.smul_mem _ gh))
  rw [map_add,map_smul] at h
  exact (Submodule.smul_mem_iff D tn).mp ((Submodule.add_mem_iff_right D
    (show L p ∈ D from on_T p hp ph)).mp h)


end Restricted
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Restricted.uniform
