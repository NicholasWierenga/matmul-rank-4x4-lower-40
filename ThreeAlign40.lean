module

public import ThreeCharts40

@[expose] public section

/-! On a fixed system of three maps, a pair of rows detects all maps. The two-row compatibility argument then supplies a simultaneous correction for each section. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section Length39.Section.System
variable {D : Submodule K (Maps K)}

namespace FixedCharts
variable [IsAlgClosed K] (A : FixedCharts a η S D)
include A

theorem high (hf : f ∈ S) (u : V K) (un : u ≠ 0) (fu : f ⬝ᵥ u = 0) :
    2 ≤ finrank K (rowRead D u).range := by
  let w : coordinateHyperplane f := ⟨u,fu⟩
  have lo := A.base.projected_two hf w (fun e => un (congrArg Subtype.val e))
  apply lo.trans
  apply Submodule.finrank_mono
  rintro _ ⟨F,rfl⟩
  obtain ⟨G,hG,e⟩ := (A.fixed f hf).ge F.property
  exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩

theorem detect (hf : f ∈ S) :
    Function.Injective ((restrict f).domRestrict D) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let T := (restrict f).domRestrict D
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=D)
    (V₂:=coordinateHyperplane f →ₗ[K] V K) T
  have high : finrank K T.range = 3 := by
    unfold T
    rw [LinearMap.range_domRestrict,A.fixed _ hf,A.exact_dim _ hf]
  rw [high,A.dim] at dim
  have bot : T.ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.add_left_cancel
    (show 3 + finrank K T.ker = 3 + 0 from dim))
  exact LinearMap.ker_eq_bot.mp bot


theorem two_rows (hf : f ∈ S) :
    ∃ p q : V K, p ≠ 0 ∧ q ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧
      Function.Injective (pair D p q) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.base.data.win A.base.data.size hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  by_cases empty : (rowRead D p).ker = ⊥
  · exact ⟨p,p,pn,pn,fp,fp,fun _ _ e => (LinearMap.ker_eq_bot.mp empty) (congrArg Prod.fst e)⟩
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
  obtain ⟨g,hg,out,gp,gq⟩ := second_center A.base.data.win hf p q pn qn fp fq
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


theorem uniform (F : V K →ₗ[K] Maps K)
    (valid : ∀ f ∈ S, restrict f (F f) ∈ projectedMaps a η f) :
    ∃ x : V K, ∀ g, F g - tensor g x ∈ D := by
  have choose (g : V K) (hg : g ∈ S) : ∃ x, F g - tensor g x ∈ D := by
    have m := (A.fixed _ hg).ge (valid _ hg)
    obtain ⟨x,hx⟩ := (simple_iff D (A.base.data.win.center _ hg).1 (F g)).mpr m
    refine ⟨x,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change D.mkQ (F g - tensor g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨f,hf⟩ := A.base.data.win.live
  obtain ⟨x,hx⟩ := choose f hf
  obtain ⟨T,op,ne,le,good⟩ := A.rich hf
  have on_T (g : V K) (hg : g ∈ T) : F g - tensor g x ∈ D := by
    obtain ⟨p,q,b,fp,fq,gp,gq,inj,fb,gb⟩ := good g hg
    obtain ⟨c,cn,hc⟩ := A.base.data.win.line.line f hf g
    obtain ⟨y,hy⟩ := choose g (le hg)
    obtain ⟨z,hz⟩ := choose _ hc
    have e := compatible F (A.base.data.win.center _ hf).1 fp fq gp gq inj fb gb cn hx hy hz
    rwa [e] at hy
  obtain ⟨p,hp⟩ := ne
  refine ⟨x,?_⟩
  intro g
  obtain ⟨t,tn,ht⟩ := op.line p hp g
  let L := F - tensor.flip x
  have h : L (p + t • g) ∈ D := on_T _ ht
  rw [map_add,map_smul] at h
  exact (Submodule.smul_mem_iff D tn).mp ((Submodule.add_mem_iff_right D
    (show L p ∈ D from on_T p hp)).mp h)

theorem simultaneous (C : Common a η) :
    ∃ B : M4 K, ∀ b f, C.read b f - tensor f (B *ᵥ b) ∈ D := by
  let F : V K →ₗ[K] V K →ₗ[K] Maps K := ((High39.Last.columns a η).comp C.σ).flip
  let U := (D.mkQ.compRight K).comp F
  let X := (simpleClass D).flip
  obtain ⟨L,hL⟩ := partial_inverse (K:=K) (X:=V K) (Y:=Maps K ⧸ D) X
  let B := LinearMap.toMatrix' (L.comp U)
  refine ⟨B,?_⟩
  intro b f
  have mem : U b ∈ X.range := by
    obtain ⟨s,hs⟩ := A.uniform (C.read b) (fun g _ => C.read_in g b)
    refine ⟨s,?_⟩
    apply LinearMap.ext
    intro g
    have z := (Submodule.Quotient.mk_eq_zero D).mpr (hs g)
    change D.mkQ (C.read b g - tensor g s) = 0 at z
    rw [map_sub] at z
    exact (sub_eq_zero.mp z).symm
  have e : B *ᵥ b = L (U b) := DFunLike.congr_fun (Matrix.toLin'_toMatrix' (L.comp U)) b
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQ (C.read b f - tensor f (B *ᵥ b)) = 0
  rw [e,map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (hL _ mem) f).symm


theorem representation (C : Common a η) :
    Nonempty (Representation C D) := by
  obtain ⟨B,hB⟩ := A.simultaneous C
  obtain ⟨q,hq⟩ := (B0 a η).mkQ_surjective C.q
  have cols (w : Common.Domain a η) (b : V K) : evaluate b (modify C B w) ∈ D := by
    rw [modify_column]
    change columns a η (w.1.val + C.σ w.2) b - tensor w.2 (B *ᵥ b) ∈ D
    rw [map_add,LinearMap.add_apply,add_sub_assoc]
    exact Submodule.add_mem _ (A.sub (full_in w.1.property b)) (hB b w.2)
  refine ⟨modify C B,_,fun w u => (modify_law hq B w u).1,cols,?_⟩
  let s := (a.toCoefficients.beta.leftInverse q - B) *ᵥ η
  obtain ⟨f,hf⟩ := A.base.data.win.live
  have mem : tensor f s ∈ D := by
    have eq : evaluate η (modify C B (0,f)) = tensor f s :=
      LinearMap.ext (fun u => (modify_law hq B (0,f) u).2)
    exact eq ▸ cols (0,f) η
  have e : tensor f s = 0 := congrArg Subtype.val (A.detect hf
    (show ((restrict f).domRestrict D) ⟨_,mem⟩ = ((restrict f).domRestrict D) 0 from
      (restrict_tensor f s).trans (map_zero _).symm))
  obtain ⟨u,h⟩ := exists_dotProduct_eq_one _ (A.base.data.win.center _ hf).1
  have z : (f ⬝ᵥ u) • s = 0 := DFunLike.congr_fun e u
  rw [dotProduct_comm,h,one_smul] at z
  intro w p
  rw [(modify_law hq B w p).2]
  change (w.2 ⬝ᵥ p) • s = 0
  rw [z,smul_zero]


end FixedCharts

end
end Length39.Four
