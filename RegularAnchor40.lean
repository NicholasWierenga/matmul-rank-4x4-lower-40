module

public import RegularPassage40

@[expose] public section

/-! A fixed row captures at least three column directions in nearby hyperplanes. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


def readRow (a : Square K I) (η r : V K) : V K →ₗ[K] (I → K) →ₗ[K] V K :=
  ((block a η).flip r).lcomp K (V K) |>.comp (vecMulBilin K K)

abbrev hidden (a : Square K I) (η f r : V K) :=
  ((readRow a η r).flip.domRestrict (atZ a η f)).flip.ker

theorem hidden_iff : x ∈ hidden a η f r ↔ ∀ z ∈ atZ a η f, x ᵥ* block a η z r = 0 :=
  ⟨fun h z hz => DFunLike.congr_fun (LinearMap.mem_ker.mp h) ⟨z,hz⟩,
    fun h => LinearMap.mem_ker.mpr (LinearMap.ext fun z => h _ z.property)⟩

theorem hidden_small (B : ReadBasis a η f r s)
    (big : 3 ≤ finrank K (projectedMaps a η f)) : finrank K (hidden a η f r) ≤ 1 := by
  let D := projectedMaps a η f
  let T := (LinearMap.applyₗ (M₂:=V K) (⟨r,B.fr⟩ : coordinateHyperplane f)).domRestrict D
  have act (F : coordinateHyperplane f →ₗ[K] V K) (h : F ∈ D)
      (v : coordinateHyperplane f) (x : V K) :
      B.op v.val x ⬝ᵥ F ⟨r,B.fr⟩ = x ⬝ᵥ F v := by
    induction h using Submodule.span_induction with
    | mem X hx =>
      obtain ⟨z,hz,y,rfl⟩ := hx
      change B.op v.val x ⬝ᵥ (block a η z r *ᵥ y) = x ⬝ᵥ (block a η z v.val *ᵥ y)
      have mem := (atZ_iff _ _ _ _).mp hz
      rw [dotProduct_mulVec,dotProduct_mulVec,B.on_pair v.property _ (mem _ B.fr) (mem _ v.property)]
    | zero => exact (dotProduct_zero _).trans (dotProduct_zero _).symm
    | add l m _ _ h k => rw [LinearMap.add_apply,LinearMap.add_apply,dotProduct_add,dotProduct_add,h,k]
    | smul c l _ h => rw [LinearMap.smul_apply,LinearMap.smul_apply,dotProduct_smul,dotProduct_smul,h]
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F h
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply dotProduct_eq_zero_iff.mp
    intro x
    change F.val v ⬝ᵥ x = 0
    rw [dotProduct_comm,← act _ F.property]
    rw [show F.val ⟨r,B.fr⟩ = 0 from h,dotProduct_zero]
  have sub : hidden a η f r ≤ coordinateOrthogonal T.range := by
    intro x hx
    rintro _ ⟨F,rfl⟩
    change F.val ⟨r,B.fr⟩ ⬝ᵥ x = 0
    have zero (Y) (hy : Y ∈ D) : Y ⟨r,B.fr⟩ ⬝ᵥ x = 0 := by
      induction hy using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨z,hz,y,rfl⟩ := hY
        change (block a η z r *ᵥ y) ⬝ᵥ x = 0
        rw [dotProduct_comm,dotProduct_mulVec,hidden_iff.mp hx _ hz,zero_dotProduct]
      | zero => exact zero_dotProduct _
      | add l m _ _ h k => rw [LinearMap.add_apply,add_dotProduct,h,k,add_zero]
      | smul c l _ h => rw [LinearMap.smul_apply,smul_dotProduct,h,smul_zero]
    exact zero _ F.property
  have bound := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,LinearMap.finrank_range_of_inj inj] at bound
  exact bound.trans ((Nat.sub_le_sub_left big 4).trans (by decide))

theorem hidden_open (W : Window a η S 3) (hf : f ∈ S)
    (small : finrank K (hidden a η f r) ≤ 1) :
    ∃ U, OpenLine K U ∧ f ∈ U ∧ U ⊆ S ∧ ∀ g ∈ U, finrank K (hidden a η g r) ≤ 1 := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ (W.center _ hf).1
  have nt : t ⬝ᵥ f ≠ 0 := ht.trans_ne one_ne_zero
  let H := hidden a η f r
  obtain ⟨M,hm⟩ := H.exists_isCompl
  let L := (dotProductBilin K K t).smulRight ((readRow a η r).domRestrict M)
  let Q := projectedTest a η t
  have good : observable Q L f := by
    intro x hx
    have mem : x.val ∈ H := by
      apply hidden_iff.mpr
      intro z hz
      rw [← projected_ker a η t f nt] at hz
      have e : (t ⬝ᵥ f) • (x.val ᵥ* block a η z r) = 0 := hx hz
      exact (smul_eq_zero.mp e).resolve_left nt
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule K (V K)) from
      hm.inf_eq_bot.le ⟨mem,x.property⟩)
  obtain ⟨U,op,fu,all⟩ := stable_kernel Q L f good
  refine ⟨_,(op.inter (outside_open (coordinateHyperplane t))).inter W.line,⟨⟨fu,nt⟩,hf⟩,
    fun _ h => h.2,?_⟩
  rintro g ⟨⟨gu,gn⟩,gs⟩
  have tn : t ⬝ᵥ g ≠ 0 := gn
  have obs := all g gu (by unfold Q;rw [projected_ker _ _ _ _ tn,projected_ker _ _ _ _ nt,
    W.dim g gs,W.dim f hf])
  have dis : hidden a η g r ⊓ M = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have zero : (⟨x,hx.2⟩ : M) = 0 := by
      apply obs
      intro z hz
      change z ∈ (projectedTest a η t g).ker at hz
      rw [projected_ker _ _ _ _ tn] at hz
      change (t ⬝ᵥ g) • (x ᵥ* block a η z r) = 0
      rw [hidden_iff.mp hx.1 z hz,smul_zero]
    exact congrArg Subtype.val zero
  have d := Submodule.finrank_sup_add_finrank_inf_eq (hidden a η g r) M
  rw [dis,finrank_bot] at d
  have cap := (hidden a η g r ⊔ M).finrank_le
  have dim := Submodule.finrank_add_eq_of_isCompl hm
  change finrank K H ≤ 1 at small
  omega

structure RegularField (a : Square K I) (η r : V K) (U : Set (V K)) where
  win : Window a η U 3
  rn : r ≠ 0
  live : Live a η r
  meet : ∃ f, Here U r f
  op : V K → V K →ₗ[K] End K (V K)
  unit : ∀ f, Here U r f → ∀ x, op f r x = x
  pair : ∀ f, Here U r f → ∀ v, f ⬝ᵥ v = 0 → OnPair a η r v (op f v)
  commute : ∀ f, Here U r f → ∀ u v, f ⬝ᵥ u = 0 → f ⬝ᵥ v = 0 →
    ∀ x, op f u (op f v x) = op f v (op f u x)
  small : ∀ f ∈ U, finrank K (hidden a η f r) ≤ 1
  den : V K → K
  alg : Algebraic den
  nz : ∀ f ∈ U, den f ≠ 0
  N : V K → V K →ₗ[K] End K (V K)
  num : Algebraic N
  agree : ∀ f ∈ U, den f • op f = N f

theorem Regular.choose_row [Infinite K] (G : Regular (a.rescale c) η J R f) :
    ∃ u : P3 K, RegularPoint (a.rescale c) η J R f u ∧ Live a η (u ᵥ* J) := by
  let b := a.rescale c
  obtain ⟨u,high⟩ := G.full
  have top : Function.Surjective (evalH b η J u) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (high.trans (by simp [V])))
  have bij : Function.Bijective (evaluatedRows b η J u) := by
    rw [evaluatedRows_apply]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (G.b.trans (by simp [V]))).mpr top,top⟩
  let L := fun i => ((LinearMap.proj i).comp (word b η J)).ker
  have prop (i : I) : L i ≠ ⊤ := by
    intro h
    obtain ⟨w,hw⟩ := G.rd.core.h1
    have e : word b η J w i = 0 := h.ge (show w ∈ (⊤ : Submodule K (P3 K)) from trivial)
    rw [hw,Pi.one_apply] at e
    exact one_ne_zero e
  obtain ⟨v,nz,test,ok⟩ := open_bijection (evaluatedRows b η J) bij (by simp [V]) L prop
  rw [evaluatedRows_apply] at test
  refine ⟨v,⟨G,nz,test⟩,?_⟩
  intro i hi
  apply ok i
  change (a.toCoefficients.rescale c).alpha (vecMulVec η (v ᵥ* J)) i = 0
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
  change ((c i)⁻¹ : Kˣ).val * words a η (v ᵥ* J) i = 0
  rw [hi,mul_zero]

theorem RegularCase.build [IsAlgClosed K] (A : RegularCase a η S) :
    ∃ r U, ∃ T : RegularField a η r U, ∃ f, Here U r f ∧
      ∃ v w : V K, ∃ M : Submodule K (V K), f ⬝ᵥ v = 0 ∧ f ⬝ᵥ w = 0 ∧
        finrank K M + 1 = finrank K (V K) ∧ Avoids (T.op f v) (T.op f w) M := by
  obtain ⟨f,⟨_,hf⟩,big,c,J,R,G⟩ := A.dense Set.univ (by intro u h y; simp) Set.univ_nonempty
  obtain ⟨u,C,hLive⟩ := G.choose_row
  obtain ⟨v,w,sl⟩ := C.basis
  obtain ⟨B⟩ := C.read_basis (v:=v) (show Independent u v from sl.indep)
  let r := u ᵥ* J
  obtain ⟨L,opL,fL,subL,small⟩ := hidden_open A.data.win hf (hidden_small B big)
  obtain ⟨Q,hQ,P,opP,fp,ok⟩ := A.passage G B
  let U := L ∩ P
  have fn : f ∈ U := ⟨fL,fp⟩
  have line := opL.inter opP
  have ne : U.Nonempty := ⟨f,fn⟩
  have inc : U ⊆ S := fun _ h => subL h.1
  have win : Window a η U 3 :=
    ⟨A.data.win.prep,line,ne,fun _ h => A.data.win.center _ (inc h),
      fun _ h => A.data.win.dim _ (inc h)⟩
  have rn : r ≠ 0 := fun e => C.un (rows_inj _ _ G.rd.core.hR
    (e.trans J.vecMulLinear.map_zero.symm))
  have here : Here U r f := ⟨fn,B.fr⟩
  have agree : Algebraic (fun g => (Q.t ⬝ᵥ g) • Q.num g) :=
    (Algebraic.linear (dotProductBilin K K Q.t)).smul Q.num_poly
  let N := fun g => (Q.t ⬝ᵥ g) • Q.num g
  have eq (g) (hg : g ∈ U) : Q.scale g • Q.field g = N g := by
    unfold Passage.field N
    rw [smul_smul,mul_div_cancel₀ _ (ok g hg.2).ns]
  refine ⟨r,U,⟨win,rn,hLive,⟨f,here⟩,Q.field,fun g h => Q.unit (ok g h.1.2) h.2,
    fun g h _ hx => Q.on_pair (ok g h.1.2) h.2 hx,
    fun g h _ _ hx hy => Q.commute A opP ⟨_,fp⟩ ok h.1.2 hx hy,
    fun g h => small _ h.1,Q.scale,Q.pivot_poly.determinant,fun g h => (ok g h.2).ns,N,agree,eq⟩,
    f,here,v ᵥ* J,w ᵥ* J,_,?_,?_,C.codim,?_⟩
  · rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]
  · rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]
  change Avoids (Q.field f (v ᵥ* J)) (Q.field f (w ᵥ* J)) _
  have same (x : P3 K) : Q.field f (x ᵥ* J) = C.op x := by
    rw [Q.field_start,hQ]
    exact LinearMap.ext (B.op_chart C rfl x)
  rw [same,same]
  exact C.avoids _ _ sl

end
end Length39.Three

#print axioms Length39.Three.RegularCase.build

