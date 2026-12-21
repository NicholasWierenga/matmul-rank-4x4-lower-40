module

public import TwoReduction40

@[expose] public section

/-! In a fixed five-space lifting the projected conductor, no row can kill
three independent members. Add all separated copies of the lift before
specializing the chart, so the dimension bound survives specialization. -/
namespace Length39.Small.LowLift
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}

def project (W : Submodule K (Full.PhysMap K)) :
    Chart K →ₗ[K] W →ₗ[K] Rank38.PhysMap K where
  toFun J := (restrictMap J).domRestrict W
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change x.val (T*(J+B)) = x.val (T*J) + x.val (T*B)
    rw [Matrix.mul_add,map_add]
  map_smul' := by
    intro c J
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro T
    change x.val (T*(c • J)) = c • x.val (T*J)
    rw [Matrix.mul_smul,map_smul]

theorem comparison (W : Submodule K (Full.PhysMap K)) (B : Chart K)
    (hf : B *ᵥ f = 0) (ker : J.mulVecLin.ker = Submodule.span K {f}) (hR : J*R = 1) :
    (project W J).ker ≤ (project W B).ker := by
  have eq : B = B*R*J := by
    have em (x : V K) : x - R *ᵥ (J *ᵥ x) ∈ Submodule.span K {f} := by
      rw [← ker,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,mulVec_mulVec,hR,one_mulVec,sub_self]
    have all (x : V K) : B *ᵥ x = (B*R*J) *ᵥ x := by
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (em x)
      have h := congrArg (fun y => B *ᵥ y) hc
      rw [mulVec_smul,hf,smul_zero,mulVec_sub,mulVec_mulVec,mulVec_mulVec] at h
      exact sub_eq_zero.mp h.symm
    ext i j
    simpa using congrFun (all (Pi.single j 1)) i
  intro Q hQ
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro T
  change Q.val (T*B) = 0
  conv_lhs => rw [eq,← Matrix.mul_assoc]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hQ) (T*(B*R))

def enlarge (a : Square K I) (η : V K) (C : Submodule K (M4 K)) :
    Submodule K (Full.PhysMap K) :=
  Full.space a η ⊔ ⨆ θ : V K, C.map (fullSep θ)

theorem generic_bound {c : I → Kˣ} (G : Low (a.rescale c) η J R f)
    (lift : C.map (mulLeftLinearMap (Fin 4) K J) = projected (a.rescale c) η J) :
    finrank K (project (enlarge a η C) J).range ≤ 32 := by
  let b := a.rescale c
  have sub : (project (enlarge a η C) J).range ≤ restricted b η J := by
    change ((restrictMap J).domRestrict (enlarge a η C)).range ≤ _
    rw [LinearMap.range_domRestrict,enlarge,← space_rescale a η c,Submodule.map_sup]
    refine sup_le le_rfl (Submodule.map_le_iff_le_comap.mpr (iSup_le fun θ => ?_))
    rintro _ ⟨X,hX,rfl⟩
    rw [Submodule.mem_comap,restrict_sep]
    exact all_directions b η J G.rd.core.hη _ (lift.le (Submodule.mem_map_of_mem hX)) θ
  have small : finrank K (M3 b η J * B0 b η) ≤ 20 := G.small
  have high := chart_upper b η J G.rd.core.hη
  exact (Submodule.finrank_mono sub).trans (high.trans (Nat.add_le_add_left small 12))

def Dense (a : Square K I) (η : V K) (S : Set (V K)) (C : Submodule K (M4 K)) : Prop :=
  ∀ T : Set (V K), OpenLine K T → T.Nonempty →
    ∃ f ∈ S ∩ T, ∃ c J R, Low (a.rescale c) η J R f ∧
      C.map (mulLeftLinearMap (Fin 4) K J) = projected (a.rescale c) η J ∧
      ∃ u : P3 K, Function.Surjective (Rank38.evalH (a.rescale c) η J u)

theorem transfer_width {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (A B : X →ₗ[K] Y)
    (le : finrank K A.ker ≤ finrank K B.ker)
    (hi : finrank K A.range ≤ 32) : finrank K B.range ≤ 32 := by
  have d := A.finrank_range_add_finrank_ker
  have e := B.finrank_range_add_finrank_ker
  omega

theorem transfer {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (P : Chart K →ₗ[K] X →ₗ[K] Y)
    (cmp : ∀ {f : V K} {J : Chart K} {R : Test K} (D : Chart K),
      D *ᵥ f = 0 → J.mulVecLin.ker = Submodule.span K {f} → J*R = 1 →
      (P J).ker ≤ (P D).ker)
    (lift : ∀ T : Set (V K), OpenLine K T → T.Nonempty →
      ∃ f ∈ T, ∃ J : Chart K, ∃ R : Test K, J.mulVecLin.ker = Submodule.span K {f} ∧
       J*R = 1 ∧ finrank K (P J).range ≤ 32) (B : Chart K) :
    finrank K (P B).range ≤ 32 := by
  have hk : B.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,xn⟩ := B.mulVecLin.ker.ne_bot_iff.mp hk
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ xn
  let T := P.comp (varyChart B r)
  have atx : varyChart B r x = B := by
    change (r ⬝ᵥ x) • B - vecMulVec (B *ᵥ x) r = B
    rw [hr,show B *ᵥ x = 0 from hx,one_smul,zero_vecMulVec,sub_zero]
  let m := finrank K (P B).ker
  have non : finrank K (T x).ker ≤ m := by
    change finrank K (P (varyChart B r x)).ker ≤ m
    rw [atx]
  obtain ⟨f,hf,J,R,ker,hR,high⟩ :=
    lift _ (kernel_open (X:=X) (Y:=Y) T m) ⟨x,non⟩
  have low : finrank K (P J).ker ≤ finrank K (P B).ker :=
    (Submodule.finrank_mono (cmp _ (varies_zero B r f) ker hR)).trans hf
  exact transfer_width (K:=K) (X:=X) (Y:=Y)
    (P J) (P B) low high

theorem project_bound (W : Submodule K (Full.PhysMap K))
    (lift : ∀ T : Set (V K), OpenLine K T → T.Nonempty →
      ∃ f ∈ T, ∃ J : Chart K, ∃ R : Test K, J.mulVecLin.ker = Submodule.span K {f} ∧
       J*R = 1 ∧ finrank K (project W J).range ≤ 32) (B : Chart K) :
    finrank K (W.map (restrictMap B)) ≤ 32 := by
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=Full.PhysMap K) W
  have cmp : ∀ {g : V K} {D : Chart K} {E : Test K} (B : Chart K),
      B *ᵥ g = 0 → D.mulVecLin.ker = Submodule.span K {g} → D*E = 1 →
      (project W D).ker ≤ (project W B).ker := by
    intro g D E B hg ker hR
    exact comparison W B hg ker hR
  have h := transfer (K:=K) (X:=↥W) (Y:=Rank38.PhysMap K) (project W) cmp lift B
  have e : (project W B).range = W.map (restrictMap B) := LinearMap.range_domRestrict _ _
  rwa [e] at h

theorem special_bound (lift : Dense a η S C) (B : Chart K) :
    finrank K ((enlarge a η C).map (restrictMap B)) ≤ 32 := by
  refine project_bound _ ?_ B
  intro T op nt
  obtain ⟨f,⟨_,hf⟩,c,J,R,G,pr,_⟩ := lift T op nt
  exact ⟨f,hf,J,R,G.ker,G.rd.core.hR,generic_bound G pr⟩

theorem enlarged_onto (p : Prepared a η) (u : P3 K) (un : u ᵥ* J ≠ 0) :
    ((enlarge a η C).map (restrictMap J)).map (Rank38.onRow u) = ⊤ := by
  apply top_unique
  rw [← all_rows p (u ᵥ* J) un]
  rintro _ ⟨Q,hQ,rfl⟩
  refine ⟨restrictMap J Q,⟨Q,Submodule.mem_sup_left hQ,rfl⟩,?_⟩
  apply Full.matrix_ext
  intro x
  rw [Rank38.onRow_apply,Full.onRow_apply,← vecMulVec_mul]
  rfl

theorem rows_cap (W : Submodule K (Rank38.PhysMap K)) (H : Submodule K (Chart K))
    (u : P3 K) (hn : η ≠ 0) (onto : W.map (Rank38.onRow u) = ⊤) (cap : finrank K W ≤ 32)
    (line : ∀ X, chartSep η X ∈ W)
    (all : ∀ X ∈ H, ∀ θ, chartSep θ X ∈ W) :
    finrank K ((Rank38.rowEval u).domRestrict H).ker ≤ 2 := by
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=Rank38.PhysMap K) W
  let F := (Rank38.onRow u).domRestrict W
  have lo : 8 + 3 * finrank K ((Rank38.rowEval u).domRestrict H).ker ≤
      finrank K (F.ker.map W.subtype) := by
    apply Rank38.row_sep_lower η u _ _ hn
    · intro X h
      refine ⟨⟨_,line X⟩,?_,rfl⟩
      change Rank38.onRow u (separableMap matrixTracePairing η X) = 0
      rw [Rank38.sep_row,h,vecMulVec_zero]
    · intro X hx h θ
      refine ⟨⟨_,all X hx θ⟩,?_,rfl⟩
      change Rank38.onRow u (separableMap matrixTracePairing θ X) = 0
      rw [Rank38.sep_row,h,vecMulVec_zero]
  rw [Submodule.finrank_map_subtype_eq] at lo
  have hit : F.range = ⊤ := (LinearMap.range_domRestrict _ _).trans onto
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥W) (V₂:=M4 K) F
  rw [hit,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at eq
  omega

theorem test_row (lift : Dense a η S C) (p : Prepared a η)
    (hR : J*R = 1) (u : P3 K) (un : u ᵥ* J ≠ 0) :
    finrank K ((Rank38.rowEval u).domRestrict
      (C.map (mulLeftLinearMap (Fin 4) K J))).ker ≤ 2 := by
  apply rows_cap ((enlarge a η C).map (restrictMap J)) _ _ p.hη
    (enlarged_onto p u un) (special_bound lift J)
  · intro X
    obtain ⟨Q,hQ,h⟩ := all_separated a η J R hR X
    exact ⟨Q,Submodule.mem_sup_left hQ,h⟩
  · rintro _ ⟨X,hX,rfl⟩ θ
    refine ⟨fullSep θ X,Submodule.mem_sup_right ?_,restrict_sep J θ X⟩
    exact (le_iSup (fun b : V K => C.map (fullSep b)) θ) (Submodule.mem_map_of_mem hX)

theorem row_range (C : Submodule K (M4 K)) (J : Chart K) (u : P3 K) :
    ((Rank38.rowEval u).domRestrict (C.map (mulLeftLinearMap (Fin 4) K J))).range =
      ((Full.rowEval (u ᵥ* J)).domRestrict C).range := by
  rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict,← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro X
  exact (vecMul_vecMul u J X).symm

theorem good_row (A : Data a η S 2) (lift : Dense a η S C) :
    ∃ w : V K, Function.Surjective ((Full.rowEval w).domRestrict C) := by
  obtain ⟨_,_,_,J,_,_,eq,u,hu⟩ := lift S A.win.line A.win.live
  refine ⟨u ᵥ* J,LinearMap.range_eq_top.mp ?_⟩
  rw [← row_range,eq]
  exact LinearMap.range_eq_top.mpr hu

theorem three_rows (u w r : V K) :
    ∃ J : Chart K, ∃ R : Test K, J * R = 1 ∧
      u ∈ J.vecMulLinear.range ∧ w ∈ J.vecMulLinear.range ∧ r ∈ J.vecMulLinear.range := by
  let D : Chart K := Matrix.of ![u,w,r]
  have hn : D.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨f,hf,fn⟩ := D.mulVecLin.ker.ne_bot_iff.mp hn
  obtain ⟨J,R,hR,_,eq⟩ := chart_of_line f fn
  refine ⟨J,R,hR,?_⟩
  rw [eq]
  have zero : D *ᵥ f = 0 := hf
  change f ⬝ᵥ u = 0 ∧ f ⬝ᵥ w = 0 ∧ f ⬝ᵥ r = 0
  rw [dotProduct_comm f u,dotProduct_comm f w,dotProduct_comm f r]
  exact ⟨congrFun zero 0,congrFun zero 1,congrFun zero 2⟩

/-- Extend any chosen row to a three-row chart that sees the entire
five-space. One row leaves a line of undetected matrices, and one more
row suffices to distinguish that line. -/
theorem injective_chart (dim : finrank K C = 5) (u w : V K)
    (onto : Function.Surjective ((Full.rowEval w).domRestrict C)) :
    ∃ J : Chart K, ∃ R : Test K, J * R = 1 ∧ u ∈ J.vecMulLinear.range ∧
      finrank K (C.map (mulLeftLinearMap (Fin 4) K J)) = 5 := by
  let F := (Full.rowEval w).domRestrict C
  have ker : finrank K F.ker = 1 := by
    have eq := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V],
      dim] at eq
    omega
  obtain ⟨X,hX,xn⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp ker.ge)
  have line : Submodule.span K {X} = F.ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem X F.ker).mpr hX)
      (by rw [finrank_span_singleton xn,ker])
  have ex : ∃ r : V K, r ᵥ* X.val ≠ 0 := by
    by_contra! van
    apply xn
    apply Subtype.ext
    ext i j
    simpa [single_vecMul] using congrFun (van (Pi.single i 1)) j
  obtain ⟨r,hr⟩ := ex
  obtain ⟨J,R,hR,hu,⟨s,hs⟩,⟨t,ht⟩⟩ := three_rows u w r
  refine ⟨J,R,hR,hu,?_⟩

  have inj : Function.Injective ((mulLeftLinearMap (Fin 4) K J).domRestrict C) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Y hY
    change J * Y.val = 0 at hY
    have eq (b : P3 K) : (b ᵥ* J) ᵥ* Y.val = 0 := by
      rw [vecMul_vecMul,hY,vecMul_zero]
    have mem : Y ∈ F.ker := by
      change w ᵥ* Y.val = 0
      rw [← hs]
      exact eq s
    rw [← line] at mem
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
    have z : r ᵥ* (c • X.val) = 0 := by rw [← ht];exact eq t
    rw [vecMul_smul] at z
    rw [(smul_eq_zero.mp z).resolve_right hr,zero_smul]
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,dim]

theorem impossible (A : Data a η S 2) (C : Submodule K (M4 K)) (dim : finrank K C = 5)
    (loss : ∃ u : V K, u ≠ 0 ∧ 3 ≤ finrank K ((Full.rowEval u).domRestrict C).ker)
    (lift : Dense a η S C) : False := by
  obtain ⟨u,un,low⟩ := loss
  obtain ⟨w,hw⟩ := good_row A lift
  obtain ⟨J,R,hR,⟨v,hv⟩,five⟩ := injective_chart dim u w hw
  change v ᵥ* J = u at hv
  subst u
  have cap := test_row lift A.win.prep hR v un
  have full := ((Full.rowEval (v ᵥ* J)).domRestrict C).finrank_range_add_finrank_ker
  have part := ((Rank38.rowEval v).domRestrict
      (C.map (mulLeftLinearMap (Fin 4) K J))).finrank_range_add_finrank_ker
  rw [row_range,five] at part
  rw [dim] at full
  omega

end
end Length39.Small.LowLift

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem no_low_lift [CharZero K] [IsAlgClosed K]
    (A : Data a η S 2) (_rect : RectBound K 3 33)
    (C : Submodule K (M4 K)) (dim : finrank K C = 5)
    (loss : ∃ u : V K, u ≠ 0 ∧ 3 ≤ finrank K ((Full.rowEval u).domRestrict C).ker)
    (lift : ∀ T : Set (V K), OpenLine K T → T.Nonempty →
      ∃ f ∈ S ∩ T, ∃ c J R, Low (a.rescale c) η J R f ∧
        C.map (mulLeftLinearMap (Fin 4) K J) = projected (a.rescale c) η J ∧
        ∃ u : P3 K, Function.Surjective (Rank38.evalH (a.rescale c) η J u)) : False :=
  LowLift.impossible A C dim loss lift

end Length39.Small

#print axioms Length39.Small.no_low_lift

