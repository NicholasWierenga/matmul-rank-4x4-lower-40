module

public import NoFive40

@[expose] public section

/-! Physical rank one in the projected second column space means
that every multiplier is represented by a common column map times a
row in a two-dimensional subspace of the column hyperplane. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}


abbrev rankOne (a : Square K I) (h : V K) : V K →ₗ[K] (I → K) :=
  a.toCoefficients.beta.comp ((vecMulVecBilin K K).flip h)

theorem rank_one_apply (a : Square K I) (h x : V K) :
    rankOne a h x = a.toCoefficients.beta (vecMulVec x h) := rfl

theorem rank_one_mem (a : Square K I) (hh : h ∈ coordinateHyperplane η) (x : V K) :
    rankOne a h x ∈ B0 a η := by
  refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨y,rfl⟩
  change y ᵥ* vecMulVec x h ∈ coordinateHyperplane η
  rw [vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ hh

theorem rank_one_inj (a : Square K I) (hn : h ≠ 0) : Function.Injective (rankOne a h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  exact ((outerProduct_eq_zero_iff _ _).mp
    (a.beta_injective (e.trans (map_zero _).symm))).resolve_right hn

def reads (a : Square K I) (η f : V K) (D : End K (V K)) (z : I → K) (h : V K) :=
  ∀ v ∈ coordinateHyperplane f, words a η v * z = rankOne a h (D v)

def family (a : Square K I) (η f : V K) (D : End K (V K)) : Submodule K (V K) where
  carrier := {h | h ∈ coordinateHyperplane η ∧ ∃ z, reads a η f D z h}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,0,?_⟩
    intro v _
    rw [mul_zero,rank_one_apply,vecMulVec_zero,map_zero]
  add_mem' := by
    rintro h k ⟨hh,z,hz⟩ ⟨hk,w,hw⟩
    refine ⟨Submodule.add_mem _ hh hk,z+w,?_⟩
    intro v hv
    rw [mul_add,hz v hv,hw v hv,rank_one_apply,rank_one_apply,rank_one_apply,vecMulVec_add,map_add]
  smul_mem' := by
    rintro t h ⟨hh,z,hz⟩
    refine ⟨Submodule.smul_mem _ t hh,t • z,?_⟩
    intro v hv
    rw [mul_smul_comm,hz v hv,rank_one_apply,rank_one_apply,vecMulVec_smul,map_smul]

structure Axis (a : Square K I) (η f : V K) (D : End K (V K)) : Prop where
  inj : Function.Injective (D.domRestrict (coordinateHyperplane f))
  all : ∀ z ∈ atZ a η f, ∃ h ∈ coordinateHyperplane η, reads a η f D z h
  plane : 2 ≤ finrank K (family a η f D)

theorem reads.to_word (hz : reads a η f D z h) (hh : h ∈ coordinateHyperplane η) :
    z ∈ atZ a η f :=
  (atZ_iff _ _ _ _).mpr fun v hv => (hz v hv).symm ▸ rank_one_mem a hh _

theorem reads.unique (hz : reads a η f D z h) {w : I → K} (hw : reads a η f D w h)
    (one : (1 : I → K) ∈ dirs a η f) : z = w := by
  obtain ⟨v,hv,e⟩ := one
  have m := (hz v hv).trans (hw v hv).symm
  rwa [e,one_mul,one_mul] at m

theorem one_dir (rd : Ready a η J R f) : (1 : I → K) ∈ dirs a η f := by
  obtain ⟨u,h⟩ := rd.core.h1
  exact ⟨u ᵥ* J,by
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero],h⟩

theorem column_live (rd : Ready a η J R f) (two : finrank K (atZ a η f) = 2) :
    ∃ (D : End K (V K)) (u : V K), u ∈ coordinateHyperplane f ∧ D u ≠ 0 ∧
      D.domRestrict (coordinateHyperplane f) ∈ projectedMaps a η f := by
  obtain ⟨u,hu,unit⟩ := one_dir rd
  obtain ⟨z,hz,zn⟩ := (atZ a η f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 2).trans two.ge))
  have live : block a η z u ≠ 0 := by
    intro v
    have e := block_beta a η hz hu
    rw [v,unit,one_mul,map_zero] at e
    exact zn e.symm
  have ex : ∃ y, block a η z u *ᵥ y ≠ 0 := by
    by_contra! no
    exact live (Full.matrix_ext fun y => (no y).trans (zero_mulVec y).symm)
  obtain ⟨y,yn⟩ := ex
  exact ⟨column a η z y,u,hu,yn,Submodule.subset_span ⟨z,hz,y,rfl⟩⟩

omit [Fintype I] in
theorem proportional {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {U : Submodule K X} (low : finrank K U ≤ 1) {x y : X} (hx : x ∈ U)
    (nx : x ≠ 0) (hy : y ∈ U) : ∃ c : K, c • x = y := by
  have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [finrank_span_singleton nx]; exact low)
  exact Submodule.mem_span_singleton.mp (eq.ge hy)

theorem live_map (rd : Ready a η J R f) (two : finrank K (atZ a η f) = 2)
    (low : finrank K (projectedMaps a η f) ≤ 1) :
    ∃ (D : End K (V K)) (u : V K), u ∈ coordinateHyperplane f ∧ D u ≠ 0 ∧
      ∀ w ∈ atZ a η f, ∀ y : V K, ∃ c : K,
        ∀ v ∈ coordinateHyperplane f, block a η w v *ᵥ y = c • D v := by
  obtain ⟨D,u,hu,yn,mem⟩ := column_live rd two
  let d := D.domRestrict (coordinateHyperplane f)
  have dn : d ≠ 0 := fun e => yn (DFunLike.congr_fun e ⟨u,hu⟩)
  refine ⟨D,u,hu,yn,?_⟩
  intro w hw t
  have ct : (column a η w t).domRestrict (coordinateHyperplane f) ∈ projectedMaps a η f :=
    Submodule.subset_span ⟨w,hw,t,rfl⟩
  obtain ⟨c,ec⟩ := proportional (K:=K) (X:=↥(coordinateHyperplane f) →ₗ[K] V K) (U:=projectedMaps a η f) (x:=d) (y:=(column a η w t).domRestrict (coordinateHyperplane f)) low mem dn ct
  refine ⟨c,?_⟩
  intro p hp
  have e := DFunLike.congr_fun ec (⟨p,hp⟩ : coordinateHyperplane f)
  change c • D p = (column a η w t) p at e
  change (column a η w t) p = c • D p
  exact e.symm

theorem extract (u : V K) (hu : u ∈ coordinateHyperplane f) (yn : D u ≠ 0)
    (all : ∀ w ∈ atZ a η f, ∀ y : V K, ∃ c : K,
      ∀ v ∈ coordinateHyperplane f, block a η w v *ᵥ y = c • D v) :
    ∃ B : (I → K) →ₗ[K] V K, ∀ w ∈ atZ a η f, B w ∈ coordinateHyperplane η ∧
      reads a η f D w (B w) := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ yn
  let B : (I → K) →ₗ[K] V K := (vecMulBilin K K x).comp ((block a η).flip u)
  refine ⟨B,?_⟩
  intro w hw
  refine ⟨(mem_matricesInto _ _).mp (block_mem a η hw hu) ⟨x,rfl⟩,?_⟩
  intro v hv
  rw [← block_beta a η hw hv,rank_one_apply]
  apply congrArg a.toCoefficients.beta
  apply Full.matrix_ext
  intro t
  obtain ⟨c,value⟩ := all w hw t
  change block a η w v *ᵥ t = vecMulVec (D v) (x ᵥ* block a η w u) *ᵥ t
  rw [vecMulVec_mulVec,op_smul_eq_smul,← dotProduct_mulVec,value u hu,
    dotProduct_smul,hx,smul_eq_mul,mul_one,value v hv]

theorem axis_of_one (rd : Ready a η J R f)
    (two : finrank K (atZ a η f) = 2) (low : finrank K (projectedMaps a η f) ≤ 1) :
    ∃ D, Axis a η f D := by
  obtain ⟨D,u,hu,un,all⟩ := live_map rd two low
  obtain ⟨B,maps⟩ := extract u hu un all
  let Z := atZ a η f
  have one := one_dir rd
  obtain ⟨p,hp,unit⟩ := one
  obtain ⟨z,hz,zn⟩ := (atZ a η f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 2).trans two.ge))
  have inj : Function.Injective (D.domRestrict (coordinateHyperplane f)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    have e := (maps z hz).2 v.val v.property
    rw [show D v.val = 0 from zero,map_zero] at e
    have into : z ∈ B0 a η := by
      have q := (atZ_iff _ _ _ _).mp hz p hp
      rwa [unit,one_mul] at q
    have m := (rd.core.hnz _ (words_mem _ _ _) _ into e).resolve_right zn
    exact Subtype.ext (words_injective a η rd.core.hη (m.trans (map_zero _).symm))
  refine ⟨D,inj,fun w hw => ⟨B w,maps w hw⟩,?_⟩
  have le : Z.map B ≤ family a η f D := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨(maps _ hw).1,w,(maps _ hw).2⟩
  have bi : Function.Injective (B.domRestrict Z) := by
    intro w t e
    apply Subtype.ext
    have value := (maps w.val w.property).2
    rw [show B w.val = B t.val from e] at value
    exact value.unique (maps _ t.property).2 ⟨p,hp,unit⟩
  have high := Submodule.finrank_mono le
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj bi] at high
  exact two.ge.trans high


end
end Length39.Small.Single



/-! A rank-one member of the physical second conductor needs a large
set of active first directions. Two independent arguments of its column
map give eight independent contractions. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}


theorem parallel {p q : V K} (pn : p ≠ 0)
    (same : ∀ i j, p i * q j = p j * q i) : ∃ c : K, q = c • p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp pn
  change p i ≠ 0 at hi
  refine ⟨q i / p i,?_⟩
  funext j
  apply mul_left_cancel₀ hi
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ hi,same,mul_comm]

theorem live_choice [Infinite K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (h : V K) (nz : h ≠ 0) :
    ∃ θ : V K, h ⬝ᵥ θ ≠ 0 ∧ ∀ i, a.U i *ᵥ θ ≠ 0 := by
  let S : Option I → Submodule K (V K) :=
    Option.elim' (coordinateHyperplane h) (fun i => (a.U i).mulVecLin.ker)
  have proper (t : Option I) : S t ≠ ⊤ := by
    cases t with
    | none =>
      obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ nz
      intro e
      have z : h ⬝ᵥ x = 0 := e.ge trivial
      exact one_ne_zero (hx.symm.trans ((dotProduct_comm _ _).trans z))
    | some i =>
      intro e
      exact (hn i).1 (Full.matrix_ext fun x =>
        (show a.U i *ᵥ x = 0 from e.ge trivial).trans (zero_mulVec _).symm)
  obtain ⟨θ,out⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S proper
  exact ⟨θ,out none,fun i => out (some i)⟩

theorem point_compare (rd : Ready a η J R f) (i j : I)
    (same : evalLabel a η J i = evalLabel a η J j)
    (θ : V K) (nz : a.U i *ᵥ θ ≠ 0) :
    ∃ c : K, a.U j *ᵥ θ = c • (a.U i *ᵥ θ) := by
  have he := lp_eq _ _ _ rd.core.hg i j same
  apply parallel nz
  apply rd.hdir i j _ θ
  intro r s
  rw [show a.U i *ᵥ η = a.U j *ᵥ η from he,mul_comm]

theorem support_test {u v : V K} (hu : u ∈ coordinateHyperplane f)
    (hv : v ∈ coordinateHyperplane f) (read : reads a η f D z h)
    (un : D u ≠ 0) (out : D v ∉ Submodule.span K {D u})
    (θ : V K) (hn : h ⬝ᵥ θ ≠ 0) (x y : V K)
    (e : words a θ x * (words a η u*z) + words a θ y * (words a η v*z) = 0) :
    x = 0 ∧ y = 0 := by
  have eq := congrArg (gammaOut a) e
  rw [read u hu,read v hv,rank_one_apply,rank_one_apply, map_add,map_zero] at eq
  change gammaOut a (a.toCoefficients.alpha (vecMulVec θ x) * _) +
    gammaOut a (a.toCoefficients.alpha (vecMulVec θ y) * _) = 0 at eq
  rw [gammaOut_mul,gammaOut_mul,mul_vecMulVec,mul_vecMulVec,vecMulVec_mulVec,
    vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,smul_vecMulVec,smul_vecMulVec,
    ← smul_add] at eq
  have z := (smul_eq_zero.mp eq).resolve_left hn
  have xv (i : Fin 4) : x i • D u + y i • D v = 0 := by
    have t := congrArg (fun B => B *ᵥ Pi.single i (1 : K)) z
    simp only [add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_single,
      mul_one,zero_mulVec] at t
    exact t
  have zy : y = 0 := by
    funext i
    by_contra no
    apply out
    have m : y i • D v ∈ Submodule.span K {D u} := by
      rw [eq_neg_of_add_eq_zero_right (xv i)]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    simpa [show y i ≠ 0 from no] using Submodule.smul_mem _ (y i)⁻¹ m
  refine ⟨?_,zy⟩
  funext i
  exact (smul_eq_zero.mp (by simpa [zy] using xv i : x i • D u = 0)).resolve_right un

theorem chart_words (rd : Ready a η J R f) (fn : f ≠ 0) (u : V K)
    (hu : u ∈ coordinateHyperplane f) : words a η u ∈ M3 a η J := by
  rw [← chart_image f fn J R rd.core.hR rd.hf] at hu
  obtain ⟨s,rfl⟩ := hu
  exact ⟨s,rfl⟩

theorem active_directions [Infinite K] (rd : Ready a η J R f)
    (fn : f ≠ 0) (ax : Axis a η f D) (hn : h ≠ 0) (read : reads a η f D z h) :
    8 ≤ (evalLabel a η J '' {i | z i ≠ 0}).ncard := by
  classical
  let F := coordinateHyperplane f
  have rank : finrank K (D.domRestrict F).range = 3 := by
    rw [LinearMap.finrank_range_of_inj ax.inj]
    exact Nat.add_right_cancel (hyper_dim _ fn)
  obtain ⟨_,⟨u,rfl⟩,un⟩ := (D.domRestrict F).range.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 3).trans rank.ge))
  have bad : ¬ (D.domRestrict F).range ≤ Submodule.span K {D u.val} := by
    intro sub
    have lo := Submodule.finrank_mono sub
    rw [rank,finrank_span_singleton (show D u.val ≠ 0 from un)] at lo
    contradiction
  obtain ⟨_,⟨v,rfl⟩,out⟩ := Set.not_subset.mp bad
  obtain ⟨θ,ht,live⟩ := live_choice a rd.nonzero h hn
  let m := words a η u.val
  let n := words a η v.val
  have hm : m ∈ M3 a η J := chart_words rd fn _ u.property
  have hn' : n ∈ M3 a η J := chart_words rd fn _ v.property
  let A := (LinearMap.mulRight K (m*z)).comp (words a θ)
  let B := (LinearMap.mulRight K (n*z)).comp (words a θ)
  let E := A.coprod B
  obtain ⟨G,sub,inj,cov⟩ := representatives (evalLabel a η J) {i | z i ≠ 0}
  rw [← cov,inj.ncard_image]
  have ie : Function.Injective ((evSet K G).comp E) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ e
    have vanish (j : I) : words a θ x j * (m j*z j) + words a θ y j * (n j*z j) = 0 := by
      by_cases zero : z j = 0
      · simp [zero]
      obtain ⟨i,hi,he⟩ := cov.ge (show evalLabel a η J j ∈ evalLabel a η J '' {i | z i ≠ 0}
        from ⟨_,zero,rfl⟩)
      obtain ⟨c,hc⟩ := point_compare rd i j he θ (live i)
      have xz : words a θ x i * (m i*z i) + words a θ y i * (n i*z i) = 0 :=
        congrFun e ⟨i,hi⟩
      have mx : m i = m j := congrFun he ⟨_,hm⟩
      have nx : n i = n j := congrFun he ⟨_,hn'⟩
      rw [← mx,← nx,words_apply,words_apply]
      rw [words_apply,words_apply] at xz
      unfold pts at *
      rw [hc,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      apply mul_left_cancel₀ (show z i ≠ 0 from sub hi)
      linear_combination c*z j*xz
    obtain ⟨a0,b0⟩ := support_test u.property v.property read un out θ ht x y (funext vanish)
    exact Prod.ext a0 b0
  have low := LinearMap.finrank_le_finrank_of_injective ie
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at low
  simpa [V] using low


end
end Length39.Small.Single



/-! A single conductor word certifies ampleness of the whole auxiliary subspace. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

theorem ample_from_word (fr : Frame a η J R) (D : Submodule K (I → K))
    (hz : z ∈ D) (zn : z ≠ 0) (inB : ∀ v ∈ M3 a η J, v*z ∈ B0 a η)
    (nz : ∀ v ∈ M3 a η J, ∀ w ∈ D, v*w = 0 → v = 0 ∨ w = 0) :
    ample (fun i : {i | active D i} => pts a η i.val) := by
  intro φ hφ
  obtain ⟨hm,mn⟩ := full_eval a η fr.hη φ hφ
  let G := {i | active D i}
  let p := fun i : G => pts a η i.val
  let L := Submodule.span K (p '' {i | φ (p i) ≠ 0})
  have top : L.map J.mulVecLin = ⊤ := by
    by_contra ht
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    obtain ⟨ψ,hψ,hL⟩ := Submodule.exists_le_ker_of_notMem hx
    let u := (dotProductEquiv K (Fin 3)).symm ψ
    have eq (v : P3 K) : u ⬝ᵥ v = ψ v :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply ψ) v
    have un : u ≠ 0 := fun z => hψ (by rw [← eq,z,zero_dotProduct])
    have wn : word a η J u ≠ 0 := fun z =>
      un (word_injective _ _ _ fr.hη (rows_inj _ _ fr.hR) (z.trans (map_zero _).symm))
    have liveZ : word a η J u * z ≠ 0 := fun e =>
      zn ((nz _ ⟨u,rfl⟩ _ hz e).resolve_left wn)
    have ex : (fun i => φ (pts a η i)) * (word a η J u*z) ≠ 0 := fun e =>
      liveZ ((fr.hnz _ hm _ (inB _ ⟨u,rfl⟩) e).resolve_left mn)
    obtain ⟨i,e⟩ := Function.ne_iff.mp ex
    obtain ⟨live,activeZ⟩ := mul_ne_zero_iff.mp
      (show φ (pts a η i) * (word a η J u i*z i) ≠ 0 from e)
    obtain ⟨n,zi⟩ := mul_ne_zero_iff.mp activeZ
    have hi : active D i := ⟨_,hz,zi⟩
    have mem : pts a η i ∈ L := Submodule.subset_span ⟨⟨i,hi⟩,live,rfl⟩
    apply n
    rw [value,← dotProduct_mulVec,eq]
    exact hL (Submodule.mem_map_of_mem mem)
  have le := Submodule.finrank_map_le J.mulVecLin L
  rw [top,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at le
  exact le

theorem conic_single [Infinite K] (fr : Frame a η J R) (safe : safeAmple (pts a η) J)
    (D : Submodule K (I → K)) (hd : 3 ≤ finrank K D)
    (hz : z ∈ D) (zn : z ≠ 0) (inB : ∀ v ∈ M3 a η J, v*z ∈ B0 a η)
    (no : ∀ m ∈ M3 a η J, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (many : finrank K D + 4 ≤ (evalLabel a η J '' {i | active D i}).ncard) :
    finrank K D + 3 ≤ finrank K (M3 a η J * D) := by
  have inj := word_injective a η J fr.hη (rows_inj _ _ fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  have lo := coordinate_product_growth_of_noZeroDivisors _ D
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp (by omega)) no
  by_contra! bad
  obtain ⟨A,hA,ha,off⟩ := safe _ (ample_from_word fr D hz zn inB no)
  obtain ⟨N,le,two,four,live⟩ := shorten _ hm fr.h1 (evalLabel a η J)
    (fun i j h => funext fun m => h _ m.property) A ha D
    (by omega) no (by omega) (fun _ h => hA h) many
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ inj val _ two four live
    (fun m hm d hd => no m hm d (le hd))


end
end Length39.Small.Single



#print axioms Length39.Small.Single.axis_of_one
#print axioms Length39.Small.Single.active_directions
#print axioms Length39.Small.Single.conic_single
