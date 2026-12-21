module

public import PhysicalPencil40
public import FirstThree40
public import LiftSix40

@[expose] public section

/-! A kernel of a nonzero symmetrizing column map forces an
invertible pencil on three dimensions. -/
namespace Length39.Small.SixLimit
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {H : Submodule K (Chart K)} {D E : ColMap K}


section
variable {X Y P : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup P] [Module K P]

omit [Fintype I] in
theorem bound_pencil [IsAlgClosed K] (W : Submodule K X) (A : P → X →ₗ[K] Y)
    (lin : ∀ v u (c : K), A (v - c • u) = A v - c • A u)
    (cap : finrank K X ≤ finrank K W + finrank K Y)
    (size : 0 < finrank K Y) (onto : ∀ u, u ≠ 0 → Function.Surjective (A u))
    (sub : ∀ u, W ≤ (A u).ker) (u v : P) (un : u ≠ 0) :
    ∃ c : K, v = c • u := by
  have ker (t : P) (tn : t ≠ 0) : W = (A t).ker := by
    have hi := (A t).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto t tn),finrank_top] at hi
    exact Submodule.eq_of_le_of_finrank_le (sub t) (by omega)
  let _ := Module.finrank_pos_iff.mp size
  obtain ⟨B,hb⟩ := (A u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (onto _ un))
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (K:=K) (V:=Y) ((A v).comp B)
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  have eq : A u (B y) = y := DFunLike.congr_fun hb y
  refine ⟨c,?_⟩
  by_contra no
  have hit : B y ∈ W := by
    rw [ker _ (sub_ne_zero.mpr no),LinearMap.mem_ker,lin,
      LinearMap.sub_apply,LinearMap.smul_apply,eq]
    exact sub_eq_zero.mpr hy.apply_eq_smul
  exact hy.2 (eq.symm.trans (LinearMap.mem_ker.mp (sub u hit)))
end

def sym (H : Submodule K (Chart K)) : Submodule K (ColMap K) where
  carrier := {D | ∀ C ∈ H, ∀ u v, (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u}
  zero_mem' := by intro C _ u v; simp
  add_mem' := by
    intro D E d e C hc u v
    rw [LinearMap.add_apply,LinearMap.add_apply,dotProduct_add,dotProduct_add,d C hc,e C hc]
  smul_mem' := by
    intro c D d C hc u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,dotProduct_smul,dotProduct_smul,d C hc]

structure Storage (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (H : Submodule K (Chart K)) : Prop where
  fr : Frame a η J R
  dim : finrank K H = 6
  into : ∀ C ∈ H, ∀ θ : V K, chartSep θ C ∈ restricted a η J
  cap : finrank K (restricted a η J) ≤ 33

namespace Storage
variable (G : Storage a η J R H)
include G

theorem eval_three (u : P3 K) (un : u ≠ 0) :
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range := by
  have lo : 8 + 3 * finrank K ((Rank38.rowEval u).domRestrict H).ker ≤
      finrank K (Rank38.vanished a η J u) := by
    apply Rank38.row_sep_lower η u _ _ G.fr.hη
    · intro C h
      refine ⟨all_separated a η J R G.fr.hR C,LinearMap.mem_ker.mpr ?_⟩
      rw [Rank38.sep_row,h,vecMulVec_zero]
    · intro C hc h θ
      refine ⟨G.into C hc θ,LinearMap.mem_ker.mpr ?_⟩
      rw [Rank38.sep_row,h,vecMulVec_zero]
  have count := Rank38.row_dimension a η J R G.fr u un
  have tot := ((Rank38.rowEval u).domRestrict H).finrank_range_add_finrank_ker
  have dim := G.dim
  have cap := G.cap
  omega

theorem rank_one (d : D ∈ sym H) (u : P3 K) (un : u ≠ 0) (du : D u = 0) :
    finrank K D.range ≤ 1 := by
  let X := ((Rank38.rowEval u).domRestrict H).range
  have sub : D.range ≤ coordinateOrthogonal X := by
    rintro _ ⟨v,rfl⟩ _ ⟨C,rfl⟩
    change (u ᵥ* C.val) ⬝ᵥ D v = 0
    rw [d _ C.property,du,dotProduct_zero]
  have le := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at le
  have hi : 3 ≤ finrank K X := G.eval_three u un
  exact le.trans (Nat.sub_le_sub_left hi 4)

end Storage

end
end Length39.Small.SixLimit



/-! Evaluate the restricted space at a fixed column and reduce
the result modulo the distinguished line. -/
namespace Length39.Small.SixLimit
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {H : Submodule K (Chart K)} {D E : ColMap K}


abbrev Ray (η : V K) := V K ⧸ Submodule.span K {η}

def probe (a : Square K I) (η : V K) (J : Chart K) (s : V K) (u : P3 K) :
    ↥(restricted a η J) →ₗ[K] Ray η :=
  (Submodule.span K {η}).mkQ.comp
    (((mulVecBilin K K).flip s).comp ((Rank38.onRow u).domRestrict (restricted a η J)))

theorem probe_val (s : V K) (u : P3 K) (Q : restricted a η J) :
    probe a η J s u Q = (Submodule.span K {η}).mkQ (Rank38.onRow u Q.val *ᵥ s) := rfl

theorem probe_linear (a : Square K I) (η : V K) (J : Chart K) (s : V K)
    (v u : P3 K) (c : K) :
    probe a η J s (v-c • u) = probe a η J s v - c • probe a η J s u := by
  apply LinearMap.ext
  intro Q
  rw [LinearMap.sub_apply,LinearMap.smul_apply,probe_val,probe_val,probe_val,
    Rank38.onRow_apply,Rank38.onRow_apply,Rank38.onRow_apply,vecMulVec_sub,vecMulVec_smul,
    map_sub,map_smul,map_sub,map_smul]

theorem probe_onto (fr : Frame a η J R) {s : V K} (sn : s ≠ 0)
    {u : P3 K} (un : u ≠ 0) : Function.Surjective (probe a η J s u) := by
  intro y
  obtain ⟨x,rfl⟩ := (Submodule.span K {η}).mkQ_surjective y
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ sn
  obtain ⟨Q,hQ,e⟩ := (Rank38.onto_row a η J R fr u un).ge
    (show vecMulVec x t ∈ ⊤ from trivial)
  refine ⟨⟨Q,hQ⟩,?_⟩
  rw [probe_val,show Rank38.onRow u (⟨Q,hQ⟩ : restricted a η J).val = vecMulVec x t from e,
    vecMulVec_mulVec,op_smul_eq_smul,ht,one_smul]

theorem probe_kills (d : D ∈ sym H) (v : P3 K)
    {u : P3 K} (du : D u = 0) {Q : restricted a η J} (hQ : Q.val ∈ carried η H) :
    probe a η J (D v) u Q = 0 := by
  rw [probe_val]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro t ht
  have tn : t ∈ coordinateHyperplane η := ht _ (Submodule.mem_span_singleton_self _)
  have value : u ᵥ* readChart t Q.val = t ᵥ* Rank38.onRow u Q.val := by
    have mem := (tests_range a η J).ge Q.property
    obtain ⟨x,e⟩ := mem
    rw [← e,read_tests]
  change t ⬝ᵥ (Rank38.onRow u Q.val *ᵥ D v) = 0
  rw [dotProduct_mulVec,← value,d _ (carried_read H hQ t tn),du,dotProduct_zero]

theorem Storage.injective [IsAlgClosed K] (G : Storage a η J R H)
    (d : D ∈ sym H) (dn : D ≠ 0) : Function.Injective D := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra un
  have ex : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact dn (LinearMap.ext h)
  obtain ⟨v,hv⟩ := ex
  let X := restricted a η J
  let W := (carried η H).comap X.subtype
  have dim : finrank K (Ray η) = 3 := by
    unfold Ray
    rw [Submodule.finrank_quotient,finrank_span_singleton G.fr.hη]
    simp [V]
  have low : 30 ≤ finrank K W := by
    have h := carried_lower G.fr H G.into
    rw [G.dim] at h
    have eq : W.map X.subtype = X ⊓ carried η H := by
      rw [show W = (carried η H).comap X.subtype from rfl,Submodule.map_comap_eq,
        Submodule.range_subtype]
    change 30 ≤ finrank K ↥(X ⊓ carried η H : Submodule K _) at h
    rwa [← eq,Submodule.finrank_map_subtype_eq] at h
  let _ : AddCommGroup X := Submodule.addCommGroup (R:=K) (M:=Rank38.PhysMap K) X
  let A := fun t : D.ker => probe a η J (D v) t.val
  have lin (t s : D.ker) (c : K) : A (t - c • s) = A t - c • A s :=
    probe_linear a η J (D v) t.val s.val c
  have cap : finrank K X ≤ finrank K W + finrank K (Ray η) :=
    G.cap.trans (by rw [dim];exact Nat.add_le_add_right low 3)
  have sur (t : D.ker) (nt : t ≠ 0) : Function.Surjective (A t) :=
    probe_onto G.fr hv (fun e => nt (Subtype.ext e))
  have kill (t : D.ker) : W ≤ (A t).ker :=
    fun _ h => probe_kills d v t.property h
  let p : D.ker := ⟨u,hu⟩
  have pn : p ≠ 0 := fun e => un (congrArg Subtype.val e)
  have cover : (⊤ : Submodule K D.ker) ≤ Submodule.span K {p} := by
    intro w _
    obtain ⟨c,hc⟩ := bound_pencil (X:=↥X) W A lin cap (by rw [dim];decide) sur kill p w pn
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have rank := G.rank_one d u un hu
  have k := Submodule.finrank_mono cover
  rw [finrank_top,finrank_span_singleton pn] at k
  have eq := D.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at eq
  omega


end
end Length39.Small.SixLimit

#print axioms Length39.Small.SixLimit.Storage.injective


/-! Express the physical column space on the three-row chart and
check symmetry both for the projected conductor and the full one. -/
namespace Length39.Small.SixLimit
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {H : Submodule K (Chart K)} {D E : ColMap K}

open High39.Last

def chartRows (J : Chart K) (hf : J *ᵥ f = 0) : P3 K →ₗ[K] coordinateHyperplane f :=
  J.vecMulLinear.codRestrict (coordinateHyperplane f) fun u => by
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hf,dotProduct_zero]

def chartColumns (J : Chart K) (hf : J *ᵥ f = 0) :
    (↥(coordinateHyperplane f) →ₗ[K] V K) →ₗ[K] ColMap K where
  toFun M := M.comp (chartRows J hf)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

omit [Fintype I] in
theorem chart_columns_inj (fn : f ≠ 0) (hf : J *ᵥ f = 0) (hr : J*R = 1) :
    Function.Injective (chartColumns J hf) := by
  intro D E h
  apply LinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := (chart_image _ fn J R hr hf).ge v.property
  rw [← show chartRows J hf u = v from Subtype.ext hu]
  exact DFunLike.congr_fun h u

abbrev columns (a : Square K I) (η : V K) (J : Chart K) (hf : J *ᵥ f = 0) :=
  (projectedMaps a η f).map (chartColumns J hf)

theorem columns_dim (fn : f ≠ 0) (hf : J *ᵥ f = 0) (hr : J*R = 1) :
    finrank K (columns a η J hf) = finrank K (projectedMaps a η f) :=
  (Submodule.equivMapOfInjective _ (chart_columns_inj fn hf hr) _).finrank_eq.symm

theorem sym_ordinary (rd : Ready a η J R f) (fn : f ≠ 0) :
    columns a η J rd.hf ≤ sym (projected a η J) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  let w : Z3 a η J := ⟨z,(atZ_chart a η f fn J R rd.core.hR rd.hf).le hz⟩
  let B := (High39.Last.column a η z y).domRestrict (coordinateHyperplane f)
  have eq : chartColumns J rd.hf B = Square39.column a η J w y := by
    apply LinearMap.ext
    intro u
    have e : block a η z (u ᵥ* J) = second a η J w u := by
      apply a.beta_injective
      exact (block_beta a η hz (chartRows J rd.hf u).property).trans (beta_second a η J w u).symm
    exact congrArg (fun A => A *ᵥ y) e
  change chartColumns J rd.hf B ∈ sym (projected a η J)
  rw [eq]
  exact column_compatible a η J rd.core.hη w y

theorem sym_star (rd : Ready a η J R f) :
    columns a η J rd.hf ≤ sym (starImage a η J) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩ _ ⟨C,hC,rfl⟩ u v
  change (u ᵥ* (J*C)) ⬝ᵥ Second.col a η z y (v ᵥ* J) =
    (v ᵥ* (J*C)) ⬝ᵥ Second.col a η z y (u ᵥ* J)
  rw [← vecMul_vecMul,← vecMul_vecMul]
  exact Second.compatible rd.core.hη hz y C hC _ _
    (chartRows J rd.hf u).property (chartRows J rd.hf v).property

theorem Storage.regular [IsAlgClosed K] (G : Storage a η J R H)
    (high : 2 ≤ finrank K (sym H)) :
    ∃ D E : ColMap K, two_regular D E ∧
      ∀ X ∈ H, Blocks.regular (d:=transposeColumn D) (e:=transposeColumn E) X := by
  have nz : sym H ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨D,hd,dn⟩ := (sym H).ne_bot_iff.mp nz
  have strict : ¬ sym H ≤ Submodule.span K {D} := by
    intro sub
    have bad := high.trans (Submodule.finrank_mono sub)
    rw [finrank_span_singleton dn] at bad
    contradiction
  obtain ⟨E,he,en⟩ := Set.not_subset.mp strict
  refine ⟨D,E,?_,?_⟩
  · intro c d nn
    apply G.injective ((sym H).add_mem ((sym H).smul_mem c hd) ((sym H).smul_mem d he))
    intro z
    by_cases dz : d = 0
    · rw [dz,zero_smul,add_zero] at z
      exact dn ((smul_eq_zero.mp z).resolve_left (nn.resolve_right (not_not.mpr dz)))
    apply en
    have m : d • E ∈ Submodule.span K {D} := by
      rw [eq_neg_of_add_eq_zero_right z]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have mem := Submodule.smul_mem _ d⁻¹ m
    rw [inv_smul_smul₀ dz] at mem
    exact mem
  intro X hx
  constructor
  · intro u v
    rw [transpose_pair,transpose_pair,hd _ hx]
  intro u v
  rw [transpose_pair,transpose_pair,he _ hx]


end
end Length39.Small.SixLimit

#print axioms Length39.Small.SixLimit.Storage.regular


/-! With two second-conductor words, the only remaining full first
dimension greater than one is two. Its product has dimension five or
admits a regular pencil of column maps on a fixed six-space. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}


theorem two_profile (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (G : Refined (a.rescale c) η J R f 2) :
    finrank K (D3 (a.rescale c) η J) = 4 ∧ finrank K (Rank344.D a η) ≤ 2 ∧
    finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤
      19 + finrank K (Rank344.D a η) ∧
    finrank K (Rank344.E a η) ≤ 6 ∧ (finrank K (Rank344.D a η) = 2 →
      5 ≤ finrank K (Rank344.E a η)) := by
  have cap := no_five rect A gen (by decide) G
  have budget := (projected_budget G.rd.core G.size).1
  rw [G.dim] at budget
  have d : finrank K (D3 (a.rescale c) η J) = 4 := by omega
  have first := first_three A rect (by decide)
  have low : finrank K (Rank344.D a η) ≤ 2 := by
    by_contra! bad
    have three : finrank K (Rank344.D (a.rescale c) η) = 3 := by
      rw [first_dim_scale];omega
    obtain ⟨_,tiny,b,e⟩ := (G.four rect (by decide) d).2.2.2.1 three
    exact no_three_star rect A gen (by decide) G three e b tiny
  have extra := extra_product G.rd.core G.size
  rw [first_dim_scale] at extra
  have two := (first_cap rect G.rd G.size).2.2.2
  rw [star_scale,LinearEquiv.finrank_map_eq,first_dim_scale] at two
  refine ⟨d,low,by omega,?_,two⟩
  by_contra! big
  have hi : 5 ≤ finrank K (Rank344.E (a.rescale c) η) := by
    rw [star_scale,LinearEquiv.finrank_map_eq]
    omega
  have price := G.toGood.star_bound hi
  rw [star_scale,LinearEquiv.finrank_map_eq] at price
  omega

omit [CharZero K] in
theorem dense_refined (A : Data a η S 2) (dense : DenseGood a η S 2)
    (T : Set (V K)) (opT : OpenLine K T) (neT : T.Nonempty) :
    ∃ f ∈ S ∩ T, ∃ c J R, Refined (a.rescale c) η J R f 2 := by
  obtain ⟨W,op,ne,mx⟩ := maximal_charts a η
  obtain ⟨U,u,nu,max⟩ := choose_joint (Full.space a η)
  obtain ⟨f,⟨hs,⟨hw,hu⟩,ht⟩,c,J,R,G,loss⟩ := dense ((W ∩ U) ∩ T)
    ((op.inter u).inter opT) (meet_open _ _ (op.inter u) opT (meet_open W U op u ne nu) neT)
  refine ⟨f,⟨hs,ht⟩,c,J,R,⟨G,A.thin,(mx f hw J R G.ker G.rd.core.hR).rescale c,
    (A.win.center f hs).1,loss⟩,?_,Five39.max_rescale a η A.max c⟩
  rw [space_rescale]
  exact max f hu J R G.ker G.rd.core.hR

theorem regular_at_six (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (G : Refined (a.rescale c) η J R f 2)
    (six : finrank K (Rank344.Phys a η) = 6)
    (high : 2 ≤ finrank K (High39.Last.projectedMaps a η f)) :
    ∃ D E : ColMap K, two_regular D E ∧
      ∀ X ∈ starImage a η J, Blocks.regular (d:=transposeColumn D) (e:=transposeColumn E) X := by
  obtain ⟨_,cap,cost,_⟩ := two_profile A rect gen G
  have small := chart_upper (a.rescale c) η J G.rd.core.hη
  have eq : finrank K (Rank344.E (a.rescale c) η) = 6 := by
    rw [← Rank344.dim_phys,phys_scale,six]
  have dim := (G.toGood.star_dim (by omega)).trans eq
  have storage : Storage (a.rescale c) η J R (starImage (a.rescale c) η J) :=
    ⟨G.rd.core,dim,star_directions G.rd.core.hη,by omega⟩
  have scaled := high.trans (Submodule.finrank_mono (Single.columns_lift a η f c))
  have sz := (SixLimit.columns_dim (a:=a.rescale c) (η:=η) G.fn G.rd.hf G.rd.core.hR).ge
  have reg := storage.regular ((scaled.trans sz).trans (Submodule.finrank_mono (sym_star G.rd)))
  unfold starImage at reg ⊢
  rw [phys_scale] at reg
  exact reg

theorem generic_pencil [Uncountable K] (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (dense : DenseGood a η S 2)
    (six : finrank K (Rank344.Phys a η) = 6) (T : Set (V K)) (op : OpenLine K T)
    (ne : T.Nonempty) :
    ∃ f ∈ S ∩ T, ∃ c J R, Refined (a.rescale c) η J R f 2 ∧
      ∃ D E : ColMap K, two_regular D E ∧
        ∀ X ∈ starImage a η J, Blocks.regular (d:=transposeColumn D) (e:=transposeColumn E) X := by
  obtain ⟨W,ow,nw,_,high⟩ := two_maps A rect
  obtain ⟨f,⟨hf,ht,hw⟩,c,J,R,G⟩ := dense_refined A dense (T ∩ W)
    (op.inter ow) (meet_open _ _ op ow ne nw)
  exact ⟨f,⟨hf,ht⟩,c,J,R,G,regular_at_six A rect gen G six (high _ hw)⟩


end
end Length39.Small

#print axioms Length39.Small.generic_pencil


namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

variable [Uncountable K]

theorem no_first_six (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (dense : DenseGood a η S 2)
    (six : finrank K (Rank344.E a η) = 6) : False := by
  have phys := (Rank344.dim_phys a η).trans six
  exact no_lift_six A phys (generic_pencil A rect gen dense phys)

structure Low (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) : Prop extends Refined a η J R f 2 where
  full : finrank K (Rank344.D a η) ≤ 1
  small : finrank K (M3 a η J * B0 a η) ≤ 20
  four : finrank K (D3 a η J) = 4
  five : finrank K (projected a η J) = 5
  maps : 2 ≤ finrank K (High39.Last.projectedMaps a η f)

def DenseLow (a : Square K I) (η : V K) (S : Set (V K)) : Prop :=
  ∀ T : Set (V K), OpenLine K T → T.Nonempty →
    ∃ f ∈ S ∩ T, ∃ c J R, Low (a.rescale c) η J R f

theorem reduce_two (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (dense : DenseGood a η S 2) :
    (finrank K (Rank344.D a η) = 2 ∧ finrank K (Rank344.E a η) = 5) ∨ DenseLow a η S := by
  obtain ⟨_,_,_,_,_,G⟩ := choose_refined A dense
  obtain ⟨_,hi,_,cap,lo⟩ := two_profile A rect gen G
  by_cases d : finrank K (Rank344.D a η) = 2
  · have ne := no_first_six A rect gen dense
    exact Or.inl ⟨d,le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne cap ne)) (lo d)⟩
  right
  obtain ⟨W,ow,nw,_,high⟩ := two_maps A rect
  intro T op nt
  obtain ⟨f,⟨hf,ht,hw⟩,c,J,R,P⟩ := dense_refined A dense (T ∩ W) (op.inter ow)
    (meet_open _ _ op ow nt nw)
  obtain ⟨four,_,cost,_⟩ := two_profile A rect gen P
  have small : finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 20 := by omega
  have low : finrank K (Rank344.D (a.rescale c) η) ≤ 1 := by rw [first_dim_scale];omega
  have five := ((P.four rect (by decide) four).2.2.1 (low.trans (by decide))).2 small
  exact ⟨f,⟨hf,ht⟩,c,J,R,P,low,small,four,five,(high _ hw).trans
    (Submodule.finrank_mono (Single.columns_lift _ _ _ _))⟩

end
end Length39.Small

#print axioms Length39.Small.reduce_two
