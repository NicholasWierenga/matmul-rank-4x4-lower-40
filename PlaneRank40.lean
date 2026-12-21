module

public import PlaneSignal40

@[expose] public section

/-! The inactive labels have row rank one, with a possible exception
at one evaluated direction. Count their total rank in the crossed map. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}
variable {D E : ColMap K}

theorem projected_rank (fr : Frame a η J R) (i : I)
    (small : finrank K (rowImage a i (coordinateHyperplane η)) ≤ 2) :
    rowRank a i ≤ finrank K (rowImage a i (coordinateHyperplane η)) := by
  let M := a.V i
  let W := coordinateHyperplane η
  have miss : η ∉ M.mulVecLin.range := by
    intro mem
    have onto : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp (fr.hreg i mem)
    have inj : Function.Injective M.vecMulLinear := by
      intro x y eq
      funext j
      obtain ⟨z,hz⟩ := onto (Pi.single j 1)
      have h : (x ᵥ* M) ⬝ᵥ z = (y ᵥ* M) ⬝ᵥ z := congrArg (fun t => t ⬝ᵥ z) eq
      rw [← dotProduct_mulVec,← dotProduct_mulVec,show M *ᵥ z = Pi.single j 1 from hz,
        dotProduct_single,dotProduct_single,mul_one,mul_one] at h
      exact h
    have hi : finrank K W = 3 := Nat.add_right_cancel (hyper_dim η fr.hη)
    have bad : finrank K W ≤ 2 :=
      (Submodule.equivMapOfInjective _ inj W).finrank_eq.le.trans small
    omega
  have ex : ∃ k ∈ coordinateOrthogonal M.mulVecLin.range, k ⬝ᵥ η ≠ 0 := by
    by_contra! h
    apply miss
    rw [← coordinateOrthogonal_involutive M.mulVecLin.range]
    exact h
  obtain ⟨k,hk,kn⟩ := ex
  have zero : k ᵥ* M = 0 := by
    funext j
    have h : (M *ᵥ Pi.single j 1) ⬝ᵥ k = 0 := hk _ ⟨_,rfl⟩
    rwa [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at h

  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  let c := (x ⬝ᵥ η) / (k ⬝ᵥ η)
  refine ⟨x - c • k,?_,?_⟩
  · change η ⬝ᵥ (x-c • k) = 0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ kn,sub_self]
  change (x-c • k) ᵥ* M = x ᵥ* M
  rw [sub_vecMul,smul_vecMul,zero,smul_zero,sub_zero]

theorem kill_pair (top : D.range ⊔ E.range = ⊤) (x : V K)
    (hd : ∀ v, x ⬝ᵥ D v = 0) (he : ∀ v, x ⬝ᵥ E v = 0) : x = 0 := by
  funext i
  have m : Pi.single i 1 ∈ D.range ⊔ E.range := top.ge trivial
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp m
  have h := congrArg (fun z => x ⬝ᵥ z) eq
  rw [dotProduct_add,hd,he,zero_add,dotProduct_single,mul_one] at h
  exact h.symm

def probes (D E : ColMap K) (u : P3 K) : V K →ₗ[K] K × K where
  toFun x := (x ⬝ᵥ D u, x ⬝ᵥ E u)
  map_add' := by intros; simp [add_dotProduct]
  map_smul' := by intros; simp [smul_dotProduct]

theorem inactive {i : I} {u : P3 K} (hu : word a η J u = 1) (z : op a η J D E i = 0)
    {x : V K} (hx : x ∈ rowImage a i (coordinateHyperplane η)) (v : P3 K) :
    x ⬝ᵥ D v = word a η J v i * (x ⬝ᵥ D u) ∧
    x ⬝ᵥ E v = word a η J v i * (x ⬝ᵥ E u) := by
  obtain ⟨y,hy,rfl⟩ := hx
  have h (p : Coeff η) := op_cross (a:=a) (η:=η) (J:=J) (D:=D) (E:=E) u v i p
  have eq (p : Coeff η) : signal a η D E v p i = word a η J v i * signal a η D E u p i := by
    have q := h p
    rw [z,LinearMap.zero_apply,LinearMap.zero_apply,hu,Pi.one_apply,one_mul] at q
    exact sub_eq_zero.mp q.symm
  constructor
  · simpa [signal_val] using eq (⟨y,hy⟩,0)
  · simpa [signal_val] using eq (0,⟨y,hy⟩)

theorem inactive_size (fr : Frame a η J R) (top : D.range ⊔ E.range = ⊤)
    {i : I} (z : op a η J D E i = 0) :
    rowRank a i ≤ 2 ∧ (2 ≤ rowRank a i → ∃ x : V K,
      (∀ v : P3 K, x ⬝ᵥ D v = 0) ∧ ∀ v : P3 K, x ⬝ᵥ E v = word a η J v i) := by
  obtain ⟨u,hu⟩ := fr.h1
  let W := rowImage a i (coordinateHyperplane η)
  let F := (probes D E u).domRestrict W
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have hd : x.val ⬝ᵥ D u = 0 := congrArg Prod.fst h
    have he : x.val ⬝ᵥ E u = 0 := congrArg Prod.snd h
    refine Subtype.ext (kill_pair top x.val ?_ ?_)
    · intro v
      rw [(inactive hu z x.property v).1,hd,mul_zero]
    · intro v
      rw [(inactive hu z x.property v).2,he,mul_zero]

  have size : finrank K W ≤ 2 := (LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    (by rw [finrank_prod,finrank_self])
  have lift : rowRank a i ≤ finrank K W := projected_rank fr i size
  refine ⟨lift.trans size,fun two => ?_⟩
  have onto : F.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self]
    exact le_antisymm size (two.trans lift)
  obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp onto (0,1)
  have hd : x.val ⬝ᵥ D u = 0 := congrArg Prod.fst hx
  have he : x.val ⬝ᵥ E u = 1 := congrArg Prod.snd hx
  refine ⟨x.val,fun v => ?_,fun v => ?_⟩
  · rw [(inactive hu z x.property v).1,hd,mul_zero]
  rw [(inactive hu z x.property v).2,he,mul_one]

theorem heavy_count [Infinite K] (G : Low a η J R f) (rect : RectBound K 3 33)
    (inj : Function.Injective D) (top : D.range ⊔ E.range = ⊤) :
    {i | op a η J D E i = 0 ∧ 2 ≤ rowRank a i}.ncard ≤ 3 := by
  obtain ⟨u,hu⟩ := G.rd.core.h1
  apply plane_missing rect G.rd G.size
  rintro i ⟨zi,hi⟩ j ⟨zj,hj⟩ _ ⟨v,rfl⟩
  obtain ⟨x,dx,ex⟩ := (inactive_size G.rd.core top zi).2 hi
  obtain ⟨y,dy,ey⟩ := (inactive_size G.rd.core top zj).2 hj
  have one : x ⬝ᵥ E u = 1 := (ex u).trans (congrFun hu i)
  have two : y ⬝ᵥ E u = 1 := (ey u).trans (congrFun hu j)
  have xn : x ≠ 0 := fun z => zero_ne_one (by rw [z,zero_dotProduct] at one;exact one)
  have line : Submodule.span K {x} = coordinateOrthogonal D.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      rintro _ ⟨w,rfl⟩
      exact (dotProduct_comm _ _).trans (dx w)
    rw [finrank_span_singleton xn,finrank_coordinateOrthogonal,Fintype.card_fin,
      LinearMap.finrank_range_of_inj inj,show finrank K (P3 K) = 3 by simp [P3]]
  have mem : y ∈ coordinateOrthogonal D.range := by
    rintro _ ⟨w,rfl⟩
    exact (dotProduct_comm _ _).trans (dy w)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge mem)
  rw [← hc,smul_dotProduct,one,smul_eq_mul,mul_one] at two
  rw [two,one_smul] at hc
  rw [← ex,← ey,hc]

theorem impossible [Infinite K] (G : Low a η J R f) (rect : RectBound K 3 33)
    (inj : Function.Injective D) (top : D.range ⊔ E.range = ⊤)
    (narrow : Narrow (op a η J D E)) : False := by
  classical
  let L := {i | op a η J D E i ≠ 0}
  let H := {i | op a η J D E i = 0 ∧ 2 ≤ rowRank a i}
  have l : L.ncard ≤ 6 := active_count G rect narrow
  have h : H.ncard ≤ 3 := heavy_count G rect inj top
  have each (i : I) :
      finrank K (rowImage a i ⊤) ≤
        1 + (if i ∈ L then 3 else 0) + (if i ∈ H then 1 else 0) := by
    apply (image_le a i _).trans
    by_cases z : op a η J D E i = 0
    · have off : i ∉ L := fun nz => nz z
      rw [ite_eq_right off]
      by_cases big : 2 ≤ rowRank a i
      · rw [ite_eq_left (show i ∈ H from ⟨z,big⟩)]
        exact (inactive_size G.rd.core top z).1
      omega
    · rw [ite_eq_left (show i ∈ L from z)]
      have le : rowRank a i ≤ 4 :=
        (Submodule.finrank_le _).trans_eq (by simp)
      omega
  have lo := (crossed a ⊤).trans (Finset.sum_le_sum fun i _ => each i)
  have count (S : Set I) [DecidablePred (· ∈ S)] (m : ℕ) :
      (∑ i, if i ∈ S then m else 0) = S.ncard * m := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    congr 1
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ S))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [finrank_top,show finrank K (V K) = 4 by simp [V],Finset.sum_add_distrib,
    Finset.sum_add_distrib,count L 3,count H 1,Finset.sum_const,Finset.card_univ,G.size,
    smul_eq_mul] at lo
  omega

end
end Length39.Small.Plane

#print axioms Length39.Small.Plane.impossible

