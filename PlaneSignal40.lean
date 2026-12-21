module

public import PlaneOperators40

@[expose] public section

/-! Associate a rank-at-most-two map to every label by alternating
its evaluated direction against a fixed pencil of column maps. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}
variable {D E : ColMap K}

abbrev Coeff (η : V K) := ↥(coordinateHyperplane η) × ↥(coordinateHyperplane η)

theorem coeff_dim (hn : η ≠ 0) : finrank K (Coeff η) = 6 := by
  unfold Coeff
  rw [finrank_prod,show finrank K (coordinateHyperplane η) = 3 from
    Nat.add_right_cancel (hyper_dim _ hn)]

def paint (η : V K) (D E : ColMap K) : P3 K →ₗ[K] Coeff η →ₗ[K] M4 K where
  toFun u := ((vecMulVecBilin K K (D u)).comp
      ((coordinateHyperplane η).subtype.comp (LinearMap.fst K _ _))) +
    ((vecMulVecBilin K K (E u)).comp
      ((coordinateHyperplane η).subtype.comp (LinearMap.snd K _ _)))
  map_add' := by
    intro u v
    simp only [map_add,LinearMap.add_comp]
    abel
  map_smul' := by
    intro c u
    simp only [map_smul,LinearMap.smul_comp,smul_add,RingHom.id_apply]

theorem paint_apply (η : V K) (D E : ColMap K) (u : P3 K) (h : Coeff η) :
    paint η D E u h = vecMulVec (D u) h.1.val + vecMulVec (E u) h.2.val := rfl

def signal (a : Square K I) (η : V K) (D E : ColMap K) (u : P3 K) :
    Coeff η →ₗ[K] (I → K) := a.toCoefficients.beta.comp (paint η D E u)

def readAt (a : Square K I) (η : V K) (D E : ColMap K) (i : I) :
    P3 K →ₗ[K] Dual K (Coeff η) where
  toFun u := (LinearMap.proj i).comp (signal a η D E u)
  map_add' := by intros; simp only [signal,map_add,LinearMap.comp_add]
  map_smul' := by intros; simp only [signal,map_smul,LinearMap.comp_smul,RingHom.id_apply]

def op (a : Square K I) (η : V K) (J : Chart K) (D E : ColMap K) (i : I) :
    P3 K →ₗ[K] Dual K (Coeff η) :=
  (readAt a η D E i).comp (crossProduct.flip (evaluatedAt a η J i))

theorem word_dot (u : P3 K) (i : I) :
    u ⬝ᵥ evaluatedAt a η J i = word a η J u i := by
  rw [evaluatedAt,dotProduct_mulVec,value]

theorem op_cross (u v : P3 K) (i : I) (h : Coeff η) :
    op a η J D E i (crossProduct u v) h =
    word a η J u i * signal a η D E v h i - word a η J v i * signal a η D E u h i := by
  change readAt a η D E i (crossProduct (crossProduct u v) (evaluatedAt a η J i)) h = _
  rw [cross_cross_eq_smul_sub_smul,word_dot,word_dot,map_sub,map_smul,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  rfl

theorem signal_mem (u : P3 K) (h : Coeff η) : signal a η D E u h ∈ B0 a η := by
  change a.toCoefficients.beta (vecMulVec (D u) h.1.val + vecMulVec (E u) h.2.val) ∈ _
  rw [map_add]
  exact (B0 a η).add_mem (Single.rank_one_mem a h.1.property _) (Single.rank_one_mem a h.2.property _)

theorem signal_val (u : P3 K) (h : Coeff η) (i : I) :
    signal a η D E u h i =
      (h.1.val ᵥ* a.V i) ⬝ᵥ D u + (h.2.val ᵥ* a.V i) ⬝ᵥ E u := by
  change trace (a.V i * (vecMulVec (D u) h.1.val + vecMulVec (E u) h.2.val)) = _
  rw [Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ h.1.val,dotProduct_comm _ h.2.val,dotProduct_mulVec,dotProduct_mulVec]

theorem signal_faithful (dn : D ≠ 0) (en : E ∉ Submodule.span K {D})
    (h : Coeff η) (k : ∀ u, signal a η D E u h = 0) : h = 0 := by
  have eq (u : P3 K) : paint η D E u h = 0 := a.beta_injective ((k u).trans (map_zero _).symm)
  have lin (i : Fin 4) : h.1.val i • D + h.2.val i • E = 0 := by
    apply LinearMap.ext
    intro u
    have t := congrArg (fun M : M4 K => M *ᵥ Pi.single i 1) (eq u)
    rw [paint_apply,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      op_smul_eq_smul,dotProduct_single,dotProduct_single,mul_one,mul_one,zero_mulVec] at t
    exact t
  have s (i : Fin 4) : h.2.val i = 0 := by
    by_contra hn
    apply en
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [eq_neg_of_add_eq_zero_right (lin i)]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext s))
  funext i
  have t := lin i
  rw [s,zero_smul,add_zero] at t
  exact (smul_eq_zero.mp t).resolve_right dn

theorem total (G : Low a η J R f) (dn : D ≠ 0) (en : E ∉ Submodule.span K {D}) :
    4 ≤ finrank K (⨆ i, (op a η J D E i).range : Submodule K (Dual K (Coeff η))) := by
  let W := ⨆ i, (op a η J D E i).range
  let L := W.dualCoannihilator
  obtain ⟨u,hu⟩ := G.rd.core.h1
  have eq (h : Coeff η) (hh : h ∈ L) (v : P3 K) :
      word a η J v * signal a η D E u h = signal a η D E v h := by
    funext i
    have z := (Submodule.mem_dualCoannihilator _).mp hh
      (op a η J D E i (crossProduct u v)) ((le_iSup (fun j => (op a η J D E j).range) i)
        ⟨_,rfl⟩)
    rw [op_cross,show word a η J u = 1 from hu,Pi.one_apply,one_mul,sub_eq_zero] at z
    exact z.symm
  let F := (signal a η D E u).domRestrict L
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h hz
    refine Subtype.ext (signal_faithful (a:=a) dn en h.val ?_)
    intro v
    rw [← eq h.val h.property v,show signal a η D E u h.val = 0 from hz,mul_zero]
  have sub : F.range ≤ Z3 a η J := by
    rintro _ ⟨h,rfl⟩
    apply mem_conductor.mpr
    rintro _ ⟨v,rfl⟩
    change word a η J v * signal a η D E u h.val ∈ _
    rw [eq h.val h.property]
    exact signal_mem _ _
  have cap : finrank K L ≤ 2 := (LinearMap.finrank_range_of_inj inj).ge.trans
    ((Submodule.finrank_mono sub).trans_eq G.dim)
  have dim : finrank K W + finrank K L = 6 :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq W).trans (coeff_dim G.rd.core.hη)
  change 4 ≤ finrank K W
  omega

theorem op_zero (i : I) :
    op a η J D E i (evaluatedAt a η J i) = 0 := by
  change readAt a η D E i (crossProduct (evaluatedAt a η J i) (evaluatedAt a η J i)) = 0
  rw [cross_self,map_zero]

theorem op_rank (fr : Frame a η J R) (i : I) :
    finrank K (op a η J D E i).range ≤ 2 := by
  let T := op a η J D E i
  have bad : T.ker ≠ ⊥ := T.ker.ne_bot_iff.mpr ⟨_,op_zero i,label_ne fr.h1 i⟩
  have h := Submodule.one_le_finrank_iff.mpr bad
  have eq := T.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at eq
  change finrank K T.range ≤ 2
  omega

variable [Infinite K]

theorem active_count (G : Low a η J R f) (rect : RectBound K 3 33)
    (narrow : Narrow (op a η J D E)) :
    {i | op a η J D E i ≠ 0}.ncard ≤ 6 := by
  let A := op a η J D E
  have test (i j : I) (hi : A i ≠ 0) (bad : evalLabel a η J i ≠ evalLabel a η J j) :
      A i (evaluatedAt a η J j) ≠ 0 := by
    intro z
    have r : finrank K (A i).range = 2 := narrow.exact_two hi
    have t := (A i).finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3],r] at t
    have eq : Submodule.span K {evaluatedAt a η J i} = (A i).ker := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (op_zero i)
      rw [finrank_span_singleton (label_ne G.rd.core.h1 i)]
      exact (show ∀ x : ℕ, 2 + x = 3 → x ≤ 1 by omega) _ t
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (LinearMap.mem_ker.mpr z))
    have each (u : P3 K) : word a η J u j = c * word a η J u i := by
      rw [← word_dot,← word_dot,← hc,dotProduct_smul,smul_eq_mul]
    obtain ⟨w,hw⟩ := G.rd.core.h1
    have one := each w
    rw [show word a η J w = 1 from hw,Pi.one_apply,Pi.one_apply,mul_one] at one
    apply bad
    funext m
    obtain ⟨u,hu⟩ := m.property
    change m.val i = m.val j
    rw [← hu,each,← one,one_mul]
  apply (label_count rect G.rd G.size _).trans
  suffices (evalLabel a η J '' {i | A i ≠ 0}).ncard ≤ 2 from Nat.mul_le_mul_left 3 this
  by_contra! bad
  obtain ⟨_,_,_,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,⟨k,hk,rfl⟩,ij,ik,jk⟩ :=
    (Set.two_lt_ncard_iff (by exact Set.toFinite _)).mp bad
  exact narrow.no_three hk (op_zero k) (test i k hi ik) (test j k hj jk)
    (op_zero i) (test j i hj ij.symm)

end
end Length39.Small.Plane

#print axioms Length39.Small.Plane.active_count

