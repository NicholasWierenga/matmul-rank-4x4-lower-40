module

public import High334

@[expose] public section

/-! Eliminate e=7 directly. Saturation would force a five-dimensional
kernel of physical contractions modulo the normalizing line. Its elements
have rank at least two and their evaluations at any two full-rank labels
lie in a four-dimensional space. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
abbrev Test (K : Type*) := Matrix (Fin 4) (Fin 3) K

section
variable {X Y : Type*}
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem large_kernel (hX : finrank K X = 12) (hY : finrank K Y = 12)
    (b : Y →ₗ[K] X →ₗ[K] K) (hb : Function.Injective b)
    (H : Submodule K Y) (U : Submodule K (X →ₗ[K] P K)) (η : P K) (hη : η ≠ 0)
    (hline : ∀ y, separableMap b η y ∈ U)
    (hall : ∀ y ∈ H, ∀ θ : P K, separableMap b θ y ∈ U)
    (hU : finrank K U ≤ 26) (hH : 7 ≤ finrank K H) :
    ∃ W : Submodule K X, 5 ≤ finrank K W ∧
      ∀ T ∈ W, ∀ q ∈ U, q T ∈ Submodule.span K {η} := by
  let L := Submodule.span K {η}
  let trH := (b.comp H.subtype).flip
  let T : Submodule K (X →ₗ[K] P K) :=
    U ⊓ ⨅ x : trH.ker, L.comap (LinearMap.applyₗ x.val)
  have line (y : Y) : separableMap b η y ∈ T := by
    refine ⟨hline y,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    exact L.smul_mem (b y x.val) (Submodule.subset_span (Set.mem_singleton η))
  have all (y : Y) (hy : y ∈ H) (θ : P K) : separableMap b θ y ∈ T := by
    refine ⟨hall y hy θ,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    have hz : b y x.val = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) ⟨y,hy⟩
    change b y x.val • θ ∈ L
    rw [hz,zero_smul]
    exact L.zero_mem
  have td := finrank_le_of_separable_maps_and_line b hb H T η hη line all
  rw [hY,Fintype.card_fin] at td
  change 12 + 2 * finrank K H ≤ finrank K T at td
  have ht : T = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have dim := trH.finrank_range_add_finrank_ker
  have hl := trH.range.finrank_le
  rw [Module.finrank_linearMap,finrank_self,mul_one] at hl
  rw [ht] at td
  refine ⟨trH.ker,by omega,?_⟩
  intro x hx q hq
  have hmem : q ∈ T := ht.symm ▸ hq
  exact (Submodule.mem_iInf _).mp hmem.2 ⟨x,hx⟩

end

variable (a : Alg K I) (η : P K)

def Regular : Prop := ∀ i, η ∈ (a.V i).mulVecLin.range → Function.Surjective (a.V i).mulVecLin

theorem no_rank_one (n : Normal a η) (T : Test K) (ht : T.rank ≤ 1)
    (hc : ∀ i, a.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) : T = 0 := by
  classical
  obtain ⟨x,u,rfl⟩ := exists_vecMulVec_of_rank_le_one T ht
  have hF := dimF η n.nonzero
  have hp : coordinateHyperplane η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨z,hz,hn⟩ := Submodule.ne_bot_iff _ |>.mp hp
  let A := vecMulVec η u
  let B := vecMulVec x z
  have hm : a.toCoefficients.alpha A ∈ M a η :=
    ⟨_,(hyperplaneInput η u).property,rfl⟩
  have hb : a.toCoefficients.beta B ∈ restB a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [Matrix.vecMulLinear_apply,show B = vecMulVec x z from rfl,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hz
  have he : a.toCoefficients.alpha A * a.toCoefficients.beta B = 0 := by
    funext i
    obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (hc i)
    change a.toCoefficients.alpha (vecMulVec η u) i * a.toCoefficients.beta (vecMulVec x z) i = 0
    rw [← Coefficients.physicalContraction_rankOne,← hc',dotProduct_smul,
      dotProduct_comm,show η ⬝ᵥ z = 0 from hz,smul_zero]
  rcases n.nz _ hm _ hb he with ha | hb'
  · have h0 : A = 0 := a.alpha_injective (ha.trans (map_zero _).symm)
    have hu := ((outerProduct_eq_zero_iff _ _).mp h0).resolve_left n.nonzero
    exact (outerProduct_eq_zero_iff _ _).mpr (Or.inr hu)
  · have h0 : B = 0 := a.beta_injective (hb'.trans (map_zero _).symm)
    have hx := ((outerProduct_eq_zero_iff _ _).mp h0).resolve_right hn
    exact (outerProduct_eq_zero_iff _ _).mpr (Or.inl hx)

theorem pair_zero (W : Submodule K (Test K)) (d : 5 ≤ finrank K W)
    (hη : η ≠ 0) (hreg : Regular a η)
    (line : ∀ T ∈ W, ∀ i : I, a.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η})
    (i j : I) (hi : η ∈ (a.V i).mulVecLin.range) (hj : η ∈ (a.V j).mulVecLin.range) :
    ∃ T ∈ W, T ≠ 0 ∧ T *ᵥ (a.U i *ᵥ η) = 0 ∧ T *ᵥ (a.U j *ᵥ η) = 0 := by
  let e (k : I) : W →ₗ[K] S K :=
    { toFun T := T.val *ᵥ (a.U k *ᵥ η)
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec _ _ _ }
  have dim (k : I) (hk : η ∈ (a.V k).mulVecLin.range) : finrank K (e k).range ≤ 2 := by
    let L := Submodule.span K {η}
    let q := L.mkQ.comp (a.V k).mulVecLin
    have sub : (e k).range ≤ q.ker := by
      rintro _ ⟨T,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mpr (line T.val T.property k)
    have sur : Function.Surjective q := L.mkQ_surjective.comp (hreg k hk)
    have h := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Submodule.finrank_quotient,
      show finrank K L = 1 from finrank_span_singleton hη,
      show finrank K (Fin 3 → K) = 3 by simp,show finrank K (Fin 4 → K) = 4 by simp] at h
    change 2 + finrank K q.ker = 4 at h
    have cap : finrank K q.ker ≤ 2 := by omega
    exact (Submodule.finrank_mono sub).trans cap
  let f := (e i).rangeRestrict.prod (e j).rangeRestrict
  have hn : f.ker ≠ ⊥ := by
    intro hf
    have e' := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hf)
    rw [Module.finrank_prod] at e'
    have d1 := dim i hi
    have d2 := dim j hj
    omega
  obtain ⟨T,hT,hn⟩ := f.ker.ne_bot_iff.mp hn
  have h := LinearMap.mem_ker.mp hT
  exact ⟨T.val,T.property,fun h0 => hn (Subtype.ext h0),
    congrArg (fun x => (Prod.fst x).val) h, congrArg (fun x => (Prod.snd x).val) h⟩

theorem strict_kernel (n : Normal a η) (hreg : Regular a η)
    (W : Submodule K (Test K)) (d : 5 ≤ finrank K W)
    (line : ∀ T ∈ W, ∀ i : I, a.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) :
    False := by
  have witness (T : Test K) (ht : T ∈ W) (hn : T ≠ 0) :
      ∃ i, η ∈ (a.V i).mulVecLin.range ∧ T *ᵥ (a.U i *ᵥ η) ≠ 0 := by
    by_contra! h
    have vanish (i : I) : a.toCoefficients.physicalContraction η i T = 0 := by
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line T ht i)
      by_cases hc0 : c = 0
      · rw [← hc,hc0,zero_smul]
      have hi : η ∈ (a.V i).mulVecLin.range := by
        apply (Submodule.smul_mem_iff _ hc0).mp
        rw [hc]
        exact ⟨T *ᵥ (a.U i *ᵥ η),rfl⟩
      change a.V i *ᵥ (T *ᵥ (a.U i *ᵥ η)) = 0
      rw [h i hi,mulVec_zero]
    obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ n.nonzero
    have eq := a.physicalContraction_reconstruction η T z
    exact hn (by simpa [vanish,hz] using eq.symm)
  obtain ⟨T,hT,tn⟩ := W.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨i,hi,ni⟩ := witness T hT tn
  have hn : a.U i *ᵥ η ≠ 0 := fun h => ni (by rw [h,mulVec_zero])
  obtain ⟨Q,hQ,qn,qi,_⟩ := pair_zero a η W d n.nonzero hreg line i i hi hi
  obtain ⟨j,hj,nj⟩ := witness Q hQ qn
  obtain ⟨R,hR,rn,ri,rj⟩ := pair_zero a η W d n.nonzero hreg line i j hi hj
  have rank : 1 < R.rank := lt_of_not_ge (fun h => rn (no_rank_one a η n R h (line R hR)))
  have dk : finrank K R.mulVecLin.ker ≤ 1 := by
    have hr := R.mulVecLin.finrank_range_add_finrank_ker
    rw [show finrank K (Fin 3 → K) = 3 by simp] at hr
    change 1 < finrank K R.mulVecLin.range at rank
    omega
  have eq : Submodule.span K {a.U i *ᵥ η} = R.mulVecLin.ker :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ri)
      (dk.trans_eq (finrank_span_singleton hn).symm)
  have hj' : a.U j *ᵥ η ∈ Submodule.span K {a.U i *ᵥ η} := by rw [eq]; exact rj
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hj'
  exact nj (by rw [← hc,mulVec_smul,qi,smul_zero])

theorem strict (hr : Fintype.card I = 26) (n : Normal a η) (hreg : Regular a η) :
    finrank K (E a η) ≤ 6 := by
  by_contra! big
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,hr] at cap
  obtain ⟨W,d,line⟩ := large_kernel
    (by simp [Module.finrank_matrix]) (by simp [Module.finrank_matrix])
    (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4)) matrixTracePairing_injective
    (Phys a η) _ η n.nonzero (a.trace_separable_mem_physicalContractionSpan η)
    (a.conductorPhysicalSpace_separable_mem η n.nonzero Set.univ (by intros; trivial))
    cap (by rw [dim_phys];exact big)
  exact strict_kernel a η n hreg W d (fun T ht i =>
    line T ht _ (Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩))

end
end Rank334

#print axioms Rank334.strict

