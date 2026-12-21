module

public import StarNozero40

@[expose] public section

/-! Full first-product rows cannot be confined to a single line.
Consequently a generic chart retains the full product. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {W : Submodule K (V K)}

abbrev fullContraction (a : Square K I) (η : V K) :=
  Fintype.linearCombination K (Full.gen a η)

theorem included (a : Square K I) (η : V K) :
    Full.space a η ≤ (fullContraction a η).range := by
  rw [fullContraction,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.val,rfl⟩

theorem trace_prod (a : Square K I) (η : V K) (x : I → K)
    (B : M4 K) (u : V K) :
    (words a η u * a.toCoefficients.beta B) ⬝ᵥ x =
      trace (Full.onRow u (fullContraction a η x) * B) := by
  rw [fullContraction,Fintype.linearCombination_apply,map_sum,Matrix.sum_mul,trace_sum]
  simp only [map_smul,unprojected_row,Matrix.smul_mul,trace_smul]
  apply Finset.sum_congr rfl
  intro i _
  change (words a η u i * trace (a.V i * B)) * x i =
    x i * (words a η u i * trace (a.V i * B))
  ring

theorem lift_separable (hn : η ≠ 0) (C : M4 K) (θ : V K)
    (h : θ = η ∨ (C ∈ Rank344.Phys a η ∧ C ∈ rowBlock W)) :
    separableMap matrixTracePairing θ C ∈
      (coordinateOrthogonal (Rank344.M a η * fixedCode a η W)).map (fullContraction a η) := by
  have mem : separableMap matrixTracePairing θ C ∈ Full.space a η := by
    rcases h with rfl|h
    · exact a.trace_separable_mem_physicalContractionSpan _ _
    exact a.conductorPhysicalSpace_separable_mem η hn Set.univ (by intros;trivial) C h.1 θ
  obtain ⟨x,hx⟩ := included _ _ mem
  refine ⟨x,?_,hx⟩
  change Rank344.M a η * fixedCode a η W ≤ ((dotProductBilin K K).flip x).ker
  apply Submodule.mul_le.mpr
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
  have e : words a η v = a.toCoefficients.alpha A :=
    congrArg a.toCoefficients.alpha (congrArg Subtype.val hv)
  change (a.toCoefficients.alpha A * a.toCoefficients.beta B) ⬝ᵥ x = 0
  rw [← e,trace_prod,hx,Full.sep_row,vecMulVec_mul,trace_vecMulVec]
  rcases h with rfl|h
  · exact (mem_matricesInto _ _).mp hB.1 ⟨v ᵥ* C,rfl⟩
  have lives : v ᵥ* C ∈ W := (mem_matricesInto _ _).mp h.2 ⟨v,rfl⟩
  have kill : (v ᵥ* C) ᵥ* B = 0 := (Submodule.mem_iInf _).mp hB.2 ⟨_,lives⟩
  rw [kill,dotProduct_zero]

theorem no_strip [IsAlgClosed K] (p : Prepared a η) (hr : Fintype.card I = 39)
    (dim : finrank K W = 1) (mem : rowBlock W ≤ Rank344.Phys a η) : False := by
  let M := Rank344.M a η
  let D := fixedCode a η W
  let T := (coordinateOrthogonal (M * D)).map (fullContraction a η)
  have bound := finrank_le_of_separable_maps_and_line (U:=M4 K) (V:=M4 K) matrixTracePairing matrixTracePairing_injective
    (rowBlock W) T η p.hη (fun C => lift_separable (a:=a) (W:=W) p.hη C η (Or.inl rfl))
    (fun C hc θ => lift_separable (a:=a) (W:=W) p.hη C θ (Or.inr ⟨mem hc,hc⟩))
  rw [rowBlock,finrank_matricesInto,dim,Fintype.card_fin,show finrank K (M4 K) = 16 by
    simp [M4,Module.finrank_matrix]] at bound
  have d : finrank K D = 9 := by rw [code_dim _ _ _ p.hη,dim]
  have m : finrank K M = 4 := by
    unfold M Rank344.M
    rw [a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ p.hη),Fintype.card_fin]
  have grow := coordinate_product_growth_of_noZeroDivisors M D
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hm _ hw => p.hnz _ hm _ (code_sub _ _ _ hw))
  have cap := Submodule.finrank_map_le (fullContraction a η) (coordinateOrthogonal (M * D))
  rw [finrank_coordinateOrthogonal,hr] at cap
  change finrank K T ≤ _ at cap
  have lo : 28 ≤ finrank K T := bound
  omega

theorem star_free [IsAlgClosed K] (p : Prepared a η) (hr : Fintype.card I = 39) :
    ∃ f, isFree (Rank344.Phys a η) f := by
  by_contra! h
  obtain ⟨u,un,hu⟩ := whole_strip (Rank344.Phys a η) (physical_row_cap p hr.le) (by
    intro f
    have hf := h f
    unfold isFree at hf
    push Not at hf
    obtain ⟨s,hs,sn⟩ := hf
    exact ⟨s,sn,hs⟩)
  let L : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip u
  have inj : Function.Injective L := assembled_inj (fun _ => _) (fun _ => un)
  let W := Submodule.span K {u}
  have dim : finrank K W = 1 := finrank_span_singleton un
  have eq : L.range = rowBlock W := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨v,rfl⟩
      change v ᵥ* vecMulVec x u ∈ W
      rw [vecMul_vecMulVec]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    rw [rowBlock,finrank_matricesInto,dim,Fintype.card_fin,LinearMap.finrank_range_of_inj inj]
    simp [V]
  apply no_strip p hr dim
  rw [← eq]
  rintro _ ⟨x,rfl⟩
  exact hu x

end
end Length39.Three
#print axioms Length39.Three.star_free

/-! The test budget on a plane of row arguments. This is the
restricted version of Length39.Small.product_space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {J : Chart K} {R : Test K} {c : I → Kˣ}

variable (a : Square K I) (η : V K) (J : Chart K)

theorem orth_portion (hn : η ≠ 0) (P : Submodule K (P3 K)) (S : Submodule K (V K))
    (rows : ∀ C ∈ starImage a η J, ∀ v ∈ P, v ᵥ* C ∈ S) :
    (carried η (starImage a η J)).comap (tests a η J) ≤
      coordinateOrthogonal (P.map (word a η J) * fixedCode a η S) := by
  intro x hx
  change P.map (word a η J) * fixedCode a η S ≤ ((dotProductBilin K K).flip x).ker
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,hu,rfl⟩ _ ⟨B,hB,rfl⟩
  let A := Rank38.onRow u (tests a η J x)
  have off (z : V K) (hz : z ∈ coordinateHyperplane η) : z ᵥ* (A*B) = 0 := by
    have mem := rows _ (carried_read _ hx z hz) u hu
    rw [read_tests] at mem
    rw [← vecMul_vecMul]
    exact (Submodule.mem_iInf _).mp hB.2 ⟨_,mem⟩
  obtain ⟨w,hw⟩ := lines_only _ off
  change vecMulVec η w = A * B at hw
  have zero : B *ᵥ η = 0 := by
    funext i
    have e : (Pi.single i 1 ᵥ* B) ⬝ᵥ η = 0 :=
      (dotProduct_comm _ _).trans ((mem_matricesInto _ _).mp hB.1 ⟨Pi.single i 1,rfl⟩)
    rwa [← dotProduct_mulVec,single_dotProduct,one_mul] at e
  have van := congrArg (fun M => M *ᵥ η) hw
  rw [vecMulVec_mulVec,op_smul_eq_smul,← mulVec_mulVec,zero,mulVec_zero] at van
  have tr : trace (A * B) = 0 := by
    rw [← hw,trace_vecMulVec,dotProduct_comm]
    exact (smul_eq_zero.mp van).resolve_right hn
  have e : A = ∑ i, (x i * word a η J u i) • a.V i := by
    apply Rank38.matrix_ext
    intro v
    unfold A
    rw [Rank38.onRow_apply,tests_eval]
  rw [e,Matrix.sum_mul,trace_sum] at tr
  change (word a η J u * a.toCoefficients.beta B) ⬝ᵥ x = 0
  simpa only [dotProduct,Pi.mul_apply,Coefficients.beta,traceCoordinates,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using tr

theorem portion_size (R : Test K) (fr : Frame a η J R)
    (P : Submodule K (P3 K)) (S : Submodule K (V K)) (rows : ∀ C ∈ starImage a η J, ∀ v ∈ P, v ᵥ* C ∈ S) :
    3 * finrank K (starImage a η J) + finrank K (P.map (word a η J) * fixedCode a η S) ≤
      finrank K (M3 a η J * B0 a η) := by
  let T := carried η (starImage a η J)
  let F := tests a η J
  have low := carried_lower fr (starImage a η J) (star_directions fr.hη)
  have hi := Submodule.finrank_mono (orth_portion a η J fr.hη P S rows)
  rw [finrank_coordinateOrthogonal] at hi
  have grow := chart_upper a η J fr.hη
  have top := Submodule.finrank_le (P.map (word a η J) * fixedCode a η S)
  rw [Module.finrank_fintype_fun_eq_card] at top
  have ker := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Rank38.PhysMap K) F
  have im : F.range = restricted a η J := tests_range _ _ _
  rw [im,Module.finrank_fintype_fun_eq_card] at ker
  have sub : F.ker ≤ T.comap F := by
    intro x hx
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact T.zero_mem
  have split := count_kernel (X:=I → K) (Z:=Rank38.PhysMap K) F (T.comap F)
  rw [Submodule.map_comap_eq,im,inf_eq_right.mpr sub] at split
  change finrank K (T.comap F) ≤ _ at hi
  change 12 + 3 * finrank K (starImage a η J) ≤ finrank K ↥(restricted a η J ⊓ T : Submodule K _) at low
  have first := (Nat.add_le_add_right low (finrank K F.ker)).trans (split.le.trans hi)
  have last := ker.symm.le.trans (Nat.add_le_add_right grow (finrank K F.ker))
  omega

variable {a η J}

theorem image_free (G : Good a η J R f n) (free : isFree (Rank344.Phys a η) f) :
    finrank K (starImage a η J) = finrank K (Rank344.Phys a η) := by
  rw [starImage,← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro C hz
  change J*C.val = 0 at hz
  have col (i : Fin 4) : ∃ x : K, x • f = C.val *ᵥ Pi.single i 1 := by
    apply Submodule.mem_span_singleton.mp
    rw [← G.ker,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,hz,zero_mulVec]
  choose s hs using col
  have eq : vecMulVec f s = C.val := by
    ext i j
    simpa [vecMulVec_apply,mul_comm] using congrFun (hs j) i
  have sn := free s (eq.symm ▸ C.property)
  exact Subtype.ext (eq.symm.trans (by rw [sn,vecMulVec_zero];rfl))

theorem portion_impossible [IsAlgClosed K]
    (G : Good a η J R f 3) (free : isFree (Rank344.Phys a η) f)
    (high : 4 ≤ finrank K (Rank344.Phys a η))
    (low : finrank K (M3 a η J * B0 a η) ≤ 21)
    (P : Submodule K (P3 K)) (dp : 2 ≤ finrank K P)
    (W : Submodule K (V K)) (dw : finrank K W ≤ 1)
    (rows : ∀ C ∈ starImage a η J, ∀ v ∈ P, v ᵥ* C ∈ W) : False := by
  let M := P.map (word a η J)
  let D := fixedCode a η W
  have dm : finrank K M = finrank K P := by
    unfold M
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext
      (word_injective _ _ _ G.rd.core.hη (rows_inj _ _ G.rd.core.hR) e))
  have dd : finrank K D = 3 * (4-finrank K W) := code_dim _ _ _ G.rd.core.hη
  have sub : M ≤ M3 a η J := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  have grow := coordinate_product_growth_of_noZeroDivisors M D
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hm _ hd => G.rd.core.hnz _ (M_sub _ _ _ (sub hm)) _ (code_sub _ _ _ hd))
  have cap := portion_size _ _ _ _ G.rd.core P W rows
  rw [image_free G free] at cap
  change _ + finrank K (M * D) ≤ _ at cap
  omega

end
end Length39.Three
#print axioms Length39.Three.portion_impossible

/-! Full rows on the product-dimension boundary. A row line cannot
contain every value on a three-dimensional argument space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {d : Rank344.D a η}
variable [IsAlgClosed K]

abbrev rowSpace (a : Square K I) (η : V K) :=
  ⨆ u : V K, ((Full.rowEval u).domRestrict (Rank344.Phys a η)).range

omit [IsAlgClosed K] in
theorem into_rows {C : M4 K} (hc : C ∈ Rank344.Phys a η) (u : V K) :
    u ᵥ* C ∈ rowSpace a η := (le_iSup
      (fun w => ((Full.rowEval w).domRestrict (Rank344.Phys a η)).range) u)
        (show _ ∈ ((Full.rowEval u).domRestrict (Rank344.Phys a η)).range from ⟨⟨C,hc⟩,rfl⟩)

namespace Boundary
variable (A : Boundary a η S)
include A

omit [IsAlgClosed K] in
theorem element : ∃ d : Rank344.D a η, d ≠ 0 := by
  let _ : Nontrivial (Rank344.D a η) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank K (Rank344.D a η) from A.one.ge)
  exact exists_ne _

omit [IsAlgClosed K] in
theorem full_form (dn : d ≠ 0) :
    Rank344.Phys a η = (Cubic.matrix a η d).range := by
  have ne : d.val ≠ 0 := fun e => dn (Subtype.ext e)
  have eq : Submodule.span K {d.val} = Rank344.D a η := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d.property))
    (A.one.le.trans_eq (finrank_span_singleton ne).symm)
  have sub : Rank344.E a η ≤ (Cubic.matrix a η d).range.map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨X,hX,rfl⟩ z hz
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η A.data.win.prep.hη ⟨X,hX⟩
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge hz)
    have e : words a η u = a.toCoefficients.alpha X :=
      congrArg a.toCoefficients.alpha (congrArg Subtype.val hu)
    refine ⟨_,⟨t • u,rfl⟩,?_⟩
    rw [Cubic.evaluate,map_smul,e,smul_mul_assoc,mul_smul_comm]
  apply le_antisymm
  · intro C hc
    obtain ⟨D,hD,e⟩ := sub hc
    exact a.gamma_injective e ▸ hD
  rintro _ ⟨x,rfl⟩
  exact matrix_mem _ _ _ _

theorem four (rect : RectBound K 3 33) : finrank K (Rank344.Phys a η) = 4 := by
  obtain ⟨d,dn⟩ := A.element
  rw [A.full_form dn,LinearMap.finrank_range_of_inj (full_injection rect A.data.win.prep A.data.size d dn)]
  simp [V]

theorem no_part (rect : RectBound K 3 33)
    (X W : Submodule K (V K)) (dx : 3 ≤ finrank K X) (dw : finrank K W ≤ 1)
    (rows : ∀ C ∈ Rank344.Phys a η, ∀ v ∈ X, v ᵥ* C ∈ W) : False := by
  obtain ⟨y,hy⟩ := star_free A.data.win.prep A.data.size
  obtain ⟨f,free,_,_,c,J,R,G,low,_⟩ := A.tight _ (Length39.Small.free_open _)
    (show {g | isFree (Rank344.Phys a η) g}.Nonempty from ⟨y,hy⟩)
  have ok : isFree (Rank344.Phys (a.rescale c) η) f := by rw [phys_scale];exact free
  have hi : 4 ≤ finrank K (Rank344.Phys (a.rescale c) η) := by
    rw [phys_scale,A.four rect]
  let P := X.comap J.vecMulLinear
  have dp : 2 ≤ finrank K P := by
    let r := X.mkQ.comp J.vecMulLinear
    have ker : r.ker = P := by
      ext v
      exact (Submodule.Quotient.mk_eq_zero X)
    have e := r.finrank_range_add_finrank_ker
    rw [ker,show finrank K (P3 K) = 3 by simp [P3]] at e
    have up := r.range.finrank_le
    rw [Submodule.finrank_quotient,show finrank K (V K) = 4 by simp [V]] at up
    omega
  apply portion_impossible G.toGood ok hi low.le P dp W dw
  rintro _ ⟨C,hC,rfl⟩ v hv
  rw [phys_scale] at hC
  change v ᵥ* (J*C) ∈ W
  rw [← vecMul_vecMul]
  exact rows C hC _ hv

theorem two_rows (rect : RectBound K 3 33) : 2 ≤ finrank K (rowSpace a η) := by
  by_contra! small
  apply A.no_part rect ⊤ _ (by simp [V]) (Nat.le_of_lt_succ small)
  exact fun _ h _ _ => into_rows h _

end Boundary
end
end Length39.Three
#print axioms Length39.Three.Boundary.no_part
