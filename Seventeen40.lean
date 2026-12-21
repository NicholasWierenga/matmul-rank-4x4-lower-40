module

public import NoFlatWide40

@[expose] public section

/-! Two full tensors with a common value line and the diagonal
supply nine dual directions killed by the restricted view. -/
namespace Length39.QuotientPencil
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Tests
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

omit [Fintype I] in
theorem tensor_dim (s : V K) (sn : s ≠ 0) (H : Submodule K (V K)) :
    finrank K (H.map ((tensor (K:=K) (Y:=V K)).flip s)) = finrank K H := by
  have inj : Function.Injective ((tensor (K:=K) (Y:=V K)).flip s) := by
    intro x y e
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero_iff.mp
    intro u
    have h : ((x-y) ⬝ᵥ u) • s = 0 :=
      DFunLike.congr_fun (show (tensor (K:=K) (Y:=V K)).flip s (x-y) = 0 by rw [map_sub,e,sub_self]) u
    exact (smul_eq_zero.mp h).resolve_right sn
  exact (Submodule.equivMapOfInjective _ inj H).finrank_eq.symm

omit [Fintype I] in
theorem missed (s : V K) (sn : s ≠ 0) (H : Submodule K (V K)) (dh : finrank K H = 2) :
    diagonal K s ∉ (pack (H.map ((tensor (K:=K) (Y:=V K)).flip s))).range := by
  have dim := finrank_coordinateOrthogonal H
  rw [Fintype.card_fin,dh] at dim
  obtain ⟨u,hu,un⟩ := (coordinateOrthogonal H).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  rintro ⟨g,hg⟩
  apply un
  funext i
  have e : (g i).val u ⬝ᵥ x = ((s ⬝ᵥ x) • u) i :=
    congrFun (DFunLike.congr_fun (DFunLike.congr_fun hg u) x) i
  obtain ⟨v,hv,ev⟩ := (g i).property
  rw [← ev,dotProduct_comm s x,hx,one_smul] at e
  change ((v ⬝ᵥ u) • s) ⬝ᵥ x = u i at e
  rw [show v ⬝ᵥ u = 0 from hu _ hv,zero_smul,zero_dotProduct] at e
  exact e.symm

theorem nine (hn : η ≠ 0) (s : V K) (sn : s ≠ 0) (H : Submodule K (V K))
    (dh : finrank K H = 2) (sub : ∀ x ∈ H, tensor x s ∈ fullMaps a η) :
    9 ≤ finrank K ↥((dualTest a η).range ⊓ (WideFour.view ⊤ (coordinateHyperplane s)).ker) := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let D := H.map ((tensor (K:=K) (Y:=V K)).flip s)
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 2 := (tensor_dim s sn H).trans dh
  have into : D ≤ fullMaps a η := by
    rintro _ ⟨x,hx,rfl⟩
    exact sub x hx
  have all := include_all a η (fullZ a η) (LinearMap.id : End K (V K))
    (fun y hy u => beta_realize a η ⟨y,hy⟩ u) hn D into
  have reads : (pack D).range ≤ (dualTest a η).range := by
    intro x hx
    obtain ⟨Y,hY,e⟩ := all (Submodule.mem_sup_left hx)
    exact (show Y = x from e) ▸ hY
  have vanish : (pack D).range ≤ (WideFour.view ⊤ (coordinateHyperplane s)).ker := by
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext u x i
    change (g i).val u.val ⬝ᵥ x.val = 0
    obtain ⟨v,hv,h⟩ := (g i).property
    rw [← h]
    change ((v ⬝ᵥ u.val) • s) ⬝ᵥ x.val = 0
    rw [smul_dotProduct,show s ⬝ᵥ x.val = 0 from x.property,smul_zero]
  have diag : diagonal K s ∈ (WideFour.view ⊤ (coordinateHyperplane s)).ker := by
    apply LinearMap.mem_ker.mpr
    funext u x
    change (s ⬝ᵥ x.val) • u.val = 0
    rw [show s ⬝ᵥ x.val = 0 from x.property,zero_smul]
  have inc : (pack D).range ⊔ Submodule.span K {diagonal K s} ≤
      (dualTest a η).range ⊓ (WideFour.view ⊤ (coordinateHyperplane s)).ker :=
    sup_le (le_inf reads vanish) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨diagonal_mem hn _,diag⟩)
  have low := Submodule.finrank_mono inc
  rw [Submodule.finrank_sup_span_singleton (missed _ sn _ dh),
    LinearMap.finrank_range_of_inj (pack_inj D),finrank_pi_fintype] at low
  simpa [dim] using low

theorem seventeen [IsAlgClosed K] (B : WideFour.Box a η S) (s : V K) (sn : s ≠ 0)
    (H : Submodule K (V K)) (dh : finrank K H = 2)
    (sub : ∀ x ∈ H, tensor x s ∈ fullMaps a η) :
    finrank K (Rank344.M a η *
      (matricesInto (S:=Fin 4) (coordinateHyperplane s)).map a.toCoefficients.gamma) ≤ 17 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let R := coordinateHyperplane s
  let F := WideFour.view ⊤ R
  let T := F.comp (dualTest a η)
  have bound : finrank K T.range ≤ 17 := by
    have cost := count_kernel F (dualTest a η).range
    rw [B.dual] at cost
    have loss := nine B.data.win.prep.hη s sn H dh sub
    unfold T
    rw [LinearMap.range_comp]
    exact (show ∀ a b : ℕ, a+b=26 → 9 ≤ b → a ≤ 17 by omega) _ _ cost loss
  have dim := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,B.data.size] at dim
  have cap : finrank K (coordinateOrthogonal T.ker) ≤ 17 := by
    rw [finrank_coordinateOrthogonal,B.data.size]
    omega
  apply le_trans _ cap
  apply Submodule.finrank_mono
  apply Submodule.mul_le.mpr
  rintro _ ⟨A,hA,rfl⟩ _ ⟨C,hC,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η B.data.win.prep.hη ⟨A,hA⟩
  rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
  exact WideFour.viewed (a:=a) (η:=η) (R:=R)
    (show u ∈ (⊤ : Submodule K (V K)) from trivial) ⟨⟨C,hC⟩,rfl⟩

end
end Length39.QuotientPencil

#print axioms Length39.QuotientPencil.seventeen

