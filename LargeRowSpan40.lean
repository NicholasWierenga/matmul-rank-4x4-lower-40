module

public import QuietLabel40

@[expose] public section

/-! A full rank reading at a middle label with restricted rank
at least two is forced by eight tables with injective evaluations. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}

def label (a : Square K I) (i : I) : Table K →ₗ[K] Dual K (V K) :=
  ((LinearMap.proj i).comp a.toCoefficients.beta).compRight K

theorem simple_label (i : I) (h : coordinateHyperplane η) (d : D) (u : V K) :
    label a i (simpleTable D h.val d) u = (middle a η i h) ⬝ᵥ (d.val u) := by
  change a.rotate.toCoefficients.alpha (hyperplaneInput (d.val u) h.val).val i = _
  rw [Coefficients.alpha_hyperplaneInput_apply,dotProduct_mulVec]
  rfl

omit [Fintype I] in
theorem simple_inj {h : V K} (hn : h ≠ 0) :
    Function.Injective (simpleTable D h) := by
  obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ hn
  intro d e eq
  have t := congrArg (evaluate b) eq
  rw [evaluate_simple,evaluate_simple,dotProduct_comm,hb,one_smul,one_smul] at t
  exact Subtype.ext t

namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)

variable (rigid : ∀ w u, u ≠ 0 → L.T w u = 0 → L.T w = 0)

theorem sub_table : L.T.range ≤ tables η D := by
  rintro _ ⟨w,rfl⟩
  exact ⟨L.cols w,LinearMap.ext (L.nil w)⟩

include rigid in
theorem label_full (hn : η ≠ 0) (high : 7 ≤ finrank K L.T.range)
    (i : I) (hi : 2 ≤ finrank K (middle a η i).range) :
    (tables η D).map (label a i) = ⊤ := by
  let _ : AddCommGroup L.T.range := Submodule.addCommGroup (R:=K) (M:=Table K) _
  let W := (tables η D).map (label a i)
  have bot : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    by_contra un
    let B := (LinearMap.applyₗ (M₂:=M4 K) u).domRestrict L.T.range
    have inj : Function.Injective B := by
      apply (injective_iff_map_eq_zero B).mpr
      rintro ⟨_,w,rfl⟩ z
      exact Subtype.ext (rigid w _ un z)
    have mem (z : L.T.range) : B z ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
      obtain ⟨T,w,rfl⟩ := z
      exact L.base w u
    have killed (z : L.T.range) (s : V K) (hs : s ∈ (middle a η i).range) :
        s ᵥ* B z = 0 := by
      obtain ⟨h,rfl⟩ := hs
      obtain ⟨T,w,rfl⟩ := z
      apply blocked_matrix
      intro b
      let d : D := ⟨evaluate b (L.T w),L.cols w b⟩
      rw [dotProduct_comm]
      change middle a η i h ⬝ᵥ d.val u = 0
      rw [← simple_label]
      exact ((Submodule.mem_dualCoannihilator _).mp hu) _ ⟨_,simple_in h d,rfl⟩
    have low := image_bound (Z:=L.T.range) hn B inj mem _ killed
    exact (show ∀ n : ℕ, 2 ≤ n → ¬ 7 ≤ (4-n)*3 by omega) _ hi (high.trans low)
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),bot,Submodule.dualAnnihilator_bot]

theorem label_line (i : I) (off : L.q i = 0) :
    finrank K (L.T.range.map (label a i)) ≤ 1 := by
  let f := (LinearMap.proj i).comp (words a η)
  have sub : L.T.range.map (label a i) ≤ Submodule.span K {f} := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨C.merge w i,?_⟩
    apply LinearMap.ext
    intro u
    have e := congrFun (L.law w u) i
    rw [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,off,smul_zero,add_zero,mul_comm] at e
    exact e
  apply (Submodule.finrank_mono sub).trans
  by_cases zero : f = 0
  · rw [zero,Submodule.span_zero_singleton,finrank_bot];decide
  exact (finrank_span_singleton zero).le

include rigid in
theorem one_normal [IsAlgClosed K] (h : V K) (hn : h ≠ 0) :
    finrank K (L.T.range.comap (simpleTable D h)) ≤ 1 := by
  by_contra! many
  obtain ⟨d,⟨w,hw⟩,dn,u,un,kill⟩ := singular_in _ many
  have z : L.T w u = 0 := by
    rw [hw]
    change vecMulVec (d.val u) h = 0
    rw [kill,zero_vecMulVec]
  exact dn (simple_inj hn (hw.symm.trans ((rigid _ u un z).trans (map_zero _).symm)))

include rigid in
theorem killed_normal {i : I} {h : coordinateHyperplane η} (hn : h ≠ 0)
    {d : D} (dn : d ≠ 0) (hw : simpleTable D h.val d ∈ L.T.range)
    (zero : label a i (simpleTable D h.val d) = 0) :
    middle a η i h = 0 := by
  obtain ⟨w,hw⟩ := hw
  have inj : Function.Injective d.val := by
    apply (injective_iff_map_eq_zero d.val).mpr
    intro v e
    by_contra vn
    have z : L.T w v = 0 := by
      rw [hw]
      change vecMulVec (d.val v) h.val = 0
      rw [e,zero_vecMulVec]
    exact dn (simple_inj (show h.val ≠ 0 from fun h => hn (Subtype.ext h))
      (hw.symm.trans ((rigid _ v vn z).trans (map_zero _).symm)))
  funext j
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp inj) (Pi.single j 1)
  have t := DFunLike.congr_fun zero v
  rwa [simple_label,hv,dotProduct_single,mul_one] at t

end Representation
end
end Length39.Section
