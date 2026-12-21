module

public import SingularPlane40
public import FiniteNormals40

@[expose] public section

/-! Exclude a nine-dimensional table span. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}

namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)


include P inside prep in
theorem avoid_plane [Infinite K] :
    ∃ b : V K, ∀ h : V K, h ≠ 0 → h ⬝ᵥ b = 0 →
      ∀ w : Common.Domain a η, L.T w ≠ 0 → ∀ d : D, L.T w = simpleTable D h d →
      ∀ u : V K, u ≠ 0 → L.T w u ≠ 0 := by
  obtain ⟨W,fin,all⟩ := finite_lines _ _ P.good (P.π L.q)
  let _ : Finite W := fin.to_subtype
  let R : Option W → Common.Domain a η → Prop
    | none => fun w => P.π (C.merge w) = 0
    | some t => fun w => P.π (C.merge w) ≠ 0 ∧ P.π (C.merge w) ∈ Submodule.span K {t.val}
  let E (t : Option W) := { h : V K | h ≠ 0 ∧ ∃ w, R t w ∧ L.T w ≠ 0 ∧
    ∃ d : D, L.T w = simpleTable D h d }
  have unique (t : Option W) (h : V K) (hh : h ∈ E t) (g : V K) (hg : g ∈ E t)
      (b : V K) (hb : h ⬝ᵥ b = 0) : g ⬝ᵥ b = 0 := by
    obtain ⟨_,x,hx,xn,d,eq⟩ := hh
    obtain ⟨_,y,hy,yn,e,eg⟩ := hg
    cases t with
    | none => exact L.unique_dead P eq eg hx hy xn yn hb
    | some t =>
      apply L.unique_mod P inside prep eq eg hy.1 _ hb
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx.2
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hy.2
      have cn : c ≠ 0 := fun z => hx.1 (hc.symm.trans (by rw [z,zero_smul]))
      exact ⟨r/c,by rw [← hc,smul_smul,div_mul_cancel₀ _ cn,hr]⟩
  have choices (t : Option W) : ∃ U : Submodule K (V K), U ≠ ⊤ ∧
      ∀ h ∈ E t, ∀ b, h ⬝ᵥ b = 0 → b ∈ U := by
    by_cases ne : (E t).Nonempty
    · obtain ⟨g,hg⟩ := ne
      refine ⟨coordinateHyperplane g,?_,fun h hh b hb => unique _ _ hh g hg b hb⟩
      intro e
      have z := hyper_dim _ hg.1
      rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at z
      contradiction
    exact ⟨⊥,bot_ne_top,fun h hh => False.elim (ne ⟨h,hh⟩)⟩
  choose U proper inU using choices
  obtain ⟨b,out⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  refine ⟨b,?_⟩
  intro h hn hb w wn d eq u un z
  by_cases dead : P.π (C.merge w) = 0
  · exact out none (inU none h ⟨hn,w,dead,wn,d,eq⟩ b hb)
  have mn : words a η u ≠ 0 := fun h => un (words_injective a η prep.hη
    (h.trans (map_zero _).symm))
  have hm := words_mem a η u
  have e : words a η u * P.π (C.merge w) = (w.2 ⬝ᵥ u) • P.π L.q := by
    rw [← P.comm _ hm,L.value z,map_smul]
  obtain ⟨t,ht,hs⟩ := all _ hm mn _ ⟨_,inside ⟨w,rfl⟩,rfl⟩ _ e
  exact out (some ⟨t,ht⟩) (inU (some ⟨t,ht⟩) h ⟨hn,w,⟨dead,hs⟩,wn,d,eq⟩ b hb)

include P inside prep in
theorem not_nine [IsAlgClosed K] (four : finrank K D = 4) :
    finrank K L.T.range ≤ 8 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra! high
  have small : finrank K L.residual ≤ 3 := by
    have b := L.dim prep.hη four
    omega
  obtain ⟨b,avoid⟩ := L.avoid_plane P inside prep
  let F := coordinateHyperplane η
  let U := (dotProductBilin K K b).domRestrict F
  have du : 2 ≤ finrank K U.ker := by
    have dim := U.finrank_range_add_finrank_ker
    have le := U.range.finrank_le
    rw [show finrank K F = 3 from Nat.add_right_cancel (hyper_dim _ prep.hη)] at dim
    rw [finrank_self] at le
    omega
  obtain ⟨h,hU,hn,d,hd,dn,u,un,z⟩ := Cofactor.plane _ du L.pencil four small
  have mem : simpleTable D h.val d ∈ L.T.range :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hd))
  obtain ⟨w,hw⟩ := mem
  have live : L.T w ≠ 0 := by
    intro e
    obtain ⟨i,j,c,cn,vis⟩ := visible dn h.val
    rw [← hw,e,map_zero] at vis
    exact hn (Subtype.ext ((smul_eq_zero.mp vis.symm).resolve_left cn))
  have hb : h.val ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans hU
  apply avoid _ (fun e => hn (Subtype.ext e)) hb w live d hw u un
  rw [hw]
  change vecMulVec (d.val u) h.val = 0
  rw [z,zero_vecMulVec]

end Representation
end
end Length39.Section
#print axioms Length39.Section.Representation.not_nine
