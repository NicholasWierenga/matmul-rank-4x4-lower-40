module

public import Occupied

@[expose] public section

/-! Restriction to a generic hyperplane preserves any fixed
space of at most four maps containing all full-conductor columns. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

omit [Fintype I] in
theorem three_ker (T : Set (V K)) (wide : coversThree T) (p : V K)
    (hp : ∀ f ∈ T, f ⬝ᵥ p = 0)
    (bad : ∀ f ∈ T, fibre (K:=K) (X:=D) (Y:=V K) D.subtype f ≠ ⊥) :
    3 ≤ finrank K (evalAt D p).ker := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let Q := D.subtype
  obtain ⟨f,hf,g,hg,out,h,hh,nextP⟩ := triple T wide
  have bot : Q.ker = ⊥ := LinearMap.ker_eq_bot.mpr D.subtype_injective
  have inc (v : V K) (hv : v ∈ T) : fibre (K:=K) (X:=D) (Y:=V K) Q v ≤ (evalAt D p).ker :=
    fun _ hx => hx p (hp v hv)
  have fg := fibre_inf (K:=K) (X:=D) (Y:=V K) Q g _ out (fibre (K:=K) (X:=D) (Y:=V K) Q f) (defect_core (K:=K) (X:=D) (Y:=V K) Q _) (by
    intro w hw x hx
    exact hx _ (hw _ (Submodule.subset_span (Set.mem_singleton _))))
  let L := fibre (K:=K) (X:=D) (Y:=V K) Q g ⊔ fibre (K:=K) (X:=D) (Y:=V K) Q f
  have hi := fibre_inf (K:=K) (X:=D) (Y:=V K) Q h _ nextP L (by rw [bot];exact bot_le) (by
    intro w hw
    exact pair_in (K:=K) (X:=D) (Y:=V K) Q g f w (hw _ (Submodule.subset_span (by simp)))
      (hw _ (Submodule.subset_span (by simp))))
  have low := Submodule.finrank_sup_add_finrank_inf_eq (fibre (K:=K) (X:=D) (Y:=V K) Q g) (fibre (K:=K) (X:=D) (Y:=V K) Q f)
  rw [fg,bot,finrank_bot] at low
  have both := Submodule.finrank_sup_add_finrank_inf_eq (fibre (K:=K) (X:=D) (Y:=V K) Q h) L
  rw [hi,bot,finrank_bot] at both
  have sub : fibre (K:=K) (X:=D) (Y:=V K) Q h ⊔ L ≤ (evalAt D p).ker := sup_le (inc h hh) (sup_le (inc g hg) (inc f hf))
  have pos (v : V K) (hv : v ∈ T) : 1 ≤ finrank K (fibre (K:=K) (X:=D) (Y:=V K) Q v) :=
    Submodule.one_le_finrank_iff.mpr (bad _ hv)
  have pf := pos f hf
  have pg := pos g hg
  have ph := pos h hh
  apply le_trans _ (Submodule.finrank_mono sub)
  change finrank K L + 0 = _ at low
  omega

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem free_center (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 4) :
    ∃ f ∈ S, fibre (K:=K) (X:=D) (Y:=V K) D.subtype f = ⊥ := by
  by_contra! bad
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf⟩ := A.window.live
  have fn := (A.window.center _ hf).1
  have dh : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  obtain ⟨p,hp,pn⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by rw [dh];decide))
  let P := coordinateHyperplane p
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,(dotProduct_comm p f).trans hp⟩
  have big := three_ker (D:=D) _ (covers_slice S A.window.line P dp live) p
    (fun g hg => (dotProduct_comm g p).trans hg.2) (fun g hg => bad _ hg.1)
  have le : (evalAt (fullMaps a η) p).range ≤ (evalAt D p).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  have high := (two_at A pn).trans (Submodule.finrank_mono le)
  have eq := (evalAt D p).finrank_range_add_finrank_ker
  exact (show ∀ x y z : ℕ, 2 ≤ x → 3 ≤ y → x+y = z → z ≤ 4 → False by omega)
    _ _ _ high big eq small

end Setting
end
end High39.Last
