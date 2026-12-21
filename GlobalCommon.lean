module

public import FourBound
public import RankDrop

@[expose] public section

/-! A common blocked line for all full responses is impossible
in the presence of one chart with kernel dimensions at most one. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev RegularAt (a : Square K I) (η f : V K) : Prop :=
  ∀ v : V K, v ≠ 0 → f ⬝ᵥ v = 0 → finrank K (response a η v).ker ≤ 1

theorem no_entire [IsAlgClosed K] (prep : Prepared a η) (hr : Fintype.card I = 38)
    (fn : f ≠ 0) (wide : RegularAt a η f) (b : V K) (bn : b ≠ 0) (kill : Entire a η b) :
    False := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  have gn : g ≠ 0 := by intro h;rw [h,zero_dotProduct] at hg;exact zero_ne_one hg
  let U := coordinateHyperplane f
  let X := coordinateHyperplane g
  have du : finrank K U = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  have dx : finrank K X = 3 := Nat.add_right_cancel (hyper_dim _ gn)
  let T : U →ₗ[K] X →ₗ[K] planeValues a η :=
    { toFun := fun v => (normalizedRead a η v.val).domRestrict X
      map_add' := by intro u v;rw [Submodule.coe_add,map_add];rfl
      map_smul' := by intro c v;rw [Submodule.coe_smul,map_smul];rfl }
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨r,hr',rn⟩ := U.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have d := four_bound prep hr bn kill r (wide r rn hr')
  obtain ⟨u,un,x,xn,h⟩ := rank_drop (K:=K) (A:=U) (X:=X) (Y:=planeValues a η) du dx d T
  have cap := wide u.val (fun e => un (Subtype.ext e)) u.property
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show b ∈ (response a η u.val).ker from kill _))
    (by rw [finrank_span_singleton bn];exact cap)
  have mem : x.val ∈ (response a η u.val).ker := by rw [← normal_kernel];exact h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge mem)
  have e : g ⬝ᵥ x.val = 0 := x.property
  rw [← hc,dotProduct_smul,hg,smul_eq_mul,mul_one] at e
  exact xn (Subtype.ext (hc.symm.trans (by rw [e,zero_smul];rfl)))

def KilledChart (a : Square K I) (η f b : V K) : Prop :=
  ∀ v : V K, f ⬝ᵥ v = 0 → response a η v b = 0

theorem join_killed {b c : V K} (fn : f ≠ 0) (gn : g ≠ 0) (out : g ∉ Submodule.span K {f})
    (wide : RegularAt a η f) (one : KilledChart a η f b)
    (two : KilledChart a η g c) (cn : c ≠ 0) :
    Entire a η b := by
  obtain ⟨v,vo,hv,kv⟩ := choose_axis fn fn gn
  have cap := wide v (fun e => vo (by rw [e];exact Submodule.zero_mem _)) hv
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show c ∈ (response a η v).ker from two _ kv))
    (by rw [finrank_span_singleton cn];exact cap)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line.ge (show b ∈ (response a η v).ker from one _ hv))
  intro u
  obtain ⟨x,y,hx,hy,e⟩ := split_rows out u
  rw [← e,map_add,LinearMap.add_apply,one _ hx,← ht,map_smul,two _ hy,smul_zero,zero_add]

end
end High39
#print axioms High39.no_entire
