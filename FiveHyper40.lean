module

public import FreeLow40

@[expose] public section

/-! Every wide center has a blocked plane. Varying the center
forces a fixed blocked hyperplane in the full argument space. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable [IsAlgClosed K]

theorem fixed_block (A : Data a η S 5) (rect : RectBound K 3 33)
    (low : finrank K (dualTest a η).range ≤ 25)
    (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S)
    (wide : ∀ f ∈ T, RegularAt a η f) :
    ∃ b : V K, b ≠ 0 ∧ 3 ≤ finrank K (lineOf (response a η) b) := by
  obtain ⟨f,hf⟩ := ne
  by_contra! bad
  refine no_pencil (K:=K) (Y:=FullOutput a η) (response a η) op hf
    (fun g hg => (A.win.center _ (sub hg)).1) (wide _ hf) ?_
    (fun b bn => Nat.le_of_lt_succ (bad b bn))
  intro g hg
  by_contra free
  obtain ⟨gn,c,J,R,_,rd,_⟩ := A.win.center g (sub hg)
  have sz := ((projected_dimension _ _ _ _ _ _ rd gn).trans (A.win.dim _ (sub hg))).le
  have high := DualGrowth.dual_twenty_six rd A.size
    (no_first_on_free c gn rd A.size rect (by omega) (wide g hg) free)
  rw [same_dual] at high
  omega

theorem proper_block (fn : f ≠ 0) (wide : RegularAt a η f)
    (hi : finrank K (planeValues a η) = 4) (bn : b ≠ 0) :
    ¬ coordinateHyperplane f ≤ lineOf (response a η) b := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  intro sub
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  have gn : g ≠ 0 := by intro h;rw [h,zero_dotProduct] at hg;exact zero_ne_one hg
  let X := coordinateHyperplane g
  let H := coordinateHyperplane f
  have dx : finrank K X = 3 := Nat.add_right_cancel (hyper_dim _ gn)
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  let Q := normalizedRead a η
  let M : H →ₗ[K] X →ₗ[K] planeValues a η :=
    { toFun := fun v => (Q v.val).domRestrict X
      map_add' := by intro u v;rw [Submodule.coe_add,map_add];rfl
      map_smul' := by intro c v;rw [Submodule.coe_smul,map_smul];rfl }
  obtain ⟨v,vn,x,xn,h⟩ := rank_drop (K:=K) (A:=H) (X:=X) (Y:=planeValues a η) dh dx hi.le M
  have cap := wide v.val (fun e => vn (Subtype.ext e)) v.property
  rw [← normal_kernel] at cap
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show b ∈ (Q v.val).ker from Subtype.ext (show response a η v.val b = 0 from sub v.property)))
    (by rw [finrank_span_singleton bn];exact cap)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge (show x.val ∈ (Q v.val).ker from h))
  have e : g ⬝ᵥ x.val = 0 := x.property
  rw [← hc,dotProduct_smul,hg,smul_eq_mul,mul_one] at e
  exact xn (Subtype.ext (hc.symm.trans (by rw [e,zero_smul];rfl)))

theorem block_dim (fn : f ≠ 0) (wide : RegularAt a η f)
    (hi : finrank K (planeValues a η) = 4) (bn : b ≠ 0)
    (big : 3 ≤ finrank K (lineOf (response a η) b)) :
    finrank K (lineOf (response a η) b) = 3 ∧ finrank K (inside (response a η) f b) = 2 := by
  have prop := proper_block fn wide hi bn
  have sm := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
    (show lineOf (response a η) b ≠ ⊤ from fun e => prop (by rw [e];exact le_top)))
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
    (show inside (response a η) f b ≤ coordinateHyperplane f from inf_le_left)
    (fun h => prop (h.trans inf_le_right)))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane f)
    (lineOf (response a η) b)
  have le := (coordinateHyperplane f ⊔ lineOf (response a η) b).finrank_le
  rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at sm
  rw [show finrank K (V K) = 4 by simp [V]] at le
  have dh : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  unfold inside at lt ⊢
  exact (show ∀ a b c d : ℕ, 3 ≤ b → b < 4 → c < a → d + c = a + b → d ≤ 4 →
    a = 3 → b = 3 ∧ c = 2 by intros;omega) _ _ _ _ big sm lt eq le dh


end
end Length39.FiveFour

#print axioms Length39.FiveFour.block_dim
