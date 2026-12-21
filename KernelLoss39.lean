module

public import ProjectedFour39

@[expose] public section

/-! Lower bounds on evaluation kernels from the losses of
three restrictions through an incident row. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

omit [Fintype I] in
theorem losses (k : ℕ) (T : Set (V K)) (wide : coversThree T) (p : V K)
    (hp : ∀ f ∈ T, f ⬝ᵥ p = 0)
    (bad : ∀ f ∈ T, k ≤ finrank K (fibre (K:=K) (X:=D) (Y:=V K) D.subtype f)) :
    3*k ≤ finrank K (evalAt D p).ker := by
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
  have pos (v : V K) (hv : v ∈ T) : k ≤ finrank K (fibre (K:=K) (X:=D) (Y:=V K) Q v) :=
    bad _ hv
  have pf := pos f hf
  have pg := pos g hg
  have ph := pos h hh
  apply le_trans _ (Submodule.finrank_mono sub)
  change finrank K L + 0 = _ at low
  omega


omit [Fintype I] in
theorem loss_eq (D : Submodule K (Maps K)) (f : V K) :
    finrank K (D.map (restrict f)) +
      finrank K (fibre (K:=K) (X:=D) (Y:=V K) D.subtype f) = finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let R := (restrict f).domRestrict D
  have eq : R.ker = fibre (K:=K) (X:=D) (Y:=V K) D.subtype f := by
    ext F
    rw [LinearMap.mem_ker]
    exact ⟨fun h u hu => DFunLike.congr_fun h ⟨u,hu⟩,fun h => LinearMap.ext (fun u => h _ u.property)⟩
  rw [← eq,← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=D)
    (V₂:=coordinateHyperplane f →ₗ[K] V K) R

omit [Fintype I] in
theorem loss_budget [Infinite K] (D : Submodule K (Maps K))
    (op : OpenLine K S) (hf : f ∈ S) {p : V K} (pn : p ≠ 0) (hp : f ⬝ᵥ p = 0)
    (b : ℕ) (upper : ∀ g ∈ S, finrank K (D.map (restrict g)) ≤ b) :
    3 * (finrank K D - b) + finrank K (evalAt D p).range ≤ finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let P := coordinateHyperplane p
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,(dotProduct_comm p f).trans hp⟩
  have big := losses (D:=D) (finrank K D - b) _ (covers_slice S op P dp live) p
    (fun g hg => (dotProduct_comm g p).trans hg.2) (by
      intro g hg
      have e := loss_eq D g
      have le := upper g hg.1
      exact (show ∀ x y z : ℕ, x+y=z → x≤b → z-b≤y by omega) _ _ _ e le)
  have eq := (evalAt D p).finrank_range_add_finrank_ker
  exact (Nat.add_le_add_left big _ |>.trans_eq eq).trans_eq (by rfl) |>
    fun h => (Nat.add_comm _ _).le.trans h

end
end Length39.Section
