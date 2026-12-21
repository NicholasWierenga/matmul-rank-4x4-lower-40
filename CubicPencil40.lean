module

public import FiveBlocked40

@[expose] public section

/-! The blocked-plane obstruction of FiveBlocked40 at kernel
dimension two in a three-dimensional code. The proof specializes
the same rank-one pencil and cost inequalities. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes Length39.FiveFour
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {T : Set (V K)} {x y z : V K}
variable {H : Submodule K (V K)} {B : Submodule K (I → K)}

theorem pencil_two [IsAlgClosed K] (prep : Prepared a η) (dH : finrank K H = 3)
    (eq : span3 x y z = H) (sub : B ≤ B0 a η) (size : finrank K B ≤ 3)
    {t : K} (tn : t ≠ 0)
    (dy : 2 ≤ finrank K (step a η B x y).ker)
    (dz : 2 ≤ finrank K (step a η B x z).ker)
    (dw : 2 ≤ finrank K (step a η B x (y + t • z)).ker) : False := by
  let Y := step a η B x y
  let Z := step a η B x z
  let W := step a η B x (y + t • z)
  have rz : finrank K Z.range ≤ 1 := by
    have e := Z.finrank_range_add_finrank_ker
    change 2 ≤ finrank K Z.ker at dz
    omega
  have rw' : finrank K W.range ≤ 1 := by
    have e := W.finrank_range_add_finrank_ker
    change 2 ≤ finrank K W.ker at dw
    omega
  have all (w : B) : W w = Y w + t • Z w := step_add _ _ _ _ _ _ _ _
  change 2 ≤ finrank K Y.ker at dy
  by_cases inc : Y.ker ≤ Z.ker
  · have d := cost prep dH eq sub Y.ker (by omega) ⊥
      (fun w hw => LinearMap.mem_ker.mp hw) (fun w hw => LinearMap.mem_ker.mp (inc hw))
    rw [finrank_bot] at d
    omega
  obtain ⟨w,hw,wn⟩ := Set.not_subset.mp inc
  have nz : Z w ≠ 0 := wn
  have mem : Z w ∈ W.range := by
    apply (Submodule.smul_mem_iff _ tn).mp
    exact ⟨w,by rw [all,LinearMap.mem_ker.mp hw,zero_add]⟩
  have inW : Z.range ≤ W.range :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show Z w ∈ Z.range from ⟨w,rfl⟩))
      (rz.trans_eq (finrank_span_singleton nz).symm)).ge.trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
  have inY (v : B) : Y v ∈ W.range := by
    have e := W.range.sub_mem (show W v ∈ W.range from ⟨v,rfl⟩)
      (W.range.smul_mem t (inW (show Z v ∈ Z.range from ⟨v,rfl⟩)))
    rwa [all,add_sub_cancel_right] at e
  have pos := dy.trans Y.ker.finrank_le
  have d := cost prep dH eq sub ⊤ (by rw [finrank_top];omega) W.range
    (fun v _ => inY v) (fun v _ => inW ⟨v,rfl⟩)
  rw [finrank_top] at d
  omega

theorem incidence_two [IsAlgClosed K] (prep : Prepared a η)
    (dH : finrank K H = 3) (sub : B ≤ B0 a η) (size : finrank K B ≤ 3)
    (op : OpenLine K T) (ne : T.Nonempty)
    (prop : ∀ f ∈ T, ¬H ≤ coordinateHyperplane f)
    (all : ∀ f ∈ T, ∀ x ∈ H, ∀ y ∈ H, x ≠ 0 → y ∉ Submodule.span K {x} →
      f ⬝ᵥ x = 0 → f ⬝ᵥ y = 0 → 2 ≤ finrank K (step a η B x y).ker) : False := by
  obtain ⟨f,hf⟩ := ne
  obtain ⟨p,hp,pn⟩ := Set.not_subset.mp (prop f hf)
  have fp : f ⬝ᵥ p ≠ 0 := pn
  have fn : f ≠ 0 := fun h => fp (by rw [h,zero_dotProduct])
  have d : 2 ≤ finrank K ↥(H ⊓ coordinateHyperplane f : Submodule K (V K)) := by
    have lo := Submodule.finrank_sup_add_finrank_inf_eq H (coordinateHyperplane f)
    have hi := (H ⊔ coordinateHyperplane f).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at hi
    exact (show ∀ a b c d : ℕ, a+b=c+d → a≤4 → c=3 → d+1=4 → 2 ≤ b by intros;omega)
      _ _ _ _ lo hi dH (hyper_dim f fn)
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ d
  have fx : f ⬝ᵥ x = 0 := hx.2
  have fy : f ⬝ᵥ y = 0 := hy.2
  obtain ⟨l,ly,lx⟩ := unit_separate y x out
  obtain ⟨u,hu⟩ := ((op f hf l).insert 0).exists_notMem
  let g := f + u • l
  have hg : g ∈ T := by_contra fun h => hu (Or.inr h)
  have gx : g ⬝ᵥ x = 0 := by
    unfold g
    rw [add_dotProduct,smul_dotProduct,fx,lx,smul_zero,add_zero]
  have gy : g ⬝ᵥ y ≠ 0 := by
    unfold g
    rw [add_dotProduct,smul_dotProduct,fy,ly,smul_eq_mul,mul_one,zero_add]
    exact fun h => hu (Or.inl h)
  let z := p - ((g ⬝ᵥ p) / (g ⬝ᵥ y)) • y
  have hz : z ∈ H := H.sub_mem hp (H.smul_mem _ hy.1)
  have fz : f ⬝ᵥ z ≠ 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,fy,smul_zero,sub_zero]
    exact fp
  have gz : g ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ gy,sub_self]
  have no : z ∉ Submodule.span K {x} ⊔ Submodule.span K {y} := by
    have sub : (Submodule.span K {x} ⊔ Submodule.span K {y}) ≤ coordinateHyperplane f :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.2)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy.2)
    exact fun h => fz (sub h)
  have span : span3 x y z = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    rw [span3,Submodule.finrank_sup_span_singleton no,
      Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn,dH]
  obtain ⟨k,hk⟩ := ((op f hf g).insert 0).exists_notMem
  have kn : k ≠ 0 := fun e => hk (Or.inl e)
  let t := -(k * (g ⬝ᵥ y)) / (f ⬝ᵥ z)
  have tn : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero kn gy)) fz
  have zo : z ∉ Submodule.span K {x} := fun e => no (Submodule.mem_sup_left e)
  have hit : f + k • g ∈ T := by_contra fun h => hk (Or.inr h)
  refine pencil_two prep dH span sub size tn
    (all f hf x hx.1 y hy.1 xn out fx fy)
    (all g hg x hx.1 z hz xn zo gx gz)
    (all _ hit x hx.1 _ (H.add_mem hy.1 (H.smul_mem t hz)) xn ?_ ?_ ?_)
  · intro e
    have m : y + t • z ∈ coordinateHyperplane f :=
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.2) e
    change f ⬝ᵥ (y + t • z) = 0 at m
    rw [dotProduct_add,dotProduct_smul,fy,zero_add,smul_eq_mul] at m
    exact mul_ne_zero tn fz m
  · rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,add_zero]
  unfold t
  rw [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    dotProduct_smul,fy,gz,zero_add,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,
    div_mul_cancel₀ _ fz,neg_add_cancel]

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.incidence_two
