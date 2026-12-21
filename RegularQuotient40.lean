module

public import RegularRank40

@[expose] public section

/-! Dimension of the action on the joint kernel. Adapted from the TripleRead,
Bracket and ThirdCenter arguments for the five-dimensional case. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


structure JointQuotient (a : Square K I) (η r : V K) (S : Set (V K)) where
  root : RegularField a η r S
  bad : ¬ root.Consistent
  Q : V K →ₗ[K] V K →ₗ[K] P3 K
  act : ∀ f, Here S r f → ∀ v, f ⬝ᵥ v = 0 → ∀ x, Q r (root.op f v x) = Q v x
  rank : ∀ v, v ≠ 0 → 2 ≤ finrank K (Q v).range
  σ : P3 K →ₗ[K] V K
  lift : ∀ x, Q r (σ x) = x
  l : V K
  ln : l ≠ 0
  ker : (Q r).ker = Submodule.span K {l}

theorem RegularField.joint [IsAlgClosed K] (T : RegularField a η r S)
    (rich : PairRich a η) (bad : ¬ T.Consistent) :
    ∃ U, Nonempty (JointQuotient a η r U) := by
  obtain ⟨U,A,ne,L,dl,same⟩ := T.shrink_line bad
  let E := threeEquiv (K:=K) ((V K) ⧸ L) (by
    rw [Submodule.finrank_quotient,dl,show finrank K (V K) = 4 by simp [V]])
  let P := E.toLinearMap.comp L.mkQ
  have sur : Function.Surjective P := E.surjective.comp L.mkQ_surjective
  have ker : P.ker = L := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr E.injective),
      Submodule.ker_mkQ]
  obtain ⟨Q,hQ⟩ := A.lift_joint P (fun g h => (same _ h).le.trans ker.ge)
  obtain ⟨f,hf⟩ := A.meet
  have eq : Q r = P := LinearMap.ext fun x => by rw [hQ _ hf _ hf.2,A.unit _ hf]
  obtain ⟨σ,hσ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  obtain ⟨l,hl,ln⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dl.ge)
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hl) (dl.le.trans_eq (finrank_span_singleton ln).symm)
  exact ⟨U,⟨⟨A,ne,Q,fun g hg v hv x => by rw [eq,hQ _ hg _ hv],
    A.rank_joint rich L same ne P sur ker Q hQ,σ,fun x => by rw [eq];exact DFunLike.congr_fun hσ x,
    l,ln,eq ▸ ker.trans line.symm⟩⟩⟩

namespace JointQuotient
variable (T : JointQuotient a η r S)

def d : V K →ₗ[K] P3 K := T.Q.flip T.l
def E : V K →ₗ[K] End K (P3 K) where
  toFun x := (T.Q x).comp T.σ
  map_add' := by intro x y;rw [map_add,LinearMap.add_comp]
  map_smul' := by intro c x;rw [map_smul,LinearMap.smul_comp];rfl

theorem unit : T.d r = 0 := by
  change T.l ∈ (T.Q r).ker
  rw [T.ker]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem adjust (x : V K) : ∃ c : K, T.σ (T.Q r x) + c • T.l = x := by
  have h : x - T.σ (T.Q r x) ∈ (T.Q r).ker := by
    rw [LinearMap.mem_ker,map_sub,T.lift,sub_self]
  rw [T.ker,Submodule.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,by rw [hc,add_sub_cancel]⟩

end JointQuotient
namespace JointQuotient
variable (T : JointQuotient a η r S)

theorem coefficient (e : Here S r f)
    (v : V K) (hv : f ⬝ᵥ v = 0) (x : V K) :
    ∃ c : K, T.root.op f v x = T.σ (T.Q v x) + c • T.l := by
  obtain ⟨c,h⟩ := T.adjust (T.root.op f v x)
  rw [T.act _ e v hv] at h
  exact ⟨c,h.symm⟩

theorem local_rel [IsAlgClosed K] (e : Here S r f)
    (u v : V K) (hu : f ⬝ᵥ u = 0) (hv : f ⬝ᵥ v = 0) (x : V K) :
    T.Q u (T.root.op f v x) = T.Q v (T.root.op f u x) := by
  rw [← T.act f e _ hu,← T.act f e _ hv,T.root.commute _ e _ _ hu hv]

theorem bracket [IsAlgClosed K] (u v x : V K) :
    T.E u (T.Q v x) - T.E v (T.Q u x) ∈ T.d.range := by
  apply T.root.bilinear_fill (fun p q => T.E p (T.Q q x) - T.E q (T.Q p x) ∈ T.d.range)
  · intro p q s h k
    simp only [map_add,LinearMap.add_apply,add_sub_add_comm]
    exact T.d.range.add_mem h k
  · intro p q s h k
    simp only [map_add,LinearMap.add_apply,add_sub_add_comm]
    exact T.d.range.add_mem h k
  intro f hf p q hp hq
  obtain ⟨b,hb⟩ := T.coefficient hf p hp x
  obtain ⟨c,hc⟩ := T.coefficient hf q hq x
  have eq := T.local_rel hf p q hp hq x
  rw [hb,hc,map_add,map_add,map_smul,map_smul] at eq
  change T.E p (T.Q q x) + c • T.d p = T.E q (T.Q p x) + b • T.d q at eq
  have eq' : T.E p (T.Q q x) - T.E q (T.Q p x) = b • T.d q - c • T.d p := by
    rw [sub_eq_iff_eq_add',← add_sub_assoc,eq_sub_iff_add_eq]
    exact eq
  exact ⟨b • q - c • p,by rw [map_sub,map_smul,map_smul,eq']⟩

theorem stable_d [IsAlgClosed K] (u : V K) (hu : u ∈ T.d.ker) :
    T.d.range ≤ T.d.range.comap (T.E u) := by
  rintro _ ⟨v,rfl⟩
  have h : T.E u (T.d v) - T.E v (T.d u) ∈ T.d.range := T.bracket u v T.l
  rw [LinearMap.mem_ker.mp hu,map_zero,sub_zero] at h
  exact h

theorem comm_mod [IsAlgClosed K] (u v : V K) (x : P3 K) :
    T.E u (T.E v x) - T.E v (T.E u x) ∈ T.d.range := T.bracket u v (T.σ x)

theorem rank_E [IsAlgClosed K] (v : V K) (hv : v ∈ T.d.ker) (vn : v ≠ 0) :
    2 ≤ finrank K (T.E v).range := by
  have sub : (T.Q v).range ≤ (T.E v).range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,h⟩ := T.adjust x
    refine ⟨T.Q r x,?_⟩
    have e := congrArg (T.Q v) h
    rw [map_add,map_smul,show T.Q v T.l = 0 from hv,smul_zero,add_zero] at e
    exact e
  exact (T.rank _ vn).trans (Submodule.finrank_mono sub)

theorem two [IsAlgClosed K] : 2 ≤ finrank K T.d.range := by
  by_contra! lt
  let B := T.E.domRestrict T.d.ker
  have dim := T.d.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  exact quotient_pencil (K:=K) (X:=P3 K) (U:=T.d.ker) B T.d.range
    (fun v => T.stable_d v.val v.property)
    (fun u v => T.comm_mod u.val v.val)
    (by omega) (by simp [P3]) (Nat.le_of_lt_succ lt)
    (fun v vn => T.rank_E v.val v.property (fun h => vn (Subtype.ext h)))

end JointQuotient
namespace JointQuotient
variable [IsAlgClosed K] (T : JointQuotient a η r S)

omit [IsAlgClosed K] in
theorem aside (big : 3 ≤ finrank K T.d.range) (fr : f ⬝ᵥ r = 0)
    (w : V K) (hw : T.d w = 0) : f ⬝ᵥ w = 0 := by
  have dim := T.d.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  have sub : Submodule.span K {r} ≤ T.d.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr T.unit
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton T.root.rn];omega)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge (LinearMap.mem_ker.mpr hw))
  rw [dotProduct_smul,fr,smul_zero]

theorem compare (big : 3 ≤ finrank K T.d.range)
    (hf : Here S r f) (hg : Here S r g) (out : g ∉ Submodule.span K {f})
    (x : V K) (fx : f ⬝ᵥ x = 0) (gx : g ⬝ᵥ x = 0) :
    T.root.op f x = T.root.op g x := by
  obtain ⟨t,tn,ht⟩ := T.root.win.line.line f hf.1 g
  let h := f+t • g
  have hx : h ⬝ᵥ x = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,zero_add]
  have hr : h ⬝ᵥ r = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,hf.2,hg.2,smul_zero,zero_add]
  have eh : Here S r h := ⟨ht,hr⟩
  have no : g ∉ Submodule.span K {h} := by
    intro mem
    have le : Submodule.span K {f} ≤ Submodule.span K {h} := by
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have a : f = h - t • g := (add_sub_cancel_right _ _).symm
      rw [a]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_singleton _))
        (Submodule.smul_mem _ t mem)
    have eq := Submodule.eq_of_le_of_finrank_le le (by
      rw [finrank_span_singleton (T.root.win.center h ht).1,
        finrank_span_singleton (T.root.win.center _ hf.1).1])
    exact out (eq.ge mem)
  obtain ⟨y,gy,orth⟩ := separate_row _ g no
  have hy := orth _ (Submodule.subset_span (Set.mem_singleton _))
  have fy : f ⬝ᵥ y ≠ 0 := fun h0 => by
    unfold h at hy
    rw [add_dotProduct,smul_dotProduct,h0,zero_add] at hy
    exact smul_ne_zero tn gy hy
  obtain ⟨v,w,fv,gw,e⟩ := split_rows out y
  have gv : g ⬝ᵥ v ≠ 0 := fun hv => gy (by rw [← e,dotProduct_add,hv,gw,zero_add])
  have fw : f ⬝ᵥ w ≠ 0 := fun hw => fy (by rw [← e,dotProduct_add,fv,hw,zero_add])
  apply LinearMap.ext
  intro p
  have dif (u v : V K) (eq : T.Q r u = T.Q r v) : ∃ c : K, u-v = c • T.l := by
    have mem : u-v ∈ (T.Q r).ker := by rw [LinearMap.mem_ker,map_sub,eq,sub_self]
    rw [T.ker] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨c,hc.symm⟩
  obtain ⟨b,hb⟩ := dif (T.root.op h x p) (T.root.op f x p)
    (by rw [T.act _ eh _ hx,T.act _ hf _ fx])
  obtain ⟨c,hc⟩ := dif (T.root.op h x p) (T.root.op g x p)
    (by rw [T.act _ eh _ hx,T.act _ hg _ gx])
  obtain ⟨d,hd⟩ := dif (T.root.op h y p) (T.root.op f v p + T.root.op g w p)
    (by rw [map_add,T.act _ eh _ hy,T.act _ hf _ fv,T.act _ hg _ gw,
      ← e,map_add,LinearMap.add_apply])
  have zero : T.d (b • v + c • w - d • x) = 0 := by
    rw [map_sub,map_add,map_smul,map_smul,map_smul]
    change b • T.Q v T.l + c • T.Q w T.l - d • T.Q x T.l = 0
    rw [← map_smul,← map_smul,← map_smul,← hb,← hc,← hd,map_sub,map_sub,map_sub,map_add,
      T.local_rel hf _ _ fv fx,T.local_rel hg _ _ gw gx,
      T.local_rel eh _ _ hx hy,← e,map_add,LinearMap.add_apply]
    abel
  have hz := T.aside big hg.2 _ zero
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    gw,gx,smul_zero,smul_zero,add_zero,sub_zero] at hz
  have hz' := T.aside big hf.2 _ zero
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    fv,fx,smul_zero,smul_zero,zero_add,sub_zero] at hz'
  rw [(smul_eq_zero.mp hz).resolve_right gv,zero_smul] at hb
  rw [(smul_eq_zero.mp hz').resolve_right fw,zero_smul] at hc
  exact (sub_eq_zero.mp hb).symm.trans (sub_eq_zero.mp hc)


theorem plane_dimension : finrank K T.d.range = 2 := by
  apply le_antisymm _ T.two
  by_contra! big
  obtain ⟨f,g,x,y,hf,hg,out,fx,gx,e⟩ := T.root.witness T.bad
  exact e (DFunLike.congr_fun (T.compare big hf hg out x fx gx) y)

end JointQuotient

end
end Length39.Three

#print axioms Length39.Three.JointQuotient.plane_dimension

