module

public import FullFive39

@[expose] public section

/-!
# Two independent rows on a common moving column

Suppose two values of a physical word have column η and independent rows.
If η can move in all directions in the tangent equations, the evaluation
space has dimension at least six whenever the full conductor has dimension
at most three.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def FreePair (x y : V K) : Prop :=
  ∀ c d : K, c • x + d • y = 0 → c = 0 ∧ d = 0

variable {x y η p : V K}

omit [Fintype I] in
theorem FreePair.width (h : FreePair x y) (L : Submodule K (V K)) (hx : x ∈ L) (hy : y ∈ L) :
    2 ≤ finrank K L := by
  have xn : x ≠ 0 := by
    intro e
    exact one_ne_zero (h 1 0 (by rw [e,smul_zero,zero_smul,add_zero])).1
  have out : y ∉ Submodule.span K {x} := by
    intro e
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
    exact one_ne_zero (h (-c) 1 (by rw [one_smul,neg_smul,hc,neg_add_cancel])).2
  have le := Submodule.finrank_mono (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))
  rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn] at le
  exact le

omit [Fintype I] in
theorem pair_cut (h : FreePair x y) (hn : η ≠ 0) (out : p ∉ Submodule.span K {η})
    (A : Submodule K (M4 K)) (dim : finrank K A ≤ 4)
    (h1 : vecMulVec η x ∈ A) (h2 : vecMulVec η y ∈ A)
    (k1 : vecMulVec p x ∈ A ⊔ (vecMulVecBilin K K η).range)
    (k2 : vecMulVec p y ∈ A ⊔ (vecMulVecBilin K K η).range)
    (r : V K) (re : r ⬝ᵥ η = 0) (rp : r ⬝ᵥ p = 0) :
    ∀ X ∈ A, r ᵥ* X = 0 := by
  obtain ⟨φ,hnφ,sub⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨l,hl⟩ := (dotProductEquiv K (Fin 4)).surjective φ
  have val (x : V K) : l ⬝ᵥ x = φ x := DFunLike.congr_fun hl x
  let q := (φ p)⁻¹ • l
  have qp : q ⬝ᵥ p = 1 := by unfold q; rw [smul_dotProduct,val,smul_eq_mul,inv_mul_cancel₀ hnφ]
  have qe : q ⬝ᵥ η = 0 := by
    have e : φ η = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
    unfold q
    rw [smul_dotProduct,val,e,smul_zero]
  let T := A ⊓ (vecMulBilin K K r).ker
  let R := (vecMulBilin K K q).domRestrict T
  have hit (u : V K) (hu : vecMulVec p u ∈ A ⊔ (vecMulVecBilin K K η).range) :
      u ∈ R.range := by
    obtain ⟨X,hX,_,⟨z,rfl⟩,eq⟩ := Submodule.mem_sup.mp hu
    have hv (b : V K) (hb : b ⬝ᵥ η = 0) : b ᵥ* X = (b ⬝ᵥ p) • u := by
      change X + vecMulVec η z = _ at eq
      have he := congrArg (fun M => b ᵥ* M) eq
      rwa [vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,hb,zero_smul,add_zero] at he
    exact ⟨⟨X,hX,(hv r re).trans (by rw [rp,zero_smul])⟩,(hv q qe).trans (by rw [qp,one_smul])⟩
  have im := h.width R.range (hit x k1) (hit y k2)
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ hn
  let P := (vecMulBilin K K v).comp (T.subtype.comp R.ker.subtype)
  have inside (u : V K) (hu : vecMulVec η u ∈ A) : u ∈ P.range :=
    ⟨⟨⟨vecMulVec η u,hu,by
      change r ᵥ* vecMulVec η u = 0
      rw [vecMul_vecMulVec,re,zero_smul]⟩, by
        change q ᵥ* vecMulVec η u = 0
        rw [vecMul_vecMulVec,qe,zero_smul]⟩, by
          change v ᵥ* vecMulVec η u = u
          rw [vecMul_vecMulVec,hv,one_smul]⟩
  have ker := (h.width P.range (inside x h1) (inside y h2)).trans
    (LinearMap.finrank_range_le P)
  have d := R.finrank_range_add_finrank_ker
  have eq : T = A := Submodule.eq_of_le_of_finrank_le inf_le_left
    (dim.trans ((Nat.add_le_add im ker).trans_eq d))
  intro X hX
  exact (show X ∈ T by rw [eq];exact hX).2

variable {a : Square K I} {f s t : V K} {z : fullZ a f}

def Movable (a : Square K I) (f η s t x y : V K) (z : fullZ a f) : Prop :=
  ∀ p : V K, ∃ z' : fullZ a f, ∃ r r' u u' : V K,
    realize a f z' s + realize a f z r = vecMulVec p x + vecMulVec η u ∧
    realize a f z' t + realize a f z r' = vecMulVec p y + vecMulVec η u'

theorem stalled_direction (mov : Movable a f η s t x y z) (nz : z ≠ 0)
    (zn : finrank K (fullZ a f) ≤ 3) (hn : η ≠ 0) :
    ∃ p : V K, p ∉ Submodule.span K {η} ∧
      vecMulVec p x ∈ (realize a f z).range ⊔ (vecMulVecBilin K K η).range ∧
      vecMulVec p y ∈ (realize a f z).range ⊔ (vecMulVecBilin K K η).range := by
  let W := (realize a f z).range ⊔ (vecMulVecBilin K K η).range
  let P := (W.mkQ.comp ((vecMulVecBilin K K).flip x)).prod
    (W.mkQ.comp ((vecMulVecBilin K K).flip y))
  let Q := (W.mkQ.comp (((block a f).flip s).domRestrict (fullZ a f))).prod
    (W.mkQ.comp (((block a f).flip t).domRestrict (fullZ a f)))
  have code (X X' : M4 K) (r u : V K)
      (eq : X + realize a f z r = X' + vecMulVec η u) : W.mkQ X = W.mkQ X' := by
    have h1 : W.mkQ (realize a f z r) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr ((show (realize a f z).range ≤ W from le_sup_left) ⟨r,rfl⟩)
    have h2 : W.mkQ (vecMulVec η u) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr ((show (vecMulVecBilin K K η).range ≤ W from le_sup_right) ⟨u,rfl⟩)
    have h := congrArg W.mkQ eq
    rwa [map_add,map_add,h1,h2,add_zero,add_zero] at h
  have sub : P.range ≤ Q.range := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨z',r,r',u,u',h1,h2⟩ := mov p
    exact ⟨z',Prod.ext (code _ _ r u h1) (code _ _ r' u' h2)⟩
  have zmem : z ∈ Q.ker := by
    apply LinearMap.mem_ker.mpr
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero W).mpr ((show (realize a f z).range ≤ W from le_sup_left) ⟨s,rfl⟩))
      ((Submodule.Quotient.mk_eq_zero W).mpr ((show (realize a f z).range ≤ W from le_sup_left) ⟨t,rfl⟩))
  have positive := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff Q.ker).mpr ⟨z,zmem,nz⟩)
  have q := Q.finrank_range_add_finrank_ker
  have p := P.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at p
  have card := Submodule.finrank_mono sub
  have outside : ¬ P.ker ≤ Submodule.span K {η} := by
    intro incl
    have hi := Submodule.finrank_mono incl
    rw [finrank_span_singleton hn] at hi
    omega
  obtain ⟨r,hr,notin⟩ := Set.not_subset.mp outside
  have h0 := LinearMap.mem_ker.mp hr
  exact ⟨r,notin,(Submodule.Quotient.mk_eq_zero W).mp (congrArg Prod.fst h0),
    (Submodule.Quotient.mk_eq_zero W).mp (congrArg Prod.snd h0)⟩


theorem double_lower (mov : Movable a f η s t x y z) (zn : finrank K (fullZ a f) ≤ 3)
    (hn : η ≠ 0) (h : FreePair x y)
    (hs : realize a f z s = vecMulVec η x) (ht : realize a f z t = vecMulVec η y) :
    6 ≤ finrank K (planeValues a f) := by
  have xn : x ≠ 0 := by
    intro e
    exact one_ne_zero (h 1 0 (by rw [e,smul_zero,zero_smul,add_zero])).1
  have nz : z ≠ 0 := by
    intro e
    have zero : realize a f z s = 0 := by
      apply a.beta_injective
      rw [beta_realize,e,Submodule.coe_zero,mul_zero,map_zero]
    exact not_or.mpr ⟨hn,xn⟩ ((outerProduct_eq_zero_iff _ _).mp (hs.symm.trans zero))
  obtain ⟨p,out,k1,k2⟩ := stalled_direction mov nz zn hn
  have pn : p ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
  have cap := LinearMap.finrank_range_le (realize a f z)
  rw [show finrank K (V K) = 4 by simp [V]] at cap
  have kill := pair_cut h hn out (realize a f z).range cap ⟨s,hs⟩ ⟨t,ht⟩ k1 k2
  let L := coordinateHyperplane p
  let T := ((normalizedRead a f s).domRestrict L).coprod ((normalizedRead a f t).domRestrict L)
  have inj : Function.Injective T := by
    intro X Y he
    apply sub_eq_zero.mp
    suffices zero : ∀ w, T w = 0 → w = 0 from zero (X-Y) (by rw [map_sub,he,sub_self])
    rintro ⟨u,v⟩ huv
    have vanish (z' : fullZ a f) : u.val ᵥ* realize a f z' s + v.val ᵥ* realize a f z' t = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val huv) z'
    have e := vanish z
    rw [hs,ht,vecMul_vecMulVec,vecMul_vecMulVec] at e
    obtain ⟨ue,ve⟩ := h _ _ e
    have ku (r : V K) : u.val ᵥ* realize a f z r = 0 :=
      kill u.val ue ((dotProduct_comm _ _).trans u.property) _ ⟨r,rfl⟩
    have kv (r : V K) : v.val ᵥ* realize a f z r = 0 :=
      kill v.val ve ((dotProduct_comm _ _).trans v.property) _ ⟨r,rfl⟩
    have all (q : V K) : u.val ⬝ᵥ q = 0 ∧ v.val ⬝ᵥ q = 0 := by
      obtain ⟨z',r,r',w,w',hs',ht'⟩ := mov q
      have U := congrArg (fun X => u.val ᵥ* X) hs'
      have V := congrArg (fun X => v.val ᵥ* X) ht'
      rw [vecMul_add,vecMul_add,ku,vecMul_vecMulVec,vecMul_vecMulVec,ue,
        zero_smul,add_zero,add_zero] at U
      rw [vecMul_add,vecMul_add,kv,vecMul_vecMulVec,vecMul_vecMulVec,ve,
        zero_smul,add_zero,add_zero] at V
      exact h _ _ (by rw [← U,← V]; exact vanish z')
    exact Prod.ext (Subtype.ext (funext fun i => by simpa using (all (Pi.single i 1)).1))
      (Subtype.ext (funext fun i => by simpa using (all (Pi.single i 1)).2))
  have low := LinearMap.finrank_le_finrank_of_injective inj
  have dp : finrank K L = 3 := Nat.add_right_cancel (hyper_dim p pn)
  simpa only [finrank_prod,dp] using low

end
end Length39.Three

#print axioms Length39.Three.double_lower
