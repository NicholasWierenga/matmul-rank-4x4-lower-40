module

public import RegularQuotient40

@[expose] public section

/-! A rank-two obstruction gives a common character. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


namespace JointQuotient
variable (T : JointQuotient a η r S) [IsAlgClosed K]

theorem character :
    ∃ χ : Dual K (V K), χ r = 1 ∧
      ∀ v ∈ χ.ker, v ≠ 0 → (T.Q v).range = T.d.range := by
  have dim := T.plane_dimension
  obtain ⟨l,ker⟩ := hyper_form T.d.range (by rw [dim];simp [P3])
  have ln : l ≠ 0 := by
    intro h
    rw [← ker,h,LinearMap.ker_zero,finrank_top,show finrank K (P3 K) = 3 by simp [P3]] at dim
    contradiction
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_ne_zero ln 1
  let χ := l.comp (T.E.flip p)
  have one : χ r = 1 := by
    change l (T.Q r (T.σ p)) = 1
    rw [T.lift,hp]
  have eq (v) (hv : T.d.range ≤ T.d.range.comap (T.E v)) (x : V K) :
      l (T.Q v x) = l (T.Q r x) * χ v := by
    have mem : T.Q r x - l (T.Q r x) • p ∈ T.d.range := by
      rw [← ker,LinearMap.mem_ker,map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self]
    have h : T.E v (T.Q r x - l (T.Q r x) • p) ∈ T.d.range := hv mem
    rw [← ker,LinearMap.mem_ker,map_sub,map_smul,map_sub,map_smul,smul_eq_mul] at h
    have e := T.bracket r v x
    rw [← ker,LinearMap.mem_ker,map_sub] at e
    have read : T.E r (T.Q v x) = T.Q v x := T.lift _
    rw [read] at e
    exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp h)
  have size (v) (vn : v ≠ 0) (kill : ∀ x, l (T.Q v x) = 0) :
      (T.Q v).range = T.d.range := by
    apply Submodule.eq_of_le_of_finrank_le _ (dim.le.trans (T.rank _ vn))
    rw [← ker]
    rintro _ ⟨x,rfl⟩
    exact kill x
  have bound := T.d.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at bound
  have cap := count_kernel χ T.d.ker
  have hi := (T.d.ker.map χ).finrank_le
  rw [finrank_self] at hi
  obtain ⟨w,hw,wn⟩ := (T.d.ker ⊓ χ.ker).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  have on (x) : l (T.Q w x) = 0 := by
    rw [eq w (T.stable_d _ hw.1),LinearMap.mem_ker.mp hw.2,mul_zero]
  have onto := size w wn on
  have stable (v) : T.d.range ≤ T.d.range.comap (T.E v) := by
    intro z hz
    obtain ⟨x,rfl⟩ := onto.ge hz
    have sub : T.E w (T.Q v x) ∈ T.d.range := onto.le ⟨T.σ _,rfl⟩
    exact (T.d.range.sub_mem_iff_left sub).mp (T.bracket v w x)
  refine ⟨χ,one,?_⟩
  intro v hv vn
  apply size v vn
  intro x
  rw [eq v (stable v),LinearMap.mem_ker.mp hv,mul_zero]

end JointQuotient

section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- Choose a smallest joint invariant subspace meeting the complement
of the common image hyperplane. Its eigenvalues must both be zero. -/
theorem joint_zero [IsAlgClosed K] (A B : End K X)
    (comm : ∀ x, A (B x) = B (A x)) (L : Submodule K X) (ne : L ≠ ⊤)
    (left : A.range ≤ L) (right : B.range ≤ L) :
    ∃ x : X, x ≠ 0 ∧ A x = 0 ∧ B x = 0 := by
  classical
  let Inv := fun W : Submodule K X => ¬ W ≤ L ∧ W ≤ W.comap A ∧ W ≤ W.comap B
  have ex : ∃ n, ∃ W : Submodule K X, Inv W ∧ finrank K W = n :=
    ⟨_,⊤,⟨fun h => ne (top_unique h),fun _ _ => trivial,fun _ _ => trivial⟩,rfl⟩
  obtain ⟨W,⟨out,sa,sb⟩,dim⟩ := Nat.find_spec ex
  have notzero : W ≠ ⊥ := fun e => out (e ▸ bot_le)
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr notzero
  let A₀ : End K W := A.restrict (fun _ h => sa h)
  let B₀ : End K W := B.restrict (fun _ h => sb h)
  obtain ⟨x,c,d,xn,ha,hb⟩ := eigen_commuting A₀ B₀ (fun y => Subtype.ext (comm y.val))
  have nz : x.val ≠ 0 := fun h => xn (Subtype.ext h)
  have kill (F : End K X) (inL : F.range ≤ L)
      (ca : ∀ z, A (F z) = F (A z)) (cb : ∀ z, B (F z) = F (B z))
      (e : K) (hx : F x.val = e • x.val) : F x.val = 0 := by
    by_cases en : e = 0
    · rw [hx,en,zero_smul]
    let T := F - e • LinearMap.id
    have good : Inv (W.map T) := by
      refine ⟨?_,?_,?_⟩
      · intro sub
        apply out
        intro y hy
        have m : F y - e • y ∈ L := sub ⟨y,hy,rfl⟩
        exact (Submodule.smul_mem_iff _ en).mp
          ((L.sub_mem_iff_right (inL (show F y ∈ F.range from ⟨y,rfl⟩))).mp m)
      · rintro _ ⟨y,hy,rfl⟩
        refine ⟨A y,sa hy,?_⟩
        change F (A y) - e • A y = A (F y - e • y)
        rw [map_sub,map_smul,ca]
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨B y,sb hy,?_⟩
      change F (B y) - e • B y = B (F y - e • y)
      rw [map_sub,map_smul,cb]
    have gt := (Nat.find_min' ex ⟨_,good,rfl⟩)
    have cost := count_kernel T W
    have pos := Submodule.one_le_finrank_iff.mpr ((W ⊓ T.ker).ne_bot_iff.mpr
      ⟨x.val,⟨x.property,sub_eq_zero.mpr hx⟩,nz⟩)
    omega
  exact ⟨x.val,nz,kill A left (fun _ => rfl) (fun y => (comm y).symm)
    c (congrArg Subtype.val ha),kill B right comm (fun _ => rfl) d (congrArg Subtype.val hb)⟩

end

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [IsAlgClosed K] (A : X →ₗ[K] V K →ₗ[K] Y)
  (dx : finrank K X = 3) (dy : finrank K Y = 2)
  (onto : ∀ x, x ≠ 0 → Function.Surjective (A x))
include dx dy onto

theorem onto_free (z : V K) (all : ∀ x, A x z = 0) : z = 0 := by
  by_contra zn
  let L := Submodule.span K {z}
  obtain ⟨H,hH⟩ := L.exists_isCompl
  have d := Submodule.finrank_add_eq_of_isCompl hH
  rw [show finrank K L = 1 from finrank_span_singleton zn,show finrank K (V K) = 4 by simp [V]] at d
  let E := LinearEquiv.ofFinrankEq X H (R:=K) (by omega)
  let F := ((H.subtype.comp E.toLinearMap).lcomp K Y).comp A
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K X)
  have sur (x) (xn : x ≠ 0) : Function.Surjective (F x) := by
    intro y
    obtain ⟨v,rfl⟩ := onto x xn y
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (hH.sup_eq_top.ge
      (show v ∈ (⊤ : Submodule K (V K)) from trivial))
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨t,ht⟩ := E.surjective ⟨w,hw⟩
    refine ⟨t,?_⟩
    change A x (E t).val = _
    rw [ht,map_add,map_smul,all,smul_zero,zero_add]
  have := not_onto_small F sur
  omega

theorem independent_pair :
    ∃ v w : X, ∀ z, A v z = 0 → A w z = 0 → z = 0 := by
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K X)
  obtain ⟨v,vn⟩ := exists_ne (0 : X)
  let H := (A v).ker
  have dh : finrank K H = 2 := by
    have dim := (A v).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto _ vn),finrank_top,dy,
      show finrank K (V K) = 4 by simp [V]] at dim
    unfold H; omega
  let T := (H.subtype.lcomp K Y).comp A
  by_contra! bad
  have low (x) : finrank K (T x).range ≤ 1 := by
    obtain ⟨z,hz,hx,zn⟩ := bad v x
    have ne := (T x).ker.ne_bot_iff.mpr ⟨⟨z,hz⟩,hx,fun e => zn (congrArg Subtype.val e)⟩
    have := Submodule.one_le_finrank_iff.mpr ne
    have e := (T x).finrank_range_add_finrank_ker
    rw [dh] at e
    omega
  obtain ⟨L,dl,hit⟩ := rank_one_image T dh.ge low
    (fun z zero => Subtype.ext (onto_free A dx dy onto z.val zero))
  let R := (L.mkQ.compRight K).comp A
  have inj : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra xn
    have sub : (A x).range ≤ L := by
      rintro _ ⟨y,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun hx y)
    have hi := Submodule.finrank_mono sub
    rw [LinearMap.range_eq_top.mpr (onto _ xn),finrank_top,dy,dl] at hi
    contradiction
  have cap := finrank_le_annihilator_capacity H ⊤ R inj (fun _ => le_top)
    (fun x y hy => (Submodule.Quotient.mk_eq_zero L).mpr (hit x
      (show A x y ∈ (T x).range from ⟨⟨y,hy⟩,rfl⟩)))
  rw [finrank_top,Submodule.finrank_quotient,dy,dl,show finrank K (V K) = 4 by simp [V],
    dh,dx] at cap
  contradiction

end

omit [Fintype I] in
theorem triple_perp (x y z : V K) : ∃ f : V K, f ≠ 0 ∧ f ⬝ᵥ x = 0 ∧ f ⬝ᵥ y = 0 ∧ f ⬝ᵥ z = 0 := by
  let F := ((dotProductBilin K K).flip x).prod (((dotProductBilin K K).flip y).prod
    ((dotProductBilin K K).flip z))
  have cost : finrank K (K × K × K) < finrank K (V K) := by simp [finrank_prod,V]
  obtain ⟨f,hf,fn⟩ := F.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt cost)
  have h := LinearMap.mem_ker.mp hf
  exact ⟨f,fn,congrArg Prod.fst h,congrArg Prod.fst (congrArg Prod.snd h),
    congrArg Prod.snd (congrArg Prod.snd h)⟩

omit [Fintype I] in
theorem same_orth [Infinite K] {U : Set (V K)} (op : OpenLine K S) (ou : OpenLine K U)
    (hf : Here S r f) (hg : Here U r g) : ∃ h, Here S r h ∧ h ∈ U := by
  have inj : Function.Injective (fun c : K => 1-c) := by
    intro a b e
    exact sub_right_inj.mp e
  have exc := (op f hf.1 (g-f)).union ((ou g hg.1 (f-g)).preimage inj.injOn)
  obtain ⟨c,hc⟩ := exc.exists_notMem
  refine ⟨f+c • (g-f),⟨by_contra (fun h => hc (Or.inl h)),?_⟩,?_⟩
  · rw [add_dotProduct,smul_dotProduct,sub_dotProduct,hf.2,hg.2,sub_self,smul_zero,zero_add]
  rw [show f+c • (g-f) = g+(1-c) • (f-g) by module]
  exact by_contra (fun h => hc (Or.inr h))

omit [Fintype I] in
theorem choose_rows [Infinite K] (χ : Dual K (V K)) (one : χ r = 1)
    (Q : V K →ₗ[K] V K →ₗ[K] P3 K)
    (op : OpenLine K S) (ne : ∃ f, Here S r f)
    (hx : x ∈ χ.ker) (hy : y ∈ χ.ker)
    (free : ∀ z, Q x z = 0 → Q y z = 0 → z = 0) :
    ∃ f, Here S r f ∧ ∃ u v, f ⬝ᵥ u = 0 ∧ f ⬝ᵥ v = 0 ∧ u ∈ χ.ker ∧ v ∈ χ.ker ∧
      ∀ z, Q u z = 0 → Q v z = 0 → z = 0 := by
  obtain ⟨g,gn,gr,gx,gy⟩ := triple_perp r x y
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ gn
  let p := t - χ t • r
  have gp : p ⬝ᵥ g = 1 := by
    unfold p
    rw [sub_dotProduct,smul_dotProduct,dotProduct_comm r g,gr,smul_zero,sub_zero,ht]
  have zero : χ p = 0 := by
    unfold p
    rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
  let B : V K →ₗ[K] V K →ₗ[K] P3 K × P3 K :=
    { toFun := fun f => (Q (rowProject p f x)).prod (Q (rowProject p f y))
      map_add' := by
        intro f h
        rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add];rfl
      map_smul' := by
        intro c f
        rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul];rfl }
  have fix (v) (h : g ⬝ᵥ v = 0) : rowProject p g v = v := by
    change (p ⬝ᵥ g) • v - (g ⬝ᵥ v) • p = _
    rw [gp,h,one_smul,zero_smul,sub_zero]
  have bot : (B g).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change (Q (rowProject p g x) z,Q (rowProject p g y) z) = (0,0) at hz
    rw [fix x gx,fix y gy] at hz
    exact free z (congrArg Prod.fst hz) (congrArg Prod.snd hz)
  obtain ⟨h,hh⟩ := ne
  obtain ⟨f,hf,hb⟩ := same_orth op (kernel_open B 0) hh
    (show Here {u | finrank K (B u).ker ≤ 0} r g from ⟨by rw [Set.mem_ofPred,bot,finrank_bot],gr⟩)
  have no : (B f).ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
  have orth (v : V K) (h : v ∈ χ.ker) :
      f ⬝ᵥ rowProject p f v = 0 ∧ rowProject p f v ∈ χ.ker := by
    change f ⬝ᵥ ((p ⬝ᵥ f) • v - (f ⬝ᵥ v) • p) = 0 ∧ χ ((p ⬝ᵥ f) • v - (f ⬝ᵥ v) • p) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm p f,
      mul_comm,sub_self,map_sub,map_smul,map_smul,LinearMap.mem_ker.mp h,zero,smul_zero,smul_zero,sub_zero]
    exact ⟨rfl,rfl⟩
  exact ⟨f,hf,_,_,(orth x hx).1,(orth y hy).1,(orth x hx).2,(orth y hy).2,
    fun z hz hw => LinearMap.ker_eq_bot'.mp no z (Prod.ext hz hw)⟩

theorem JointQuotient.impossible [IsAlgClosed K] (T : JointQuotient a η r S) : False := by
  obtain ⟨χ,one,full⟩ := T.character
  let D := T.d.range
  let X := χ.ker
  have sur : Function.Surjective χ :=
    LinearMap.surjective_of_ne_zero (fun h => zero_ne_one (by rw [h] at one; exact one))
  have dx : finrank K X = 3 := by
    have d := χ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,
      show finrank K (V K) = 4 by simp [V]] at d
    unfold X;omega
  have sub (v : X) (x : V K) : T.Q v.val x ∈ D := by
    by_cases e : v.val = 0
    · rw [e,map_zero,LinearMap.zero_apply]
      exact D.zero_mem
    exact (full v v.property e).le ⟨x,rfl⟩
  let A : X →ₗ[K] V K →ₗ[K] D :=
    { toFun := fun v => (T.Q v.val).codRestrict D (sub v)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add T.Q u.val v.val) x)
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul T.Q c v.val) x) }
  have onto (v : X) (vn : v ≠ 0) : Function.Surjective (A v) := by
    intro y
    obtain ⟨x,hx⟩ := (full v v.property (fun e => vn (Subtype.ext e))).ge y.property
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨v,w,sep⟩ := independent_pair A dx T.plane_dimension onto
  obtain ⟨f,hf,u,y,fu,fy,hu,hy,hit⟩ := choose_rows χ one T.Q T.root.win.line T.root.meet
    v.property w.property (fun z a b => sep z (Subtype.ext a) (Subtype.ext b))
  let L := D.comap (T.Q r)
  have ne : L ≠ ⊤ := by
    intro e
    have eq : D = ⊤ := by
      apply top_unique
      intro x _
      have mem : T.Q r (T.σ x) ∈ D := (show T.σ x ∈ L by rw [e];trivial)
      rwa [T.lift] at mem
    have d : finrank K D = 2 := T.plane_dimension
    rw [eq,finrank_top,show finrank K (P3 K) = 3 by simp [P3]] at d
    contradiction
  have low (x) (fx : f ⬝ᵥ x = 0) (hx : x ∈ χ.ker) : (T.root.op f x).range ≤ L := by
    rintro _ ⟨z,rfl⟩
    change T.Q r (T.root.op f x z) ∈ D
    rw [T.act _ hf _ fx]
    exact sub ⟨x,hx⟩ z
  obtain ⟨z,zn,za,zb⟩ := joint_zero _ _ (T.root.commute _ hf u y fu fy) L ne
    (low u fu hu) (low y fy hy)
  exact zn (hit z (by rw [← T.act _ hf _ fu,za,map_zero]) (by rw [← T.act _ hf _ fy,zb,map_zero]))

theorem RegularCase.no_rich [IsAlgClosed K] (A : RegularCase a η S) (rich : PairRich a η) :
    False := by
  obtain ⟨r,U,T,f,hf,x,y,M,fx,fy,dim,avoid⟩ := A.build
  by_cases same : T.Consistent
  · exact T.consistent_small rich same hf fx fy dim avoid
  obtain ⟨_,⟨Q⟩⟩ := T.joint rich same
  exact Q.impossible

end
end Length39.Three

#print axioms Length39.Three.RegularCase.no_rich

