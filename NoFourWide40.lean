module

public import PlaneSurplus40
public import QuotientPencil40

@[expose] public section

/-! Evaluation at a generic argument has a one-dimensional kernel.
Its generator has rank one on enough incident hyperplanes to have
rank one globally. Three such generators force a quotient pencil. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


open Panel

theorem rank_stable {Y : Type*} [AddCommGroup Y] [Module K Y]
    (F : (Fin 4 → K) →ₗ[K] Y) :
    ∃ L : Submodule K (V K), finrank K L ≤ 2 ∧ ∀ g : V K, g ∉ L →
      finrank K ((coordinateHyperplane g).map F) ≤ 1 →
      finrank K F.range ≤ finrank K ((coordinateHyperplane g).map F) := by
  let L := if 2 ≤ finrank K F.ker then coordinateOrthogonal F.ker else ⊥
  have low : finrank K L ≤ 2 := by
    by_cases h : 2 ≤ finrank K F.ker
    · rw [show L = coordinateOrthogonal F.ker by simp [L,h],finrank_coordinateOrthogonal,Fintype.card_fin];omega
    · rw [show L = ⊥ by simp [L,h],finrank_bot];omega
  refine ⟨L,low,?_⟩
  intro g out one
  have gn : g ≠ 0 := fun e => out (e.symm ▸ L.zero_mem)
  have d := hyper_dim g gn
  have r := count_kernel F (coordinateHyperplane g)
  have k := F.finrank_range_add_finrank_ker
  rw [show finrank K (Fin 4 → K) = 4 by simp] at k
  have le : coordinateHyperplane g ⊓ F.ker ≤ F.ker := inf_le_right
  have ht := Submodule.finrank_mono le
  have strict : coordinateHyperplane g ⊓ F.ker < F.ker := by
    apply lt_of_le_not_ge le
    intro back
    apply out
    rw [show L = coordinateOrthogonal F.ker from by simp [L,show 2 ≤ finrank K F.ker by omega]]
    exact fun x hx => (dotProduct_comm x g).trans (show g ⬝ᵥ x = 0 from (back hx).1)
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  omega

theorem select_center [Infinite K] {T : Set (V K)} (op : OpenLine K T)
    (hf : f ∈ T) (rn : r ≠ 0) (fr : f ⬝ᵥ r = 0)
    (L M : Submodule K (V K)) (dl : finrank K L ≤ 2) (dm : finrank K M ≤ 2) :
    ∃ g ∈ T, g ⬝ᵥ r = 0 ∧ g ∉ L ∧ g ∉ M := by
  let H := coordinateHyperplane r
  let W : Bool → Submodule K (V K) := fun i => if i then L else M
  let N := fun i => (W i).comap H.subtype
  have proper (i) : N i ≠ ⊤ := by
    intro e
    have sub : H ≤ W i := by
      intro x hx
      exact (show (⟨x,hx⟩ : H) ∈ N i by rw [e]; trivial)
    have bound : finrank K (W i) ≤ 2 := by cases i <;> assumption
    have hi := (Submodule.finrank_mono sub).trans bound
    have h : finrank K H + 1 = 4 := hyper_dim _ rn
    omega
  have m : f ∈ H := (dotProduct_comm _ _).trans fr
  obtain ⟨g,hg,avoid⟩ := (op.preimage H.subtype).avoid ⟨⟨f,m⟩,hf⟩ N proper
  exact ⟨g,hg,(dotProduct_comm _ _).trans g.property,avoid true,avoid false⟩

end
end Length39.WideFour

#print axioms Length39.WideFour.select_center

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


open Panel
variable {F : Maps K} {x y : V K}

theorem translate (hf : F ∈ fullMaps a η)
    (eq : response a η r x = response a η s y) :
    x ⬝ᵥ F r = y ⬝ᵥ F s := by
  induction hf using Submodule.span_induction with
  | mem D h =>
    obtain ⟨z,hz,b,rfl⟩ := h
    change x ⬝ᵥ (realize a η ⟨z,hz⟩ r *ᵥ b) = y ⬝ᵥ (realize a η ⟨z,hz⟩ s *ᵥ b)
    rw [dotProduct_mulVec,dotProduct_mulVec]
    exact congrArg (fun u => u ⬝ᵥ b) (DFunLike.congr_fun eq ⟨z,hz⟩)
  | zero => simp
  | add D E _ _ h k => rw [LinearMap.add_apply,LinearMap.add_apply,dotProduct_add,dotProduct_add,h,k]
  | smul t D _ h => rw [LinearMap.smul_apply,LinearMap.smul_apply,dotProduct_smul,dotProduct_smul,h]

theorem low_on_chart [IsAlgClosed K] {J : Chart K} {R : Test K} {c : I → Kˣ}
    (P : Panel a η S f c J R)
    (free : ∀ x, (∀ u, viewAt a η J u x = 0) → x = 0)
    (fr : f ⬝ᵥ r = 0) (peak : finrank K (response a η r).ker ≤ 1)
    (hf : F ∈ fullMaps a η) (z : F r = 0) :
    finrank K ((coordinateHyperplane f).map F) ≤ 1 := by
  obtain ⟨u,rfl⟩ := P.image.ge (show r ∈ coordinateHyperplane f from fr)
  have high := P.surplus free (u:=u) peak
  have sub : adm (viewAt a η J) u ≤ coordinateOrthogonal ((coordinateHyperplane f).map F) := by
    rintro x hx _ ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := P.image.ge hw
    obtain ⟨y,hy⟩ := (adm_iff _ _ _).mp hx v
    have e := translate (a:=a) (η:=η) (r:=J.vecMulLinear u) (s:=J.vecMulLinear v)
      (x:=y) (y:=x) hf hy
    rw [z,dotProduct_zero] at e
    exact (dotProduct_comm _ _).trans e.symm
  have dim := high.trans (Submodule.finrank_mono sub)
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at dim
  exact (show ∀ n : ℕ, 3 ≤ 4 - n → n ≤ 1 by omega) _ dim

end
end Length39.WideFour

#print axioms Length39.WideFour.low_on_chart

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


open Panel
variable {F : Maps K} {x y : V K}

theorem global_low [IsAlgClosed K] (B : Box a η S) {T : Set (V K)}
    (op : OpenLine K T) (good : ∀ f ∈ T, f ∈ S ∧ PairFree a η f)
    (hf : f ∈ T) (rn : r ≠ 0) (fr : f ⬝ᵥ r = 0) (peak : finrank K (response a η r).ker ≤ 1)
    (mem : F ∈ fullMaps a η) (z : F r = 0) : finrank K F.range ≤ 1 := by
  let D := (response a η r).ker
  have nz : D ≠ ⊥ := mt LinearMap.ker_eq_bot.mp (B.singular _)
  obtain ⟨b,hb,bn⟩ := D.ne_bot_iff.mp nz
  let M := (response a η).flip b
  obtain ⟨L,dl,left⟩ := rank_stable F
  obtain ⟨N,dn,right⟩ := rank_stable M
  obtain ⟨g,hg,gr,out,avoid⟩ := select_center op hf rn fr L N dl dn
  obtain ⟨hs,pair⟩ := good g hg
  obtain ⟨_,c,J,R,_,rd,_⟩ := B.data.win.center _ hs
  have P : Panel a η S g c J R := ⟨B,hs,pair,rd⟩
  have free : ∀ x, (∀ u, viewAt a η J u x = 0) → x = 0 := by
    intro x hx
    by_contra xn
    have kill (v) (hv : v ∈ coordinateHyperplane g) : response a η v x = 0 := by
      obtain ⟨u,rfl⟩ := P.image.ge hv
      exact hx u
    have eq : Submodule.span K {x} = D := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (kill r gr))
      (by rw [finrank_span_singleton xn];exact peak)
    have sub : (coordinateHyperplane g).map M = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨v,hv,rfl⟩
      have h : Submodule.span K {x} ≤ (response a η v).ker :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (kill v hv)
      exact h (eq.ge hb)
    have upper := right g avoid (by rw [sub,finrank_bot];omega)
    rw [sub,finrank_bot] at upper
    have e := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero upper))
    exact no_fixed_row B b bn (fun w => DFunLike.congr_fun e w)
  have low := low_on_chart P free gr peak mem z
  exact (left g out low).trans low

end
end Length39.WideFour

#print axioms Length39.WideFour.global_low

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}



theorem read_kernel (a : Square K I) (η r : V K) :
    (response a η r).ker = coordinateOrthogonal (evalAt (fullMaps a η) r).range := by
  apply le_antisymm
  · rintro x hx _ ⟨F,rfl⟩
    have e := translate F.property (s:=r) (y:=0)
      ((LinearMap.mem_ker.mp hx).trans (map_zero (response a η r)).symm)
    rw [zero_dotProduct] at e
    exact (dotProduct_comm _ _).trans e
  intro x hx
  apply LinearMap.ext
  intro z
  exact blocked_matrix (fun y => hx _ ⟨⟨_,full_in z.property y⟩,rfl⟩)

theorem kernel_size (B : Box a η S) (r : V K) :
    finrank K (evalAt (fullMaps a η) r).ker = finrank K (response a η r).ker := by
  have dim : finrank K (fullMaps a η) = 4 :=
    (le_antisymm (Four.columns_to_response _ _) (Three.response_to_columns _ _)).trans B.dim
  let _ : AddCommGroup (fullMaps a η) := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=fullMaps a η) (V₂:=V K)
    (evalAt (fullMaps a η) r)
  rw [dim] at h
  rw [read_kernel,finrank_coordinateOrthogonal,Fintype.card_fin]
  exact (show ∀ r k : ℕ, r+k=4 → k=4-r by omega) _ _ h

theorem kernel_two (B : Box a η S) (rn : r ≠ 0) :
    finrank K (evalAt (fullMaps a η) r).ker ≤ 2 := by
  rw [kernel_size B]
  have high := response_two B.data.win.prep B.full.ge _ rn
  have e := (response a η r).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at e
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.kernel_two

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}



theorem avoid_line (L : Submodule K (V K)) (v w : V K) (out : v ∉ L) :
    Set.Finite {t : K | w-t • v ∈ L} := by
  apply Set.Subsingleton.finite
  intro t ht u hu
  by_contra dif
  apply out
  apply (Submodule.smul_mem_iff L (sub_ne_zero.mpr dif)).mp
  rw [sub_smul,show t • v - u • v = (w-u • v) - (w-t • v) by abel]
  exact L.sub_mem hu ht

theorem pick_peak [IsAlgClosed K] (B : Box a η S) {T : Set (V K)}
    (op : OpenLine K T) (ne : T.Nonempty) (good : ∀ f ∈ T, f ∈ S ∧ PairFree a η f)
    (L M : Submodule K (V K)) (ln : L ≠ ⊤) (mn : M ≠ ⊤) :
    ∃ f ∈ T, ∃ r : V K, r ≠ 0 ∧ f ⬝ᵥ r = 0 ∧ r ∉ L ∧ r ∉ M ∧
      finrank K (response a η r).ker ≤ 1 := by
  obtain ⟨f,hf⟩ := ne
  obtain ⟨x,_,_,peak⟩ := B.wide_at_some (good _ hf).1 (good _ hf).2
  let A := response a η
  let U := {v | finrank K (A v).ker ≤ 1}
  have ou : OpenLine K U := kernel_open A 1
  let P : Bool → Submodule K (V K) := fun i => if i then L else M
  obtain ⟨v,hv,out⟩ := ou.avoid ⟨x,peak⟩ P (by intro i; cases i <;> assumption)
  obtain ⟨h,w,_,_,_,inc⟩ := tilt f 0 0 v
  have bad := ((op f hf h).union (finite_drop (A v) (A w))).union
    ((avoid_line L v w (out true)).union (avoid_line M v w (out false)))
  obtain ⟨t,ok⟩ := bad.exists_notMem
  have nL : w-t • v ∉ L := fun e => ok (.inr (.inl e))
  have nM : w-t • v ∉ M := fun e => ok (.inr (.inr e))
  refine ⟨f+t • h,by_contra (fun e => ok (.inl (.inl e))),w-t • v,
    fun e => nL (e.symm ▸ L.zero_mem),inc t,nL,nM,?_⟩
  have high : finrank K (A v).range ≤ finrank K (A w - t • A v).range :=
    le_of_not_gt (fun e => ok (.inl (.inr e)))
  have j : A (w-t • v) = A w - t • A v := by rw [map_sub,map_smul]
  rw [← j] at high
  have d := (A v).finrank_range_add_finrank_ker
  have e := (A (w-t • v)).finrank_range_add_finrank_ker
  change finrank K (A v).ker ≤ 1 at hv
  change finrank K (A (w-t • v)).ker ≤ 1
  omega

end
end Length39.WideFour

#print axioms Length39.WideFour.pick_peak

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}



theorem singular_witness [IsAlgClosed K] (B : Box a η S) (r : V K) :
    ∃ F ∈ fullMaps a η, F ≠ 0 ∧ F r = 0 := by
  let _ : AddCommGroup (fullMaps a η) := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have pos : 1 ≤ finrank K (evalAt (fullMaps a η) r).ker := by
    rw [kernel_size B]
    exact Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp (B.singular _))
  obtain ⟨F,hF,nF⟩ := (evalAt (fullMaps a η) r).ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp pos)
  exact ⟨F.val,F.property,fun h => nF (Subtype.ext h),hF⟩

theorem one_new [IsAlgClosed K] (B : Box a η S)
    (L M : Submodule K (V K)) (ln : L ≠ ⊤) (mn : M ≠ ⊤) :
    ∃ r : V K, r ∉ L ∧ r ∉ M ∧ ∃ F ∈ fullMaps a η,
      F ≠ 0 ∧ finrank K F.range ≤ 1 ∧ F r = 0 := by
  obtain ⟨U,op,ne,pair⟩ := pair_open B.data.win.prep
  obtain ⟨f,hf,r,rn,fr,out,out',peak⟩ := pick_peak B (B.data.win.line.inter op)
    (meet_open _ _ B.data.win.line op B.data.win.live ne) (fun g h => ⟨h.1,pair g h.2⟩)
    L M ln mn
  obtain ⟨F,mem,fn,hF⟩ := singular_witness B r
  exact ⟨r,out,out',F,mem,fn,
    global_low B (B.data.win.line.inter op) (fun g h => ⟨h.1,pair g h.2⟩)
      hf rn fr peak mem hF,hF⟩

theorem triple_zero {F G H : Maps K} (df : finrank K F.range ≤ 1)
    (dg : finrank K G.range ≤ 1) (dh : finrank K H.range ≤ 1) :
    ∃ u : V K, u ≠ 0 ∧ F u = 0 ∧ G u = 0 ∧ H u = 0 := by
  let D := F.rangeRestrict.prod (G.rangeRestrict.prod H.rangeRestrict)
  have nz : D.ker ≠ ⊥ := by
    intro e
    have d := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp e)
    rw [Module.finrank_prod,Module.finrank_prod,show finrank K (V K) = 4 by simp [V]] at d
    omega
  obtain ⟨u,hu,un⟩ := D.ker.ne_bot_iff.mp nz
  have e := LinearMap.mem_ker.mp hu
  exact ⟨u,un,congrArg Subtype.val (congrArg Prod.fst e),
    congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd e)),
    congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd e))⟩

end
end Length39.WideFour

#print axioms Length39.WideFour.one_new

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}



theorem common_range (B : Box a η S) {F G H : Maps K}
    (mf : F ∈ fullMaps a η) (mg : G ∈ fullMaps a η) (mh : H ∈ fullMaps a η)
    (df : finrank K F.range ≤ 1) (dg : finrank K G.range ≤ 1)
    (dh : finrank K H.range ≤ 1)
    (hn : H ≠ 0) (fr : F r ≠ 0) (gr : G r ≠ 0) (hr : H r = 0) :
    F.range = G.range := by
  obtain ⟨u,un,fu,gu,hu⟩ := triple_zero df dg dh
  let _ : AddCommGroup (fullMaps a η) := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let N := (evalAt (fullMaps a η) u).ker
  let D := evalAt (fullMaps a η) r
  have nz : N ⊓ D.ker ≠ ⊥ := by
    apply (N ⊓ D.ker).ne_bot_iff.mpr
    exact ⟨⟨H,mh⟩,⟨hu,hr⟩,fun h => hn (congrArg Subtype.val h)⟩
  have lo : 1 ≤ finrank K (N ⊓ D.ker : Submodule K (fullMaps a η)) := Submodule.one_le_finrank_iff.mpr nz
  have hi : finrank K N ≤ 2 := kernel_two B un
  have one : finrank K (N.map D) ≤ 1 := by have d := count_kernel D N;omega
  have l (C : Maps K) (m : C ∈ fullMaps a η) (n : C r ≠ 0)
      (kill : C u = 0) (dc : finrank K C.range ≤ 1) : C.range = N.map D := by
    have e : Submodule.span K {C r} = C.range := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨r,rfl⟩)
      (by rw [finrank_span_singleton n];exact dc)
    rw [← e]
    exact Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨C,m⟩,kill,rfl⟩)
      (by rw [finrank_span_singleton n];exact one)
  exact (l F mf fr fu df).trans (l G mg gr gu dg).symm

theorem to_tensor {F : Maps K} (sn : s ≠ 0) (into : F.range ≤ Submodule.span K {s}) :
    ∃ x : V K, F = tensor x s := by
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ sn
  let φ := (dotProductBilin K K p).comp F
  obtain ⟨x,hx⟩ := (dotProductEquiv K (Fin 4)).surjective φ
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro u
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (into ⟨u,rfl⟩)
  have e : x ⬝ᵥ u = p ⬝ᵥ F u := DFunLike.congr_fun hx u
  change F u = (x ⬝ᵥ u) • s
  rw [e,← hk,dotProduct_smul,hp,smul_eq_mul,mul_one]

end
end Length39.WideFour

#print axioms Length39.WideFour.common_range

namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}



theorem Box.impossible [IsAlgClosed K] [CharZero K] (B : Box a η S) : False := by
  obtain ⟨_,_,_,F,mf,fn,df,_⟩ := one_new B ⊥ ⊥ bot_ne_top bot_ne_top
  have kf : F.ker ≠ ⊤ := mt LinearMap.ker_eq_top.mp fn
  obtain ⟨v,fv,_,G,mg,gn,dg,gv⟩ := one_new B F.ker F.ker kf kf
  have kg : G.ker ≠ ⊤ := mt LinearMap.ker_eq_top.mp gn
  obtain ⟨r,fr,gr,H,mh,hn,dh,hr⟩ := one_new B F.ker G.ker kf kg
  have fnr : F r ≠ 0 := fr
  have eq := common_range B mf mg mh df dg dh hn fnr gr hr
  have e : Submodule.span K {F r} = F.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨r,rfl⟩)
    (by rw [finrank_span_singleton fnr];exact df)
  obtain ⟨x,fx⟩ := to_tensor fnr (e.trans eq).ge
  obtain ⟨y,fy⟩ := to_tensor fnr e.ge
  have xn : x ≠ 0 := by
    intro h
    apply gn
    rw [fx,h,map_zero]
    rfl
  have out : y ∉ Submodule.span K {x} := by
    intro m
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp m
    apply fv
    change F v = 0
    rw [fy,← hk,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,← fx,gv,smul_zero]
  have dim : finrank K (pairSpace x y) = 2 := by
    rw [pairSpace,Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn]
  have sub : pairSpace x y ≤ (fullMaps a η).comap (tensor.flip (F r)) :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show tensor x (F r) ∈ fullMaps a η by
      rw [← fx];exact mg)) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show tensor y (F r) ∈ fullMaps a η by rw [← fy];exact mf))
  exact no_quotient_pencil B _ fnr _ dim (fun _ h => sub h)


end
end Length39.WideFour


namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


theorem no_four_wide [IsAlgClosed K] [CharZero K] (A : Data a η S 4) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 4) (wide : 4 ≤ finrank K (planeValues a η)) : False := by
  have cap := full_five A.win.prep A.size
  by_cases h : finrank K (planeValues a η) = 5
  · exact WideFour.no_five A rect le_rfl h
  exact WideFour.Box.impossible ⟨A,rect,full,by omega⟩

end
end Length39
#print axioms Length39.no_four_wide
