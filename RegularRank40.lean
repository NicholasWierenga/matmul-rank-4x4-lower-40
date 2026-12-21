module

public import RegularGlue40

@[expose] public section

/-! A common kernel line and the rank bound for the glued operators. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


namespace RegularField
variable (T : RegularField a η r S)

omit [Fintype I] in
theorem move_incident (hf : Here S r f)
    (fx : f ⬝ᵥ x = 0) (out : x ∉ Submodule.span K {r}) :
    ∃ H : End K (V K), H x = f ∧ ∀ y, H y ⬝ᵥ r = 0 ∧ H y ⬝ᵥ y = 0 := by
  obtain ⟨p,np,kill⟩ := separate_row _ _ out
  have rp := kill _ (Submodule.mem_span_singleton_self _)
  let u := (x ⬝ᵥ p)⁻¹ • p
  have ux : u ⬝ᵥ x = 1 := by
    unfold u;rw [smul_dotProduct,dotProduct_comm p x,smul_eq_mul,inv_mul_cancel₀ np]
  have ur : u ⬝ᵥ r = 0 := by
    unfold u;rw [smul_dotProduct,dotProduct_comm p r,rp,smul_zero]
  refine ⟨(rowProject u).flip f,?_,?_⟩
  · change (u ⬝ᵥ x) • f - (x ⬝ᵥ f) • u = f
    rw [ux,dotProduct_comm x f,fx,one_smul,zero_smul,sub_zero]
  intro y
  change ((u ⬝ᵥ y) • f - (y ⬝ᵥ f) • u) ⬝ᵥ r = 0 ∧
    ((u ⬝ᵥ y) • f - (y ⬝ᵥ f) • u) ⬝ᵥ y = 0
  rw [sub_dotProduct,smul_dotProduct (u ⬝ᵥ y) f,smul_dotProduct (y ⬝ᵥ f) u,hf.2,ur,smul_zero,smul_zero,sub_zero,
    sub_dotProduct,smul_dotProduct (u ⬝ᵥ y) f,smul_dotProduct (y ⬝ᵥ f) u,dotProduct_comm f y,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]
  exact ⟨rfl,rfl⟩

include T in
theorem often_pair [Infinite K] (U : Set (V K)) (op : OpenLine K U) (ne : U.Nonempty) :
    ∃ v ∈ U, v ≠ 0 ∧ ∃ f, Here S r f ∧ f ⬝ᵥ v = 0 := by
  obtain ⟨f,hf⟩ := T.meet
  obtain ⟨x,out,fx,_⟩ := choose_axis T.rn (T.win.center _ hf.1).1 (T.win.center _ hf.1).1
  obtain ⟨H,hx,good⟩ := move_incident hf fx out
  have hs : H x ∈ S := hx.symm ▸ hf.1
  obtain ⟨v,hv,hs,no⟩ := meet_open _ _ op
    ((T.win.line.preimage H).inter (outside_open (Submodule.span K {r}))) ne ⟨x,hs,out⟩
  exact ⟨v,hv,fun e => no (e ▸ Submodule.zero_mem _),H v,⟨hs,(good v).1⟩,(good v).2⟩

theorem often_discrepant [Infinite K] (bad : ¬ T.Consistent) (U : Set (V K))
    (op : OpenLine K U) (ne : U.Nonempty) :
    ∃ v ∈ U, v ≠ 0 ∧ ∃ f g y, Here S r f ∧ Here S r g ∧
      f ⬝ᵥ v = 0 ∧ g ⬝ᵥ v = 0 ∧ T.op f v y ≠ T.op g v y := by
  obtain ⟨f,g,x,y,hf,hg,_,fx,gx,diff⟩ := T.witness bad
  have out : x ∉ Submodule.span K {r} := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    apply diff
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,T.unit _ hf,T.unit _ hg]
  obtain ⟨H,hx,good⟩ := move_incident hf fx out
  obtain ⟨G,gx',good'⟩ := move_incident hg gx out
  let L := fun v => T.den (G v) • T.N (H v) v y - T.den (H v) • T.N (G v) v y
  have alg : Algebraic L := by
    have comp {E : Type _} [AddCommGroup E] [Module K E] {A : V K → E}
        (a : Algebraic A) (B : End K (V K)) : Algebraic (fun v => A (B v)) := by
      intro p q l
      obtain ⟨m,hm⟩ := a (B p) (B q) l
      exact ⟨m,fun t => by dsimp only;rw [map_add,map_smul,hm]⟩
    have proj (B : End K (V K)) : Algebraic (fun v => T.N (B v) v y) :=
      ((comp T.num B).apply_map (Algebraic.linear LinearMap.id)).apply_map (Algebraic.const _)
    exact ((comp T.alg G).smul (proj H)).sub ((comp T.alg H).smul (proj G))
  have eq (v) (h : H v ∈ S) (h' : G v ∈ S) :
      L v = T.den (G v) • T.den (H v) • (T.op (H v) v y - T.op (G v) v y) := by
    unfold L
    rw [← T.agree _ h,← T.agree _ h',LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,smul_sub,smul_sub,smul_comm (T.den (H v)) (T.den (G v))]
  have hs : H x ∈ S := by rw [hx];exact hf.1
  have gs : G x ∈ S := by rw [gx'];exact hg.1
  have nz : L x ≠ 0 := by
    rw [eq x hs gs,hx,gx']
    exact smul_ne_zero (T.nz _ hg.1) (smul_ne_zero (T.nz _ hf.1) (sub_ne_zero.mpr diff))
  obtain ⟨v,hv,⟨h,g'⟩,n⟩ := meet_open _ _ op
    (((T.win.line.preimage H).inter (T.win.line.preimage G)).inter alg.outside) ne ⟨x,⟨hs,gs⟩,nz⟩
  have d : T.op (H v) v y ≠ T.op (G v) v y := fun e => n
    ((eq v h g').trans (by rw [e,sub_self,smul_zero,smul_zero]))
  exact ⟨v,hv,fun e => d (by rw [e,map_zero,map_zero,LinearMap.zero_apply]),
    H v,G v,y,⟨h,(good v).1⟩,⟨g',(good' v).1⟩,(good v).2,(good' v).2,d⟩

end RegularField

/-- Pair words obeying a specified propagation rule at every parameter. -/
def controlledPairs (a : Square K I) (η r : V K) (F : V K →ₗ[K] End K (V K)) :
    V K →ₗ[K] incoming a η r →ₗ[K] (QuotB a η × End K (V K)) where
  toFun v :=
    { toFun := fun z => (globalDefect a η z.val v,
        (block a η z.val r).vecMulLinear.comp (F v) - (block a η z.val v).vecMulLinear)
      map_add' z w := by
        apply Prod.ext
        · exact DFunLike.congr_fun (map_add (globalDefect a η) z.val w.val) v
        apply LinearMap.ext
        intro x
        change F v x ᵥ* block a η (z.val+w.val) r - x ᵥ* block a η (z.val+w.val) v =
          (F v x ᵥ* block a η z.val r - x ᵥ* block a η z.val v) +
          (F v x ᵥ* block a η w.val r - x ᵥ* block a η w.val v)
        rw [map_add,LinearMap.add_apply,LinearMap.add_apply,vecMul_add,vecMul_add,add_sub_add_comm]
      map_smul' c z := by
        apply Prod.ext
        · exact DFunLike.congr_fun (map_smul (globalDefect a η) c z.val) v
        apply LinearMap.ext
        intro x
        change F v x ᵥ* block a η (c • z.val) r - x ᵥ* block a η (c • z.val) v =
          c • (F v x ᵥ* block a η z.val r - x ᵥ* block a η z.val v)
        rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,vecMul_smul,vecMul_smul,smul_sub] }
  map_add' v w := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact map_add _ _ _
    apply LinearMap.ext
    intro x
    change F (v+w) x ᵥ* block a η z.val r - x ᵥ* block a η z.val (v+w) =
      (F v x ᵥ* block a η z.val r - x ᵥ* block a η z.val v) +
      (F w x ᵥ* block a η z.val r - x ᵥ* block a η z.val w)
    rw [map_add,LinearMap.add_apply,map_add,add_vecMul,vecMul_add,add_sub_add_comm]
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact map_smul _ _ _
    apply LinearMap.ext
    intro x
    change F (c • v) x ᵥ* block a η z.val r - x ᵥ* block a η z.val (c • v) =
      c • (F v x ᵥ* block a η z.val r - x ᵥ* block a η z.val v)
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_vecMul,vecMul_smul,smul_sub]

def PairRich (a : Square K I) (η : V K) :=
  ∀ r : V K, Live a η r → ∀ v : V K, v ≠ 0 → 4 ≤ finrank K (pairZ a η r v)

theorem rank_everywhere [Infinite K] (prep : Prepared a η) (live : Live a η r)
    (rich : PairRich a η)
    (F : V K →ₗ[K] End K (V K))
    (often : ∀ U, OpenLine K U → U.Nonempty → ∃ v ∈ U, v ≠ 0 ∧ OnPair a η r v (F v))
    (x : V K) (xn : x ≠ 0) : 2 ≤ finrank K (F x).range := by
  let T := controlledPairs a η r F
  let P := (T x).ker.map (incoming a η r).subtype
  have lower : 4 ≤ finrank K P := by
    unfold P
    rw [Submodule.finrank_map_subtype_eq]
    obtain ⟨v,hv,vn,act⟩ := often _ (kernel_open T (finrank K (T x).ker)) ⟨x,Nat.le_refl _⟩
    have le : pairZ a η r v ≤ (T v).ker.map (incoming a η r).subtype := by
      intro z hz
      obtain ⟨a1,a2⟩ := (plane_mem _ _ _ _).mp hz
      refine ⟨⟨z,a1⟩,LinearMap.mem_ker.mpr (Prod.ext
        ((Submodule.Quotient.mk_eq_zero _).mpr a2) (LinearMap.ext (fun y =>
          sub_eq_zero.mpr (act z a1 a2 y)))),rfl⟩
    have cost := Submodule.finrank_mono le
    rw [Submodule.finrank_map_subtype_eq] at cost
    exact ((rich _ live _ vn).trans cost).trans hv
  have hv (z : I → K) (hz : z ∈ P) : words a η x * z ∈ B0 a η := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst (LinearMap.mem_ker.mp hw))
  have hr (z : I → K) (hz : z ∈ P) : words a η r * z ∈ B0 a η := by
    obtain ⟨w,_,rfl⟩ := hz
    exact w.property
  have kill (z : I → K) (hz : z ∈ P) (y : V K) (hy : y ∈ (F x).ker) :
      y ᵥ* block a η z x = 0 := by
    obtain ⟨w,hw,rfl⟩ := hz
    have e : F x y ᵥ* block a η w.val r = y ᵥ* block a η w.val x :=
      sub_eq_zero.mp (DFunLike.congr_fun (congrArg Prod.snd (LinearMap.mem_ker.mp hw)) y)
    change y ᵥ* block a η w.val x = 0
    rw [← e,LinearMap.mem_ker.mp hy,zero_vecMul]
  have hi := occupied prep P xn live hv hr (F x).ker kill
  have rank := (F x).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at rank
  omega

namespace RegularField
variable (T : RegularField a η r S) [IsAlgClosed K]

theorem consistent_small (rich : PairRich a η) (same : T.Consistent)
    (hf : Here S r f) {M : Submodule K (V K)}
    (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0)
    (dim : finrank K M + 1 = finrank K (V K))
    (avoids : Avoids (T.op f x) (T.op f y) M) : False := by
  obtain ⟨P,p⟩ := T.join T.op same
  have commute (u v z : V K) : P u (P v z) = P v (P u z) := by
    apply T.bilinear_fill (fun i j => P i (P j z) = P j (P i z))
    · intro i j k h l; simp only [map_add,LinearMap.add_apply,h,l]
    · intro i j k h l; simp only [map_add,LinearMap.add_apply,h,l]
    intro g hg i j hi hj
    rw [p _ hg _ hi,p _ hg _ hj,T.commute _ hg i j hi hj]
  have wide : ∀ v, v ≠ 0 → 2 ≤ finrank K (P v).range := by
    apply rank_everywhere T.win.prep T.live rich
    intro U op ne
    obtain ⟨v,hv,vn,g,hg,gv⟩ := T.often_pair U op ne
    exact ⟨v,hv,vn,(p _ hg _ gv).symm ▸ T.pair _ hg _ gv⟩
  rw [← p _ hf _ fx,← p _ hf _ fy] at avoids
  obtain ⟨χ,k⟩ := hyper_form M dim
  exact central_small _ _ _ avoids (commute x y) χ k P (commute x) (commute y) wide

theorem lift_joint {Y : Type*} [AddCommGroup Y] [Module K Y]
    (P : V K →ₗ[K] Y) (sub : ∀ g, Here S r g → hidden a η g r ≤ P.ker) :
    ∃ Q : V K →ₗ[K] V K →ₗ[K] Y, ∀ g, Here S r g → ∀ x, g ⬝ᵥ x = 0 →
      ∀ y, Q x y = P (T.op g x y) := by
  let F := fun g => (P.compRight K).comp (T.op g)
  have same (g h) (hg : Here S r g) (hh : Here S r h) (v) (gv : g ⬝ᵥ v = 0) (hv : h ⬝ᵥ v = 0) :
      F g v = F h v := by
    apply LinearMap.ext
    intro y
    change P (T.op g v y) = P (T.op h v y)
    rw [← sub_eq_zero,← map_sub]
    exact sub g hg (T.common_difference hg hh gv hv y)
  obtain ⟨Q,hQ⟩ := T.join F same
  exact ⟨Q,fun g hg x hx y => DFunLike.congr_fun (hQ g hg x hx) y⟩

theorem rank_joint (rich : PairRich a η) (L : Submodule K (V K))
    (same : ∀ g, Here S r g → hidden a η g r = L) (bad : ¬ T.Consistent)
    {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (P : V K →ₗ[K] Y) (sur : Function.Surjective P) (ker : P.ker = L)
    (Q : V K →ₗ[K] V K →ₗ[K] Y)
    (act : ∀ g, Here S r g → ∀ x, g ⬝ᵥ x = 0 → ∀ y, Q x y = P (T.op g x y))
    (x) (xn : x ≠ 0) : 2 ≤ finrank K (Q x).range := by
  obtain ⟨σ,hσ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let F : V K →ₗ[K] End K (V K) := (σ.compRight K).comp Q
  have wide : 2 ≤ finrank K (F x).range := by
    apply rank_everywhere T.win.prep T.live rich F _ x xn
    intro U op ne
    obtain ⟨v,hv,vn,f,g,y,hf,hg,fv,gv,e⟩ := T.often_discrepant bad U op ne
    refine ⟨v,hv,vn,?_⟩
    intro z hz hw t
    let p := T.op f v y - T.op g v y
    have pn : p ≠ 0 := sub_ne_zero.mpr e
    have inL : p ∈ L := (same f hf).le (T.common_difference hf hg fv gv y)
    have eq : Submodule.span K {p} = L :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr inL)
        (by rw [finrank_span_singleton pn,← same _ hf];exact T.small _ hf.1)
    have mem : F v t - T.op f v t ∈ Submodule.span K {p} := by
      rw [eq,← ker,LinearMap.mem_ker,map_sub,← act _ hf _ fv]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hσ (Q v t))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have off : p ᵥ* block a η z r = 0 := by
      unfold p
      rw [sub_vecMul,T.pair _ hf _ fv _ hz hw,T.pair _ hg _ gv _ hz hw,sub_self]
    have van : (F v t - T.op f v t) ᵥ* block a η z r = 0 := by
      rw [← hc,smul_vecMul,off,smul_zero]
    rw [sub_vecMul,T.pair _ hf _ fv _ hz hw] at van
    exact sub_eq_zero.mp van
  have cap : finrank K (F x).range ≤ finrank K (Q x).range := by
    change finrank K (σ.comp (Q x)).range ≤ _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  exact wide.trans cap

end RegularField

end
end Length39.Three

#print axioms Length39.Three.RegularField.rank_joint

