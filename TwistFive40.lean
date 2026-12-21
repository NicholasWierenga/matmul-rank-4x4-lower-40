module

public import FamilyFive40

@[expose] public section

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! Vary the center through a fixed pair of directions. A finite
rank-drop locus forces two planes to meet along the same blocked
direction. They then supply a common blocked hyperplane. -/

open High39.Planes
variable {b x y w : V K} {P R : Submodule K (V K)} {T : Set (V K)}

section
variable {Z : Type*} [AddCommGroup Z] [Module K Z] (Q : V K →ₗ[K] V K →ₗ[K] Z)
theorem intersection_drop (fn : f ≠ 0) (inj : Function.Injective (Q x))
    (yo : y ∉ Submodule.span K {x}) (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0)
    (bn : b ≠ 0) (L : Submodule K (V K)) (db : finrank K L = 2)
    (subL : L ≤ coordinateHyperplane f) (kills : ∀ v ∈ L, v ∈ pairSpace x y → Q v b = 0) :
    ∃ c ∈ drops Q x y, y-c • x ∈ L := by
  have xn : x ≠ 0 := by
    intro e
    exact bn (inj (by rw [e,map_zero];rfl))
  let P := pairSpace x y
  have dp : finrank K P = 2 := by
    unfold P pairSpace
    rw [Submodule.finrank_sup_span_singleton yo,finrank_span_singleton xn]
  have sub : P ⊔ L ≤ coordinateHyperplane f := sup_le (pair_mem fx fy) subL
  have hi := Submodule.finrank_mono sub
  have df : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  have d := Submodule.finrank_sup_add_finrank_inf_eq P L
  have ne : P ⊓ L ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at d
    exact (show ∀ p q s t : ℕ, s+0 = p+q → s ≤ t → t=3 → p=2 → 2 ≤ q → False by omega)
      _ _ _ _ d hi df dp db.ge
  obtain ⟨v,⟨pv,lv⟩,vn⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨_,px,_,py,eq⟩ := Submodule.mem_sup.mp pv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp px
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp py
  have kill : Q v b = 0 := kills _ lv pv
  have tn : t ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at eq
    have an : a ≠ 0 := fun z => vn (by rw [← eq,z,zero_smul])
    rw [← eq,map_smul,LinearMap.smul_apply] at kill
    exact bn (inj (((smul_eq_zero.mp kill).resolve_left an).trans (map_zero _).symm))
  let c := -a / t
  have hv : t • (y-c • x) = v := by
    rw [smul_sub,smul_smul,show t*c = -a from mul_div_cancel₀ _ tn,
      neg_smul,sub_neg_eq_add,add_comm,eq]
  rw [← hv,map_smul,LinearMap.smul_apply] at kill
  have z := (smul_eq_zero.mp kill).resolve_left tn
  refine ⟨c,?_,(L.smul_mem_iff tn).mp (hv.symm ▸ lv)⟩
  rw [map_sub,map_smul] at z
  have nz := Submodule.one_le_finrank_iff.mpr
    ((Q y - c • Q x).ker.ne_bot_iff.mpr ⟨b,z,bn⟩)
  have r := (Q y - c • Q x).finrank_range_add_finrank_ker
  change finrank K (Q y - c • Q x).range < finrank K (Q x).range
  rw [LinearMap.finrank_range_of_inj inj]
  omega

end

theorem merge (U : Universal a η S P b) (V' : Universal a η S R b)
    (wp : w ∈ P) (wr : w ∈ R) (hf : f ∈ S) (live : f ⬝ᵥ w ≠ 0)
    (z : V K) (hz : z ∈ P ⊔ R) (fz : f ⬝ᵥ z = 0) :
    observe a η f z b = 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  let k := (f ⬝ᵥ x) / (f ⬝ᵥ w)
  have eq : f ⬝ᵥ (x - k • w) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show k*_ = _ from div_mul_cancel₀ _ live,sub_self]
  have e : x + y = (x-k • w) + (y+k • w) := by abel
  rw [e,dotProduct_add,eq,zero_add] at fz
  rw [e,map_add,LinearMap.add_apply,U f hf _ (P.sub_mem hx (P.smul_mem k wp)) eq,
    V' f hf _ (R.add_mem hy (R.smul_mem k wr)) fz,add_zero]

def Shared (a : Square K I) (η : V K) (T : Set (V K)) :=
  ∃ (H : Submodule K (V K)), finrank K H = 3 ∧ ∃ b : V K, b ≠ 0 ∧
    ∃ w : V K, w ≠ 0 ∧ ∀ f ∈ T, f ⬝ᵥ w ≠ 0 →
      ∀ u ∈ H, f ⬝ᵥ u = 0 → observe a η f u b = 0

variable (sub : T ⊆ S) (hf : f ∈ T) (W : WideCenter a η f)
    (inj : Function.Injective (observe a η f x))
    (yo : y ∉ Submodule.span K {x}) (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0)
    (meet : coordinateHyperplane f ⊓ coordinateHyperplane g = pairSpace x y)
    (none : ¬ Shared a η T)
include sub hf W inj yo fx fy meet none

theorem unique (c : K) :
    Set.Subsingleton {t : K | ∃ b : V K, b ≠ 0 ∧ ∃ P : Submodule K (V K),
      finrank K P = 2 ∧ P ≤ coordinateHyperplane (f + t • g) ∧
      Universal a η S P b ∧ y-c • x ∈ P} := by
  rintro t ⟨b,bn,P,dp,pt,bp,wp⟩ s ⟨d,dn,R,dr,rs,dq,wr⟩
  by_contra ne
  let w := y-c • x
  have wn : w ≠ 0 := fun h =>
    yo (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have fw : f ⬝ᵥ w = 0 := by unfold w;rw [dotProduct_sub,dotProduct_smul,fx,fy,smul_zero,sub_zero]
  have cap := W.wide w wn fw
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show b ∈ (observe a η f w).ker from bp _ (sub hf) _ wp fw))
    (by rw [finrank_span_singleton bn];exact cap)
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
    (line.ge (show d ∈ (observe a η f w).ker from dq _ (sub hf) _ wr fw))
  have kn : k ≠ 0 := fun e => dn (by rw [← hk,e,zero_smul])
  have br : Universal a η S R b := by
    intro l hl u hu lu
    have e := dq l hl u hu lu
    rw [← hk,map_smul] at e
    exact (smul_eq_zero.mp e).resolve_left kn
  have xn : x ≠ 0 := fun h => bn (inj (by rw [h,map_zero];rfl))
  have bad : ¬ P ≤ R := by
    intro inc
    have pxy : P ≤ pairSpace x y := by
      rw [← meet]
      intro z hz
      have et : (f+t • g) ⬝ᵥ z = 0 := pt hz
      have es : (f+s • g) ⬝ᵥ z = 0 := rs (inc hz)
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at et es
      have gz : g ⬝ᵥ z = 0 := (mul_eq_zero.mp (show (t-s)*(g ⬝ᵥ z) = 0 by
        linear_combination et - es)).resolve_left (sub_ne_zero.mpr ne)
      rw [gz,mul_zero,add_zero] at et
      exact ⟨et,gz⟩
    have eq := Submodule.eq_of_le_of_finrank_le pxy (by
      rw [pairSpace,Submodule.finrank_sup_span_singleton yo,finrank_span_singleton xn,dp])
    have xp : x ∈ P := eq.ge (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
    exact bn (inj ((bp f (sub hf) _ xp fx).trans (map_zero _).symm))
  have inter := Submodule.one_le_finrank_iff.mpr ((P ⊓ R).ne_bot_iff.mpr ⟨w,⟨wp,wr⟩,wn⟩)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P R
  have low := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (show R ≤ P ⊔ R from le_sup_right) (fun h => bad (le_sup_left.trans h)))
  apply none
  refine ⟨P ⊔ R,by omega,b,bn,w,wn,?_⟩
  exact fun l hl => merge bp br wp wr (sub hl)

omit sub hf W inj yo fx fy meet none in
theorem shared [IsAlgClosed K] (A : Panel a η S) (op : OpenLine K T)
    (ne : T.Nonempty) (sub : T ⊆ S) (all : ∀ f ∈ T, WideCenter a η f) :
    Shared a η T := by
  obtain ⟨f,hf⟩ := ne
  have W := all _ hf
  obtain ⟨b,bn,P,dp,pf,kill⟩ := A.plane (sub hf) W
  have fn := (A.data.win.center _ (sub hf)).1
  let Q := observe a η f
  have low : P ≤ inside Q f b := fun x hx => ⟨pf hx,kill _ (sub hf) _ hx (pf hx)⟩
  obtain ⟨x,fx,inj⟩ := chart_inj Q W.wide bn (dp.ge.trans (Submodule.finrank_mono low)) (W.free fn bn)
  have xn : x ≠ 0 := fun h => bn (inj (by rw [h,map_zero];rfl))
  obtain ⟨y,g,yo,fy,_,gx,gy,meet⟩ := choose_pair fn xn fx
  have fd : (drops Q x y).Finite := finite_drop (Q x) (Q y)
  let _ : Finite (drops Q x y) := fd.to_subtype
  by_contra none
  have exc := Set.finite_iUnion (fun c : drops Q x y =>
    (unique sub hf W inj yo fx fy meet none c.val).finite)
  obtain ⟨t,ht⟩ := ((op f hf g).union exc).exists_notMem
  have good : f+t • g ∈ T := by_contra (fun h => ht (Or.inl h))
  obtain ⟨d,dn,R,dr,rr,drb⟩ := A.plane (sub good) (all _ good)
  obtain ⟨c,hc,eq⟩ := intersection_drop Q (A.data.win.center _ (sub good)).1 inj yo
    (by rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,add_zero])
    (by rw [add_dotProduct,smul_dotProduct,fy,gy,smul_zero,add_zero])
    dn R dr rr (fun u hu h => drb f (sub hf) u hu (pair_mem fx fy h))
  exact ht (Or.inr (Set.mem_iUnion.mpr ⟨⟨c,hc⟩,d,dn,R,dr,rr,drb,eq⟩))

end
end Length39.FiveVar
#print axioms Length39.FiveVar.shared
