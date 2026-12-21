module

public import CubicTarget40

@[expose] public section

/-! Choose a common family of charts where a pair of cubics is
coprime. Any three cubics can be moved into such charts without
decreasing the rank of their products. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}


theorem open_rank {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (T : V K →ₗ[K] X →ₗ[K] Y) (f : V K) :
    ∃ U : Set (V K), OpenLine K U ∧ f ∈ U ∧
      ∀ g ∈ U, finrank K (T f).range ≤ finrank K (T g).range := by
  refine ⟨_,kernel_open T (finrank K (T f).ker),by exact Nat.le_refl _,?_⟩
  intro g h
  change finrank K (T g).ker ≤ finrank K (T f).ker at h
  have a := (T g).finrank_range_add_finrank_ker
  have b := (T f).finrank_range_add_finrank_ker
  omega

def linearPair (p q : V K →ₗ[K] K[X]) (n : ℕ) : V K →ₗ[K] J K n × J K n →ₗ[K] K[X] where
  toFun f := pairMul (p f) (q f) n
  map_add' := by
    intro x y
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change p (x+y)*u.val+q (x+y)*v.val =
      p x*u.val+q x*v.val + (p y*u.val+q y*v.val)
    rw [map_add,map_add,add_mul,add_mul,add_add_add_comm]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change p (c • x)*u.val + q (c • x)*v.val = c • (p x*u.val + q x*v.val)
    rw [map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,smul_add]

def linearTriple (U : Submodule K K[X]) (p : Fin 3 → V K →ₗ[K] K[X]) :
    V K →ₗ[K] (Fin 3 → U) →ₗ[K] K[X] where
  toFun f := combine U (fun i => p i f)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    simp [combine_val,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro u
    simp [combine_val,Finset.smul_sum]

theorem frame (p : Fin 3 → V K) :
    ∃ r f : V K, (∀ i, rowProject r f (p i) = p i) ∧
      ∀ g i, rowProject r g (p i) ∈ coordinateHyperplane g := by
  let T : V K →ₗ[K] P3 K := LinearMap.pi fun i => dotProductBilin K K (p i)
  have small : finrank K (P3 K) < finrank K (V K) := by simp [P3,V]
  obtain ⟨f,hf,fn⟩ := T.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ fn
  refine ⟨r,f,?_,?_⟩
  · intro i
    have h : p i ⬝ᵥ f = 0 := congrFun (LinearMap.mem_ker.mp hf) i
    change (r ⬝ᵥ f) • p i - (f ⬝ᵥ p i) • r = p i
    rw [dotProduct_comm f,h,hr,one_smul,zero_smul,sub_zero]
  intro g i
  change g ⬝ᵥ ((r ⬝ᵥ g) • p i - (g ⬝ᵥ p i) • r) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm g r,mul_comm,sub_self]


end
end Length39.Small.Pin

namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

namespace Event
variable [IsAlgClosed K] (A : Event a η S)
include A


omit [IsAlgClosed K] in
theorem project (p : Fin 3 → K[X]) (hp : ∀ i, p i ∈ H K 3) :
    ∃ (f : V K) (w : Fin 3 → V K →ₗ[K] K[X]), (∀ i, w i f = p i) ∧
      ∀ g, ∃ v : Fin 3 → coordinateHyperplane g, ∀ i, w i g = A.chart g (v i) := by
  let u (i : Fin 3) := A.model.P.symm ⟨p i,hp i⟩
  obtain ⟨r,f,eq,inc⟩ := frame u
  let w (i : Fin 3) := A.cubics.comp ((rowProject r).flip (u i))
  refine ⟨f,w,?_,fun g => ⟨fun i => ⟨_,inc g i⟩,fun _ => rfl⟩⟩
  intro i
  change (A.model.P (rowProject r f (u i))).val = p i
  rw [eq]
  exact congrArg Subtype.val (A.model.P.apply_symm_apply _)

omit [IsAlgClosed K] in
theorem pair_open :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧
      ∀ f ∈ T, ∃ u v, Coprime (A.chart f u) (A.chart f v) := by
  let p : Fin 3 → K[X] := ![1,X^3,0]
  have hp : ∀ i, p i ∈ H K 3 := by
    intro i
    fin_cases i <;> simp [p,hom]
  obtain ⟨f,w,eq,inc⟩ := A.project p hp
  have both (n : ℕ) (hn : 3 ≤ n) :
      ∃ T : Set (V K), OpenLine K T ∧ f ∈ T ∧
        ∀ g ∈ T, (pairMul (w 0 g) (w 1 g) n).range = H K (3+n) := by
    obtain ⟨T,op,hf,good⟩ := open_rank (linearPair (w 0) (w 1) n) f
    refine ⟨T,op,hf,?_⟩
    intro g hg
    obtain ⟨v,hv⟩ := inc g
    apply Submodule.eq_of_le_of_finrank_le (pair_mem (by rw [hv];exact A.chart_mem g _)
      (by rw [hv];exact A.chart_mem g _) n)
    have h := good g hg
    change finrank K (pairMul (w 0 f) (w 1 f) n).range ≤ _ at h
    rw [eq,eq] at h
    change finrank K (pairMul (1:K[X]) (X^3) n).range ≤ _ at h
    rw [pair_large hn] at h
    exact h
  obtain ⟨T,op,hf,h4⟩ := both 4 (by decide)
  obtain ⟨U,ou,uf,h7⟩ := both 7 (by decide)
  refine ⟨T ∩ U,op.inter ou,⟨f,hf,uf⟩,?_⟩
  rintro g ⟨hg,ug⟩
  obtain ⟨v,hv⟩ := inc g
  exact ⟨v 0,v 1,A.chart_mem g _,A.chart_mem g _,
    by rw [← hv,← hv];exact h4 _ hg,
    by rw [← hv,← hv];exact h7 _ ug⟩

omit [IsAlgClosed K] in
theorem triple_open (p : Fin 3 → K[X]) (hp : ∀ i, p i ∈ H K 3) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧
      ∀ f ∈ T, finrank K (combine A.U p).range ≤ finrank K (raw A.U (A.chart f)) := by
  let _ : FiniteDimensional K A.U := Submodule.finiteDimensional_of_le
    (show A.U ≤ H K 7 from inf_le_right)
  obtain ⟨f,w,eq,inc⟩ := A.project p hp
  obtain ⟨T,op,hf,good⟩ := open_rank (linearTriple A.U w) f
  refine ⟨T,op,⟨f,hf⟩,?_⟩
  intro g hg
  obtain ⟨v,hv⟩ := inc g
  have h := good g hg
  change finrank K (combine A.U (fun i => w i f)).range ≤
    finrank K (combine A.U (fun i => w i g)).range at h
  rw [show (fun i => w i f) = p from funext eq,
    show (fun i => w i g) = (fun i => A.chart g (v i)) from funext hv] at h
  let _ := raw_fin (A.chart_mem g) (show A.U ≤ H K 7 from inf_le_right)
  exact h.trans (Submodule.finrank_mono (into_raw v))

theorem limits : Limits A.U (finrank K A.U) := by
  refine ⟨inf_le_right,rfl,A.sizes.1,A.sizes.2,A.narrow,?_⟩
  intro p hp
  obtain ⟨T,op,ne,good⟩ := A.triple_open p hp
  obtain ⟨V,o,n,cop⟩ := A.pair_open
  obtain ⟨f,hf,ht,hv⟩ := meet_open S (T ∩ V) A.base.win.line (op.inter o) A.base.win.live
    (meet_open _ _ op o ne n)
  obtain ⟨u,v,h⟩ := cop f hv
  exact (good f ht).trans (A.product_cap hf h)


end Event

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Event.limits
