module

public import JumpValues40

@[expose] public section

/-! If there are three or more defect directions then the
output map has exactly four new axes. All the outputs of the
lift, for all multipliers, lie on a common line. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical


structure Active (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    : Prop extends Case a η S v where
  large : 3 ≤ finrank K (defects a η S v)

namespace Active
variable [Infinite K] (A : Active a η S v)
include A

theorem voice : ¬lifted a η S v ≤ quiet a η := A.toCase.speaks A.large

theorem step (P : Submodule K (V K)) (dp : finrank K P ≤ 3) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      along a η S v P < along a η S v R :=
  A.axis_step A.voice P dp

theorem axis_two (P : Submodule K (V K)) (dp : finrank K P ≤ 2) :
    finrank K (along a η S v P) ≤ 14 := by
  obtain ⟨U,du,pu⟩ := A.step P (by omega)
  obtain ⟨R,dr,ur⟩ := A.step U (by omega)
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have sub : along a η S v R ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.sixteen
  omega

theorem axis_one (P : Submodule K (V K)) (dp : finrank K P ≤ 1) :
    finrank K (along a η S v P) ≤ 13 := by
  obtain ⟨U,du,pu⟩ := A.step P (by omega)
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have hi := A.axis_two U (by omega)
  omega

theorem kernel_base : along a η S v ⊥ = B0 a η := by
  obtain ⟨P,dp,rise⟩ := A.step ⊥ (by rw [finrank_bot];decide)
  rw [finrank_bot,zero_add] at dp
  have hi := A.axis_one P dp.le
  have low := Submodule.finrank_lt_finrank_of_lt rise
  exact (Submodule.eq_of_le_of_finrank_le (along_base A.window.prep _)
    (by rw [b_dim _ _ A.window.prep.hη];omega)).symm
theorem strict (P : Submodule K (V K)) (hf : f ∈ S) (out : f ∉ P) :
    along a η S v P < along a η S v (P ⊔ Submodule.span K {f}) := by
  let R := P ⊔ Submodule.span K {f}
  have le : P ≤ R := le_sup_left
  apply lt_of_le_not_ge (fun x hx => ⟨hx.1,fun u hu => hx.2 u (fun g hg => hu _ (le hg))⟩)
  intro back
  have empty : values (globalDefect a η) v f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    have h : words a η v * z ∈ along a η S v P :=
      back ⟨lift_in hf hz,fun u hu => kill A.window.prep hz v u
        (hu f (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))⟩
    have q := off_axis A.window.prep out hz h
    have sub : words a η v * z ∈ B0 a η :=
      A.kernel_base.le ⟨h.1,fun u _ => quiet_iff.mp q u⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr sub
  have d := A.band.values_dim f hf
  rw [empty,finrank_bot] at d
  contradiction

theorem inside_axis (H : Submodule K (V K)) (hf : f ∈ S) (fh : f ∈ H)
    (k : ℕ) (le : k ≤ finrank K H) :
    ∃ P ≤ H, finrank K P = k ∧ 12 + k ≤ finrank K (along a η S v P) := by
  induction k with
  | zero => exact ⟨⊥,bot_le,finrank_bot _ _,by rw [A.kernel_base,b_dim _ _ A.window.prep.hη]⟩
  | succ k ih =>
    obtain ⟨P,sub,d,big⟩ := ih (Nat.le_of_succ_le le)
    have small : P < H := lt_of_le_not_ge sub (fun back => by
      have h := Submodule.finrank_mono back
      omega)
    obtain ⟨y,hy,out⟩ := IsConcreteLE.exists_of_lt small
    have ex : ∃ g ∈ S, g ∈ H ∧ g ∉ P := by
      by_cases fp : f ∈ P
      · obtain ⟨c,cn,hc⟩ := A.window.line.line f hf y
        exact ⟨_,hc,H.add_mem fh (H.smul_mem _ hy),fun e => out ((Submodule.smul_mem_iff P cn).mp
          ((Submodule.add_mem_iff_right P fp).mp e))⟩
      exact ⟨_,hf,fh,fp⟩
    obtain ⟨g,hg,gh,gp⟩ := ex
    have rise := Submodule.finrank_lt_finrank_of_lt (A.strict P hg gp)
    refine ⟨_,sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr gh),?_,?_⟩
    · rw [Submodule.finrank_sup_span_singleton gp,d]
    omega

theorem rank_one (hf : f ∈ S) (rn : r ≠ 0) (fr : f ⬝ᵥ r = 0) :
    finrank K ((lifted a η S v).map (answer a η r)) ≤ 1 := by
  let H := coordinateHyperplane r
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ rn)
  obtain ⟨P,sub,_,big⟩ := A.inside_axis H hf ((dotProduct_comm _ _).trans fr) 3 dh.ge
  let L := lifted a η S v
  have le : along a η S v P ≤ L ⊓ (answer a η r).ker := fun _ h =>
    ⟨h.1,h.2 r (fun g hg => (dotProduct_comm _ _).trans (sub hg))⟩
  have low := big.trans (Submodule.finrank_mono le)
  have d := count_kernel (answer a η r) L
  have hi : finrank K L ≤ 16 := A.sixteen
  change finrank K (L.map _) ≤ 1
  omega


theorem all_le_one {r : V K} (rn : r ≠ 0) (u : V K) :
    (lifted a η S v).map (answer a η u) ≤ (lifted a η S v).map (answer a η r) := by
  let P := coordinateHyperplane r
  apply Submodule.map_le_iff_le_comap.mpr
  apply A.control_out P (by exact (Nat.add_right_cancel (hyper_dim _ rn) :
    finrank K P = 3).le)
  · intro x hx
    change answer a η u x ∈ (lifted a η S v).map (answer a η r)
    rw [quiet_iff.mp (base_quiet A.window.prep hx) u]
    exact Submodule.zero_mem _
  intro f hf out z hz
  let c := (f ⬝ᵥ u)/(f ⬝ᵥ r)
  have ok : f ⬝ᵥ r ≠ 0 := fun h => out ((dotProduct_comm r f).trans h)
  have eq : f ⬝ᵥ (u-c • r) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ ok,sub_self]
  have h := kill A.window.prep hz v _ eq
  change gammaOut a (words a η (u-c • r) * (words a η v * z)) = 0 at h
  rw [map_sub,map_smul,sub_mul,smul_mul_assoc,map_sub,map_smul] at h
  refine ⟨c • (words a η v * z),Submodule.smul_mem _ _ (lift_in hf hz),?_⟩
  rw [map_smul]
  exact (sub_eq_zero.mp h).symm

theorem common_image : ∃ W : Submodule K (M4 K), finrank K W ≤ 1 ∧
    (lifted a η S v).map (gammaOut a) ≤ W ∧
    ∀ u, (lifted a η S v).map (answer a η u) ≤ W := by
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,rf,_⟩ := Transfer.center_pair f f
  obtain ⟨p,hp⟩ := unit_row A.window.prep
  have eq : answer a η p = gammaOut a := by
    apply LinearMap.ext
    intro x
    change gammaOut a (words a η p*x) = _
    rw [hp,one_mul]
  exact ⟨_,A.rank_one hf rn ((dotProduct_comm _ _).trans rf),
    by rw [← eq];exact A.all_le_one rn p, A.all_le_one rn⟩

end Active
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Active.common_image

/-! A two-direction component carries at most two dimensions.
In the saturated equality case, all such components lift full
second-factor readings. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical

def localRows (a : Square K I) (η : V K) (G : Set I) :=
  (coordinateRestriction (Rank344.M a η) G).comp
    ((words a η).codRestrict (Rank344.M a η) (words_mem a η))

theorem local_dim (a : Square K I) (η : V K) (G : Set I) :
    4 ≤ finrank K (localRows a η G).ker +
      finrank K (coordinateRestriction (Rank344.M a η) G).range := by
  let T := localRows a η G
  have sub : T.range ≤ (coordinateRestriction (Rank344.M a η) G).range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨_,words_mem _ _ u⟩,rfl⟩
  have d := T.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V],add_comm] at d
  exact d.ge.trans (Nat.add_le_add_left (Submodule.finrank_mono sub) _)

theorem complement (P : Submodule K (V K)) :
    coordinateOrthogonal (coordinateOrthogonal P) = P := by
  have sub : P ≤ coordinateOrthogonal (coordinateOrthogonal P) :=
    fun z hz w hw => (dotProduct_comm w z).trans (show z ⬝ᵥ w = 0 from hw z hz)
  apply (Submodule.eq_of_le_of_finrank_le sub ?_).symm
  rw [finrank_coordinateOrthogonal,finrank_coordinateOrthogonal,Fintype.card_fin]
  exact (show ∀ n : ℕ, 4-(4-n) ≤ n by omega) _

theorem omitted (G : Set I) {w : I → K} (hw : w ∈ coordinateSection K L G)
    (hu : r ∈ (localRows a η G).ker) : words a η r * w = 0 := by
  funext i
  rw [Pi.mul_apply,Pi.zero_apply]
  by_cases hi : i ∈ G
  · rw [show words a η r i = 0 from congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩,zero_mul]
  rw [(mem_coordinateSection.mp hw).2 i hi,mul_zero]

namespace Active
variable [Infinite K] (A : Active a η S v)
include A

theorem local_two (G : Set I)
    (d : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 2) :
    finrank K (coordinateSection K (lifted a η S v) G) ≤ 2 := by
  let E := coordinateSection K (lifted a η S v) G
  let T := (localRows a η G).ker
  have dt : 2 ≤ finrank K T := by
    have := local_dim a η G
    unfold T
    omega
  let P := coordinateOrthogonal T
  have dp : finrank K P ≤ 2 := by
    unfold P
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ n : ℕ, 2 ≤ n → 4-n ≤ 2 by omega) _ dt
  have le : E ≤ along a η S v P := by
    intro w hw
    refine ⟨(mem_coordinateSection.mp hw).1,?_⟩
    intro r hr
    change gammaOut a (words a η r * w) = 0
    rw [omitted G hw ((complement T).le hr),map_zero]
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K T by omega))
  have mn : words a η u ≠ 0 := fun e => un (words_injective _ _ A.window.prep.hη
    (e.trans (map_zero _).symm))
  have z : E ⊓ B0 a η = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    exact (A.window.prep.hnz _ (words_mem _ _ _) w hw.2 (omitted G hw.1 hu)).resolve_left mn
  have low := Submodule.finrank_sup_add_finrank_inf_eq E (B0 a η)
  rw [z,finrank_bot,b_dim _ _ A.window.prep.hη] at low
  have cap := (Submodule.finrank_mono (sup_le le (along_base A.window.prep P))).trans
    (A.axis_two P dp)
  change finrank K E ≤ 2
  omega

end Active
end
end Length39.FiveJump

/-! Retain the ordinary components only. The two-unit
connectivity budget costs at most four lost dimensions. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical

abbrev SimpleAt (a : Square K I) (η : V K) (E : Submodule K (I → K)) (i : I) :=
  High39.Last.Class a η (coordinateComponent E i)

namespace Active
variable [Infinite K] (A : Active a η S v)
include A

theorem ordinary :
    ∃ Z : Submodule K (I → K), 8 ≤ finrank K Z ∧ Z ≤ B0 a η ∧ Z ≤ sat a η S v ∧
      ∀ i, ¬SimpleAt a η (sat a η S v) i → ∀ w ∈ Z, w i = 0 := by
  let M := Rank344.M a η
  let L := lifted a η S v
  let D := inner a η S v
  let E := sat a η S v
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let d (c : C) := finrank K (coordinateRestriction M c.val).range
  let w (c : C) := d c - 1
  let G (c : C) := if d c ≤ 1 then c.val else ∅
  have inc (c : C) : G c ⊆ c.val := by unfold G;split <;> simp
  have dis : Pairwise (fun c e => Disjoint (G c) (G e)) :=
    fun c e h => (coordinateBlocks_pairwise_disjoint E h).mono (inc c) (inc e)
  let O := ⨆ c, coordinateSection K E (G c)
  let Z := O ⊓ B0 a η
  have oe : O ≤ E := iSup_le (fun _ => inf_le_left)
  have dim : finrank K O = ∑ c, finrank K (coordinateSection K E (G c)) :=
    finrank_iSup_eq_sum_of_iSupIndep _ (coordinateSections_iSupIndep E G dis)
  have close : finrank K L ≤ finrank K D + 2 := A.toCase.near A.large
  have de : D ≤ E := le_mul_of_one_mem _ _ A.window.prep.h1
  have el : E ≤ L := sat_le
  have le := Submodule.finrank_mono el
  have cost : ∑ c, w c ≤ finrank K E - finrank K D :=
    saturated_total_connectivity_cost M L A.window.prep.h1
  have hi : finrank K L ≤ 16 := A.sixteen
  have charge : finrank K E ≤ finrank K O + 2 * (∑ c, w c) := by
    rw [dim,← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases low : d c ≤ 1
    · rw [show G c = c.val by simp [G,low]]
      exact Nat.le_add_right _ _
    by_cases two : d c ≤ 2
    · have sub : coordinateSection K E c.val ≤ coordinateSection K L c.val :=
        inf_le_inf_right _ el
      have cap := (Submodule.finrank_mono sub).trans (A.local_two c.val two)
      unfold w
      omega
    have dc : d c ≤ 3 := by
      obtain ⟨_,i,rfl⟩ := c
      apply (saturated_component_restriction_finrank_le M L A.window.prep.h1 i).trans
      change finrank K E - finrank K D + 1 ≤ 3
      omega
    have cap := Four.section_bound A.window.prep (show B0 a η ≤ L from base_in) el c.val dc
    unfold w
    omega
  have sup := Submodule.finrank_mono (show O ⊔ B0 a η ≤ L from sup_le (oe.trans el) base_in)
  have h := Submodule.finrank_sup_add_finrank_inf_eq O (B0 a η)
  rw [b_dim _ _ A.window.prep.hη] at h
  have dd := Submodule.finrank_mono de
  have big : 8 ≤ finrank K Z := by unfold Z;omega
  refine ⟨Z,big,inf_le_right,inf_le_left.trans oe,?_⟩
  intro i bad
  have van : O ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply iSup_le
    rintro ⟨_,j,rfl⟩ y hy
    apply (mem_coordinateSection.mp hy).2
    intro mem
    let c : C := ⟨_,j,rfl⟩
    have eq : coordinateComponent E j = coordinateComponent E i :=
      (coordinateComponent_eq_or_disjoint E j i).resolve_right (fun h =>
        Set.disjoint_left.mp h (inc c mem) (mem_coordinateComponent_self E i))
    apply bad
    change High39.Last.Class a η (coordinateComponent E i)
    rw [← eq]
    apply class_of_rank A.window.prep.h1
    by_contra h
    change ¬d c ≤ 1 at h
    have empty : G c = ∅ := ite_eq_right h
    exact (show i ∉ G c by rw [empty];simp) mem
  exact fun y hy => van hy.1

end Active
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Active.ordinary

/-! Vary the normalizing column on the ordinary blocks only.
If the full sum vanishes at the original column, each block of
common column direction vanishes identically, and each block
of equal first coefficients has its outputs on a common line. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical

variable {Z : Submodule K (I → K)}

def fold (a : Square K I) (Z : Submodule K (I → K)) :
    (Fin 4 → Z) →ₗ[K] V K →ₗ[K] (I → K) where
  toFun b := ∑ j : Fin 4, (LinearMap.mulRight K (b j).val).comp
    (a.toCoefficients.alpha.comp ((vecMulVecBilin K K).flip (Pi.single j 1)))
  map_add' := by
    intro b c
    apply LinearMap.ext
    intro θ
    rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,LinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => mul_add _ (b j).val (c j).val)
  map_smul' := by
    intro t b
    apply LinearMap.ext
    intro θ
    rw [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_smul_comm t _ (b j).val)

theorem fold_apply (b : Fin 4 → Z) (θ : V K) :
    fold a Z b θ = ∑ j : Fin 4, words a θ (Pi.single j 1) * (b j).val :=
  LinearMap.sum_apply _ _ _

def crossedMap (a : Square K I) (Z : Submodule K (I → K)) :=
  ((gammaOut a).compRight K).comp (fold a Z)

theorem crossed_inj (base : Z ≤ B0 a η) : Function.Injective (crossedMap a Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have ex (j) : ∃ B : M4 K, a.toCoefficients.beta B = (x j).val := by
    obtain ⟨B,_,e⟩ := base (x j).property
    exact ⟨_,e⟩
  choose B hB using ex
  have eq (θ : V K) : (∑ j, vecMulVec (B j *ᵥ θ) (Pi.single j 1)) = 0 := by
    have z : gammaOut a (fold a Z x θ) = 0 := DFunLike.congr_fun h θ
    rw [fold_apply,map_sum] at z
    refine Eq.trans (Finset.sum_congr rfl ?_) z
    intro j _
    rw [← hB j,← mul_vecMulVec,← gammaOut_mul a]
    rfl
  funext i
  have mat : B i = 0 := by
    ext j k
    simpa [Matrix.sum_apply,vecMulVec,Pi.single_apply] using
      congrArg (fun M => M j i) (eq (Pi.single k 1))
  exact Subtype.ext ((hB i).symm.trans (by rw [mat,map_zero];rfl))

theorem fold_bound (p : Prepared a η) (hr : Fintype.card I = 39) (base : Z ≤ B0 a η) :
    finrank K ((fold a Z).flip η).range ≤ 23 := by
  have sub : ((fold a Z).flip η).range ≤ (gammaOut a).ker := by
    rintro _ ⟨x,rfl⟩
    change gammaOut a (fold a Z x η) = 0
    rw [fold_apply,map_sum]
    exact Finset.sum_eq_zero (fun j _ => quiet_iff.mp (base_quiet p (base (x j).property)) _)
  have full : (gammaOut a).range = ⊤ := by
    apply top_unique
    intro B _
    exact ⟨_,(gammaOut_mul a 1 B).trans (Matrix.mul_one _)⟩
  have d := (gammaOut a).finrank_range_add_finrank_ker
  rw [full,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix],
    Module.finrank_fintype_fun_eq_card,hr] at d
  exact (Submodule.finrank_mono sub).trans (by omega)

variable {G : Set I}

theorem scale_column (p : Prepared a η) (same : High39.Last.Class a η G)
    (varies : ¬∀ i ∈ G, ∀ j ∈ G, a.U j = a.U i)
    (i : I) (hi : i ∈ G) (θ : V K) :
    ∃ c : K, ∀ r, words a θ r i = c * words a η r i := by
  have ex : ∃ j ∈ G, a.U j ≠ a.U i := by
    by_contra! bad
    exact varies (fun k hk j hj => (bad j hj).trans (bad k hk).symm)
  obtain ⟨j,hj,hne⟩ := ex
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η p.hη p.h1
  have nz : a.U i *ᵥ η ≠ 0 := by
    intro h
    have t := hu i
    rw [h,dotProduct_zero] at t
    exact zero_ne_one t
  have h := same.columns hj hi
  have pair := p.hdir j i (by intro r s;rw [h,mul_comm])
  have col := (common_columns _ _ η _ nz h rfl hne pair).2
  have hit := (mem_matricesInto _ _).mp col (show (θ ᵥ* (a.U i).transpose) ∈
    (a.U i).transpose.vecMulLinear.range from ⟨_,rfl⟩)
  rw [vecMul_transpose] at hit
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hit
  refine ⟨c,?_⟩
  intro r
  rw [words_apply,words_apply,pts,pts,← hc,dotProduct_smul]
  rfl

theorem fold_in (p : Prepared a η) (sub : Z ≤ E)
    (only : ∀ i, ¬SimpleAt a η E i → ∀ w ∈ Z, w i = 0)
    (b : Fin 4 → Z) (dead : fold a Z b η = 0) (θ : V K) :
    fold a Z b θ ∈ E := by
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite C
  let y := fold a Z b θ
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint E)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self E i⟩) y
  change y ∈ E
  rw [← sum]
  apply Submodule.sum_mem
  rintro ⟨_,i,rfl⟩ _
  let G := coordinateComponent E i
  change coordinateProjection K G (fold a Z b θ) ∈ E
  by_cases eq : ∀ k ∈ G, ∀ j ∈ G, a.U j = a.U k
  · rw [fold_apply,map_sum]
    apply Submodule.sum_mem
    intro j _
    let u : V K := Pi.single j 1
    have em : coordinateProjection K G (words a θ u * (b j).val) =
        words a θ u i • coordinateProjection K G (b j).val := by
      funext k
      by_cases hk : k ∈ G
      · have e : words a θ u k = words a θ u i := by
          rw [words_apply,words_apply,pts,pts,eq i (mem_coordinateComponent_self E i) k hk]
        simp [hk,e]
      simp [hk]
    rw [em]
    exact E.smul_mem _ (coordinateComponent_stable E i _ (sub (b j).property))
  suffices coordinateProjection K G (fold a Z b θ) = 0 by rw [this];exact E.zero_mem
  funext k
  by_cases hk : k ∈ G
  · have van : fold a Z b θ k = 0 := by
      by_cases same : High39.Last.Class a η G
      · obtain ⟨c,hc⟩ := scale_column p same eq k hk θ
        have e : fold a Z b θ k = c * fold a Z b η k := by
          rw [fold_apply,fold_apply,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by rw [Pi.mul_apply,Pi.mul_apply,hc,mul_assoc])
        rw [e,dead,Pi.zero_apply,mul_zero]
      have same' : ¬ SimpleAt a η E k := by
        intro e
        have d := (coordinateComponent_eq_or_disjoint E i k).resolve_right
          (fun t => Set.disjoint_left.mp t hk (mem_coordinateComponent_self E k))
        exact same (by unfold G;rw [d];exact e)
      rw [fold_apply,Finset.sum_apply]
      exact Finset.sum_eq_zero (fun j _ => by
        rw [Pi.mul_apply,only k same' _ (b j).property,mul_zero])
    simp [hk,van]
  simp [hk]

theorem Active.impossible [Infinite K] (A : Active a η S v) : False := by
  obtain ⟨Z,dz,base,sub,only⟩ := A.ordinary
  let _ : AddCommGroup Z := Submodule.addCommGroup (R:=K) (M:=I → K) _
  let T := (fold a Z).flip η
  let B := T.ker
  let _ : AddCommGroup B := Submodule.addCommGroup (R:=K) (M:=Fin 4 → Z) _
  have big : 9 ≤ finrank K B := by
    have d := T.finrank_range_add_finrank_ker
    rw [show finrank K (Fin 4 → Z) = 4 * finrank K Z by simp [Module.finrank_pi_fintype]] at d
    have hi : finrank K T.range ≤ 23 := fold_bound A.window.prep A.hr base
    change 9 ≤ finrank K T.ker
    omega
  obtain ⟨W,dw,cap,_⟩ := A.common_image
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=M4 K) _
  have hit (b : B) (θ : V K) : crossedMap a Z b.val θ ∈ W :=
    cap ⟨_,sat_le (fold_in A.window.prep sub only b.val b.property θ),rfl⟩
  let F : B →ₗ[K] V K →ₗ[K] W :=
    { toFun := fun b => (crossedMap a Z b.val).codRestrict W (hit b)
      map_add' := by
        intro b c
        apply LinearMap.ext
        intro θ
        exact Subtype.ext (DFunLike.congr_fun (map_add (crossedMap a Z) b.val c.val) θ)
      map_smul' := by
        intro c b
        apply LinearMap.ext
        intro θ
        exact Subtype.ext (DFunLike.congr_fun (map_smul (crossedMap a Z) c b.val) θ) }
  have inj : Function.Injective F := fun b c e =>
    Subtype.ext (crossed_inj base (LinearMap.ext (fun θ =>
      congrArg Subtype.val (DFunLike.congr_fun e θ))))
  have bad := big.trans (LinearMap.finrank_le_finrank_of_injective inj)
  rw [Module.finrank_linearMap,show finrank K (V K) = 4 by simp [V]] at bad
  omega

theorem Case.at_most_two [Infinite K] (A : Case a η S v) :
    finrank K (defects a η S v) ≤ 2 := by
  by_contra! large
  exact Active.impossible (a:=a) (η:=η) (S:=S) (v:=v) ⟨A,large⟩

end
end Length39.FiveJump
#print axioms Length39.FiveJump.Case.at_most_two
