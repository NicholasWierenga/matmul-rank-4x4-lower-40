module

public import SingleBase40

@[expose] public section

/-! Tangents to a generic choice of the center. Scalar changes of the
first family are retained as part of the derivative of the multiplier. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

open Three
variable [CharZero K] {δ ε : Derivation ℚ K K} {d e : I → K} {s t : V K}

structure Tangent (a : Square K I) (η f : V K) (δ : Derivation ℚ K K) (d : I → K)
    (s : V K) : Prop where
  base : ∀ i, δ (η i) = 0
  move : ∀ i, δ (f i) = s i
  first : ∀ i j k, δ (a.U i j k) = d i * a.U i j k
  second : ∀ i j k, δ (a.V i j k) = 0

def Flexible (a : Square K I) (η f : V K) : Prop :=
  ∀ s : V K, ∃ δ d, Tangent a η f δ d s

theorem flexible_of_free (hf : FreeOver (entries a ∪ Set.range η) f) : Flexible a η f := by
  intro s
  obtain ⟨δ,fix,move⟩ := hf s
  refine ⟨δ,0,fun i => fix _ (Or.inr ⟨i,rfl⟩),move,?_,?_⟩
  · intro i j k
    rw [Pi.zero_apply,zero_mul]
    exact fix _ (Or.inl (Or.inl ⟨(i,j,k),rfl⟩))
  exact fun i j k => fix _ (Or.inl (Or.inr ⟨(i,j,k),rfl⟩))

theorem Flexible.scale (F : Flexible a η f) (c : I → Kˣ) : Flexible (a.rescale c) η f := by
  intro s
  obtain ⟨δ,d,b⟩ := F s
  let h := fun i => ((c i)⁻¹ : Kˣ).val
  have nz (i : I) : h i ≠ 0 := Units.ne_zero _
  refine ⟨δ,fun i => d i + δ (h i)/h i,b.base,b.move,?_,b.second⟩
  intro i j k
  change δ (h i * a.U i j k) = _ * (h i * a.U i j k)
  rw [Derivation.leibniz,b.first,smul_eq_mul,smul_eq_mul]
  field_simp [nz]

theorem Tangent.combo (b : Tangent a η f δ d s) (c : Tangent a η f ε e t) (x : K) :
    Tangent a η f (δ - x • ε) (d - x • e) (s - x • t) := by
  constructor
  · intro i
    simp [b.base,c.base]
  · intro i
    simp [b.move,c.move]
  · intro i j k
    simp [b.first,c.first,sub_mul,mul_assoc]
  intro i j k
  simp [b.second,c.second]

theorem Tangent.in_plane (b : Tangent a η f δ d s) (hh : h ∈ coordinateHyperplane η) :
    δ ∘ h ∈ coordinateHyperplane η := by
  have e := congrArg δ (show η ⬝ᵥ h = 0 from hh)
  change η ⬝ᵥ (δ ∘ h) = 0
  simpa [dotProduct,Derivation.leibniz,b.base] using e

theorem Flexible.choose (F : Flexible a η f) (ax : Axis a η f D) (hn : η ≠ 0)
    (hh : h ∈ coordinateHyperplane η) (S : Submodule K (V K)) (small : finrank K S ≤ 2) :
    ∃ s ∉ S, ∃ δ d, Tangent a η f δ d s ∧ (δ ∘ h) ∈ family a η f D := by
  let H := family a η f D
  have big : 2 ≤ finrank K H := ax.plane
  have cap : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have pick (T : Submodule K (V K)) (dim : finrank K T ≤ 3) : ∃ u, u ∉ T := by
    by_contra! no
    have eq : T = ⊤ := top_unique (fun _ _ => no _)
    rw [eq,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
    omega
  obtain ⟨t,tn⟩ := pick S (by omega)
  obtain ⟨ε,e,c⟩ := F t
  by_cases ok : ε ∘ h ∈ H
  · exact ⟨t,tn,ε,e,c,ok⟩
  let T := S ⊔ Submodule.span K {t}
  have dim : finrank K T ≤ 3 := by
    unfold T
    rw [Submodule.finrank_sup_span_singleton tn]
    omega
  obtain ⟨s,sn⟩ := pick T dim
  obtain ⟨δ,d,b⟩ := F s
  have eq : H ⊔ Submodule.span K {ε ∘ h} = coordinateHyperplane η := by
    have sub : H ≤ coordinateHyperplane η := fun _ hw => hw.1
    apply Submodule.eq_of_le_of_finrank_le (sup_le sub
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (c.in_plane hh)))
    rw [Submodule.finrank_sup_span_singleton ok,cap]
    exact Nat.add_le_add_right big 1
  obtain ⟨v,hv,w,hw,sum⟩ := Submodule.mem_sup.mp (eq.ge (b.in_plane hh))
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine ⟨s-x • t,?_,δ-x • ε,d-x • e,b.combo c x,?_⟩
  · intro hit
    have hx : x • t ∈ Submodule.span K {t} := Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    have t1 : s-x • t ∈ T := (show S ≤ T from le_sup_left) hit
    have t2 : x • t ∈ T := (show Submodule.span K {t} ≤ T from le_sup_right) hx
    exact sn (by simpa using T.add_mem t1 t2)
  change δ ∘ h - x • (ε ∘ h) ∈ H
  rwa [← sum,add_sub_cancel_right]


end
end Length39.Small.Single



/-! Differentiate a physical second-conductor word, then project
back to the original hyperplane. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

open Three
variable [CharZero K] {δ : Derivation ℚ K K} {d : I → K} {s : V K}

def diff (δ : Derivation ℚ K K) (D : End K (V K)) : End K (V K) where
  toFun v := δ ∘ (D v) - D (δ ∘ v)
  map_add' := by
    intro v w
    have h (p q : V K) : δ ∘ (p+q) = (δ ∘ p) + (δ ∘ q) := by funext i; simp
    rw [map_add,h,h,map_add,add_sub_add_comm]
  map_smul' := by
    intro c v
    have h (u : V K) : δ ∘ (c • u) = c • (δ ∘ u) + δ c • u := by
      funext i
      simp [Derivation.leibniz,mul_comm]
    rw [map_smul,h,h,map_add,map_smul,map_smul,add_sub_add_right_eq_sub,smul_sub,RingHom.id_apply]

def perturb (δ : Derivation ℚ K K) (d z : I → K) : I → K := δ ∘ z + d*z

theorem Tangent.word (b : Tangent a η f δ d s) (v : V K) (i : I) :
    δ (words a η v i) = words a η (δ ∘ v) i + d i * words a η v i := by
  rw [words_apply,words_apply]
  unfold pts
  simp [dotProduct,Matrix.mulVec,Derivation.leibniz,b.base,b.first,
    Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc,add_comm]

theorem Tangent.rank (b : Tangent a η f δ d s) (x h : V K) (i : I) :
    δ (rankOne a h x i) = rankOne a h (δ ∘ x) i + rankOne a (δ ∘ h) x i := by
  change δ (trace (a.V i * vecMulVec x h)) =
    trace (a.V i * vecMulVec (δ ∘ x) h) + trace (a.V i * vecMulVec x (δ ∘ h))
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,vecMulVec,Derivation.leibniz,b.second,
    Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc,add_comm]

def defect (a : Square K I) (η f : V K) (D : End K (V K)) (z : I → K)
    (h : V K) (q : I → K) : Prop :=
  ∀ v, words a η v * z = rankOne a h (D v) + (f ⬝ᵥ v) • q

omit [CharZero K] in
theorem reads.has_defect (read : reads a η f D z h) (fn : f ≠ 0) :
    ∃ q : I → K, defect a η f D z h q := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ fn
  have fr : f ⬝ᵥ r = 1 := (dotProduct_comm _ _).trans hr
  refine ⟨words a η r*z-rankOne a h (D r),?_⟩
  intro v
  have m := read (v - (f ⬝ᵥ v) • r) (by
    change f ⬝ᵥ (v - (f ⬝ᵥ v) • r) = 0
    rw [dotProduct_sub,dotProduct_smul,fr,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,sub_mul,smul_mul_assoc,map_sub,map_smul,map_sub,map_smul] at m
  rw [smul_sub]
  exact by
    rw [sub_eq_iff_eq_add.mp m]
    abel

theorem Tangent.derivative (b : Tangent a η f δ d s) {q : I → K}
    (eq : defect a η f D z h q) (v : V K) (hv : v ∈ coordinateHyperplane f) :
    words a η v * perturb δ d z = rankOne a h (diff δ D v) +
      rankOne a (δ ∘ h) (D v) + (s ⬝ᵥ v) • q := by
  have dv : δ (f ⬝ᵥ v) = f ⬝ᵥ (δ ∘ v) + s ⬝ᵥ v := by
    simp only [dotProduct,map_sum,Derivation.leibniz,b.move,smul_eq_mul,Finset.sum_add_distrib,
      Function.comp_apply]
    simp only [mul_comm]
  funext i
  have e := congrArg δ (congrFun (eq v) i)
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,Derivation.leibniz,
    b.word,b.rank,dv] at e
  rw [show f ⬝ᵥ v = 0 from hv,zero_mul,zero_add] at e
  have minus := congrFun (eq (δ ∘ v)) i
  change _ = (rankOne a h (δ ∘ D v - D (δ ∘ v)) + rankOne a (δ ∘ h) (D v) +
    (s ⬝ᵥ v) • q) i
  rw [map_sub]
  simp only [perturb,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply] at minus ⊢
  linear_combination e - minus


end
end Length39.Small.Single



/-! A single projected column map cannot extend through a full
rank-one second-conductor word. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

variable [CharZero K] {δ : Derivation ℚ K K} {d : I → K} {s : V K}

theorem Axis.derivative (ax : Axis a η f D) (b : Tangent a η f δ d s)
    (hh : h ∈ coordinateHyperplane η) (hn : h ≠ 0)
    (ext : defect a η f D z h 0) :
    ∃ c : K, ∀ v ∈ coordinateHyperplane f, diff δ D v = c • D v := by
  have read (v : V K) (hv : v ∈ coordinateHyperplane f) :
      words a η v * perturb δ d z = rankOne a h (diff δ D v) +
        rankOne a (δ ∘ h) (D v) := by simpa using b.derivative ext v hv
  have live : perturb δ d z ∈ atZ a η f := by
    apply (atZ_iff _ _ _ _).mpr
    intro v hv
    rw [read v hv]
    exact (B0 a η).add_mem (rank_one_mem _ hh _) (rank_one_mem _ (b.in_plane hh) _)
  obtain ⟨p,hp,e⟩ := ax.all _ live
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ hn
  refine ⟨(p ⬝ᵥ x) - ((δ ∘ h) ⬝ᵥ x),?_⟩
  intro v hv
  have t := (read v hv).symm.trans (e v hv)
  rw [rank_one_apply,rank_one_apply,rank_one_apply,← map_add] at t
  have q := congrArg (fun M => M *ᵥ x) (a.beta_injective t)
  rw [add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    op_smul_eq_smul,op_smul_eq_smul,dotProduct_comm h x,hx,one_smul] at q
  rw [sub_smul,← q,add_sub_cancel_right]

theorem Tangent.adjust (b : Tangent a η f δ d s) (ok : δ ∘ h ∈ family a η f D)
    {q : I → K} (eq : defect a η f D z h q) :
    ∃ x : I → K, ∀ v ∈ coordinateHyperplane f,
      words a η v * x = rankOne a h (diff δ D v) + (s ⬝ᵥ v) • q := by
  obtain ⟨w,hw⟩ := ok.2
  refine ⟨perturb δ d z - w,?_⟩
  intro v hv
  rw [mul_sub,b.derivative eq v hv,hw v hv]
  abel

omit [CharZero K] in
theorem slope_eq (x : V K) (hx : ∀ v ∈ coordinateHyperplane f, x ⬝ᵥ v = 0) :
    x ∈ Submodule.span K {f} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {f})]
  intro v hv
  exact (dotProduct_comm v x).trans (hx v (hv _ (Submodule.mem_span_singleton_self _)))

omit [CharZero K] in
theorem two_dim (x y : V K) : finrank K (Submodule.span K {x,y}) ≤ 2 := by
  classical
  have cap := finrank_span_le_card (R:=K) ({x,y} : Set (V K))
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at cap
  exact cap.trans ((Set.ncard_insert_le _ _).trans (by simp))

theorem Axis.full_other (ax : Axis a η f D) (F : Flexible a η f) (hn : η ≠ 0)
    (fn : f ≠ 0) (hh : h ∈ coordinateHyperplane η) (nz : h ≠ 0)
    (ext : defect a η f D z h 0) {w : I → K}
    (hk : k ∈ coordinateHyperplane η) (read : reads a η f D w k) :
    defect a η f D w k 0 := by
  obtain ⟨q,eq⟩ := read.has_defect fn
  suffices q = 0 by rwa [← this]
  funext i
  by_contra ni
  let p := pts a η i
  let W := Submodule.span K {f,p}
  obtain ⟨s,out,δ,d,b,ok⟩ := F.choose ax hn hk W (two_dim f p)
  obtain ⟨c,dv⟩ := ax.derivative b hh nz ext
  obtain ⟨x,all⟩ := b.adjust ok eq
  let t := x i - c*w i
  have zero (v : V K) (hv : v ∈ coordinateHyperplane f) :
      (s - (t/q i) • p) ⬝ᵥ v = 0 := by
    have e := all v hv
    rw [dv v hv,map_smul,← read v hv] at e
    have val := congrFun e i
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,words_apply] at val
    rw [sub_dotProduct,smul_dotProduct,dotProduct_comm p v,smul_eq_mul]
    apply mul_right_cancel₀ (show q i ≠ 0 from ni)
    rw [zero_mul,sub_mul,mul_right_comm (t/q i),div_mul_cancel₀ _ (show q i ≠ 0 from ni)]
    unfold p t
    linear_combination -val
  have sub : Submodule.span K {f} ≤ W := Submodule.span_mono (by simp)
  have mem := sub (slope_eq _ zero)
  exact out (by simpa using W.add_mem mem (W.smul_mem (t/q i)
    (show p ∈ W from Submodule.subset_span (by simp))))

omit [CharZero K] in
theorem Axis.nonzero (ax : Axis a η f D) (fn : f ≠ 0)
    (read : reads a η f D z h) (hn : h ≠ 0) : z ≠ 0 := by
  have pos := hyper_dim f fn
  obtain ⟨u,hu,un⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  intro zero
  have v := read u hu
  rw [zero,mul_zero] at v
  have du := rank_one_inj a hn (v.symm.trans (map_zero _).symm)
  have uz : (⟨u,hu⟩ : coordinateHyperplane f) = 0 := ax.inj
    (du.trans (map_zero (D.domRestrict (coordinateHyperplane f))).symm)
  exact un (congrArg Subtype.val uz)

omit [CharZero K] in
theorem defect.value (eq : defect a η f D z h 0) (i : I) (u : V K) :
    (h ᵥ* a.V i) ⬝ᵥ D u = words a η u i * z i := by
  have he := eq u
  rw [smul_zero,add_zero,rank_one_apply] at he
  have e := congrFun he.symm i
  change trace (a.V i * vecMulVec (D u) h) = _ at e
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at e
  exact e

theorem Axis.no_full (ax : Axis a η f D) (F : Flexible a η f)
    (rd : Ready a η J R f) (fn : f ≠ 0) (thin : Thin a η)
    (hh : h ∈ coordinateHyperplane η) (nz : h ≠ 0) (ext : defect a η f D z h 0) : False := by
  have hn := rd.core.hη
  have read : reads a η f D z h := fun v _ => by simpa using ext v
  have zn := ax.nonzero fn read nz
  have bz := conductor_le_of_one_mem _ _ (one_dir rd) (read.to_word hh)
  have inv : Function.Surjective D := by
    apply LinearMap.injective_iff_surjective.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have e := ext v
    rw [hv,map_zero,smul_zero,add_zero] at e
    have m := (rd.core.hnz _ (words_mem _ _ _) _ bz e).resolve_right zn
    exact words_injective a η hn (m.trans (map_zero _).symm)
  obtain ⟨H,le,dh⟩ := plane_inside _ ax.plane
  obtain ⟨r,_,one⟩ := one_dir rd
  apply thin H dh (fun _ e => (le e).1)
  intro i
  let g := ((dotProductBilin K K (D r)).comp (a.V i).vecMulLinear).domRestrict H
  have n : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [finrank_self,dh];decide)
  obtain ⟨k,hk,kn⟩ := g.ker.ne_bot_iff.mp n
  obtain ⟨inF,w,rw'⟩ := le k.property
  have all := ax.full_other F hn fn hh nz ext inF rw'
  have kill : w i = 0 := by
    have e := all.value i r
    rw [one,Pi.one_apply,one_mul,dotProduct_comm] at e
    exact e.symm.trans (LinearMap.mem_ker.mp hk)
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨k.val,⟨k.property,?_⟩,fun e => kn (Subtype.ext e)⟩
  change k.val ᵥ* a.V i = 0
  funext j
  obtain ⟨u,hu⟩ := inv (Pi.single j 1)
  have e := all.value i u
  rw [hu,dotProduct_single,mul_one,kill,mul_zero] at e
  exact e

theorem Axis.no_defect_row (ax : Axis a η f D) (F : Flexible a η f)
    (rd : Ready a η J R f) (fn : f ≠ 0) (thin : Thin a η)
    (hh : h ∈ coordinateHyperplane η) (nz : h ≠ 0) {q : I → K}
    (eq : defect a η f D z h q) : q ∉ (rankOne a h).range := by
  rintro ⟨x,rfl⟩
  let B := D + (dotProductBilin K K f).smulRight x
  have agree (v : V K) (hv : v ∈ coordinateHyperplane f) : B v = D v := by
    change D v + (f ⬝ᵥ v) • x = D v
    rw [show f ⬝ᵥ v = 0 from hv,zero_smul,add_zero]
  have sub (w : I → K) (k : V K) (r : reads a η f D w k) : reads a η f B w k := by
    intro v hv
    rw [agree v hv,r v hv]
  have shifted : Axis a η f B := by
    constructor
    · intro u v e
      apply ax.inj
      change B u.val = B v.val at e
      rw [agree _ u.property,agree _ v.property] at e
      exact e
    · intro w hw
      obtain ⟨k,hk,r⟩ := ax.all w hw
      exact ⟨k,hk,sub w k r⟩
    apply ax.plane.trans
    apply Submodule.finrank_mono
    rintro k ⟨hk,w,r⟩
    exact ⟨hk,w,sub w k r⟩
  apply shifted.no_full (z:=z) F rd fn thin hh nz
  intro v
  change words a η v*z = rankOne a h (D v+(f ⬝ᵥ v) • x) + (f ⬝ᵥ v) • 0
  rw [map_add,map_smul,smul_zero,add_zero,eq]


end
end Length39.Small.Single

#print axioms Length39.Small.Single.Axis.no_defect_row


/-! The original word and two independent derivatives fit in a
five-dimensional product space. This forces a word on a single
projected direction. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

variable {q : I → K} {Y : Submodule K (I → K)}

def slope (a : Square K I) (η f : V K) (Y : Submodule K (I → K))
    (q : I → K) (s : V K) (x : I → K) :=
  ∀ v ∈ coordinateHyperplane f, words a η v*x - (s ⬝ᵥ v) • q ∈ Y

theorem slope.inside {s : V K} {x : I → K} (mv : slope a η f Y q s x)
    (rd : Ready a η J R f) :
    x ∈ conductor (Y ⊔ Submodule.span K {q}) (M3 a η J) := by
  apply mem_conductor.mpr
  rintro _ ⟨v,rfl⟩
  let u := v ᵥ* J
  have hu : u ∈ coordinateHyperplane f := by
    change f ⬝ᵥ (v ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  exact Submodule.mem_sup.mpr ⟨_,mv u hu,_,Submodule.mem_span_singleton.mpr ⟨s ⬝ᵥ u,rfl⟩,
    sub_add_cancel _ _⟩

theorem slope.dependent {s t : V K} {x y : I → K} (mv : slope a η f Y q s x)
    (mt : slope a η f Y q t y) (qn : q ∉ Y)
    (sz : ∀ v ∈ coordinateHyperplane f, words a η v*z ∈ Y)
    (dep : y ∈ Submodule.span K {z} ⊔ Submodule.span K {x}) :
    t ∈ Submodule.span K {f,s} := by
  obtain ⟨w,hw,p,hp,rfl⟩ := Submodule.mem_sup.mp dep
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hp
  have zero : t-d • s ∈ Submodule.span K {f} := by
    apply slope_eq
    intro v hv
    have mem : ((t-d • s) ⬝ᵥ v) • q ∈ Y := by
      convert Y.sub_mem (Y.add_mem (Y.smul_mem c (sz v hv)) (Y.smul_mem d (mv v hv)))
        (mt v hv) using 1
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_add,mul_smul_comm,mul_smul_comm]
      module
    by_contra nz
    exact qn (by simpa only [inv_smul_smul₀ nz] using Y.smul_mem ((t-d • s) ⬝ᵥ v)⁻¹ mem)
  have sub : Submodule.span K {f} ≤ Submodule.span K {f,s} := Submodule.span_mono (by simp)
  have ms : s ∈ Submodule.span K {f,s} := Submodule.subset_span (by simp)
  simpa using (Submodule.span K {f,s}).add_mem (sub zero) (Submodule.smul_mem _ d ms)

theorem slope_growth (rd : Ready a η J R f) (zn : z ≠ 0) (qn : q ∉ Y)
    (sz : ∀ v ∈ coordinateHyperplane f, words a η v*z ∈ Y)
    (large : ∀ s : V K, ∃ t ∉ Submodule.span K {f,s}, ∃ x, slope a η f Y q t x) :
    3 ≤ finrank K (conductor (Y ⊔ Submodule.span K {q}) (M3 a η J)) := by
  let X := conductor (Y ⊔ Submodule.span K {q}) (M3 a η J)
  have sz' : slope a η f Y q 0 z := by
    intro v hv
    simpa using sz v hv
  have zero : slope a η f Y q 0 0 := by
    intro v hv
    simp
  obtain ⟨s,ns,x,hx⟩ := large 0
  obtain ⟨t,nt,y,hy⟩ := large s
  have xz : x ∉ Submodule.span K {z} := fun e => ns (zero.dependent hx qn sz
    ((show Submodule.span K {z} ≤ Submodule.span K {z} ⊔ Submodule.span K {(0:I→K)}
      from le_sup_left) e))
  have yt : y ∉ Submodule.span K {z} ⊔ Submodule.span K {x} :=
    fun e => nt (hx.dependent hy qn sz e)
  have sub : (Submodule.span K {z} ⊔ Submodule.span K {x}) ⊔ Submodule.span K {y} ≤ X :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (sz'.inside rd))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hx.inside rd)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hy.inside rd))
  have low := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton yt,Submodule.finrank_sup_span_singleton xz,
    finrank_span_singleton zn] at low
  exact low

theorem Axis.many [CharZero K] (ax : Axis a η f D) (F : Flexible a η f)
    (rd : Ready a η J R f) (fn : f ≠ 0) (thin : Thin a η)
    (hh : h ∈ coordinateHyperplane η) (nz : h ≠ 0) (read : reads a η f D z h)
    (eq : defect a η f D z h q) :
    3 ≤ finrank K (conductor ((rankOne a h).range ⊔ Submodule.span K {q}) (M3 a η J)) := by
  apply slope_growth rd (ax.nonzero fn read nz) (ax.no_defect_row F rd fn thin hh nz eq)
    (fun _ hv => ⟨_,(read _ hv).symm⟩)
  intro s
  obtain ⟨t,nt,δ,d,b,ok⟩ := F.choose ax rd.core.hη hh _ (two_dim f s)
  obtain ⟨x,hx⟩ := b.adjust ok eq
  refine ⟨t,nt,x,?_⟩
  intro v hv
  rw [hx v hv,add_sub_cancel_right]
  exact LinearMap.mem_range_self _ _


end
end Length39.Small.Single



/-! A zero divisor in the auxiliary product leaves a defect on a
single class of first directions. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

variable {q : I → K}

def fiber (a : Square K I) (η : V K) (J : Chart K) (i : I) (x : I → K) : Prop :=
  ∀ j, x j ≠ 0 → evalLabel a η J i = evalLabel a η J j

theorem point_of_zero (fr : Frame a η J R) (Y : Submodule K (I → K)) (yb : Y ≤ B0 a η)
    (w : I → K) (hw : w ∈ conductor (Y ⊔ Submodule.span K {q}) (M3 a η J))
    (wn : w ≠ 0) {m : I → K} (hm : m ∈ M3 a η J) (mn : m ≠ 0) (zero : m*w = 0) :
    ∃ y ∈ Y, ∃ e, q = y + e ∧ ∃ i, fiber a η J i e := by
  have kill (x) (hx : x ∈ Y) (off : m*x = 0) : x = 0 :=
    (fr.hnz m (M_sub _ _ _ hm) x (yb hx) off).resolve_left mn
  obtain ⟨u,hu,r,hr,wr⟩ := Submodule.mem_sup.mp
    (conductor_le_of_one_mem _ _ fr.h1 hw)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hr
  have cn : c ≠ 0 := by
    intro eq
    rw [eq,zero_smul,add_zero] at wr
    exact wn (kill w (wr ▸ hu) zero)
  let y := -(c⁻¹ • u)
  have hy : y ∈ Y := Y.neg_mem (Y.smul_mem _ hu)
  have qe : q = y + c⁻¹ • w := by
    rw [← wr,smul_add,inv_smul_smul₀ cn,← add_assoc,show y = -(c⁻¹ • u) from rfl,
      neg_add_cancel,zero_add]
  have same (t) (ht : t ∈ M3 a η J) : ∃ d : K, t*w = d • w := by
    obtain ⟨s,hs,b,hb,tb⟩ := Submodule.mem_sup.mp (mem_conductor.mp hw t ht)
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
    have mem : t*w - (d*c⁻¹) • w ∈ Y := by
      rw [← tb,qe,smul_add,← mul_smul,← add_assoc,add_sub_cancel_right]
      exact Y.add_mem hs (Y.smul_mem _ hy)
    refine ⟨d*c⁻¹,sub_eq_zero.mp (kill _ mem ?_)⟩
    rw [mul_sub,mul_left_comm,mul_smul_comm,zero,mul_zero,smul_zero,sub_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp wn
  refine ⟨y,hy,_,qe,i,?_⟩
  intro j hj
  have nz : w j ≠ 0 := fun e => hj (by simp [e])
  funext t
  obtain ⟨d,hd⟩ := same _ t.property
  exact (mul_right_cancel₀ (show w i ≠ 0 from hi) (congrFun hd i)).trans
    (mul_right_cancel₀ nz (congrFun hd j)).symm

theorem Axis.exception [CharZero K] [Infinite K] (ax : Axis a η f D) (F : Flexible a η f)
    (rd : Ready a η J R f) (fn : f ≠ 0) (thin : Thin a η) (safe : safeAmple (pts a η) J)
    (hh : h ∈ coordinateHyperplane η) (nz : h ≠ 0) (read : reads a η f D z h)
    (eq : defect a η f D z h q) :
    ∃ x : V K, ∃ e, q = rankOne a h x + e ∧ ∃ i, fiber a η J i e := by
  let Y := (rankOne a h).range
  let C := Y ⊔ Submodule.span K {q}
  let X := conductor C (M3 a η J)
  have yb : Y ≤ B0 a η := by
    rintro _ ⟨x,rfl⟩
    exact rank_one_mem _ hh _
  have qn : q ∉ Y := ax.no_defect_row F rd fn thin hh nz eq
  have hi : finrank K (M3 a η J * X) ≤ 5 := by
    apply (Submodule.finrank_mono (mul_conductor_le _ _)).trans
    change finrank K C ≤ 5
    unfold C
    rw [Submodule.finrank_sup_span_singleton qn,LinearMap.finrank_range_of_inj (rank_one_inj a nz)]
    simp [V]
  have low : 3 ≤ finrank K X := ax.many F rd fn thin hh nz read eq
  have proj (m) (hm : m ∈ M3 a η J) : m*z ∈ Y := by
    obtain ⟨u,rfl⟩ := hm
    exact ⟨_,(read (u ᵥ* J) (by
      change f ⬝ᵥ (u ᵥ* J) = 0
      rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])).symm⟩
  have zx : z ∈ X := mem_conductor.mpr fun _ hm => (show Y ≤ C from le_sup_left) (proj _ hm)
  by_contra! no
  have reg : ∀ m ∈ M3 a η J, ∀ w ∈ X, m*w = 0 → m = 0 ∨ w = 0 := by
    intro m hm w hw zero
    by_contra! bad
    obtain ⟨_,⟨x,rfl⟩,e,qe,i,atI⟩ := point_of_zero rd.core Y yb w hw bad.2 hm bad.1 zero
    exact no x e qe i atI
  have top := coordinate_product_growth_of_noZeroDivisors (M3 a η J) X
    (by
      apply Submodule.one_le_finrank_iff.mp
      rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ rd.core.hη (rows_inj _ _ rd.core.hR))]
      simp [P3]) (Submodule.one_le_finrank_iff.mp (by omega)) reg
  have dim : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ rd.core.hη (rows_inj _ _ rd.core.hR))]
    simp [P3]
  have many := active_directions rd fn ax nz read
  have inc : {i | z i ≠ 0} ⊆ {i | active X i} := fun _ h => ⟨_,zx,h⟩
  have card := many.trans (Set.ncard_le_ncard (Set.image_mono (f:=evalLabel a η J) inc))
  have big := conic_single rd.core safe X low zx (ax.nonzero fn read nz)
    (fun _ hm => yb (proj _ hm)) reg (by omega)
  omega


end
end Length39.Small.Single

#print axioms Length39.Small.Single.Axis.exception


/-! A single projected class supports at most one silent defect. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}


def errors (a : Square K I) (η : V K) (J : Chart K) (i : I) : Submodule K (I → K) :=
  (gammaOut a).ker ⊓ ⨅ j : {j | evalLabel a η J i ≠ evalLabel a η J j},
    (LinearMap.proj j.val).ker

theorem in_errors {x : I → K} {i : I} :
    x ∈ errors a η J i ↔ gammaOut a x = 0 ∧ fiber a η J i x := by
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro j hj
    by_contra no
    exact hj ((Submodule.mem_iInf _).mp hx.2 ⟨j,no⟩)
  rintro ⟨hg,hf⟩
  refine ⟨hg,(Submodule.mem_iInf _).mpr ?_⟩
  intro j
  exact show x j.val = 0 from by_contra fun n => j.property (hf j.val n)

theorem err_disjoint (fr : Frame a η J R) (i : I) {x : I → K}
    (hx : x ∈ errors a η J i) (hb : x ∈ B0 a η) : x = 0 := by
  let M := M3 a η J
  have d : finrank K M = 3 := by
    unfold M
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  let F := (LinearMap.proj i).domRestrict M
  have empty : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [finrank_self,d];decide)
  obtain ⟨m,hm,mn⟩ := F.ker.ne_bot_iff.mp empty
  have off : m.val * x = 0 := by
    funext j
    by_cases z : x j = 0
    · simp [z]
    have e : m.val i = m.val j := congrFun ((in_errors.mp hx).2 j z) m
    rw [Pi.mul_apply,← e,show m.val i = 0 from hm,zero_mul]
    rfl
  exact (fr.hnz _ (M_sub _ _ _ m.property) _ hb off).resolve_left (fun e => mn (Subtype.ext e))

theorem err_nonzero [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (i : I) {x : I → K}
    (hx : x ∈ errors a η J i) (xn : x ≠ 0) : x i ≠ 0 := by
  classical
  intro zi
  obtain ⟨silent,clas⟩ := in_errors.mp hx
  obtain ⟨j,jx⟩ := Function.ne_iff.mp xn
  change x j ≠ 0 at jx
  have ex : ∃ k, x k ≠ 0 ∧ a.U k ≠ a.U j := by
    by_contra! no
    exact Length39.no_redundancy hr x silent j jx no
  obtain ⟨k,kx,diff⟩ := ex
  have ji : j ≠ i := fun h => jx (h.symm ▸ zi)
  have ki : k ≠ i := fun h => kx (h.symm ▸ zi)
  have kj : k ≠ j := fun h => diff (congrArg _ h)
  let p := pts a η i
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η rd.core.hη (M_sub a η J rd.core.h1)
  have pn : p ≠ 0 := by
    intro h
    have hi := hu i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at hi
    exact zero_ne_one hi
  let L := Submodule.span K {p}
  have columns (b c : I) (hb : pts a η b = p) (hc : pts a η c = p) (ub : a.U b ≠ a.U c) :
      (a.U b).transpose ∈ matricesInto (S:=Fin 4) L ∧
        (a.U c).transpose ∈ matricesInto (S:=Fin 4) L := by
    apply common_columns _ _ η p pn hb hc ub (rd.hdir b c ?_)
    intro r s
    rw [show a.U b *ᵥ η = p from hb,show a.U c *ᵥ η = p from hc,mul_comm]
  have jp : pts a η j = p := (lp_eq _ _ _ rd.core.hg _ _ (clas j jx)).symm
  have kp : pts a η k = p := (lp_eq _ _ _ rd.core.hg _ _ (clas k kx)).symm
  obtain ⟨kc,jc⟩ := columns k j kp jp diff
  have ic : (a.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    by_cases eq : a.U i = a.U j
    · rwa [eq]
    exact (columns i j rfl jp eq).1
  have cap := Length39.line_two a rect rd.nonzero hr.le ({i,j,k} : Set I) L
    (finrank_span_singleton pn) (fun l hl => by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
      rcases hl with rfl|rfl|rfl
      · exact ic
      · exact jc
      exact kc)
  rw [Set.ncard_insert_of_notMem (by simp [Ne.symm ji,Ne.symm ki]),Set.ncard_pair (Ne.symm kj)] at cap
  contradiction

theorem err_dim [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (i : I) : finrank K (errors a η J i) ≤ 1 := by
  let F := (LinearMap.proj i).domRestrict (errors a η J i)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra n
    exact err_nonzero rect rd hr i x.property (fun e => n (Subtype.ext e)) hx
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (finrank_self K)


end
end Length39.Small.Single

#print axioms Length39.Small.Single.err_dim


/-! Modulo the second factor every projected multiplier has a
nonzero residual. The residuals are confined to a finite union of
lines, so they cannot contain an injective image of a plane. -/
namespace Length39.Small.Single
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {D : End K (V K)} {h k : V K} {z : I → K}

variable [CharZero K] [Infinite K]

theorem Axis.residual (ax : Axis a η f D) (F : Flexible a η f) (rd : Ready a η J R f)
    (fn : f ≠ 0) (thin : Thin a η) (safe : safeAmple (pts a η) J)
    {r : V K} (hr : f ⬝ᵥ r = 1) (hz : z ∈ atZ a η f) (zn : z ≠ 0) :
    words a η r*z ∉ B0 a η ∧
      ∃ i, words a η r*z ∈ B0 a η ⊔ errors a η J i := by
  obtain ⟨h,hh,read⟩ := ax.all z hz
  have hn : h ≠ 0 := by
    intro zero
    obtain ⟨u,hu,unit⟩ := one_dir rd
    have e := read u hu
    rw [zero,rank_one_apply,vecMulVec_zero,map_zero,unit,one_mul] at e
    exact zn e
  obtain ⟨q,eq⟩ := read.has_defect fn
  obtain ⟨x,e,qe,i,cl⟩ := ax.exception F rd fn thin safe hh hn read eq
  have en : e ≠ 0 := by
    intro zero
    rw [zero,add_zero] at qe
    exact ax.no_defect_row F rd fn thin hh hn eq ⟨_,qe.symm⟩
  have b := rank_one_mem a hh (D r+x)
  have decomp : words a η r*z = rankOne a h (D r+x) + e := by
    rw [eq,hr,one_smul,qe,map_add,add_assoc]
  have silent := Growth.silent_product (as_prepared rd)
  have bz := conductor_le_of_one_mem _ _ (one_dir rd) hz
  have ez : gammaOut a (words a η r*z) = 0 :=
    silent (Submodule.mul_mem_mul (words_mem a η r) bz)
  have gb : gammaOut a (rankOne a h (D r+x)) = 0 :=
    silent (le_mul_of_one_mem _ _ (M_sub _ _ _ rd.core.h1) b)
  rw [decomp,map_add,gb,zero_add] at ez
  have err := in_errors.mpr ⟨ez,cl⟩
  refine ⟨?_,i,Submodule.mem_sup.mpr ⟨_,b,_,err,decomp.symm⟩⟩
  intro inside
  rw [decomp] at inside
  exact en (err_disjoint rd.core i err (by simpa using (B0 a η).sub_mem inside b))

theorem no_single (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (fn : f ≠ 0) (F : Flexible a η f)
    (thin : Thin a η) (safe : safeAmple (pts a η) J)
    (two : finrank K (atZ a η f) = 2) :
    2 ≤ finrank K (projectedMaps a η f) := by
  by_contra! low
  obtain ⟨D,ax⟩ := axis_of_one rd two (Nat.le_of_lt_succ low)
  obtain ⟨r,hr'⟩ := exists_dotProduct_eq_one _ fn
  have fr : f ⬝ᵥ r = 1 := (dotProduct_comm _ _).trans hr'
  let Z := atZ a η f
  let B := B0 a η
  let L := B.mkQ.comp ((LinearMap.mulLeft K (words a η r)).domRestrict Z)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z e
    by_contra n
    exact (ax.residual F rd fn thin safe fr z.property (fun h => n (Subtype.ext h))).1
      ((Submodule.Quotient.mk_eq_zero B).mp e)
  let C := fun i => (errors a η J i).map B.mkQ
  have proper (i : I) : (C i).comap L ≠ ⊤ := by
    intro all
    have sub : L.range ≤ C i := by
      rintro _ ⟨z,rfl⟩
      exact all.ge (Submodule.mem_top (x:=z))
    have cap := (Submodule.finrank_mono sub).trans
      ((Submodule.finrank_map_le _ _).trans (err_dim rect rd hr i))
    rw [LinearMap.finrank_range_of_inj inj,two] at cap
    contradiction
  obtain ⟨x,out⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ proper
  have xn : x.val ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    exact fun e => out i ((Subtype.ext e : x = 0).symm ▸ Submodule.zero_mem _)
  obtain ⟨i,hi⟩ := (ax.residual F rd fn thin safe fr x.property xn).2
  obtain ⟨p,hp,q,hq,e⟩ := Submodule.mem_sup.mp hi
  apply out i
  refine ⟨_,hq,?_⟩
  change B.mkQ q = B.mkQ (words a η r * x.val)
  rw [← e,map_add,show B.mkQ p = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hp,zero_add]


end
end Length39.Small.Single

#print axioms Length39.Small.Single.no_single

