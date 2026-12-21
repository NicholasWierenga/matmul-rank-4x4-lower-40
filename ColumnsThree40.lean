module

public import FullColumns40

@[expose] public section

/-!
# Specializing a fixed system of column maps

To pass to a nongeneric center we include the linear lift of the
physical columns among the unknowns. The enlarged system has constant
ambient space and its kernel can only grow on specialization.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

scoped instance mapAdd (D : Submodule K (Maps K)) : AddCommGroup D :=
  Submodule.addCommGroup (R:=K) (M:=Maps K) _

abbrev Flags (K I : Type*) [Field K] (D : Submodule K (Maps K)) :=
  (I → K) × (Fin 4 → D)

def compareColumns (a : Square K I) (η : V K) (D : Submodule K (Maps K)) :
    Flags K I D →ₗ[K] V K →ₗ[K] (QuotB a η × (Fin 4 → V K)) where
  toFun z :=
    { toFun := fun u => (globalDefect a η z.1 u,
        fun j => (block a η z.1 u) *ᵥ Pi.single j 1 - (z.2 j).val u)
      map_add' := by
        intro u v
        apply Prod.ext
        · exact map_add _ _ _
        funext y
        change block a η z.1 (u+v) *ᵥ Pi.single y 1 - (z.2 y).val (u+v) =
          (block a η z.1 u *ᵥ Pi.single y 1 - (z.2 y).val u) + (block a η z.1 v *ᵥ Pi.single y 1 - (z.2 y).val v)
        rw [map_add,map_add,add_mulVec,add_sub_add_comm]
      map_smul' := by
        intro t u
        apply Prod.ext
        · exact map_smul _ _ _
        funext y
        change block a η z.1 (t • u) *ᵥ Pi.single y 1 - (z.2 y).val (t • u) =
          t • (block a η z.1 u *ᵥ Pi.single y 1 - (z.2 y).val u)
        rw [map_smul,map_smul,smul_mulVec,smul_sub] }
  map_add' z w := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact DFunLike.congr_fun (map_add (globalDefect a η) z.1 w.1) u
    funext y
    change block a η (z.1+w.1) u *ᵥ Pi.single y 1 - (z.2 y + w.2 y).val u =
      (block a η z.1 u *ᵥ Pi.single y 1 - (z.2 y).val u) + (block a η w.1 u *ᵥ Pi.single y 1 - (w.2 y).val u)
    rw [map_add,LinearMap.add_apply,add_mulVec,Submodule.coe_add,LinearMap.add_apply,add_sub_add_comm]
  map_smul' t z := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact DFunLike.congr_fun (map_smul (globalDefect a η) t z.1) u
    funext y
    change block a η (t • z.1) u *ᵥ Pi.single y 1 - (t • z.2 y).val u =
      t • (block a η z.1 u *ᵥ Pi.single y 1 - (z.2 y).val u)
    rw [map_smul,LinearMap.smul_apply,smul_mulVec,Submodule.coe_smul,LinearMap.smul_apply,smul_sub]

variable {a : Square K I} {η f : V K} {D : Submodule K (Maps K)}

abbrev compatible (a : Square K I) (η : V K) (D : Submodule K (Maps K)) (f : V K) :=
  fibre (K:=K) (X:=Flags K I D) (Y:=QuotB a η × (Fin 4 → V K)) (compareColumns a η D) f

abbrev candidates (a : Square K I) (η : V K) (D : Submodule K (Maps K)) (f : V K) :=
  (compatible a η D f).map (LinearMap.fst K _ _)

theorem candidates_sub : candidates a η D f ≤ atZ a η f := by
  rintro _ ⟨z,hz,rfl⟩
  rw [← global_fibre]
  exact fun u hu => congrArg Prod.fst (hz u hu)

theorem candidate_action {z : I → K} (hz : z ∈ candidates a η D f) (u : V K)
    (hu : f ⬝ᵥ u = 0) (y : Fin 4) : block a η z u *ᵥ Pi.single y 1 ∈ (evalAt D u).range := by
  obtain ⟨⟨z,T⟩,h,rfl⟩ := hz
  refine ⟨T y,?_⟩
  exact (sub_eq_zero.mp (congrFun (congrArg Prod.snd (h u hu)) y)).symm

theorem candidates_intro {z : I → K} (hz : z ∈ atZ a η f)
    (T : Fin 4 → D)
    (eq : ∀ j, restrict f (T j).val = restrict f (column a η z (Pi.single j 1))) :
    z ∈ candidates a η D f := by
  have good : (z,T) ∈ compatible a η D f := by
    intro u hu
    apply Prod.ext
    · exact (show z ∈ fibre (globalDefect a η) f from (global_fibre a η f).ge hz) u hu
    funext j
    change (block a η z u) *ᵥ Pi.single j 1 - (T j).val u = 0
    apply sub_eq_zero.mpr
    have act : (T j).val u = (block a η z u) *ᵥ Pi.single j 1 :=
      DFunLike.congr_fun (eq j) (⟨u,hu⟩ : coordinateHyperplane f)
    exact act.symm
  exact ⟨(z,T),good,rfl⟩

theorem candidates_all (contain : projectedMaps a η f ≤ D.map (restrict f)) :
    atZ a η f ≤ candidates a η D f := by
  intro z hz
  choose T mem ok using fun j : Fin 4 => show ∃ F ∈ D,
      restrict f F = restrict f (column a η z (Pi.single j 1))
    from contain (projected_in hz (Pi.single j 1))
  exact candidates_intro hz (fun j => ⟨T j,mem j⟩) ok

theorem candidates_dimension (inj : Function.Injective ((restrict f).domRestrict D)) :
    finrank K (candidates a η D f) = finrank K (compatible a η D f) := by
  let E := compatible a η D f
  let _ : AddCommGroup E := Submodule.addCommGroup (R:=K) _
  let P := (LinearMap.fst K (I → K) (Fin 4 → D)).domRestrict E
  have pin : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    change P x = 0 at hx
    revert hx
    revert x
    rintro ⟨⟨z,T⟩,h⟩ he
    change z = 0 at he
    subst z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext y
    apply inj
    apply LinearMap.ext
    intro u
    have e := congrFun (congrArg Prod.snd (h u.val u.property)) y
    change block a η 0 u.val *ᵥ Pi.single y 1 - (T y).val u.val = 0 at e
    rw [map_zero,LinearMap.zero_apply,zero_mulVec,zero_sub,neg_eq_zero] at e
    exact e
  rw [candidates,← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj pin
end
end Length39.Three


/-! Specialization of the enlarged kernels and a rank estimate at every row. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f g p r : V K} {D : Submodule K (Maps K)}
variable {S : Set (V K)} {n : ℕ}

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]

omit [Fintype I] in
theorem fibre_lower [Infinite K] (Q : X →ₗ[K] V K →ₗ[K] Y)
    (big : ∀ T, OpenLine K T → T.Nonempty → ∃ g ∈ T, n ≤ finrank K (fibre Q g))
    (fn : f ≠ 0) : n ≤ finrank K (fibre Q f) := by
  by_contra! small
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  let P := {g : V K | g ∉ coordinateHyperplane v}
  have fp : f ∈ P := fun h => zero_ne_one ((show v ⬝ᵥ f = 0 from h).symm.trans hv)
  have test : ∀ g ∈ P, (wedge Q v g).ker = fibre Q g :=
    fun g hg => wedge_ker _ _ g (fun e => hg ((dotProduct_comm _ _).trans e))
  have ok : OpenLine K P := outside_open _
  obtain ⟨g,⟨hp,hi⟩,hg⟩ := big _ (ok.inter (kernel_open (wedge Q v)
    (finrank K (fibre Q f)))) ⟨f,fp,Submodule.finrank_mono (test f fp).le⟩
  have cmp : finrank K (fibre Q g) ≤ finrank K (fibre Q f) := by
    rw [← test g hp]
    exact hi
  exact small.not_ge (hg.trans cmp)

end

def OftenFixed (a : Square K I) (η : V K) (S : Set (V K)) (D : Submodule K (Maps K)) : Prop :=
  ∀ U, OpenLine K U → U.Nonempty → ∃ f ∈ U ∩ S, projectedMaps a η f ≤ D.map (restrict f)

theorem every_candidate [Infinite K] (G : Window a η S n)
    (fixed : OftenFixed a η S D)
    (fn : f ≠ 0) (inj : Function.Injective ((restrict f).domRestrict D)) :
    n ≤ finrank K (candidates a η D f) := by
  rw [candidates_dimension inj]
  apply fibre_lower (K:=K) (X:=Flags K I D) (Y:=QuotB a η × (Fin 4 → V K))
    (compareColumns a η D) _ fn
  intro U op ne
  obtain ⟨g,⟨gu,hg⟩,h⟩ := fixed _ op ne
  refine ⟨g,gu,?_⟩
  have lower := Submodule.finrank_mono (candidates_all h)
  rw [G.dim _ hg] at lower
  exact lower.trans (Submodule.finrank_map_le _ _)

omit [Fintype I] in
theorem blocked_single {x : V K} {B : M4 K}
    (all : ∀ i : Fin 4, (B *ᵥ Pi.single i 1) ⬝ᵥ x = 0) : x ᵥ* B = 0 := by
  funext i
  have e := all i
  rwa [dotProduct_comm, dotProduct_mulVec,dotProduct_single,mul_one] at e

theorem two_compatible [Infinite K] (G : Window a η S n)
    (fixed : OftenFixed a η S D)
    (fn : f ≠ 0) (gn : g ≠ 0) (out : g ∉ Submodule.span K {f})
    (fi : Function.Injective ((restrict f).domRestrict D))
    (gi : Function.Injective ((restrict g).domRestrict D))
    (fr : f ⬝ᵥ r = 0) (gr : g ⬝ᵥ r = 0) (fp : f ⬝ᵥ p = 0) (gp : g ⬝ᵥ p = 0)
    (rn : r ≠ 0) (live : Live a η p) :
    n+n ≤ 3 * finrank K (evalAt D r).range + finrank K (fullZ a η) := by
  let N := candidates a η D f ⊔ candidates a η D g
  let L := coordinateOrthogonal (evalAt D r).range
  have prod (w : V K) (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0) :
      ∀ z ∈ N, words a η w * z ∈ B0 a η := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    exact Submodule.add_mem _ ((atZ_iff _ _ _ _).mp (candidates_sub hx) w fw)
      ((atZ_iff _ _ _ _).mp (candidates_sub hy) w gw)
  have kill (z : I → K) (hz : z ∈ N) (x : V K) (hx : x ∈ L) :
      x ᵥ* block a η z r = 0 := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,LinearMap.add_apply,vecMul_add]
    exact (congrArg₂ (· + ·)
      (blocked_single fun y => hx _ (candidate_action hu r fr y))
      (blocked_single fun y => hx _ (candidate_action hw r gr y))).trans (zero_add _)
  have cap := occupied G.prep N rn live (prod _ fr gr) (prod _ fp gp) L kill
  unfold L at cap
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at cap
  have cap' : finrank K N ≤ 3 * finrank K (evalAt D r).range :=
    (show ∀ t k : ℕ, t ≤ (4-(4-k))*3 → t ≤ 3*k by omega) _ _ cap
  have low := Nat.add_le_add (every_candidate G fixed fn fi) (every_candidate G fixed gn gi)
  have inter : candidates a η D g ⊓ candidates a η D f ≤ fullZ a η := by
    apply le_trans (inf_le_inf candidates_sub candidates_sub)
    rw [← global_fibre,← global_fibre,← global_ker G.prep.hη]
    exact (fibre_inf _ g _ out _ (defect_core _ _) (by
      intro u hu z hz
      exact hz _ (hu _ (Submodule.subset_span (Set.mem_singleton _))))).le
  have d := Submodule.finrank_sup_add_finrank_inf_eq (candidates a η D f) (candidates a η D g)
  rw [inf_comm] at d
  have s := Submodule.finrank_mono inter
  change finrank K N + _ = _ at d
  omega
end
end Length39.Three


/-! Independent hyperplanes through an arbitrary row can both be chosen
where restriction of a fixed pencil is injective. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {η f g p r : V K} {D : Submodule K (Maps K)}
variable {S : Set (V K)} {n : ℕ}

omit [Fintype I] in
theorem many_centers (small : finrank K (evalAt D r).ker ≤ 2) (rn : r ≠ 0) :
    ∃ U : Set (V K), OpenLine K U ∧ (U ∩ (coordinateHyperplane r : Set (V K))).Nonempty ∧
      ∀ f ∈ U, f ≠ 0 ∧ Function.Injective ((restrict f).domRestrict D) := by
  let H := coordinateHyperplane r
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim r rn)
  let S := {x : V K | x ≠ 0}
  have op : OpenLine K S := outside_open ⊥
  obtain ⟨x,hx,xn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by rw [dh];decide))
  have wide := covers_slice S op H dh ⟨x,xn,hx⟩
  obtain ⟨f,hf,free⟩ : ∃ f ∈ S ∩ (H : Set (V K)),
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype f = ⊥ := by
    by_contra! bad
    have low := three_ker (D:=D) _ wide r (fun z hz => (dotProduct_comm _ _).trans hz.2) bad
    exact (show ¬(3:ℕ) ≤ 2 by decide) (low.trans small)
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (show f ≠ 0 from hf.1)
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let U := {g | g ∉ coordinateHyperplane v} ∩ {g | finrank K (W g).ker ≤ 0}
  have eq (g : V K) (hg : v ⬝ᵥ g ≠ 0) : (W g).ker =
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (fun e => hg ((dotProduct_comm _ _).trans e))
  have fn : v ⬝ᵥ f ≠ 0 := hv.trans_ne one_ne_zero
  refine ⟨U,(outside_open _).inter (kernel_open W 0),⟨f,⟨fn,?_⟩,hf.2⟩,?_⟩
  · change finrank K (W f).ker ≤ 0
    rw [eq _ fn,free,finrank_bot]
  rintro g ⟨ng,low⟩
  have gn : v ⬝ᵥ g ≠ 0 := ng
  refine ⟨fun h => gn (by rw [h,dotProduct_zero]),?_⟩
  have bot : (W g).ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero low)
  rw [eq _ gn] at bot
  apply (injective_iff_map_eq_zero _).mpr
  intro F h
  have mem : F ∈ fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    fun x hx => DFunLike.congr_fun h ⟨x,hx⟩
  exact bot.le mem

theorem avoid_labels (prep : Prepared a η) {U : Set (V K)} (op : OpenLine K U)
    (live : (U ∩ (coordinateHyperplane r : Set (V K))).Nonempty) (rn : r ≠ 0) :
    ∃ f ∈ U, f ⬝ᵥ r = 0 ∧ ∃ p : V K, f ⬝ᵥ p = 0 ∧ Live a η p := by
  let H := coordinateHyperplane r
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim r rn)
  let F (i : I) := (Submodule.span K {pts a η i}).comap H.subtype
  have proper (i) : F i ≠ ⊤ := by
    intro e
    have sub : H ≤ Submodule.span K {pts a η i} :=
      fun x hx => (show (⟨x,hx⟩ : H) ∈ F i by rw [e]; trivial)
    have h := Submodule.finrank_mono sub
    rw [dh,finrank_span_singleton (pts_nonzero prep i)] at h
    contradiction
  obtain ⟨x,hx,hxr⟩ := live
  obtain ⟨f,hf,out⟩ := (op.preimage H.subtype).avoid ⟨⟨x,hxr⟩,hx⟩ F proper
  let L := coordinateHyperplane f.val
  let P := fun i => (((LinearMap.proj i).comp (words a η)).domRestrict L).ker
  have no (i) : P i ≠ ⊤ := by
    intro eq
    have outside : pts a η i ∉ Submodule.span K {f.val} := by
      intro inside
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp inside
      have cn : c ≠ 0 := fun e => pts_nonzero prep i (hc.symm.trans (by rw [e,zero_smul]))
      exact out i (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn];rfl⟩)
    obtain ⟨p,pn,pf⟩ := separate_row _ _ outside
    have mem : p ∈ L := pf _ (Submodule.subset_span (Set.mem_singleton _))
    have van : words a η p i = 0 := (show (⟨p,mem⟩ : L) ∈ P i by rw [eq];trivial)
    exact pn (by rw [words_apply,dotProduct_comm] at van;exact van)
  obtain ⟨p,hp⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P no
  exact ⟨f.val,hf,(dotProduct_comm _ _).trans f.property,p.val,p.property,hp⟩

omit [Fintype I] in
theorem another_center (op : OpenLine K S) (hf : f ∈ S) (fn : f ≠ 0)
    (rn : r ≠ 0) (pn : p ≠ 0) (hr : f ⬝ᵥ r = 0) (hp : f ⬝ᵥ p = 0) :
    ∃ g ∈ S, g ∉ Submodule.span K {f} ∧ g ⬝ᵥ r = 0 ∧ g ⬝ᵥ p = 0 := by
  let P := coordinateHyperplane r ⊓ coordinateHyperplane p
  let L := Submodule.span K {f}
  have bad : ¬P ≤ L := by
    intro h
    have e := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane r) (coordinateHyperplane p)
    have cap := (coordinateHyperplane r ⊔ coordinateHyperplane p).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at cap
    have lim := Submodule.finrank_mono h
    unfold P L at lim
    rw [finrank_span_singleton fn] at lim
    have h1 := hyper_dim _ rn
    have h2 := hyper_dim _ pn
    omega
  have mem : f ∈ P := ⟨(dotProduct_comm _ _).trans hr,(dotProduct_comm _ _).trans hp⟩
  have hl : f ∈ L := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp bad
  obtain ⟨t,tn,good⟩ := op.line f hf y
  have hm := P.add_mem mem (P.smul_mem t hy)
  exact ⟨_,good,fun h => out ((Submodule.smul_mem_iff _ tn).mp ((L.add_mem_iff_right hl).mp h)),
    (dotProduct_comm _ _).trans hm.1,(dotProduct_comm _ _).trans hm.2⟩

theorem no_fixed_pencil [IsAlgClosed K] (G : Window a η S 3)
    (variableZ : finrank K (fullZ a η) ≤ 2) (small : finrank K D ≤ 2)
    (fixed : OftenFixed a η S D) : False := by
  have rank (r : V K) (rn : r ≠ 0) : 2 ≤ finrank K (evalAt D r).range := by
    obtain ⟨U,op,live,good⟩ := many_centers ((evalAt D r).ker.finrank_le.trans small) rn
    obtain ⟨f,hf,fr,p,fp,lp⟩ := avoid_labels G.prep op live rn
    obtain ⟨fn,fi⟩ := good f hf
    have pn : p ≠ 0 := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from by
        have low := Rank39.square_bound a
        omega)
      exact fun e => lp i (by rw [e,map_zero];rfl)
    obtain ⟨g,hg,out,gr,gp⟩ := another_center op hf fn rn pn fr fp
    obtain ⟨gn,gi⟩ := good g hg
    have := two_compatible G fixed fn gn out fi gi fr gr fp gp rn lp
    omega
  have nz (r : V K) (x : D) (e : D.subtype.flip r x = 0) : r = 0 ∨ x = 0 := by
    by_cases rn : r = 0
    · exact Or.inl rn
    have low := rank r rn
    have d := (evalAt D r).finrank_range_add_finrank_ker
    change finrank K (evalAt D r).range + finrank K (evalAt D r).ker = finrank K D at d
    have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank K (evalAt D r).ker = 0 by omega))
    exact Or.inr (inj (e.trans (map_zero _).symm))
  have lim := finrank_right_le_one_of_nonsingular_bilinear
    (K:=K) (T:=V K) (U:=D) (V:=V K) rfl D.subtype.flip nz
  obtain ⟨r,rn⟩ := exists_ne (0 : V K)
  exact (by decide : ¬ (2:ℕ) ≤ 1) ((rank _ rn).trans
    ((evalAt D r).finrank_range_le.trans lim))

end
end Length39.Three

#print axioms Length39.Three.no_fixed_pencil


/-! The projected column space has at least three dimensions on an open
subset whenever the full second conductor is nonzero. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {η f g p r : V K} {D : Submodule K (Maps K)}
variable {S : Set (V K)} {n : ℕ}

omit [Fintype I] in
theorem generic_three (small : finrank K D ≤ 3) :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧
      ∀ f ∈ U, finrank K (D.map (restrict f)) = finrank K D := by
  obtain ⟨r,rn,low⟩ : ∃ r : V K, r ≠ 0 ∧ finrank K (evalAt D r).ker ≤ 2 := by
    by_cases d : finrank K D ≤ 2
    · obtain ⟨x,hx⟩ := exists_ne (0 : V K)
      exact ⟨_,hx,(evalAt D x).ker.finrank_le.trans d⟩
    obtain ⟨F,hF,fn⟩ := D.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (show ⇑F ≠ ⇑(0 : Maps K) from
      fun e => fn (LinearMap.ext (congrFun e)))
    change F x ≠ 0 at hx
    refine ⟨x,fun h => hx (h ▸ F.map_zero),?_⟩
    have nz : (evalAt D x).range ≠ ⊥ := (evalAt D x).range.ne_bot_iff.mpr ⟨_,⟨⟨F,hF⟩,rfl⟩,hx⟩
    have pos := Submodule.one_le_finrank_iff.mpr nz
    have b := (evalAt D x).finrank_range_add_finrank_ker
    change finrank K (evalAt D x).range + finrank K (evalAt D x).ker = finrank K D at b
    omega
  obtain ⟨U,op,⟨x,hx,_⟩,ok⟩ := many_centers low rn
  refine ⟨_,op,⟨_,hx⟩,fun f hf => ?_⟩
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (ok _ hf).2]

theorem three_columns [IsAlgClosed K] (G : Window a η S 3)
    (pos : 1 ≤ finrank K (fullZ a η))
    (cost : finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η)) :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧ U ⊆ S ∧
      ∀ f ∈ U, 3 ≤ finrank K (projectedMaps a η f) := by
  let D := fullMaps a η
  change _ ≤ 3 * finrank K D at cost
  by_cases high : 3 ≤ finrank K D
  · let ι := Fin.castLEEmb high
    let u := D.subtype ∘ (Module.finBasis K D) ∘ ι
    have indep : LinearIndependent K u :=
      ((Module.finBasis K D).linearIndependent.comp ι ι.injective).map' D.subtype
        (LinearMap.ker_eq_bot.mpr D.injective_subtype)
    let E := Submodule.span K (Set.range u)
    have sub : E ≤ D := Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩;exact (Module.finBasis K D (ι x)).property)
    have d : finrank K E = 3 := (finrank_span_eq_card indep).trans (Fintype.card_fin _)
    obtain ⟨U,op,live,grow⟩ := generic_three d.le
    refine ⟨S ∩ U,G.line.inter op,meet_open _ _ G.line op G.live live,
      fun _ h => h.1, fun f hf => ?_⟩
    have h := Submodule.finrank_mono
      ((Submodule.map_mono (f:=restrict f) sub).trans (mapped_full a η f))
    rwa [grow f hf.2,d] at h
  obtain ⟨U,op,live,grow⟩ := generic_three (D:=D) ((Nat.le_of_not_ge high).trans (by decide))
  by_contra! bad
  apply no_fixed_pencil (D:=D) G (by omega) (Nat.le_of_lt_succ (Nat.lt_of_not_ge high))
  intro T top tne
  have sub : (T ∩ U) ∩ S ⊆ S := fun _ h => h.2
  obtain ⟨f,hf,small⟩ := bad _ ((top.inter op).inter G.line)
    (meet_open _ _ (top.inter op) G.line (meet_open _ _ top op tne live) G.live) sub
  refine ⟨f,⟨hf.1.1,hf.2⟩,?_⟩
  apply (Submodule.eq_of_le_of_finrank_le (mapped_full a η f) ?_).ge
  rw [grow f hf.1.2]
  exact (Nat.le_of_lt_succ small).trans (by omega : 2 ≤ finrank K D)
end
end Length39.Three
#print axioms Length39.Three.three_columns
