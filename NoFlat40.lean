module

public import LineTransfer40
public import RegularCase40

@[expose] public section

/-! At a distinguished row where the fixed quotient vanishes, two
independent centers force every second-conductor direction to be global. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f g p u : V K} {S : Set (V K)} {n : ℕ}
variable {L : Submodule K (V K)} {F : Maps K}

abbrev Extra (K I : Type*) := (I → K) × (Fin 4 → K)

def testLine (a : Square K I) (η : V K) (L : Submodule K (V K)) (F : Maps K) :
    Extra K I →ₗ[K] V K →ₗ[K] (QuotB a η × (Fin 4 → ((V K) ⧸ L))) where
  toFun z :=
    { toFun := fun v => (globalDefect a η z.1 v,fun i => L.mkQ (block a η z.1 v *ᵥ Pi.single i 1)
        - z.2 i • L.mkQ (F v))
      map_add' := by
        intro u v
        apply Prod.ext
        · exact map_add _ _ _
        funext i
        change L.mkQ (block a η z.1 (u+v) *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F (u+v)) =
          (L.mkQ (block a η z.1 u *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F u)) +
          (L.mkQ (block a η z.1 v *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F v))
        rw [map_add,add_mulVec,map_add,map_add,map_add,smul_add,add_sub_add_comm]
      map_smul' := by
        intro t u
        apply Prod.ext
        · exact map_smul _ _ _
        funext i
        change L.mkQ (block a η z.1 (t • u) *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F (t • u)) =
          t • (L.mkQ (block a η z.1 u *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F u))
        rw [map_smul,smul_mulVec,map_smul,map_smul,map_smul,smul_sub,smul_comm (z.2 i)] }
  map_add' z w := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact DFunLike.congr_fun (map_add (globalDefect a η) z.1 w.1) v
    funext i
    change L.mkQ (block a η (z.1+w.1) v *ᵥ Pi.single i 1) - (z.2 i+w.2 i) • L.mkQ (F v) =
      (L.mkQ (block a η z.1 v *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F v)) +
      (L.mkQ (block a η w.1 v *ᵥ Pi.single i 1) - w.2 i • L.mkQ (F v))
    rw [map_add,LinearMap.add_apply,add_mulVec,map_add,add_smul,add_sub_add_comm]
  map_smul' t z := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact DFunLike.congr_fun (map_smul (globalDefect a η) t z.1) v
    funext i
    change L.mkQ (block a η (t • z.1) v *ᵥ Pi.single i 1) - (t * z.2 i) • L.mkQ (F v) =
      t • (L.mkQ (block a η z.1 v *ᵥ Pi.single i 1) - z.2 i • L.mkQ (F v))
    rw [map_smul,LinearMap.smul_apply,smul_mulVec,map_smul,mul_smul,smul_sub]

abbrev liftLine (a : Square K I) (η : V K) (L : Submodule K (V K)) (F : Maps K) (f : V K) :=
  fibre (K:=K) (X:=Extra K I) (Y:=QuotB a η × (Fin 4 → ((V K) ⧸ L))) (testLine a η L F) f

abbrev lineWords (a : Square K I) (η : V K) (L : Submodule K (V K)) (F : Maps K) (f : V K) :=
  (liftLine a η L F f).map (LinearMap.fst K _ _)

theorem line_sub : lineWords a η L F f ≤ atZ a η f := by
  rintro _ ⟨z,hz,rfl⟩
  rw [← global_fibre]
  exact fun v hv => congrArg Prod.fst (hz v hv)

theorem line_at {z : I → K} (hz : z ∈ lineWords a η L F f) (hu : f ⬝ᵥ u = 0)
    (kill : L.mkQ (F u) = 0) (i : Fin 4) : block a η z u *ᵥ Pi.single i 1 ∈ L := by
  obtain ⟨⟨z,t⟩,h,rfl⟩ := hz
  have eq := congrFun (congrArg Prod.snd (h u hu)) i
  change L.mkQ (block a η z u *ᵥ Pi.single i 1) - t i • L.mkQ (F u) = 0 at eq
  rw [kill,smul_zero,sub_zero] at eq
  exact (Submodule.Quotient.mk_eq_zero L).mp eq

theorem line_intro {z : I → K} (hz : z ∈ atZ a η f) (t : Fin 4 → K)
    (ht : ∀ i, L.mkQ.comp (restrict f (High39.Last.column a η z (Pi.single i 1))) =
      t i • L.mkQ.comp (restrict f F)) :
    z ∈ lineWords a η L F f := by
  have good : (z,t) ∈ liftLine a η L F f := by
    intro v hv
    apply Prod.ext
    · exact (show z ∈ fibre (globalDefect a η) f from (global_fibre a η f).ge hz) v hv
    funext i
    change L.mkQ (block a η z v *ᵥ Pi.single i 1) - t i • L.mkQ (F v) = 0
    have act : L.mkQ (block a η z v *ᵥ Pi.single i 1) = t i • L.mkQ (F v) :=
      DFunLike.congr_fun (ht i) (⟨v,hv⟩ : coordinateHyperplane f)
    exact sub_eq_zero.mpr act
  exact ⟨(z,t),good,rfl⟩

theorem line_complete [IsAlgClosed K] (A : FlatAt a η f L)
    (many : Often (fun g => FlatAt a η g L)) (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0) :
    atZ a η f ≤ lineWords a η L F f := by
  intro z hz
  choose t ht using fun i : Fin 4 =>
    A.proportional many hF nz _ (projected_in hz (Pi.single i 1))
  exact line_intro hz t ht

theorem line_dim (hp : f ⬝ᵥ p = 0) (pn : L.mkQ (F p) ≠ 0) :
    finrank K (lineWords a η L F f) = finrank K (liftLine a η L F f) := by
  let B := liftLine a η L F f
  let P := (LinearMap.fst K (I → K) (Fin 4 → K)).domRestrict B
  have pin : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨z,t⟩,h⟩ he
    change z = 0 at he
    subst z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    have e := congrFun (congrArg Prod.snd (h p hp)) i
    change L.mkQ (block a η 0 p *ᵥ Pi.single i 1) - t i • L.mkQ (F p) = 0 at e
    rw [map_zero,LinearMap.zero_apply,zero_mulVec,map_zero,zero_sub,neg_eq_zero] at e
    exact (smul_eq_zero.mp e).resolve_right pn
  rw [lineWords,← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj pin

theorem line_lower [IsAlgClosed K] (G : Window a η S n)
    (many : Often (fun g => g ∈ S ∧ FlatAt a η g L))
    (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (fn : f ≠ 0) (hp : f ⬝ᵥ p = 0) (pn : L.mkQ (F p) ≠ 0) :
    n ≤ finrank K (lineWords a η L F f) := by
  have oft : Often (fun g => FlatAt a η g L) := by
    intro U op live
    obtain ⟨g,hg,_,B⟩ := many _ op live
    exact ⟨_,hg,B⟩
  rw [line_dim hp pn]
  apply fibre_lower (K:=K) (X:=Extra K I) (Y:=QuotB a η × (Fin 4 → ((V K) ⧸ L)))
    (testLine a η L F) _ fn
  intro U op live
  obtain ⟨g,hg,gs,B⟩ := many _ op live
  have lo := Submodule.finrank_mono (line_complete B oft hF nz)
  rw [G.dim _ gs] at lo
  exact ⟨_,hg,lo.trans (Submodule.finrank_map_le _ _)⟩

theorem choose_live [Infinite K] (prep : Prepared a η) (nz : L.mkQ.comp F ≠ 0) :
    ∃ p : V K, Live a η p ∧ L.mkQ (F p) ≠ 0 := by
  let Q := L.mkQ.comp F
  have live : {v | v ∉ Q.ker}.Nonempty := by
    by_contra bad
    apply nz
    apply LinearMap.ext
    intro v
    exact LinearMap.mem_ker.mp (by_contra fun out => bad ⟨v,out⟩)
  obtain ⟨B,hB,hb⟩ := prep.h1
  obtain ⟨r,hr⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
  have one : words a η r = 1 := (congrArg a.toCoefficients.alpha
    (congrArg Subtype.val hr)).trans hb
  let P (i : I) := ((LinearMap.proj i).comp (words a η)).ker
  have proper (i : I) : P i ≠ ⊤ := by
    intro eq
    have zero : words a η r i = 0 := (show r ∈ P i by rw [eq];trivial)
    rw [one,Pi.one_apply] at zero
    exact one_ne_zero zero
  obtain ⟨p,hp,non⟩ := (outside_open Q.ker).avoid live P proper
  exact ⟨p,non,hp⟩

theorem line_global [IsAlgClosed K] (G : Window a η S 3)
    (many : Often (fun g => g ∈ S ∧ FlatAt a η g L))
    (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (un : u ≠ 0) (kill : L.mkQ (F u) = 0) :
    3 ≤ finrank K (fullZ a η) := by
  obtain ⟨p,live,pn⟩ := choose_live G.prep nz
  have pp : p ≠ 0 := fun h => pn (by rw [h,map_zero,map_zero])
  let Q := coordinateHyperplane u ⊓ coordinateHyperplane p
  have qd : 2 ≤ finrank K Q := intersection_two un pp
  obtain ⟨f,hf,fn⟩ := Q.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have nsub : ¬ Q ≤ Submodule.span K {f} := by
    intro h
    have e := Submodule.finrank_mono h
    rw [finrank_span_singleton fn] at e
    omega
  obtain ⟨g,hg,out⟩ := Set.not_subset.mp nsub
  have gn : g ≠ 0 := fun e => out (e ▸ (Submodule.span K {f}).zero_mem)
  have fu := (dotProduct_comm _ _).trans (show u ⬝ᵥ f = 0 from hf.1)
  have gu := (dotProduct_comm _ _).trans (show u ⬝ᵥ g = 0 from hg.1)
  have fp := (dotProduct_comm _ _).trans (show p ⬝ᵥ f = 0 from hf.2)
  have gp := (dotProduct_comm _ _).trans (show p ⬝ᵥ g = 0 from hg.2)
  let N := lineWords a η L F f ⊔ lineWords a η L F g
  have prod (w : V K) (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0) :
      ∀ z ∈ N, words a η w * z ∈ B0 a η := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    exact Submodule.add_mem _ ((atZ_iff _ _ _ _).mp (line_sub hx) w fw)
      ((atZ_iff _ _ _ _).mp (line_sub hy) w gw)
  have ann (z : I → K) (hz : z ∈ N) (x : V K) (hx : x ∈ coordinateOrthogonal L) :
      x ᵥ* block a η z u = 0 := by
    obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,LinearMap.add_apply,vecMul_add]
    exact (congrArg₂ (· + ·)
      (blocked_single fun y => hx _ (line_at ht fu kill y))
      (blocked_single fun y => hx _ (line_at hw gu kill y))).trans (zero_add _)
  obtain ⟨_,_,A⟩ := many.get
  have cap := occupied G.prep N un live (prod _ fu gu) (prod _ fp gp) (coordinateOrthogonal L) ann
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,A.2.1] at cap
  have low := Nat.add_le_add (line_lower G many hF nz fn fp pn) (line_lower G many hF nz gn gp pn)
  have inter : lineWords a η L F g ⊓ lineWords a η L F f ≤ fullZ a η := by
    apply le_trans (inf_le_inf line_sub line_sub)
    rw [← global_fibre,← global_fibre,← global_ker G.prep.hη]
    exact (fibre_inf _ g _ out _ (defect_core _ _) (by
      intro v hv z hz
      exact hz _ (hv _ (Submodule.subset_span (Set.mem_singleton _))))).le
  have d := Submodule.finrank_sup_add_finrank_inf_eq (lineWords a η L F f) (lineWords a η L F g)
  rw [inf_comm] at d
  have s := Submodule.finrank_mono inter
  change finrank K N + _ = _ at d
  omega

end
end Length39.Three
#print axioms Length39.Three.line_global

/-! Full second-conductor dimension three on a flat chart gives nine
extra products beyond the three copies of the projected row space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f g p u : V K} {S : Set (V K)} {n : ℕ}
variable {L W : Submodule K (V K)} {F : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

theorem vanish_full (prep : Prepared a η) (dl : finrank K L = 1)
    (z : fullZ a η)
    (sub : ∀ v y, realize a η z v *ᵥ y ∈ L) : z = 0 := by
  by_contra non
  have xn : z.val ≠ 0 := fun e => non (Subtype.ext e)
  have inj : Function.Injective (realize a η z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have eq := beta_realize a η z u
    rw [hu,map_zero] at eq
    have e := (prep.hnz _ (words_mem _ _ u) _ (conductor_le_of_one_mem _ _ prep.h1 z.property)
      eq.symm).resolve_right xn
    exact words_injective a η prep.hη (e.trans (map_zero _).symm)
  have kill (v : V K) (s : V K) (hs : s ∈ coordinateOrthogonal L) :
      s ᵥ* realize a η z v = 0 := blocked_matrix (fun y => hs _ (sub v y))
  have bound := image_bound prep.hη (realize a η z) inj (realize_mem _ _ z)
    (coordinateOrthogonal L) kill
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,dl,
    show finrank K (V K) = 4 by simp [V]] at bound
  contradiction

theorem full_independent [IsAlgClosed K]
    (A : FlatAt a η f L) (many : Often (fun g => FlatAt a η g L))
    (prep : Prepared a η) (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (rd : Ready (a.rescale c) η J R f)
    (T : Fin 3 → fullZ a η)
    (zero : ∑ i, word a η J ((Pi.basisFun K (Fin 3)) i) * (T i).val = 0) :
    T = 0 := by
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  let b := Pi.basisFun K (Fin 3)
  let U := L.mkQ.comp (restrict f F)
  have non : U ≠ 0 := by
    intro e
    have tiny : (restrict f F).range ≤ L := by
      rintro _ ⟨v,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun e v)
    apply nz
    exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero L).mpr
      (A.all_rows many hF tiny (show F x ∈ F.range from ⟨x,rfl⟩))
  have inj : Function.Injective (U.comp P) :=
    (A.2.2 _ (mapped_full _ _ _ ⟨F,hF,rfl⟩) non).comp (fun _ _ e =>
      rows_inj J R rd.core.hR (congrArg Subtype.val e))
  have mat : ∑ i, realize a η (T i) (P (b i)).val = 0 := by
    apply a.beta_injective
    rw [map_sum,map_zero]
    simp_rw [beta_realize]
    exact zero
  funext j
  apply vanish_full prep A.2.1 (T j)
  intro x y
  let D (i : Fin 3) := High39.Last.column a η (T i).val y
  have full (i) : D i ∈ fullMaps a η := full_in (T i).property y
  choose r hr using fun i => A.proportional many hF nz (restrict f (D i))
    (mapped_full _ _ _ ⟨D i,full i,rfl⟩)
  have val (i) : L.mkQ (realize a η (T i) (P (b i)).val *ᵥ y) =
      r i • U (P (b i)) := DFunLike.congr_fun (hr i) (P (b i))
  have eq : (U.comp P) r = 0 := by
    calc
      (U.comp P) r = (U.comp P) (∑ i, r i • b i) := by
        have e := b.sum_repr r
        simp only [b,Pi.basisFun_repr] at e
        rw [e]
      _ = ∑ i, r i • U (P (b i)) := by rw [map_sum]; simp only [map_smul,LinearMap.comp_apply]
      _ = 0 := by
        simp_rw [← val]
        rw [← map_sum,← sum_mulVec,mat,zero_mulVec,map_zero]
  have hj : r j = 0 := congrFun (inj (eq.trans (map_zero _).symm)) j
  have tiny : (restrict f (D j)).range ≤ L := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero L).mp
    have h := DFunLike.congr_fun (hr j) v
    rw [hj,zero_smul,LinearMap.zero_apply] at h
    exact h
  exact A.all_rows many (full j) tiny (show D j x ∈ (D j).range from ⟨x,rfl⟩)

theorem full_word_in (all : ∀ D ∈ fullMaps a η, D u ∈ L)
    (orth : ∀ s ∈ W, ∀ x ∈ L, s ⬝ᵥ x = 0)
    (z : fullZ a η) : words a η u * z.val ∈ fixedCode (a.rescale c) η W := by
  change words a η u * z.val ∈ fixedCode a η W
  refine ⟨realize a η z u,⟨realize_mem a η z u,?_⟩,beta_realize a η z u⟩
  apply (Submodule.mem_iInf _).mpr
  intro s
  change s.val ᵥ* realize a η z u = 0
  apply blocked_matrix
  intro y
  rw [dotProduct_comm]
  exact orth s.val s.property _ (all _ (full_in z.property y))

theorem nine_extra [IsAlgClosed K]
    (A : FlatAt a η f L) (many : Often (fun g => FlatAt a η g L))
    (prep : Prepared a η) (hF : F ∈ fullMaps a η) (nz : L.mkQ.comp F ≠ 0)
    (rd : Ready (a.rescale c) η J R f) (dim : 3 ≤ finrank K (fullZ a η))
    (un : u ≠ 0) (kill : L.mkQ (F u) = 0)
    (orth : ∀ s ∈ W, ∀ x ∈ L, s ⬝ᵥ x = 0) :
    9 ≤ finrank K (M3 (a.rescale c) η J * fixedCode (a.rescale c) η W) := by
  let b := Pi.basisFun K (Fin 3)
  let B := a.rescale c
  let T : (Fin 3 → fullZ a η) →ₗ[K] I → K :=
    ∑ i, (LinearMap.mulLeft K (word B η J (b i))).comp
      ((LinearMap.mulLeft K (words a η u)).comp ((fullZ a η).subtype.comp (LinearMap.proj i)))
  have formula (z : Fin 3 → fullZ a η) : T z =
      ∑ i, word B η J (b i) * (words a η u * (z i).val) := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  have sub : T.range ≤ M3 B η J * fixedCode B η W := by
    rintro _ ⟨z,rfl⟩
    rw [formula]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mul_mem_mul (show word B η J (b i) ∈ M3 B η J from ⟨_,rfl⟩)
      (full_word_in (A.special many hF nz kill) orth _)
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have h : coordinateScale c (T z) = words a η u * ∑ i, word a η J (b i) * (z i).val := by
      rw [formula,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change coordinateScale c (words B η ((b i) ᵥ* J) * _) =
        words a η u * (words a η ((b i) ᵥ* J) * _)
      rw [← rescale_product a η c ((b i) ᵥ* J)]
      funext k
      simp only [Pi.mul_apply,coordinateScale_apply,B]
      ring
    rw [hz,map_zero] at h
    have mem : ∑ i, word a η J (b i) * (z i).val ∈ B0 a η := by
      apply Submodule.sum_mem
      intro i _
      exact (fullZ_iff _ _ prep.hη _).mp (z i).property ((b i) ᵥ* J)
    have non : words a η u ≠ 0 :=
      fun e => un (words_injective _ _ prep.hη (e.trans (map_zero _).symm))
    exact full_independent A many prep hF nz rd z
      ((prep.hnz _ (words_mem _ _ _) _ mem h.symm).resolve_left non)
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
  exact (show 9 ≤ 3 * finrank K (fullZ a η) by omega).trans le

end
end Length39.Three
#print axioms Length39.Three.nine_extra

/-! Complete the fixed-row branch and isolate the surjective evaluation
case. No gluing or classification of plane curves is required. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {S : Set (V K)}
variable {L : Submodule K (V K)} {J : Chart K} {R : Test K} {c : I → Kˣ}

structure FlatChart (a : Square K I) (η f : V K) (L : Submodule K (V K)) : Prop where
  flat : FlatAt a η f L
  chart : ∃ c J R, Ready (a.rescale c) η J R f ∧
    4 ≤ finrank K (projected (a.rescale c) η J) ∧
    finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 20 ∧
    ∃ W : Submodule K (V K),
      (∀ C ∈ projected (a.rescale c) η J, ∀ v, v ᵥ* C ∈ W) ∧
      (∀ s ∈ W, ∀ x ∈ L, s ⬝ᵥ x = 0)

theorem no_flat (A : Data a η S 3) (pos : 1 ≤ finrank K (fullZ a η))
    (big : 2 ≤ finrank K (fullMaps a η))
    (dense : Often (fun f => f ∈ S ∧ ∃ L, FlatChart a η f L)) : False := by
  obtain ⟨f,_,L,B⟩ := dense.get
  obtain ⟨v,vn,Q,_,_,same⟩ := B.flat.choose_line big
  have many : Often (fun f => f ∈ S ∧ FlatChart a η f Q.range) := by
    intro U op ne
    obtain ⟨g,hg,avoid,gs,M,C⟩ := dense.avoid vn U op ne
    exact ⟨_,hg,gs,(same g avoid _ C.flat) ▸ C⟩
  have weak : Often (fun f => f ∈ S ∧ FlatAt a η f Q.range) := by
    intro U op ne
    obtain ⟨g,hg,gs,C⟩ := many U op ne
    exact ⟨_,hg,gs,C.flat⟩
  have oft : Often (fun f => FlatAt a η f Q.range) := by
    intro U op ne
    obtain ⟨g,hg,_,C⟩ := many U op ne
    exact ⟨_,hg,C.flat⟩
  obtain ⟨g,_,G⟩ := many.get
  obtain ⟨F,hF,nz⟩ := full_outside A.win.prep pos G.flat.2.1
  obtain ⟨u,un,kill⟩ := quotient_kernel F G.flat.2.1
  have dim := line_global A.win weak hF nz un kill
  obtain ⟨c,J,R,rd,b,low,W,rows,orth⟩ := G.chart
  have growth := nine_extra G.flat oft A.win.prep hF nz rd dim un kill orth
  have cap := product_space _ _ _ _ rd.core W rows
  omega

theorem regular_or_flat [CharZero K] (rect : RectBound K 3 33)
    (fn : f ≠ 0) (G : Good (a.rescale c) η J R f 3) (loss : no_plane (a.rescale c) η J)
    (high : 3 ≤ finrank K (projectedMaps a η f))
    (short : finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 20)
    (one : finrank K (Rank344.D (a.rescale c) η) ≤ 1) :
    Regular (a.rescale c) η J R f ∨ ∃ L, FlatChart a η f L := by
  have b := le_antisymm ((column_limits rect fn G high).2 short)
    (above_small rect G loss short)
  obtain ⟨d,cap,full|⟨u,du,sub⟩⟩ := normal_or_full rect G loss short b
  · exact Or.inl ⟨G,fn,loss,b,d,one,by omega,full⟩
  obtain ⟨L,dl,reg,ann⟩ := flat_extract fn G cap u du sub
  let E := chartEval (a.rescale c) η J
  refine Or.inr ⟨L,⟨fn,dl,reg⟩,c,J,R,G.rd,b.ge,short,(E u).range,?_,?_⟩
  · exact fun C hc v => sub v ⟨⟨C,hc⟩,rfl⟩
  · exact fun s hs x hx => ann u hx s hs

theorem regular_of_short [CharZero K] (rect : RectBound K 3 33)
    (A : Data a η S 3) (pos : 1 ≤ finrank K (fullZ a η))
    (dim : finrank K (fullZ a η) ≤ 3)
    (count : finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η))
    (dense : Often (fun f => f ∈ S ∧ 3 ≤ finrank K (projectedMaps a η f) ∧
      ∃ c J R, Good (a.rescale c) η J R f 3 ∧ no_plane (a.rescale c) η J ∧
        finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 20 ∧
        finrank K (Rank344.D (a.rescale c) η) ≤ 1)) :
    RegularCase a η S := by
  refine ⟨A,pos,dim,count,?_⟩
  intro T op live
  by_contra bad
  apply no_flat A pos (by omega)
  intro U u l
  obtain ⟨g,⟨gt,gu⟩,gs,high,c,J,R,G,loss,low,one⟩ := dense _
    (op.inter u) (meet_open _ _ op u live l)
  have fn := (A.win.center _ gs).1
  exact ⟨g,gu,gs,(regular_or_flat rect fn G loss high low one).resolve_left
    (fun reg => bad ⟨g,⟨gt,gs⟩,high,c,J,R,reg⟩)⟩

end
end Length39.Three
#print axioms Length39.Three.regular_of_short
