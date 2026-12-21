module

public import NullPlane40
public import MovingChart40

@[expose] public section

/-! A large subspace of the fifteen-dimensional quiet space gains at least three dimensions. -/
namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four

theorem gain [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (base : B0 a η ≤ L) (silent : L ≤ quiet a η)
    (dim : finrank K L = 15) {D : Submodule K (I → K)} (inc : D ≤ L)
    (big : 11 ≤ finrank K (conductor D (Rank344.M a η))) :
    finrank K (conductor D (Rank344.M a η)) + 3 ≤
      finrank K (Rank344.M a η * conductor D (Rank344.M a η)) := by
  by_contra! bad
  let M := Rank344.M a η
  let E := M * conductor D M
  have sub : E ≤ L := (mul_conductor_le M D).trans inc
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let w := fun c : C => finrank K (coordinateRestriction M c.val).range - 1
  let G := fun c : C => if w c = 0 ∧ coordinateSection K E c.val ≠ ⊥ then c.val else ∅
  have part (c : C) (i : I) (hi : i ∈ G c) :
      G c = c.val ∧ High39.Last.Class a η c.val ∧ coordinateSection K E c.val ≠ ⊥ := by
    dsimp only [G] at hi ⊢
    split <;> rename_i h
    · have bound := h.1
      unfold w at bound
      exact ⟨rfl,class_of_rank p.h1 (Nat.sub_eq_zero_iff_le.mp bound),h.2⟩
    · rw [if_neg h] at hi
      exact False.elim hi
  have dis : Pairwise (fun c d => Disjoint (G c) (G d)) := by
    have inc (c : C) : G c ⊆ c.val := fun i hi => (part c i hi).1.le hi
    exact fun c d h => (coordinateBlocks_pairwise_disjoint E h).mono (inc c) (inc d)
  have rank (c : C) (i : I) (hi : i ∈ G c) : (a.U i).rank ≤ 1 := by
    obtain ⟨eq,same,nz⟩ := part c i hi
    exact ordinary_rank i (eq.le hi) p hr (sub.trans silent) same nz
  have size (c : C) : (G c).ncard ≤ 2 * finrank K (coordinateSection K E (G c)) := by
    rcases (G c).eq_empty_or_nonempty with empty|⟨i,hi⟩
    · rw [empty,Set.ncard_empty];omega
    obtain ⟨eq,same,nz⟩ := part c i hi
    obtain ⟨pn,col⟩ := ordinary p hr same (sub.trans silent) nz i (eq.le hi)
    rw [eq]
    exact (line_two a rect p.hn hr.le _ _ (finrank_span_singleton pn) col).trans
      (Nat.mul_le_mul_left 2 (Submodule.one_le_finrank_iff.mpr nz))
  have cap := crossed_sum p base sub G dis rank size
  have cost := saturated_total_connectivity_cost M D p.h1
  change (∑ c : C, w c) ≤ finrank K E - finrank K (conductor D M) at cost
  have high := Submodule.finrank_mono sub
  have lb := Submodule.finrank_mono (show conductor D M ≤ E from le_mul_of_one_mem _ _ p.h1)
  change 11 ≤ finrank K (conductor D M) at big
  change finrank K E < finrank K (conductor D M) + 3 at bad
  have charge (b : ℕ) (lim : finrank K L ≤ 12 + b) :
      finrank K E ≤ (∑ c, finrank K (coordinateSection K E (G c))) +
        b * (∑ c : C, w c) := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases yes : w c = 0 ∧ coordinateSection K E c.val ≠ ⊥
    · rw [show G c = c.val from if_pos yes]
      exact Nat.le_add_right _ _
    by_cases nz : coordinateSection K E c.val = ⊥
    · rw [nz,finrank_bot];omega
    have pos : 1 ≤ w c := Nat.one_le_iff_ne_zero.mpr (fun e => yes ⟨e,nz⟩)
    have d : finrank K (coordinateRestriction M c.val).range ≤ 3 := by
      obtain ⟨_,i,rfl⟩ := c
      exact (saturated_component_restriction_finrank_le M D p.h1 i).trans (by
        change finrank K E - finrank K (conductor D M) + 1 ≤ 3
        omega)
    have lo := section_bound p base sub c.val d
    have mul := Nat.mul_le_mul_left b pos
    omega
  have := charge 3 (by omega)
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four


theorem connected [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η)
    (dim : finrank K (quiet a η) = 15)
    (dy : finrank K (conductor (quiet a η) (Rank344.M a η)) = 12)
    (eq : Rank344.M a η * conductor (quiet a η) (Rank344.M a η) = quiet a η)
    (i j : I) : j ∈ coordinateComponent (quiet a η) i := by
  classical
  let M := Rank344.M a η
  let L := quiet a η
  let E := M * conductor L M
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let w := fun c : C => finrank K (coordinateRestriction M c.val).range - 1
  have he : E = L := eq
  have low (c : C) : 1 ≤ w c := by
    obtain ⟨_,k,rfl⟩ := c
    change 1 ≤ finrank K (coordinateRestriction (Rank344.M a η) (coordinateComponent E k)).range - 1
    rw [he]
    unfold L
    by_contra! bad
    exact DualGrowth.no_point_block rect p hr tr (base_quiet p) le_rfl k
      (class_of_rank p.h1 (by omega))
  have cost := saturated_total_connectivity_cost M L p.h1
  change (∑ c : C, w c) ≤ finrank K E - finrank K (conductor L M) at cost
  rw [he,show finrank K L = 15 from dim,show finrank K (conductor L M) = 12 from dy] at cost
  rw [← show E = quiet a η from eq]
  by_contra bad
  let x : C := ⟨_,i,rfl⟩
  let y : C := ⟨_,j,rfl⟩
  have ne : x ≠ y := fun e => bad ((show coordinateComponent E i = coordinateComponent E j from
    congrArg Subtype.val e).symm ▸ mem_coordinateComponent_self E j)
  have high (c : C) : w c ≤ 2 := by
    obtain ⟨d,dc⟩ : ∃ d : C, d ≠ c := by
      by_cases e : x = c
      · exact ⟨y,fun h => ne (e.trans h.symm)⟩
      exact ⟨x,e⟩
    have h := Finset.single_le_sum (f:=w) (s:=Finset.univ.erase c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨dc,Finset.mem_univ d⟩)
    have u := Finset.sum_erase_add Finset.univ w (Finset.mem_univ c)
    have := low d
    omega
  have small : finrank K E ≤ 3 * ∑ c : C, w c := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have hi := high c
    have d : finrank K (coordinateRestriction M c.val).range ≤ 3 := by unfold w at hi; omega
    have b := section_bound p (base_quiet p) he.le c.val d
    have := low c
    change finrank K L = 15 at dim
    change finrank K (coordinateSection K E c.val) + 12 ≤ finrank K L at b
    omega
  rw [he,show finrank K L = 15 from dim] at small
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four


variable {M Y : Submodule K (I → K)}
abbrev kick (Y : Submodule K (I → K)) (m : I → K) :=
  (Y.mkQ.comp (LinearMap.mulLeft K m)).domRestrict Y

abbrev growBy (Y : Submodule K (I → K)) (m : I → K) :=
  Y ⊔ Y.map (LinearMap.mulLeft K m)


theorem grow_size (Y : Submodule K (I → K)) (m : I → K) :
    finrank K (growBy Y m) = finrank K (kick Y m).range + finrank K Y := by
  have h := count_kernel Y.mkQ (growBy Y m)
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (show Y ≤ growBy Y m from le_sup_left)] at h
  have eq : (growBy Y m).map Y.mkQ = (kick Y m).range := by
    have z : Y.map Y.mkQ = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero Y).mpr hx
    unfold growBy kick
    rw [Submodule.map_sup,LinearMap.range_domRestrict,← Submodule.map_comp,
      z,bot_sup_eq]
  rwa [eq,eq_comm] at h

omit [Fintype I] in
theorem blast (P : Submodule K (I → K))
    (out : ¬ M * Y ≤ P) : ∃ m ∈ M, ∃ y : Y, m * y.val ∉ P := by
  rw [Submodule.mul_le] at out
  push Not at out
  obtain ⟨m,hm,y,hy,h⟩ := out
  exact ⟨m,hm,⟨y,hy⟩,h⟩

omit [Fintype I] in
theorem kick_mem {x : Y} {m n : I → K} (h : kick Y n x ∈ (kick Y m).range) :
    n * x.val ∈ growBy Y m := by
  obtain ⟨y,hy⟩ := h
  have hy' : n * x.val - m * y.val ∈ Y := (Submodule.Quotient.mk_eq_zero Y).mp (by
    change Y.mkQ _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hy.symm)
  exact Submodule.mem_sup.mpr ⟨_,hy',_,⟨y.val,y.property,rfl⟩,sub_add_cancel _ _⟩

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four


variable {M Y : Submodule K (I → K)}

theorem two_kick [Infinite K] (dy : finrank K Y = 12)
    (dl : finrank K (M * Y) = 15) (stop : finrank K (conductor Y M) ≤ 10) :
    ∃ m ∈ M, 2 ≤ finrank K (kick Y m).range := by
  by_contra! h
  obtain ⟨m,hm,y,out⟩ := blast (Y:=Y) Y (M:=M) (fun e => by
    have := Submodule.finrank_mono e
    omega)
  have nz : kick Y m y ≠ 0 := fun e => out ((Submodule.Quotient.mk_eq_zero Y).mp e)
  have pos := Submodule.one_le_finrank_iff.mpr
    (show (kick Y m).range ≠ ⊥ from (Submodule.ne_bot_iff _).mpr ⟨_,⟨y,rfl⟩,nz⟩)
  have small := h m hm
  obtain ⟨p,hp,z,off⟩ := blast (Y:=Y) (growBy Y m) (M:=M) (fun e => by
    have := Submodule.finrank_mono e
    have := grow_size Y m
    omega)
  have sub : (kick Y m).ker.map Y.subtype ≤ conductor Y M := by
    rintro _ ⟨x,hx,rfl⟩
    have line (n : I → K) (hn : n ∈ M) (ne : kick Y n x ≠ 0) :
        n * z.val ∈ growBy Y m := by
      have inM : kick Y n x ∈ (kick Y m).range := by
        apply Small.tangent _ _ _ x hx
        intro t
        have eq : kick Y n - t • kick Y m = kick Y (n - t • m) := by
          apply LinearMap.ext
          intro u
          change Y.mkQ (n * u.val) - t • Y.mkQ (m * u.val) = Y.mkQ ((n - t • m) * u.val)
          rw [sub_mul,smul_mul_assoc,map_sub,map_smul]
        rw [eq]
        exact (Nat.le_of_lt_succ (h _ (M.sub_mem hn (M.smul_mem t hm)))).trans pos
      have eq := Submodule.eq_of_le_of_finrank_le
        (show Submodule.span K {kick Y n x} ≤ (kick Y n).range from
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x,rfl⟩))
        ((Nat.le_of_lt_succ (h n hn)).trans_eq (finrank_span_singleton ne).symm)
      apply kick_mem
      exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr inM)) (eq.ge ⟨z,rfl⟩)
    have ep : kick Y p x = 0 := by_contra (fun e => off (line p hp e))
    apply mem_conductor.mpr
    intro n hn
    change n * x.val ∈ Y
    by_contra bad
    have ne : kick Y n x ≠ 0 := fun e => bad ((Submodule.Quotient.mk_eq_zero Y).mp e)
    have ne' : kick Y (p+n) x ≠ 0 := by
      change Y.mkQ ((p+n) * x.val) ≠ 0
      change Y.mkQ (p * x.val) = 0 at ep
      rw [add_mul,map_add,ep,zero_add]
      exact ne
    have g := line (p+n) (M.add_mem hp hn) ne'
    rw [add_mul] at g
    exact off (((growBy Y m).add_mem_iff_left (line n hn ne)).mp g)
  have hi := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at hi
  have := (kick Y m).finrank_range_add_finrank_ker
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four


variable {M Y : Submodule K (I → K)}

theorem add_column (P L H : Submodule K (I → K)) (m : I → K)
    (inc : H ≤ L) (stay : ∀ x ∈ H, m * x ∈ P) :
    finrank K (P ⊔ L.map (LinearMap.mulLeft K m) : Submodule K (I → K)) + finrank K H ≤ finrank K P + finrank K L := by
  let T := LinearMap.mulLeft K m
  have b := Submodule.finrank_sup_add_finrank_inf_eq P (L.map T)
  have d := count_kernel T L
  have h := count_kernel T H
  have k := Submodule.finrank_mono (inf_le_inf_right T.ker inc)
  have low : H.map T ≤ P ⊓ L.map T := by
    refine le_inf ?_ (Submodule.map_mono inc)
    rintro _ ⟨x,hx,rfl⟩
    exact stay _ hx
  have := Submodule.finrank_mono low
  change finrank K (P ⊔ L.map T : Submodule K (I → K)) + finrank K H ≤ finrank K P + finrank K L
  omega

theorem nineteen [Infinite K] (one : 1 ∈ M) (dy : finrank K Y = 12)
    (eq : M * Y = L) (dl : finrank K L = 15)
    (stop : finrank K (conductor Y M) ≤ 10) : finrank K (M * L) ≤ 19 := by
  obtain ⟨m,hm,high⟩ := two_kick dy (show finrank K (M * Y) = 15 by rw [eq,dl]) stop
  let P := growBy Y m
  have py : Y ≤ P := le_sup_left
  have inside (n : I → K) (hn : n ∈ M) : Y.map (LinearMap.mulLeft K n) ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact eq.le (Submodule.mul_mem_mul hn hx)
  have pl : P ≤ L := sup_le ((le_mul_of_one_mem _ _ one).trans eq.le) (inside m hm)
  have large : 14 ≤ finrank K P := by unfold P;rw [grow_size,dy];omega
  obtain ⟨n,hn,full⟩ : ∃ n ∈ M, P ⊔ Y.map (LinearMap.mulLeft K n) = L := by
    by_cases all : M * Y ≤ P
    · exact ⟨m,hm,le_antisymm (sup_le pl (inside m hm)) ((eq.ge.trans all).trans le_sup_left)⟩
    obtain ⟨n,hn,z,out⟩ := blast P all
    refine ⟨n,hn,Submodule.eq_of_le_of_finrank_le (sup_le pl (inside n hn)) ?_⟩
    have lt : P < P ⊔ Y.map (LinearMap.mulLeft K n) :=
      lt_of_le_not_ge le_sup_left (fun e => out ((le_sup_right.trans e) ⟨_,z.property,rfl⟩))
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  let U := growBy L m
  have lu : L ≤ U := le_sup_left
  have stay (u : I → K) (hu : u ∈ M) (x : I → K) (hx : x ∈ P) : u * x ∈ U := by
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    change u * (y + m * z) ∈ U
    rw [mul_add,mul_left_comm u m]
    exact Submodule.mem_sup.mpr ⟨_,eq.le (Submodule.mul_mem_mul hu hy),_,
      ⟨_,eq.le (Submodule.mul_mem_mul hu hz),rfl⟩,rfl⟩
  have low : M * L ≤ U ⊔ L.map (LinearMap.mulLeft K n) := by
    apply Submodule.mul_le.mpr
    intro u hu x hx
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (full.ge hx)
    change u * (y + n * z) ∈ _
    rw [mul_add,mul_left_comm u n]
    exact Submodule.mem_sup.mpr ⟨_,stay u hu y hy,_,⟨_,eq.le (Submodule.mul_mem_mul hu hz),rfl⟩,rfl⟩
  have b : finrank K U + finrank K Y ≤ finrank K L + finrank K L :=
    add_column L L Y m (py.trans pl) (fun _ hx => eq.le (Submodule.mul_mem_mul hm hx))
  have c := add_column U L P n pl (stay n hn)
  have := Submodule.finrank_mono low
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical
open Length39.Four


variable {M Y : Submodule K (I → K)}

theorem silent (p : Prepared a η) : Rank344.M a η * quiet a η ≤ (gammaOut a).ker := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨B,hB,rfl⟩ y hy
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η p.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  exact quiet_iff.mp hy w

theorem square_bound [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η)
    (cap : finrank K (quiet a η) ≤ 15)
    (big : 12 ≤ finrank K (conductor (quiet a η) (Rank344.M a η))) :
    finrank K (Rank344.M a η * Rank344.M a η) ≤ 8 := by
  let M := Rank344.M a η
  let L := quiet a η
  let Y := conductor L M
  have h : Y ≤ L := conductor_le_of_one_mem _ _ p.h1
  have prod : M * Y ≤ L := mul_conductor_le M L
  change 12 ≤ finrank K Y at big
  change finrank K L ≤ 15 at cap
  have dl : finrank K L = 15 := by
    by_contra ne
    exact no_quiet_two rect p hr (base_quiet p) le_rfl tr (cap.trans (by decide))
      (show finrank K L ≤ finrank K Y + 2 by omega)
  have gr : finrank K Y + 3 ≤ finrank K (M * Y) :=
    gain rect p hr (base_quiet p) le_rfl dl le_rfl ((by decide : 11 ≤ 12).trans big)
  have hi := Submodule.finrank_mono prod
  have dy : finrank K Y = 12 := by omega
  have eql : M * Y = L := Submodule.eq_of_le_of_finrank_le prod (by omega)
  have stop : finrank K (conductor Y M) ≤ 10 := by
    by_contra! bad
    have g : finrank K (conductor Y M) + 3 ≤ finrank K (M * conductor Y M) :=
      gain rect p hr (base_quiet p) le_rfl dl h bad
    have t := Submodule.finrank_mono (mul_conductor_le M Y)
    omega
  let X := M * L
  have up : finrank K X ≤ 19 := nineteen p.h1 dy eql dl stop
  let D := M * M
  have one : 1 ∈ D := by simpa using Submodule.mul_mem_mul p.h1 p.h1
  have eq : D * Y = X := by unfold X D;rw [mul_assoc,eql]
  have sy := (mul_le_iff_le_conductor D Y X).mp eq.le
  have sat : D * conductor X D = X := by
    refine le_antisymm (mul_conductor_le D X) (eq.ge.trans ?_)
    exact Submodule.mul_le.mpr (fun _ hu _ hz => Submodule.mul_mem_mul hu (sy hz))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let G := coordinateComponent X i
  have stable (x : I → K) (hx : x ∈ L) : coordinateProjection K G x ∈ L := by
    apply quiet_iff.mpr
    intro r
    change gammaOut a (words a η r * coordinateProjection K G x) = 0
    have e : words a η r * coordinateProjection K G x =
        coordinateProjection K G (words a η r * x) := by
      funext j;by_cases hj : j ∈ G <;> simp [hj]
    rw [e]
    exact silent p (coordinateComponent_stable X i _
      (Submodule.mul_mem_mul (words_mem _ _ r) hx))
  have all (j : I) : j ∈ G := coordinateComponent_subset L i G stable
    (mem_coordinateComponent_self X i) (connected rect p hr tr dl dy eql i j)
  have inj : Function.Injective (coordinateRestriction D G) := by
    intro x y e
    exact Subtype.ext (funext (fun j => congrFun e ⟨j,all j⟩))
  have lo := Submodule.finrank_mono sy
  have bd := saturated_component_restriction_finrank_le D X one i
  rw [sat,LinearMap.finrank_range_of_inj inj] at bd
  change finrank K D ≤ 8
  omega

end
end Length39.Null
