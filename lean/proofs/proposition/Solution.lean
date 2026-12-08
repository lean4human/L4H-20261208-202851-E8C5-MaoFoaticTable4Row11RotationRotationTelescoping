-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open Equiv Equiv.Perm
open D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour (rotation foatic)
open D5.S3.Combinatorics.ArrowWilfDefs (IsLtrMax hat)

private theorem l4hMaoRow11Word {n : ℕ} (p : Perm (Fin (n + 1))) :
    l4hMaoRow11FoataWord p = List.ofFn (fun i => foataForward p i) := by
  have hmax :
      ((Finset.univ.filter (l4hMaoRow11CycleMax p)).sort (· ≤ ·)) = cycleMaxima p := by
    unfold cycleMaxima
    congr 1
    ext x
    simp [l4hMaoRow11CycleMax, IsCycleMax]
  have hword : l4hMaoRow11FoataWord p = canonicalWord p := by
    unfold l4hMaoRow11FoataWord canonicalWord
    rw [hmax]
    rfl
  rw [hword]
  apply List.ext_getElem
  · simp [length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem l4hMaoRow11RotateWord {n : ℕ} (w : Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse.map Fin.rev =
      List.ofFn (fun i => rotation w i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change (w ⟨n + 1 - 1 - i, _⟩).rev = (w ((⟨i, _⟩ : Fin (n + 1)).rev)).rev
    apply congrArg (fun k : Fin (n + 1) => (w k).rev)
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem l4hMaoRow11ForwardIff {n : ℕ} (p u : Perm (Fin (n + 1))) :
    l4hMaoRow11FoataWord u = (l4hMaoRow11FoataWord p).reverse.map Fin.rev ↔
      u = foataInverse (rotation (foataForward p)) := by
  rw [l4hMaoRow11Word, l4hMaoRow11Word, l4hMaoRow11RotateWord]
  constructor
  · intro h
    have hword : foataForward u = rotation (foataForward p) :=
      Equiv.ext (congrFun (List.ofFn_injective h))
    rw [← hword, foataInverse_foataForward]
  · rintro rfl
    rw [foataForward_foataInverse]

private theorem l4hMaoRow11RecordMax (w : List ℕ) (i j : ℕ) (hj : j ≤ i) :
    w.getD j 0 ≤ w.getD (Nat.findGreatest (IsLtrMax w) i) 0 := by
  induction i generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp
  | succ i ih =>
    rw [Nat.findGreatest_succ]
    split
    · rename_i hrecord
      rcases lt_or_eq_of_le hj with h | rfl
      · exact (hrecord j h).le
      · exact le_rfl
    · rename_i hrecord
      by_cases h : j ≤ i
      · exact ih j h
      · have hlast : j = i + 1 := by omega
        subst j
        obtain ⟨k, hk, hval⟩ : ∃ k, k < i + 1 ∧ w.getD (i + 1) 0 ≤ w.getD k 0 := by
          simpa [IsLtrMax, not_forall, not_lt] using hrecord
        exact hval.trans (ih k (by omega))

private theorem l4hMaoRow11GetD {n : ℕ} (w : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (oneLine w).getD i.val 0 = label (w i) := by
  rw [List.getD_eq_getElem _ 0 (by simpa [oneLine] using i.isLt)]
  simp only [oneLine, List.getElem_ofFn]

private theorem l4hMaoRow11Hat {n : ℕ} (w : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    label (foataInverse w (w i)) < label (w i) ↔
      i.val + 1 < (oneLine w).length ∧
        (oneLine w).getD (i.val + 1) 0 < (oneLine w).getD i.val 0 := by
  have hi : i.val < (oneLine w).length := by simpa [oneLine] using i.isLt
  have hi' : (oneLine w).idxOf (label (w i)) = i.val := by
    rw [← l4hMaoRow11GetD, List.getD_eq_getElem _ 0 hi]
    exact (oneLine_nodup w).idxOf_getElem _ hi
  rw [foataInverse_apply, label_inverseAt, hat]
  rw [hi', ← l4hMaoRow11GetD w i]
  split
  · rename_i h
    exact ⟨fun hd => ⟨h.1, hd⟩, And.right⟩
  · rename_i h
    constructor
    · exact fun hd => False.elim ((not_lt_of_ge (l4hMaoRow11RecordMax _ _ _ le_rfl)) hd)
    · intro hd
      exact False.elim (h ⟨hd.1, fun hrecord => (not_lt_of_gt hd.2) (hrecord _ (by omega))⟩)

private def l4hMaoRow11AntiExc {n : ℕ} (p : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p i < i)

private def l4hMaoRow11Desc {n : ℕ} (w : Perm (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i.succ < w i.castSucc)

private theorem l4hMaoRow11DescentIff {n : ℕ} (w : Perm (Fin (n + 1))) (i : Fin n) :
    i ∈ l4hMaoRow11Desc w ↔ w i.castSucc ∈ l4hMaoRow11AntiExc (foataInverse w) := by
  have hi : i.succ.val < (oneLine w).length := by simp [oneLine]
  have h := l4hMaoRow11Hat w i.castSucc
  simp only [show i.castSucc.val + 1 = i.succ.val from rfl, hi, true_and,
    l4hMaoRow11GetD, label_strictMono.lt_iff_lt] at h
  simpa [l4hMaoRow11Desc, l4hMaoRow11AntiExc] using h.symm

/-- Mao's Lemma 5.2, using the inverse record-cut construction. -/
private theorem l4hMaoRow11AntiExcOfInverse {n : ℕ} (w : Perm (Fin (n + 1))) :
    (l4hMaoRow11AntiExc (foataInverse w)).card = (l4hMaoRow11Desc w).card := by
  symm
  refine Finset.card_bij (fun i _ => w i.castSucc) (fun i h => (l4hMaoRow11DescentIff w i).mp h)
    (fun i _ j _ h => Fin.castSucc_injective _ (w.injective h)) ?_
  intro x hx
  let i := w.symm x
  have hwi : w i = x := w.apply_symm_apply x
  have hlast : i ≠ Fin.last n := by
    intro hi
    have hd : foataInverse w (w i) < w i := by
      simpa [hwi, l4hMaoRow11AntiExc] using hx
    have hnext := ((l4hMaoRow11Hat w i).mp (label_strictMono hd)).1
    simp [hi, oneLine] at hnext
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hlast
  have hwj : w j.castSucc = x := hj ▸ hwi
  exact ⟨j, (l4hMaoRow11DescentIff w j).mpr (hwj ▸ hx), hwj⟩

/-- Reverse-complementing the word preserves descents. -/
private theorem l4hMaoRow11DescRotation {n : ℕ} (w : Perm (Fin (n + 1))) :
    (l4hMaoRow11Desc (rotation w)).card = (l4hMaoRow11Desc w).card := by
  refine Finset.card_equiv Fin.revPerm (fun i => ?_)
  simp only [l4hMaoRow11Desc, Finset.mem_filter, Finset.mem_univ, true_and]
  change (w i.succ.rev).rev < (w i.castSucc.rev).rev ↔ w i.rev.succ < w i.rev.castSucc
  rw [Fin.rev_lt_rev, Fin.rev_succ, Fin.rev_castSucc]

/-- The rotation in Mao's Lemma 5.1 exchanges excedances and antiexcedances. -/
private theorem l4hMaoRow11ExcRotation {n : ℕ} (p : Perm (Fin n)) :
    l4hMaoRow11Exc (l4hMaoRow11Rotation p) = (l4hMaoRow11AntiExc p).card := by
  unfold l4hMaoRow11Exc
  congr 1
  refine Finset.card_equiv Fin.revPerm (fun i => ?_)
  simp only [l4hMaoRow11AntiExc, Finset.mem_filter, Finset.mem_univ, true_and]
  change i < (p i.rev).rev ↔ p i.rev < i.rev
  nth_rw 1 [← Fin.rev_rev i]
  rw [Fin.rev_lt_rev]

private theorem l4hMaoRow11Partition {n : ℕ} (p : Perm (Fin n)) :
    l4hMaoRow11Wexc p + ((l4hMaoRow11AntiExc p).card : ℤ) = (n : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i ≤ p i)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
  unfold l4hMaoRow11Wexc l4hMaoRow11AntiExc
  exact_mod_cast h

theorem wishpool_solution : wishpool_target_prop := by
  intro n p u h
  cases n with
  | zero =>
    simp [l4hMaoRow11Wexc, l4hMaoRow11Exc]
  | succ n =>
    have hu := (l4hMaoRow11ForwardIff p u).mp h
    have hanti : (l4hMaoRow11AntiExc u).card = (l4hMaoRow11AntiExc p).card := by
      calc
        _ = (l4hMaoRow11Desc (rotation (foataForward p))).card := by
          rw [hu, l4hMaoRow11AntiExcOfInverse]
        _ = (l4hMaoRow11Desc (foataForward p)).card := l4hMaoRow11DescRotation _
        _ = _ := by
          rw [← l4hMaoRow11AntiExcOfInverse, foataInverse_foataForward]
    rw [l4hMaoRow11ExcRotation, hanti]
    have hcount := l4hMaoRow11Partition p
    omega
