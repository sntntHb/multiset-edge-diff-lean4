/-
Copyright (c) 2026 Keito Takeyama
Released under the MIT license.

Complete Resolution of the Open Problem from Section 7.4 of
M. Farhan, S. Klavzar, D. Kuziak, and I. G. Yero (arXiv:2607.10311, Unsolved Science FORM-20436):
For every integer k, there exists a finite connected simple graph G with
  dim_m(G) - edim_m(G) = k.

Pure Lean 4.36.0 core (zero external imports, standard axioms only).
-/

namespace MultisetEdgeDiff

/-! ## 1. Simple Graphs, Walks, Geodesic Distance, and Potential Meta-Lemma -/

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ {v}, ¬ adj v v

inductive Walk {V : Type} (G : SimpleGraph V) : V → V → Nat → Prop where
  | nil {u : V} : Walk G u u 0
  | cons {u v w : V} {n : Nat} : G.adj u v → Walk G v w n → Walk G u w (n + 1)

theorem walk_append {V : Type} {G : SimpleGraph V} {u v w : V} {m n : Nat}
    (h1 : Walk G u v m) (h2 : Walk G v w n) : Walk G u w (m + n) := by
  induction h1 with
  | nil => simpa using h2
  | cons hadj _ ih =>
    simpa [Nat.succ_add] using Walk.cons hadj (ih h2)

theorem walk_snoc {V : Type} {G : SimpleGraph V} {u v w : V} {n : Nat}
    (h1 : Walk G u v n) (hadj : G.adj v w) : Walk G u w (n + 1) :=
  walk_append h1 (Walk.cons hadj Walk.nil)

theorem walk_reverse {V : Type} {G : SimpleGraph V} {u v : V} {n : Nat}
    (h : Walk G u v n) : Walk G v u n := by
  induction h with
  | nil => exact Walk.nil
  | cons hadj _ ih => exact walk_snoc ih (G.symm hadj)

theorem walk_zero_eq {V : Type} {G : SimpleGraph V} {u v : V}
    (h : Walk G u v 0) : u = v := by
  cases h
  rfl

theorem walk_first_step {V : Type} {G : SimpleGraph V} {u w : V} {n : Nat}
    (h : Walk G u w (n + 1)) : ∃ v, G.adj u v ∧ Walk G v w n := by
  cases h with
  | cons hadj hrest => exact ⟨_, hadj, hrest⟩

theorem walk_last_step {V : Type} {G : SimpleGraph V} {u w : V} {n : Nat}
    (h : Walk G u w (n + 1)) : ∃ v, Walk G u v n ∧ G.adj v w := by
  have hrev := walk_reverse h
  rcases walk_first_step hrev with ⟨v, hadj, hrest⟩
  exact ⟨v, walk_reverse hrest, G.symm hadj⟩

def Connected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ n : Nat, Walk G u v n

private theorem nat_well_ordering (P : Nat → Prop) :
    (∃ n, P n) → ∃ d, P d ∧ ∀ k, P k → d ≤ k := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn generalizing P with
  | _ n ih =>
    by_cases hsmaller : ∃ m, m < n ∧ P m
    · rcases hsmaller with ⟨m, hlt, hm⟩
      exact ih m hlt P hm
    · refine ⟨n, hn, ?_⟩
      intro k hk
      by_cases hkn : k < n
      · exact False.elim (hsmaller ⟨k, hkn, hk⟩)
      · omega

noncomputable def dist {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u v : V) : Nat :=
  Classical.choose (nat_well_ordering (Walk G u v) (hconn u v))

theorem dist_walk {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u v : V) :
    Walk G u v (dist G hconn u v) :=
  (Classical.choose_spec (nat_well_ordering (Walk G u v) (hconn u v))).1

theorem dist_le_of_walk {V : Type} {G : SimpleGraph V} {hconn : Connected G}
    {u v : V} {k : Nat} (hk : Walk G u v k) : dist G hconn u v ≤ k :=
  (Classical.choose_spec (nat_well_ordering (Walk G u v) (hconn u v))).2 k hk

theorem dist_eq_of_isDist {V : Type} {G : SimpleGraph V} {hconn : Connected G}
    {u v : V} {d : Nat} (hw : Walk G u v d) (hmin : ∀ k, Walk G u v k → d ≤ k) :
    dist G hconn u v = d :=
  Nat.le_antisymm (dist_le_of_walk hw) (hmin (dist G hconn u v) (dist_walk G hconn u v))

theorem dist_self {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u : V) :
    dist G hconn u u = 0 :=
  dist_eq_of_isDist Walk.nil (fun _ _ => Nat.zero_le _)

theorem dist_symm {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u v : V) :
    dist G hconn u v = dist G hconn v u :=
  Nat.le_antisymm
    (dist_le_of_walk (walk_reverse (dist_walk G hconn v u)))
    (dist_le_of_walk (walk_reverse (dist_walk G hconn u v)))

theorem dist_eq_zero_iff {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u v : V) :
    dist G hconn u v = 0 ↔ u = v := by
  constructor
  · intro h0
    have hw := dist_walk G hconn u v
    rw [h0] at hw
    exact walk_zero_eq hw
  · intro heq
    subst heq
    exact dist_self G hconn u

theorem dist_eq_one_of_adj {V : Type} {G : SimpleGraph V} {hconn : Connected G}
    {u v : V} (hadj : G.adj u v) : dist G hconn u v = 1 := by
  have hle : dist G hconn u v ≤ 1 := dist_le_of_walk (Walk.cons hadj Walk.nil)
  have hne : dist G hconn u v ≠ 0 := by
    intro h0
    have heq := (dist_eq_zero_iff G hconn u v).mp h0
    subst heq
    exact G.loopless hadj
  omega

theorem dist_triangle {V : Type} (G : SimpleGraph V) (hconn : Connected G) (u v w : V) :
    dist G hconn u w ≤ dist G hconn u v + dist G hconn v w :=
  dist_le_of_walk (walk_append (dist_walk G hconn u v) (dist_walk G hconn v w))

theorem dist_adj_le {V : Type} {G : SimpleGraph V} {hconn : Connected G}
    {u v s : V} (hadj : G.adj u v) :
    dist G hconn u s ≤ dist G hconn v s + 1 ∧ dist G hconn v s ≤ dist G hconn u s + 1 := by
  have h1 := dist_triangle G hconn u v s
  have h2 := dist_triangle G hconn v u s
  rw [dist_eq_one_of_adj hadj] at h1
  rw [dist_eq_one_of_adj (G.symm hadj)] at h2
  omega

theorem dist_eq_of_potential {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (s : V) (f : V → Nat)
    (hf0 : f s = 0)
    (hf0_iff : ∀ x, f x = 0 → x = s)
    (hlip : ∀ x y, G.adj x y → f y ≤ f x + 1)
    (hdesc : ∀ x, 0 < f x → ∃ y, G.adj x y ∧ f y + 1 = f x) :
    ∀ x : V, dist G hconn x s = f x := by
  have hwalk_lip : ∀ {k : Nat} {x y : V}, Walk G x y k → f y ≤ f x + k := by
    intro k x y hw
    induction hw with
    | nil => omega
    | cons hadj _ ih =>
      have hxy := hlip _ _ hadj
      omega
  have hf_le_dist : ∀ x : V, f x ≤ dist G hconn x s := by
    intro x
    have hrev := walk_reverse (dist_walk G hconn x s)
    have hbd := hwalk_lip hrev
    omega
  have hdescent : ∀ m : Nat, ∀ x : V, f x = m → Walk G x s m := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have heq := hf0_iff x hx
      subst heq
      exact Walk.nil
    | succ m ih =>
      intro x hx
      have hp : 0 < f x := by omega
      rcases hdesc x hp with ⟨y, hadj, hy⟩
      have hym : f y = m := by omega
      exact Walk.cons hadj (ih y hym)
  intro x
  exact Nat.le_antisymm (dist_le_of_walk (hdescent (f x) x rfl)) (hf_le_dist x)

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (e : V × V) (s : V) : Nat :=
  min (dist G hconn e.1 s) (dist G hconn e.2 s)

theorem edgeDist_comm {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (u v s : V) : edgeDist G hconn (u, v) s = edgeDist G hconn (v, u) s := by
  unfold edgeDist
  exact Nat.min_comm _ _

def SameEdge {V : Type} (e₁ e₂ : V × V) : Prop :=
  (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1)

/-! ## 2. Multiset Equality, List Invariants, Resolving Sets, and Isomorphism Transport -/

def countVal (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if a = x then 1 else 0) + countVal a xs

def MultisetEq (l₁ l₂ : List Nat) : Prop :=
  ∀ a : Nat, countVal a l₁ = countVal a l₂

theorem multisetEq_refl (l : List Nat) : MultisetEq l l :=
  fun _ => rfl

theorem multisetEq_symm {l₁ l₂ : List Nat} (h : MultisetEq l₁ l₂) : MultisetEq l₂ l₁ :=
  fun a => (h a).symm

theorem multisetEq_trans {l₁ l₂ l₃ : List Nat} (h₁ : MultisetEq l₁ l₂) (h₂ : MultisetEq l₂ l₃) :
    MultisetEq l₁ l₃ :=
  fun a => (h₁ a).trans (h₂ a)

theorem countVal_pos_iff_mem (a : Nat) (l : List Nat) : 0 < countVal a l ↔ a ∈ l := by
  induction l with
  | nil => simp [countVal]
  | cons x xs ih =>
    simp only [countVal, List.mem_cons]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, true_or, iff_true]
      omega
    · simp only [hax, ↓reduceIte, Nat.zero_add, false_or]
      exact ih

theorem mem_iff_of_multisetEq {l₁ l₂ : List Nat} (h : MultisetEq l₁ l₂) (a : Nat) :
    a ∈ l₁ ↔ a ∈ l₂ := by
  rw [← countVal_pos_iff_mem, ← countVal_pos_iff_mem, h a]

def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if a = x then xs else x :: eraseNat a xs

theorem countVal_eraseNat (a b : Nat) (l : List Nat) :
    countVal b (eraseNat a l) =
      if b = a then countVal b l - 1 else countVal b l := by
  induction l with
  | nil =>
    simp [eraseNat, countVal]
  | cons x xs ih =>
    simp only [eraseNat]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, countVal]
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte]; omega
      · simp [hba]
    · simp only [hax, ↓reduceIte, countVal, ih]
      by_cases hba : b = a <;> by_cases hbx : b = x
      · exact absurd (hba.symm.trans hbx) hax
      · subst hba; simp only [↓reduceIte, hax, Nat.zero_add]
      · have hx : ¬x = a := fun h => hax h.symm
        simp only [hbx, hx, ↓reduceIte]
      · simp [hba, hbx]

theorem multisetEq_eraseNat {a : Nat} {l₁ l₂ : List Nat}
    (h : MultisetEq (a :: l₁) l₂) : MultisetEq l₁ (eraseNat a l₂) := by
  intro b
  have hb := h b
  simp only [countVal] at hb
  rw [countVal_eraseNat]
  by_cases hba : b = a
  · subst hba; simp only [↓reduceIte] at hb ⊢; omega
  · simp [hba] at hb ⊢; exact hb

def countPred (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

theorem countPred_eraseNat (p : Nat → Bool) {a : Nat} {l : List Nat} (ha : a ∈ l) :
    countPred p l = (if p a then 1 else 0) + countPred p (eraseNat a l) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [eraseNat]
    by_cases hax : a = x
    · subst hax
      simp [countPred]
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hax
        · exact h
      simp only [hax, ↓reduceIte, countPred]
      rw [ih hxs]
      omega

theorem countPred_eq_of_multisetEq (p : Nat → Bool) :
    ∀ {l₁ l₂ : List Nat}, MultisetEq l₁ l₂ → countPred p l₁ = countPred p l₂
  | [], l₂, h => by
    have hl₂ : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons y ys =>
        have hmem : y ∈ [] := (mem_iff_of_multisetEq h y).mpr (List.mem_cons_self ..)
        simp at hmem
    subst hl₂
    rfl
  | a :: as, l₂, h => by
    have ha : a ∈ l₂ := (mem_iff_of_multisetEq h a).mp (List.mem_cons_self ..)
    have h' : MultisetEq as (eraseNat a l₂) := multisetEq_eraseNat h
    have ih := countPred_eq_of_multisetEq p h'
    rw [countPred_eraseNat p ha]
    simp only [countPred, ih]

theorem length_eq_of_multisetEq {l₁ l₂ : List Nat} (h : MultisetEq l₁ l₂) :
    l₁.length = l₂.length := by
  have h1 : ∀ l : List Nat, l.length = countPred (fun _ => true) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [countPred, ih]; omega
  rw [h1 l₁, h1 l₂]
  exact countPred_eq_of_multisetEq (fun _ => true) h

def maxPredList (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => if p x then max x (maxPredList p xs) else maxPredList p xs

theorem le_maxPredList_of_mem {p : Nat → Bool} {x : Nat} {l : List Nat}
    (hx : x ∈ l) (hp : p x = true) : x ≤ maxPredList p l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [maxPredList]
    rcases List.mem_cons.mp hx with rfl | hys
    · simp [hp, Nat.le_max_left]
    · by_cases hy : p y = true
      · simp [hy]; exact Nat.le_trans (ih hys) (Nat.le_max_right _ _)
      · simp [hy]; exact ih hys

theorem maxPredList_le_of_forall {p : Nat → Bool} {m : Nat} {l : List Nat}
    (hm : ∀ x ∈ l, p x = true → x ≤ m) : maxPredList p l ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [maxPredList]
    by_cases hy : p y = true
    · simp only [hy, ↓reduceIte]
      exact Nat.max_le.mpr
        ⟨hm y (List.mem_cons_self ..) hy, ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))⟩
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))

theorem maxPredList_eq_of_multisetEq (p : Nat → Bool) {l₁ l₂ : List Nat}
    (h : MultisetEq l₁ l₂) : maxPredList p l₁ = maxPredList p l₂ := by
  have hle1 : maxPredList p l₁ ≤ maxPredList p l₂ := by
    apply maxPredList_le_of_forall
    intro x hx hp
    exact le_maxPredList_of_mem ((mem_iff_of_multisetEq h x).mp hx) hp
  have hle2 : maxPredList p l₂ ≤ maxPredList p l₁ := by
    apply maxPredList_le_of_forall
    intro x hx hp
    exact le_maxPredList_of_mem ((mem_iff_of_multisetEq h x).mpr hx) hp
  exact Nat.le_antisymm hle1 hle2

def minPredList (p : Nat → Bool) (default : Nat) : List Nat → Nat
  | [] => default
  | x :: xs => if p x then min x (minPredList p default xs) else minPredList p default xs

theorem minPredList_le_of_mem {p : Nat → Bool} {default x : Nat} {l : List Nat}
    (hx : x ∈ l) (hp : p x = true) : minPredList p default l ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [minPredList]
    rcases List.mem_cons.mp hx with rfl | hys
    · simp [hp, Nat.min_le_left]
    · by_cases hy : p y = true
      · simp [hy]; exact Nat.le_trans (Nat.min_le_right _ _) (ih hys)
      · simp [hy]; exact ih hys

theorem le_minPredList_of_forall {p : Nat → Bool} {default m : Nat} {l : List Nat}
    (hm_def : m ≤ default) (hm : ∀ x ∈ l, p x = true → m ≤ x) :
    m ≤ minPredList p default l := by
  induction l with
  | nil => exact hm_def
  | cons y ys ih =>
    simp only [minPredList]
    by_cases hy : p y = true
    · simp only [hy, ↓reduceIte]
      exact Nat.le_min.mpr
        ⟨hm y (List.mem_cons_self ..) hy, ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))⟩
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))

theorem minPredList_eq_of_multisetEq (p : Nat → Bool) {default : Nat} {l₁ l₂ : List Nat}
    (h : MultisetEq l₁ l₂) (hex : ∃ x ∈ l₁, p x = true)
    (hdef : ∀ x ∈ l₁, p x = true → x ≤ default) :
    minPredList p default l₁ = minPredList p default l₂ := by
  rcases hex with ⟨x₀, hx₀, hpx₀⟩
  have hx₀₂ : x₀ ∈ l₂ := (mem_iff_of_multisetEq h x₀).mp hx₀
  have hm1_le_def : minPredList p default l₁ ≤ default :=
    Nat.le_trans (minPredList_le_of_mem hx₀ hpx₀) (hdef x₀ hx₀ hpx₀)
  have hm2_le_def : minPredList p default l₂ ≤ default := by
    have hdx₀ := hdef x₀ hx₀ hpx₀
    exact Nat.le_trans (minPredList_le_of_mem hx₀₂ hpx₀) hdx₀
  have h12 : minPredList p default l₁ ≤ minPredList p default l₂ := by
    apply le_minPredList_of_forall hm1_le_def
    intro x hx hp
    exact minPredList_le_of_mem ((mem_iff_of_multisetEq h x).mpr hx) hp
  have h21 : minPredList p default l₂ ≤ minPredList p default l₁ := by
    apply le_minPredList_of_forall hm2_le_def
    intro x hx hp
    exact minPredList_le_of_mem ((mem_iff_of_multisetEq h x).mp hx) hp
  exact Nat.le_antisymm h12 h21

private def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

private theorem sumListNat_eraseNat {a : Nat} :
    ∀ {l : List Nat}, a ∈ l → sumListNat l = a + sumListNat (eraseNat a l)
  | [], ha => by simp at ha
  | x :: xs, ha => by
    simp only [eraseNat]
    by_cases hax : a = x
    · subst hax; simp [sumListNat]
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hax
        · exact h
      simp only [hax, ↓reduceIte, sumListNat]
      have ih := sumListNat_eraseNat hxs
      omega

theorem sumListNat_eq_of_multisetEq :
    ∀ {l₁ l₂ : List Nat}, MultisetEq l₁ l₂ → sumListNat l₁ = sumListNat l₂
  | [], l₂, h => by
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have hmem : y ∈ [] := (mem_iff_of_multisetEq h y).mpr (List.mem_cons_self ..)
      simp at hmem
  | a :: as, l₂, h => by
    have ha : a ∈ l₂ := (mem_iff_of_multisetEq h a).mp (List.mem_cons_self ..)
    have ih := sumListNat_eq_of_multisetEq (multisetEq_eraseNat h)
    rw [sumListNat_eraseNat ha]
    simp only [sumListNat, ih]

theorem multiset3_consec_eq {a b a' b' : Nat}
    (h : MultisetEq [a, a + 1, b] [a', a' + 1, b']) :
    (a = a' ∧ b = b') ∨ (a' = a + 1 ∧ b = a + 2 ∧ b' = a) ∨ (a = a' + 1 ∧ b' = a' + 2 ∧ b = a') := by
  have hsum := sumListNat_eq_of_multisetEq h
  simp only [sumListNat] at hsum
  have ha : a ∈ [a', a' + 1, b'] := (mem_iff_of_multisetEq h a).mp (by simp)
  have ha1 : a + 1 ∈ [a', a' + 1, b'] := (mem_iff_of_multisetEq h (a + 1)).mp (by simp)
  have ha' : a' ∈ [a, a + 1, b] := (mem_iff_of_multisetEq h a').mpr (by simp)
  have ha1' : a' + 1 ∈ [a, a + 1, b] := (mem_iff_of_multisetEq h (a' + 1)).mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ha1 ha' ha1'
  rcases ha with h1 | h1 | h1 <;>
  rcases ha1 with h2 | h2 | h2 <;>
  rcases ha' with h3 | h3 | h3 <;>
  rcases ha1' with h4 | h4 | h4 <;>
  omega

def IsMultisetResolving {V : Type} (G : SimpleGraph V) (hconn : Connected G) (S : List V) : Prop :=
  S ≠ [] ∧ S.Nodup ∧
  ∀ u v : V, MultisetEq (S.map (dist G hconn u)) (S.map (dist G hconn v)) → u = v

def HasMultisetDim {V : Type} (G : SimpleGraph V) (hconn : Connected G) (d : Nat) : Prop :=
  (∃ S : List V, S.length = d ∧ IsMultisetResolving G hconn S) ∧
  (∀ S : List V, IsMultisetResolving G hconn S → d ≤ S.length)

def IsEdgeMultisetResolving {V : Type} (G : SimpleGraph V) (hconn : Connected G) (S : List V) : Prop :=
  S ≠ [] ∧ S.Nodup ∧
  ∀ e₁ e₂ : V × V, G.adj e₁.1 e₁.2 → G.adj e₂.1 e₂.2 →
    MultisetEq (S.map (edgeDist G hconn e₁)) (S.map (edgeDist G hconn e₂)) →
    SameEdge e₁ e₂

def HasEdgeMultisetDim {V : Type} (G : SimpleGraph V) (hconn : Connected G) (d : Nat) : Prop :=
  (∃ S : List V, S.length = d ∧ IsEdgeMultisetResolving G hconn S) ∧
  (∀ S : List V, IsEdgeMultisetResolving G hconn S → d ≤ S.length)

structure GraphIso {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) where
  toFun : V₁ → V₂
  invFun : V₂ → V₁
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_adj_iff : ∀ x y, G₂.adj (toFun x) (toFun y) ↔ G₁.adj x y

theorem graphIso_connected {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : GraphIso G₁ G₂) (h1 : Connected G₁) : Connected G₂ := by
  have map_walk : ∀ {x y k}, Walk G₁ x y k → Walk G₂ (iso.toFun x) (iso.toFun y) k := by
    intro x y k hw
    induction hw with
    | nil => exact Walk.nil
    | cons hadj _ ih =>
      exact Walk.cons ((iso.map_adj_iff _ _).mpr hadj) ih
  intro u₂ v₂
  rcases h1 (iso.invFun u₂) (iso.invFun v₂) with ⟨k, hw⟩
  have hw2 := map_walk hw
  rw [iso.right_inv u₂, iso.right_inv v₂] at hw2
  exact ⟨k, hw2⟩

theorem graphIso_dist {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : GraphIso G₁ G₂) (h1 : Connected G₁) (h2 : Connected G₂) (x y : V₁) :
    dist G₂ h2 (iso.toFun x) (iso.toFun y) = dist G₁ h1 x y := by
  have map_walk : ∀ {a b k}, Walk G₁ a b k → Walk G₂ (iso.toFun a) (iso.toFun b) k := by
    intro a b k hw
    induction hw with
    | nil => exact Walk.nil
    | cons hadj _ ih => exact Walk.cons ((iso.map_adj_iff _ _).mpr hadj) ih
  have unmap_walk : ∀ {a b k}, Walk G₂ a b k → Walk G₁ (iso.invFun a) (iso.invFun b) k := by
    intro a b k hw
    induction hw with
    | nil => exact Walk.nil
    | @cons u v _ _ hadj _ ih =>
      have hadj' : G₂.adj (iso.toFun (iso.invFun u)) (iso.toFun (iso.invFun v)) := by
        simpa [iso.right_inv] using hadj
      exact Walk.cons ((iso.map_adj_iff _ _).mp hadj') ih
  apply Nat.le_antisymm
  · exact dist_le_of_walk (map_walk (dist_walk G₁ h1 x y))
  · have hw1 := unmap_walk (dist_walk G₂ h2 (iso.toFun x) (iso.toFun y))
    rw [iso.left_inv x, iso.left_inv y] at hw1
    exact dist_le_of_walk hw1

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    have heq := hinj b a hfab
    exact hnd.1 (heq ▸ hb)

private theorem list_map_congr {α β : Type} {f g : α → β} (l : List α)
    (h : ∀ x, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [h a, ih]

theorem graphIso_hasMultisetDim {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : GraphIso G₁ G₂) (h1 : Connected G₁) (h2 : Connected G₂) {d : Nat}
    (hd : HasMultisetDim G₁ h1 d) : HasMultisetDim G₂ h2 d := by
  have to_inj : ∀ x y, iso.toFun x = iso.toFun y → x = y := by
    intro x y h
    have := congrArg iso.invFun h
    simpa [iso.left_inv] using this
  have inv_inj : ∀ x y, iso.invFun x = iso.invFun y → x = y := by
    intro x y h
    have := congrArg iso.toFun h
    simpa [iso.right_inv] using this
  have hdist_to : ∀ u s, dist G₂ h2 u (iso.toFun s) = dist G₁ h1 (iso.invFun u) s := by
    intro u s
    have h := graphIso_dist iso h1 h2 (iso.invFun u) s
    rw [iso.right_inv u] at h
    exact h
  have hdist_inv : ∀ u s, dist G₁ h1 u (iso.invFun s) = dist G₂ h2 (iso.toFun u) s := by
    intro u s
    have h := graphIso_dist iso h1 h2 u (iso.invFun s)
    rw [iso.right_inv s] at h
    exact h.symm
  have hmap_to : ∀ (S : List V₁) (u : V₂),
      (S.map iso.toFun).map (dist G₂ h2 u) = S.map (dist G₁ h1 (iso.invFun u)) := by
    intro S u
    rw [List.map_map]
    apply list_map_congr
    intro s
    exact hdist_to u s
  have hmap_inv : ∀ (S : List V₂) (u : V₁),
      (S.map iso.invFun).map (dist G₁ h1 u) = S.map (dist G₂ h2 (iso.toFun u)) := by
    intro S u
    rw [List.map_map]
    apply list_map_congr
    intro s
    exact hdist_inv u s
  constructor
  · rcases hd.1 with ⟨S, hlen, hne, hnd, hres⟩
    refine ⟨S.map iso.toFun, by simp [hlen], ?_, nodup_map_of_inj to_inj hnd, ?_⟩
    · intro hempty
      cases S <;> simp at hempty
      exact hne rfl
    · intro u v hmeq
      rw [hmap_to S u, hmap_to S v] at hmeq
      have hin := hres _ _ hmeq
      rw [← iso.right_inv u, ← iso.right_inv v, hin]
  · intro S₂ ⟨hne₂, hnd₂, hres₂⟩
    have hres₁ : IsMultisetResolving G₁ h1 (S₂.map iso.invFun) := by
      refine ⟨?_, nodup_map_of_inj inv_inj hnd₂, ?_⟩
      · intro hempty
        cases S₂ <;> simp at hempty
        exact hne₂ rfl
      · intro u v hmeq
        rw [hmap_inv S₂ u, hmap_inv S₂ v] at hmeq
        exact to_inj u v (hres₂ _ _ hmeq)
    simpa using hd.2 (S₂.map iso.invFun) hres₁

theorem graphIso_hasEdgeMultisetDim {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : GraphIso G₁ G₂) (h1 : Connected G₁) (h2 : Connected G₂) {d : Nat}
    (hd : HasEdgeMultisetDim G₁ h1 d) : HasEdgeMultisetDim G₂ h2 d := by
  have to_inj : ∀ x y, iso.toFun x = iso.toFun y → x = y := by
    intro x y h
    have := congrArg iso.invFun h
    simpa [iso.left_inv] using this
  have inv_inj : ∀ x y, iso.invFun x = iso.invFun y → x = y := by
    intro x y h
    have := congrArg iso.toFun h
    simpa [iso.right_inv] using this
  have hdist_to : ∀ u s, dist G₂ h2 u (iso.toFun s) = dist G₁ h1 (iso.invFun u) s := by
    intro u s
    have h := graphIso_dist iso h1 h2 (iso.invFun u) s
    rw [iso.right_inv u] at h
    exact h
  have hdist_inv : ∀ u s, dist G₁ h1 u (iso.invFun s) = dist G₂ h2 (iso.toFun u) s := by
    intro u s
    have h := graphIso_dist iso h1 h2 u (iso.invFun s)
    rw [iso.right_inv s] at h
    exact h.symm
  have hmap_to : ∀ (S : List V₁) (e : V₂ × V₂),
      (S.map iso.toFun).map (edgeDist G₂ h2 e) =
      S.map (edgeDist G₁ h1 (iso.invFun e.1, iso.invFun e.2)) := by
    intro S ⟨u, v⟩
    rw [List.map_map]
    apply list_map_congr
    intro s
    simp only [Function.comp_apply, edgeDist, hdist_to]
  have hmap_inv : ∀ (S : List V₂) (e : V₁ × V₁),
      (S.map iso.invFun).map (edgeDist G₁ h1 e) =
      S.map (edgeDist G₂ h2 (iso.toFun e.1, iso.toFun e.2)) := by
    intro S ⟨u, v⟩
    rw [List.map_map]
    apply list_map_congr
    intro s
    simp only [Function.comp_apply, edgeDist, hdist_inv]
  constructor
  · rcases hd.1 with ⟨S, hlen, hne, hnd, hres⟩
    refine ⟨S.map iso.toFun, by simp [hlen], ?_, nodup_map_of_inj to_inj hnd, ?_⟩
    · intro hempty
      cases S <;> simp at hempty
      exact hne rfl
    · intro e₁ e₂ he₁ he₂ hmeq
      rw [hmap_to S e₁, hmap_to S e₂] at hmeq
      have he₁' : G₁.adj (iso.invFun e₁.1) (iso.invFun e₁.2) := by
        apply (iso.map_adj_iff _ _).mp
        simpa [iso.right_inv] using he₁
      have he₂' : G₁.adj (iso.invFun e₂.1) (iso.invFun e₂.2) := by
        apply (iso.map_adj_iff _ _).mp
        simpa [iso.right_inv] using he₂
      rcases hres _ _ he₁' he₂' hmeq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        exact ⟨by simpa [iso.right_inv] using congrArg iso.toFun ha,
               by simpa [iso.right_inv] using congrArg iso.toFun hb⟩
      · right
        exact ⟨by simpa [iso.right_inv] using congrArg iso.toFun ha,
               by simpa [iso.right_inv] using congrArg iso.toFun hb⟩
  · intro S₂ ⟨hne₂, hnd₂, hres₂⟩
    have hres₁ : IsEdgeMultisetResolving G₁ h1 (S₂.map iso.invFun) := by
      refine ⟨?_, nodup_map_of_inj inv_inj hnd₂, ?_⟩
      · intro hempty
        cases S₂ <;> simp at hempty
        exact hne₂ rfl
      · intro e₁ e₂ he₁ he₂ hmeq
        rw [hmap_inv S₂ e₁, hmap_inv S₂ e₂] at hmeq
        have he₁' : G₂.adj (iso.toFun e₁.1) (iso.toFun e₁.2) := (iso.map_adj_iff _ _).mpr he₁
        have he₂' : G₂.adj (iso.toFun e₂.1) (iso.toFun e₂.2) := (iso.map_adj_iff _ _).mpr he₂
        rcases hres₂ _ _ he₁' he₂' hmeq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨to_inj _ _ ha, to_inj _ _ hb⟩
        · right; exact ⟨to_inj _ _ ha, to_inj _ _ hb⟩
    simpa using hd.2 (S₂.map iso.invFun) hres₁

/-! ## 3. Universal Lower Bounds (≥ 3) and Disjoint-Hitting Lemma -/

private theorem multisetEq_singleton {x y : Nat} (h : x = y) : MultisetEq [x] [y] := by
  subst h
  exact multisetEq_refl _

private theorem multisetEq_pair_swap (x y : Nat) : MultisetEq [x, y] [y, x] := by
  intro a
  simp only [countVal]
  omega

private theorem pigeonhole_two {α : Type} (f : α → Nat) {d₁ d₂ : Nat} {a b c : α}
    (ha : f a = d₁ ∨ f a = d₂) (hb : f b = d₁ ∨ f b = d₂) (hc : f c = d₁ ∨ f c = d₂) :
    f a = f b ∨ f a = f c ∨ f b = f c := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

theorem mdim_ge_three {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (v₀ n₁ n₂ n₃ : V)
    (h12 : n₁ ≠ n₂) (h13 : n₁ ≠ n₃) (h23 : n₂ ≠ n₃)
    (ha₁ : G.adj v₀ n₁) (ha₂ : G.adj v₀ n₂) (ha₃ : G.adj v₀ n₃)
    {S : List V} (hres : IsMultisetResolving G hconn S) : 3 ≤ S.length := by
  rcases hres with ⟨hne, hnd, hinj⟩
  apply Classical.byContradiction
  intro hlt
  have hle : S.length ≤ 2 := by omega
  cases S with
  | nil => exact hne rfl
  | cons p rest =>
    cases rest with
    | nil =>
      have hne_v : ∀ {n : V}, G.adj v₀ n → dist G hconn n p ≠ dist G hconn v₀ p := by
        intro n hadj hdeq
        have heq := hinj n v₀ (by simpa using multisetEq_singleton hdeq)
        subst heq
        exact G.loopless hadj
      have htwo : ∀ {n : V}, G.adj v₀ n →
          dist G hconn n p = dist G hconn v₀ p - 1 ∨
          dist G hconn n p = dist G hconn v₀ p + 1 := by
        intro n hadj
        have hbd := dist_adj_le (hconn := hconn) (s := p) hadj
        have hdiff := hne_v hadj
        omega
      rcases pigeonhole_two (fun n => dist G hconn n p) (htwo ha₁) (htwo ha₂) (htwo ha₃) with h | h | h
      · exact h12 (hinj n₁ n₂ (by simpa using multisetEq_singleton h))
      · exact h13 (hinj n₁ n₃ (by simpa using multisetEq_singleton h))
      · exact h23 (hinj n₂ n₃ (by simpa using multisetEq_singleton h))
    | cons q rest2 =>
      cases rest2 with
      | nil =>
        rw [List.nodup_cons] at hnd
        have hpq : p ≠ q := fun h => hnd.1 (by simp [h])
        have hmeq : MultisetEq ([p, q].map (dist G hconn p)) ([p, q].map (dist G hconn q)) := by
          simp only [List.map_cons, List.map_nil, dist_self, dist_symm G hconn q p]
          exact multisetEq_pair_swap _ _
        exact hpq (hinj p q hmeq)
      | cons _ _ =>
        simp at hle

private theorem adj_ne {V : Type} {G : SimpleGraph V} {u v : V} (h : G.adj u v) : u ≠ v := by
  intro heq
  subst heq
  exact G.loopless h

private theorem sameEdge_of_star_neq {V : Type} {G : SimpleGraph V} {v₀ a b : V}
    (_ : G.adj v₀ a) (hb : G.adj v₀ b) (hs : SameEdge (v₀, a) (v₀, b)) : a = b := by
  rcases hs with ⟨_, hab⟩ | ⟨hv, _⟩
  · exact hab
  · exact absurd hv (adj_ne hb)

private theorem dist_adj_eq_add_one_of_leaf {V : Type} {G : SimpleGraph V} {hconn : Connected G}
    {p q : V} (hpq : G.adj p q) (hleaf : ∀ r, G.adj p r → r = q)
    {u : V} (hup : u ≠ p) :
    dist G hconn u p = dist G hconn u q + 1 := by
  have hle1 : dist G hconn u p ≤ dist G hconn u q + 1 := by
    have h := (dist_adj_le (hconn := hconn) (s := u) hpq).1
    rw [dist_symm G hconn u p, dist_symm G hconn u q]
    exact h
  have hpos : 0 < dist G hconn u p :=
    Nat.pos_of_ne_zero (fun h0 => hup ((dist_eq_zero_iff G hconn u p).mp h0))
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨m, hm⟩
  have hw : Walk G p u (m + 1) := by
    have h := walk_reverse (dist_walk G hconn u p)
    rw [hm] at h
    exact h
  rcases walk_first_step hw with ⟨r, hpr, hru⟩
  have hrq : r = q := hleaf r hpr
  rw [hrq] at hru
  have hle2 : dist G hconn u q ≤ m := dist_le_of_walk (walk_reverse hru)
  omega

private theorem medim_leaf_helper {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (v₀ n₁ n₂ n₃ p q : V)
    (h12 : n₁ ≠ n₂) (h13 : n₁ ≠ n₃) (h23 : n₂ ≠ n₃)
    (ha₁ : G.adj v₀ n₁) (ha₂ : G.adj v₀ n₂) (ha₃ : G.adj v₀ n₃)
    (hadj_pq : G.adj p q) (hleaf_p : ∀ r, G.adj p r → r = q)
    (hinj : ∀ e₁ e₂ : V × V, G.adj e₁.1 e₁.2 → G.adj e₂.1 e₂.2 →
      MultisetEq ([p, q].map (edgeDist G hconn e₁)) ([p, q].map (edgeDist G hconn e₂)) → SameEdge e₁ e₂) :
    False := by
  have hv₀p : v₀ ≠ p := by
    intro heq
    subst heq
    exact h12 ((hleaf_p n₁ ha₁).trans (hleaf_p n₂ ha₂).symm)
  by_cases hv₀q : v₀ = q
  · have hq_two : ∃ a b, a ≠ b ∧ a ≠ p ∧ b ≠ p ∧ G.adj q a ∧ G.adj q b := by
      subst hv₀q
      by_cases hn1 : n₁ = p
      · exact ⟨n₂, n₃, h23, fun h => h12 (hn1 ▸ h.symm), fun h => h13 (hn1 ▸ h.symm), ha₂, ha₃⟩
      · by_cases hn2 : n₂ = p
        · exact ⟨n₁, n₃, h13, hn1, fun h => h23 (hn2 ▸ h.symm), ha₁, ha₃⟩
        · exact ⟨n₁, n₂, h12, hn1, hn2, ha₁, ha₂⟩
    rcases hq_two with ⟨a, b, hab, hap, hbp, hqa, hqb⟩
    have hdist_qa : edgeDist G hconn (q, a) p = 1 ∧ edgeDist G hconn (q, a) q = 0 := by
      unfold edgeDist
      dsimp only
      rw [dist_self, Nat.zero_min, dist_symm G hconn q p, dist_eq_one_of_adj hadj_pq,
          dist_adj_eq_add_one_of_leaf hadj_pq hleaf_p hap]
      exact ⟨by omega, rfl⟩
    have hdist_qb : edgeDist G hconn (q, b) p = 1 ∧ edgeDist G hconn (q, b) q = 0 := by
      unfold edgeDist
      dsimp only
      rw [dist_self, Nat.zero_min, dist_symm G hconn q p, dist_eq_one_of_adj hadj_pq,
          dist_adj_eq_add_one_of_leaf hadj_pq hleaf_p hbp]
      exact ⟨by omega, rfl⟩
    have hmeq : MultisetEq ([p, q].map (edgeDist G hconn (q, a)))
                           ([p, q].map (edgeDist G hconn (q, b))) := by
      simp only [List.map_cons, List.map_nil, hdist_qa.1, hdist_qa.2, hdist_qb.1, hdist_qb.2]
      exact multisetEq_refl _
    exact hab (sameEdge_of_star_neq hqa hqb (hinj _ _ hqa hqb hmeq))
  · have hnp : ∀ {n}, G.adj v₀ n → n ≠ p := by
      intro n hadj hnp
      subst hnp
      exact hv₀q (hleaf_p v₀ (G.symm hadj))
    have hstep : ∀ {n}, G.adj v₀ n →
        edgeDist G hconn (v₀, n) p = edgeDist G hconn (v₀, n) q + 1 := by
      intro n hadj
      unfold edgeDist
      dsimp only
      rw [dist_adj_eq_add_one_of_leaf hadj_pq hleaf_p hv₀p,
          dist_adj_eq_add_one_of_leaf hadj_pq hleaf_p (hnp hadj)]
      omega
    have htwo : ∀ {n}, G.adj v₀ n →
        edgeDist G hconn (v₀, n) q = dist G hconn v₀ q - 1 ∨
        edgeDist G hconn (v₀, n) q = dist G hconn v₀ q := by
      intro n hadj
      have hbd := dist_adj_le (hconn := hconn) (s := q) hadj
      unfold edgeDist
      dsimp only
      omega
    have hpair_eq : ∀ {a b}, G.adj v₀ a → G.adj v₀ b →
        edgeDist G hconn (v₀, a) q = edgeDist G hconn (v₀, b) q → a = b := by
      intro a b ha hb hqeq
      have hpeq : edgeDist G hconn (v₀, a) p = edgeDist G hconn (v₀, b) p := by
        rw [hstep ha, hstep hb, hqeq]
      have hmeq : MultisetEq ([p, q].map (edgeDist G hconn (v₀, a)))
                             ([p, q].map (edgeDist G hconn (v₀, b))) := by
        simp only [List.map_cons, List.map_nil, hqeq, hpeq]
        exact multisetEq_refl _
      exact sameEdge_of_star_neq ha hb (hinj _ _ ha hb hmeq)
    rcases pigeonhole_two (fun n => edgeDist G hconn (v₀, n) q) (htwo ha₁) (htwo ha₂) (htwo ha₃) with h | h | h
    · exact h12 (hpair_eq ha₁ ha₂ h)
    · exact h13 (hpair_eq ha₁ ha₃ h)
    · exact h23 (hpair_eq ha₂ ha₃ h)

theorem medim_ge_three {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    (v₀ n₁ n₂ n₃ : V)
    (h12 : n₁ ≠ n₂) (h13 : n₁ ≠ n₃) (h23 : n₂ ≠ n₃)
    (ha₁ : G.adj v₀ n₁) (ha₂ : G.adj v₀ n₂) (ha₃ : G.adj v₀ n₃)
    {S : List V} (hres : IsEdgeMultisetResolving G hconn S) : 3 ≤ S.length := by
  rcases hres with ⟨hne, hnd, hinj⟩
  apply Classical.byContradiction
  intro hlt
  have hle : S.length ≤ 2 := by omega
  cases S with
  | nil => exact hne rfl
  | cons p rest =>
    cases rest with
    | nil =>
      have htwo : ∀ {n : V}, G.adj v₀ n →
          edgeDist G hconn (v₀, n) p = dist G hconn v₀ p - 1 ∨
          edgeDist G hconn (v₀, n) p = dist G hconn v₀ p := by
        intro n hadj
        have hbd := dist_adj_le (hconn := hconn) (s := p) hadj
        unfold edgeDist
        dsimp only
        omega
      rcases pigeonhole_two (fun n => edgeDist G hconn (v₀, n) p) (htwo ha₁) (htwo ha₂) (htwo ha₃) with h | h | h
      · exact h12 (sameEdge_of_star_neq ha₁ ha₂ (hinj _ _ ha₁ ha₂ (by simpa using multisetEq_singleton h)))
      · exact h13 (sameEdge_of_star_neq ha₁ ha₃ (hinj _ _ ha₁ ha₃ (by simpa using multisetEq_singleton h)))
      · exact h23 (sameEdge_of_star_neq ha₂ ha₃ (hinj _ _ ha₂ ha₃ (by simpa using multisetEq_singleton h)))
    | cons q rest2 =>
      cases rest2 with
      | nil =>
        rw [List.nodup_cons] at hnd
        have hpq : p ≠ q := fun h => hnd.1 (by simp [h])
        by_cases hadj_pq : G.adj p q
        · by_cases hleaf_p : ∀ r, G.adj p r → r = q
          · exact medim_leaf_helper G hconn v₀ n₁ n₂ n₃ p q h12 h13 h23 ha₁ ha₂ ha₃ hadj_pq hleaf_p hinj
          · by_cases hleaf_q : ∀ t, G.adj q t → t = p
            · have hinj' : ∀ e₁ e₂ : V × V, G.adj e₁.1 e₁.2 → G.adj e₂.1 e₂.2 →
                  MultisetEq ([q, p].map (edgeDist G hconn e₁)) ([q, p].map (edgeDist G hconn e₂)) →
                  SameEdge e₁ e₂ := by
                intro e₁ e₂ he₁ he₂ hmeq
                apply hinj e₁ e₂ he₁ he₂
                intro a
                have ha := hmeq a
                simp only [List.map_cons, List.map_nil, countVal] at ha ⊢
                omega
              exact medim_leaf_helper G hconn v₀ n₁ n₂ n₃ q p h12 h13 h23 ha₁ ha₂ ha₃ (G.symm hadj_pq) hleaf_q hinj'
            · have hr : ∃ r, G.adj p r ∧ r ≠ q := by
                apply Classical.byContradiction
                intro hn; apply hleaf_p; intro r hrp
                apply Classical.byContradiction
                intro hrq; exact hn ⟨r, hrp, hrq⟩
              have ht : ∃ t, G.adj q t ∧ t ≠ p := by
                apply Classical.byContradiction
                intro hn; apply hleaf_q; intro t htq
                apply Classical.byContradiction
                intro htp; exact hn ⟨t, htq, htp⟩
              rcases hr with ⟨r, hpr, hrq⟩
              rcases ht with ⟨t, hqt, htp⟩
              have hed1 : edgeDist G hconn (p, r) p = 0 ∧ edgeDist G hconn (p, r) q = 1 := by
                unfold edgeDist
                dsimp only
                rw [dist_self, Nat.zero_min]
                have h1 : dist G hconn p q = 1 := dist_eq_one_of_adj hadj_pq
                have h2 : dist G hconn r q ≥ 1 :=
                  Nat.pos_of_ne_zero (fun h0 => hrq ((dist_eq_zero_iff G hconn r q).mp h0))
                omega
              have hed2 : edgeDist G hconn (q, t) p = 1 ∧ edgeDist G hconn (q, t) q = 0 := by
                unfold edgeDist
                dsimp only
                rw [dist_self, Nat.zero_min]
                have h1 : dist G hconn q p = 1 := dist_eq_one_of_adj (G.symm hadj_pq)
                have h2 : dist G hconn t p ≥ 1 :=
                  Nat.pos_of_ne_zero (fun h0 => htp ((dist_eq_zero_iff G hconn t p).mp h0))
                omega
              have hmeq : MultisetEq ([p, q].map (edgeDist G hconn (p, r)))
                                     ([p, q].map (edgeDist G hconn (q, t))) := by
                simp only [List.map_cons, List.map_nil, hed1.1, hed1.2, hed2.1, hed2.2]
                exact multisetEq_pair_swap 0 1
              rcases hinj _ _ hpr hqt hmeq with ⟨hpq', _⟩ | ⟨hpt', hqt'⟩
              · exact hpq hpq'
              · exact hrq hqt'
        · have hd_ge2 : 2 ≤ dist G hconn p q := by
            have hne0 : dist G hconn p q ≠ 0 := fun h0 => hpq ((dist_eq_zero_iff G hconn p q).mp h0)
            have hne1 : dist G hconn p q ≠ 1 := by
              intro h1
              have hw := dist_walk G hconn p q
              rw [h1] at hw
              rcases walk_first_step hw with ⟨v, hpv, hvq⟩
              have hvqe := walk_zero_eq hvq
              subst hvqe
              exact hadj_pq hpv
            omega
          let m := dist G hconn p q - 2
          have hm : dist G hconn p q = m + 2 := by omega
          have hw_full : Walk G p q (m + 2) := by
            have hw := dist_walk G hconn p q
            rw [hm] at hw
            exact hw
          rcases walk_first_step hw_full with ⟨p', hpp', hp'q⟩
          rcases walk_last_step hw_full with ⟨q', hpq', hq'q⟩
          have hdp'q : dist G hconn p' q = m + 1 := by
            have hle' : dist G hconn p' q ≤ m + 1 := dist_le_of_walk hp'q
            have htri := dist_triangle G hconn p p' q
            rw [dist_eq_one_of_adj hpp', hm] at htri
            omega
          have hdq'p : dist G hconn q' p = m + 1 := by
            have hle' : dist G hconn q' p ≤ m + 1 := dist_le_of_walk (walk_reverse hpq')
            have htri := dist_triangle G hconn q q' p
            rw [dist_eq_one_of_adj (G.symm hq'q), dist_symm G hconn q p, hm] at htri
            omega
          have hed1 : edgeDist G hconn (p, p') p = 0 ∧ edgeDist G hconn (p, p') q = m + 1 := by
            unfold edgeDist
            dsimp only
            rw [dist_self, Nat.zero_min, hdp'q, hm]
            exact ⟨rfl, by omega⟩
          have hed2 : edgeDist G hconn (q', q) p = m + 1 ∧ edgeDist G hconn (q', q) q = 0 := by
            unfold edgeDist
            dsimp only
            rw [dist_self, Nat.min_zero, hdq'p, dist_symm G hconn q p, hm]
            exact ⟨by omega, rfl⟩
          have hmeq : MultisetEq ([p, q].map (edgeDist G hconn (p, p')))
                                 ([p, q].map (edgeDist G hconn (q', q))) := by
            simp only [List.map_cons, List.map_nil, hed1.1, hed1.2, hed2.1, hed2.2]
            exact multisetEq_pair_swap 0 (m + 1)
          rcases hinj _ _ hpp' hq'q hmeq with ⟨_, hp'q_eq⟩ | ⟨hpq_eq, _⟩
          · dsimp only at hp'q_eq
            rw [← hp'q_eq] at hdp'q
            rw [dist_self] at hdp'q
            omega
          · exact hpq hpq_eq
      | cons _ _ =>
        simp at hle

private def finList : (r : Nat) → List (Fin r)
  | 0 => []
  | r + 1 => ⟨r, Nat.lt_succ_self r⟩ :: (finList r).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem finList_length : ∀ r : Nat, (finList r).length = r
  | 0 => rfl
  | r + 1 => by simp [finList, finList_length r]

private theorem mem_finList : ∀ {r : Nat} (i : Fin r), i ∈ finList r
  | 0, i => Fin.elim0 i
  | r + 1, ⟨k, hk⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases hkr : k = r
    · left; subst hkr; rfl
    · right
      refine ⟨⟨k, by omega⟩, mem_finList ⟨k, by omega⟩, rfl⟩

private theorem finList_nodup : ∀ r : Nat, (finList r).Nodup
  | 0 => List.nodup_nil
  | r + 1 => by
    rw [finList, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      have hjv := congrArg Fin.val hj
      simp only at hjv
      omega
    · apply nodup_map_of_inj
      · intro a b hab
        simp only [Fin.mk.injEq] at hab
        ext
        exact hab
      · exact finList_nodup r

private theorem erase_length_of_mem_nat {a : Nat} :
    ∀ {l : List Nat}, a ∈ l → (eraseNat a l).length + 1 = l.length
  | [], ha => by simp at ha
  | x :: xs, ha => by
    simp only [eraseNat]
    by_cases hax : a = x
    · subst hax; simp
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hax
        · exact h
      simp only [hax, ↓reduceIte, List.length_cons]
      have ih := erase_length_of_mem_nat hxs
      omega

private theorem mem_eraseNat_of_ne {a b : Nat} (hne : a ≠ b) :
    ∀ {l : List Nat}, a ∈ l → a ∈ eraseNat b l
  | [], ha => by simp at ha
  | x :: xs, ha => by
    simp only [eraseNat]
    by_cases hbx : b = x
    · subst hbx; simp only [↓reduceIte]
      rcases List.mem_cons.mp ha with h | h
      · exact absurd h hne
      · exact h
    · simp only [hbx, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_eraseNat_of_ne hne hxs)

private theorem nodup_length_le_of_subset_nat :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ eraseNat a l₂ := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_eraseNat_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_length_le_of_subset_nat hnd.2 hsub'
    have her := erase_length_of_mem_nat ha
    simp only [List.length_cons]
    omega

theorem nodup_length_ge_of_disjoint_hits {V : Type} {r : Nat}
    (toIdx : V → Nat) (toIdx_inj : ∀ x y, toIdx x = toIdx y → x = y)
    (P : Fin r → V → Prop)
    (hdisj : ∀ i j v, P i v → P j v → i = j)
    {S : List V} (_hnd : S.Nodup)
    (hhits : ∀ i : Fin r, ∃ s ∈ S, P i s) :
    r ≤ S.length := by
  let hit : Fin r → Nat := fun i => toIdx (Classical.choose (hhits i))
  have hit_inj : ∀ i j, hit i = hit j → i = j := by
    intro i j hij
    have hi := (Classical.choose_spec (hhits i)).2
    have hj := (Classical.choose_spec (hhits j)).2
    have hcho : Classical.choose (hhits i) = Classical.choose (hhits j) := toIdx_inj _ _ hij
    rw [hcho] at hi
    exact hdisj i j _ hi hj
  have hnd_hits : ((finList r).map hit).Nodup :=
    nodup_map_of_inj hit_inj (finList_nodup r)
  have hsub : ∀ x ∈ (finList r).map hit, x ∈ S.map toIdx := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact List.mem_map.mpr ⟨Classical.choose (hhits i), (Classical.choose_spec (hhits i)).1, rfl⟩
  have hle := nodup_length_le_of_subset_nat hnd_hits hsub
  simp only [List.length_map, finList_length] at hle
  exact hle

/-! ## 4. Case k = 0: Path P_3 -/

def graphP3 : SimpleGraph (Fin 3) where
  adj u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
             (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := by
    intro u v h
    rcases h with h | h | h | h <;> simp [h]
  loopless := by
    intro v h
    rcases h with h | h | h | h <;> omega

private theorem fin3_cases (P : Fin 3 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

theorem connectedP3 : Connected graphP3 := by
  have w01 : Walk graphP3 0 1 1 := Walk.cons (by simp [graphP3]) Walk.nil
  have w12 : Walk graphP3 1 2 1 := Walk.cons (by simp [graphP3]) Walk.nil
  have w02 : Walk graphP3 0 2 2 := walk_append w01 w12
  intro u v
  refine fin3_cases (fun u => ∀ v : Fin 3, ∃ n, Walk graphP3 u v n) ?_ ?_ ?_ u v
  · exact fin3_cases _ ⟨0, Walk.nil⟩ ⟨1, w01⟩ ⟨2, w02⟩
  · exact fin3_cases _ ⟨1, walk_reverse w01⟩ ⟨0, Walk.nil⟩ ⟨1, w12⟩
  · exact fin3_cases _ ⟨2, walk_reverse w02⟩ ⟨1, walk_reverse w12⟩ ⟨0, Walk.nil⟩

private theorem distP3_from0 :
    ∀ x : Fin 3, dist graphP3 connectedP3 x 0 = x.val := by
  apply dist_eq_of_potential graphP3 connectedP3 0 (fun x => x.val)
  · rfl
  · intro ⟨x, hx⟩ h0; ext; exact h0
  · intro x y hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro ⟨x, hx⟩ hpos
    by_cases hx1 : x = 1
    · refine ⟨0, ?_, ?_⟩ <;> simp [graphP3, hx1]
    · have hx2 : x = 2 := by dsimp at hpos; omega
      refine ⟨1, ?_, ?_⟩ <;> simp [graphP3, hx2]

theorem hasMultisetDim_P3 : HasMultisetDim graphP3 connectedP3 1 := by
  constructor
  · refine ⟨[0], rfl, by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro u v hmeq
    have h0 := hmeq u.val
    simp only [List.map_cons, List.map_nil, distP3_from0, countVal] at h0
    by_cases huv : u.val = v.val
    · exact Fin.ext huv
    · simp [huv] at h0
  · intro S ⟨hne, _, _⟩
    cases S with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

theorem hasEdgeMultisetDim_P3 : HasEdgeMultisetDim graphP3 connectedP3 1 := by
  constructor
  · refine ⟨[0], rfl, by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ he₁ he₂ hmeq
    have hd : ∀ a b : Fin 3, edgeDist graphP3 connectedP3 (a, b) 0 = min a.val b.val := by
      intro a b
      unfold edgeDist
      rw [distP3_from0, distP3_from0]
    have hmeq' := hmeq (min u₁ v₁)
    simp only [List.map_cons, List.map_nil, hd, countVal] at hmeq'
    have hm : min u₁ v₁ = min u₂ v₂ := by
      by_cases h : min u₁ v₁ = min u₂ v₂
      · exact h
      · simp [h] at hmeq'
    simp only [graphP3] at he₁ he₂
    simp only [SameEdge, Fin.ext_iff]
    omega
  · intro S ⟨hne, _, _⟩
    cases S with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

/-! ## 4B. Generic Cut-Boundary Walk Lemma -/

theorem walk_enter_region {V : Type} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {k : Nat} {s t : V}, Walk G s t k → ¬ P s → P t →
      ∃ b t' m, G.adj b t' ∧ ¬ P b ∧ P t' ∧ Walk G s b m ∧ m + 1 ≤ k
  | 0, s, t, hw, hns, ht => by
    have hst := walk_zero_eq hw
    subst hst
    exact absurd ht hns
  | k + 1, s, t, hw, hns, ht => by
    rcases walk_first_step hw with ⟨v, hsv, hvt⟩
    by_cases hv : P v
    · exact ⟨s, v, 0, hsv, hns, hv, Walk.nil, by omega⟩
    · rcases walk_enter_region P hvt hv ht with ⟨b, t', m, hbt', hnb, ht', hvb, hmk⟩
      exact ⟨b, t', m + 1, hbt', hnb, ht', Walk.cons hsv hvb, by omega⟩

theorem dist_ge_min_boundary {V : Type} {G : SimpleGraph V} (hconn : Connected G)
    (P : V → Prop) (b₁ b₂ : V)
    (hcut : ∀ b t', ¬ P b → P t' → G.adj b t' → b = b₁ ∨ b = b₂)
    {s t : V} (hns : ¬ P s) (ht : P t) :
    min (dist G hconn s b₁) (dist G hconn s b₂) + 1 ≤ dist G hconn s t := by
  rcases walk_enter_region P (dist_walk G hconn s t) hns ht with
    ⟨b, t', m, hbt', hnb, ht', hsb, hmk⟩
  have hle_b : dist G hconn s b ≤ m := dist_le_of_walk hsb
  rcases hcut b t' hnb ht' hbt' with rfl | rfl
  · have hmin : min (dist G hconn s b) (dist G hconn s b₂) ≤ dist G hconn s b := Nat.min_le_left _ _
    omega
  · have hmin : min (dist G hconn s b₁) (dist G hconn s b) ≤ dist G hconn s b := Nat.min_le_right _ _
    omega

/-! ## 5. Family A_r (r ≥ 4): dim_m(A_r) = 3 and edim_m(A_r) = r -/

inductive VA (r : Nat) where
  | L0 : VA r
  | g : Fin (r - 1) → VA r
  | u : Fin r → VA r
  | w : Fin r → VA r
  | x : Fin r → VA r
  | y : Fin r → VA r
  | v : Fin r → VA r
  deriving DecidableEq

def vaIdx {r : Nat} : VA r → Nat
  | VA.L0 => 0
  | VA.g j => 1 + 6 * j.val
  | VA.u i => 2 + 6 * i.val
  | VA.w i => 3 + 6 * i.val
  | VA.x i => 4 + 6 * i.val
  | VA.y i => 5 + 6 * i.val
  | VA.v i => 6 + 6 * i.val

theorem vaIdx_inj {r : Nat} (a b : VA r) (h : vaIdx a = vaIdx b) : a = b := by
  cases a <;> cases b <;> simp [vaIdx] at h <;>
    first | rfl | (exfalso; omega) | (exact congrArg _ (Fin.ext (by (try dsimp); all_goals omega)))

def vaToFin {r : Nat} (hr : 1 ≤ r) (z : VA r) : Fin (6 * r) :=
  match z with
  | VA.L0 => ⟨0, by omega⟩
  | VA.g j => ⟨1 + j.val, by omega⟩
  | VA.u i => ⟨r + i.val, by omega⟩
  | VA.w i => ⟨2 * r + i.val, by omega⟩
  | VA.x i => ⟨3 * r + i.val, by omega⟩
  | VA.y i => ⟨4 * r + i.val, by omega⟩
  | VA.v i => ⟨5 * r + i.val, by omega⟩

def vaOfFin {r : Nat} (hr : 1 ≤ r) (k : Fin (6 * r)) : VA r :=
  if h0 : k.val = 0 then VA.L0
  else if h1 : k.val < r then VA.g ⟨k.val - 1, by omega⟩
  else if h2 : k.val < 2 * r then VA.u ⟨k.val - r, by omega⟩
  else if h3 : k.val < 3 * r then VA.w ⟨k.val - 2 * r, by omega⟩
  else if h4 : k.val < 4 * r then VA.x ⟨k.val - 3 * r, by omega⟩
  else if h5 : k.val < 5 * r then VA.y ⟨k.val - 4 * r, by omega⟩
  else VA.v ⟨k.val - 5 * r, by omega⟩

theorem vaOfFin_toFin {r : Nat} (hr : 1 ≤ r) (z : VA r) :
    vaOfFin hr (vaToFin hr z) = z := by
  cases z with
  | L0 => simp [vaToFin, vaOfFin]
  | g j =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exact congrArg VA.g (Fin.ext (by (try dsimp); all_goals omega))
      · exfalso; omega
  | u i =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exact congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega))
        · exfalso; omega
  | w i =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exfalso; omega
        · split
          · exact congrArg VA.w (Fin.ext (by (try dsimp); all_goals omega))
          · exfalso; omega
  | x i =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exfalso; omega
        · split
          · exfalso; omega
          · split
            · exact congrArg VA.x (Fin.ext (by (try dsimp); all_goals omega))
            · exfalso; omega
  | y i =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exfalso; omega
        · split
          · exfalso; omega
          · split
            · exfalso; omega
            · split
              · exact congrArg VA.y (Fin.ext (by (try dsimp); all_goals omega))
              · exfalso; omega
  | v i =>
    unfold vaToFin vaOfFin; dsimp only
    split
    · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exfalso; omega
        · split
          · exfalso; omega
          · split
            · exfalso; omega
            · split
              · exfalso; omega
              · exact congrArg VA.v (Fin.ext (by (try dsimp); all_goals omega))

theorem vaToFin_ofFin {r : Nat} (hr : 1 ≤ r) (k : Fin (6 * r)) :
    vaToFin hr (vaOfFin hr k) = k := by
  rcases k with ⟨k, hk⟩
  unfold vaOfFin; dsimp only
  split
  · simp [vaToFin, *]
  · split
    · simp [vaToFin]; omega
    · split
      · simp [vaToFin]; omega
      · split
        · simp [vaToFin]; omega
        · split
          · simp [vaToFin]; omega
          · split
            · simp [vaToFin]; omega
            · simp [vaToFin]; omega

def dirAdjA (r : Nat) (z₁ z₂ : VA r) : Prop :=
  match z₁, z₂ with
  | VA.L0, VA.u i => i.val = 0
  | VA.u i, VA.w j => i.val = j.val
  | VA.w i, VA.v j => i.val = j.val
  | VA.u i, VA.x j => i.val = j.val ∧ i.val + 1 < r
  | VA.u i, VA.y j => i.val = j.val ∧ i.val + 1 = r
  | VA.x i, VA.w j => i.val = j.val
  | VA.x i, VA.y j => i.val = j.val
  | VA.y i, VA.v j => i.val = j.val ∧ i.val + 1 < r
  | VA.x i, VA.v j => i.val = j.val ∧ i.val + 1 = r
  | VA.v i, VA.g j => i.val = j.val
  | VA.g j, VA.u i => i.val = j.val + 1
  | _, _ => False

def graphA (r : Nat) : SimpleGraph (VA r) where
  adj z₁ z₂ := dirAdjA r z₁ z₂ ∨ dirAdjA r z₂ z₁
  symm := Or.symm
  loopless := by
    intro z h
    cases z <;> rcases h with h | h <;> simp [dirAdjA] at h

theorem connectedA (r : Nat) (hr : 1 ≤ r) : Connected (graphA r) := by
  have hL0_u0 : Walk (graphA r) VA.L0 (VA.u ⟨0, hr⟩) 1 :=
    Walk.cons (Or.inl (by simp [dirAdjA])) Walk.nil
  have hL0_u : ∀ k (hk : k < r), Walk (graphA r) VA.L0 (VA.u ⟨k, hk⟩) (4 * k + 1) := by
    intro k
    induction k with
    | zero => intro hk; exact hL0_u0
    | succ k ih =>
      intro hk
      have hkr : k < r := by omega
      have hkj : k < r - 1 := by omega
      have hu : Walk (graphA r) VA.L0 (VA.u ⟨k, hkr⟩) (4 * k + 1) := ih hkr
      have huw : (graphA r).adj (VA.u ⟨k, hkr⟩) (VA.w ⟨k, hkr⟩) := Or.inl (by simp [dirAdjA])
      have hwv : (graphA r).adj (VA.w ⟨k, hkr⟩) (VA.v ⟨k, hkr⟩) := Or.inl (by simp [dirAdjA])
      have hvg : (graphA r).adj (VA.v ⟨k, hkr⟩) (VA.g ⟨k, hkj⟩) := Or.inl (by simp [dirAdjA])
      have hgu : (graphA r).adj (VA.g ⟨k, hkj⟩) (VA.u ⟨k + 1, hk⟩) := Or.inl (by simp [dirAdjA])
      have step4 := Walk.cons huw (Walk.cons hwv (Walk.cons hvg (Walk.cons hgu Walk.nil)))
      simpa [Nat.mul_succ, Nat.add_assoc] using walk_append hu step4
  have hL0_any : ∀ z : VA r, ∃ d, Walk (graphA r) VA.L0 z d := by
    intro z
    cases z with
    | L0 => exact ⟨0, Walk.nil⟩
    | u i => exact ⟨4 * i.val + 1, hL0_u i.val i.isLt⟩
    | w i =>
      exact ⟨4 * i.val + 2, walk_snoc (hL0_u i.val i.isLt) (Or.inl (by simp [dirAdjA]))⟩
    | v i =>
      have w1 := walk_snoc (hL0_u i.val i.isLt) (Or.inl (by simp [dirAdjA] : dirAdjA r (VA.u i) (VA.w i)))
      exact ⟨4 * i.val + 3, walk_snoc w1 (Or.inl (by simp [dirAdjA]))⟩
    | g j =>
      have hvr : j.val < r := by omega
      have w1 := walk_snoc (hL0_u j.val hvr) (Or.inl (by simp [dirAdjA] : dirAdjA r (VA.u ⟨j.val, hvr⟩) (VA.w ⟨j.val, hvr⟩)))
      have w2 := walk_snoc w1 (Or.inl (by simp [dirAdjA] : dirAdjA r (VA.w ⟨j.val, hvr⟩) (VA.v ⟨j.val, hvr⟩)))
      exact ⟨4 * j.val + 4, walk_snoc w2 (Or.inl (by simp [dirAdjA]))⟩
    | x i =>
      have w1 := walk_snoc (hL0_u i.val i.isLt) (Or.inl (by simp [dirAdjA] : dirAdjA r (VA.u i) (VA.w i)))
      exact ⟨4 * i.val + 3, walk_snoc w1 (Or.inr (by simp [dirAdjA]))⟩
    | y i =>
      have w1 := walk_snoc (hL0_u i.val i.isLt) (Or.inl (by simp [dirAdjA] : dirAdjA r (VA.u i) (VA.w i)))
      have w2 := walk_snoc w1 (Or.inr (by simp [dirAdjA] : dirAdjA r (VA.x i) (VA.w i)))
      exact ⟨4 * i.val + 4, walk_snoc w2 (Or.inl (by simp [dirAdjA]))⟩
  intro z₁ z₂
  rcases hL0_any z₁ with ⟨d₁, h₁⟩
  rcases hL0_any z₂ with ⟨d₂, h₂⟩
  exact ⟨d₁ + d₂, walk_append (walk_reverse h₁) h₂⟩

private def potU0A (r : Nat) : VA r → Nat
  | VA.L0 => 1
  | VA.u i => 4 * i.val
  | VA.w i => 4 * i.val + 1
  | VA.x i => if i.val + 1 < r then 4 * i.val + 1 else 4 * i.val + 2
  | VA.y i => if i.val + 1 < r then 4 * i.val + 2 else 4 * i.val + 1
  | VA.v i => 4 * i.val + 2
  | VA.g j => 4 * j.val + 3

private theorem distA_u0 (r : Nat) (hr : 1 ≤ r) :
    ∀ z : VA r, dist (graphA r) (connectedA r hr) z (VA.u ⟨0, hr⟩) = potU0A r z := by
  apply dist_eq_of_potential (graphA r) (connectedA r hr) (VA.u ⟨0, hr⟩) (potU0A r)
  · simp [potU0A]
  · intro z hz
    cases z <;> simp [potU0A] at hz
    · rename_i i; exact congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega))
    · split at hz <;> omega
    · split at hz <;> omega
  · intro z₁ z₂ hadj
    have hdir : ∀ a b, dirAdjA r a b → potU0A r b ≤ potU0A r a + 1 ∧ potU0A r a ≤ potU0A r b + 1 := by
      intro a b hab
      cases a <;> cases b <;> simp [dirAdjA] at hab <;> simp [potU0A] <;>
        (try split) <;> (try split) <;> omega
    rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 => exact ⟨VA.u ⟨0, hr⟩, Or.inl (by simp [dirAdjA]), by simp [potU0A]⟩
    | u i =>
      by_cases hi0 : i.val = 0
      · simp [potU0A, hi0] at hpos
      · have hj : i.val - 1 < r - 1 := by omega
        refine ⟨VA.g ⟨i.val - 1, hj⟩, Or.inr (by simp [dirAdjA]; omega), ?_⟩
        simp [potU0A]; omega
    | w i =>
      exact ⟨VA.u i, Or.inr (by simp [dirAdjA]), by simp [potU0A]⟩
    | v i =>
      exact ⟨VA.w i, Or.inr (by simp [dirAdjA]), by simp [potU0A]⟩
    | g j =>
      have hvr : j.val < r := by omega
      exact ⟨VA.v ⟨j.val, hvr⟩, Or.inr (by simp [dirAdjA]), by simp [potU0A]⟩
    | x i =>
      by_cases hi : i.val + 1 < r
      · refine ⟨VA.u i, Or.inr (by simp [dirAdjA, hi]), ?_⟩
        simp [potU0A, hi]
      · refine ⟨VA.y i, Or.inl (by simp [dirAdjA]), ?_⟩
        simp [potU0A, hi]
    | y i =>
      by_cases hi : i.val + 1 < r
      · refine ⟨VA.x i, Or.inr (by simp [dirAdjA]), ?_⟩
        simp [potU0A, hi]
      · have heq : i.val + 1 = r := by omega
        refine ⟨VA.u i, Or.inr (by simp [dirAdjA, heq]), ?_⟩
        simp [potU0A, hi]

private def potL0A (r : Nat) : VA r → Nat
  | VA.L0 => 0
  | z => potU0A r z + 1

private theorem distA_L0 (r : Nat) (hr : 1 ≤ r) :
    ∀ z : VA r, dist (graphA r) (connectedA r hr) z VA.L0 = potL0A r z := by
  apply dist_eq_of_potential (graphA r) (connectedA r hr) VA.L0 (potL0A r)
  · rfl
  · intro z hz
    cases z <;> simp [potL0A, potU0A] at hz
    rfl
  · intro z₁ z₂ hadj
    have hdir : ∀ a b, dirAdjA r a b → potL0A r b ≤ potL0A r a + 1 ∧ potL0A r a ≤ potL0A r b + 1 := by
      intro a b hab
      cases a <;> cases b <;> simp [dirAdjA] at hab <;> simp [potL0A, potU0A] <;>
        (try split) <;> (try split) <;> omega
    rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 => simp [potL0A] at hpos
    | u i =>
      by_cases hi0 : i.val = 0
      · refine ⟨VA.L0, Or.inr (by simp [dirAdjA, hi0]), ?_⟩
        simp [potL0A, potU0A, hi0]
      · have hj : i.val - 1 < r - 1 := by omega
        refine ⟨VA.g ⟨i.val - 1, hj⟩, Or.inr (by simp [dirAdjA]; omega), ?_⟩
        simp [potL0A, potU0A]; omega
    | w i =>
      exact ⟨VA.u i, Or.inr (by simp [dirAdjA]), by simp [potL0A, potU0A]⟩
    | v i =>
      exact ⟨VA.w i, Or.inr (by simp [dirAdjA]), by simp [potL0A, potU0A]⟩
    | g j =>
      have hvr : j.val < r := by omega
      exact ⟨VA.v ⟨j.val, hvr⟩, Or.inr (by simp [dirAdjA]), by simp [potL0A, potU0A]⟩
    | x i =>
      by_cases hi : i.val + 1 < r
      · exact ⟨VA.u i, Or.inr (by simp [dirAdjA, hi]), by simp [potL0A, potU0A, hi]⟩
      · exact ⟨VA.y i, Or.inl (by simp [dirAdjA]), by simp [potL0A, potU0A, hi]⟩
    | y i =>
      by_cases hi : i.val + 1 < r
      · exact ⟨VA.x i, Or.inr (by simp [dirAdjA]), by simp [potL0A, potU0A, hi]⟩
      · have heq : i.val + 1 = r := by omega
        exact ⟨VA.u i, Or.inr (by simp [dirAdjA, heq]), by simp [potL0A, potU0A, hi]⟩

private def potVRA (r : Nat) : VA r → Nat
  | VA.L0 => 4 * r - 1
  | VA.u i => 4 * (r - 1 - i.val) + 2
  | VA.w i => 4 * (r - 1 - i.val) + 1
  | VA.x i => if i.val + 1 < r then 4 * (r - 1 - i.val) + 2 else 4 * (r - 1 - i.val) + 1
  | VA.y i => if i.val + 1 < r then 4 * (r - 1 - i.val) + 1 else 4 * (r - 1 - i.val) + 2
  | VA.v i => 4 * (r - 1 - i.val)
  | VA.g j => 4 * (r - 1 - j.val) - 1

private theorem distA_vR (r : Nat) (hr : 1 ≤ r) :
    ∀ z : VA r, dist (graphA r) (connectedA r hr) z (VA.v ⟨r - 1, by omega⟩) = potVRA r z := by
  apply dist_eq_of_potential (graphA r) (connectedA r hr) (VA.v ⟨r - 1, by omega⟩) (potVRA r)
  · simp [potVRA]
  · intro z hz
    cases z <;> simp [potVRA] at hz
    · omega
    · rename_i j; have := j.isLt; omega
    · split at hz <;> omega
    · split at hz <;> omega
    · rename_i i; exact congrArg VA.v (Fin.ext (by (try dsimp); all_goals omega))
  · intro z₁ z₂ hadj
    have hdir : ∀ a b, dirAdjA r a b → potVRA r b ≤ potVRA r a + 1 ∧ potVRA r a ≤ potVRA r b + 1 := by
      intro a b hab
      cases a <;> cases b <;> simp [dirAdjA] at hab <;> simp [potVRA] <;>
        (try split) <;> (try split) <;> omega
    rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 =>
      refine ⟨VA.u ⟨0, hr⟩, Or.inl (by simp [dirAdjA]), ?_⟩
      simp [potVRA]; omega
    | v i =>
      by_cases hir : i.val + 1 < r
      · refine ⟨VA.g ⟨i.val, by omega⟩, Or.inl (by simp [dirAdjA]), ?_⟩
        simp [potVRA]; omega
      · simp [potVRA, show r - 1 - i.val = 0 by omega] at hpos
    | g j =>
      refine ⟨VA.u ⟨j.val + 1, by omega⟩, Or.inl (by simp [dirAdjA]), ?_⟩
      simp [potVRA]; omega
    | u i =>
      exact ⟨VA.w i, Or.inl (by simp [dirAdjA]), by simp [potVRA]⟩
    | w i =>
      exact ⟨VA.v i, Or.inl (by simp [dirAdjA]), by simp [potVRA]⟩
    | x i =>
      by_cases hir : i.val + 1 < r
      · exact ⟨VA.w i, Or.inl (by simp [dirAdjA]), by simp [potVRA, hir]⟩
      · have heq : i.val + 1 = r := by omega
        exact ⟨VA.v i, Or.inl (by simp [dirAdjA, heq]), by simp [potVRA, hir]⟩
    | y i =>
      by_cases hir : i.val + 1 < r
      · exact ⟨VA.v i, Or.inl (by simp [dirAdjA, hir]), by simp [potVRA, hir]⟩
      · exact ⟨VA.x i, Or.inr (by simp [dirAdjA]), by simp [potVRA, hir]⟩

theorem hasMultisetDim_A (r : Nat) (hr : 4 ≤ r) :
    HasMultisetDim (graphA r) (connectedA r (by omega)) 3 := by
  have hr1 : 1 ≤ r := by omega
  let u0 : VA r := VA.u ⟨0, hr1⟩
  let vR : VA r := VA.v ⟨r - 1, by omega⟩
  constructor
  · refine ⟨[VA.L0, u0, vR], rfl, by simp, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
      · intro hm
        dsimp only [u0, vR] at hm
        simp only [List.mem_cons] at hm
        rcases hm with h | h | h
        · cases h
        · cases h
        · cases h
      · intro hm
        dsimp only [u0, vR] at hm
        simp only [List.mem_cons] at hm
        rcases hm with h | h
        · cases h
        · cases h
    · have hL0_inj : ∀ z, MultisetEq ([VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) VA.L0))
          ([VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) z)) → z = VA.L0 := by
        intro z hmeq
        have h0 : 0 ∈ ([VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) z)) := by
          apply (mem_iff_of_multisetEq hmeq 0).mp
          simp only [List.mem_map, List.mem_cons]
          exact ⟨VA.L0, Or.inl rfl, dist_self _ _ _⟩
        simp only [List.mem_map, List.mem_cons] at h0
        rcases h0 with ⟨s, hs, hds⟩
        have hzs : z = s := (dist_eq_zero_iff (graphA r) (connectedA r hr1) z s).mp hds
        subst hzs
        have hm0 : [VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) VA.L0) = [0, 1, 4 * r - 1] := by
          dsimp only [u0, vR]
          simp only [List.map_cons, List.map_nil, dist_self, dist_symm (graphA r) (connectedA r hr1) VA.L0,
              distA_L0 r hr1, potL0A, potU0A]
          refine congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (· :: []) (by omega)))
        rcases hs with rfl | rfl | rfl | hm
        · rfl
        · have hmem : 4 * r - 1 ∈ [VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) u0) := by
            apply (mem_iff_of_multisetEq hmeq (4 * r - 1)).mp
            rw [hm0]; simp
          have hm1 : [VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) u0) = [1, 0, 4 * r - 2] := by
            dsimp only [u0, vR]
            simp only [List.map_cons, List.map_nil, dist_self, distA_L0 r hr1, distA_vR r hr1, potL0A, potU0A, potVRA]
            refine congrArg (1 :: ·) (congrArg (0 :: ·) (congrArg (· :: []) (by omega)))
          rw [hm1] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exfalso; rcases hmem with h | h | h <;> omega
        · have hmem : 1 ∈ [VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) vR) := by
            apply (mem_iff_of_multisetEq hmeq 1).mp
            rw [hm0]; simp
          have hdL : dist (graphA r) (connectedA r hr1) vR VA.L0 = 4 * r - 1 := by
            dsimp only [vR]; rw [distA_L0 r hr1]; simp [potL0A, potU0A]; omega
          have hdu : dist (graphA r) (connectedA r hr1) vR u0 = 4 * r - 2 := by
            dsimp only [u0, vR]; rw [distA_u0 r hr1]; simp [potU0A]; omega
          have hm2 : [VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) vR) = [4 * r - 1, 4 * r - 2, 0] := by
            simp only [List.map_cons, List.map_nil, hdL, hdu, dist_self]
          rw [hm2] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exfalso; rcases hmem with h | h | h <;> omega
        · cases hm
      have hpot_sum : ∀ z : VA r, z ≠ VA.L0 →
          potU0A r z + potVRA r z = 4 * r - 2 ∨ potU0A r z + potVRA r z = 4 * r - 1 := by
        intro z hz
        cases z with
        | L0 => exact absurd rfl hz
        | g j => simp [potU0A, potVRA]; omega
        | u i => simp [potU0A, potVRA]; omega
        | w i => simp [potU0A, potVRA]; omega
        | v i => simp [potU0A, potVRA]; omega
        | x i => simp [potU0A, potVRA]; by_cases h : i.val + 1 < r <;> simp [h] <;> omega
        | y i => simp [potU0A, potVRA]; by_cases h : i.val + 1 < r <;> simp [h] <;> omega
      have hnonL0 : ∀ z₁ z₂ : VA r, z₁ ≠ VA.L0 → z₂ ≠ VA.L0 →
          MultisetEq ([VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) z₁))
                     ([VA.L0, u0, vR].map (dist (graphA r) (connectedA r hr1) z₂)) → z₁ = z₂ := by
        intro z₁ z₂ hz1 hz2 hmeq
        have hpL : ∀ z : VA r, z ≠ VA.L0 → potL0A r z = potU0A r z + 1 := by
          intro z hz; cases z <;> first | (exact absurd rfl hz) | rfl
        have hm' : MultisetEq
            [potU0A r z₁, potU0A r z₁ + 1, potVRA r z₁]
            [potU0A r z₂, potU0A r z₂ + 1, potVRA r z₂] := by
          intro val
          have hval := hmeq val
          dsimp only [u0, vR] at hval
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
              List.map_cons, List.map_cons, List.map_cons, List.map_nil,
              distA_L0 r hr1, distA_u0 r hr1, distA_vR r hr1,
              distA_L0 r hr1, distA_u0 r hr1, distA_vR r hr1,
              hpL z₁ hz1, hpL z₂ hz2] at hval
          simp only [countVal] at hval ⊢
          omega
        rcases multiset3_consec_eq hm' with ⟨ha, hb⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · cases z₁ <;> cases z₂ <;> simp [potU0A, potVRA] at ha hb <;>
            first
            | (exfalso; exact hz1 rfl)
            | (exfalso; exact hz2 rfl)
            | (exfalso; omega)
            | exact congrArg VA.g (Fin.ext (by (try dsimp); all_goals omega))
            | exact congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega))
            | exact congrArg VA.w (Fin.ext (by (try dsimp); all_goals omega))
            | exact congrArg VA.v (Fin.ext (by (try dsimp); all_goals omega))
            | ((try split at ha) <;> (try split at ha) <;> (try split at hb) <;> (try omega) <;>
                first
                | exact congrArg VA.x (Fin.ext (by (try dsimp); all_goals omega))
                | exact congrArg VA.y (Fin.ext (by (try dsimp); all_goals omega)))
        · have hs1 := hpot_sum z₁ hz1
          have hs2 := hpot_sum z₂ hz2
          omega
        · have hs1 := hpot_sum z₁ hz1
          have hs2 := hpot_sum z₂ hz2
          omega
      intro z₁ z₂ hmeq
      by_cases hz1 : z₁ = VA.L0
      · subst hz1; exact (hL0_inj z₂ hmeq).symm
      · by_cases hz2 : z₂ = VA.L0
        · subst hz2; exact hL0_inj z₁ (multisetEq_symm hmeq)
        · exact hnonL0 z₁ z₂ hz1 hz2 hmeq
  · intro S hres
    exact mdim_ge_three (graphA r) (connectedA r hr1)
      (VA.w ⟨0, hr1⟩) (VA.u ⟨0, hr1⟩) (VA.v ⟨0, hr1⟩) (VA.x ⟨0, hr1⟩)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (Or.inr (by simp [dirAdjA])) (Or.inl (by simp [dirAdjA])) (Or.inr (by simp [dirAdjA])) hres

private theorem adjA_cut_w {r : Nat} (b : VA r) (i : Fin r)
    (h : (graphA r).adj b (VA.w i)) : b = VA.u i ∨ b = VA.v i ∨ b = VA.x i := by
  cases b <;> rcases h with h | h <;> simp [dirAdjA] at h
  · left; exact congrArg VA.u (Fin.ext h)
  · right; right; exact congrArg VA.x (Fin.ext h)
  · right; left; exact congrArg VA.v (Fin.ext h.symm)

private theorem adjA_cut_x {r : Nat} (b : VA r) (i : Fin r)
    (h : (graphA r).adj b (VA.x i)) : b = VA.u i ∨ b = VA.v i ∨ b = VA.w i ∨ b = VA.y i := by
  cases b <;> rcases h with h | h <;> simp [dirAdjA] at h
  · left; exact congrArg VA.u (Fin.ext h.1)
  · right; right; left; exact congrArg VA.w (Fin.ext h.symm)
  · right; right; right; exact congrArg VA.y (Fin.ext h.symm)
  · right; left; exact congrArg VA.v (Fin.ext h.1.symm)

private theorem adjA_cut_y {r : Nat} (b : VA r) (i : Fin r)
    (h : (graphA r).adj b (VA.y i)) : b = VA.u i ∨ b = VA.v i ∨ b = VA.x i := by
  cases b <;> rcases h with h | h <;> simp [dirAdjA] at h
  · left; exact congrArg VA.u (Fin.ext h.1)
  · right; right; exact congrArg VA.x (Fin.ext h)
  · right; left; exact congrArg VA.v (Fin.ext h.1.symm)

private theorem list_map_eq_on {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons]
    rw [h x (List.mem_cons_self ..), list_map_eq_on (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem medimA_ge (r : Nat) (hr : 1 ≤ r) {S : List (VA r)}
    (hres : IsEdgeMultisetResolving (graphA r) (connectedA r hr) S) : r ≤ S.length := by
  let P : Fin r → VA r → Prop := fun i z => z = VA.w i ∨ z = VA.y i
  have hdisj : ∀ i j z, P i z → P j z → i = j := by
    intro i j z hi hj
    rcases hi with rfl | rfl <;> rcases hj with h | h <;> cases h <;> rfl
  have hhits : ∀ i : Fin r, ∃ s ∈ S, P i s := by
    intro i
    apply Classical.byContradiction
    intro hno
    let R : VA r → Prop := fun z => z = VA.w i ∨ z = VA.x i ∨ z = VA.y i
    have hcut : ∀ b t', ¬ R b → R t' → (graphA r).adj b t' → b = VA.u i ∨ b = VA.v i := by
      intro b t' hnb ht' hadj
      rcases ht' with rfl | rfl | rfl
      · rcases adjA_cut_w b i hadj with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd (Or.inr (Or.inl rfl)) hnb
      · rcases adjA_cut_x b i hadj with rfl | rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd (Or.inl rfl) hnb
        · exact absurd (Or.inr (Or.inr rfl)) hnb
      · rcases adjA_cut_y b i hadj with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd (Or.inr (Or.inl rfl)) hnb
    have heq_on_S : ∀ s ∈ S,
        edgeDist (graphA r) (connectedA r hr) (VA.w i, VA.x i) s =
        edgeDist (graphA r) (connectedA r hr) (VA.x i, VA.y i) s := by
      intro s hs
      have hns : ¬ P i s := fun hp => hno ⟨s, hs, hp⟩
      by_cases hsx : s = VA.x i
      · subst hsx
        simp [edgeDist, dist_self]
      · have hnr : ¬ R s := by
          intro hr_s
          rcases hr_s with h | h | h
          · exact hns (Or.inl h)
          · exact hsx h
          · exact hns (Or.inr h)
        have hlb_w := dist_ge_min_boundary (connectedA r hr) R (VA.u i) (VA.v i) hcut hnr
          (Or.inl rfl : R (VA.w i))
        have hlb_x := dist_ge_min_boundary (connectedA r hr) R (VA.u i) (VA.v i) hcut hnr
          (Or.inr (Or.inl rfl) : R (VA.x i))
        have hlb_y := dist_ge_min_boundary (connectedA r hr) R (VA.u i) (VA.v i) hcut hnr
          (Or.inr (Or.inr rfl) : R (VA.y i))
        have huw : dist (graphA r) (connectedA r hr) (VA.u i) (VA.w i) = 1 :=
          dist_eq_one_of_adj (Or.inl (by simp [dirAdjA]))
        have hvw : dist (graphA r) (connectedA r hr) (VA.v i) (VA.w i) = 1 :=
          dist_eq_one_of_adj (Or.inr (by simp [dirAdjA]))
        have huxy : dist (graphA r) (connectedA r hr) (VA.u i) (VA.x i) = 1 ∨
            dist (graphA r) (connectedA r hr) (VA.u i) (VA.y i) = 1 := by
          by_cases hir : i.val + 1 < r
          · left; exact dist_eq_one_of_adj (Or.inl (by simp [dirAdjA, hir]))
          · right; exact dist_eq_one_of_adj (Or.inl (by simp [dirAdjA]; omega))
        have hvxy : dist (graphA r) (connectedA r hr) (VA.v i) (VA.x i) = 1 ∨
            dist (graphA r) (connectedA r hr) (VA.v i) (VA.y i) = 1 := by
          by_cases hir : i.val + 1 < r
          · right; exact dist_eq_one_of_adj (Or.inr (by simp [dirAdjA, hir]))
          · left; exact dist_eq_one_of_adj (Or.inr (by simp [dirAdjA]; omega))
        have hub_w : dist (graphA r) (connectedA r hr) s (VA.w i) ≤
            min (dist (graphA r) (connectedA r hr) s (VA.u i))
                (dist (graphA r) (connectedA r hr) s (VA.v i)) + 1 := by
          have t1 := dist_triangle (graphA r) (connectedA r hr) s (VA.u i) (VA.w i)
          have t2 := dist_triangle (graphA r) (connectedA r hr) s (VA.v i) (VA.w i)
          rw [huw] at t1; rw [hvw] at t2
          omega
        have hub_xy : min (dist (graphA r) (connectedA r hr) s (VA.x i))
                          (dist (graphA r) (connectedA r hr) s (VA.y i)) ≤
            min (dist (graphA r) (connectedA r hr) s (VA.u i))
                (dist (graphA r) (connectedA r hr) s (VA.v i)) + 1 := by
          have tu : min (dist (graphA r) (connectedA r hr) s (VA.x i))
                        (dist (graphA r) (connectedA r hr) s (VA.y i)) ≤
                    dist (graphA r) (connectedA r hr) s (VA.u i) + 1 := by
            rcases huxy with h | h
            · have t := dist_triangle (graphA r) (connectedA r hr) s (VA.u i) (VA.x i)
              rw [h] at t; omega
            · have t := dist_triangle (graphA r) (connectedA r hr) s (VA.u i) (VA.y i)
              rw [h] at t; omega
          have tv : min (dist (graphA r) (connectedA r hr) s (VA.x i))
                        (dist (graphA r) (connectedA r hr) s (VA.y i)) ≤
                    dist (graphA r) (connectedA r hr) s (VA.v i) + 1 := by
            rcases hvxy with h | h
            · have t := dist_triangle (graphA r) (connectedA r hr) s (VA.v i) (VA.x i)
              rw [h] at t; omega
            · have t := dist_triangle (graphA r) (connectedA r hr) s (VA.v i) (VA.y i)
              rw [h] at t; omega
          omega
        unfold edgeDist; dsimp only
        rw [dist_symm (graphA r) (connectedA r hr) (VA.w i) s,
            dist_symm (graphA r) (connectedA r hr) (VA.x i) s,
            dist_symm (graphA r) (connectedA r hr) (VA.y i) s]
        omega
    have hmeq : MultisetEq (S.map (edgeDist (graphA r) (connectedA r hr) (VA.w i, VA.x i)))
                           (S.map (edgeDist (graphA r) (connectedA r hr) (VA.x i, VA.y i))) := by
      rw [list_map_eq_on heq_on_S]
      exact multisetEq_refl _
    have he1 : (graphA r).adj (VA.w i) (VA.x i) := Or.inr (by simp [dirAdjA])
    have he2 : (graphA r).adj (VA.x i) (VA.y i) := Or.inl (by simp [dirAdjA])
    rcases hres.2.2 _ _ he1 he2 hmeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1; cases h1
    · dsimp only at h1; cases h1
  exact nodup_length_ge_of_disjoint_hits vaIdx vaIdx_inj P hdisj hres.2.1 hhits

/-! ### Interval Aggregation Helpers for Multi-Vertex Resolving Sets -/

private def icoCount (p : Nat → Bool) (g : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => icoCount p g lo len + (if p (g (lo + len)) then 1 else 0)

private def icoMax (p : Nat → Bool) (g : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => max (icoMax p g lo len) (if p (g (lo + len)) then g (lo + len) else 0)

private def icoMin (D : Nat) (g : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => D
  | len + 1 => min (icoMin D g lo len) (g (lo + len))

private theorem countPred_finList_eq_icoCount (p : Nat → Bool) :
    ∀ (r : Nat) (f : Fin r → Nat),
      countPred p ((finList r).map f) =
        icoCount p (fun k => if h : k < r then f ⟨k, h⟩ else 0) 0 r
  | 0, _ => rfl
  | r + 1, f => by
    simp only [finList, List.map_cons, List.map_map, countPred, icoCount, Nat.zero_add]
    have hlt_r : (r < r + 1) := Nat.lt_succ_self r
    simp only [hlt_r, ↓reduceDIte]
    let f' : Fin r → Nat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmap : List.map (f ∘ fun i : Fin r => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (finList r) =
        (finList r).map f' := rfl
    rw [hmap, countPred_finList_eq_icoCount p r f']
    have hcongr : ∀ n (hn : n ≤ r),
        icoCount p (fun k => if h : k < r then f' ⟨k, h⟩ else 0) 0 n =
        icoCount p (fun k => if h : k < r + 1 then f ⟨k, h⟩ else 0) 0 n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [icoCount, Nat.zero_add]
        rw [ihn (by omega)]
        have hk1 : n < r := by omega
        have hk2 : n < r + 1 := by omega
        simp [hk1, hk2, f']
    rw [hcongr r (Nat.le_refl r), Nat.add_comm]

private theorem maxPredList_finList_eq_icoMax (p : Nat → Bool) :
    ∀ (r : Nat) (f : Fin r → Nat),
      maxPredList p ((finList r).map f) =
        icoMax p (fun k => if h : k < r then f ⟨k, h⟩ else 0) 0 r
  | 0, _ => rfl
  | r + 1, f => by
    simp only [finList, List.map_cons, List.map_map, maxPredList, icoMax, Nat.zero_add]
    have hlt_r : (r < r + 1) := Nat.lt_succ_self r
    simp only [hlt_r, ↓reduceDIte]
    let f' : Fin r → Nat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmap : List.map (f ∘ fun i : Fin r => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (finList r) =
        (finList r).map f' := rfl
    rw [hmap, maxPredList_finList_eq_icoMax p r f']
    have hcongr : ∀ n (hn : n ≤ r),
        icoMax p (fun k => if h : k < r then f' ⟨k, h⟩ else 0) 0 n =
        icoMax p (fun k => if h : k < r + 1 then f ⟨k, h⟩ else 0) 0 n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [icoMax, Nat.zero_add]
        rw [ihn (by omega)]
        have hk1 : n < r := by omega
        have hk2 : n < r + 1 := by omega
        simp [hk1, hk2, f']
    rw [hcongr r (Nat.le_refl r)]
    by_cases hp : p (f ⟨r, hlt_r⟩) = true
    · simp only [hp, ↓reduceIte]; exact Nat.max_comm _ _
    · simp [hp]

private theorem minPredList_finList_eq_icoMin (D : Nat) :
    ∀ (r : Nat) (f : Fin r → Nat),
      minPredList (fun _ => true) D ((finList r).map f) =
        icoMin D (fun k => if h : k < r then f ⟨k, h⟩ else 0) 0 r
  | 0, _ => rfl
  | r + 1, f => by
    simp only [finList, List.map_cons, List.map_map, minPredList, ↓reduceIte, icoMin, Nat.zero_add]
    have hlt_r : (r < r + 1) := Nat.lt_succ_self r
    simp only [hlt_r, ↓reduceDIte]
    let f' : Fin r → Nat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmap : List.map (f ∘ fun i : Fin r => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (finList r) =
        (finList r).map f' := rfl
    rw [hmap, minPredList_finList_eq_icoMin D r f']
    have hcongr : ∀ n (hn : n ≤ r),
        icoMin D (fun k => if h : k < r then f' ⟨k, h⟩ else 0) 0 n =
        icoMin D (fun k => if h : k < r + 1 then f ⟨k, h⟩ else 0) 0 n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [icoMin, Nat.zero_add]
        rw [ihn (by omega)]
        have hk1 : n < r := by omega
        have hk2 : n < r + 1 := by omega
        simp [hk1, hk2, f']
    rw [hcongr r (Nat.le_refl r), Nat.min_comm]

private theorem icoCount_congr (p : Nat → Bool) {g₁ g₂ : Nat → Nat} {lo : Nat} :
    ∀ len, (∀ k, lo ≤ k → k < lo + len → g₁ k = g₂ k) →
      icoCount p g₁ lo len = icoCount p g₂ lo len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoCount]
    rw [icoCount_congr p len (fun k hk1 hk2 => h k hk1 (by omega)),
        h (lo + len) (by omega) (by omega)]

private theorem icoMax_congr (p : Nat → Bool) {g₁ g₂ : Nat → Nat} {lo : Nat} :
    ∀ len, (∀ k, lo ≤ k → k < lo + len → g₁ k = g₂ k) →
      icoMax p g₁ lo len = icoMax p g₂ lo len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoMax]
    rw [icoMax_congr p len (fun k hk1 hk2 => h k hk1 (by omega)),
        h (lo + len) (by omega) (by omega)]

private theorem icoMin_congr (D : Nat) {g₁ g₂ : Nat → Nat} {lo : Nat} :
    ∀ len, (∀ k, lo ≤ k → k < lo + len → g₁ k = g₂ k) →
      icoMin D g₁ lo len = icoMin D g₂ lo len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoMin]
    rw [icoMin_congr D len (fun k hk1 hk2 => h k hk1 (by omega)),
        h (lo + len) (by omega) (by omega)]

private theorem icoCount_split (p : Nat → Bool) (g : Nat → Nat) (lo a : Nat) :
    ∀ b, icoCount p g lo (a + b) = icoCount p g lo a + icoCount p g (lo + a) b
  | 0 => by simp [icoCount]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from Nat.add_assoc a b 1]
    simp only [icoCount]
    rw [icoCount_split p g lo a b, show lo + (a + b) = lo + a + b from (Nat.add_assoc lo a b).symm]
    omega

private theorem icoMax_split (p : Nat → Bool) (g : Nat → Nat) (lo a : Nat) :
    ∀ b, icoMax p g lo (a + b) = max (icoMax p g lo a) (icoMax p g (lo + a) b)
  | 0 => by simp [icoMax]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from Nat.add_assoc a b 1]
    simp only [icoMax]
    rw [icoMax_split p g lo a b, show lo + (a + b) = lo + a + b from (Nat.add_assoc lo a b).symm,
        Nat.max_assoc]

private theorem icoMin_le_D (D : Nat) (g : Nat → Nat) (lo : Nat) :
    ∀ n, icoMin D g lo n ≤ D
  | 0 => Nat.le_refl D
  | n + 1 => Nat.le_trans (Nat.min_le_left _ _) (icoMin_le_D D g lo n)

private theorem icoMin_split' (D : Nat) (g : Nat → Nat) (lo a : Nat) :
    ∀ b, icoMin D g lo (a + b) = min (icoMin D g lo a) (icoMin D g (lo + a) b)
  | 0 => by simp only [Nat.add_zero, icoMin]; exact (Nat.min_eq_left (icoMin_le_D D g lo a)).symm
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from Nat.add_assoc a b 1]
    simp only [icoMin]
    rw [icoMin_split' D g lo a b, show lo + (a + b) = lo + a + b from (Nat.add_assoc lo a b).symm,
        Nat.min_assoc]

private theorem icoCount_mod4_up (m c lo : Nat) :
    ∀ len, icoCount (fun d => d % 4 == m) (fun k => c + 4 * k) lo len =
      if c % 4 == m then len else 0
  | 0 => by simp [icoCount]
  | len + 1 => by
    simp only [icoCount]
    rw [icoCount_mod4_up m c lo len]
    have hmod : (c + 4 * (lo + len)) % 4 = c % 4 := by omega
    simp only [hmod]
    by_cases hm : (c % 4 == m) = true <;> simp [hm]

private theorem icoCount_mod4_down (m c off lo : Nat) :
    ∀ len, lo + len ≤ off + 1 →
      icoCount (fun d => d % 4 == m) (fun k => c + 4 * (off - k)) lo len =
        if c % 4 == m then len else 0
  | 0, _ => by simp [icoCount]
  | len + 1, hle => by
    simp only [icoCount]
    rw [icoCount_mod4_down m c off lo len (by omega)]
    have hmod : (c + 4 * (off - (lo + len))) % 4 = c % 4 := by omega
    simp only [hmod]
    by_cases hm : (c % 4 == m) = true <;> simp [hm]

private theorem icoMax_mod4_up (m c lo : Nat) :
    ∀ len, icoMax (fun d => d % 4 == m) (fun k => c + 4 * k) lo len =
      if len = 0 then 0 else if c % 4 == m then c + 4 * (lo + len - 1) else 0
  | 0 => by simp [icoMax]
  | len + 1 => by
    simp only [icoMax]
    rw [icoMax_mod4_up m c lo len]
    have hmod : (c + 4 * (lo + len)) % 4 = c % 4 := by omega
    simp only [hmod]
    by_cases hm : (c % 4 == m) = true
    · simp only [hm, ↓reduceIte]
      cases len with
      | zero => simp
      | succ l =>
        have hle : c + 4 * (lo + (l + 1) - 1) ≤ c + 4 * (lo + (l + 1)) := by omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rw [Nat.max_eq_right hle]
        omega
    · simp [hm]

private theorem icoMax_mod4_down (m c off lo : Nat) :
    ∀ len, lo + len ≤ off + 1 →
      icoMax (fun d => d % 4 == m) (fun k => c + 4 * (off - k)) lo len =
        if len = 0 then 0 else if c % 4 == m then c + 4 * (off - lo) else 0
  | 0, _ => by simp [icoMax]
  | len + 1, hle => by
    simp only [icoMax]
    rw [icoMax_mod4_down m c off lo len (by omega)]
    have hmod : (c + 4 * (off - (lo + len))) % 4 = c % 4 := by omega
    simp only [hmod]
    by_cases hm : (c % 4 == m) = true
    · simp only [hm, ↓reduceIte]
      cases len with
      | zero => simp
      | succ l =>
        have hle' : c + 4 * (off - (lo + (l + 1))) ≤ c + 4 * (off - lo) := by omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        exact Nat.max_eq_left hle'
    · simp [hm]

private theorem icoMin_up (D c lo : Nat) :
    ∀ len, c + 4 * lo ≤ D →
      icoMin D (fun k => c + 4 * k) lo len = if len = 0 then D else c + 4 * lo
  | 0, _ => by simp [icoMin]
  | len + 1, hD => by
    simp only [icoMin]
    rw [icoMin_up D c lo len hD]
    cases len with
    | zero =>
      simp only [↓reduceIte, Nat.add_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
      exact Nat.min_eq_right hD
    | succ l =>
      have hle : c + 4 * lo ≤ c + 4 * (lo + (l + 1)) := by omega
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact Nat.min_eq_left hle

private theorem icoMin_down (D c off lo : Nat) :
    ∀ len, lo + len ≤ off + 1 → c + 4 * (off - lo) ≤ D →
      icoMin D (fun k => c + 4 * (off - k)) lo len =
        if len = 0 then D else c + 4 * (off - (lo + len - 1))
  | 0, _, _ => by simp [icoMin]
  | len + 1, hle, hD => by
    simp only [icoMin]
    cases len with
    | zero =>
      simp only [icoMin, Nat.add_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      have hle' : c + 4 * (off - lo) ≤ D := hD
      rw [Nat.min_eq_right hle']
      have h0 : lo + 1 - 1 = lo := by omega
      rw [h0]
    | succ l =>
      rw [icoMin_down D c off lo (l + 1) (by omega) hD]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      have hmin : c + 4 * (off - (lo + (l + 1))) ≤ c + 4 * (off - (lo + (l + 1) - 1)) := by omega
      rw [Nat.min_eq_right hmin]
      have heq : off - (lo + (l + 1)) = off - (lo + (l + 1 + 1) - 1) := by omega
      rw [heq]

/-! ### Exact Distance to y_j in A_r and Mod-4 Edge Multiset Resolving Proof -/

private def dSpineToY (r : Nat) (j : Fin r) (s : Nat) : Nat :=
  if j.val + 1 < r then
    if s ≤ 4 * j.val + 1 then (4 * j.val + 1 - s) + 2
    else if s = 4 * j.val + 2 then 2
    else (s - (4 * j.val + 3)) + 1
  else
    if s ≤ 4 * j.val + 1 then (4 * j.val + 1 - s) + 1
    else if s = 4 * j.val + 2 then 2
    else (s - (4 * j.val + 3)) + 2

private theorem dSpineToY_pos (r : Nat) (j : Fin r) (s : Nat) : 0 < dSpineToY r j s := by
  unfold dSpineToY
  by_cases hj : j.val + 1 < r <;> simp [hj] <;> (try split) <;> (try split) <;> omega

private theorem dSpineToY_step (r : Nat) (j : Fin r) (s : Nat) :
    dSpineToY r j (s + 1) ≤ dSpineToY r j s + 1 ∧
    dSpineToY r j s ≤ dSpineToY r j (s + 1) + 1 := by
  unfold dSpineToY
  by_cases hj : j.val + 1 < r <;> simp [hj] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem dSpineToY_two_step (r : Nat) (j : Fin r) (s : Nat) :
    dSpineToY r j (s + 2) ≤ dSpineToY r j s + 2 ∧
    dSpineToY r j s ≤ dSpineToY r j (s + 2) + 2 := by
  have h1 := dSpineToY_step r j s
  have h2 := dSpineToY_step r j (s + 1)
  rw [show s + 2 = s + 1 + 1 from rfl]
  omega

private theorem dSpineToY_cell (r : Nat) (j : Fin r) (i : Nat) :
    dSpineToY r j (4 * i + 2) ≤ dSpineToY r j (4 * i + 1) + 1 ∧
    dSpineToY r j (4 * i + 1) ≤ dSpineToY r j (4 * i + 2) + 1 ∧
    dSpineToY r j (4 * i + 3) ≤ dSpineToY r j (4 * i + 2) + 1 ∧
    dSpineToY r j (4 * i + 2) ≤ dSpineToY r j (4 * i + 3) + 1 ∧
    dSpineToY r j (4 * i + 3) ≤ dSpineToY r j (4 * i + 1) + 2 ∧
    dSpineToY r j (4 * i + 1) ≤ dSpineToY r j (4 * i + 3) + 2 := by
  have s1 := dSpineToY_step r j (4 * i + 1)
  have s2 := dSpineToY_step r j (4 * i + 2)
  rw [show 4 * i + 1 + 1 = 4 * i + 2 by omega] at s1
  rw [show 4 * i + 2 + 1 = 4 * i + 3 by omega] at s2
  omega

private theorem dSpineToY_cell_neq (r : Nat) (j : Fin r) (i : Nat) (hij : i ≠ j.val) :
    dSpineToY r j (4 * i + 2) ≤ min (1 + dSpineToY r j (4 * i + 1)) (2 + dSpineToY r j (4 * i + 3)) + 1 ∧
    min (1 + dSpineToY r j (4 * i + 1)) (2 + dSpineToY r j (4 * i + 3)) ≤ dSpineToY r j (4 * i + 2) + 1 ∧
    dSpineToY r j (4 * i + 2) ≤ min (2 + dSpineToY r j (4 * i + 1)) (1 + dSpineToY r j (4 * i + 3)) + 1 ∧
    min (2 + dSpineToY r j (4 * i + 1)) (1 + dSpineToY r j (4 * i + 3)) ≤ dSpineToY r j (4 * i + 2) + 1 := by
  by_cases hlt : i < j.val
  · have h1 : 4 * i + 1 ≤ 4 * j.val + 1 := by omega
    have h2 : 4 * i + 2 ≤ 4 * j.val + 1 := by omega
    have h3 : 4 * i + 3 ≤ 4 * j.val + 1 := by omega
    by_cases hj : j.val + 1 < r <;> simp [dSpineToY, hj, h1, h2, h3] <;> omega
  · have hgt : j.val < i := by omega
    have h1 : ¬ (4 * i + 1 ≤ 4 * j.val + 1) := by omega
    have h2 : ¬ (4 * i + 2 ≤ 4 * j.val + 1) := by omega
    have h3 : ¬ (4 * i + 3 ≤ 4 * j.val + 1) := by omega
    by_cases hj : j.val + 1 < r <;>
      simp [dSpineToY, hj, h1, h2, h3] <;>
      (try split) <;> (try split) <;> (try split) <;> omega

private def potYA (r : Nat) (j : Fin r) : VA r → Nat
  | VA.L0 => dSpineToY r j 0
  | VA.u i => dSpineToY r j (4 * i.val + 1)
  | VA.w i => dSpineToY r j (4 * i.val + 2)
  | VA.v i => dSpineToY r j (4 * i.val + 3)
  | VA.g k => dSpineToY r j (4 * k.val + 4)
  | VA.x i =>
    if i.val = j.val then 1
    else if i.val + 1 < r then
      min (1 + dSpineToY r j (4 * i.val + 1)) (2 + dSpineToY r j (4 * i.val + 3))
    else
      min (2 + dSpineToY r j (4 * i.val + 1)) (1 + dSpineToY r j (4 * i.val + 3))
  | VA.y i =>
    if i.val = j.val then 0
    else if i.val + 1 < r then
      min (2 + dSpineToY r j (4 * i.val + 1)) (1 + dSpineToY r j (4 * i.val + 3))
    else
      min (1 + dSpineToY r j (4 * i.val + 1)) (2 + dSpineToY r j (4 * i.val + 3))

private theorem dSpineToY_u_eq_v_cases (r : Nat) (j : Fin r) (i : Fin r) :
    (i.val = j.val →
      (j.val + 1 < r → dSpineToY r j (4 * i.val + 1) = 2 ∧ dSpineToY r j (4 * i.val + 2) = 2 ∧ dSpineToY r j (4 * i.val + 3) = 1) ∧
      (¬ (j.val + 1 < r) → dSpineToY r j (4 * i.val + 1) = 1 ∧ dSpineToY r j (4 * i.val + 2) = 2 ∧ dSpineToY r j (4 * i.val + 3) = 2)) := by
  intro hij
  constructor <;> intro hj <;> simp [dSpineToY, hj, hij] <;> omega

private theorem potYA_lip_dir (r : Nat) (j : Fin r) (a b : VA r) (hab : dirAdjA r a b) :
    potYA r j b ≤ potYA r j a + 1 ∧ potYA r j a ≤ potYA r j b + 1 := by
  match a, b with
  | VA.L0, VA.u i =>
    simp [dirAdjA] at hab
    have h := dSpineToY_step r j 0
    simp [potYA, hab]; omega
  | VA.u i, VA.w k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.symm
    subst k
    have h := dSpineToY_step r j (4 * i.val + 1)
    simp [potYA]; omega
  | VA.u i, VA.x k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.1.symm
    subst k
    by_cases hkj : i.val = j.val
    · have hij : i = j := Fin.ext hkj; subst i
      have hc := (dSpineToY_u_eq_v_cases r j j rfl).1 (by omega)
      simp [potYA, hc.1]
    · have hc := dSpineToY_cell r j i.val
      have hlt : i.val + 1 < r := by omega
      simp [potYA, hkj, hlt]; omega
  | VA.u i, VA.y k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.1.symm
    subst k
    by_cases hkj : i.val = j.val
    · have hij : i = j := Fin.ext hkj; subst i
      have hc := (dSpineToY_u_eq_v_cases r j j rfl).2 (by omega)
      simp [potYA, hc.1]
    · have hc := dSpineToY_cell r j i.val
      have hnlt : ¬ (i.val + 1 < r) := by omega
      simp [potYA, hkj, hnlt]; omega
  | VA.w i, VA.v k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.symm
    subst k
    have hc := dSpineToY_cell r j i.val
    simp [potYA]; omega
  | VA.x i, VA.w k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.symm
    subst k
    by_cases hij : i.val = j.val
    · have hij' : i = j := Fin.ext hij; subst i
      by_cases hj : j.val + 1 < r
      · have hc := (dSpineToY_u_eq_v_cases r j j rfl).1 hj
        simp [potYA, hc.2.1]
      · have hc := (dSpineToY_u_eq_v_cases r j j rfl).2 hj
        simp [potYA, hc.2.1]
    · have hc := dSpineToY_cell_neq r j i.val hij
      by_cases hlt : i.val + 1 < r <;> simp [potYA, hij, hlt] <;> omega
  | VA.x i, VA.y k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.symm
    subst k
    by_cases hij : i.val = j.val
    · simp [potYA, hij]
    · have hc := dSpineToY_cell r j i.val
      by_cases hlt : i.val + 1 < r <;> simp [potYA, hij, hlt] <;> omega
  | VA.x i, VA.v k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.1.symm
    subst k
    by_cases hij : i.val = j.val
    · have hij' : i = j := Fin.ext hij; subst i
      have hc := (dSpineToY_u_eq_v_cases r j j rfl).2 (by omega)
      simp [potYA, hc.2.2]
    · have hc := dSpineToY_cell r j i.val
      have hnlt : ¬ (i.val + 1 < r) := by omega
      simp [potYA, hij, hnlt]; omega
  | VA.y i, VA.v k =>
    simp [dirAdjA] at hab
    have hki : k = i := Fin.ext hab.1.symm
    subst k
    by_cases hij : i.val = j.val
    · have hij' : i = j := Fin.ext hij; subst i
      have hc := (dSpineToY_u_eq_v_cases r j j rfl).1 (by omega)
      simp [potYA, hc.2.2]
    · have hc := dSpineToY_cell r j i.val
      have hlt : i.val + 1 < r := hab.2
      simp [potYA, hij, hlt]; omega
  | VA.v i, VA.g k =>
    simp [dirAdjA] at hab
    have hs1 := dSpineToY_step r j (4 * k.val + 3)
    have h4 : 4 * i.val + 3 = 4 * k.val + 3 := by omega
    simp only [potYA, h4]
    exact hs1
  | VA.g k, VA.u i =>
    simp [dirAdjA] at hab
    have h := dSpineToY_step r j (4 * k.val + 4)
    have h4 : 4 * i.val + 1 = 4 * k.val + 4 + 1 := by omega
    simp only [potYA, h4]; exact h
  | VA.L0, VA.L0 | VA.L0, VA.g _ | VA.L0, VA.w _ | VA.L0, VA.x _ | VA.L0, VA.y _ | VA.L0, VA.v _
  | VA.g _, VA.L0 | VA.g _, VA.g _ | VA.g _, VA.w _ | VA.g _, VA.x _ | VA.g _, VA.y _ | VA.g _, VA.v _
  | VA.u _, VA.L0 | VA.u _, VA.g _ | VA.u _, VA.u _ | VA.u _, VA.v _
  | VA.w _, VA.L0 | VA.w _, VA.g _ | VA.w _, VA.u _ | VA.w _, VA.w _ | VA.w _, VA.x _ | VA.w _, VA.y _
  | VA.x _, VA.L0 | VA.x _, VA.g _ | VA.x _, VA.u _ | VA.x _, VA.x _
  | VA.y _, VA.L0 | VA.y _, VA.g _ | VA.y _, VA.u _ | VA.y _, VA.w _ | VA.y _, VA.x _ | VA.y _, VA.y _
  | VA.v _, VA.L0 | VA.v _, VA.u _ | VA.v _, VA.w _ | VA.v _, VA.x _ | VA.v _, VA.y _ | VA.v _, VA.v _ =>
    simp [dirAdjA] at hab

private theorem potYA_desc (r : Nat) (hr : 1 ≤ r) (j : Fin r) (z : VA r) (hpos : 0 < potYA r j z) :
    ∃ y, (graphA r).adj z y ∧ potYA r j y + 1 = potYA r j z := by
  cases z with
  | y i =>
    by_cases hij : i.val = j.val
    · simp [potYA, hij] at hpos
    · by_cases hir : i.val + 1 < r
      · have h2 := dSpineToY_two_step r j (4 * i.val + 1)
        by_cases hle : 2 + dSpineToY r j (4 * i.val + 1) ≤ 1 + dSpineToY r j (4 * i.val + 3)
        · refine ⟨VA.x i, Or.inr (by simp [dirAdjA]), ?_⟩
          simp [potYA, hij, hir]; omega
        · refine ⟨VA.v i, Or.inl (by simp [dirAdjA, hir]), ?_⟩
          simp [potYA, hij, hir]; omega
      · have heq : i.val + 1 = r := by omega
        have h2 := dSpineToY_two_step r j (4 * i.val + 1)
        by_cases hle : 1 + dSpineToY r j (4 * i.val + 1) ≤ 2 + dSpineToY r j (4 * i.val + 3)
        · refine ⟨VA.u i, Or.inr (by simp [dirAdjA, heq]), ?_⟩
          simp [potYA, hij, hir]; omega
        · refine ⟨VA.x i, Or.inr (by simp [dirAdjA]), ?_⟩
          simp [potYA, hij, hir]; omega
  | x i =>
    by_cases hij : i.val = j.val
    · refine ⟨VA.y i, Or.inl (by simp [dirAdjA]), ?_⟩
      simp [potYA, hij]
    · by_cases hir : i.val + 1 < r
      · have h2 := dSpineToY_two_step r j (4 * i.val + 1)
        by_cases hle : 1 + dSpineToY r j (4 * i.val + 1) ≤ 2 + dSpineToY r j (4 * i.val + 3)
        · refine ⟨VA.u i, Or.inr (by simp [dirAdjA, hir]), ?_⟩
          simp [potYA, hij, hir]; omega
        · refine ⟨VA.y i, Or.inl (by simp [dirAdjA]), ?_⟩
          simp [potYA, hij, hir]; omega
      · have heq : i.val + 1 = r := by omega
        have h2 := dSpineToY_two_step r j (4 * i.val + 1)
        by_cases hle : 2 + dSpineToY r j (4 * i.val + 1) ≤ 1 + dSpineToY r j (4 * i.val + 3)
        · refine ⟨VA.y i, Or.inl (by simp [dirAdjA]), ?_⟩
          simp [potYA, hij, hir]; omega
        · refine ⟨VA.v i, Or.inl (by simp [dirAdjA, heq]), ?_⟩
          simp [potYA, hij, hir]; omega
  | L0 =>
    refine ⟨VA.u ⟨0, hr⟩, Or.inl (by simp [dirAdjA]), ?_⟩
    simp [potYA, dSpineToY]
    by_cases hj : j.val + 1 < r <;> simp [hj]
  | u i =>
    by_cases hj : j.val + 1 < r
    · by_cases hij : i.val ≤ j.val
      · by_cases heq : i.val = j.val
        · refine ⟨VA.x i, Or.inl (by simp [dirAdjA]; omega), ?_⟩
          have hc := (dSpineToY_u_eq_v_cases r j i heq).1 hj
          simp only [potYA, heq, ↓reduceIte]; rw [← heq]; omega
        · refine ⟨VA.w i, Or.inl (by simp [dirAdjA]), ?_⟩
          simp only [potYA, dSpineToY, hj, ↓reduceIte]
          (try split) <;> (try split) <;> omega
      · have hprev : i.val - 1 < r - 1 := by omega
        refine ⟨VA.g ⟨i.val - 1, hprev⟩, Or.inr (by simp [dirAdjA]; omega), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · by_cases heq : i.val = j.val
      · refine ⟨VA.y i, Or.inl (by simp [dirAdjA]; omega), ?_⟩
        have hc := (dSpineToY_u_eq_v_cases r j i heq).2 hj
        simp only [potYA, heq, ↓reduceIte]; rw [← heq]; omega
      · refine ⟨VA.w i, Or.inl (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> omega
  | w i =>
    by_cases hj : j.val + 1 < r
    · by_cases hij : i.val ≤ j.val
      · refine ⟨VA.v i, Or.inl (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨VA.u i, Or.inr (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · by_cases hij : i.val < j.val
      · refine ⟨VA.v i, Or.inl (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨VA.u i, Or.inr (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  | v i =>
    by_cases hj : j.val + 1 < r
    · by_cases heq : i.val = j.val
      · refine ⟨VA.y i, Or.inr (by simp [dirAdjA]; omega), ?_⟩
        have hc := (dSpineToY_u_eq_v_cases r j i heq).1 hj
        simp only [potYA, heq, ↓reduceIte]; rw [← heq]; omega
      · by_cases hlt : i.val < j.val
        · have hgr : i.val < r - 1 := by omega
          refine ⟨VA.g ⟨i.val, hgr⟩, Or.inl (by simp [dirAdjA]), ?_⟩
          simp only [potYA, dSpineToY, hj, ↓reduceIte]
          (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
        · refine ⟨VA.w i, Or.inr (by simp [dirAdjA]), ?_⟩
          simp only [potYA, dSpineToY, hj, ↓reduceIte]
          (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · by_cases heq : i.val = j.val
      · refine ⟨VA.x i, Or.inr (by simp [dirAdjA]; omega), ?_⟩
        have hc := (dSpineToY_u_eq_v_cases r j i heq).2 hj
        simp only [potYA, heq, ↓reduceIte]; rw [← heq]; omega
      · by_cases hlt : i.val < j.val
        · have hgr : i.val < r - 1 := by omega
          refine ⟨VA.g ⟨i.val, hgr⟩, Or.inl (by simp [dirAdjA]), ?_⟩
          simp only [potYA, dSpineToY, hj, ↓reduceIte]
          (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
        · refine ⟨VA.w i, Or.inr (by simp [dirAdjA]), ?_⟩
          simp only [potYA, dSpineToY, hj, ↓reduceIte]
          (try split) <;> (try split) <;> omega
  | g k =>
    by_cases hj : j.val + 1 < r
    · by_cases hlt : k.val < j.val
      · refine ⟨VA.u ⟨k.val + 1, by omega⟩, Or.inl (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨VA.v ⟨k.val, by omega⟩, Or.inr (by simp [dirAdjA]), ?_⟩
        simp only [potYA, dSpineToY, hj, ↓reduceIte]
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · refine ⟨VA.u ⟨k.val + 1, by omega⟩, Or.inl (by simp [dirAdjA]), ?_⟩
      simp only [potYA, dSpineToY, hj, ↓reduceIte]
      (try split) <;> (try split) <;> omega

private theorem distA_y (r : Nat) (hr : 1 ≤ r) (j : Fin r) :
    ∀ z : VA r, dist (graphA r) (connectedA r hr) z (VA.y j) = potYA r j z := by
  apply dist_eq_of_potential (graphA r) (connectedA r hr) (VA.y j) (potYA r j)
  · simp [potYA]
  · intro z hz
    cases z with
    | L0 => have := dSpineToY_pos r j 0; simp [potYA] at hz; omega
    | u i => have := dSpineToY_pos r j (4 * i.val + 1); simp [potYA] at hz; omega
    | w i => have := dSpineToY_pos r j (4 * i.val + 2); simp [potYA] at hz; omega
    | v i => have := dSpineToY_pos r j (4 * i.val + 3); simp [potYA] at hz; omega
    | g k => have := dSpineToY_pos r j (4 * k.val + 4); simp [potYA] at hz; omega
    | x i =>
      have h1 := dSpineToY_pos r j (4 * i.val + 1)
      have h3 := dSpineToY_pos r j (4 * i.val + 3)
      simp only [potYA] at hz
      split at hz
      · omega
      · split at hz <;> omega
    | y i =>
      by_cases hij : i.val = j.val
      · exact congrArg VA.y (Fin.ext hij)
      · have h1 := dSpineToY_pos r j (4 * i.val + 1)
        have h3 := dSpineToY_pos r j (4 * i.val + 3)
        simp only [potYA, hij, ↓reduceIte] at hz
        split at hz <;> omega
  · intro z₁ z₂ hadj
    rcases hadj with h | h
    · exact (potYA_lip_dir r j z₁ z₂ h).1
    · exact (potYA_lip_dir r j z₂ z₁ h).2
  · exact potYA_desc r hr j

/-! ### 16 Canonical Edge Classes of A_r and Mod-4 Invariant Separation -/

private inductive EdgeClassA (r : Nat) where
  | eL0 : EdgeClassA r
  | euw : Fin (r - 1) → EdgeClassA r
  | ewv : Fin (r - 1) → EdgeClassA r
  | eux : Fin (r - 1) → EdgeClassA r
  | exw : Fin (r - 1) → EdgeClassA r
  | exy : Fin (r - 1) → EdgeClassA r
  | eyv : Fin (r - 1) → EdgeClassA r
  | evg : Fin (r - 1) → EdgeClassA r
  | egu : Fin (r - 2) → EdgeClassA r
  | eguLast : EdgeClassA r
  | euwLast : EdgeClassA r
  | ewvLast : EdgeClassA r
  | euyLast : EdgeClassA r
  | eyxLast : EdgeClassA r
  | exwLast : EdgeClassA r
  | exvLast : EdgeClassA r
  deriving DecidableEq

private def edgeOfClassA {r : Nat} (hr : 4 ≤ r) : EdgeClassA r → VA r × VA r
  | .eL0 => (VA.L0, VA.u ⟨0, by omega⟩)
  | .euw i => (VA.u ⟨i.val, by omega⟩, VA.w ⟨i.val, by omega⟩)
  | .ewv i => (VA.w ⟨i.val, by omega⟩, VA.v ⟨i.val, by omega⟩)
  | .eux i => (VA.u ⟨i.val, by omega⟩, VA.x ⟨i.val, by omega⟩)
  | .exw i => (VA.x ⟨i.val, by omega⟩, VA.w ⟨i.val, by omega⟩)
  | .exy i => (VA.x ⟨i.val, by omega⟩, VA.y ⟨i.val, by omega⟩)
  | .eyv i => (VA.y ⟨i.val, by omega⟩, VA.v ⟨i.val, by omega⟩)
  | .evg i => (VA.v ⟨i.val, by omega⟩, VA.g i)
  | .egu i => (VA.g ⟨i.val, by omega⟩, VA.u ⟨i.val + 1, by omega⟩)
  | .eguLast => (VA.g ⟨r - 2, by omega⟩, VA.u ⟨r - 1, by omega⟩)
  | .euwLast => (VA.u ⟨r - 1, by omega⟩, VA.w ⟨r - 1, by omega⟩)
  | .ewvLast => (VA.w ⟨r - 1, by omega⟩, VA.v ⟨r - 1, by omega⟩)
  | .euyLast => (VA.u ⟨r - 1, by omega⟩, VA.y ⟨r - 1, by omega⟩)
  | .eyxLast => (VA.y ⟨r - 1, by omega⟩, VA.x ⟨r - 1, by omega⟩)
  | .exwLast => (VA.x ⟨r - 1, by omega⟩, VA.w ⟨r - 1, by omega⟩)
  | .exvLast => (VA.x ⟨r - 1, by omega⟩, VA.v ⟨r - 1, by omega⟩)

private theorem sameEdge_symm {V : Type} {e₁ e₂ : V × V} (h : SameEdge e₁ e₂) :
    SameEdge e₂ e₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1.symm, h2.symm⟩
  · right; exact ⟨h2.symm, h1.symm⟩

private theorem sameEdge_trans {V : Type} {e₁ e₂ e₃ : V × V}
    (h₁ : SameEdge e₁ e₂) (h₂ : SameEdge e₂ e₃) : SameEdge e₁ e₃ := by
  rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩
  · left; exact ⟨a.trans c, b.trans d⟩
  · right; exact ⟨a.trans c, b.trans d⟩
  · right; exact ⟨a.trans d, b.trans c⟩
  · left; exact ⟨a.trans d, b.trans c⟩

private theorem sameEdge_swap {V : Type} (u v : V) : SameEdge (u, v) (v, u) :=
  Or.inr ⟨rfl, rfl⟩

private theorem classify_dirAdjA {r : Nat} (hr : 4 ≤ r) {a b : VA r} (h : dirAdjA r a b) :
    ∃ ec : EdgeClassA r, SameEdge (a, b) (edgeOfClassA hr ec) := by
  match a, b with
  | VA.L0, VA.u i =>
    simp [dirAdjA] at h
    exact ⟨.eL0, Or.inl ⟨rfl, congrArg VA.u (Fin.ext h)⟩⟩
  | VA.u i, VA.w j =>
    simp [dirAdjA] at h
    by_cases hir : i.val + 1 < r
    · exact ⟨.euw ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.u (Fin.ext rfl), congrArg VA.w (Fin.ext h.symm)⟩⟩
    · have hi : i.val = r - 1 := by omega
      exact ⟨.euwLast, Or.inl ⟨congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.w (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.u i, VA.x j =>
    simp [dirAdjA] at h
    exact ⟨.eux ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.u (Fin.ext rfl), congrArg VA.x (Fin.ext h.1.symm)⟩⟩
  | VA.u i, VA.y j =>
    simp [dirAdjA] at h
    have hi : i.val = r - 1 := by omega
    exact ⟨.euyLast, Or.inl ⟨congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.y (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.w i, VA.v j =>
    simp [dirAdjA] at h
    by_cases hir : i.val + 1 < r
    · exact ⟨.ewv ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.w (Fin.ext rfl), congrArg VA.v (Fin.ext h.symm)⟩⟩
    · have hi : i.val = r - 1 := by omega
      exact ⟨.ewvLast, Or.inl ⟨congrArg VA.w (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.v (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.x i, VA.w j =>
    simp [dirAdjA] at h
    by_cases hir : i.val + 1 < r
    · exact ⟨.exw ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.x (Fin.ext rfl), congrArg VA.w (Fin.ext h.symm)⟩⟩
    · have hi : i.val = r - 1 := by omega
      exact ⟨.exwLast, Or.inl ⟨congrArg VA.x (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.w (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.x i, VA.y j =>
    simp [dirAdjA] at h
    by_cases hir : i.val + 1 < r
    · exact ⟨.exy ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.x (Fin.ext rfl), congrArg VA.y (Fin.ext h.symm)⟩⟩
    · have hi : i.val = r - 1 := by omega
      exact ⟨.eyxLast, Or.inr ⟨congrArg VA.x (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.y (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.x i, VA.v j =>
    simp [dirAdjA] at h
    have hi : i.val = r - 1 := by omega
    exact ⟨.exvLast, Or.inl ⟨congrArg VA.x (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.v (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.y i, VA.v j =>
    simp [dirAdjA] at h
    exact ⟨.eyv ⟨i.val, by omega⟩, Or.inl ⟨congrArg VA.y (Fin.ext rfl), congrArg VA.v (Fin.ext h.1.symm)⟩⟩
  | VA.v i, VA.g j =>
    simp [dirAdjA] at h
    exact ⟨.evg j, Or.inl ⟨congrArg VA.v (Fin.ext h), rfl⟩⟩
  | VA.g j, VA.u i =>
    simp [dirAdjA] at h
    by_cases hj : j.val + 1 < r - 1
    · exact ⟨.egu ⟨j.val, by omega⟩, Or.inl ⟨congrArg VA.g (Fin.ext rfl), congrArg VA.u (Fin.ext h)⟩⟩
    · have hj_eq : j.val = r - 2 := by omega
      exact ⟨.eguLast, Or.inl ⟨congrArg VA.g (Fin.ext (by (try dsimp); all_goals omega)), congrArg VA.u (Fin.ext (by (try dsimp); all_goals omega))⟩⟩
  | VA.L0, VA.L0 | VA.L0, VA.g _ | VA.L0, VA.w _ | VA.L0, VA.x _ | VA.L0, VA.y _ | VA.L0, VA.v _
  | VA.g _, VA.L0 | VA.g _, VA.g _ | VA.g _, VA.w _ | VA.g _, VA.x _ | VA.g _, VA.y _ | VA.g _, VA.v _
  | VA.u _, VA.L0 | VA.u _, VA.g _ | VA.u _, VA.u _ | VA.u _, VA.v _
  | VA.w _, VA.L0 | VA.w _, VA.g _ | VA.w _, VA.u _ | VA.w _, VA.w _ | VA.w _, VA.x _ | VA.w _, VA.y _
  | VA.x _, VA.L0 | VA.x _, VA.g _ | VA.x _, VA.u _ | VA.x _, VA.x _
  | VA.y _, VA.L0 | VA.y _, VA.g _ | VA.y _, VA.u _ | VA.y _, VA.w _ | VA.y _, VA.x _ | VA.y _, VA.y _
  | VA.v _, VA.L0 | VA.v _, VA.u _ | VA.v _, VA.w _ | VA.v _, VA.x _ | VA.v _, VA.y _ | VA.v _, VA.v _ =>
    simp [dirAdjA] at h

private theorem edgeDist_eq_of_sameEdge {V : Type} (G : SimpleGraph V) (hconn : Connected G)
    {e₁ e₂ : V × V} (hs : SameEdge e₁ e₂) (s : V) :
    edgeDist G hconn e₁ s = edgeDist G hconn e₂ s := by
  rcases e₁ with ⟨u₁, v₁⟩
  rcases e₂ with ⟨u₂, v₂⟩
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; rfl
  · dsimp at h1 h2; subst h1; subst h2; exact edgeDist_comm G hconn u₁ v₁ s

private def inv8OfList (D : Nat) (l : List Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (countPred (fun d => d % 4 == 0) l,
   countPred (fun d => d % 4 == 1) l,
   countPred (fun d => d % 4 == 2) l,
   countPred (fun d => d % 4 == 3) l,
   minPredList (fun _ => true) D l,
   maxPredList (fun d => d % 4 == 0) l,
   maxPredList (fun d => d % 4 == 1) l,
   maxPredList (fun d => d % 4 == 3) l)

private theorem inv8_eq_of_multisetEq (D : Nat) {l₁ l₂ : List Nat}
    (h : MultisetEq l₁ l₂) (hne : l₁ ≠ []) (hle : ∀ x ∈ l₁, x ≤ D) :
    inv8OfList D l₁ = inv8OfList D l₂ := by
  have hex : ∃ x ∈ l₁, (fun _ => true) x = true := by
    cases l₁ with
    | nil => exact absurd rfl hne
    | cons x _ => exact ⟨x, List.mem_cons_self .., rfl⟩
  unfold inv8OfList
  rw [countPred_eq_of_multisetEq (fun d => d % 4 == 0) h,
      countPred_eq_of_multisetEq (fun d => d % 4 == 1) h,
      countPred_eq_of_multisetEq (fun d => d % 4 == 2) h,
      countPred_eq_of_multisetEq (fun d => d % 4 == 3) h,
      minPredList_eq_of_multisetEq (fun _ => true) h hex (fun x hx _ => hle x hx),
      maxPredList_eq_of_multisetEq (fun d => d % 4 == 0) h,
      maxPredList_eq_of_multisetEq (fun d => d % 4 == 1) h,
      maxPredList_eq_of_multisetEq (fun d => d % 4 == 3) h]

private def inv8Ico (D : Nat) (g : Nat → Nat) (r : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (icoCount (fun d => d % 4 == 0) g 0 r,
   icoCount (fun d => d % 4 == 1) g 0 r,
   icoCount (fun d => d % 4 == 2) g 0 r,
   icoCount (fun d => d % 4 == 3) g 0 r,
   icoMin D g 0 r,
   icoMax (fun d => d % 4 == 0) g 0 r,
   icoMax (fun d => d % 4 == 1) g 0 r,
   icoMax (fun d => d % 4 == 3) g 0 r)

private theorem inv8Ico_congr (D r : Nat) {g₁ g₂ : Nat → Nat}
    (h : ∀ k, k < r → g₁ k = g₂ k) : inv8Ico D g₁ r = inv8Ico D g₂ r := by
  unfold inv8Ico
  have h' : ∀ k, 0 ≤ k → k < 0 + r → g₁ k = g₂ k := fun k _ hk => h k (by omega)
  rw [icoCount_congr _ r h', icoCount_congr _ r h', icoCount_congr _ r h', icoCount_congr _ r h',
      icoMin_congr D r h', icoMax_congr _ r h', icoMax_congr _ r h', icoMax_congr _ r h']

private def expectedInvA (r : Nat) : EdgeClassA r →
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | .eL0 => (0, 1, r - 1, 0, 2, 0, 4 * r - 3, 0)
  | .euw i => (1, r - 2 - i.val, 1, i.val, 2, 4 * (r - 1 - i.val),
      if i.val < r - 2 then 4 * (r - 2 - i.val) + 1 else 0,
      if 0 < i.val then 4 * i.val - 1 else 0)
  | .ewv i => (r - 2, 1, 0, 1, 1, max (4 * i.val) (4 * (r - 2 - i.val)), 1, 4 * (r - 1 - i.val) - 1)
  | .eux i => (0, 2, r - 2 - i.val, i.val, 1, 0, 4 * (r - 1 - i.val) + 1,
      if 0 < i.val then 4 * i.val - 1 else 0)
  | .exw i => (i.val + 1, r - 1 - i.val, 0, 0, 1, max (4 * i.val) (4 * (r - 1 - i.val)),
      if i.val < r - 2 then 4 * (r - 2 - i.val) + 1 else 1, 0)
  | .exy i => (i.val + 2, r - 2 - i.val, 0, 0, 0, max (4 * i.val) (4 * (r - 1 - i.val)),
      if i.val < r - 2 then 4 * (r - 2 - i.val) + 1 else 0, 0)
  | .eyv i => (r - 1 - i.val, i.val, 0, 1, 0, 4 * (r - 2 - i.val),
      if 0 < i.val then 4 * i.val + 1 else 0, 4 * (r - 1 - i.val) - 1)
  | .evg i => (0, i.val + 1, 1, r - 2 - i.val, 1, 0, 4 * i.val + 1,
      if i.val < r - 2 then 4 * (r - 2 - i.val) - 1 else 0)
  | .egu i => (0, 1, r - 1, 0, 2, 0, 4 * (r - 2 - i.val) + 1, 0)
  | .eguLast => (0, 1, r - 1, 0, 1, 0, 1, 0)
  | .euwLast => (0, 1, 0, r - 1, 1, 0, 1, 4 * (r - 1) - 1)
  | .ewvLast => (r - 1, 0, 1, 0, 2, 4 * (r - 1), 0, 0)
  | .euyLast => (1, 0, 0, r - 1, 0, 0, 0, 4 * (r - 1) - 1)
  | .eyxLast => (r, 0, 0, 0, 0, 4 * (r - 1), 0, 0)
  | .exwLast => (r - 1, 1, 0, 0, 1, 4 * (r - 1), 1, 0)
  | .exvLast => (0, r, 0, 0, 1, 0, 4 * (r - 1) + 1, 0)

private theorem icoCount_shift (p : Nat → Bool) (g g' : Nat → Nat) (lo : Nat) :
    ∀ len, (∀ k, k < len → g (lo + k) = g' k) →
      icoCount p g lo len = icoCount p g' 0 len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoCount, Nat.zero_add]
    rw [icoCount_shift p g g' lo len (fun k hk => h k (by omega)), h len (by omega)]

private theorem icoMax_shift (p : Nat → Bool) (g g' : Nat → Nat) (lo : Nat) :
    ∀ len, (∀ k, k < len → g (lo + k) = g' k) →
      icoMax p g lo len = icoMax p g' 0 len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoMax, Nat.zero_add]
    rw [icoMax_shift p g g' lo len (fun k hk => h k (by omega)), h len (by omega)]

private theorem icoMin_shift (D : Nat) (g g' : Nat → Nat) (lo : Nat) :
    ∀ len, (∀ k, k < len → g (lo + k) = g' k) →
      icoMin D g lo len = icoMin D g' 0 len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoMin, Nat.zero_add]
    rw [icoMin_shift D g g' lo len (fun k hk => h k (by omega)), h len (by omega)]

private theorem inv8Ico_two_seg (D r : Nat) (hr : 4 ≤ r) (g : Nat → Nat)
    (i : Nat) (hi : i ≤ r - 2)
    (cL cR : Nat) (valI valLast : Nat)
    (hgL : ∀ k, k < i → g k = cL + 4 * (i - 1 - k))
    (hgI : g i = valI)
    (hgR : ∀ k, i + 1 ≤ k → k < r - 1 → g k = cR + 4 * (k - (i + 1)))
    (hgLast : g (r - 1) = valLast)
    (hD : ∀ k, k < r → g k ≤ D) :
    inv8Ico D g r =
      let segCount (m : Nat) : Nat :=
        (if i = 0 then 0 else if cL % 4 == m then i else 0) +
        (if valI % 4 == m then 1 else 0) +
        (if cR % 4 == m then (r - 2 - i) else 0) +
        (if valLast % 4 == m then 1 else 0)
      let segMax (m : Nat) : Nat :=
        max (max (if i = 0 then 0 else if cL % 4 == m then cL + 4 * (i - 1) else 0)
                 (if valI % 4 == m then valI else 0))
            (max (if r - 2 - i = 0 then 0 else if cR % 4 == m then cR + 4 * (r - 3 - i) else 0)
                 (if valLast % 4 == m then valLast else 0))
      let mn := min (min (if i = 0 then D else cL) valI)
                    (min (if r - 2 - i = 0 then D else cR) valLast)
      (segCount 0, segCount 1, segCount 2, segCount 3, mn, segMax 0, segMax 1, segMax 3) := by
  have hr_eq : r = i + 1 + (r - 2 - i) + 1 := by omega
  have hc : ∀ m, icoCount (fun d => d % 4 == m) g 0 r =
      (if i = 0 then 0 else if cL % 4 == m then i else 0) +
      (if valI % 4 == m then 1 else 0) +
      (if cR % 4 == m then (r - 2 - i) else 0) +
      (if valLast % 4 == m then 1 else 0) := by
    intro m
    have hsplit : icoCount (fun d => d % 4 == m) g 0 r =
        icoCount (fun d => d % 4 == m) g 0 (i + 1 + (r - 2 - i) + 1) := by
      exact congrArg (icoCount (fun d => d % 4 == m) g 0) hr_eq
    rw [hsplit, icoCount_split, icoCount_split, icoCount_split]
    simp only [Nat.zero_add]
    have h1 : icoCount (fun d => d % 4 == m) g 0 i = if i = 0 then 0 else if cL % 4 == m then i else 0 := by
      cases i with
      | zero => simp [icoCount]
      | succ i' =>
        rw [icoCount_congr _ (i' + 1) (g₂ := fun k => cL + 4 * (i' - k))
          (fun k _ hk => by rw [hgL k (by omega)]; simp only [Nat.add_sub_cancel])]
        rw [icoCount_mod4_down m cL i' 0 (i' + 1) (by omega)]
        simp
    have h2 : icoCount (fun d => d % 4 == m) g i 1 = if valI % 4 == m then 1 else 0 := by
      simp [icoCount, hgI]
    have h3 : icoCount (fun d => d % 4 == m) g (i + 1) (r - 2 - i) =
        if cR % 4 == m then (r - 2 - i) else 0 := by
      rw [icoCount_shift _ g (fun k => cR + 4 * k) (i + 1) (r - 2 - i)
          (fun k hk => by rw [hgR (i + 1 + k) (by omega) (by omega)]; simp [Nat.add_sub_cancel_left])]
      exact icoCount_mod4_up m cR 0 (r - 2 - i)
    have h4 : icoCount (fun d => d % 4 == m) g (i + 1 + (r - 2 - i)) 1 =
        if valLast % 4 == m then 1 else 0 := by
      have hidx : i + 1 + (r - 2 - i) = r - 1 := by omega
      simp [icoCount, hidx, hgLast]
    rw [h1, h2, h3, h4]
  have hx : ∀ m, icoMax (fun d => d % 4 == m) g 0 r =
      max (max (if i = 0 then 0 else if cL % 4 == m then cL + 4 * (i - 1) else 0)
               (if valI % 4 == m then valI else 0))
          (max (if r - 2 - i = 0 then 0 else if cR % 4 == m then cR + 4 * (r - 3 - i) else 0)
               (if valLast % 4 == m then valLast else 0)) := by
    intro m
    have hsplit : icoMax (fun d => d % 4 == m) g 0 r =
        icoMax (fun d => d % 4 == m) g 0 (i + 1 + (r - 2 - i) + 1) := by
      exact congrArg (icoMax (fun d => d % 4 == m) g 0) hr_eq
    rw [hsplit, icoMax_split, icoMax_split, icoMax_split]
    simp only [Nat.zero_add]
    have h1 : icoMax (fun d => d % 4 == m) g 0 i =
        if i = 0 then 0 else if cL % 4 == m then cL + 4 * (i - 1) else 0 := by
      cases i with
      | zero => simp [icoMax]
      | succ i' =>
        rw [icoMax_congr _ (i' + 1) (g₂ := fun k => cL + 4 * (i' - k))
          (fun k _ hk => by rw [hgL k (by omega)]; simp only [Nat.add_sub_cancel])]
        rw [icoMax_mod4_down m cL i' 0 (i' + 1) (by omega)]
        simp
    have h2 : icoMax (fun d => d % 4 == m) g i 1 = if valI % 4 == m then valI else 0 := by
      simp [icoMax, hgI]
    have h3 : icoMax (fun d => d % 4 == m) g (i + 1) (r - 2 - i) =
        if r - 2 - i = 0 then 0 else if cR % 4 == m then cR + 4 * (r - 3 - i) else 0 := by
      rw [icoMax_shift _ g (fun k => cR + 4 * k) (i + 1) (r - 2 - i)
          (fun k hk => by rw [hgR (i + 1 + k) (by omega) (by omega)]; simp [Nat.add_sub_cancel_left])]
      rw [icoMax_mod4_up m cR 0 (r - 2 - i)]
      simp [show r - 2 - i - 1 = r - 3 - i by omega]
    have h4 : icoMax (fun d => d % 4 == m) g (i + 1 + (r - 2 - i)) 1 =
        if valLast % 4 == m then valLast else 0 := by
      have hidx : i + 1 + (r - 2 - i) = r - 1 := by omega
      simp [icoMax, hidx, hgLast]
    rw [h1, h2, h3, h4, Nat.max_assoc]
  have hm : icoMin D g 0 r =
      min (min (if i = 0 then D else cL) valI)
          (min (if r - 2 - i = 0 then D else cR) valLast) := by
    have hsplit : icoMin D g 0 r = icoMin D g 0 (i + 1 + (r - 2 - i) + 1) := by
      exact congrArg (icoMin D g 0) hr_eq
    rw [hsplit, icoMin_split', icoMin_split', icoMin_split']
    simp only [Nat.zero_add]
    have h1 : icoMin D g 0 i = if i = 0 then D else cL := by
      cases i with
      | zero => simp [icoMin]
      | succ i' =>
        have hDi' : cL + 4 * (i' - 0) ≤ D := by
          have := hD 0 (by omega)
          rw [hgL 0 (by omega)] at this
          simpa using this
        rw [icoMin_congr D (i' + 1) (g₂ := fun k => cL + 4 * (i' - k))
          (fun k _ hk => by rw [hgL k (by omega)]; simp only [Nat.add_sub_cancel])]
        rw [icoMin_down D cL i' 0 (i' + 1) (by omega) hDi']
        simp
    have h2 : icoMin D g i 1 = valI := by
      have := hD i (by omega)
      rw [hgI] at this
      simp [icoMin, hgI, Nat.min_eq_right this]
    have h3 : icoMin D g (i + 1) (r - 2 - i) = if r - 2 - i = 0 then D else cR := by
      rw [icoMin_shift D g (fun k => cR + 4 * k) (i + 1) (r - 2 - i)
          (fun k hk => by rw [hgR (i + 1 + k) (by omega) (by omega)]; simp [Nat.add_sub_cancel_left])]
      by_cases hrem : r - 2 - i = 0
      · simp [hrem, icoMin]
      · have hcRD : cR ≤ D := by
          have := hD (i + 1) (by omega)
          rw [hgR (i + 1) (by omega) (by omega)] at this
          simpa using this
        rw [icoMin_up D cR 0 (r - 2 - i) (by omega)]
        simp [hrem]
    have h4 : icoMin D g (i + 1 + (r - 2 - i)) 1 = valLast := by
      have hidx : i + 1 + (r - 2 - i) = r - 1 := by omega
      have hDl := hD (r - 1) (by omega)
      rw [hgLast] at hDl
      simp [icoMin, hidx, hgLast, Nat.min_eq_right hDl]
    rw [h1, h2, h3, h4, Nat.min_assoc]
  unfold inv8Ico
  dsimp only
  rw [hc 0, hc 1, hc 2, hc 3, hm, hx 0, hx 1, hx 3]

private theorem inv8Ico_one_seg_up (D r : Nat) (hr : 4 ≤ r) (g : Nat → Nat)
    (c valLast : Nat)
    (hgL : ∀ k, k < r - 1 → g k = c + 4 * k)
    (hgLast : g (r - 1) = valLast)
    (hcD : c ≤ D) (hvD : valLast ≤ D) :
    inv8Ico D g r =
      let sc (m : Nat) := (if c % 4 == m then r - 1 else 0) + (if valLast % 4 == m then 1 else 0)
      let sx (m : Nat) := max (if c % 4 == m then c + 4 * (r - 2) else 0) (if valLast % 4 == m then valLast else 0)
      (sc 0, sc 1, sc 2, sc 3, min c valLast, sx 0, sx 1, sx 3) := by
  have hr1 : r = (r - 1) + 1 := by omega
  have hr2 : r - 1 ≠ 0 := by omega
  have hc : ∀ m, icoCount (fun d => d % 4 == m) g 0 r =
      (if c % 4 == m then r - 1 else 0) + (if valLast % 4 == m then 1 else 0) := by
    intro m
    rw [congrArg (icoCount (fun d => d % 4 == m) g 0) hr1, icoCount_split, Nat.zero_add,
        icoCount_congr _ (r - 1) (fun k _ hk => hgL k (by omega)), icoCount_mod4_up m c 0 (r - 1)]
    simp [icoCount, hgLast]
  have hx : ∀ m, icoMax (fun d => d % 4 == m) g 0 r =
      max (if c % 4 == m then c + 4 * (r - 2) else 0) (if valLast % 4 == m then valLast else 0) := by
    intro m
    rw [congrArg (icoMax (fun d => d % 4 == m) g 0) hr1, icoMax_split, Nat.zero_add,
        icoMax_congr _ (r - 1) (fun k _ hk => hgL k (by omega)), icoMax_mod4_up m c 0 (r - 1)]
    simp [icoMax, hgLast, hr2, show r - 1 - 1 = r - 2 by omega]
  have hm : icoMin D g 0 r = min c valLast := by
    rw [congrArg (icoMin D g 0) hr1, icoMin_split', Nat.zero_add,
        icoMin_congr D (r - 1) (fun k _ hk => hgL k (by omega)), icoMin_up D c 0 (r - 1) (by omega)]
    simp [icoMin, hgLast, hr2, Nat.min_eq_right hvD]
  unfold inv8Ico
  dsimp only
  rw [hc 0, hc 1, hc 2, hc 3, hm, hx 0, hx 1, hx 3]

private theorem inv8Ico_one_seg_down (D r : Nat) (hr : 4 ≤ r) (g : Nat → Nat)
    (c valLast : Nat)
    (hgL : ∀ k, k < r - 1 → g k = c + 4 * (r - 2 - k))
    (hgLast : g (r - 1) = valLast)
    (hcD : c + 4 * (r - 2) ≤ D) (hvD : valLast ≤ D) :
    inv8Ico D g r =
      let sc (m : Nat) := (if c % 4 == m then r - 1 else 0) + (if valLast % 4 == m then 1 else 0)
      let sx (m : Nat) := max (if c % 4 == m then c + 4 * (r - 2) else 0) (if valLast % 4 == m then valLast else 0)
      (sc 0, sc 1, sc 2, sc 3, min c valLast, sx 0, sx 1, sx 3) := by
  have hr1 : r = (r - 1) + 1 := by omega
  have hr2 : r - 1 ≠ 0 := by omega
  have hc : ∀ m, icoCount (fun d => d % 4 == m) g 0 r =
      (if c % 4 == m then r - 1 else 0) + (if valLast % 4 == m then 1 else 0) := by
    intro m
    rw [congrArg (icoCount (fun d => d % 4 == m) g 0) hr1, icoCount_split, Nat.zero_add,
        icoCount_congr _ (r - 1) (fun k _ hk => hgL k (by omega)), icoCount_mod4_down m c (r - 2) 0 (r - 1) (by omega)]
    simp [icoCount, hgLast]
  have hx : ∀ m, icoMax (fun d => d % 4 == m) g 0 r =
      max (if c % 4 == m then c + 4 * (r - 2) else 0) (if valLast % 4 == m then valLast else 0) := by
    intro m
    rw [congrArg (icoMax (fun d => d % 4 == m) g 0) hr1, icoMax_split, Nat.zero_add,
        icoMax_congr _ (r - 1) (fun k _ hk => hgL k (by omega)), icoMax_mod4_down m c (r - 2) 0 (r - 1) (by omega)]
    simp [icoMax, hgLast, hr2]
  have hm : icoMin D g 0 r = min c valLast := by
    rw [congrArg (icoMin D g 0) hr1, icoMin_split', Nat.zero_add,
        icoMin_congr D (r - 1) (fun k _ hk => hgL k (by omega)),
        icoMin_down D c (r - 2) 0 (r - 1) (by omega) hcD]
    simp [icoMin, hgLast, hr2, show r - 2 - (r - 1 - 1) = 0 by omega, Nat.min_eq_right hvD]
  unfold inv8Ico
  dsimp only
  rw [hc 0, hc 1, hc 2, hc 3, hm, hx 0, hx 1, hx 3]

private theorem inv8OfList_finList_eq_inv8Ico (D r : Nat) (f : Fin r → Nat) :
    inv8OfList D ((finList r).map f) =
      inv8Ico D (fun k => if h : k < r then f ⟨k, h⟩ else 0) r := by
  unfold inv8OfList inv8Ico
  simp only [countPred_finList_eq_icoCount, minPredList_finList_eq_icoMin,
    maxPredList_finList_eq_icoMax]

private theorem dSpineToY_le (r : Nat) (j : Fin r) (s : Nat) (hs : s ≤ 4 * r) :
    dSpineToY r j s ≤ 4 * r + 4 := by
  unfold dSpineToY
  by_cases hj : j.val + 1 < r <;> simp [hj] <;> (try split) <;> (try split) <;> omega

private theorem potYA_le (r : Nat) (j : Fin r) (z : VA r) : potYA r j z ≤ 4 * r + 10 := by
  cases z with
  | L0 => have := dSpineToY_le r j 0 (by omega); simp [potYA]; omega
  | u i => have := dSpineToY_le r j (4 * i.val + 1) (by omega); simp [potYA]; omega
  | w i => have := dSpineToY_le r j (4 * i.val + 2) (by omega); simp [potYA]; omega
  | v i => have := dSpineToY_le r j (4 * i.val + 3) (by omega); simp [potYA]; omega
  | g k => have := dSpineToY_le r j (4 * k.val + 4) (by omega); simp [potYA]; omega
  | x i =>
    have h1 := dSpineToY_le r j (4 * i.val + 1) (by omega)
    have h3 := dSpineToY_le r j (4 * i.val + 3) (by omega)
    simp only [potYA]
    split
    · omega
    · split <;> omega
  | y i =>
    have h1 := dSpineToY_le r j (4 * i.val + 1) (by omega)
    have h3 := dSpineToY_le r j (4 * i.val + 3) (by omega)
    simp only [potYA]
    split
    · omega
    · split <;> omega

private theorem min_potYA_le (r : Nat) (j : Fin r) (u v : VA r) :
    min (potYA r j u) (potYA r j v) ≤ 4 * r + 10 :=
  Nat.le_trans (Nat.min_le_left _ _) (potYA_le r j u)

private theorem inv8_edgeDist_eq_edgePot (r : Nat) (hr : 4 ≤ r) (u v : VA r) :
    inv8OfList (4 * r + 10) (((finList r).map VA.y).map
      (edgeDist (graphA r) (connectedA r (by omega)) (u, v))) =
    inv8Ico (4 * r + 10) (fun k => if h : k < r then min (potYA r ⟨k, h⟩ u) (potYA r ⟨k, h⟩ v) else 0) r := by
  rw [List.map_map, inv8OfList_finList_eq_inv8Ico]
  apply inv8Ico_congr
  intro k hk
  simp only [hk, ↓reduceDIte, Function.comp_apply, edgeDist]
  rw [distA_y r (by omega) ⟨k, hk⟩, distA_y r (by omega) ⟨k, hk⟩]

private theorem dSpineToY_of_eq (r k : Nat) (hk : k < r) (hkr : k + 1 < r) :
    dSpineToY r ⟨k, hk⟩ (4 * k + 1) = 2 ∧
    dSpineToY r ⟨k, hk⟩ (4 * k + 2) = 2 ∧
    dSpineToY r ⟨k, hk⟩ (4 * k + 3) = 1 := by
  simp [dSpineToY, hkr]

private theorem dSpineToY_of_lt (r k s : Nat) (hk : k < r) (hkr : k + 1 < r) (hs : 4 * k + 3 ≤ s) :
    dSpineToY r ⟨k, hk⟩ s = (s - (4 * k + 3)) + 1 := by
  have h1 : ¬ (s ≤ 4 * k + 1) := by omega
  have h2 : s ≠ 4 * k + 2 := by omega
  simp [dSpineToY, hkr, h1, h2]

private theorem dSpineToY_of_gt_lt (r k s : Nat) (hk : k < r) (hkr : k + 1 < r) (hs : s ≤ 4 * k + 1) :
    dSpineToY r ⟨k, hk⟩ s = (4 * k + 1 - s) + 2 := by
  simp [dSpineToY, hkr, hs]

private theorem dSpineToY_of_last (r k s : Nat) (hk : k < r) (hkr : ¬ (k + 1 < r)) (hs : s ≤ 4 * k + 1) :
    dSpineToY r ⟨k, hk⟩ s = (4 * k + 1 - s) + 1 := by
  simp [dSpineToY, hkr, hs]

private theorem potYA_x_lt {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hki : k < i) :
    potYA r ⟨k, hk⟩ (VA.x ⟨i, by omega⟩) = 4 * (i - k) := by
  have hj : k + 1 < r := by omega
  have d1 := dSpineToY_of_lt r k (4 * i + 1) hk hj (by omega)
  have d3 := dSpineToY_of_lt r k (4 * i + 3) hk hj (by omega)
  have hne : i ≠ k := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_x_gt_lt {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hik : i < k) (hkr : k + 1 < r) :
    potYA r ⟨k, hk⟩ (VA.x ⟨i, by omega⟩) = 4 * (k - i) + 2 := by
  have d1 := dSpineToY_of_gt_lt r k (4 * i + 1) hk hkr (by omega)
  have d3 := dSpineToY_of_gt_lt r k (4 * i + 3) hk hkr (by omega)
  have hne : i ≠ k := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_x_last {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hkr : ¬ (k + 1 < r)) :
    potYA r ⟨k, hk⟩ (VA.x ⟨i, by omega⟩) = 4 * (r - 1 - i) + 1 := by
  have hk_eq : k = r - 1 := by omega
  subst k
  have d1 := dSpineToY_of_last r (r - 1) (4 * i + 1) hk hkr (by omega)
  have d3 := dSpineToY_of_last r (r - 1) (4 * i + 3) hk hkr (by omega)
  have hne : i ≠ r - 1 := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_y_lt {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hki : k < i) :
    potYA r ⟨k, hk⟩ (VA.y ⟨i, by omega⟩) = 4 * (i - k) + 1 := by
  have hj : k + 1 < r := by omega
  have d1 := dSpineToY_of_lt r k (4 * i + 1) hk hj (by omega)
  have d3 := dSpineToY_of_lt r k (4 * i + 3) hk hj (by omega)
  have hne : i ≠ k := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_y_gt_lt {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hik : i < k) (hkr : k + 1 < r) :
    potYA r ⟨k, hk⟩ (VA.y ⟨i, by omega⟩) = 4 * (k - i) + 1 := by
  have d1 := dSpineToY_of_gt_lt r k (4 * i + 1) hk hkr (by omega)
  have d3 := dSpineToY_of_gt_lt r k (4 * i + 3) hk hkr (by omega)
  have hne : i ≠ k := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_y_last {r k i : Nat} (hk : k < r) (hir : i + 1 < r) (hkr : ¬ (k + 1 < r)) :
    potYA r ⟨k, hk⟩ (VA.y ⟨i, by omega⟩) = 4 * (r - 1 - i) := by
  have hk_eq : k = r - 1 := by omega
  subst k
  have d1 := dSpineToY_of_last r (r - 1) (4 * i + 1) hk hkr (by omega)
  have d3 := dSpineToY_of_last r (r - 1) (4 * i + 3) hk hkr (by omega)
  have hne : i ≠ r - 1 := by omega
  simp [potYA, hne, hir, d1, d3]
  omega

private theorem potYA_xLast_lt {r k : Nat} (hr : 1 ≤ r) (hk : k < r - 1) :
    potYA r ⟨k, by omega⟩ (VA.x ⟨r - 1, by omega⟩) = 5 + 4 * (r - 2 - k) := by
  have hj : k + 1 < r := by omega
  have d1 := dSpineToY_of_lt r k (4 * (r - 1) + 1) (by omega) hj (by omega)
  have d3 := dSpineToY_of_lt r k (4 * (r - 1) + 3) (by omega) hj (by omega)
  have hne : r - 1 ≠ k := by omega
  have hnlt : ¬ (r - 1 + 1 < r) := by omega
  simp [potYA, hne, hnlt, d1, d3]
  omega

private theorem potYA_yLast_lt {r k : Nat} (hr : 1 ≤ r) (hk : k < r - 1) :
    potYA r ⟨k, by omega⟩ (VA.y ⟨r - 1, by omega⟩) = 4 + 4 * (r - 2 - k) := by
  have hj : k + 1 < r := by omega
  have d1 := dSpineToY_of_lt r k (4 * (r - 1) + 1) (by omega) hj (by omega)
  have d3 := dSpineToY_of_lt r k (4 * (r - 1) + 3) (by omega) hj (by omega)
  have hne : r - 1 ≠ k := by omega
  have hnlt : ¬ (r - 1 + 1 < r) := by omega
  simp [potYA, hne, hnlt, d1, d3]
  omega

private theorem mod4_mul4 (k : Nat) : (4 * k) % 4 = 0 := by omega
private theorem mod4_mul4_add1 (k : Nat) : (4 * k + 1) % 4 = 1 := by omega
private theorem mod4_mul4_add2 (k : Nat) : (4 * k + 2) % 4 = 2 := by omega
private theorem mod4_mul4_sub1 {k : Nat} (hk : 1 ≤ k) : (4 * k - 1) % 4 = 3 := by omega
private theorem mod4_mul4_sub3 {k : Nat} (hk : 1 ≤ k) : (4 * k - 3) % 4 = 1 := by omega

private theorem inv8_edgeClassA (r : Nat) (hr : 4 ≤ r) (ec : EdgeClassA r) :
    inv8OfList (4 * r + 10) (((finList r).map VA.y).map
      (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec))) =
    expectedInvA r ec := by
  rw [inv8_edgeDist_eq_edgePot r hr]
  cases ec with
  | eL0 =>
    rw [inv8Ico_one_seg_up (4 * r + 10) r hr _ 2 (4 * r - 3)]
    · have hm4 := mod4_mul4_sub3 (by omega : 1 ≤ r)
      simp [hm4, expectedInvA]; omega
    · intro k hk
      have d1 := dSpineToY_of_gt_lt r k 0 (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k 1 (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) 0 hk hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) 1 hk hnl (by omega)
      simp [hk, edgeOfClassA, potYA, d1, d2]; omega
    · omega
    · omega
  | eguLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 2 1]
    · simp [expectedInvA]
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * (r - 2) + 4) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * (r - 1) + 1) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * (r - 2) + 4) hk hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) (4 * (r - 1) + 1) hk hnl (by omega)
      simp [hk, edgeOfClassA, potYA, d1, d2]
    · omega
    · omega
  | euwLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 3 1]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * (r - 1) + 1) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * (r - 1) + 2) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have hc := (dSpineToY_u_eq_v_cases r ⟨r - 1, hk⟩ ⟨r - 1, hk⟩ rfl).2 hnl
      simp [hk, edgeOfClassA, potYA, hc.1, hc.2.1]
    · omega
    · omega
  | ewvLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 4 2]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * (r - 1) + 2) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * (r - 1) + 3) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have hc := (dSpineToY_u_eq_v_cases r ⟨r - 1, hk⟩ ⟨r - 1, hk⟩ rfl).2 hnl
      simp [hk, edgeOfClassA, potYA, hc.2.1, hc.2.2]
    · omega
    · omega
  | euyLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 3 0]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * (r - 1) + 1) (by omega) (by omega) (by omega)
      have d2 := potYA_yLast_lt (by omega) hk
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d2]; simp only [potYA, d1]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have hc := (dSpineToY_u_eq_v_cases r ⟨r - 1, hk⟩ ⟨r - 1, hk⟩ rfl).2 hnl
      simp [hk, edgeOfClassA, potYA, hc.1]
    · omega
    · omega
  | eyxLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 4 0]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := potYA_yLast_lt (by omega) hk
      have d2 := potYA_xLast_lt (by omega) hk
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1, d2]; omega
    · simp [show r - 1 < r by omega, edgeOfClassA, potYA]
    · omega
    · omega
  | exwLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 4 1]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := potYA_xLast_lt (by omega) hk
      have d2 := dSpineToY_of_lt r k (4 * (r - 1) + 2) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have hc := (dSpineToY_u_eq_v_cases r ⟨r - 1, hk⟩ ⟨r - 1, hk⟩ rfl).2 hnl
      simp [hk, edgeOfClassA, potYA, hc.2.1]
    · omega
    · omega
  | exvLast =>
    rw [inv8Ico_one_seg_down (4 * r + 10) r hr _ 5 1]
    · simp [expectedInvA]; omega
    · intro k hk
      have d1 := potYA_xLast_lt (by omega) hk
      have d2 := dSpineToY_of_lt r k (4 * (r - 1) + 3) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hk : r - 1 < r := by omega
      have hnl : ¬ (r - 1 + 1 < r) := by omega
      have hc := (dSpineToY_u_eq_v_cases r ⟨r - 1, hk⟩ ⟨r - 1, hk⟩ rfl).2 hnl
      simp [hk, edgeOfClassA, potYA, hc.2.2]
    · omega
    · omega
  | euw i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 3 5 2 (4 * (r - 1 - i.val))]
    · have hm4 : (4 * (r - 1 - i.val)) % 4 = 0 := mod4_mul4 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * i.val + 1) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.1, hc.2.1]
    · intro k h1 h2
      have d1 := dSpineToY_of_gt_lt r k (4 * i.val + 1) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * i.val + 1) (by omega) hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) (4 * i.val + 2) (by omega) hnl (by omega)
      simp [show r - 1 < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | ewv i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 4 4 1 (4 * (r - 1 - i.val) - 1)]
    · have hm4 : (4 * (r - 1 - i.val) - 1) % 4 = 3 := mod4_mul4_sub1 (by omega)
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.2.1, hc.2.2]
    · intro k h1 h2
      have d1 := dSpineToY_of_gt_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * i.val + 2) (by omega) hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) (4 * i.val + 3) (by omega) hnl (by omega)
      simp [show r - 1 < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | eux i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 3 6 1 (4 * (r - 1 - i.val) + 1)]
    · have hm4 : (4 * (r - 1 - i.val) + 1) % 4 = 1 := mod4_mul4_add1 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * i.val + 1) (by omega) (by omega) (by omega)
      have d2 := potYA_x_lt (by omega : k < r) (by omega : i.val + 1 < r) hk
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d2]; simp only [potYA, d1]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.1]
    · intro k h1 h2
      have d1 := dSpineToY_of_gt_lt r k (4 * i.val + 1) (by omega) (by omega) (by omega)
      have d2 := potYA_x_gt_lt (by omega : k < r) (by omega : i.val + 1 < r) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d2]; simp only [potYA, d1]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * i.val + 1) (by omega) hnl (by omega)
      have d2 := potYA_x_last (by omega : r - 1 < r) (by omega : i.val + 1 < r) hnl
      simp only [show r - 1 < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d2]; simp only [potYA, d1]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | exw i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 4 5 1 (4 * (r - 1 - i.val))]
    · have hm4 : (4 * (r - 1 - i.val)) % 4 = 0 := mod4_mul4 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := potYA_x_lt (by omega : k < r) (by omega : i.val + 1 < r) hk
      have d2 := dSpineToY_of_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.2.1]
    · intro k h1 h2
      have d1 := potYA_x_gt_lt (by omega : k < r) (by omega : i.val + 1 < r) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * i.val + 2) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := potYA_x_last (by omega : r - 1 < r) (by omega : i.val + 1 < r) hnl
      have d2 := dSpineToY_of_last r (r - 1) (4 * i.val + 2) (by omega) hnl (by omega)
      simp only [show r - 1 < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | exy i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 4 5 0 (4 * (r - 1 - i.val))]
    · have hm4 : (4 * (r - 1 - i.val)) % 4 = 0 := mod4_mul4 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := potYA_x_lt (by omega : k < r) (by omega : i.val + 1 < r) hk
      have d2 := potYA_y_lt (by omega : k < r) (by omega : i.val + 1 < r) hk
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]; rw [d1, d2]; omega
    · simp [show i.val < r by omega, edgeOfClassA, potYA]
    · intro k h1 h2
      have d1 := potYA_x_gt_lt (by omega : k < r) (by omega : i.val + 1 < r) (by omega) (by omega)
      have d2 := potYA_y_gt_lt (by omega : k < r) (by omega : i.val + 1 < r) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]; rw [d1, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := potYA_x_last (by omega : r - 1 < r) (by omega : i.val + 1 < r) hnl
      have d2 := potYA_y_last (by omega : r - 1 < r) (by omega : i.val + 1 < r) hnl
      simp only [show r - 1 < r by omega, ↓reduceDIte, edgeOfClassA]; rw [d1, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | eyv i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 5 4 0 (4 * (r - 1 - i.val) - 1)]
    · have hm4 : (4 * (r - 1 - i.val) - 1) % 4 = 3 := mod4_mul4_sub1 (by omega)
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := potYA_y_lt (by omega : k < r) (by omega : i.val + 1 < r) hk
      have d2 := dSpineToY_of_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.2.2]
    · intro k h1 h2
      have d1 := potYA_y_gt_lt (by omega : k < r) (by omega : i.val + 1 < r) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      simp only [show k < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := potYA_y_last (by omega : r - 1 < r) (by omega : i.val + 1 < r) hnl
      have d2 := dSpineToY_of_last r (r - 1) (4 * i.val + 3) (by omega) hnl (by omega)
      simp only [show r - 1 < r by omega, ↓reduceDIte, edgeOfClassA]
      rw [d1]; simp only [potYA, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | evg i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 5 3 1 (4 * (r - 2 - i.val) + 2)]
    · have hm4 : (4 * (r - 2 - i.val) + 2) % 4 = 2 := mod4_mul4_add2 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * i.val + 4) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hc := dSpineToY_of_eq r i.val (by omega) (by omega)
      have d2 := dSpineToY_of_lt r i.val (4 * i.val + 4) (by omega) (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, hc.2.2, d2]
    · intro k h1 h2
      have d1 := dSpineToY_of_gt_lt r k (4 * i.val + 3) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * i.val + 4) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * i.val + 3) (by omega) hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) (4 * i.val + 4) (by omega) hnl (by omega)
      simp [show r - 1 < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _
  | egu i =>
    have hi := i.isLt
    rw [inv8Ico_two_seg (4 * r + 10) r hr _ i.val (by omega) 6 2 2 (4 * (r - 2 - i.val) + 1)]
    · have hm4 : (4 * (r - 2 - i.val) + 1) % 4 = 1 := mod4_mul4_add1 _
      dsimp only [expectedInvA]
      simp only [hm4]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))) <;>
        (simp <;> (try split) <;> (try split) <;> (try split) <;> omega)
    · intro k hk
      have d1 := dSpineToY_of_lt r k (4 * i.val + 4) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r k (4 * (i.val + 1) + 1) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have d1 := dSpineToY_of_lt r i.val (4 * i.val + 4) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_lt r i.val (4 * (i.val + 1) + 1) (by omega) (by omega) (by omega)
      simp [show i.val < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · intro k h1 h2
      have d1 := dSpineToY_of_gt_lt r k (4 * i.val + 4) (by omega) (by omega) (by omega)
      have d2 := dSpineToY_of_gt_lt r k (4 * (i.val + 1) + 1) (by omega) (by omega) (by omega)
      simp [show k < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · have hnl : ¬ (r - 1 + 1 < r) := by omega
      have d1 := dSpineToY_of_last r (r - 1) (4 * i.val + 4) (by omega) hnl (by omega)
      have d2 := dSpineToY_of_last r (r - 1) (4 * (i.val + 1) + 1) (by omega) hnl (by omega)
      simp [show r - 1 < r by omega, edgeOfClassA, potYA, d1, d2]; omega
    · intro k hk; simp [hk]; exact min_potYA_le r ⟨k, hk⟩ _ _

private def decodeEdgeA (r : Nat) (hr : 4 ≤ r)
    (inv : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option (EdgeClassA r) :=
  let (c0, c1, c2, c3, mn, m0, m1, m3) := inv
  if c0 = 0 ∧ c1 = 1 ∧ c2 = r - 1 then
    if mn = 1 then some .eguLast
    else if m1 = 4 * r - 3 then some .eL0
    else if h : r - 2 - (m1 - 1) / 4 < r - 2 then some (.egu ⟨r - 2 - (m1 - 1) / 4, h⟩) else none
  else if c0 = r then
    if m0 = 4 * (r - 1) then some .eyxLast
    else some (.exy ⟨r - 2, by omega⟩)
  else if c1 = r then some .exvLast
  else if c0 = r - 1 ∧ c2 = 1 then some .ewvLast
  else if c0 = 1 ∧ c3 = r - 1 then some .euyLast
  else if c0 = 0 ∧ c2 = 0 ∧ c3 = r - 1 then some .euwLast
  else if c0 = 1 ∧ c2 = 1 then
    if h : c3 < r - 1 then some (.euw ⟨c3, h⟩) else none
  else if c0 = 0 ∧ c2 = 1 then
    if c1 = 2 ∧ m1 = 9 then some (.eux ⟨r - 3, by omega⟩)
    else if h : c1 - 1 < r - 1 then some (.evg ⟨c1 - 1, h⟩) else none
  else if c0 = 0 ∧ c1 = 2 then
    if h : c3 < r - 1 then some (.eux ⟨c3, h⟩) else none
  else if c2 = 0 ∧ c3 = 0 then
    if mn = 1 then
      if c0 = r - 1 ∧ m0 = 4 * (r - 1) then some .exwLast
      else if h : c0 - 1 < r - 1 then some (.exw ⟨c0 - 1, h⟩) else none
    else if h : c0 - 2 < r - 1 then some (.exy ⟨c0 - 2, h⟩) else none
  else if c2 = 0 ∧ c3 = 1 then
    if mn = 1 then
      if h : r - 1 - (m3 + 1) / 4 < r - 1 then some (.ewv ⟨r - 1 - (m3 + 1) / 4, h⟩) else none
    else if h : c1 < r - 1 then some (.eyv ⟨c1, h⟩) else none
  else none

private theorem ite_eq_l {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_r {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_l {α : Type} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem decodeEdgeA_expectedInvA (r : Nat) (hr : 4 ≤ r) (ec : EdgeClassA r) :
    decodeEdgeA r hr (expectedInvA r ec) = some ec := by
  cases ec with
  | eL0 =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | eguLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_l (by omega), ite_eq_l (by omega)]
  | euwLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_l (by omega)]
  | ewvLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | euyLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_l (by omega)]
  | eyxLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
  | exwLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
  | exvLast =>
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | euw i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
  | ewv i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega),
        dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassA.ewv x)) (Fin.ext (by (try dsimp); all_goals omega))
  | eux i =>
    have hi := i.isLt
    by_cases hir : i.val = r - 3
    · dsimp only [expectedInvA, decodeEdgeA]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
          ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassA.eux x)) (Fin.ext (by (try dsimp); all_goals omega))
    · dsimp only [expectedInvA, decodeEdgeA]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_l (by omega), dite_eq_l (by omega)]
  | exw i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega), ite_eq_r (by omega),
        dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassA.exw x)) (Fin.ext (by (try dsimp); all_goals omega))
  | exy i =>
    have hi := i.isLt
    by_cases hir : i.val = r - 2
    · dsimp only [expectedInvA, decodeEdgeA]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega)]
      exact congrArg (fun x => some (EdgeClassA.exy x)) (Fin.ext (by (try dsimp); all_goals omega))
    · dsimp only [expectedInvA, decodeEdgeA]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassA.exy x)) (Fin.ext (by (try dsimp); all_goals omega))
  | eyv i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega),
        dite_eq_l (by omega)]
  | evg i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
        ite_eq_r (by omega), dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassA.evg x)) (Fin.ext (by (try dsimp); all_goals omega))
  | egu i =>
    have hi := i.isLt
    dsimp only [expectedInvA, decodeEdgeA]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassA.egu x)) (Fin.ext (by (try dsimp); all_goals omega))

private theorem medimA_le (r : Nat) (hr : 4 ≤ r) :
    IsEdgeMultisetResolving (graphA r) (connectedA r (by omega)) ((finList r).map VA.y) := by
  refine ⟨?_, nodup_map_of_inj (fun a b h => by injection h) (finList_nodup r), ?_⟩
  · cases h : finList r with
    | nil => have hlen := finList_length r; rw [h] at hlen; simp at hlen; omega
    | cons _ _ => simp
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 h2 hmeq
    have hcls1 : ∃ ec₁ : EdgeClassA r, SameEdge (u₁, v₁) (edgeOfClassA hr ec₁) := by
      rcases h1 with h1 | h1
      · exact classify_dirAdjA hr h1
      · rcases classify_dirAdjA hr h1 with ⟨ec₁, hs⟩
        exact ⟨ec₁, sameEdge_trans (sameEdge_swap u₁ v₁) hs⟩
    have hcls2 : ∃ ec₂ : EdgeClassA r, SameEdge (u₂, v₂) (edgeOfClassA hr ec₂) := by
      rcases h2 with h2 | h2
      · exact classify_dirAdjA hr h2
      · rcases classify_dirAdjA hr h2 with ⟨ec₂, hs⟩
        exact ⟨ec₂, sameEdge_trans (sameEdge_swap u₂ v₂) hs⟩
    rcases hcls1 with ⟨ec₁, hs₁⟩
    rcases hcls2 with ⟨ec₂, hs₂⟩
    have hmeq' : MultisetEq
        (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₁)))
        (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₂))) := by
      have he1 : (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (u₁, v₁))) =
          (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₁))) :=
        list_map_eq_on (fun s _ => edgeDist_eq_of_sameEdge _ _ hs₁ s)
      have he2 : (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (u₂, v₂))) =
          (((finList r).map VA.y).map (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₂))) :=
        list_map_eq_on (fun s _ => edgeDist_eq_of_sameEdge _ _ hs₂ s)
      rw [← he1, ← he2]
      exact hmeq
    have hne : (((finList r).map VA.y).map
        (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₁))) ≠ [] := by
      cases h : finList r with
      | nil => have hlen := finList_length r; rw [h] at hlen; simp at hlen; omega
      | cons _ _ => simp
    have hle : ∀ x ∈ (((finList r).map VA.y).map
        (edgeDist (graphA r) (connectedA r (by omega)) (edgeOfClassA hr ec₁))), x ≤ 4 * r + 10 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
      simp only [edgeDist]
      rw [distA_y r (by omega) s, distA_y r (by omega) s]
      exact min_potYA_le r s _ _
    have hinv : expectedInvA r ec₁ = expectedInvA r ec₂ := by
      rw [← inv8_edgeClassA r hr ec₁, ← inv8_edgeClassA r hr ec₂]
      exact inv8_eq_of_multisetEq (4 * r + 10) hmeq' hne hle
    have hdec : (some ec₁ : Option (EdgeClassA r)) = some ec₂ := by
      rw [← decodeEdgeA_expectedInvA r hr ec₁, ← decodeEdgeA_expectedInvA r hr ec₂, hinv]
    have hec : ec₁ = ec₂ := by injection hdec
    subst hec
    exact sameEdge_trans hs₁ (sameEdge_symm hs₂)

private theorem hasEdgeMultisetDim_A (r : Nat) (hr : 4 ≤ r) :
    HasEdgeMultisetDim (graphA r) (connectedA r (by omega)) r := by
  refine ⟨⟨(finList r).map VA.y, ?_, medimA_le r hr⟩, ?_⟩
  · simp [finList_length]
  · intro T hres
    exact @medimA_ge r (by omega) T hres

/-! ## Section 6: Family B_r (r ≥ 4): dim_m(B_r) = r and edim_m(B_r) = 3 -/

inductive VB (r : Nat) where
  | L0 : VB r
  | g0a : VB r
  | g0b : VB r
  | g : Fin (r - 2) → VB r
  | u : Fin r → VB r
  | c : Fin r → VB r
  | b : Fin r → VB r
  | x : Fin r → VB r
  | y : Fin r → VB r
  | a : Fin r → VB r
  | v : Fin r → VB r
  deriving DecidableEq

def vbIdx {r : Nat} : VB r → Nat
  | VB.L0 => 0
  | VB.g0a => 1
  | VB.g0b => 2
  | VB.g k => 3 + 11 * k.val
  | VB.u i => 4 + 11 * i.val
  | VB.c i => 5 + 11 * i.val
  | VB.b i => 6 + 11 * i.val
  | VB.x i => 7 + 11 * i.val
  | VB.y i => 8 + 11 * i.val
  | VB.a i => 9 + 11 * i.val
  | VB.v i => 10 + 11 * i.val

theorem vbIdx_inj {r : Nat} (z₁ z₂ : VB r) (h : vbIdx z₁ = vbIdx z₂) : z₁ = z₂ := by
  cases z₁ <;> cases z₂ <;> simp [vbIdx] at h <;>
    first | rfl | (exfalso; omega) | (exact congrArg _ (Fin.ext (by (try dsimp); all_goals omega)))

def vbToFin {r : Nat} (hr : 2 ≤ r) (z : VB r) : Fin (8 * r + 1) :=
  match z with
  | VB.L0 => ⟨0, by omega⟩
  | VB.g0a => ⟨1, by omega⟩
  | VB.g0b => ⟨2, by omega⟩
  | VB.g k => ⟨3 + k.val, by omega⟩
  | VB.u i => ⟨r + 1 + 7 * i.val, by omega⟩
  | VB.c i => ⟨r + 1 + 7 * i.val + 1, by omega⟩
  | VB.b i => ⟨r + 1 + 7 * i.val + 2, by omega⟩
  | VB.x i => ⟨r + 1 + 7 * i.val + 3, by omega⟩
  | VB.y i => ⟨r + 1 + 7 * i.val + 4, by omega⟩
  | VB.a i => ⟨r + 1 + 7 * i.val + 5, by omega⟩
  | VB.v i => ⟨r + 1 + 7 * i.val + 6, by omega⟩

def vbOfFin {r : Nat} (hr : 2 ≤ r) (p : Fin (8 * r + 1)) : VB r :=
  if h0 : p.val = 0 then VB.L0
  else if h1 : p.val = 1 then VB.g0a
  else if h2 : p.val = 2 then VB.g0b
  else if h : p.val < r + 1 then VB.g ⟨p.val - 3, by omega⟩
  else
    let off := p.val - (r + 1)
    let i := off / 7
    let q := off % 7
    if hi : i < r then
      if q = 0 then VB.u ⟨i, hi⟩
      else if q = 1 then VB.c ⟨i, hi⟩
      else if q = 2 then VB.b ⟨i, hi⟩
      else if q = 3 then VB.x ⟨i, hi⟩
      else if q = 4 then VB.y ⟨i, hi⟩
      else if q = 5 then VB.a ⟨i, hi⟩
      else VB.v ⟨i, hi⟩
    else VB.L0

theorem vbOfFin_toFin {r : Nat} (hr : 2 ≤ r) (z : VB r) :
    vbOfFin hr (vbToFin hr z) = z := by
  cases z with
  | L0 => simp [vbToFin, vbOfFin]
  | g0a => simp [vbToFin, vbOfFin]
  | g0b => simp [vbToFin, vbOfFin]
  | g k =>
    have hk := k.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : 3 + k.val ≠ 0 := by omega
    have h1 : 3 + k.val ≠ 1 := by omega
    have h2 : 3 + k.val ≠ 2 := by omega
    have h3 : 3 + k.val < r + 1 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    exact congrArg VB.g (Fin.ext (by dsimp; omega))
  | u i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val - (r + 1)) % 7 = 0 := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte, hdiv, hmod, hi]
  | c i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 1 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 1 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 1 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 1 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 1 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 1 - (r + 1)) % 7 = 1 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp
  | b i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 2 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 2 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 2 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 2 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 2 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 2 - (r + 1)) % 7 = 2 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp
  | x i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 3 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 3 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 3 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 3 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 3 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 3 - (r + 1)) % 7 = 3 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp
  | y i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 4 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 4 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 4 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 4 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 4 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 4 - (r + 1)) % 7 = 4 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp
  | a i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 5 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 5 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 5 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 5 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 5 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 5 - (r + 1)) % 7 = 5 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp
  | v i =>
    have hi := i.isLt
    simp only [vbToFin, vbOfFin]
    have h0 : r + 1 + 7 * i.val + 6 ≠ 0 := by omega
    have h1 : r + 1 + 7 * i.val + 6 ≠ 1 := by omega
    have h2 : r + 1 + 7 * i.val + 6 ≠ 2 := by omega
    have h3 : ¬ (r + 1 + 7 * i.val + 6 < r + 1) := by omega
    have hdiv : (r + 1 + 7 * i.val + 6 - (r + 1)) / 7 = i.val := by omega
    have hmod : (r + 1 + 7 * i.val + 6 - (r + 1)) % 7 = 6 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, hdiv, hmod, hi]; simp

theorem vbToFin_ofFin {r : Nat} (hr : 2 ≤ r) (p : Fin (8 * r + 1)) :
    vbToFin hr (vbOfFin hr p) = p := by
  have hp := p.isLt
  unfold vbOfFin
  by_cases h0 : p.val = 0
  · simp only [h0, ↓reduceDIte, vbToFin]; exact Fin.ext h0.symm
  · by_cases h1 : p.val = 1
    · simp only [h1, ↓reduceDIte, vbToFin]; exact Fin.ext h1.symm
    · by_cases h2 : p.val = 2
      · simp only [h2, ↓reduceDIte, vbToFin]; exact Fin.ext h2.symm
      · by_cases h3 : p.val < r + 1
        · simp only [h0, h1, h2, h3, ↓reduceDIte, vbToFin]; exact Fin.ext (by dsimp; omega)
        · have hi : (p.val - (r + 1)) / 7 < r := by omega
          simp only [h0, h1, h2, h3, hi, ↓reduceDIte]
          by_cases q0 : (p.val - (r + 1)) % 7 = 0
          · simp only [q0, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
          · by_cases q1 : (p.val - (r + 1)) % 7 = 1
            · simp only [q1, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
            · by_cases q2 : (p.val - (r + 1)) % 7 = 2
              · simp only [q2, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
              · by_cases q3 : (p.val - (r + 1)) % 7 = 3
                · simp only [q3, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
                · by_cases q4 : (p.val - (r + 1)) % 7 = 4
                  · simp only [q4, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
                  · by_cases q5 : (p.val - (r + 1)) % 7 = 5
                    · simp only [q5, ↓reduceIte, vbToFin]; exact Fin.ext (by dsimp; omega)
                    · have q6 : (p.val - (r + 1)) % 7 = 6 := by omega
                      simp only [q6, vbToFin]; exact Fin.ext (by dsimp; omega)

def dirAdjB (r : Nat) : VB r → VB r → Prop
  | VB.L0, VB.u i => i.val = 0
  | VB.u i, VB.c j => i.val = j.val
  | VB.c i, VB.v j => i.val = j.val
  | VB.c i, VB.b j => i.val = j.val
  | VB.u i, VB.x j => i.val = j.val
  | VB.x i, VB.a j => i.val = j.val
  | VB.a i, VB.y j => i.val = j.val
  | VB.y i, VB.v j => i.val = j.val
  | VB.v i, VB.g0a => i.val = 0
  | VB.g0a, VB.g0b => True
  | VB.g0b, VB.u i => i.val = 1
  | VB.v i, VB.g k => i.val = k.val + 1
  | VB.g k, VB.u i => i.val = k.val + 2
  | _, _ => False

def graphB (r : Nat) : SimpleGraph (VB r) where
  adj x y := dirAdjB r x y ∨ dirAdjB r y x
  symm := by intro x y h; rcases h with h | h; exact Or.inr h; exact Or.inl h
  loopless := by intro x h; cases x <;> simp [dirAdjB] at h

private theorem walkB_step (r : Nat) (u v : VB r) (h : (graphB r).adj u v) : Walk (graphB r) u v 1 :=
  Walk.cons h Walk.nil

private theorem walkB_u_to_L0 (r : Nat) (hr : 4 ≤ r) :
    ∀ n (hn : n < r), ∃ k, Walk (graphB r) (VB.u ⟨n, hn⟩) VB.L0 k
  | 0, hn => ⟨1, walkB_step r _ _ (Or.inr (by simp [dirAdjB]))⟩
  | 1, hn =>
    ⟨6, walk_append (walkB_step r _ VB.g0b (Or.inr (by simp [dirAdjB])))
         (walk_append (walkB_step r _ VB.g0a (Or.inr (by simp [dirAdjB])))
          (walk_append (walkB_step r _ (VB.v ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB])))
           (walk_append (walkB_step r _ (VB.c ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB])))
            (walk_append (walkB_step r _ (VB.u ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB])))
             (walkB_step r _ VB.L0 (Or.inr (by simp [dirAdjB])))))))⟩
  | n + 2, hn => by
    rcases walkB_u_to_L0 r hr (n + 1) (by omega) with ⟨k, hw⟩
    have hgn : n < r - 2 := by omega
    have w1 :=
      walk_append (walkB_step r (VB.u ⟨n + 2, hn⟩) (VB.g ⟨n, hgn⟩) (Or.inr (by simp [dirAdjB])))
       (walk_append (walkB_step r (VB.g ⟨n, hgn⟩) (VB.v ⟨n + 1, by omega⟩) (Or.inr (by simp [dirAdjB])))
        (walk_append (walkB_step r (VB.v ⟨n + 1, by omega⟩) (VB.c ⟨n + 1, by omega⟩) (Or.inr (by simp [dirAdjB])))
         (walkB_step r (VB.c ⟨n + 1, by omega⟩) (VB.u ⟨n + 1, by omega⟩) (Or.inr (by simp [dirAdjB])))))
    exact ⟨_, walk_append w1 hw⟩

theorem connectedB (r : Nat) (hr : 4 ≤ r) : Connected (graphB r) := by
  have toL0 : ∀ z : VB r, ∃ k, Walk (graphB r) z VB.L0 k := by
    intro z
    cases z with
    | L0 => exact ⟨0, Walk.nil⟩
    | g0a =>
      rcases walkB_u_to_L0 r hr 0 (by omega) with ⟨k, hw⟩
      have w1 :=
        walk_append (walkB_step r VB.g0a (VB.v ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB])))
         (walk_append (walkB_step r (VB.v ⟨0, by omega⟩) (VB.c ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB])))
          (walkB_step r (VB.c ⟨0, by omega⟩) (VB.u ⟨0, by omega⟩) (Or.inr (by simp [dirAdjB]))))
      exact ⟨_, walk_append w1 hw⟩
    | g0b =>
      rcases walkB_u_to_L0 r hr 1 (by omega) with ⟨k, hw⟩
      exact ⟨_, Walk.cons (Or.inl (by simp [dirAdjB])) hw⟩
    | g m =>
      have hm := m.isLt
      rcases walkB_u_to_L0 r hr (m.val + 2) (by omega) with ⟨k, hw⟩
      exact ⟨_, Walk.cons (Or.inl (by simp [dirAdjB])) hw⟩
    | u i => exact walkB_u_to_L0 r hr i.val i.isLt
    | c i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, Walk.cons (Or.inr (by simp [dirAdjB])) hw⟩
    | b i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, walk_append (walkB_step r (VB.b i) (VB.c i) (Or.inr (by simp [dirAdjB])))
        (Walk.cons (Or.inr (by simp [dirAdjB])) hw)⟩
    | x i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, Walk.cons (Or.inr (by simp [dirAdjB])) hw⟩
    | a i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, walk_append (walkB_step r (VB.a i) (VB.x i) (Or.inr (by simp [dirAdjB])))
        (Walk.cons (Or.inr (by simp [dirAdjB])) hw)⟩
    | y i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, walk_append (walkB_step r (VB.y i) (VB.v i) (Or.inl (by simp [dirAdjB])))
        (walk_append (walkB_step r (VB.v i) (VB.c i) (Or.inr (by simp [dirAdjB])))
         (Walk.cons (Or.inr (by simp [dirAdjB])) hw))⟩
    | v i =>
      rcases walkB_u_to_L0 r hr i.val i.isLt with ⟨k, hw⟩
      exact ⟨_, walk_append (walkB_step r (VB.v i) (VB.c i) (Or.inr (by simp [dirAdjB])))
        (Walk.cons (Or.inr (by simp [dirAdjB])) hw)⟩
  intro x y
  rcases toL0 x with ⟨k₁, hx⟩
  rcases toL0 y with ⟨k₂, hy⟩
  exact ⟨_, walk_append hx (walk_reverse hy)⟩

/-! ### Edge Multiset Dimension of B_r: edim_m(B_r) = 3 -/

private def baseB (i : Nat) : Nat := if i = 0 then 1 else 4 * i + 2

private def potL0B {r : Nat} : VB r → Nat
  | VB.L0 => 0
  | VB.g0a => 4
  | VB.g0b => 5
  | VB.g k => 4 * k.val + 9
  | VB.u i => baseB i.val
  | VB.c i => baseB i.val + 1
  | VB.b i => baseB i.val + 2
  | VB.x i => baseB i.val + 1
  | VB.y i => baseB i.val + 3
  | VB.a i => baseB i.val + 2
  | VB.v i => baseB i.val + 2

private def potU0B {r : Nat} : VB r → Nat
  | VB.L0 => 1
  | z => potL0B z - 1

private def potVRB (r : Nat) : VB r → Nat
  | VB.L0 => 4 * r
  | VB.g0a => 4 * r - 4
  | VB.g0b => 4 * r - 5
  | VB.g k => 4 * r - (4 * k.val + 9)
  | VB.u i => 4 * r - baseB i.val
  | VB.c i => 4 * r - (baseB i.val + 1)
  | VB.b i => 4 * r - baseB i.val
  | VB.v i => 4 * r - (baseB i.val + 2)
  | VB.y i => 4 * r - (baseB i.val + 1)
  | VB.a i => 4 * r - baseB i.val
  | VB.x i => 4 * r - baseB i.val + 1

private theorem distB_L0 (r : Nat) (hr : 4 ≤ r) :
    ∀ z : VB r, dist (graphB r) (connectedB r hr) z VB.L0 = potL0B z := by
  apply dist_eq_of_potential (graphB r) (connectedB r hr) VB.L0 potL0B
  · rfl
  · intro z hz
    cases z with
    | L0 => rfl
    | g0a => simp [potL0B] at hz
    | g0b => simp [potL0B] at hz
    | g k => simp [potL0B] at hz
    | u i | c i | b i | x i | y i | a i | v i =>
      simp [potL0B, baseB] at hz <;> (try split at hz) <;> omega
  · have hdir : ∀ a b, dirAdjB r a b → potL0B b ≤ potL0B a + 1 ∧ potL0B a ≤ potL0B b + 1 := by
      intro a b hab
      match a, b with
      | VB.L0, VB.u i => simp [dirAdjB] at hab; simp [potL0B, baseB, hab]
      | VB.u i, VB.c j | VB.c i, VB.v j | VB.c i, VB.b j
      | VB.u i, VB.x j | VB.x i, VB.a j | VB.a i, VB.y j | VB.y i, VB.v j =>
        simp [dirAdjB] at hab; simp [potL0B, hab] <;> (try omega)
      | VB.v i, VB.g0a => simp [dirAdjB] at hab; simp [potL0B, baseB, hab]
      | VB.g0a, VB.g0b => simp [potL0B]
      | VB.g0b, VB.u i => simp [dirAdjB] at hab; simp [potL0B, baseB, hab]
      | VB.v i, VB.g k =>
        simp [dirAdjB] at hab
        simp [potL0B, baseB, hab]; omega
      | VB.g k, VB.u i =>
        simp [dirAdjB] at hab
        simp [potL0B, baseB, hab]; omega
      | VB.L0, VB.L0 | VB.L0, VB.g0a | VB.L0, VB.g0b | VB.L0, VB.g _
      | VB.L0, VB.c _ | VB.L0, VB.b _ | VB.L0, VB.x _ | VB.L0, VB.y _ | VB.L0, VB.a _ | VB.L0, VB.v _
      | VB.g0a, VB.L0 | VB.g0a, VB.g0a | VB.g0a, VB.g _ | VB.g0a, VB.u _ | VB.g0a, VB.c _
      | VB.g0a, VB.b _ | VB.g0a, VB.x _ | VB.g0a, VB.y _ | VB.g0a, VB.a _ | VB.g0a, VB.v _
      | VB.g0b, VB.L0 | VB.g0b, VB.g0a | VB.g0b, VB.g0b | VB.g0b, VB.g _ | VB.g0b, VB.c _
      | VB.g0b, VB.b _ | VB.g0b, VB.x _ | VB.g0b, VB.y _ | VB.g0b, VB.a _ | VB.g0b, VB.v _
      | VB.g _, VB.L0 | VB.g _, VB.g0a | VB.g _, VB.g0b | VB.g _, VB.g _ | VB.g _, VB.c _
      | VB.g _, VB.b _ | VB.g _, VB.x _ | VB.g _, VB.y _ | VB.g _, VB.a _ | VB.g _, VB.v _
      | VB.u _, VB.L0 | VB.u _, VB.g0a | VB.u _, VB.g0b | VB.u _, VB.g _ | VB.u _, VB.u _
      | VB.u _, VB.b _ | VB.u _, VB.y _ | VB.u _, VB.a _ | VB.u _, VB.v _
      | VB.c _, VB.L0 | VB.c _, VB.g0a | VB.c _, VB.g0b | VB.c _, VB.g _ | VB.c _, VB.u _
      | VB.c _, VB.c _ | VB.c _, VB.x _ | VB.c _, VB.y _ | VB.c _, VB.a _
      | VB.b _, VB.L0 | VB.b _, VB.g0a | VB.b _, VB.g0b | VB.b _, VB.g _ | VB.b _, VB.u _
      | VB.b _, VB.c _ | VB.b _, VB.b _ | VB.b _, VB.x _ | VB.b _, VB.y _ | VB.b _, VB.a _ | VB.b _, VB.v _
      | VB.x _, VB.L0 | VB.x _, VB.g0a | VB.x _, VB.g0b | VB.x _, VB.g _ | VB.x _, VB.u _
      | VB.x _, VB.c _ | VB.x _, VB.b _ | VB.x _, VB.x _ | VB.x _, VB.y _ | VB.x _, VB.v _
      | VB.y _, VB.L0 | VB.y _, VB.g0a | VB.y _, VB.g0b | VB.y _, VB.g _ | VB.y _, VB.u _
      | VB.y _, VB.c _ | VB.y _, VB.b _ | VB.y _, VB.x _ | VB.y _, VB.y _ | VB.y _, VB.a _
      | VB.a _, VB.L0 | VB.a _, VB.g0a | VB.a _, VB.g0b | VB.a _, VB.g _ | VB.a _, VB.u _
      | VB.a _, VB.c _ | VB.a _, VB.b _ | VB.a _, VB.x _ | VB.a _, VB.a _ | VB.a _, VB.v _
      | VB.v _, VB.L0 | VB.v _, VB.g0b | VB.v _, VB.u _ | VB.v _, VB.c _ | VB.v _, VB.b _
      | VB.v _, VB.x _ | VB.v _, VB.y _ | VB.v _, VB.a _ | VB.v _, VB.v _ =>
        simp [dirAdjB] at hab
    intro z₁ z₂ hadj; rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 => simp [potL0B] at hpos
    | g0a => exact ⟨VB.v ⟨0, by omega⟩, Or.inr (by simp [dirAdjB]), by simp [potL0B, baseB]⟩
    | g0b => exact ⟨VB.g0a, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | g k =>
      have hk := k.isLt
      refine ⟨VB.v ⟨k.val + 1, by omega⟩, Or.inr (by simp [dirAdjB]), ?_⟩
      simp [potL0B, baseB]; omega
    | u i =>
      by_cases hi0 : i.val = 0
      · refine ⟨VB.L0, Or.inr (by simp [dirAdjB, hi0]), by simp [potL0B, baseB, hi0]⟩
      · by_cases hi1 : i.val = 1
        · refine ⟨VB.g0b, Or.inr (by simp [dirAdjB, hi1]), by simp [potL0B, baseB, hi1]⟩
        · have hk : i.val - 2 < r - 2 := by omega
          refine ⟨VB.g ⟨i.val - 2, hk⟩, Or.inr (by simp [dirAdjB]; omega), ?_⟩
          simp [potL0B, baseB, hi0]; omega
    | c i => exact ⟨VB.u i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | b i => exact ⟨VB.c i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | x i => exact ⟨VB.u i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | a i => exact ⟨VB.x i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | y i => exact ⟨VB.a i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩
    | v i => exact ⟨VB.c i, Or.inr (by simp [dirAdjB]), by simp [potL0B]⟩

private theorem distB_u0 (r : Nat) (hr : 4 ≤ r) :
    ∀ z : VB r, dist (graphB r) (connectedB r hr) z (VB.u ⟨0, by omega⟩) = potU0B z := by
  apply dist_eq_of_potential (graphB r) (connectedB r hr) (VB.u ⟨0, by omega⟩) potU0B
  · simp [potU0B, potL0B, baseB]
  · intro z hz
    cases z with
    | L0 => simp [potU0B] at hz
    | g0a | g0b | g _ | c _ | b _ | x _ | y _ | a _ | v _ =>
      simp [potU0B, potL0B, baseB] at hz <;> (try split at hz) <;> (try omega)
    | u i =>
      by_cases hi0 : i.val = 0
      · exact congrArg VB.u (Fin.ext hi0)
      · simp [potU0B, potL0B, baseB, hi0] at hz
  · have hdir : ∀ a b, dirAdjB r a b → potU0B b ≤ potU0B a + 1 ∧ potU0B a ≤ potU0B b + 1 := by
      intro a b hab
      match a, b with
      | VB.L0, VB.u i => simp [dirAdjB] at hab; simp [potU0B, potL0B, baseB, hab]
      | VB.u i, VB.c j | VB.c i, VB.v j | VB.c i, VB.b j
      | VB.u i, VB.x j | VB.x i, VB.a j | VB.a i, VB.y j | VB.y i, VB.v j =>
        simp [dirAdjB] at hab; simp [potU0B, potL0B, baseB, hab] <;> (try split) <;> (try omega)
      | VB.v i, VB.g0a => simp [dirAdjB] at hab; simp [potU0B, potL0B, baseB, hab]
      | VB.g0a, VB.g0b => simp [potU0B, potL0B]
      | VB.g0b, VB.u i => simp [dirAdjB] at hab; simp [potU0B, potL0B, baseB, hab]
      | VB.v i, VB.g k =>
        simp [dirAdjB] at hab
        simp [potU0B, potL0B, baseB, hab]; omega
      | VB.g k, VB.u i =>
        simp [dirAdjB] at hab
        simp [potU0B, potL0B, baseB, hab]; omega
      | VB.L0, VB.L0 | VB.L0, VB.g0a | VB.L0, VB.g0b | VB.L0, VB.g _
      | VB.L0, VB.c _ | VB.L0, VB.b _ | VB.L0, VB.x _ | VB.L0, VB.y _ | VB.L0, VB.a _ | VB.L0, VB.v _
      | VB.g0a, VB.L0 | VB.g0a, VB.g0a | VB.g0a, VB.g _ | VB.g0a, VB.u _ | VB.g0a, VB.c _
      | VB.g0a, VB.b _ | VB.g0a, VB.x _ | VB.g0a, VB.y _ | VB.g0a, VB.a _ | VB.g0a, VB.v _
      | VB.g0b, VB.L0 | VB.g0b, VB.g0a | VB.g0b, VB.g0b | VB.g0b, VB.g _ | VB.g0b, VB.c _
      | VB.g0b, VB.b _ | VB.g0b, VB.x _ | VB.g0b, VB.y _ | VB.g0b, VB.a _ | VB.g0b, VB.v _
      | VB.g _, VB.L0 | VB.g _, VB.g0a | VB.g _, VB.g0b | VB.g _, VB.g _ | VB.g _, VB.c _
      | VB.g _, VB.b _ | VB.g _, VB.x _ | VB.g _, VB.y _ | VB.g _, VB.a _ | VB.g _, VB.v _
      | VB.u _, VB.L0 | VB.u _, VB.g0a | VB.u _, VB.g0b | VB.u _, VB.g _ | VB.u _, VB.u _
      | VB.u _, VB.b _ | VB.u _, VB.y _ | VB.u _, VB.a _ | VB.u _, VB.v _
      | VB.c _, VB.L0 | VB.c _, VB.g0a | VB.c _, VB.g0b | VB.c _, VB.g _ | VB.c _, VB.u _
      | VB.c _, VB.c _ | VB.c _, VB.x _ | VB.c _, VB.y _ | VB.c _, VB.a _
      | VB.b _, VB.L0 | VB.b _, VB.g0a | VB.b _, VB.g0b | VB.b _, VB.g _ | VB.b _, VB.u _
      | VB.b _, VB.c _ | VB.b _, VB.b _ | VB.b _, VB.x _ | VB.b _, VB.y _ | VB.b _, VB.a _ | VB.b _, VB.v _
      | VB.x _, VB.L0 | VB.x _, VB.g0a | VB.x _, VB.g0b | VB.x _, VB.g _ | VB.x _, VB.u _
      | VB.x _, VB.c _ | VB.x _, VB.b _ | VB.x _, VB.x _ | VB.x _, VB.y _ | VB.x _, VB.v _
      | VB.y _, VB.L0 | VB.y _, VB.g0a | VB.y _, VB.g0b | VB.y _, VB.g _ | VB.y _, VB.u _
      | VB.y _, VB.c _ | VB.y _, VB.b _ | VB.y _, VB.x _ | VB.y _, VB.y _ | VB.y _, VB.a _
      | VB.a _, VB.L0 | VB.a _, VB.g0a | VB.a _, VB.g0b | VB.a _, VB.g _ | VB.a _, VB.u _
      | VB.a _, VB.c _ | VB.a _, VB.b _ | VB.a _, VB.x _ | VB.a _, VB.a _ | VB.a _, VB.v _
      | VB.v _, VB.L0 | VB.v _, VB.g0b | VB.v _, VB.u _ | VB.v _, VB.c _ | VB.v _, VB.b _
      | VB.v _, VB.x _ | VB.v _, VB.y _ | VB.v _, VB.a _ | VB.v _, VB.v _ =>
        simp [dirAdjB] at hab
    intro z₁ z₂ hadj; rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 => exact ⟨VB.u ⟨0, by omega⟩, Or.inl (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB]⟩
    | g0a => exact ⟨VB.v ⟨0, by omega⟩, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB]⟩
    | g0b => exact ⟨VB.g0a, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B]⟩
    | g k =>
      have hk := k.isLt
      refine ⟨VB.v ⟨k.val + 1, by omega⟩, Or.inr (by simp [dirAdjB]), ?_⟩
      simp [potU0B, potL0B, baseB]; omega
    | u i =>
      by_cases hi0 : i.val = 0
      · simp [potU0B, potL0B, baseB, hi0] at hpos
      · by_cases hi1 : i.val = 1
        · refine ⟨VB.g0b, Or.inr (by simp [dirAdjB, hi1]), by simp [potU0B, potL0B, baseB, hi1]⟩
        · have hk : i.val - 2 < r - 2 := by omega
          refine ⟨VB.g ⟨i.val - 2, hk⟩, Or.inr (by simp [dirAdjB]; omega), ?_⟩
          simp [potU0B, potL0B, baseB, hi0]; omega
    | c i => exact ⟨VB.u i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩
    | b i => exact ⟨VB.c i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩
    | x i => exact ⟨VB.u i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩
    | a i => exact ⟨VB.x i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩
    | y i => exact ⟨VB.a i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩
    | v i => exact ⟨VB.c i, Or.inr (by simp [dirAdjB]), by simp [potU0B, potL0B, baseB] <;> (try split) <;> (try omega)⟩

private theorem distB_vR (r : Nat) (hr : 4 ≤ r) :
    ∀ z : VB r, dist (graphB r) (connectedB r hr) z (VB.v ⟨r - 1, by omega⟩) = potVRB r z := by
  apply dist_eq_of_potential (graphB r) (connectedB r hr) (VB.v ⟨r - 1, by omega⟩) (potVRB r)
  · simp [potVRB, baseB, show r - 1 ≠ 0 by omega]; omega
  · intro z hz
    cases z with
    | L0 | g0a | g0b => simp [potVRB] at hz; omega
    | g k => have hk := k.isLt; simp [potVRB] at hz; omega
    | u i | c i | b i | x i | y i | a i =>
      have hi := i.isLt
      simp [potVRB, baseB] at hz <;> (try split at hz) <;> omega
    | v i =>
      have hi := i.isLt
      simp [potVRB, baseB] at hz
      by_cases hi0 : i.val = 0
      · simp [hi0] at hz; omega
      · simp [hi0] at hz; exact congrArg VB.v (Fin.ext (by (try dsimp); all_goals omega))
  · have hdir : ∀ a b, dirAdjB r a b → potVRB r b ≤ potVRB r a + 1 ∧ potVRB r a ≤ potVRB r b + 1 := by
      intro a b hab
      match a, b with
      | VB.L0, VB.u i => simp [dirAdjB] at hab; simp [potVRB, baseB, hab]; omega
      | VB.u i, VB.c j | VB.c i, VB.v j | VB.c i, VB.b j
      | VB.u i, VB.x j | VB.x i, VB.a j | VB.a i, VB.y j | VB.y i, VB.v j =>
        have hi := i.isLt
        simp [dirAdjB] at hab; simp [potVRB, baseB, hab] <;> (try split) <;> omega
      | VB.v i, VB.g0a => simp [dirAdjB] at hab; simp [potVRB, baseB, hab]; omega
      | VB.g0a, VB.g0b => simp [potVRB]; omega
      | VB.g0b, VB.u i => simp [dirAdjB] at hab; simp [potVRB, baseB, hab]; omega
      | VB.v i, VB.g k =>
        have hk := k.isLt; simp [dirAdjB] at hab
        simp [potVRB, baseB, hab]; omega
      | VB.g k, VB.u i =>
        have hk := k.isLt; simp [dirAdjB] at hab
        simp [potVRB, baseB, hab]; omega
      | VB.L0, VB.L0 | VB.L0, VB.g0a | VB.L0, VB.g0b | VB.L0, VB.g _
      | VB.L0, VB.c _ | VB.L0, VB.b _ | VB.L0, VB.x _ | VB.L0, VB.y _ | VB.L0, VB.a _ | VB.L0, VB.v _
      | VB.g0a, VB.L0 | VB.g0a, VB.g0a | VB.g0a, VB.g _ | VB.g0a, VB.u _ | VB.g0a, VB.c _
      | VB.g0a, VB.b _ | VB.g0a, VB.x _ | VB.g0a, VB.y _ | VB.g0a, VB.a _ | VB.g0a, VB.v _
      | VB.g0b, VB.L0 | VB.g0b, VB.g0a | VB.g0b, VB.g0b | VB.g0b, VB.g _ | VB.g0b, VB.c _
      | VB.g0b, VB.b _ | VB.g0b, VB.x _ | VB.g0b, VB.y _ | VB.g0b, VB.a _ | VB.g0b, VB.v _
      | VB.g _, VB.L0 | VB.g _, VB.g0a | VB.g _, VB.g0b | VB.g _, VB.g _ | VB.g _, VB.c _
      | VB.g _, VB.b _ | VB.g _, VB.x _ | VB.g _, VB.y _ | VB.g _, VB.a _ | VB.g _, VB.v _
      | VB.u _, VB.L0 | VB.u _, VB.g0a | VB.u _, VB.g0b | VB.u _, VB.g _ | VB.u _, VB.u _
      | VB.u _, VB.b _ | VB.u _, VB.y _ | VB.u _, VB.a _ | VB.u _, VB.v _
      | VB.c _, VB.L0 | VB.c _, VB.g0a | VB.c _, VB.g0b | VB.c _, VB.g _ | VB.c _, VB.u _
      | VB.c _, VB.c _ | VB.c _, VB.x _ | VB.c _, VB.y _ | VB.c _, VB.a _
      | VB.b _, VB.L0 | VB.b _, VB.g0a | VB.b _, VB.g0b | VB.b _, VB.g _ | VB.b _, VB.u _
      | VB.b _, VB.c _ | VB.b _, VB.b _ | VB.b _, VB.x _ | VB.b _, VB.y _ | VB.b _, VB.a _ | VB.b _, VB.v _
      | VB.x _, VB.L0 | VB.x _, VB.g0a | VB.x _, VB.g0b | VB.x _, VB.g _ | VB.x _, VB.u _
      | VB.x _, VB.c _ | VB.x _, VB.b _ | VB.x _, VB.x _ | VB.x _, VB.y _ | VB.x _, VB.v _
      | VB.y _, VB.L0 | VB.y _, VB.g0a | VB.y _, VB.g0b | VB.y _, VB.g _ | VB.y _, VB.u _
      | VB.y _, VB.c _ | VB.y _, VB.b _ | VB.y _, VB.x _ | VB.y _, VB.y _ | VB.y _, VB.a _
      | VB.a _, VB.L0 | VB.a _, VB.g0a | VB.a _, VB.g0b | VB.a _, VB.g _ | VB.a _, VB.u _
      | VB.a _, VB.c _ | VB.a _, VB.b _ | VB.a _, VB.x _ | VB.a _, VB.a _ | VB.a _, VB.v _
      | VB.v _, VB.L0 | VB.v _, VB.g0b | VB.v _, VB.u _ | VB.v _, VB.c _ | VB.v _, VB.b _
      | VB.v _, VB.x _ | VB.v _, VB.y _ | VB.v _, VB.a _ | VB.v _, VB.v _ =>
        simp [dirAdjB] at hab
    intro z₁ z₂ hadj; rcases hadj with h | h
    · exact (hdir z₁ z₂ h).1
    · exact (hdir z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 => exact ⟨VB.u ⟨0, by omega⟩, Or.inl (by simp [dirAdjB]), by simp [potVRB, baseB]; omega⟩
    | g0a => exact ⟨VB.g0b, Or.inl (by simp [dirAdjB]), by simp [potVRB]; omega⟩
    | g0b => exact ⟨VB.u ⟨1, by omega⟩, Or.inl (by simp [dirAdjB]), by simp [potVRB, baseB]; omega⟩
    | g k =>
      have hk := k.isLt
      refine ⟨VB.u ⟨k.val + 2, by omega⟩, Or.inl (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; omega
    | u i =>
      have hi := i.isLt
      refine ⟨VB.c i, Or.inl (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; split <;> omega
    | c i =>
      have hi := i.isLt
      refine ⟨VB.v i, Or.inl (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; split <;> omega
    | b i =>
      have hi := i.isLt
      refine ⟨VB.c i, Or.inr (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; split <;> omega
    | x i =>
      have hi := i.isLt
      refine ⟨VB.u i, Or.inr (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB] <;> (try split) <;> omega
    | a i =>
      have hi := i.isLt
      refine ⟨VB.y i, Or.inl (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; split <;> omega
    | y i =>
      have hi := i.isLt
      refine ⟨VB.v i, Or.inl (by simp [dirAdjB]), ?_⟩
      simp [potVRB, baseB]; split <;> omega
    | v i =>
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · refine ⟨VB.g0a, Or.inl (by simp [dirAdjB, hi0]), ?_⟩
        simp [potVRB, baseB, hi0]; omega
      · by_cases hir : i.val + 1 < r
        · refine ⟨VB.g ⟨i.val - 1, by omega⟩, Or.inl (by simp [dirAdjB]; omega), ?_⟩
          simp [potVRB, baseB, hi0]; omega
        · have hi_eq : i.val = r - 1 := by omega
          have hr1 : r - 1 ≠ 0 := by omega
          simp [potVRB, baseB, hi_eq, hr1] at hpos; omega

private inductive EdgeClassB (r : Nat) where
  | eL0 : EdgeClassB r
  | ev0g0a : EdgeClassB r
  | eg0ag0b : EdgeClassB r
  | eg0bu1 : EdgeClassB r
  | euc : Fin r → EdgeClassB r
  | ecv : Fin r → EdgeClassB r
  | ecb : Fin r → EdgeClassB r
  | eux : Fin r → EdgeClassB r
  | exa : Fin r → EdgeClassB r
  | eay : Fin r → EdgeClassB r
  | eyv : Fin r → EdgeClassB r
  | evg : Fin (r - 2) → EdgeClassB r
  | egu : Fin (r - 2) → EdgeClassB r
  deriving DecidableEq

private def edgeOfClassB {r : Nat} (hr : 4 ≤ r) : EdgeClassB r → VB r × VB r
  | .eL0 => (VB.L0, VB.u ⟨0, by omega⟩)
  | .ev0g0a => (VB.v ⟨0, by omega⟩, VB.g0a)
  | .eg0ag0b => (VB.g0a, VB.g0b)
  | .eg0bu1 => (VB.g0b, VB.u ⟨1, by omega⟩)
  | .euc i => (VB.u i, VB.c i)
  | .ecv i => (VB.c i, VB.v i)
  | .ecb i => (VB.c i, VB.b i)
  | .eux i => (VB.u i, VB.x i)
  | .exa i => (VB.x i, VB.a i)
  | .eay i => (VB.a i, VB.y i)
  | .eyv i => (VB.y i, VB.v i)
  | .evg k => (VB.v ⟨k.val + 1, by omega⟩, VB.g k)
  | .egu k => (VB.g k, VB.u ⟨k.val + 2, by omega⟩)

private theorem classify_dirAdjB {r : Nat} (hr : 4 ≤ r) {a b : VB r} (h : dirAdjB r a b) :
    ∃ ec : EdgeClassB r, SameEdge (a, b) (edgeOfClassB hr ec) := by
  match a, b with
  | VB.L0, VB.u i => simp [dirAdjB] at h; exact ⟨.eL0, Or.inl ⟨rfl, congrArg VB.u (Fin.ext h)⟩⟩
  | VB.v i, VB.g0a => simp [dirAdjB] at h; exact ⟨.ev0g0a, Or.inl ⟨congrArg VB.v (Fin.ext h), rfl⟩⟩
  | VB.g0a, VB.g0b => exact ⟨.eg0ag0b, Or.inl ⟨rfl, rfl⟩⟩
  | VB.g0b, VB.u i => simp [dirAdjB] at h; exact ⟨.eg0bu1, Or.inl ⟨rfl, congrArg VB.u (Fin.ext h)⟩⟩
  | VB.u i, VB.c j => simp [dirAdjB] at h; exact ⟨.euc i, Or.inl ⟨rfl, congrArg VB.c (Fin.ext h.symm)⟩⟩
  | VB.c i, VB.v j => simp [dirAdjB] at h; exact ⟨.ecv i, Or.inl ⟨rfl, congrArg VB.v (Fin.ext h.symm)⟩⟩
  | VB.c i, VB.b j => simp [dirAdjB] at h; exact ⟨.ecb i, Or.inl ⟨rfl, congrArg VB.b (Fin.ext h.symm)⟩⟩
  | VB.u i, VB.x j => simp [dirAdjB] at h; exact ⟨.eux i, Or.inl ⟨rfl, congrArg VB.x (Fin.ext h.symm)⟩⟩
  | VB.x i, VB.a j => simp [dirAdjB] at h; exact ⟨.exa i, Or.inl ⟨rfl, congrArg VB.a (Fin.ext h.symm)⟩⟩
  | VB.a i, VB.y j => simp [dirAdjB] at h; exact ⟨.eay i, Or.inl ⟨rfl, congrArg VB.y (Fin.ext h.symm)⟩⟩
  | VB.y i, VB.v j => simp [dirAdjB] at h; exact ⟨.eyv i, Or.inl ⟨rfl, congrArg VB.v (Fin.ext h.symm)⟩⟩
  | VB.v i, VB.g k => simp [dirAdjB] at h; exact ⟨.evg k, Or.inl ⟨congrArg VB.v (Fin.ext h), rfl⟩⟩
  | VB.g k, VB.u i => simp [dirAdjB] at h; exact ⟨.egu k, Or.inl ⟨rfl, congrArg VB.u (Fin.ext h)⟩⟩
  | VB.L0, VB.L0 | VB.L0, VB.g0a | VB.L0, VB.g0b | VB.L0, VB.g _
  | VB.L0, VB.c _ | VB.L0, VB.b _ | VB.L0, VB.x _ | VB.L0, VB.y _ | VB.L0, VB.a _ | VB.L0, VB.v _
  | VB.g0a, VB.L0 | VB.g0a, VB.g0a | VB.g0a, VB.g _ | VB.g0a, VB.u _ | VB.g0a, VB.c _
  | VB.g0a, VB.b _ | VB.g0a, VB.x _ | VB.g0a, VB.y _ | VB.g0a, VB.a _ | VB.g0a, VB.v _
  | VB.g0b, VB.L0 | VB.g0b, VB.g0a | VB.g0b, VB.g0b | VB.g0b, VB.g _ | VB.g0b, VB.c _
  | VB.g0b, VB.b _ | VB.g0b, VB.x _ | VB.g0b, VB.y _ | VB.g0b, VB.a _ | VB.g0b, VB.v _
  | VB.g _, VB.L0 | VB.g _, VB.g0a | VB.g _, VB.g0b | VB.g _, VB.g _ | VB.g _, VB.c _
  | VB.g _, VB.b _ | VB.g _, VB.x _ | VB.g _, VB.y _ | VB.g _, VB.a _ | VB.g _, VB.v _
  | VB.u _, VB.L0 | VB.u _, VB.g0a | VB.u _, VB.g0b | VB.u _, VB.g _ | VB.u _, VB.u _
  | VB.u _, VB.b _ | VB.u _, VB.y _ | VB.u _, VB.a _ | VB.u _, VB.v _
  | VB.c _, VB.L0 | VB.c _, VB.g0a | VB.c _, VB.g0b | VB.c _, VB.g _ | VB.c _, VB.u _
  | VB.c _, VB.c _ | VB.c _, VB.x _ | VB.c _, VB.y _ | VB.c _, VB.a _
  | VB.b _, VB.L0 | VB.b _, VB.g0a | VB.b _, VB.g0b | VB.b _, VB.g _ | VB.b _, VB.u _
  | VB.b _, VB.c _ | VB.b _, VB.b _ | VB.b _, VB.x _ | VB.b _, VB.y _ | VB.b _, VB.a _ | VB.b _, VB.v _
  | VB.x _, VB.L0 | VB.x _, VB.g0a | VB.x _, VB.g0b | VB.x _, VB.g _ | VB.x _, VB.u _
  | VB.x _, VB.c _ | VB.x _, VB.b _ | VB.x _, VB.x _ | VB.x _, VB.y _ | VB.x _, VB.v _
  | VB.y _, VB.L0 | VB.y _, VB.g0a | VB.y _, VB.g0b | VB.y _, VB.g _ | VB.y _, VB.u _
  | VB.y _, VB.c _ | VB.y _, VB.b _ | VB.y _, VB.x _ | VB.y _, VB.y _ | VB.y _, VB.a _
  | VB.a _, VB.L0 | VB.a _, VB.g0a | VB.a _, VB.g0b | VB.a _, VB.g _ | VB.a _, VB.u _
  | VB.a _, VB.c _ | VB.a _, VB.b _ | VB.a _, VB.x _ | VB.a _, VB.a _ | VB.a _, VB.v _
  | VB.v _, VB.L0 | VB.v _, VB.g0b | VB.v _, VB.u _ | VB.v _, VB.c _ | VB.v _, VB.b _
  | VB.v _, VB.x _ | VB.v _, VB.y _ | VB.v _, VB.a _ | VB.v _, VB.v _ =>
    simp [dirAdjB] at h

private def edgePairB (r : Nat) (hr : 4 ≤ r) (ec : EdgeClassB r) : Nat × Nat :=
  let e := edgeOfClassB hr ec
  (min (potU0B e.1) (potU0B e.2), min (potVRB r e.1) (potVRB r e.2))

private def decodeEdgePairB (r : Nat) (hr : 4 ≤ r) (a b : Nat) : Option (EdgeClassB r) :=
  let s := a + b
  if s = 4 * r - 2 then
    if a = 0 then some (.euc ⟨0, by omega⟩)
    else if a = 1 then some (.ecv ⟨0, by omega⟩)
    else if a = 2 then some .ev0g0a
    else if a = 3 then some .eg0ag0b
    else if a = 4 then some .eg0bu1
    else if a % 4 = 1 then
      if h : (a - 1) / 4 < r then some (.euc ⟨(a - 1) / 4, h⟩) else none
    else if a % 4 = 2 then
      if h : (a - 2) / 4 < r then some (.ecv ⟨(a - 2) / 4, h⟩) else none
    else if a % 4 = 3 then
      if h : (a - 7) / 4 < r - 2 then some (.evg ⟨(a - 7) / 4, h⟩) else none
    else
      if h : (a - 8) / 4 < r - 2 then some (.egu ⟨(a - 8) / 4, h⟩) else none
  else if s = 4 * r - 1 then
    if a = 0 then some (.eux ⟨0, by omega⟩)
    else if a = 1 then some (.ecb ⟨0, by omega⟩)
    else if a = 2 then some (.eyv ⟨0, by omega⟩)
    else if a % 4 = 1 then
      if h : (a - 1) / 4 < r then some (.eux ⟨(a - 1) / 4, h⟩) else none
    else if a % 4 = 2 then
      if h : (a - 2) / 4 < r then some (.ecb ⟨(a - 2) / 4, h⟩) else none
    else
      if h : (a - 3) / 4 < r then some (.eyv ⟨(a - 3) / 4, h⟩) else none
  else if s = 4 * r then
    if a = 1 then some (.exa ⟨0, by omega⟩)
    else if a = 2 then some (.eay ⟨0, by omega⟩)
    else if a % 4 = 2 then
      if h : (a - 2) / 4 < r then some (.exa ⟨(a - 2) / 4, h⟩) else none
    else
      if h : (a - 3) / 4 < r then some (.eay ⟨(a - 3) / 4, h⟩) else none
  else none

private theorem edgePairB_props (r : Nat) (hr : 4 ≤ r) (ec : EdgeClassB r) (hne : ec ≠ .eL0) :
    let (a, b) := edgePairB r hr ec
    min (potL0B (edgeOfClassB hr ec).1) (potL0B (edgeOfClassB hr ec).2) = a + 1 ∧
    (a + b = 4 * r - 2 ∨ a + b = 4 * r - 1 ∨ a + b = 4 * r) ∧
    (a + b = 4 * r → 7 ≤ a → a % 4 = 2 ∨ a % 4 = 3) ∧
    (a + b = 4 * r - 1 → 8 ≤ a → a % 4 ≠ 0) ∧
    1 ≤ a + b ∧
    decodeEdgePairB r hr a b = some ec := by
  cases ec with
  | eL0 => exact absurd rfl hne
  | ev0g0a =>
    have hb0 : baseB 0 = 1 := by simp [baseB]
    dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
    rw [hb0]
    have ha_eq : min (1 + 2 - 1) (4 - 1) = 2 := by omega
    have hb_eq : min (4 * r - (1 + 2)) (4 * r - 4) = 4 * r - 4 := by omega
    rw [ha_eq, hb_eq]
    refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
    dsimp only [decodeEdgePairB]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | eg0ag0b =>
    dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, decodeEdgePairB]
    have ha_eq : min (4 - 1) (5 - 1) = 3 := by omega
    have hb_eq : min (4 * r - 4) (4 * r - 5) = 4 * r - 5 := by omega
    rw [ha_eq, hb_eq]
    refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | eg0bu1 =>
    have hb1 : baseB 1 = 6 := by simp [baseB]
    dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
    rw [hb1]
    have ha_eq : min (5 - 1) (6 - 1) = 4 := by omega
    have hb_eq : min (4 * r - 5) (4 * r - 6) = 4 * r - 6 := by omega
    rw [ha_eq, hb_eq]
    refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
    dsimp only [decodeEdgePairB]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
  | euc i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 - 1) (1 + 1 - 1) = 0 := by omega
      have hb_eq : min (4 * r - 1) (4 * r - (1 + 1)) = 4 * r - 2 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.euc x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 - 1) (4 * i.val + 2 + 1 - 1) = 4 * i.val + 1 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2)) (4 * r - (4 * i.val + 2 + 1)) = 4 * r - (4 * i.val + 3) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.euc x)) (Fin.ext (by (try dsimp); all_goals omega))
  | ecv i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 + 1 - 1) (1 + 2 - 1) = 1 := by omega
      have hb_eq : min (4 * r - (1 + 1)) (4 * r - (1 + 2)) = 4 * r - 3 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.ecv x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 + 1 - 1) (4 * i.val + 2 + 2 - 1) = 4 * i.val + 2 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2 + 1)) (4 * r - (4 * i.val + 2 + 2)) = 4 * r - (4 * i.val + 4) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
          dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.ecv x)) (Fin.ext (by (try dsimp); all_goals omega))
  | ecb i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 + 1 - 1) (1 + 2 - 1) = 1 := by omega
      have hb_eq : min (4 * r - (1 + 1)) (4 * r - 1) = 4 * r - 2 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.ecb x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 + 1 - 1) (4 * i.val + 2 + 2 - 1) = 4 * i.val + 2 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2 + 1)) (4 * r - (4 * i.val + 2)) = 4 * r - (4 * i.val + 3) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.ecb x)) (Fin.ext (by (try dsimp); all_goals omega))
  | eux i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 - 1) (1 + 1 - 1) = 0 := by omega
      have hb_eq : min (4 * r - 1) (4 * r - 1 + 1) = 4 * r - 1 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eux x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 - 1) (4 * i.val + 2 + 1 - 1) = 4 * i.val + 1 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2)) (4 * r - (4 * i.val + 2) + 1) = 4 * r - (4 * i.val + 2) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eux x)) (Fin.ext (by (try dsimp); all_goals omega))
  | exa i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 + 1 - 1) (1 + 2 - 1) = 1 := by omega
      have hb_eq : min (4 * r - 1 + 1) (4 * r - 1) = 4 * r - 1 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inr (by omega)), fun _ _ => by omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.exa x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 + 1 - 1) (4 * i.val + 2 + 2 - 1) = 4 * i.val + 2 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2) + 1) (4 * r - (4 * i.val + 2)) = 4 * r - (4 * i.val + 2) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inr (by omega)), fun _ _ => by omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.exa x)) (Fin.ext (by (try dsimp); all_goals omega))
  | eay i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 + 2 - 1) (1 + 3 - 1) = 2 := by omega
      have hb_eq : min (4 * r - 1) (4 * r - (1 + 1)) = 4 * r - 2 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inr (by omega)), fun _ h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eay x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 + 2 - 1) (4 * i.val + 2 + 3 - 1) = 4 * i.val + 3 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2)) (4 * r - (4 * i.val + 2 + 1)) = 4 * r - (4 * i.val + 3) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inr (by omega)), fun _ _ => Or.inr (by omega), fun h => by exfalso; omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eay x)) (Fin.ext (by (try dsimp); all_goals omega))
  | eyv i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB]
      rw [hbase]
      have ha_eq : min (1 + 3 - 1) (1 + 2 - 1) = 2 := by omega
      have hb_eq : min (4 * r - (1 + 1)) (4 * r - (1 + 2)) = 4 * r - 3 := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eyv x)) (Fin.ext hi0.symm)
    · dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
      simp only [hi0, ↓reduceIte]
      have ha_eq : min (4 * i.val + 2 + 3 - 1) (4 * i.val + 2 + 2 - 1) = 4 * i.val + 3 := by omega
      have hb_eq : min (4 * r - (4 * i.val + 2 + 1)) (4 * r - (4 * i.val + 2 + 2)) = 4 * r - (4 * i.val + 4) := by omega
      rw [ha_eq, hb_eq]
      refine ⟨by omega, Or.inr (Or.inl (by omega)), fun h => by exfalso; omega, fun _ _ => by omega, by omega, ?_⟩
      dsimp only [decodeEdgePairB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (EdgeClassB.eyv x)) (Fin.ext (by (try dsimp); all_goals omega))
  | evg k =>
    have hk := k.isLt
    dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
    have hk0 : k.val + 1 ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have ha_eq : min (4 * (k.val + 1) + 2 + 2 - 1) (4 * k.val + 9 - 1) = 4 * k.val + 7 := by omega
    have hb_eq : min (4 * r - (4 * (k.val + 1) + 2 + 2)) (4 * r - (4 * k.val + 9)) = 4 * r - (4 * k.val + 9) := by omega
    rw [ha_eq, hb_eq]
    refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
    dsimp only [decodeEdgePairB]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_l (by omega), dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassB.evg x)) (Fin.ext (by (try dsimp); all_goals omega))
  | egu k =>
    have hk := k.isLt
    dsimp only [edgePairB, edgeOfClassB, potL0B, potU0B, potVRB, baseB]
    have hk0 : k.val + 2 ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have ha_eq : min (4 * k.val + 9 - 1) (4 * (k.val + 2) + 2 - 1) = 4 * k.val + 8 := by omega
    have hb_eq : min (4 * r - (4 * k.val + 9)) (4 * r - (4 * (k.val + 2) + 2)) = 4 * r - (4 * k.val + 10) := by omega
    rw [ha_eq, hb_eq]
    refine ⟨by omega, Or.inl (by omega), fun h => by exfalso; omega, fun h => by exfalso; omega, by omega, ?_⟩
    dsimp only [decodeEdgePairB]
    rw [ite_eq_l (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), dite_eq_l (by omega)]
    exact congrArg (fun x => some (EdgeClassB.egu x)) (Fin.ext (by (try dsimp); all_goals omega))

private theorem multiset_eL0_ne_consec (r a b : Nat) (hr : 4 ≤ r) (hab : 1 ≤ a + b) :
    ¬ MultisetEq [0, 0, 4 * r - 1] [a, a + 1, b] := by
  intro hm
  have hc := countPred_eq_of_multisetEq (fun d => d == 0) hm
  have h4 : (4 * r - 1 == 0) = false := by
    cases h : (4 * r - 1 == 0)
    · rfl
    · exfalso; have := Nat.eq_of_beq_eq_true h; omega
  have ha1 : (a + 1 == 0) = false := by
    cases h : (a + 1 == 0)
    · rfl
    · exfalso; have := Nat.eq_of_beq_eq_true h; omega
  dsimp only [countPred] at hc
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · omega
  · have h1 : (a == 0) = true := by subst ha0; rfl
    have h2 : (b == 0) = false := by
      cases h : (b == 0); rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp [h4, ha1, h1, h2] at hc
  · have h1 : (a == 0) = false := by
      cases h : (a == 0); rfl; exact absurd (Nat.eq_of_beq_eq_true h) ha0
    have h2 : (b == 0) = true := by subst hb0; rfl
    simp [h4, ha1, h1, h2] at hc
  · have h1 : (a == 0) = false := by
      cases h : (a == 0); rfl; exact absurd (Nat.eq_of_beq_eq_true h) ha0
    have h2 : (b == 0) = false := by
      cases h : (b == 0); rfl; exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp [h4, ha1, h1, h2] at hc

private theorem consec_pair_contra {r a b a' b' : Nat} (hr : 4 ≤ r)
    (hs2 : a' + b' = 4 * r - 2 ∨ a' + b' = 4 * r - 1 ∨ a' + b' = 4 * r)
    (hm1 : a + b = 4 * r → 7 ≤ a → a % 4 = 2 ∨ a % 4 = 3)
    (hm2 : a' + b' = 4 * r - 1 → 8 ≤ a' → a' % 4 ≠ 0)
    (ha : a' = a + 1) (hb : b = a + 2) (hb' : b' = a) : False := by
  have heven1 : a + b = 2 * a + 2 := by omega
  have hodd2 : a' + b' = 2 * a + 1 := by omega
  have hs2_eq : a' + b' = 4 * r - 1 := by omega
  have hs1_eq : a + b = 4 * r := by omega
  have h7 : 7 ≤ a := by omega
  have h8 : 8 ≤ a' := by omega
  have hmod1 := hm1 hs1_eq h7
  have hmod2 := hm2 hs2_eq h8
  omega

theorem hasEdgeMultisetDim_B (r : Nat) (hr : 4 ≤ r) :
    HasEdgeMultisetDim (graphB r) (connectedB r hr) 3 := by
  refine ⟨⟨[VB.u ⟨0, by omega⟩, VB.L0, VB.v ⟨r - 1, by omega⟩], rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 h2 hmeq
    have hcls1 : ∃ ec₁ : EdgeClassB r, SameEdge (u₁, v₁) (edgeOfClassB hr ec₁) := by
      rcases h1 with h1 | h1
      · exact classify_dirAdjB hr h1
      · rcases classify_dirAdjB hr h1 with ⟨ec₁, hs⟩
        exact ⟨ec₁, sameEdge_trans (sameEdge_swap u₁ v₁) hs⟩
    have hcls2 : ∃ ec₂ : EdgeClassB r, SameEdge (u₂, v₂) (edgeOfClassB hr ec₂) := by
      rcases h2 with h2 | h2
      · exact classify_dirAdjB hr h2
      · rcases classify_dirAdjB hr h2 with ⟨ec₂, hs⟩
        exact ⟨ec₂, sameEdge_trans (sameEdge_swap u₂ v₂) hs⟩
    rcases hcls1 with ⟨ec₁, hs₁⟩
    rcases hcls2 with ⟨ec₂, hs₂⟩
    let SE : List (VB r) := [VB.u ⟨0, by omega⟩, VB.L0, VB.v ⟨r - 1, by omega⟩]
    have ed_val : ∀ ec : EdgeClassB r,
        SE.map (edgeDist (graphB r) (connectedB r hr) (edgeOfClassB hr ec)) =
          [min (potU0B (edgeOfClassB hr ec).1) (potU0B (edgeOfClassB hr ec).2),
           min (potL0B (edgeOfClassB hr ec).1) (potL0B (edgeOfClassB hr ec).2),
           min (potVRB r (edgeOfClassB hr ec).1) (potVRB r (edgeOfClassB hr ec).2)] := by
      intro ec
      simp only [SE, List.map_cons, List.map_nil, edgeDist, distB_L0 r hr, distB_u0 r hr, distB_vR r hr]
    have hmeq' : MultisetEq
        (SE.map (edgeDist (graphB r) (connectedB r hr) (edgeOfClassB hr ec₁)))
        (SE.map (edgeDist (graphB r) (connectedB r hr) (edgeOfClassB hr ec₂))) := by
      have he1 : SE.map (edgeDist (graphB r) (connectedB r hr) (u₁, v₁)) =
          SE.map (edgeDist (graphB r) (connectedB r hr) (edgeOfClassB hr ec₁)) :=
        list_map_eq_on (fun s _ => edgeDist_eq_of_sameEdge _ _ hs₁ s)
      have he2 : SE.map (edgeDist (graphB r) (connectedB r hr) (u₂, v₂)) =
          SE.map (edgeDist (graphB r) (connectedB r hr) (edgeOfClassB hr ec₂)) :=
        list_map_eq_on (fun s _ => edgeDist_eq_of_sameEdge _ _ hs₂ s)
      rw [← he1, ← he2]; exact hmeq
    rw [ed_val ec₁, ed_val ec₂] at hmeq'
    have hec : ec₁ = ec₂ := by
      by_cases he1_0 : ec₁ = .eL0
      · by_cases he2_0 : ec₂ = .eL0
        · rw [he1_0, he2_0]
        · exfalso
          subst he1_0
          have h2p := edgePairB_props r hr ec₂ he2_0
          dsimp only [edgePairB] at h2p
          rcases h2p with ⟨hL, _, _, _, hb, _⟩
          rw [hL] at hmeq'
          have h0L : [min (potU0B (edgeOfClassB hr EdgeClassB.eL0).1) (potU0B (edgeOfClassB hr EdgeClassB.eL0).2),
                      min (potL0B (edgeOfClassB hr EdgeClassB.eL0).1) (potL0B (edgeOfClassB hr EdgeClassB.eL0).2),
                      min (potVRB r (edgeOfClassB hr EdgeClassB.eL0).1) (potVRB r (edgeOfClassB hr EdgeClassB.eL0).2)] =
                      [0, 0, 4 * r - 1] := by
            simp [edgeOfClassB, potU0B, potL0B, potVRB, baseB]
          rw [h0L] at hmeq'
          exact multiset_eL0_ne_consec r _ _ hr hb hmeq'
      · by_cases he2_0 : ec₂ = .eL0
        · exfalso
          subst he2_0
          have h1p := edgePairB_props r hr ec₁ he1_0
          dsimp only [edgePairB] at h1p
          rcases h1p with ⟨hL, _, _, _, hb, _⟩
          rw [hL] at hmeq'
          have h0L : [min (potU0B (edgeOfClassB hr EdgeClassB.eL0).1) (potU0B (edgeOfClassB hr EdgeClassB.eL0).2),
                      min (potL0B (edgeOfClassB hr EdgeClassB.eL0).1) (potL0B (edgeOfClassB hr EdgeClassB.eL0).2),
                      min (potVRB r (edgeOfClassB hr EdgeClassB.eL0).1) (potVRB r (edgeOfClassB hr EdgeClassB.eL0).2)] =
                      [0, 0, 4 * r - 1] := by
            simp [edgeOfClassB, potU0B, potL0B, potVRB, baseB]
          rw [h0L] at hmeq'
          exact multiset_eL0_ne_consec r _ _ hr hb (multisetEq_symm hmeq')
        · have h1p := edgePairB_props r hr ec₁ he1_0
          have h2p := edgePairB_props r hr ec₂ he2_0
          dsimp only [edgePairB] at h1p h2p
          rcases h1p with ⟨hL1, hs1_sum, hm1_4r, hm1_4rm1, _, hdec1⟩
          rcases h2p with ⟨hL2, hs2_sum, hm2_4r, hm2_4rm1, _, hdec2⟩
          rw [hL1, hL2] at hmeq'
          rcases multiset3_consec_eq hmeq' with ⟨ha, hb⟩ | ⟨ha, hb, hb'⟩ | ⟨ha, hb, hb'⟩
          · have hopt : some ec₁ = some ec₂ := by rw [← hdec1, ← hdec2, ha, hb]
            injection hopt
          · exact False.elim (consec_pair_contra hr hs2_sum hm1_4r hm2_4rm1 ha hb hb')
          · exact False.elim (consec_pair_contra hr hs1_sum hm2_4r hm1_4rm1 ha hb hb')
    subst hec
    exact sameEdge_trans hs₁ (sameEdge_symm hs₂)
  · intro S hres
    exact medim_ge_three (graphB r) (connectedB r hr) (VB.c ⟨0, by omega⟩)
      (VB.u ⟨0, by omega⟩) (VB.v ⟨0, by omega⟩) (VB.b ⟨0, by omega⟩)
      (by intro h; injection h) (by intro h; injection h) (by intro h; injection h)
      (Or.inr (by simp [dirAdjB])) (Or.inl (by simp [dirAdjB])) (Or.inl (by simp [dirAdjB])) hres

/-! ### Vertex Multiset Dimension Lower Bound of B_r: dim_m(B_r) ≥ r -/

private theorem adjB_cut_c (b : VB r) (i : Fin r) (h : (graphB r).adj b (VB.c i)) :
    b = VB.u i ∨ b = VB.v i ∨ b = VB.b i := by
  rcases h with h | h <;> cases b <;> simp [dirAdjB] at h
  · left; exact congrArg VB.u (Fin.ext h)
  · right; right; exact congrArg VB.b (Fin.ext h.symm)
  · right; left; exact congrArg VB.v (Fin.ext h.symm)

private theorem adjB_cut_b (b : VB r) (i : Fin r) (h : (graphB r).adj b (VB.b i)) :
    b = VB.c i := by
  rcases h with h | h <;> cases b <;> simp [dirAdjB] at h
  exact congrArg VB.c (Fin.ext h)

private theorem adjB_cut_x (b : VB r) (i : Fin r) (h : (graphB r).adj b (VB.x i)) :
    b = VB.u i ∨ b = VB.a i := by
  rcases h with h | h <;> cases b <;> simp [dirAdjB] at h
  · left; exact congrArg VB.u (Fin.ext h)
  · right; exact congrArg VB.a (Fin.ext h.symm)

private theorem adjB_cut_y (b : VB r) (i : Fin r) (h : (graphB r).adj b (VB.y i)) :
    b = VB.a i ∨ b = VB.v i := by
  rcases h with h | h <;> cases b <;> simp [dirAdjB] at h
  · left; exact congrArg VB.a (Fin.ext h)
  · right; exact congrArg VB.v (Fin.ext h.symm)

private theorem adjB_cut_a (b : VB r) (i : Fin r) (h : (graphB r).adj b (VB.a i)) :
    b = VB.x i ∨ b = VB.y i := by
  rcases h with h | h <;> cases b <;> simp [dirAdjB] at h
  · left; exact congrArg VB.x (Fin.ext h)
  · right; exact congrArg VB.y (Fin.ext h.symm)

theorem mdimB_ge (r : Nat) (hr : 4 ≤ r) {S : List (VB r)}
    (hres : IsMultisetResolving (graphB r) (connectedB r hr) S) : r ≤ S.length := by
  let P : Fin r → VB r → Prop := fun i z =>
    z = VB.c i ∨ z = VB.b i ∨ z = VB.x i ∨ z = VB.y i ∨ z = VB.a i
  have hdisj : ∀ i j z, P i z → P j z → i = j := by
    intro i j z hi hj
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with h | h | h | h | h <;> cases h <;> rfl
  have hhits : ∀ i : Fin r, ∃ s ∈ S, P i s := by
    intro i
    apply Classical.byContradiction
    intro hno
    let R : VB r → Prop := P i
    have hcut : ∀ b t', ¬ R b → R t' → (graphB r).adj b t' → b = VB.u i ∨ b = VB.v i := by
      intro b t' hnb ht' hadj
      rcases ht' with rfl | rfl | rfl | rfl | rfl
      · rcases adjB_cut_c b i hadj with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd (Or.inr (Or.inl rfl)) hnb
      · exact absurd (Or.inl (adjB_cut_b b i hadj)) hnb
      · rcases adjB_cut_x b i hadj with rfl | rfl
        · left; rfl
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnb
      · rcases adjB_cut_y b i hadj with rfl | rfl
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnb
        · right; rfl
      · rcases adjB_cut_a b i hadj with rfl | rfl
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnb
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnb
    have d_au : dist (graphB r) (connectedB r hr) (VB.u i) (VB.a i) ≤ 2 :=
      dist_le_of_walk (Walk.cons (u := VB.u i) (v := VB.x i) (w := VB.a i) (Or.inl (by simp [dirAdjB]))
        (Walk.cons (Or.inl (by simp [dirAdjB])) Walk.nil))
    have d_av : dist (graphB r) (connectedB r hr) (VB.v i) (VB.a i) ≤ 2 :=
      dist_le_of_walk (Walk.cons (u := VB.v i) (v := VB.y i) (w := VB.a i) (Or.inr (by simp [dirAdjB]))
        (Walk.cons (Or.inr (by simp [dirAdjB])) Walk.nil))
    have d_bu : dist (graphB r) (connectedB r hr) (VB.u i) (VB.b i) ≤ 2 :=
      dist_le_of_walk (Walk.cons (u := VB.u i) (v := VB.c i) (w := VB.b i) (Or.inl (by simp [dirAdjB]))
        (Walk.cons (Or.inl (by simp [dirAdjB])) Walk.nil))
    have d_bv : dist (graphB r) (connectedB r hr) (VB.v i) (VB.b i) ≤ 2 :=
      dist_le_of_walk (Walk.cons (u := VB.v i) (v := VB.c i) (w := VB.b i) (Or.inr (by simp [dirAdjB]))
        (Walk.cons (Or.inl (by simp [dirAdjB])) Walk.nil))
    have hge_a : ∀ s, ¬ R s →
        min (dist (graphB r) (connectedB r hr) s (VB.u i))
            (dist (graphB r) (connectedB r hr) s (VB.v i)) + 2 ≤
        dist (graphB r) (connectedB r hr) s (VB.a i) := by
      intro s hs
      have hpos : dist (graphB r) (connectedB r hr) s (VB.a i) ≠ 0 := by
        intro h0
        have heq := (dist_eq_zero_iff (graphB r) (connectedB r hr) s (VB.a i)).mp h0
        subst heq
        exact hs (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      cases hd : dist (graphB r) (connectedB r hr) s (VB.a i) with
      | zero => exact absurd hd hpos
      | succ m =>
        have hw := dist_walk (graphB r) (connectedB r hr) s (VB.a i)
        rw [hd] at hw
        rcases walk_last_step hw with ⟨n, hsn, hadj⟩
        have hlen : dist (graphB r) (connectedB r hr) s n ≤ m := dist_le_of_walk hsn
        have hRn : R n := by
          rcases adjB_cut_a n i hadj with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        have hbd := dist_ge_min_boundary (connectedB r hr) R (VB.u i) (VB.v i) hcut hs hRn
        omega
    have hge_b : ∀ s, ¬ R s →
        min (dist (graphB r) (connectedB r hr) s (VB.u i))
            (dist (graphB r) (connectedB r hr) s (VB.v i)) + 2 ≤
        dist (graphB r) (connectedB r hr) s (VB.b i) := by
      intro s hs
      have hpos : dist (graphB r) (connectedB r hr) s (VB.b i) ≠ 0 := by
        intro h0
        have heq := (dist_eq_zero_iff (graphB r) (connectedB r hr) s (VB.b i)).mp h0
        subst heq
        exact hs (Or.inr (Or.inl rfl))
      cases hd : dist (graphB r) (connectedB r hr) s (VB.b i) with
      | zero => exact absurd hd hpos
      | succ m =>
        have hw := dist_walk (graphB r) (connectedB r hr) s (VB.b i)
        rw [hd] at hw
        rcases walk_last_step hw with ⟨n, hsn, hadj⟩
        have hlen : dist (graphB r) (connectedB r hr) s n ≤ m := dist_le_of_walk hsn
        have hRn : R n := by
          have := adjB_cut_b n i hadj
          subst this
          exact Or.inl rfl
        have hbd := dist_ge_min_boundary (connectedB r hr) R (VB.u i) (VB.v i) hcut hs hRn
        omega
    have heq_on_S : ∀ s ∈ S, dist (graphB r) (connectedB r hr) (VB.a i) s =
        dist (graphB r) (connectedB r hr) (VB.b i) s := by
      intro s hs
      have hns : ¬ R s := fun hr_s => hno ⟨s, hs, hr_s⟩
      have ha1 := hge_a s hns
      have hb1 := hge_b s hns
      have tau := dist_triangle (graphB r) (connectedB r hr) s (VB.u i) (VB.a i)
      have tav := dist_triangle (graphB r) (connectedB r hr) s (VB.v i) (VB.a i)
      have tbu := dist_triangle (graphB r) (connectedB r hr) s (VB.u i) (VB.b i)
      have tbv := dist_triangle (graphB r) (connectedB r hr) s (VB.v i) (VB.b i)
      rw [dist_symm (graphB r) (connectedB r hr) (VB.a i) s,
          dist_symm (graphB r) (connectedB r hr) (VB.b i) s]
      omega
    have hmeq : MultisetEq (S.map (dist (graphB r) (connectedB r hr) (VB.a i)))
                           (S.map (dist (graphB r) (connectedB r hr) (VB.b i))) := by
      rw [list_map_eq_on heq_on_S]
      exact multisetEq_refl _
    have heq := hres.2.2 (VB.a i) (VB.b i) hmeq
    cases heq
  exact nodup_length_ge_of_disjoint_hits vbIdx vbIdx_inj P hdisj hres.2.1 hhits

/-! ### Vertex Multiset Dimension Upper Bound of B_r: dim_m(B_r) ≤ r -/

private def dSpineToA (r : Nat) (j : Fin r) (s : Nat) : Nat :=
  let b := baseB j.val
  if s ≤ b then (b - s) + 2
  else if s = b + 1 then 3
  else (s - (b + 2)) + 2

private theorem dSpineToA_ge_two (r : Nat) (j : Fin r) (s : Nat) : 2 ≤ dSpineToA r j s := by
  unfold dSpineToA
  dsimp only
  split <;> (try split) <;> omega

private theorem dSpineToA_step (r : Nat) (j : Fin r) (s : Nat) :
    dSpineToA r j (s + 1) ≤ dSpineToA r j s + 1 ∧
    dSpineToA r j s ≤ dSpineToA r j (s + 1) + 1 := by
  unfold dSpineToA
  dsimp only
  generalize baseB j.val = b
  by_cases h0 : s < b
  · have a1 : s + 1 ≤ b := by omega
    have a2 : s ≤ b := by omega
    simp only [a1, a2, ↓reduceIte]; omega
  · by_cases h1 : s = b
    · have a1 : ¬ (s + 1 ≤ b) := by omega
      have a2 : s + 1 = b + 1 := by omega
      have a3 : s ≤ b := by omega
      rw [ite_eq_r a1, ite_eq_l a2, ite_eq_l a3]; omega
    · by_cases h2 : s = b + 1
      · have a1 : ¬ (s + 1 ≤ b) := by omega
        have a2 : s + 1 ≠ b + 1 := by omega
        have a3 : ¬ (s ≤ b) := by omega
        rw [ite_eq_r a1, ite_eq_r a2, ite_eq_r a3, ite_eq_l h2]; omega
      · have a1 : ¬ (s + 1 ≤ b) := by omega
        have a2 : s + 1 ≠ b + 1 := by omega
        have a3 : ¬ (s ≤ b) := by omega
        have a4 : s ≠ b + 1 := by omega
        simp only [a1, a2, a3, a4, ↓reduceIte]; omega

private theorem dSpineToA_cell (r : Nat) (j : Fin r) (i : Nat) :
    dSpineToA r j (baseB i + 1) ≤ dSpineToA r j (baseB i) + 1 ∧
    dSpineToA r j (baseB i) ≤ dSpineToA r j (baseB i + 1) + 1 ∧
    dSpineToA r j (baseB i + 2) ≤ dSpineToA r j (baseB i + 1) + 1 ∧
    dSpineToA r j (baseB i + 1) ≤ dSpineToA r j (baseB i + 2) + 1 ∧
    dSpineToA r j (baseB i + 2) ≤ dSpineToA r j (baseB i) + 2 ∧
    dSpineToA r j (baseB i) ≤ dSpineToA r j (baseB i + 2) + 2 := by
  have s1 := dSpineToA_step r j (baseB i)
  have s2 := dSpineToA_step r j (baseB i + 1)
  rw [show baseB i + 1 + 1 = baseB i + 2 by omega] at s2
  omega

private theorem dSpineToA_cell_neq (r : Nat) (j : Fin r) (i : Nat) (hij : i ≠ j.val) :
    2 ≤ min (1 + dSpineToA r j (baseB i)) (3 + dSpineToA r j (baseB i + 2)) ∧
    2 ≤ min (3 + dSpineToA r j (baseB i)) (1 + dSpineToA r j (baseB i + 2)) ∧
    min (1 + dSpineToA r j (baseB i)) (3 + dSpineToA r j (baseB i + 2)) ≤ dSpineToA r j (baseB i) + 1 ∧
    dSpineToA r j (baseB i) ≤ min (1 + dSpineToA r j (baseB i)) (3 + dSpineToA r j (baseB i + 2)) + 1 ∧
    min (3 + dSpineToA r j (baseB i)) (1 + dSpineToA r j (baseB i + 2)) ≤ dSpineToA r j (baseB i + 2) + 1 ∧
    dSpineToA r j (baseB i + 2) ≤ min (3 + dSpineToA r j (baseB i)) (1 + dSpineToA r j (baseB i + 2)) + 1 ∧
    min (2 + dSpineToA r j (baseB i)) (2 + dSpineToA r j (baseB i + 2)) ≤
      min (1 + dSpineToA r j (baseB i)) (3 + dSpineToA r j (baseB i + 2)) + 1 ∧
    min (1 + dSpineToA r j (baseB i)) (3 + dSpineToA r j (baseB i + 2)) ≤
      min (2 + dSpineToA r j (baseB i)) (2 + dSpineToA r j (baseB i + 2)) + 1 ∧
    min (2 + dSpineToA r j (baseB i)) (2 + dSpineToA r j (baseB i + 2)) ≤
      min (3 + dSpineToA r j (baseB i)) (1 + dSpineToA r j (baseB i + 2)) + 1 ∧
    min (3 + dSpineToA r j (baseB i)) (1 + dSpineToA r j (baseB i + 2)) ≤
      min (2 + dSpineToA r j (baseB i)) (2 + dSpineToA r j (baseB i + 2)) + 1 := by
  by_cases hlt : i < j.val
  · have hstep : baseB i + 2 ≤ baseB j.val := by
      simp only [baseB]
      split <;> split <;> omega
    have h1 : baseB i ≤ baseB j.val := by omega
    have h2 : baseB i + 2 ≤ baseB j.val := by omega
    simp [dSpineToA, h1, h2]
    omega
  · have hgt : j.val < i := by omega
    have hstep : baseB j.val + 2 ≤ baseB i := by
      simp only [baseB]
      split <;> split <;> omega
    have h1 : ¬ (baseB i ≤ baseB j.val) := by omega
    have h2 : baseB i ≠ baseB j.val + 1 := by omega
    have h3 : ¬ (baseB i + 2 ≤ baseB j.val) := by omega
    have h4 : baseB i + 2 ≠ baseB j.val + 1 := by omega
    simp [dSpineToA, h1, h2, h3, h4]
    omega

private theorem dSpineToA_of_le (r : Nat) (j : Fin r) (s : Nat) (h : s ≤ baseB j.val) :
    dSpineToA r j s = (baseB j.val - s) + 2 := by
  simp [dSpineToA, h]

private theorem dSpineToA_of_ge (r : Nat) (j : Fin r) (s : Nat) (h : baseB j.val + 2 ≤ s) :
    dSpineToA r j s = (s - (baseB j.val + 2)) + 2 := by
  have h1 : ¬ (s ≤ baseB j.val) := by omega
  have h2 : s ≠ baseB j.val + 1 := by omega
  simp [dSpineToA, h1, h2]

private theorem dSpineToA_diff_le (r : Nat) (j : Fin r) (s1 s2 : Nat)
    (h1 : s1 ≤ s2) (h2 : s2 ≤ baseB j.val) :
    dSpineToA r j s2 + (s2 - s1) = dSpineToA r j s1 := by
  rw [dSpineToA_of_le r j s1 (by omega), dSpineToA_of_le r j s2 h2]
  omega

private theorem dSpineToA_diff_ge (r : Nat) (j : Fin r) (s1 s2 : Nat)
    (h1 : baseB j.val + 2 ≤ s1) (h2 : s1 ≤ s2) :
    dSpineToA r j s1 + (s2 - s1) = dSpineToA r j s2 := by
  rw [dSpineToA_of_ge r j s1 h1, dSpineToA_of_ge r j s2 (by omega)]
  omega

private def potAB (r : Nat) (j : Fin r) : VB r → Nat
  | VB.L0 => dSpineToA r j 0
  | VB.g0a => dSpineToA r j 4
  | VB.g0b => dSpineToA r j 5
  | VB.g k => dSpineToA r j (4 * k.val + 9)
  | VB.u i => dSpineToA r j (baseB i.val)
  | VB.c i => dSpineToA r j (baseB i.val + 1)
  | VB.b i => dSpineToA r j (baseB i.val + 1) + 1
  | VB.v i => dSpineToA r j (baseB i.val + 2)
  | VB.x i =>
    if i.val = j.val then 1
    else min (1 + dSpineToA r j (baseB i.val)) (3 + dSpineToA r j (baseB i.val + 2))
  | VB.y i =>
    if i.val = j.val then 1
    else min (3 + dSpineToA r j (baseB i.val)) (1 + dSpineToA r j (baseB i.val + 2))
  | VB.a i =>
    if i.val = j.val then 0
    else min (2 + dSpineToA r j (baseB i.val)) (2 + dSpineToA r j (baseB i.val + 2))

private theorem potAB_lip_dir (r : Nat) (j : Fin r) (a b : VB r) (hab : dirAdjB r a b) :
    potAB r j b ≤ potAB r j a + 1 ∧ potAB r j a ≤ potAB r j b + 1 := by
  match a, b with
  | VB.L0, VB.u i =>
    simp [dirAdjB] at hab
    have hs := dSpineToA_step r j 0
    have hb : baseB i.val = 1 := by simp [baseB, hab]
    simp only [potAB]; rw [hb]; omega
  | VB.u i, VB.c k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    have hc := dSpineToA_cell r j i.val
    simp only [potAB]; omega
  | VB.c i, VB.v k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    have hc := dSpineToA_cell r j i.val
    simp only [potAB]; omega
  | VB.c i, VB.b k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    simp only [potAB]; omega
  | VB.u i, VB.x k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    simp only [potAB]
    by_cases hij : i.val = j.val
    · have hu : dSpineToA r j (baseB i.val) = 2 := by
        rw [hij]; unfold dSpineToA; dsimp only; simp
      rw [hu]; simp [hij]
    · have hcn := dSpineToA_cell_neq r j i.val hij
      simp only [hij, ↓reduceIte]; omega
  | VB.x i, VB.a k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    simp only [potAB]
    by_cases hij : i.val = j.val
    · simp only [hij, ↓reduceIte]; omega
    · have hcn := dSpineToA_cell_neq r j i.val hij
      simp only [hij, ↓reduceIte]; omega
  | VB.a i, VB.y k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    simp only [potAB]
    by_cases hij : i.val = j.val
    · simp only [hij, ↓reduceIte]; omega
    · have hcn := dSpineToA_cell_neq r j i.val hij
      simp only [hij, ↓reduceIte]; omega
  | VB.y i, VB.v k =>
    simp [dirAdjB] at hab
    rw [show k = i from Fin.ext hab.symm]
    simp only [potAB]
    by_cases hij : i.val = j.val
    · have hv : dSpineToA r j (baseB i.val + 2) = 2 := by
        rw [hij]; unfold dSpineToA; dsimp only
        have h1 : ¬ (baseB j.val + 2 ≤ baseB j.val) := by omega
        simp [h1]
      rw [hv]; simp [hij]
    · have hcn := dSpineToA_cell_neq r j i.val hij
      simp only [hij, ↓reduceIte]; omega
  | VB.v i, VB.g0a =>
    simp [dirAdjB] at hab
    have hs := dSpineToA_step r j 3
    have hb : baseB i.val + 2 = 3 := by simp [baseB, hab]
    simp only [potAB]; rw [hb]; omega
  | VB.g0a, VB.g0b =>
    have hs := dSpineToA_step r j 4
    simp only [potAB]; omega
  | VB.g0b, VB.u i =>
    simp [dirAdjB] at hab
    have hs := dSpineToA_step r j 5
    have hb : baseB i.val = 6 := by simp [baseB, hab]
    simp only [potAB]; rw [hb]; omega
  | VB.v i, VB.g k =>
    simp [dirAdjB] at hab
    have hs := dSpineToA_step r j (4 * k.val + 8)
    have hb : baseB i.val + 2 = 4 * k.val + 8 := by simp only [baseB]; split <;> omega
    simp only [potAB]; rw [hb, show 4 * k.val + 9 = 4 * k.val + 8 + 1 by omega]; omega
  | VB.g k, VB.u i =>
    simp [dirAdjB] at hab
    have hs := dSpineToA_step r j (4 * k.val + 9)
    have hb : baseB i.val = 4 * k.val + 10 := by simp only [baseB]; split <;> omega
    simp only [potAB]; rw [hb, show 4 * k.val + 10 = 4 * k.val + 9 + 1 by omega]; omega
  | VB.L0, VB.L0 | VB.L0, VB.g0a | VB.L0, VB.g0b | VB.L0, VB.g _
  | VB.L0, VB.c _ | VB.L0, VB.b _ | VB.L0, VB.x _ | VB.L0, VB.y _ | VB.L0, VB.a _ | VB.L0, VB.v _
  | VB.g0a, VB.L0 | VB.g0a, VB.g0a | VB.g0a, VB.g _ | VB.g0a, VB.u _ | VB.g0a, VB.c _
  | VB.g0a, VB.b _ | VB.g0a, VB.x _ | VB.g0a, VB.y _ | VB.g0a, VB.a _ | VB.g0a, VB.v _
  | VB.g0b, VB.L0 | VB.g0b, VB.g0a | VB.g0b, VB.g0b | VB.g0b, VB.g _ | VB.g0b, VB.c _
  | VB.g0b, VB.b _ | VB.g0b, VB.x _ | VB.g0b, VB.y _ | VB.g0b, VB.a _ | VB.g0b, VB.v _
  | VB.g _, VB.L0 | VB.g _, VB.g0a | VB.g _, VB.g0b | VB.g _, VB.g _ | VB.g _, VB.c _
  | VB.g _, VB.b _ | VB.g _, VB.x _ | VB.g _, VB.y _ | VB.g _, VB.a _ | VB.g _, VB.v _
  | VB.u _, VB.L0 | VB.u _, VB.g0a | VB.u _, VB.g0b | VB.u _, VB.g _ | VB.u _, VB.u _
  | VB.u _, VB.b _ | VB.u _, VB.y _ | VB.u _, VB.a _ | VB.u _, VB.v _
  | VB.c _, VB.L0 | VB.c _, VB.g0a | VB.c _, VB.g0b | VB.c _, VB.g _ | VB.c _, VB.u _
  | VB.c _, VB.c _ | VB.c _, VB.x _ | VB.c _, VB.y _ | VB.c _, VB.a _
  | VB.b _, VB.L0 | VB.b _, VB.g0a | VB.b _, VB.g0b | VB.b _, VB.g _ | VB.b _, VB.u _
  | VB.b _, VB.c _ | VB.b _, VB.b _ | VB.b _, VB.x _ | VB.b _, VB.y _ | VB.b _, VB.a _ | VB.b _, VB.v _
  | VB.x _, VB.L0 | VB.x _, VB.g0a | VB.x _, VB.g0b | VB.x _, VB.g _ | VB.x _, VB.u _
  | VB.x _, VB.c _ | VB.x _, VB.b _ | VB.x _, VB.x _ | VB.x _, VB.y _ | VB.x _, VB.v _
  | VB.y _, VB.L0 | VB.y _, VB.g0a | VB.y _, VB.g0b | VB.y _, VB.g _ | VB.y _, VB.u _
  | VB.y _, VB.c _ | VB.y _, VB.b _ | VB.y _, VB.x _ | VB.y _, VB.y _ | VB.y _, VB.a _
  | VB.a _, VB.L0 | VB.a _, VB.g0a | VB.a _, VB.g0b | VB.a _, VB.g _ | VB.a _, VB.u _
  | VB.a _, VB.c _ | VB.a _, VB.b _ | VB.a _, VB.x _ | VB.a _, VB.a _ | VB.a _, VB.v _
  | VB.v _, VB.L0 | VB.v _, VB.g0b | VB.v _, VB.u _ | VB.v _, VB.c _ | VB.v _, VB.b _
  | VB.v _, VB.x _ | VB.v _, VB.y _ | VB.v _, VB.a _ | VB.v _, VB.v _ =>
    simp [dirAdjB] at hab

private theorem distB_a (r : Nat) (hr : 4 ≤ r) (j : Fin r) :
    ∀ z : VB r, dist (graphB r) (connectedB r hr) z (VB.a j) = potAB r j z := by
  have hj := j.isLt
  apply dist_eq_of_potential (graphB r) (connectedB r hr) (VB.a j) (potAB r j)
  · simp [potAB]
  · intro z hz
    cases z with
    | L0 => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j 0; omega
    | g0a => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j 4; omega
    | g0b => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j 5; omega
    | g k => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j (4 * k.val + 9); omega
    | u i => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j (baseB i.val); omega
    | c i => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j (baseB i.val + 1); omega
    | b i => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j (baseB i.val + 1); omega
    | v i => dsimp only [potAB] at hz; have := dSpineToA_ge_two r j (baseB i.val + 2); omega
    | x i =>
      by_cases hij : i.val = j.val
      · simp [potAB, hij] at hz
      · have := dSpineToA_cell_neq r j i.val hij
        simp only [potAB, hij, ↓reduceIte] at hz; omega
    | y i =>
      by_cases hij : i.val = j.val
      · simp [potAB, hij] at hz
      · have := dSpineToA_cell_neq r j i.val hij
        simp only [potAB, hij, ↓reduceIte] at hz; omega
    | a i =>
      by_cases hij : i.val = j.val
      · exact congrArg VB.a (Fin.ext hij)
      · have := dSpineToA_ge_two r j (baseB i.val)
        have := dSpineToA_ge_two r j (baseB i.val + 2)
        simp only [potAB, hij, ↓reduceIte] at hz; omega
  · intro z₁ z₂ hadj
    rcases hadj with h | h
    · exact (potAB_lip_dir r j z₁ z₂ h).1
    · exact (potAB_lip_dir r j z₂ z₁ h).2
  · intro z hpos
    cases z with
    | L0 =>
      refine ⟨VB.u ⟨0, by omega⟩, Or.inl (by simp [dirAdjB]), ?_⟩
      have hd := dSpineToA_diff_le r j 0 1 (by omega) (by simp [baseB]; split <;> omega)
      have hb0 : baseB 0 = 1 := by simp [baseB]
      simp only [potAB]; rw [hb0]; omega
    | g0a =>
      by_cases hj0 : j.val = 0
      · refine ⟨VB.v ⟨0, by omega⟩, Or.inr (by simp [dirAdjB]), ?_⟩
        have hb0 : baseB 0 + 2 = 3 := by simp [baseB]
        have hd := dSpineToA_diff_ge r j 3 4 (by simp [baseB, hj0]) (by omega)
        simp only [potAB]; rw [hb0]; omega
      · refine ⟨VB.g0b, Or.inl (by simp [dirAdjB]), ?_⟩
        have hd := dSpineToA_diff_le r j 4 5 (by omega) (by simp [baseB, hj0]; omega)
        simp only [potAB]; omega
    | g0b =>
      by_cases hj0 : j.val = 0
      · refine ⟨VB.g0a, Or.inr (by simp [dirAdjB]), ?_⟩
        have hd := dSpineToA_diff_ge r j 4 5 (by simp [baseB, hj0]) (by omega)
        simp only [potAB]; omega
      · refine ⟨VB.u ⟨1, by omega⟩, Or.inl (by simp [dirAdjB]), ?_⟩
        have hb1 : baseB 1 = 6 := by simp [baseB]
        have hd := dSpineToA_diff_le r j 5 6 (by omega) (by simp [baseB, hj0]; omega)
        simp only [potAB]; rw [hb1]; omega
    | g k =>
      have hk := k.isLt
      by_cases hkj : k.val + 1 < j.val
      · refine ⟨VB.u ⟨k.val + 2, by omega⟩, Or.inl (by simp [dirAdjB]), ?_⟩
        have hb2 : baseB (k.val + 2) = 4 * k.val + 10 := by simp [baseB]; omega
        have hd := dSpineToA_diff_le r j (4 * k.val + 9) (4 * k.val + 10) (by omega)
          (by simp [baseB]; split <;> omega)
        simp only [potAB]; rw [hb2]; omega
      · refine ⟨VB.v ⟨k.val + 1, by omega⟩, Or.inr (by simp [dirAdjB]), ?_⟩
        have hb1 : baseB (k.val + 1) + 2 = 4 * k.val + 8 := by simp [baseB]; omega
        have hd := dSpineToA_diff_ge r j (4 * k.val + 8) (4 * k.val + 9)
          (by simp [baseB]; split <;> omega) (by omega)
        simp only [potAB]; rw [hb1]; omega
    | u i =>
      have hi := i.isLt
      by_cases hij : i.val = j.val
      · refine ⟨VB.x i, Or.inl (by simp [dirAdjB]), ?_⟩
        have hu : dSpineToA r j (baseB i.val) = 2 := by
          rw [hij]; unfold dSpineToA; dsimp only; simp
        dsimp only [potAB]; rw [hu]; simp [hij]
      · by_cases hlt : i.val < j.val
        · refine ⟨VB.c i, Or.inl (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_le r j (baseB i.val) (baseB i.val + 1) (by omega)
            (by simp [baseB]; split <;> split <;> omega)
          simp only [potAB]; omega
        · have hgt : j.val < i.val := by omega
          by_cases hi1 : i.val = 1
          · refine ⟨VB.g0b, Or.inr (by simp [dirAdjB, hi1]), ?_⟩
            have hb1 : baseB i.val = 6 := by simp [baseB, hi1]
            have hj0 : j.val = 0 := by omega
            have hd := dSpineToA_diff_ge r j 5 6 (by simp [baseB, hj0]) (by omega)
            simp only [potAB]; rw [hb1]; omega
          · have hk2 : i.val - 2 < r - 2 := by omega
            refine ⟨VB.g ⟨i.val - 2, hk2⟩, Or.inr (by simp [dirAdjB]; omega), ?_⟩
            have hb_eq : baseB i.val = 4 * i.val + 2 := by simp [baseB]; omega
            have h49 : 4 * (i.val - 2) + 9 = 4 * i.val + 1 := by omega
            have hd := dSpineToA_diff_ge r j (4 * i.val + 1) (4 * i.val + 2)
              (by simp [baseB]; split <;> omega) (by omega)
            simp only [potAB]; rw [hb_eq, h49]; omega
    | c i =>
      by_cases hij : i.val = j.val
      · refine ⟨VB.u i, Or.inr (by simp [dirAdjB]), ?_⟩
        have hu : dSpineToA r j (baseB i.val) = 2 := by
          rw [hij]; unfold dSpineToA; dsimp only; simp
        have hc : dSpineToA r j (baseB i.val + 1) = 3 := by
          rw [hij]; unfold dSpineToA; dsimp only
          have h1 : ¬ (baseB j.val + 1 ≤ baseB j.val) := by omega
          simp [h1]
        simp only [potAB]; rw [hu, hc]
      · by_cases hlt : i.val < j.val
        · refine ⟨VB.v i, Or.inl (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_le r j (baseB i.val + 1) (baseB i.val + 2) (by omega)
            (by simp [baseB]; split <;> split <;> omega)
          simp only [potAB]; omega
        · refine ⟨VB.u i, Or.inr (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_ge r j (baseB i.val) (baseB i.val + 1)
            (by simp [baseB]; split <;> split <;> omega) (by omega)
          simp only [potAB]; omega
    | b i =>
      refine ⟨VB.c i, Or.inr (by simp [dirAdjB]), ?_⟩
      simp [potAB]
    | v i =>
      have hi := i.isLt
      by_cases hij : i.val = j.val
      · refine ⟨VB.y i, Or.inr (by simp [dirAdjB]), ?_⟩
        have hv : dSpineToA r j (baseB i.val + 2) = 2 := by
          rw [hij]; unfold dSpineToA; dsimp only
          have h1 : ¬ (baseB j.val + 2 ≤ baseB j.val) := by omega
          simp [h1]
        dsimp only [potAB]; rw [hv]; simp [hij]
      · by_cases hlt : i.val < j.val
        · by_cases hi0 : i.val = 0
          · refine ⟨VB.g0a, Or.inl (by simp [dirAdjB, hi0]), ?_⟩
            have hb0 : baseB i.val + 2 = 3 := by simp [baseB, hi0]
            have hj0 : j.val ≠ 0 := by omega
            have hd := dSpineToA_diff_le r j 3 4 (by omega) (by simp [baseB, hj0]; omega)
            simp only [potAB]; rw [hb0]; omega
          · have hk1 : i.val - 1 < r - 2 := by omega
            refine ⟨VB.g ⟨i.val - 1, hk1⟩, Or.inl (by simp [dirAdjB]; omega), ?_⟩
            have hb_eq : baseB i.val + 2 = 4 * i.val + 4 := by simp [baseB, hi0]
            have h49 : 4 * (i.val - 1) + 9 = 4 * i.val + 5 := by omega
            have hd := dSpineToA_diff_le r j (4 * i.val + 4) (4 * i.val + 5) (by omega)
              (by simp [baseB]; split <;> omega)
            simp only [potAB]; rw [hb_eq, h49]; omega
        · refine ⟨VB.c i, Or.inr (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_ge r j (baseB i.val + 1) (baseB i.val + 2)
            (by simp [baseB]; split <;> split <;> omega) (by omega)
          simp only [potAB]; omega
    | x i =>
      by_cases hij : i.val = j.val
      · refine ⟨VB.a i, Or.inl (by simp [dirAdjB]), ?_⟩
        simp [potAB, hij]
      · by_cases hlt : i.val < j.val
        · refine ⟨VB.a i, Or.inl (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_le r j (baseB i.val) (baseB i.val + 2) (by omega)
            (by simp [baseB]; split <;> split <;> omega)
          simp only [potAB, hij, ↓reduceIte]; omega
        · refine ⟨VB.u i, Or.inr (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_ge r j (baseB i.val) (baseB i.val + 2)
            (by simp [baseB]; split <;> split <;> omega) (by omega)
          simp only [potAB, hij, ↓reduceIte]; omega
    | y i =>
      by_cases hij : i.val = j.val
      · refine ⟨VB.a i, Or.inr (by simp [dirAdjB]), ?_⟩
        simp [potAB, hij]
      · by_cases hlt : i.val < j.val
        · refine ⟨VB.v i, Or.inl (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_le r j (baseB i.val) (baseB i.val + 2) (by omega)
            (by simp [baseB]; split <;> split <;> omega)
          simp only [potAB, hij, ↓reduceIte]; omega
        · refine ⟨VB.a i, Or.inr (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_ge r j (baseB i.val) (baseB i.val + 2)
            (by simp [baseB]; split <;> split <;> omega) (by omega)
          simp only [potAB, hij, ↓reduceIte]; omega
    | a i =>
      by_cases hij : i.val = j.val
      · simp [potAB, hij] at hpos
      · by_cases hlt : i.val < j.val
        · refine ⟨VB.y i, Or.inl (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_le r j (baseB i.val) (baseB i.val + 2) (by omega)
            (by simp [baseB]; split <;> split <;> omega)
          simp only [potAB, hij, ↓reduceIte]; omega
        · refine ⟨VB.x i, Or.inr (by simp [dirAdjB]), ?_⟩
          have hd := dSpineToA_diff_ge r j (baseB i.val) (baseB i.val + 2)
            (by simp [baseB]; split <;> split <;> omega) (by omega)
          simp only [potAB, hij, ↓reduceIte]; omega

private def colorB {r : Nat} : VB r → Nat
  | VB.L0 => 0
  | VB.g0a => 0
  | VB.g0b => 1
  | VB.g _ => 1
  | VB.u i => if i.val = 0 then 1 else 0
  | VB.c i => if i.val = 0 then 0 else 1
  | VB.b i => if i.val = 0 then 1 else 0
  | VB.v i => if i.val = 0 then 1 else 0
  | VB.x i => if i.val = 0 then 0 else 1
  | VB.a i => if i.val = 0 then 1 else 0
  | VB.y i => if i.val = 0 then 0 else 1

private theorem potAB_mod2 (r : Nat) (j : Fin r) (z : VB r) :
    potAB r j z % 2 = (colorB z + if j.val = 0 then 1 else 0) % 2 := by
  cases z with
  | L0 => simp [potAB, dSpineToA, colorB, baseB]; split <;> omega
  | g0a => simp [potAB, dSpineToA, colorB, baseB]; split <;> split <;> (try split) <;> omega
  | g0b => simp [potAB, dSpineToA, colorB, baseB]; split <;> split <;> (try split) <;> omega
  | g k => simp [potAB, dSpineToA, colorB, baseB]; split <;> split <;> (try split) <;> omega
  | u i | c i | b i | v i =>
    simp [potAB, dSpineToA, colorB, baseB] <;>
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
      simp [hi0, hj0] <;> (try split) <;> (try split) <;> omega
  | x i | y i | a i =>
    by_cases hij : i.val = j.val
    · simp only [potAB, hij, ↓reduceIte]
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
        simp [colorB, hi0, hj0] <;> omega
    · simp only [potAB, hij, ↓reduceIte, colorB, dSpineToA, baseB]
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
        simp [hi0, hj0] <;>
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem mem_le_sumListNat : ∀ {x : Nat} {l : List Nat}, x ∈ l → x ≤ sumListNat l
  | _, [], hx => by simp at hx
  | x, y :: ys, hx => by
    simp only [sumListNat]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := mem_le_sumListNat h; omega

private def minPredSum (p : Nat → Bool) (L : List Nat) : Nat :=
  minPredList p (sumListNat L) L

private def invB (L : List Nat) : Nat × Nat :=
  if countPred (fun d => d % 2 == 0) L == 1 then
    (minPredSum (fun d => d % 2 == 0) L, minPredSum (fun d => d % 2 == 1) L)
  else
    (minPredSum (fun d => d % 2 == 1) L, minPredSum (fun d => d % 2 == 0) L)

private theorem invB_eq_of_multisetEq {L₁ L₂ : List Nat} (h : MultisetEq L₁ L₂)
    (hex0 : ∃ x ∈ L₁, (x % 2 == 0) = true)
    (hex1 : ∃ x ∈ L₁, (x % 2 == 1) = true) :
    invB L₁ = invB L₂ := by
  have hc := countPred_eq_of_multisetEq (fun d => d % 2 == 0) h
  have hs := sumListNat_eq_of_multisetEq h
  have hdef : ∀ (p : Nat → Bool) x, x ∈ L₁ → p x = true → x ≤ sumListNat L₁ :=
    fun _ _ hx _ => mem_le_sumListNat hx
  have hm0 := minPredList_eq_of_multisetEq (fun d => d % 2 == 0) h hex0 (hdef _)
  have hm1 := minPredList_eq_of_multisetEq (fun d => d % 2 == 1) h hex1 (hdef _)
  unfold invB minPredSum
  rw [← hc, ← hs, hm0, hm1]

private def expectedMinMajB (r : Nat) : VB r → Nat
  | VB.a i => if i.val = 0 then 7 else 0
  | VB.x i => if i.val = 0 then 8 else 1
  | VB.y i => if i.val = 0 then 6 else 1
  | VB.u i => if i.val = 0 then 7 else 2
  | VB.v i => if i.val = 0 then 5 else 2
  | VB.L0 => 8
  | VB.c i => if i.val = 0 then 6 else 3
  | VB.g0a => 4
  | VB.b i => if i.val = 0 then 7 else 4
  | VB.g0b => 3
  | VB.g _ => 3

private theorem minPredSum_eq_of_map {r : Nat} (f : Fin r → Nat) (p : Nat → Bool)
    (m : Nat) (j₀ : Fin r) (hp0 : p (f j₀) = true) (hf0 : f j₀ = m)
    (hmin : ∀ j : Fin r, p (f j) = true → m ≤ f j) :
    minPredSum p ((finList r).map f) = m := by
  have hmem0 : f j₀ ∈ (finList r).map f := List.mem_map.mpr ⟨j₀, mem_finList j₀, rfl⟩
  have hm_sum : m ≤ sumListNat ((finList r).map f) := by
    rw [← hf0]; exact mem_le_sumListNat hmem0
  unfold minPredSum
  apply Nat.le_antisymm
  · rw [← hf0]
    exact minPredList_le_of_mem hmem0 hp0
  · apply le_minPredList_of_forall hm_sum
    intro x hx hpx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact hmin j hpx

private theorem icoCount_all_true (p : Nat → Bool) (g : Nat → Nat) (lo : Nat) :
    ∀ len, (∀ k, lo ≤ k → k < lo + len → p (g k) = true) →
      icoCount p g lo len = len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoCount]
    rw [icoCount_all_true p g lo len (fun k h1 h2 => h k h1 (by omega))]
    rw [h (lo + len) (by omega) (by omega)]
    rfl

private theorem icoCount_all_false (p : Nat → Bool) (g : Nat → Nat) (lo : Nat) :
    ∀ len, (∀ k, lo ≤ k → k < lo + len → p (g k) = false) →
      icoCount p g lo len = 0
  | 0, _ => rfl
  | len + 1, h => by
    simp only [icoCount]
    rw [icoCount_all_false p g lo len (fun k h1 h2 => h k h1 (by omega))]
    rw [h (lo + len) (by omega) (by omega)]
    rfl

private theorem icoCount_split_one (p : Nat → Bool) (g : Nat → Nat) (r : Nat) (hr : 1 ≤ r) :
    icoCount p g 0 r = icoCount p g 0 1 + icoCount p g 1 (r - 1) := by
  have h := icoCount_split p g 0 1 (r - 1)
  rw [show 1 + (r - 1) = r by omega] at h
  exact h

private theorem potAB_min_pos (r : Nat) (hr : 4 ≤ r) (z : VB r) :
    ∃ j : Fin r, j.val ≠ 0 ∧ potAB r j z = expectedMinMajB r z ∧
      ∀ k : Fin r, k.val ≠ 0 → expectedMinMajB r z ≤ potAB r k z := by
  cases z with
  | L0 =>
    refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · simp [potAB, dSpineToA, baseB, expectedMinMajB]
    · intro k hk
      simp only [potAB, expectedMinMajB]
      have hle := dSpineToA_of_le r k 0 (by simp [baseB])
      rw [hle]; simp only [baseB, hk, ↓reduceIte]; omega
  | g0a =>
    refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · simp [potAB, dSpineToA, baseB, expectedMinMajB]
    · intro k hk
      simp only [potAB, expectedMinMajB]
      have hle := dSpineToA_of_le r k 4 (by simp [baseB, hk]; omega)
      rw [hle]; simp only [baseB, hk, ↓reduceIte]; omega
  | g0b =>
    refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · simp [potAB, dSpineToA, baseB, expectedMinMajB]
    · intro k hk
      simp only [potAB, expectedMinMajB]
      have hle := dSpineToA_of_le r k 5 (by simp [baseB, hk]; omega)
      rw [hle]; simp only [baseB, hk, ↓reduceIte]; omega
  | g k =>
    have hk := k.isLt
    refine ⟨⟨k.val + 1, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · have hb1 : baseB (k.val + 1) = 4 * k.val + 6 := by simp [baseB]; omega
      have hds : dSpineToA r ⟨k.val + 1, by omega⟩ (4 * k.val + 9) = 3 := by
        unfold dSpineToA; dsimp only; rw [hb1]
        have h1 : ¬ (4 * k.val + 9 ≤ 4 * k.val + 6) := by omega
        have h2 : 4 * k.val + 9 ≠ 4 * k.val + 6 + 1 := by omega
        simp [h1, h2]
      simp only [potAB, expectedMinMajB, hds]
    · intro j hj
      simp only [potAB, expectedMinMajB, dSpineToA, baseB, hj, ↓reduceIte]
      split <;> (try split) <;> omega
  | u i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hb0 : baseB 0 = 1 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 1 (by simp [baseB, hk])]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, dSpineToA, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        exact dSpineToA_ge_two r k (baseB i.val)
  | v i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hb0 : baseB 0 + 2 = 3 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 3 (by simp [baseB, hk]; omega)]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, dSpineToA, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        exact dSpineToA_ge_two r k (baseB i.val + 2)
  | c i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hb0 : baseB 0 + 1 = 2 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 2 (by simp [baseB, hk])]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, dSpineToA, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte, dSpineToA, baseB, hk]
        split <;> (try split) <;> omega
  | b i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hb0 : baseB 0 + 1 = 2 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 2 (by simp [baseB, hk])]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, dSpineToA, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte, dSpineToA, baseB, hk]
        split <;> (try split) <;> omega
  | x i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hki : ¬ (0 = k.val) := by omega
        have hb0 : baseB 0 = 1 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, hki, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 1 (by simp [baseB, hk])]
        rw [dSpineToA_of_le r k 3 (by simp [baseB, hk]; omega)]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        by_cases hik : i.val = k.val
        · simp [hik]
        · have h2a := dSpineToA_ge_two r k (baseB i.val)
          have h2b := dSpineToA_ge_two r k (baseB i.val + 2)
          simp [hik]; omega
  | y i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hki : ¬ (0 = k.val) := by omega
        have hb0 : baseB 0 = 1 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, hki, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 1 (by simp [baseB, hk])]
        rw [dSpineToA_of_le r k 3 (by simp [baseB, hk]; omega)]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        by_cases hik : i.val = k.val
        · simp [hik]
        · have h2a := dSpineToA_ge_two r k (baseB i.val)
          have h2b := dSpineToA_ge_two r k (baseB i.val + 2)
          simp [hik]; omega
  | a i =>
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_, ?_⟩
      · simp [potAB, dSpineToA, baseB, expectedMinMajB, hi0]
      · intro k hk
        have hki : ¬ (0 = k.val) := by omega
        have hb0 : baseB 0 = 1 := by simp [baseB]
        simp only [potAB, expectedMinMajB, hi0, hki, ↓reduceIte]
        rw [hb0]
        rw [dSpineToA_of_le r k 1 (by simp [baseB, hk])]
        rw [dSpineToA_of_le r k 3 (by simp [baseB, hk]; omega)]
        simp only [baseB, hk, ↓reduceIte]; omega
    · refine ⟨i, hi0, ?_, ?_⟩
      · simp [potAB, expectedMinMajB, hi0]
      · intro k hk
        simp only [potAB, expectedMinMajB, hi0, ↓reduceIte]
        omega

private theorem invB_eq_expectedB (r : Nat) (hr : 4 ≤ r) (z : VB r) :
    invB ((finList r).map (fun j => potAB r j z)) =
      (potAB r ⟨0, by omega⟩ z, expectedMinMajB r z) := by
  let f : Fin r → Nat := fun j => potAB r j z
  let L := (finList r).map f
  have hmod : ∀ j : Fin r, f j % 2 = (colorB z + if j.val = 0 then 1 else 0) % 2 :=
    fun j => potAB_mod2 r j z
  rcases potAB_min_pos r hr z with ⟨jmin, hjmin_ne, hjmin_eq, hjmin_le⟩
  have hcol : colorB z % 2 = 0 ∨ colorB z % 2 = 1 := by omega
  rcases hcol with hcol0 | hcol1
  · have hcnt : countPred (fun d => d % 2 == 0) L = r - 1 := by
      dsimp only [L]
      rw [countPred_finList_eq_icoCount, icoCount_split_one _ _ r (by omega)]
      have h0_mod : f ⟨0, by omega⟩ % 2 = 1 := by have := hmod ⟨0, by omega⟩; simp at this; omega
      have h0_eq : icoCount (fun d => d % 2 == 0) (fun k => if h : k < r then f ⟨k, h⟩ else 0) 0 1 = 0 :=
        icoCount_all_false _ _ 0 1 (fun k hk1 hk2 => by
          have hk0 : k = 0 := by omega
          subst hk0
          have hlt : (0 : Nat) < r := by omega
          simp only [hlt, ↓reduceDIte]
          cases hb : (f ⟨0, hlt⟩ % 2 == 0)
          · rfl
          · exfalso; have := Nat.eq_of_beq_eq_true hb; omega)
      have hr_eq : icoCount (fun d => d % 2 == 0) (fun k => if h : k < r then f ⟨k, h⟩ else 0) 1 (r - 1) = r - 1 :=
        icoCount_all_true _ _ 1 (r - 1) (fun k hk1 hk2 => by
          have hkr : k < r := by omega
          have hk0 : k ≠ 0 := by omega
          have hkm : f ⟨k, hkr⟩ % 2 = 0 := by have := hmod ⟨k, hkr⟩; simp only [hk0, ↓reduceIte] at this; omega
          simp only [hkr, ↓reduceDIte]
          rw [show (f ⟨k, hkr⟩ % 2 == 0) = true from by rw [hkm]; rfl])
      rw [h0_eq, hr_eq]; omega
    have hne1 : (countPred (fun d => d % 2 == 0) L == 1) = false := by
      rw [hcnt]
      cases h : (r - 1 == 1)
      · rfl
      · exfalso; have := Nat.eq_of_beq_eq_true h; omega
    dsimp only [invB]
    rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hd0 : minPredSum (fun d => d % 2 == 1) L = f ⟨0, by omega⟩ := by
      apply minPredSum_eq_of_map f (fun d => d % 2 == 1) (f ⟨0, by omega⟩) ⟨0, by omega⟩
      · have h0m := hmod ⟨0, by omega⟩; simp at h0m; rw [show f ⟨0, by omega⟩ % 2 = 1 from by omega]; rfl
      · rfl
      · intro j hj
        by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact Nat.le_refl _
        · exfalso
          have hjm := hmod j; simp only [hj0, ↓reduceIte] at hjm
          have hjeq := Nat.eq_of_beq_eq_true hj
          omega
    have hmm : minPredSum (fun d => d % 2 == 0) L = expectedMinMajB r z := by
      apply minPredSum_eq_of_map f (fun d => d % 2 == 0) (expectedMinMajB r z) jmin
      · have hjm := hmod jmin; simp only [hjmin_ne, ↓reduceIte] at hjm
        rw [show f jmin % 2 = 0 from by omega]; rfl
      · exact hjmin_eq
      · intro j hj
        by_cases hj0 : j.val = 0
        · exfalso
          have h0m := hmod j; simp only [hj0, ↓reduceIte] at h0m
          have hjeq := Nat.eq_of_beq_eq_true hj
          omega
        · exact hjmin_le j hj0
    exact Prod.ext hd0 hmm
  · have hcnt : countPred (fun d => d % 2 == 0) L = 1 := by
      dsimp only [L]
      rw [countPred_finList_eq_icoCount, icoCount_split_one _ _ r (by omega)]
      have h0_mod : f ⟨0, by omega⟩ % 2 = 0 := by have := hmod ⟨0, by omega⟩; simp at this; omega
      have h0_eq : icoCount (fun d => d % 2 == 0) (fun k => if h : k < r then f ⟨k, h⟩ else 0) 0 1 = 1 :=
        icoCount_all_true _ _ 0 1 (fun k hk1 hk2 => by
          have hk0 : k = 0 := by omega
          subst hk0
          have hlt : (0 : Nat) < r := by omega
          simp only [hlt, ↓reduceDIte]
          rw [show (f ⟨0, hlt⟩ % 2 == 0) = true from by rw [h0_mod]; rfl])
      have hr_eq : icoCount (fun d => d % 2 == 0) (fun k => if h : k < r then f ⟨k, h⟩ else 0) 1 (r - 1) = 0 :=
        icoCount_all_false _ _ 1 (r - 1) (fun k hk1 hk2 => by
          have hkr : k < r := by omega
          have hk0 : k ≠ 0 := by omega
          have hkm : f ⟨k, hkr⟩ % 2 = 1 := by have := hmod ⟨k, hkr⟩; simp only [hk0, ↓reduceIte] at this; omega
          simp only [hkr, ↓reduceDIte]
          cases hb : (f ⟨k, hkr⟩ % 2 == 0)
          · rfl
          · exfalso; have := Nat.eq_of_beq_eq_true hb; omega)
      rw [h0_eq, hr_eq]
    have he1 : (countPred (fun d => d % 2 == 0) L == 1) = true := by rw [hcnt]; rfl
    dsimp only [invB]
    rw [he1]; simp only [↓reduceIte]
    have hd0 : minPredSum (fun d => d % 2 == 0) L = f ⟨0, by omega⟩ := by
      apply minPredSum_eq_of_map f (fun d => d % 2 == 0) (f ⟨0, by omega⟩) ⟨0, by omega⟩
      · have h0m := hmod ⟨0, by omega⟩; simp at h0m; rw [show f ⟨0, by omega⟩ % 2 = 0 from by omega]; rfl
      · rfl
      · intro j hj
        by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact Nat.le_refl _
        · exfalso
          have hjm := hmod j; simp only [hj0, ↓reduceIte] at hjm
          have hjeq := Nat.eq_of_beq_eq_true hj
          omega
    have hmm : minPredSum (fun d => d % 2 == 1) L = expectedMinMajB r z := by
      apply minPredSum_eq_of_map f (fun d => d % 2 == 1) (expectedMinMajB r z) jmin
      · have hjm := hmod jmin; simp only [hjmin_ne, ↓reduceIte] at hjm
        rw [show f jmin % 2 = 1 from by omega]; rfl
      · exact hjmin_eq
      · intro j hj
        by_cases hj0 : j.val = 0
        · exfalso
          have h0m := hmod j; simp only [hj0, ↓reduceIte] at h0m
          have hjeq := Nat.eq_of_beq_eq_true hj
          omega
        · exact hjmin_le j hj0
    exact Prod.ext hd0 hmm

private def decodeVertexB (r : Nat) (hr : 4 ≤ r) (d0 mm : Nat) : Option (VB r) :=
  if d0 = 0 then some (VB.a ⟨0, by omega⟩)
  else if d0 = 1 then if mm = 8 then some (VB.x ⟨0, by omega⟩) else some (VB.y ⟨0, by omega⟩)
  else if d0 = 2 then if mm = 7 then some (VB.u ⟨0, by omega⟩) else some (VB.v ⟨0, by omega⟩)
  else if d0 = 3 then
    if mm = 8 then some VB.L0
    else if mm = 6 then some (VB.c ⟨0, by omega⟩)
    else some VB.g0a
  else if d0 = 4 then if mm = 7 then some (VB.b ⟨0, by omega⟩) else some VB.g0b
  else if mm = 0 then
    if h : (d0 - 3) / 4 < r then some (VB.a ⟨(d0 - 3) / 4, h⟩) else none
  else if mm = 1 then
    if d0 % 4 = 2 then
      if h : (d0 - 2) / 4 < r then some (VB.x ⟨(d0 - 2) / 4, h⟩) else none
    else
      if h : (d0 - 4) / 4 < r then some (VB.y ⟨(d0 - 4) / 4, h⟩) else none
  else if mm = 2 then
    if d0 % 4 = 1 then
      if h : (d0 - 1) / 4 < r then some (VB.u ⟨(d0 - 1) / 4, h⟩) else none
    else
      if h : (d0 - 3) / 4 < r then some (VB.v ⟨(d0 - 3) / 4, h⟩) else none
  else if mm = 3 then
    if d0 % 4 = 2 then
      if h : (d0 - 2) / 4 < r then some (VB.c ⟨(d0 - 2) / 4, h⟩) else none
    else
      if h : (d0 - 8) / 4 < r - 2 then some (VB.g ⟨(d0 - 8) / 4, h⟩) else none
  else
    if h : (d0 - 3) / 4 < r then some (VB.b ⟨(d0 - 3) / 4, h⟩) else none

private theorem decodeVertexB_expectedB (r : Nat) (hr : 4 ≤ r) (z : VB r) :
    decodeVertexB r hr (potAB r ⟨0, by omega⟩ z) (expectedMinMajB r z) = some z := by
  cases z with
  | L0 =>
    dsimp only [potAB, dSpineToA, baseB, expectedMinMajB, decodeVertexB]
    rfl
  | g0a =>
    dsimp only [potAB, dSpineToA, baseB, expectedMinMajB, decodeVertexB]
    rfl
  | g0b =>
    dsimp only [potAB, dSpineToA, baseB, expectedMinMajB, decodeVertexB]
    rfl
  | g k =>
    have hk := k.isLt
    have hp : potAB r ⟨0, by omega⟩ (VB.g k) = 4 * k.val + 8 := by
      dsimp only [potAB]
      rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * k.val + 9) (by simp [baseB])]
      simp [baseB]
    have hm : expectedMinMajB r (VB.g k) = 3 := rfl
    rw [hp, hm]
    dsimp only [decodeVertexB]
    rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
        ite_eq_l (by omega), ite_eq_r (by omega), dite_eq_l (by omega)]
    exact congrArg (fun x => some (VB.g x)) (Fin.ext (by (try dsimp); all_goals omega))
  | u i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.u i) = 2 := by
        dsimp only [potAB]; rw [hbase]; simp [dSpineToA, baseB]
      have hm : expectedMinMajB r (VB.u i) = 7 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.u x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.u i) = 4 * i.val + 1 := by
        dsimp only [potAB]
        rw [hbase, dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2) (by simp [baseB]; omega)]
        simp [baseB]; omega
      have hm : expectedMinMajB r (VB.u i) = 2 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
          ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.u x)) (Fin.ext (by (try dsimp); all_goals omega))
  | c i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.c i) = 3 := by
        dsimp only [potAB]; rw [hbase]; simp [dSpineToA, baseB]
      have hm : expectedMinMajB r (VB.c i) = 6 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
          ite_eq_r (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.c x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.c i) = 4 * i.val + 2 := by
        dsimp only [potAB]
        rw [hbase, dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 1) (by simp [baseB])]
        simp [baseB]
      have hm : expectedMinMajB r (VB.c i) = 3 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_l (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.c x)) (Fin.ext (by (try dsimp); all_goals omega))
  | b i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.b i) = 4 := by
        dsimp only [potAB]; rw [hbase]; simp [dSpineToA, baseB]
      have hm : expectedMinMajB r (VB.b i) = 7 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.b x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.b i) = 4 * i.val + 3 := by
        dsimp only [potAB]
        rw [hbase, dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 1) (by simp [baseB])]
        simp [baseB]
      have hm : expectedMinMajB r (VB.b i) = 4 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.b x)) (Fin.ext (by (try dsimp); all_goals omega))
  | v i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hbase : baseB i.val = 1 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.v i) = 2 := by
        dsimp only [potAB]; rw [hbase]; simp [dSpineToA, baseB]
      have hm : expectedMinMajB r (VB.v i) = 5 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega)]
      exact congrArg (fun x => some (VB.v x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.v i) = 4 * i.val + 3 := by
        dsimp only [potAB]
        rw [hbase, dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 2) (by simp [baseB])]
        simp [baseB]
      have hm : expectedMinMajB r (VB.v i) = 2 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega),
          ite_eq_r (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.v x)) (Fin.ext (by (try dsimp); all_goals omega))
  | a i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hp : potAB r ⟨0, by omega⟩ (VB.a i) = 0 := by simp [potAB, hi0]
      have hm : expectedMinMajB r (VB.a i) = 7 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.a x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.a i) = 4 * i.val + 3 := by
        simp only [potAB, hi0, ↓reduceIte]; rw [hbase]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2) (by simp [baseB]; omega)]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 2) (by simp [baseB])]
        simp [baseB]; omega
      have hm : expectedMinMajB r (VB.a i) = 0 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_l (by omega), dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.a x)) (Fin.ext (by (try dsimp); all_goals omega))
  | x i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hp : potAB r ⟨0, by omega⟩ (VB.x i) = 1 := by simp [potAB, hi0]
      have hm : expectedMinMajB r (VB.x i) = 8 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.x x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.x i) = 4 * i.val + 2 := by
        simp only [potAB, hi0, ↓reduceIte]; rw [hbase]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2) (by simp [baseB]; omega)]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 2) (by simp [baseB])]
        simp [baseB]; omega
      have hm : expectedMinMajB r (VB.x i) = 1 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_l (by omega),
          dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.x x)) (Fin.ext (by (try dsimp); all_goals omega))
  | y i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hp : potAB r ⟨0, by omega⟩ (VB.y i) = 1 := by simp [potAB, hi0]
      have hm : expectedMinMajB r (VB.y i) = 6 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega)]
      exact congrArg (fun x => some (VB.y x)) (Fin.ext hi0.symm)
    · have hbase : baseB i.val = 4 * i.val + 2 := by simp [baseB, hi0]
      have hp : potAB r ⟨0, by omega⟩ (VB.y i) = 4 * i.val + 4 := by
        simp only [potAB, hi0, ↓reduceIte]; rw [hbase]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2) (by simp [baseB]; omega)]
        rw [dSpineToA_of_ge r ⟨0, by omega⟩ (4 * i.val + 2 + 2) (by simp [baseB])]
        simp [baseB]; omega
      have hm : expectedMinMajB r (VB.y i) = 1 := by simp [expectedMinMajB, hi0]
      rw [hp, hm]
      dsimp only [decodeVertexB]
      rw [ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_r (by omega),
          ite_eq_r (by omega), ite_eq_r (by omega), ite_eq_l (by omega), ite_eq_r (by omega),
          dite_eq_l (by omega)]
      exact congrArg (fun x => some (VB.y x)) (Fin.ext (by (try dsimp); all_goals omega))

theorem mdimB_le (r : Nat) (hr : 4 ≤ r) :
    ∃ S : List (VB r), S.length = r ∧ IsMultisetResolving (graphB r) (connectedB r hr) S := by
  let S : List (VB r) := (finList r).map VB.a
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simp [S, finList_length]
  · intro hnil
    have hlen : S.length = 0 := by rw [hnil]; rfl
    simp [S, finList_length] at hlen
    omega
  · exact nodup_map_of_inj (fun _ _ h => by cases h; rfl) (finList_nodup r)
  · intro z₁ z₂ hmeq
    have hs_eq : ∀ z : VB r,
        S.map (dist (graphB r) (connectedB r hr) z) = (finList r).map (fun j => potAB r j z) := by
      intro z
      dsimp only [S]
      rw [List.map_map]
      exact list_map_congr (finList r) (fun j => distB_a r hr j z)
    rw [hs_eq z₁, hs_eq z₂] at hmeq
    have hex : ∀ p : Nat → Bool,
        (∃ x ∈ (finList r).map (fun j => potAB r j z₁), p x = true) ↔
        (∃ j : Fin r, p (potAB r j z₁) = true) := by
      intro p; constructor
      · rintro ⟨x, hx, hpx⟩; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact ⟨j, hpx⟩
      · rintro ⟨j, hpx⟩; exact ⟨potAB r j z₁, List.mem_map.mpr ⟨j, mem_finList j, rfl⟩, hpx⟩
    have hm01 : colorB z₁ % 2 = 0 ∨ colorB z₁ % 2 = 1 := by omega
    have hex0 : ∃ x ∈ (finList r).map (fun j => potAB r j z₁), (x % 2 == 0) = true := by
      rw [hex]
      rcases hm01 with hc | hc
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have h := potAB_mod2 r ⟨1, by omega⟩ z₁
        simp at h; rw [show potAB r ⟨1, by omega⟩ z₁ % 2 = 0 from by omega]; rfl
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h := potAB_mod2 r ⟨0, by omega⟩ z₁
        simp at h; rw [show potAB r ⟨0, by omega⟩ z₁ % 2 = 0 from by omega]; rfl
    have hex1 : ∃ x ∈ (finList r).map (fun j => potAB r j z₁), (x % 2 == 1) = true := by
      rw [hex]
      rcases hm01 with hc | hc
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h := potAB_mod2 r ⟨0, by omega⟩ z₁
        simp at h; rw [show potAB r ⟨0, by omega⟩ z₁ % 2 = 1 from by omega]; rfl
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have h := potAB_mod2 r ⟨1, by omega⟩ z₁
        simp at h; rw [show potAB r ⟨1, by omega⟩ z₁ % 2 = 1 from by omega]; rfl
    have hinv := invB_eq_of_multisetEq hmeq hex0 hex1
    rw [invB_eq_expectedB r hr z₁, invB_eq_expectedB r hr z₂] at hinv
    have hfst := congrArg Prod.fst hinv
    have hsnd := congrArg Prod.snd hinv
    dsimp only at hfst hsnd
    have hopt : decodeVertexB r hr (potAB r ⟨0, by omega⟩ z₁) (expectedMinMajB r z₁) =
        decodeVertexB r hr (potAB r ⟨0, by omega⟩ z₂) (expectedMinMajB r z₂) := by
      rw [hfst, hsnd]
    rw [decodeVertexB_expectedB r hr z₁, decodeVertexB_expectedB r hr z₂] at hopt
    injection hopt

theorem hasMultisetDim_B (r : Nat) (hr : 4 ≤ r) :
    HasMultisetDim (graphB r) (connectedB r hr) r :=
  ⟨mdimB_le r hr, fun _ hres => mdimB_ge r hr hres⟩

/-! ## 7. Transport to `Fin n` and Main Realization Theorem -/

def graphAFin (r : Nat) (hr : 1 ≤ r) : SimpleGraph (Fin (6 * r)) where
  adj p q := (graphA r).adj (vaOfFin hr p) (vaOfFin hr q)
  symm h := (graphA r).symm h
  loopless h := (graphA r).loopless h

private def isoA (r : Nat) (hr : 1 ≤ r) : GraphIso (graphA r) (graphAFin r hr) where
  toFun := vaToFin hr
  invFun := vaOfFin hr
  left_inv := vaOfFin_toFin hr
  right_inv := vaToFin_ofFin hr
  map_adj_iff := by
    intro x y
    dsimp only [graphAFin]
    rw [vaOfFin_toFin hr x, vaOfFin_toFin hr y]

def graphBFin (r : Nat) (hr : 2 ≤ r) : SimpleGraph (Fin (8 * r + 1)) where
  adj p q := (graphB r).adj (vbOfFin hr p) (vbOfFin hr q)
  symm h := (graphB r).symm h
  loopless h := (graphB r).loopless h

private def isoB (r : Nat) (hr : 2 ≤ r) : GraphIso (graphB r) (graphBFin r hr) where
  toFun := vbToFin hr
  invFun := vbOfFin hr
  left_inv := vbOfFin_toFin hr
  right_inv := vbToFin_ofFin hr
  map_adj_iff := by
    intro x y
    dsimp only [graphBFin]
    rw [vbOfFin_toFin hr x, vbOfFin_toFin hr y]

theorem main_difference_realization :
    ∀ k : Int,
      ∃ (n : Nat) (G : SimpleGraph (Fin n)) (hconn : Connected G) (d e : Nat),
        HasMultisetDim G hconn d ∧
        HasEdgeMultisetDim G hconn e ∧
        (d : Int) - (e : Int) = k := by
  intro k
  by_cases hk0 : k = 0
  · refine ⟨3, graphP3, connectedP3, 1, 1, hasMultisetDim_P3, hasEdgeMultisetDim_P3, ?_⟩
    omega
  · by_cases hkneg : k < 0
    · let r : Nat := (3 - k).toNat
      have hr : 4 ≤ r := by omega
      have hr1 : 1 ≤ r := by omega
      have hconnFin : Connected (graphAFin r hr1) :=
        graphIso_connected (isoA r hr1) (connectedA r hr1)
      refine ⟨6 * r, graphAFin r hr1, hconnFin, 3, r,
        graphIso_hasMultisetDim (isoA r hr1) (connectedA r hr1) hconnFin (hasMultisetDim_A r hr),
        graphIso_hasEdgeMultisetDim (isoA r hr1) (connectedA r hr1) hconnFin (hasEdgeMultisetDim_A r hr),
        ?_⟩
      omega
    · let r : Nat := (k + 3).toNat
      have hr : 4 ≤ r := by omega
      have hr2 : 2 ≤ r := by omega
      have hconnFin : Connected (graphBFin r hr2) :=
        graphIso_connected (isoB r hr2) (connectedB r hr)
      refine ⟨8 * r + 1, graphBFin r hr2, hconnFin, r, 3,
        graphIso_hasMultisetDim (isoB r hr2) (connectedB r hr) hconnFin (hasMultisetDim_B r hr),
        graphIso_hasEdgeMultisetDim (isoB r hr2) (connectedB r hr) hconnFin (hasEdgeMultisetDim_B r hr),
        ?_⟩
      omega

end MultisetEdgeDiff

#print axioms MultisetEdgeDiff.main_difference_realization
