/-
Four infinite families of finite simple graphs, and the seven AutoGraphForge statements they refute.
Lean 4.36.0, core library only. Written by an AI model (Claude Opus 5.5); not reviewed by a human.
Check with:  lean Families.lean   (the axiom reports at the end must not mention sorryAx)
The definitions Graph, Within, Burnable, degree, topSum and some lemmas are copied from Eulerian.lean.

CONVENTIONS. Burning is the covering form: balls of radius 0, …, T-1. "Planar" is replaced by the stronger
`Outerplanar`: the vertices can be placed on a line so that no two edges, drawn as arcs on one side, cross.
Outerplanar graphs are planar; that standard fact is NOT proved here.
NOT formalised: agreement of these definitions with the source software.
-/

structure Graph where
  V : Type
  [dec : DecidableEq V]
  vs : List V
  adj : V → V → Bool
  nodup : vs.Nodup
  complete : ∀ x, x ∈ vs
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

attribute [instance] Graph.dec

def IsLeast (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ j, P j → k ≤ j
def IsGreatest (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ j, P j → j ≤ k

namespace Graph
variable (G : Graph)

/-- There is a walk of length at most r from x to y. -/
inductive Within : Nat → G.V → G.V → Prop
  | refl (r : Nat) (x : G.V) : Within r x x
  | step {r : Nat} {x y z : G.V} : Within r x y → G.adj y z = true → Within (r + 1) x z

def Connected : Prop := ∀ x y : G.V, ∃ r, G.Within r x y
def degree (x : G.V) : Nat := (G.vs.filter (G.adj x)).length
def Eulerian : Prop := G.Connected ∧ ∀ x, G.degree x % 2 = 0
def K4Free : Prop := ∀ w x y z, G.adj w x = true → G.adj w y = true → G.adj w z = true →
  G.adj x y = true → G.adj x z = true → G.adj y z = true → False
def ClawFree : Prop := ∀ x a b c, G.adj x a = true → G.adj x b = true → G.adj x c = true →
  a ≠ b → a ≠ c → b ≠ c → G.adj a b = true ∨ G.adj a c = true ∨ G.adj b c = true
/-- Every cycle c 0, …, c (n-1) of length n ≥ 4 has a chord. -/
def Chordal : Prop := ∀ (n : Nat) (c : Nat → G.V), 4 ≤ n →
  (∀ i j, i < n → j < n → c i = c j → i = j) → (∀ i, i < n → G.adj (c i) (c ((i + 1) % n)) = true) →
  ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ j ≠ (i + 1) % n ∧ i ≠ (j + 1) % n ∧ G.adj (c i) (c j) = true
def Outerplanar : Prop := ∃ pos : G.V → Nat, (∀ x y, pos x = pos y → x = y) ∧
  ∀ a b c d, G.adj a b = true → G.adj c d = true → ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d)

/-- The graph burns within T rounds: fires of radius 0, …, T-1 cover every vertex. -/
def Burnable (T : Nat) : Prop := ∃ c : Fin T → G.V, ∀ y : G.V, ∃ j : Fin T, G.Within j.val (c j) y
def IsBurning (k : Nat) : Prop := IsLeast G.Burnable k

/-- The sum of the k largest degrees. -/
def topSum (k : Nat) : Nat := (((G.vs.map G.degree).mergeSort (fun a b => decide (b ≤ a))).take k).sum
def IsSubTotal (k : Nat) : Prop := IsLeast (fun t => G.vs.length ≤ G.topSum t) k

def IsTotalDom (k : Nat) : Prop :=
  IsLeast (fun t => ∃ S : List G.V, S.Nodup ∧ S.length = t ∧ ∀ v, ∃ u ∈ S, G.adj v u = true) k

/-- Vertices that end up blue when the vertices of S start blue and a blue vertex whose
    neighbours are all blue except w turns w blue. -/
inductive Forced (S : List G.V) : G.V → Prop
  | start {v : G.V} : v ∈ S → Forced S v
  | force {v w : G.V} : Forced S v → G.adj v w = true →
      (∀ u, G.adj v u = true → u ≠ w → Forced S u) → Forced S w
def Forcing (S : List G.V) : Prop := ∀ v, G.Forced S v

/-- A walk from x to y all of whose vertices lie in S. -/
inductive Inside (S : List G.V) : G.V → G.V → Prop
  | refl {x : G.V} : x ∈ S → Inside S x x
  | step {x y z : G.V} : Inside S x y → G.adj y z = true → z ∈ S → Inside S x z

def IsTotalForcing (k : Nat) : Prop := IsLeast (fun t => ∃ S : List G.V, S.Nodup ∧ S.length = t ∧
  (∀ v ∈ S, ∃ u ∈ S, G.adj v u = true) ∧ G.Forcing S) k
def IsConnForcing (k : Nat) : Prop := IsLeast (fun t => ∃ S : List G.V, S.Nodup ∧ S.length = t ∧
  (∀ x ∈ S, ∀ y ∈ S, G.Inside S x y) ∧ G.Forcing S) k

def IsRoman (k : Nat) : Prop := IsLeast (fun t => ∃ f : G.V → Nat, (∀ v, f v ≤ 2) ∧
  (∀ v, f v = 0 → ∃ u, G.adj v u = true ∧ f u = 2) ∧ (G.vs.map f).sum = t) k
def IsDist (x y : G.V) (d : Nat) : Prop := IsLeast (fun r => G.Within r x y) d
def IsTriameter (k : Nat) : Prop := IsGreatest (fun t => ∃ x y z d e f, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  G.IsDist x y d ∧ G.IsDist y z e ∧ G.IsDist x z f ∧ t = d + e + f) k

/-! ### General lemmas -/

theorem exists_least (P : Nat → Prop) (n : Nat) (h : P n) : ∃ k, IsLeast P k := by
  have : ∀ m, (∃ k, k < m ∧ P k) → ∃ k, IsLeast P k := by
    intro m
    induction m with
    | zero => rintro ⟨k, hk, _⟩; omega
    | succ m ih =>
      rintro ⟨k, hk, pk⟩
      by_cases low : ∃ k, k < m ∧ P k
      · exact ih low
      · refine ⟨k, pk, fun j pj => ?_⟩
        by_cases jm : j < m
        · exact absurd ⟨j, jm, pj⟩ low
        · omega
  exact this (n + 1) ⟨n, by omega, h⟩

theorem exists_greatest (P : Nat → Prop) (n B : Nat) (h : P n) (bd : ∀ j, P j → j ≤ B) :
    ∃ k, IsGreatest P k := by
  obtain ⟨k, hk, low⟩ := exists_least (fun k => ∀ j, P j → j ≤ k) B bd
  refine ⟨k, ?_, hk⟩
  apply Classical.byContradiction
  intro no
  by_cases z : k = 0
  · have := hk n h
    have e : n = k := by omega
    exact no (e ▸ h)
  · have := low (k - 1) (fun j pj => by
      have a := hk j pj
      have b : j ≠ k := fun e => no (e ▸ pj)
      omega)
    omega

theorem length_le_of_subset {α : Type} [DecidableEq α] (l S : List α) (nd : l.Nodup)
    (h : ∀ x ∈ l, x ∈ S) : l.length ≤ S.length := by
  induction l generalizing S with
  | nil => simp
  | cons a l ih =>
    have nd' := List.nodup_cons.mp nd
    have aS := h a (by simp)
    have := ih (S.erase a) nd'.2 (fun x hx => by
      have ne : x ≠ a := fun e => nd'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (h x (by simp [hx])))
    rw [List.length_erase_of_mem aS] at this
    have : 0 < S.length := List.length_pos_of_mem aS
    simp
    omega

theorem nodup_map {α β : Type} (f : α → β) (inj : ∀ x y, f x = f y → x = y) (l : List α) (nd : l.Nodup) :
    (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact nd.imp fun h e => h (inj _ _ e)

theorem degree_eq (x : G.V) (N : List G.V) (nd : N.Nodup) (h : ∀ y, G.adj x y = true ↔ y ∈ N) :
    G.degree x = N.length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (G.nodup.filter _) nd]
  intro y
  simp [List.mem_filter, G.complete y, h y]

theorem within_mono {r : Nat} {x y : G.V} (w : G.Within r x y) : G.Within (r + 1) x y := by
  induction w with
  | refl => exact .refl _ _
  | step _ e ih => exact .step ih e

theorem within_add {r : Nat} {x y : G.V} (w : G.Within r x y) (n : Nat) : G.Within (r + n) x y := by
  induction n with
  | zero => exact w
  | succ n ih => exact G.within_mono ih

theorem within_trans {r s : Nat} {x y z : G.V} (a : G.Within r x y) (b : G.Within s y z) :
    G.Within (r + s) x z := by
  induction b with
  | refl => exact G.within_add a _
  | step _ e ih => exact .step (ih a) e

theorem within_symm {r : Nat} {x y : G.V} (a : G.Within r x y) : G.Within r y x := by
  induction a with
  | refl => exact .refl _ _
  | @step r x y z _ e ih =>
    have one : G.Within 1 z y := .step (.refl 0 _) (by rw [G.symm]; exact e)
    have := G.within_trans one ih
    rwa [Nat.add_comm] at this

theorem connected_of_rank (root : G.V) (rank : G.V → Nat)
    (h : ∀ x, x ≠ root → ∃ y, G.adj y x = true ∧ rank y < rank x) : G.Connected := by
  have reach : ∀ n x, rank x < n → ∃ r, G.Within r root x := by
    intro n
    induction n with
    | zero => intro x hx; omega
    | succ n ih =>
      intro x hx
      by_cases e : x = root
      · subst e; exact ⟨0, .refl _ _⟩
      · obtain ⟨y, ay, lt⟩ := h x e
        obtain ⟨r, w⟩ := ih y (by omega)
        exact ⟨r + 1, .step w ay⟩
  intro x y
  obtain ⟨r, a⟩ := reach (rank x + 1) x (by omega)
  obtain ⟨s, b⟩ := reach (rank y + 1) y (by omega)
  exact ⟨r + s, G.within_trans (G.within_symm a) b⟩

/-- If the neighbours of x of rank at least that of x always form a clique, the graph is chordal. -/
theorem chordal_of_rank (rank : G.V → Nat) (h : ∀ x y z, G.adj x y = true → G.adj x z = true → y ≠ z →
    rank x ≤ rank y → rank x ≤ rank z → G.adj y z = true) : G.Chordal := by
  intro n c hn inj cyc
  obtain ⟨k, ⟨i, hi, hk⟩, low⟩ := exists_least (fun k => ∃ i, i < n ∧ rank (c i) = k) (rank (c 0))
    ⟨0, by omega, rfl⟩
  have rk : ∀ j, j < n → rank (c i) ≤ rank (c j) := fun j hj => by
    have := low _ ⟨j, hj, rfl⟩
    omega
  have key : ∀ p s, p < n → s < n → p ≠ s → G.adj (c i) (c s) = true → G.adj (c p) (c i) = true →
      G.adj (c s) (c p) = true := fun p s hp hs ne a b =>
    h (c i) (c s) (c p) a (by rw [G.symm]; exact b) (fun e => ne (inj _ _ hs hp e).symm) (rk s hs) (rk p hp)
  by_cases h0 : i = 0
  · subst h0
    have a := cyc 0 (by omega)
    have b := cyc (n - 1) (by omega)
    rw [Nat.mod_eq_of_lt (show 0 + 1 < n by omega)] at a
    rw [show n - 1 + 1 = n by omega, Nat.mod_self] at b
    refine ⟨1, n - 1, by omega, by omega, by omega, ?_, ?_, key (n - 1) 1 (by omega) (by omega) (by omega) a b⟩
    · rw [Nat.mod_eq_of_lt (show 1 + 1 < n by omega)]; omega
    · rw [show n - 1 + 1 = n by omega, Nat.mod_self]; omega
  · have b := cyc (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi] at b
    have a := cyc i hi
    by_cases hl : i + 1 = n
    · rw [hl, Nat.mod_self] at a
      refine ⟨0, i - 1, by omega, by omega, by omega, ?_, ?_, key (i - 1) 0 (by omega) (by omega) (by omega) a b⟩
      · rw [Nat.mod_eq_of_lt (show 0 + 1 < n by omega)]; omega
      · rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]; omega
    · rw [Nat.mod_eq_of_lt (show i + 1 < n by omega)] at a
      refine ⟨i + 1, i - 1, by omega, by omega, by omega, ?_, ?_, key (i - 1) (i + 1) (by omega) (by omega) (by omega) a b⟩
      · by_cases h2 : i + 2 = n
        · rw [show i + 1 + 1 = n by omega, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (show i + 1 + 1 < n by omega)]; omega
      · rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]; omega

theorem mem_of_sum_le (l : List Nat) (D : Nat) (h : ∀ x ∈ l, x ≤ D) (k : Nat) : (l.take k).sum ≤ k * D := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih (fun x hx => h x (by simp [hx])) k
      have := h a (by simp)
      simp [Nat.succ_mul]
      omega

theorem topSum_le (D : Nat) (h : ∀ x, G.degree x ≤ D) (k : Nat) : G.topSum k ≤ k * D := by
  apply mem_of_sum_le
  intro d hd
  rw [(List.mergeSort_perm _ _).mem_iff] at hd
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
  exact h x

theorem length_le_sum (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    simp
    omega

theorem subTotal_exists (h : ∀ x, 1 ≤ G.degree x) : ∃ k, G.IsSubTotal k := by
  apply exists_least _ G.vs.length
  have p := List.mergeSort_perm (G.vs.map G.degree) (fun a b => decide (b ≤ a))
  have len : ((G.vs.map G.degree).mergeSort (fun a b => decide (b ≤ a))).length = G.vs.length := by
    rw [p.length_eq, List.length_map]
  show G.vs.length ≤ (List.take G.vs.length _).sum
  rw [List.take_of_length_le (by omega), ← len]
  apply length_le_sum
  intro d hd
  rw [p.mem_iff] at hd
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
  exact h x

theorem burning_three (u : G.V) (h : ∀ y, G.Within 2 u y) : ∃ b, G.IsBurning b ∧ b ≤ 3 := by
  have b3 : G.Burnable 3 := ⟨fun _ => u, fun y => ⟨2, h y⟩⟩
  obtain ⟨b, hb⟩ := exists_least _ 3 b3
  exact ⟨b, hb, hb.2 3 b3⟩

theorem clawFree_of_two_cliques (side : G.V → G.V → Bool)
    (h : ∀ x a b, G.adj x a = true → G.adj x b = true → a ≠ b → side x a = side x b → G.adj a b = true) :
    G.ClawFree := by
  intro x a b c ha hb hc ab ac bc
  have : side x a = side x b ∨ side x a = side x c ∨ side x b = side x c := by
    cases side x a <;> cases side x b <;> cases side x c <;> simp
  rcases this with e | e | e
  · exact Or.inl (h x a b ha hb ab e)
  · exact Or.inr (Or.inl (h x a c ha hc ac e))
  · exact Or.inr (Or.inr (h x b c hb hc bc e))

theorem least_unique {P : Nat → Prop} {a b : Nat} (ha : IsLeast P a) (hb : IsLeast P b) : a = b := by
  have := ha.2 b hb.1
  have := hb.2 a ha.1
  omega

end Graph

/-! ### F1: a cycle of length 2(n+1) with a triangle glued at two antipodal vertices u and v -/

namespace F1

inductive V (n : Nat)
  | u
  | x
  | y
  | v
  | x'
  | y'
  | p (i : Fin n)   -- one side of the cycle, from u to v
  | q (i : Fin n)   -- the other side
  deriving DecidableEq

variable {n : Nat}

def edge (n : Nat) : V n → V n → Bool
  | .u, .x => true
  | .u, .y => true
  | .x, .y => true
  | .v, .x' => true
  | .v, .y' => true
  | .x', .y' => true
  | .u, .p i => i.val == 0
  | .u, .q i => i.val == 0
  | .p i, .p j => j.val == i.val + 1
  | .q i, .q j => j.val == i.val + 1
  | .p i, .v => i.val + 1 == n
  | .q i, .v => i.val + 1 == n
  | _, _ => false

def adj (a b : V n) : Bool := edge n a b || edge n b a

def verts (n : Nat) : List (V n) :=
  [.u, .x, .y, .v, .x', .y'] ++ (List.finRange n).map .p ++ (List.finRange n).map .q

theorem verts_nodup : (verts n).Nodup := by
  have hp := Graph.nodup_map (V.p (n := n)) (fun _ _ => V.p.inj) _ (List.nodup_finRange n)
  have hq := Graph.nodup_map (V.q (n := n)) (fun _ _ => V.q.inj) _ (List.nodup_finRange n)
  simp [verts, List.nodup_append, hp, hq]

def G (n : Nat) : Graph where
  V := V n
  vs := verts n
  adj := adj
  nodup := verts_nodup
  complete a := by cases a <;> simp [verts]
  symm a b := Bool.or_comm _ _
  loopless a := by cases a <;> simp [adj, edge]

theorem length_verts : (G n).vs.length = 2 * n + 6 := by
  show (verts n).length = _
  simp [verts]; omega

def before (f : Fin n → V n) (i : Fin n) : V n := if h : i.val = 0 then .u else f ⟨i.val - 1, by omega⟩
def after (f : Fin n → V n) (i : Fin n) : V n := if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else .v

def nbrs (h : 0 < n) : V n → List (V n)
  | .u => [.x, .y, .p ⟨0, h⟩, .q ⟨0, h⟩]
  | .x => [.u, .y]
  | .y => [.u, .x]
  | .v => [.x', .y', .p ⟨n - 1, by omega⟩, .q ⟨n - 1, by omega⟩]
  | .x' => [.v, .y']
  | .y' => [.v, .x']
  | .p i => [before .p i, after .p i]
  | .q i => [before .q i, after .q i]

theorem mem_nbrs (h : 0 < n) (a b : V n) : adj a b = true ↔ b ∈ nbrs h a := by
  cases a <;> cases b <;> simp [adj, edge, nbrs, before, after, Fin.ext_iff] <;> (repeat' split) <;>
    (try simp [Fin.ext_iff]) <;> (try omega)

theorem nbrs_nodup (h : 0 < n) (a : V n) : (nbrs h a).Nodup := by
  cases a <;> simp [nbrs, before, after] <;> (repeat' split) <;> simp [Fin.ext_iff] <;> omega

theorem degree_eq (h : 0 < n) (a : V n) : (G n).degree a = (nbrs h a).length :=
  (G n).degree_eq a _ (nbrs_nodup h a) (mem_nbrs h a)

theorem connected (h : 0 < n) : (G n).Connected := by
  let rank : V n → Nat := fun a => match a with
    | .u => 0 | .x => 1 | .y => 1 | .p i => i.val + 1 | .q i => i.val + 1 | .v => n + 1 | .x' => n + 2 | .y' => n + 2
  apply (G n).connected_of_rank V.u rank
  intro a ha
  change V n at a
  have go : ∃ b : V n, adj b a = true ∧ rank b < rank a := by
    cases a with
    | u => exact absurd rfl ha
    | x => exact ⟨.u, by simp [adj, edge], by simp [rank]⟩
    | y => exact ⟨.u, by simp [adj, edge], by simp [rank]⟩
    | v => exact ⟨.p ⟨n - 1, by omega⟩, by simp [adj, edge]; omega, by simp [rank]; omega⟩
    | x' => exact ⟨.v, by simp [adj, edge], by simp [rank]⟩
    | y' => exact ⟨.v, by simp [adj, edge], by simp [rank]⟩
    | p i =>
      by_cases e : i.val = 0
      · exact ⟨.u, by simp [adj, edge, e], by simp [rank]⟩
      · exact ⟨.p ⟨i.val - 1, by omega⟩, by simp [adj, edge]; omega, by simp [rank]; omega⟩
    | q i =>
      by_cases e : i.val = 0
      · exact ⟨.u, by simp [adj, edge, e], by simp [rank]⟩
      · exact ⟨.q ⟨i.val - 1, by omega⟩, by simp [adj, edge]; omega, by simp [rank]; omega⟩
  exact go

theorem eulerian (h : 0 < n) : (G n).Eulerian := by
  refine ⟨connected h, fun a => ?_⟩
  change V n at a
  rw [degree_eq h]
  cases a <;> simp [nbrs]

/-- Going around the outside. -/
def pos : V n → Nat
  | .u => 0
  | .x => 1
  | .y => 2
  | .p i => i.val + 3
  | .v => n + 3
  | .x' => n + 4
  | .y' => n + 5
  | .q i => 2 * n + 5 - i.val

theorem pos_inj (a b : V n) (e : pos a = pos b) : a = b := by
  cases a <;> cases b <;> simp [pos] at e ⊢ <;> first | omega | (apply Fin.ext; omega)

/-- An edge joins consecutive positions or is one of five longer arcs. -/
theorem shape (a b : V n) (h : adj a b = true) (lt : pos a < pos b) :
    pos b = pos a + 1 ∨ (pos a = 0 ∧ pos b = 2) ∨ (pos a = 0 ∧ pos b = 3) ∨
    (pos a = n + 3 ∧ pos b = n + 5) ∨ (pos a = n + 3 ∧ pos b = n + 6) ∨ (pos a = 0 ∧ pos b = 2 * n + 5) := by
  cases a <;> cases b <;> simp [adj, edge, pos] at h lt ⊢ <;> omega

theorem no_cross (h : 0 < n) (a b c d : V n) (h1 : adj a b = true) (h2 : adj c d = true) :
    ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d) := by
  rintro ⟨l1, l2, l3⟩
  have s1 := shape a b h1 (by omega)
  have s2 := shape c d h2 (by omega)
  omega

theorem outerplanar (h : 0 < n) : (G n).Outerplanar := ⟨pos, pos_inj, no_cross h⟩

theorem k4Free : (G n).K4Free := by
  intro a b c d h1 h2 h3 h4 h5 h6
  change V n at a b c d
  change adj a b = true at h1
  change adj a c = true at h2
  change adj a d = true at h3
  change adj b c = true at h4
  change adj b d = true at h5
  change adj c d = true at h6
  cases a <;> cases b <;> simp [adj, edge] at h1 <;> cases c <;> simp [adj, edge] at h2 h4 <;> (try omega) <;>
    cases d <;> simp [adj, edge] at h3 h5 h6 <;> omega

/-- Twin vertices: a forcing set must contain x or y. -/
theorem twin (S : List (V n)) (a b : V n) (ne : a ≠ b)
    (tw : ∀ c, c ≠ a → c ≠ b → adj c a = true → adj c b = true)
    (tw' : ∀ c, c ≠ a → c ≠ b → adj c b = true → adj c a = true) (hS : (G n).Forcing S) : a ∈ S ∨ b ∈ S := by
  apply Classical.byContradiction
  intro no
  have key : ∀ c, (G n).Forced S c → c ≠ a ∧ c ≠ b := by
    intro c hc
    induction hc with
    | start m => exact ⟨fun e => no (Or.inl (e ▸ m)), fun e => no (Or.inr (e ▸ m))⟩
    | force hv e _ ihv ihu =>
      refine ⟨fun eq => ?_, fun eq => ?_⟩
      · subst eq
        exact (ihu b (tw _ ihv.1 ihv.2 e) (fun k => ne k.symm)).2 rfl
      · subst eq
        exact (ihu a (tw' _ ihv.1 ihv.2 e) ne).1 rfl
  exact (key a (hS a)).1 rfl

theorem twin_xy (S : List (V n)) (hS : (G n).Forcing S) : V.x ∈ S ∨ V.y ∈ S := by
  apply twin S .x .y (by simp) _ _ hS <;> intro c h1 h2 h <;> cases c <;> simp [adj, edge] at h h1 h2 ⊢
theorem twin_xy' (S : List (V n)) (hS : (G n).Forcing S) : V.x' ∈ S ∨ V.y' ∈ S := by
  apply twin S .x' .y' (by simp) _ _ hS <;> intro c h1 h2 h <;> cases c <;> simp [adj, edge] at h h1 h2 ⊢

def ht : V n → Nat
  | .x => 0
  | .y => 0
  | .u => 1
  | .p i => i.val + 2
  | .q i => i.val + 2
  | .v => n + 2
  | .x' => n + 3
  | .y' => n + 3

theorem lip (a b : V n) (h : adj a b = true) : ht b ≤ ht a + 1 := by
  cases a <;> cases b <;> simp [adj, edge, ht] at h ⊢ <;> omega

/-- A walk inside S passes through every height between its ends. -/
theorem heights (S : List (G n).V) {a b : (G n).V} (w : (G n).Inside S a b) (i : Nat)
    (h1 : ht (n := n) a ≤ i) (h2 : i ≤ ht (n := n) b) : ∃ c ∈ S, ht (n := n) c = i := by
  induction w with
  | refl m => exact ⟨_, m, by omega⟩
  | @step t z w e m ih =>
    by_cases e2 : i = ht (n := n) z
    · exact ⟨z, m, e2.symm⟩
    · have := lip _ _ e
      exact ih (by omega)

theorem conn_ge (k : Nat) (hk : (G n).IsConnForcing k) : n + 4 ≤ k := by
  obtain ⟨⟨S, _, len, con, forc⟩, _⟩ := hk
  change List (V n) at S
  have a : ∃ a ∈ S, ht a = 0 := by
    rcases twin_xy S forc with h | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  have b : ∃ b ∈ S, ht b = n + 3 := by
    rcases twin_xy' S forc with h | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨a, aS, ha⟩ := a
  obtain ⟨b, bS, hb⟩ := b
  have sub := Graph.length_le_of_subset (List.range (n + 4)) (S.map ht) List.nodup_range (fun i hi => by
    have := List.mem_range.mp hi
    obtain ⟨c, cS, hc⟩ := heights S (con a aS b bS) i (by omega) (by omega)
    exact List.mem_map.mpr ⟨c, cS, hc⟩)
  simp at sub
  exact len ▸ sub

theorem conn_exists (h : 0 < n) : ∃ k, (G n).IsConnForcing k := by
  apply Graph.exists_least _ (G n).vs.length
  refine ⟨(G n).vs, (G n).nodup, rfl, fun a _ b _ => ?_, fun a => .start ((G n).complete a)⟩
  obtain ⟨r, w⟩ := connected h a b
  induction w with
  | refl => exact .refl ((G n).complete _)
  | step _ e ih => exact .step (ih ((G n).complete _) ((G n).complete _)) e ((G n).complete _)

def seed (h : 0 < n) : List (V n) := [.x', .y', .u, .p ⟨0, h⟩, .x]

theorem seed_forcing (h : 0 < n) : (G n).Forcing (seed h) := by
  have st : ∀ a, a ∈ seed h → (G n).Forced (seed h) a := fun a m => .start m
  have fo : ∀ a b : V n, (G n).Forced (seed h) a → adj a b = true →
      (∀ c, c ∈ nbrs h a → c ≠ b → (G n).Forced (seed h) c) → (G n).Forced (seed h) b :=
    fun a b ha e hc => .force ha e (fun c hac => hc c ((mem_nbrs h a c).mp hac))
  have hu := st .u (by simp [seed])
  have hx := st .x (by simp [seed])
  have hx' := st .x' (by simp [seed])
  have hy' := st .y' (by simp [seed])
  have hp0 := st (.p ⟨0, h⟩) (by simp [seed])
  have hy : (G n).Forced (seed h) V.y := fo .x .y hx (by simp [adj, edge]) (fun c m ne => by
    simp [nbrs] at m
    rcases m with rfl | rfl
    · exact hu
    · exact absurd rfl ne)
  have hv : (G n).Forced (seed h) V.v := fo .x' .v hx' (by simp [adj, edge]) (fun c m ne => by
    simp [nbrs] at m
    rcases m with rfl | rfl
    · exact absurd rfl ne
    · exact hy')
  have hq0 : (G n).Forced (seed h) (V.q ⟨0, h⟩) := fo .u _ hu (by simp [adj, edge]) (fun c m ne => by
    simp [nbrs] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hp0
    · exact absurd rfl ne)
  have side : ∀ f : Fin n → V n, (∀ i j : Fin n, j.val = i.val + 1 → adj (f i) (f j) = true) →
      (∀ i, nbrs h (f i) = [before f i, after f i]) → (G n).Forced (seed h) (f ⟨0, h⟩) →
      ∀ k, ∀ i : Fin n, i.val ≤ k → (G n).Forced (seed h) (f i) := by
    intro f fe fn f0 k
    induction k with
    | zero =>
      intro i hi
      have : i = ⟨0, h⟩ := Fin.ext (by simp; omega)
      rw [this]; exact f0
    | succ k ih =>
      intro i hi
      by_cases hk : i.val ≤ k
      · exact ih i hk
      · have lt := i.isLt
        refine fo (f ⟨k, by omega⟩) (f i) (ih _ (Nat.le_refl _)) (fe _ _ (by simp; omega)) (fun c m ne => ?_)
        rw [fn] at m
        simp at m
        rcases m with rfl | rfl
        · unfold before
          split
          · exact hu
          · exact ih _ (by simp)
        · exfalso
          apply ne
          unfold after
          have : k + 1 < n := by omega
          simp [this]
          congr 1
          exact Fin.ext (by simp; omega)
  intro a
  change V n at a
  cases a with
  | u => exact hu
  | x => exact hx
  | y => exact hy
  | v => exact hv
  | x' => exact hx'
  | y' => exact hy'
  | p i => exact side .p (fun i j e => by simp [adj, edge, e]) (fun _ => rfl) hp0 n i (by omega)
  | q i => exact side .q (fun i j e => by simp [adj, edge, e]) (fun _ => rfl) hq0 n i (by omega)

theorem total_le (h : 0 < n) : ∃ k, (G n).IsTotalForcing k ∧ k ≤ 5 := by
  let P : Nat → Prop := fun t => ∃ S : List (G n).V, S.Nodup ∧ S.length = t ∧
    (∀ a ∈ S, ∃ b ∈ S, (G n).adj a b = true) ∧ (G n).Forcing S
  have ok : P 5 := by
    refine ⟨seed h, (by simp [seed] : (seed h).Nodup), rfl, ?_, seed_forcing h⟩
    intro a m
    change V n at a
    have m' : a ∈ seed h := m
    simp [seed] at m'
    rcases m' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨V.y', show V.y' ∈ seed h by simp [seed], show adj (V.x' : V n) V.y' = true by simp [adj, edge]⟩
    · exact ⟨V.x', show V.x' ∈ seed h by simp [seed], show adj (V.y' : V n) V.x' = true by simp [adj, edge]⟩
    · exact ⟨V.x, show V.x ∈ seed h by simp [seed], show adj (V.u : V n) V.x = true by simp [adj, edge]⟩
    · exact ⟨V.u, show V.u ∈ seed h by simp [seed], show adj (V.p ⟨0, h⟩ : V n) V.u = true by simp [adj, edge]⟩
    · exact ⟨V.u, show V.u ∈ seed h by simp [seed], show adj (V.x : V n) V.u = true by simp [adj, edge]⟩
  obtain ⟨k, hk⟩ := Graph.exists_least P 5 ok
  exact ⟨k, hk, hk.2 5 ok⟩

end F1

/-! ### F2: a complete graph on m vertices with a leaf at every vertex -/

namespace F2

inductive V (m : Nat)
  | u (i : Fin m)
  | p (i : Fin m)
  deriving DecidableEq

variable {m : Nat}

def adj : V m → V m → Bool
  | .u i, .u j => decide (i ≠ j)
  | .u i, .p j => decide (i = j)
  | .p i, .u j => decide (i = j)
  | .p _, .p _ => false

def verts (m : Nat) : List (V m) := (List.finRange m).map .u ++ (List.finRange m).map .p

def G (m : Nat) : Graph where
  V := V m
  vs := verts m
  adj := adj
  nodup := by
    have hu := Graph.nodup_map (V.u (m := m)) (fun _ _ => V.u.inj) _ (List.nodup_finRange m)
    have hp := Graph.nodup_map (V.p (m := m)) (fun _ _ => V.p.inj) _ (List.nodup_finRange m)
    simp [verts, List.nodup_append, hu, hp]
  complete x := by cases x <;> simp [verts]
  symm x y := by cases x <;> cases y <;> simp [adj, eq_comm]
  loopless x := by cases x <;> simp [adj]

theorem length_verts : (G m).vs.length = 2 * m := by
  show (verts m).length = _
  simp [verts]; omega

theorem near (i : Fin m) (y : V m) : (G m).Within 2 (V.u i) y := by
  have one : ∀ j, (G m).Within 1 (V.u i) (V.u j : V m) := by
    intro j
    by_cases e : i = j
    · subst e; exact .refl _ _
    · exact .step (.refl 0 _) (show adj (V.u i) (V.u j) = true by simp [adj, e])
  cases y with
  | u j => exact (G m).within_mono (one j)
  | p j => exact .step (one j) (show adj (V.u j) (V.p j) = true by simp [adj])

theorem connected (h : 0 < m) : (G m).Connected := fun x y =>
  ⟨4, (G m).within_trans ((G m).within_symm (near ⟨0, h⟩ x)) (near ⟨0, h⟩ y)⟩

theorem val_ne {i j : Fin m} (h : (V.u i : V m) ≠ V.u j) : ¬ i = j := fun e => h (congrArg V.u e)
theorem val_ne' {i j : Fin m} (h : (V.p i : V m) ≠ V.p j) : ¬ i = j := fun e => h (congrArg V.p e)

theorem clique {x y z : V m} (a : adj x y = true) (b : adj x z = true) (ne : y ≠ z)
    (s : (∃ i j, y = .u i ∧ z = .u j) ∨ (∃ i j, y = .p i ∧ z = .p j)) : adj y z = true := by
  rcases s with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · simp [adj, val_ne ne]
  · cases x with
    | u k => simp [adj] at a b; exact absurd (a.symm.trans b) (val_ne' ne)
    | p k => simp [adj] at a

theorem chordal : (G m).Chordal := by
  apply (G m).chordal_of_rank (fun x => match x with | .u _ => 1 | .p _ => 0)
  intro x y z a b ne r s
  change V m at x y z
  change adj x y = true at a
  change adj x z = true at b
  cases y with
  | u i =>
    cases z with
    | u j => exact clique a b ne (Or.inl ⟨i, j, rfl, rfl⟩)
    | p j => cases x <;> simp [adj] at a b s
  | p i =>
    cases z with
    | p j => exact clique a b ne (Or.inr ⟨i, j, rfl, rfl⟩)
    | u j => cases x <;> simp [adj] at a b r

theorem clawFree : (G m).ClawFree := by
  apply (G m).clawFree_of_two_cliques (fun _ y => match y with | .u _ => true | .p _ => false)
  intro x y z a b ne e
  change V m at x y z
  change adj x y = true at a
  change adj x z = true at b
  cases y with
  | u i =>
    cases z with
    | u j => exact clique a b ne (Or.inl ⟨i, j, rfl, rfl⟩)
    | p j => simp at e
  | p i =>
    cases z with
    | p j => exact clique a b ne (Or.inr ⟨i, j, rfl, rfl⟩)
    | u j => simp at e

def hubs (m : Nat) : List (V m) := (List.finRange m).map .u
theorem hubs_nodup : (hubs m).Nodup :=
  Graph.nodup_map (V.u (m := m)) (fun _ _ => V.u.inj) _ (List.nodup_finRange m)
theorem hubs_length : (hubs m).length = m := by simp [hubs]
theorem mem_hubs (i : Fin m) : V.u i ∈ hubs m := by simp [hubs]

/-- The total domination number is exactly m. -/
theorem totalDom (h : 2 ≤ m) : (G m).IsTotalDom m := by
  refine ⟨⟨hubs m, hubs_nodup, hubs_length, ?_⟩, ?_⟩
  · intro v
    change V m at v
    cases v with
    | p i => exact ⟨V.u i, mem_hubs i, show adj (V.p i) (V.u i) = true by simp [adj]⟩
    | u i =>
      by_cases e : i.val = 0
      · exact ⟨V.u ⟨1, by omega⟩, mem_hubs _, show adj (V.u i) (V.u _) = true by simp [adj, Fin.ext_iff]; omega⟩
      · exact ⟨V.u ⟨0, by omega⟩, mem_hubs _, show adj (V.u i) (V.u _) = true by simp [adj, Fin.ext_iff]; omega⟩
  · rintro t ⟨S, _, len, dom⟩
    have sub := Graph.length_le_of_subset (α := V m) (hubs m) S hubs_nodup (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, wS, hw⟩ := dom (V.p i)
      change V m at w
      change adj (V.p i) w = true at hw
      cases w with
      | u j => simp [adj] at hw; subst hw; exact wS
      | p j => simp [adj] at hw)
    rw [hubs_length] at sub
    exact len ▸ sub

theorem burning (h : 0 < m) : ∃ b, (G m).IsBurning b ∧ b ≤ 3 := (G m).burning_three (V.u ⟨0, h⟩) (near _)

end F2

/-! ### F3: a complete graph on q vertices with t triangles at every vertex -/

namespace F3

inductive V (q t : Nat)
  | u (i : Fin q)
  | a (i : Fin q) (j : Fin t)
  | b (i : Fin q) (j : Fin t)
  deriving DecidableEq

variable {q t : Nat}

def adj : V q t → V q t → Bool
  | .u i, .u j => decide (i ≠ j)
  | .u i, .a k _ => decide (i = k)
  | .u i, .b k _ => decide (i = k)
  | .a k _, .u i => decide (i = k)
  | .b k _, .u i => decide (i = k)
  | .a i j, .b k l => decide (i = k ∧ j = l)
  | .b k l, .a i j => decide (i = k ∧ j = l)
  | _, _ => false

def pairs (q t : Nat) : List (Fin q × Fin t) :=
  (List.finRange q).flatMap fun i => (List.finRange t).map fun j => (i, j)

theorem pairs_length : (pairs q t).length = q * t := by
  simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate_nat]

theorem pairs_nodup : (pairs q t).Nodup := by
  rw [pairs, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun i _ => Graph.nodup_map _ (fun _ _ h => (Prod.mk.inj h).2) _ (List.nodup_finRange t), ?_⟩
  refine (List.nodup_finRange q).imp fun {i k} ne => ?_
  intro x hx y hy e
  simp at hx hy
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact ne (Prod.mk.inj e).1

def verts (q t : Nat) : List (V q t) :=
  (List.finRange q).map .u ++ (pairs q t).map (fun x => .a x.1 x.2) ++ (pairs q t).map (fun x => .b x.1 x.2)

def G (q t : Nat) : Graph where
  V := V q t
  vs := verts q t
  adj := adj
  nodup := by
    have hu := Graph.nodup_map (V.u (q := q) (t := t)) (fun _ _ => V.u.inj) _ (List.nodup_finRange q)
    have ha := Graph.nodup_map (fun x : Fin q × Fin t => V.a x.1 x.2)
      (fun x y h => Prod.ext (V.a.inj h).1 (V.a.inj h).2) _ pairs_nodup
    have hb := Graph.nodup_map (fun x : Fin q × Fin t => V.b x.1 x.2)
      (fun x y h => Prod.ext (V.b.inj h).1 (V.b.inj h).2) _ pairs_nodup
    rw [verts, List.nodup_append, List.nodup_append]
    refine ⟨⟨hu, ha, ?_⟩, hb, ?_⟩
    · intro x hx y hy e
      simp at hx hy
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, _, _, rfl⟩ := hy
      cases e
    · intro x hx y hy e
      simp at hx hy
      obtain ⟨_, _, _, rfl⟩ := hy
      rcases hx with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e
  complete x := by cases x <;> simp [verts, pairs]
  symm x y := by cases x <;> cases y <;> simp [adj, eq_comm]
  loopless x := by cases x <;> simp [adj]

theorem length_verts : (G q t).vs.length = q + 2 * (q * t) := by
  show (verts q t).length = _
  simp [verts, pairs_length]; omega

def nbrs : V q t → List (V q t)
  | .u i => ((List.finRange q).erase i).map .u ++ (List.finRange t).map (.a i) ++ (List.finRange t).map (.b i)
  | .a i j => [.u i, .b i j]
  | .b i j => [.u i, .a i j]

theorem nbrs_nodup (x : V q t) : (nbrs x).Nodup := by
  cases x with
  | u i =>
    have hu := Graph.nodup_map (V.u (q := q) (t := t)) (fun _ _ => V.u.inj) _ ((List.nodup_finRange q).erase i)
    have ha := Graph.nodup_map (V.a (q := q) (t := t) i) (fun _ _ h => (V.a.inj h).2) _ (List.nodup_finRange t)
    have hb := Graph.nodup_map (V.b (q := q) (t := t) i) (fun _ _ h => (V.b.inj h).2) _ (List.nodup_finRange t)
    rw [nbrs, List.nodup_append, List.nodup_append]
    refine ⟨⟨hu, ha, ?_⟩, hb, ?_⟩
    · intro x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases e
    · intro x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> cases e
  | a i j => simp [nbrs]
  | b i j => simp [nbrs]

theorem mem_erase_fin (i k : Fin q) : k ∈ (List.finRange q).erase i ↔ k ≠ i := by
  rw [List.Nodup.mem_erase_iff (List.nodup_finRange q)]; simp

theorem mem_nbrs (x y : V q t) : adj x y = true ↔ y ∈ nbrs x := by
  cases x <;> cases y <;> simp [adj, nbrs, mem_erase_fin] <;> grind

theorem degree_eq (x : V q t) : (G q t).degree x = (nbrs x).length :=
  (G q t).degree_eq x _ (nbrs_nodup x) (mem_nbrs x)

theorem degree_u (i : Fin q) : (G q t).degree (V.u i) = q - 1 + 2 * t := by
  rw [degree_eq]
  simp [nbrs]
  omega

theorem near (i : Fin q) (y : V q t) : (G q t).Within 2 (V.u i) y := by
  have one : ∀ j, (G q t).Within 1 (V.u i) (V.u j : V q t) := by
    intro j
    by_cases e : i = j
    · subst e; exact .refl _ _
    · exact .step (.refl 0 _) (show adj (V.u i : V q t) (V.u j) = true by simp [adj, e])
  cases y with
  | u j => exact (G q t).within_mono (one j)
  | a k j => exact .step (one k) (show adj (V.u k) (V.a k j) = true by simp [adj])
  | b k j => exact .step (one k) (show adj (V.u k) (V.b k j) = true by simp [adj])

theorem eulerian (h : 0 < q) (odd : q % 2 = 1) : (G q t).Eulerian := by
  refine ⟨fun x y => ⟨4, (G q t).within_trans ((G q t).within_symm (near ⟨0, h⟩ x)) (near ⟨0, h⟩ y)⟩, fun x => ?_⟩
  change V q t at x
  cases x with
  | u i => rw [degree_u]; omega
  | a i j => rw [degree_eq]; simp [nbrs]
  | b i j => rw [degree_eq]; simp [nbrs]

theorem chordal : (G q t).Chordal := by
  apply (G q t).chordal_of_rank (fun x => match x with | .u _ => 1 | .a _ _ => 0 | .b _ _ => 0)
  intro x y z a b ne r s
  change V q t at x y z
  change adj x y = true at a
  change adj x z = true at b
  change adj y z = true
  cases x with
  | u i =>
    cases y <;> cases z <;> simp [adj] at a b r s ⊢
    intro e
    exact ne (congrArg V.u e)
  | a i j =>
    rw [mem_nbrs] at a b
    simp [nbrs] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first | exact absurd rfl ne | simp [adj]
  | b i j =>
    rw [mem_nbrs] at a b
    simp [nbrs] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first | exact absurd rfl ne | simp [adj]

/-- Every sub-total domination number k satisfies q(1 + 2t) ≤ k(q - 1 + 2t). -/
theorem subTotal_ge (hq : 3 ≤ q) (k : Nat) (hk : (G q t).IsSubTotal k) : q + 2 * (q * t) ≤ k * (q - 1 + 2 * t) := by
  have top := (G q t).topSum_le (q - 1 + 2 * t) (fun x => by
    change V q t at x
    cases x with
    | u i => rw [degree_u]; exact Nat.le_refl _
    | a i j => rw [degree_eq]; simp [nbrs]; omega
    | b i j => rw [degree_eq]; simp [nbrs]; omega) k
  have := hk.1
  rw [length_verts] at this
  omega

theorem subTotal_exists (hq : 3 ≤ q) : ∃ k, (G q t).IsSubTotal k := by
  apply (G q t).subTotal_exists
  intro x
  change V q t at x
  cases x with
  | u i => rw [degree_u]; omega
  | a i j => rw [degree_eq]; simp [nbrs]
  | b i j => rw [degree_eq]; simp [nbrs]

theorem burning (h : 0 < q) : ∃ b, (G q t).IsBurning b ∧ b ≤ 3 := (G q t).burning_three (V.u ⟨0, h⟩) (near _)

end F3

/-! ### F4: three chains of c squares at a hub -/

namespace F4

inductive V (c : Nat)
  | h
  | a (k : Fin 3) (i : Fin c)
  | b (k : Fin 3) (i : Fin c)
  | j (k : Fin 3) (i : Fin c)   -- `j k i` is the joint closing square number i+1 of arm k
  deriving DecidableEq

variable {c : Nat}

def edge : V c → V c → Bool
  | .h, .a _ i => i.val == 0
  | .h, .b _ i => i.val == 0
  | .a k i, .j l p => decide (k = l ∧ i = p)
  | .b k i, .j l p => decide (k = l ∧ i = p)
  | .j l p, .a k i => decide (k = l ∧ i.val = p.val + 1)
  | .j l p, .b k i => decide (k = l ∧ i.val = p.val + 1)
  | _, _ => false

def adj (x y : V c) : Bool := edge x y || edge y x

def arm (c : Nat) (k : Fin 3) : List (V c) :=
  (List.finRange c).map (.a k) ++ (List.finRange c).map (.b k) ++ (List.finRange c).map (.j k)

def verts (c : Nat) : List (V c) := .h :: (arm c 0 ++ arm c 1 ++ arm c 2)

theorem mem_arm (k : Fin 3) (x : V c) :
    x ∈ arm c k ↔ ∃ i, x = .a k i ∨ x = .b k i ∨ x = .j k i := by
  cases x <;> simp [arm, eq_comm]

theorem arm_nodup (k : Fin 3) : (arm c k).Nodup := by
  have ha := Graph.nodup_map (V.a (c := c) k) (fun _ _ h => (V.a.inj h).2) _ (List.nodup_finRange c)
  have hb := Graph.nodup_map (V.b (c := c) k) (fun _ _ h => (V.b.inj h).2) _ (List.nodup_finRange c)
  have hj := Graph.nodup_map (V.j (c := c) k) (fun _ _ h => (V.j.inj h).2) _ (List.nodup_finRange c)
  rw [arm, List.nodup_append, List.nodup_append]
  refine ⟨⟨ha, hb, ?_⟩, hj, ?_⟩
  · intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases e
  · intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> cases e

theorem arm_disjoint (k l : Fin 3) (ne : k ≠ l) (x : V c) (hx : x ∈ arm c k) (hy : x ∈ arm c l) : False := by
  rw [mem_arm] at hx hy
  obtain ⟨i, hx⟩ := hx
  obtain ⟨p, hy⟩ := hy
  rcases hx with rfl | rfl | rfl <;> simp [ne] at hy

theorem verts_nodup : (verts c).Nodup := by
  have notin : ∀ k, V.h ∉ arm c k := fun k m => by
    rw [mem_arm] at m
    simp at m
  rw [verts, List.nodup_cons, List.nodup_append, List.nodup_append]
  refine ⟨by simp [notin], ⟨arm_nodup 0, arm_nodup 1, ?_⟩, arm_nodup 2, ?_⟩
  · intro x hx y hy e
    subst e
    exact arm_disjoint 0 1 (by decide) x hx hy
  · intro x hx y hy e
    subst e
    rcases List.mem_append.mp hx with m | m
    · exact arm_disjoint 0 2 (by decide) x m hy
    · exact arm_disjoint 1 2 (by decide) x m hy

theorem complete (x : V c) : x ∈ verts c := by
  have third : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  cases x with
  | h => simp [verts]
  | a k i => rcases third k with e | e | e <;> subst e <;> simp [verts, mem_arm]
  | b k i => rcases third k with e | e | e <;> subst e <;> simp [verts, mem_arm]
  | j k i => rcases third k with e | e | e <;> subst e <;> simp [verts, mem_arm]

def G (c : Nat) : Graph where
  V := V c
  vs := verts c
  adj := adj
  nodup := verts_nodup
  complete := complete
  symm x y := Bool.or_comm _ _
  loopless x := by cases x <;> simp [adj, edge]

theorem length_verts : (G c).vs.length = 9 * c + 1 := by
  show (verts c).length = _
  simp [verts, arm]; omega

def prev (k : Fin 3) (i : Fin c) : V c := if h : i.val = 0 then .h else .j k ⟨i.val - 1, by omega⟩

def nbrs (hc : 0 < c) : V c → List (V c)
  | .h => [.a 0 ⟨0, hc⟩, .a 1 ⟨0, hc⟩, .a 2 ⟨0, hc⟩, .b 0 ⟨0, hc⟩, .b 1 ⟨0, hc⟩, .b 2 ⟨0, hc⟩]
  | .a k i => [prev k i, .j k i]
  | .b k i => [prev k i, .j k i]
  | .j k i => [.a k i, .b k i] ++ (if h : i.val + 1 < c then [.a k ⟨i.val + 1, h⟩, .b k ⟨i.val + 1, h⟩] else [])

theorem mem_nbrs (hc : 0 < c) (x y : V c) : adj x y = true ↔ y ∈ nbrs hc x := by
  have third : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  cases x with
  | h =>
    cases y with
    | h => simp [adj, edge, nbrs]
    | a k i => rcases third k with e | e | e <;> subst e <;> simp [adj, edge, nbrs, Fin.ext_iff]
    | b k i => rcases third k with e | e | e <;> subst e <;> simp [adj, edge, nbrs, Fin.ext_iff]
    | j k i => simp [adj, edge, nbrs]
  | a k i =>
    by_cases h0 : i.val = 0 <;> cases y <;> simp [adj, edge, nbrs, prev, h0] <;> grind
  | b k i =>
    by_cases h0 : i.val = 0 <;> cases y <;> simp [adj, edge, nbrs, prev, h0] <;> grind
  | j k i =>
    by_cases h1 : i.val + 1 < c <;> cases y <;> simp [adj, edge, nbrs, h1] <;> grind

theorem nbrs_nodup (hc : 0 < c) (x : V c) : (nbrs hc x).Nodup := by
  cases x with
  | h => simp [nbrs]
  | a k i => simp only [nbrs, prev]; split <;> simp [Fin.ext_iff] <;> omega
  | b k i => simp only [nbrs, prev]; split <;> simp [Fin.ext_iff] <;> omega
  | j k i => simp only [nbrs]; split <;> simp [Fin.ext_iff]

theorem degree_eq (hc : 0 < c) (x : V c) : (G c).degree x = (nbrs hc x).length :=
  (G c).degree_eq x _ (nbrs_nodup hc x) (mem_nbrs hc x)

theorem connected : (G c).Connected := by
  let rank : V c → Nat := fun x => match x with
    | .h => 0 | .a _ i => 2 * i.val + 1 | .b _ i => 2 * i.val + 1 | .j _ i => 2 * i.val + 2
  apply (G c).connected_of_rank V.h rank
  intro x hx
  change V c at x
  have down : ∀ k i, ∃ y : V c, adj y (.a k i) = true ∧ adj y (.b k i) = true ∧ rank y < 2 * i.val + 1 := by
    intro k i
    by_cases e : i.val = 0
    · exact ⟨.h, by simp [adj, edge, e], by simp [adj, edge, e], by simp [rank]⟩
    · exact ⟨.j k ⟨i.val - 1, by omega⟩, by simp [adj, edge]; omega, by simp [adj, edge]; omega, by simp [rank]; omega⟩
  cases x with
  | h => exact absurd rfl hx
  | a k i => obtain ⟨y, e, _, lt⟩ := down k i; exact ⟨y, e, lt⟩
  | b k i => obtain ⟨y, _, e, lt⟩ := down k i; exact ⟨y, e, lt⟩
  | j k i =>
    exact ⟨V.a k i, show adj (V.a k i) (V.j k i) = true by simp [adj, edge],
      show 2 * i.val + 1 < 2 * i.val + 2 by omega⟩

theorem eulerian (hc : 0 < c) : (G c).Eulerian := by
  refine ⟨connected, fun x => ?_⟩
  change V c at x
  rw [degree_eq hc]
  cases x with
  | h => simp [nbrs]
  | a k i => simp [nbrs]
  | b k i => simp [nbrs]
  | j k i => simp only [nbrs]; split <;> simp

/-! Roman domination -/

theorem alt_sum (m : Nat) : ((List.range (2 * m)).map (fun i => if i % 2 = 1 then 2 else 1)).sum = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp [ih]
    omega

def label : V c → Nat
  | .h => 2
  | .a _ _ => 0
  | .b _ _ => 0
  | .j _ i => if i.val % 2 = 1 then 2 else 1

theorem arm_sum (m : Nat) (k : Fin 3) : ((arm (2 * m) k).map label).sum = 3 * m := by
  have e : (List.finRange (2 * m)).map (fun i => if i.val % 2 = 1 then 2 else 1) =
      (List.range (2 * m)).map (fun i => if i % 2 = 1 then 2 else 1) := by
    apply List.ext_getElem <;> simp
  have z : ∀ l : List (Fin (2 * m)), (l.map (fun _ => 0)).sum = 0 := by
    intro l; induction l <;> simp_all
  have e2 : ((List.finRange (2 * m)).map (label ∘ V.j k)).sum = 3 * m := by
    show ((List.finRange (2 * m)).map (fun i => if i.val % 2 = 1 then 2 else 1)).sum = _
    rw [e, alt_sum]
  have za : ((List.finRange (2 * m)).map (label ∘ V.a k)).sum = 0 := z _
  have zb : ((List.finRange (2 * m)).map (label ∘ V.b k)).sum = 0 := z _
  simp only [arm, List.map_append, List.map_map, List.sum_append, e2, za, zb]
  omega

theorem label_sum (m : Nat) : ((verts (2 * m)).map label).sum = 9 * m + 2 := by
  simp only [verts, List.map_cons, List.map_append, List.sum_cons, List.sum_append, arm_sum, label]
  omega

theorem roman (m : Nat) : ∃ k, (G (2 * m)).IsRoman k ∧ k ≤ 9 * m + 2 := by
  let P : Nat → Prop := fun t => ∃ f : (G (2 * m)).V → Nat, (∀ v, f v ≤ 2) ∧
    (∀ v, f v = 0 → ∃ u, (G (2 * m)).adj v u = true ∧ f u = 2) ∧ ((G (2 * m)).vs.map f).sum = t
  have fix : ∀ (k : Fin 3) (i : Fin (2 * m)), ∃ u : V (2 * m),
      adj (.a k i) u = true ∧ adj (.b k i) u = true ∧ label u = 2 := by
    intro k i
    by_cases e : i.val = 0
    · exact ⟨.h, by simp [adj, edge, e], by simp [adj, edge, e], rfl⟩
    by_cases o : i.val % 2 = 1
    · exact ⟨.j k i, by simp [adj, edge], by simp [adj, edge], by simp [label, o]⟩
    · exact ⟨.j k ⟨i.val - 1, by omega⟩, by simp [adj, edge]; omega, by simp [adj, edge]; omega,
        by simp [label]; omega⟩
  have ok : P (9 * m + 2) := by
    refine ⟨label, ?_, ?_, label_sum m⟩
    · intro v
      change V (2 * m) at v
      cases v <;> simp [label]
      split <;> omega
    · intro v hv
      change V (2 * m) at v
      cases v with
      | h => simp [label] at hv
      | a k i => obtain ⟨u, e, _, l⟩ := fix k i; exact ⟨u, e, l⟩
      | b k i => obtain ⟨u, _, e, l⟩ := fix k i; exact ⟨u, e, l⟩
      | j k i => simp [label] at hv; split at hv <;> omega
  obtain ⟨k, hk⟩ := Graph.exists_least P _ ok
  exact ⟨k, hk, hk.2 _ ok⟩

/-! Distances -/

/-- Distance from the hub, with arm k counted positive, arm l negative and the third arm 0. -/
def depth (k l : Fin 3) : V c → Int
  | .h => 0
  | .a s i => if s = k then 2 * i.val + 1 else if s = l then -(2 * i.val + 1) else 0
  | .b s i => if s = k then 2 * i.val + 1 else if s = l then -(2 * i.val + 1) else 0
  | .j s i => if s = k then 2 * i.val + 2 else if s = l then -(2 * i.val + 2) else 0

theorem lip (k l : Fin 3) (x y : V c) (h : edge x y = true) :
    depth k l y ≤ depth k l x + 1 ∧ depth k l x ≤ depth k l y + 1 := by
  cases x <;> cases y <;> simp [edge, depth] at h ⊢ <;> (try obtain ⟨rfl, h⟩ := h) <;> (try subst h) <;>
    (repeat' split) <;> omega

theorem walk (k l : Fin 3) {r : Nat} {x y : (G c).V} (w : (G c).Within r x y) :
    depth (c := c) k l x ≤ depth (c := c) k l y + r := by
  induction w with
  | refl => omega
  | @step r s y z _ e ih =>
    have : depth (c := c) k l y ≤ depth (c := c) k l z + 1 := by
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact (lip k l _ _ e).2
      · exact (lip k l _ _ e).1
    push_cast
    omega

theorem far (hc : 0 < c) (k l : Fin 3) (ne : k ≠ l) (d : Nat)
    (hd : (G c).IsDist (V.j k ⟨c - 1, by omega⟩) (V.j l ⟨c - 1, by omega⟩) d) : 4 * c ≤ d := by
  have := walk k l hd.1
  simp [depth, ne.symm] at this
  omega

theorem dist_exists (x y : (G c).V) : ∃ d, (G c).IsDist x y d := by
  obtain ⟨r, w⟩ := connected x y
  exact Graph.exists_least _ r w

/-- All distances are at most some bound. -/
theorem dist_bound : ∃ B, ∀ x y d, (G c).IsDist x y d → d ≤ B := by
  have bd : ∀ l : List (G c).V, ∃ B, ∀ y ∈ l, ∃ r, r ≤ B ∧ (G c).Within r V.h y := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons z l ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨r, w⟩ := connected V.h z
      refine ⟨B + r, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with e | e
      · subst e; exact ⟨r, by omega, w⟩
      · obtain ⟨s, hs, w'⟩ := hB y e
        exact ⟨s, by omega, w'⟩
  obtain ⟨B, hB⟩ := bd (G c).vs
  refine ⟨B + B, fun x y d hd => ?_⟩
  obtain ⟨r, hr, w⟩ := hB x ((G c).complete x)
  obtain ⟨s, hs, w'⟩ := hB y ((G c).complete y)
  have := hd.2 _ ((G c).within_trans ((G c).within_symm w) w')
  omega

theorem triameter (hc : 0 < c) : (∃ k, (G c).IsTriameter k) ∧ ∀ k, (G c).IsTriameter k → 12 * c ≤ k := by
  let e : Fin 3 → (G c).V := fun k => V.j k ⟨c - 1, by omega⟩
  have ne : ∀ k l, k ≠ l → e k ≠ e l := fun k l h q => h (V.j.inj q).1
  obtain ⟨d1, h1⟩ := dist_exists (e 0) (e 1)
  obtain ⟨d2, h2⟩ := dist_exists (e 1) (e 2)
  obtain ⟨d3, h3⟩ := dist_exists (e 0) (e 2)
  have f1 := far hc 0 1 (by decide) d1 h1
  have f2 := far hc 1 2 (by decide) d2 h2
  have f3 := far hc 0 2 (by decide) d3 h3
  let P : Nat → Prop := fun t => ∃ x y z d e f, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (G c).IsDist x y d ∧ (G c).IsDist y z e ∧ (G c).IsDist x z f ∧ t = d + e + f
  have ex : P (d1 + d2 + d3) := ⟨e 0, e 1, e 2, d1, d2, d3, ne 0 1 (by decide), ne 0 2 (by decide), ne 1 2 (by decide), h1, h2, h3, rfl⟩
  obtain ⟨B, hB⟩ := dist_bound (c := c)
  refine ⟨Graph.exists_greatest P (d1 + d2 + d3) (B + B + B) ex ?_, fun k hk => ?_⟩
  · rintro t ⟨x, y, z, p, q, r, _, _, _, hp, hq, hr, rfl⟩
    have := hB _ _ _ hp
    have := hB _ _ _ hq
    have := hB _ _ _ hr
    omega
  · have := hk.2 (d1 + d2 + d3) ex
    omega

end F4

/-! ### The seven refuted statements

Line numbers refer to AutoGraphForge's survivors_by_touch.txt. Each theorem exhibits a nontrivial graph in the stated
class, shows that the two numbers exist, and shows that their values violate the inequality. -/

theorem F1_facts (n : Nat) (h : 0 < n) : let G := F1.G n
    2 ≤ G.vs.length ∧ G.K4Free ∧ G.Eulerian ∧ G.Outerplanar ∧ (∃ c, G.IsConnForcing c) ∧ (∃ t, G.IsTotalForcing t) ∧
      (∀ c, G.IsConnForcing c → n + 4 ≤ c) ∧ ∀ t, G.IsTotalForcing t → t ≤ 5 := by
  intro G
  obtain ⟨t, ht, le⟩ := F1.total_le h
  refine ⟨?_, F1.k4Free, F1.eulerian h, F1.outerplanar h, F1.conn_exists h, ⟨t, ht⟩, F1.conn_ge, fun s hs => ?_⟩
  · have := F1.length_verts (n := n)
    show 2 ≤ (F1.G n).vs.length
    omega
  · have := Graph.least_unique hs ht
    omega

/-- Line 287, `3e2a11f8`: K4-free, Eulerian ⇒ connected forcing ≤ total forcing. FALSE. -/
theorem refutes_3e2a11f8 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.K4Free ∧ G.Eulerian ∧ (∃ c, G.IsConnForcing c) ∧
    (∃ t, G.IsTotalForcing t) ∧ ∀ c t, G.IsConnForcing c → G.IsTotalForcing t → ¬ c ≤ t := by
  obtain ⟨n, k, e, _, c, t, lo, hi⟩ := F1_facts 2 (by omega)
  exact ⟨_, n, k, e, c, t, fun c t hc ht => by have := lo c hc; have := hi t ht; omega⟩

/-- Line 360, `ee828d76`: Eulerian, planar ⇒ connected forcing ≤ total forcing. FALSE. -/
theorem refutes_ee828d76 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Eulerian ∧ G.Outerplanar ∧ (∃ c, G.IsConnForcing c) ∧
    (∃ t, G.IsTotalForcing t) ∧ ∀ c t, G.IsConnForcing c → G.IsTotalForcing t → ¬ c ≤ t := by
  obtain ⟨n, _, e, o, c, t, lo, hi⟩ := F1_facts 2 (by omega)
  exact ⟨_, n, e, o, c, t, fun c t hc ht => by have := lo c hc; have := hi t ht; omega⟩

/-- Line 1005, `656e5283`: Eulerian ⇒ connected forcing ≤ (5/4) total forcing - 1/2. FALSE. -/
theorem refutes_656e5283 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Eulerian ∧ (∃ c, G.IsConnForcing c) ∧
    (∃ t, G.IsTotalForcing t) ∧ ∀ c t : Nat, G.IsConnForcing c → G.IsTotalForcing t →
      ¬ 4 * (c : Int) ≤ 5 * (t : Int) - 2 := by
  obtain ⟨n, _, e, _, c, t, lo, hi⟩ := F1_facts 2 (by omega)
  exact ⟨_, n, e, c, t, fun c t hc ht => by have := lo c hc; have := hi t ht; omega⟩

/-- Line 436, `ca1db8c6`: planar ⇒ connected forcing ≤ 4 · total forcing - 6. FALSE. -/
theorem refutes_ca1db8c6 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Outerplanar ∧ (∃ c, G.IsConnForcing c) ∧
    (∃ t, G.IsTotalForcing t) ∧ ∀ c t : Nat, G.IsConnForcing c → G.IsTotalForcing t →
      ¬ (c : Int) ≤ 4 * (t : Int) - 6 := by
  obtain ⟨n, _, _, o, c, t, lo, hi⟩ := F1_facts 11 (by omega)
  exact ⟨_, n, o, c, t, fun c t hc ht => by have := lo c hc; have := hi t ht; omega⟩

theorem F2_facts (m : Nat) (h : 2 ≤ m) : let G := F2.G m
    2 ≤ G.vs.length ∧ G.Connected ∧ G.Chordal ∧ G.ClawFree ∧ (∃ t, G.IsTotalDom t) ∧ (∃ b, G.IsBurning b) ∧
      (∀ t, G.IsTotalDom t → t = m) ∧ ∀ b, G.IsBurning b → b ≤ 3 := by
  intro G
  obtain ⟨b, hb, le⟩ := F2.burning (m := m) (by omega)
  refine ⟨?_, F2.connected (by omega), F2.chordal, F2.clawFree, ⟨m, F2.totalDom h⟩, ⟨b, hb⟩,
    fun t ht => Graph.least_unique ht (F2.totalDom h), fun s hs => ?_⟩
  · have := F2.length_verts (m := m)
    show 2 ≤ (F2.G m).vs.length
    omega
  · have := Graph.least_unique hs hb
    omega

/-- Line 491, `522a38ec`: chordal, claw-free ⇒ total domination ≤ 4 · burning - 6. FALSE. -/
theorem refutes_522a38ec : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Connected ∧ G.Chordal ∧ G.ClawFree ∧
    (∃ t, G.IsTotalDom t) ∧ (∃ b, G.IsBurning b) ∧ ∀ t b : Nat, G.IsTotalDom t → G.IsBurning b →
      ¬ (t : Int) ≤ 4 * (b : Int) - 6 := by
  obtain ⟨n, co, ch, cf, t, b, et, hi⟩ := F2_facts 7 (by omega)
  exact ⟨_, n, co, ch, cf, t, b, fun t b ht hb => by have := et t ht; have := hi b hb; omega⟩

theorem F3_facts (q t : Nat) (hq : 3 ≤ q) (odd : q % 2 = 1) : let G := F3.G q t
    2 ≤ G.vs.length ∧ G.Chordal ∧ G.Eulerian ∧ (∃ k, G.IsSubTotal k) ∧ (∃ b, G.IsBurning b) ∧
      (∀ k, G.IsSubTotal k → q + 2 * (q * t) ≤ k * (q - 1 + 2 * t)) ∧ ∀ b, G.IsBurning b → b ≤ 3 := by
  intro G
  obtain ⟨b, hb, le⟩ := F3.burning (q := q) (t := t) (by omega)
  refine ⟨?_, F3.chordal, F3.eulerian (by omega) odd, F3.subTotal_exists hq, ⟨b, hb⟩, F3.subTotal_ge hq, fun s hs => ?_⟩
  · have := F3.length_verts (q := q) (t := t)
    show 2 ≤ (F3.G q t).vs.length
    omega
  · have := Graph.least_unique hs hb
    omega

/-- Line 599, `6caea784`: chordal, Eulerian ⇒ sub-total domination ≤ burning. FALSE. -/
theorem refutes_6caea784 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Chordal ∧ G.Eulerian ∧ (∃ k, G.IsSubTotal k) ∧
    (∃ b, G.IsBurning b) ∧ ∀ k b, G.IsSubTotal k → G.IsBurning b → ¬ k ≤ b := by
  obtain ⟨n, ch, e, k, b, lo, hi⟩ := F3_facts 5 2 (by omega) (by omega)
  exact ⟨_, n, ch, e, k, b, fun k b hk hb => by have := lo k hk; have := hi b hb; omega⟩

theorem F4_facts (m : Nat) (h : 0 < m) : let G := F4.G (2 * m)
    2 ≤ G.vs.length ∧ G.Eulerian ∧ (∃ t, G.IsTriameter t) ∧ (∃ r, G.IsRoman r) ∧
      (∀ t, G.IsTriameter t → 24 * m ≤ t) ∧ ∀ r, G.IsRoman r → r ≤ 9 * m + 2 := by
  intro G
  obtain ⟨r, hr, le⟩ := F4.roman m
  have tr := F4.triameter (c := 2 * m) (by omega)
  refine ⟨?_, F4.eulerian (by omega), tr.1, ⟨r, hr⟩, fun t ht => ?_, fun s hs => ?_⟩
  · have := F4.length_verts (c := 2 * m)
    show 2 ≤ (F4.G (2 * m)).vs.length
    omega
  · have := tr.2 t ht
    omega
  · have := Graph.least_unique hs hr
    omega

/-- Line 733, `94b0d5a1`: Eulerian ⇒ triameter ≤ 2 · Roman domination + 2. FALSE. -/
theorem refutes_94b0d5a1 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Eulerian ∧ (∃ t, G.IsTriameter t) ∧ (∃ r, G.IsRoman r) ∧
    ∀ t r, G.IsTriameter t → G.IsRoman r → ¬ t ≤ 2 * r + 2 := by
  obtain ⟨n, e, t, r, lo, hi⟩ := F4_facts 2 (by omega)
  exact ⟨_, n, e, t, r, fun t r ht hr => by have := lo t ht; have := hi r hr; omega⟩

/-! ### The gaps are unbounded -/

theorem unbounded_F1 (N : Nat) : ∃ G : Graph, G.K4Free ∧ G.Eulerian ∧ G.Outerplanar ∧ ∃ c t, G.IsConnForcing c ∧
    G.IsTotalForcing t ∧ t ≤ 5 ∧ N ≤ c := by
  obtain ⟨_, k, e, o, ⟨c, hc⟩, ⟨t, ht⟩, lo, hi⟩ := F1_facts (N + 1) (by omega)
  exact ⟨_, k, e, o, c, t, hc, ht, hi t ht, by have := lo c hc; omega⟩

theorem unbounded_F2 (N : Nat) : ∃ G : Graph, G.Connected ∧ G.Chordal ∧ G.ClawFree ∧ ∃ t b, G.IsTotalDom t ∧
    G.IsBurning b ∧ b ≤ 3 ∧ N ≤ t := by
  obtain ⟨_, co, ch, cf, ⟨t, ht⟩, ⟨b, hb⟩, et, hi⟩ := F2_facts (N + 2) (by omega)
  exact ⟨_, co, ch, cf, t, b, ht, hb, hi b hb, by have := et t ht; omega⟩

theorem unbounded_F3 (N : Nat) : ∃ G : Graph, G.Chordal ∧ G.Eulerian ∧ ∃ k b, G.IsSubTotal k ∧
    G.IsBurning b ∧ b ≤ 3 ∧ N < k := by
  obtain ⟨_, ch, e, ⟨k, hk⟩, ⟨b, hb⟩, lo, hi⟩ := F3_facts (2 * (N + 1) + 1) (N + 1) (by omega) (by omega)
  refine ⟨_, ch, e, k, b, hk, hb, hi b hb, ?_⟩
  have big := lo k hk
  apply Nat.lt_of_not_le
  intro le
  have up : k * (2 * (N + 1) + 1 - 1 + 2 * (N + 1)) ≤ (N + 1) * (4 * (N + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : (N + 1) * (4 * (N + 1)) = 4 * ((N + 1) * (N + 1)) := by
    rw [Nat.mul_left_comm]
  have e2 : (2 * (N + 1) + 1) * (N + 1) = 2 * ((N + 1) * (N + 1)) + (N + 1) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

theorem unbounded_F4 (N : Nat) : ∃ G : Graph, G.Eulerian ∧ ∃ t r, G.IsTriameter t ∧ G.IsRoman r ∧
    2 * r + N ≤ t := by
  obtain ⟨_, e, ⟨t, ht⟩, ⟨r, hr⟩, lo, hi⟩ := F4_facts (N + 1) (by omega)
  exact ⟨_, e, t, r, ht, hr, by have := lo t ht; have := hi r hr; omega⟩

#print axioms refutes_3e2a11f8
#print axioms refutes_ee828d76
#print axioms refutes_656e5283
#print axioms refutes_ca1db8c6
#print axioms refutes_522a38ec
#print axioms refutes_6caea784
#print axioms refutes_94b0d5a1
#print axioms unbounded_F1
#print axioms unbounded_F2
#print axioms unbounded_F3
#print axioms unbounded_F4
