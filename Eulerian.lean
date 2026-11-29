/-
Theorems A and B of PROOF.md, and the five statements they refute.
Lean 4.36.0, core library only. Written by an AI model (Claude Sonnet 5.5); not reviewed by a human.
Check with:  lean Eulerian.lean   (the axiom reports at the end must not mention sorryAx)
No priority is claimed: lines 789, 1952 and 945 (and so 944) were refuted earlier in github.com/vjdad4m/maths,
and line 575 is a variation of a graph there. See PROOF.md.
NOT formalised: planarity and chordality (no refuted statement needs them), and agreement of these
definitions with those of the source file's software.
-/

/-! ### Finite simple graphs and the quantities used -/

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

namespace Graph
variable (G : Graph)

/-- There is a walk of length at most r from x to y. -/
inductive Within : Nat → G.V → G.V → Prop
  | refl (r : Nat) (x : G.V) : Within r x x
  | step {r : Nat} {x y z : G.V} : Within r x y → G.adj y z = true → Within (r + 1) x z

/-- The graph burns within T rounds: fires of radius 0, …, T-1 cover every vertex.
    The burning number is the least such T. -/
def Burnable (T : Nat) : Prop :=
  ∃ c : Fin T → G.V, ∀ y : G.V, ∃ j : Fin T, G.Within j.val (c j) y

def degree (x : G.V) : Nat := (G.vs.filter (G.adj x)).length

/-- The sum of the k largest degrees. -/
def topSum (k : Nat) : Nat := (((G.vs.map G.degree).mergeSort (fun a b => decide (b ≤ a))).take k).sum

def IsLeast (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ j, P j → k ≤ j
/-- Slater number. -/
def IsSlater (k : Nat) : Prop := IsLeast (fun t => G.vs.length ≤ t + G.topSum t) k
/-- Sub-total domination number. -/
def IsSubTotal (k : Nat) : Prop := IsLeast (fun t => G.vs.length ≤ G.topSum t) k

def Connected : Prop := ∀ x y : G.V, ∃ r, G.Within r x y
def Eulerian : Prop := G.Connected ∧ ∀ x, G.degree x % 2 = 0
def TriangleFree : Prop := ∀ x y z, G.adj x y = true → G.adj y z = true → G.adj x z = true → False
def K4Free : Prop := ∀ w x y z, G.adj w x = true → G.adj w y = true → G.adj w z = true →
  G.adj x y = true → G.adj x z = true → G.adj y z = true → False
def ClawFree : Prop := ∀ x a b c, G.adj x a = true → G.adj x b = true → G.adj x c = true →
  a ≠ b → a ≠ c → b ≠ c → G.adj a b = true ∨ G.adj a c = true ∨ G.adj b c = true

/-! ### General lemmas -/

theorem degree_eq (x : G.V) (N : List G.V) (nd : N.Nodup) (h : ∀ y, G.adj x y = true ↔ y ∈ N) :
    G.degree x = N.length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (G.nodup.filter _) nd]
  intro y
  simp [List.mem_filter, G.complete y, h y]

theorem triangleFree_of_colouring (col : G.V → Bool) (h : ∀ x y, G.adj x y = true → col x ≠ col y) :
    G.TriangleFree := by
  intro x y z a b c
  have h1 := h x y a
  have h2 := h y z b
  have h3 := h x z c
  revert h1 h2 h3
  cases col x <;> cases col y <;> cases col z <;> simp

theorem k4Free_of_triangleFree (h : G.TriangleFree) : G.K4Free :=
  fun w x y _ a b _ d _ _ => h w x y a d b

/-- If every neighbourhood splits into two cliques, there is no claw. -/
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

/-- Connected if every vertex other than the root has a neighbour of smaller rank. -/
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

/-- Non-vacuity: a connected graph with a vertex burns in some number of rounds. -/
theorem burnable_exists (h : G.Connected) (root : G.V) : ∃ T, G.Burnable T := by
  have bound : ∀ l : List G.V, ∃ T, ∀ y ∈ l, ∃ r, r < T ∧ G.Within r root y := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons z l ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨r, w⟩ := h root z
      refine ⟨T + r + 1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with e | e
      · subst e; exact ⟨r, by omega, w⟩
      · obtain ⟨s, hs, w'⟩ := hT y e
        exact ⟨s, by omega, w'⟩
  obtain ⟨T, hT⟩ := bound G.vs
  refine ⟨T, fun _ => root, fun y => ?_⟩
  obtain ⟨r, hr, w⟩ := hT y (G.complete y)
  exact ⟨⟨r, hr⟩, w⟩

end Graph

/-! ### The burning lower bound -/

theorem length_le_window (a w : Nat) (l : List Nat) (nd : l.Nodup)
    (h : ∀ x ∈ l, a ≤ x ∧ x < a + w) : l.length ≤ w := by
  induction w generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs =>
      have := h x (by simp)
      omega
  | succ w ih =>
    have h' : ∀ x ∈ l.erase (a + w), a ≤ x ∧ x < a + w := by
      intro x hx
      have hx' := (List.Nodup.mem_erase_iff nd).mp hx
      have := h x hx'.2
      have := hx'.1
      omega
    have := ih (l.erase (a + w)) (nd.erase _) h'
    rw [List.length_erase] at this
    split at this <;> omega

theorem length_split (p : Nat → Bool) (l : List Nat) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

theorem cover_le_sq (c : Nat → Nat) (T : Nat) (l : List Nat) (nd : l.Nodup)
    (h : ∀ x ∈ l, ∃ j, j < T ∧ c j ≤ x + j ∧ x ≤ c j + j) : l.length ≤ T * T := by
  induction T generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs =>
      obtain ⟨j, hj, _⟩ := h x (by simp)
      omega
  | succ T ih =>
    let p : Nat → Bool := fun x => decide (c T ≤ x + T ∧ x ≤ c T + T)
    have inside : (l.filter p).length ≤ 2 * T + 1 := by
      apply length_le_window (c T - T) _ _ (nd.filter _)
      intro x hx
      have := (List.mem_filter.mp hx).2
      simp [p] at this
      omega
    have outside : (l.filter (fun x => !p x)).length ≤ T * T := by
      apply ih _ (nd.filter _)
      intro x hx
      obtain ⟨hxl, hnp⟩ := List.mem_filter.mp hx
      obtain ⟨j, hj, hcov⟩ := h x hxl
      have : j ≠ T := by
        intro e
        subst e
        simp [p] at hnp
        omega
      exact ⟨j, by omega, hcov⟩
    have split := length_split p l
    have sq : (T + 1) * (T + 1) = T * T + (2 * T + 1) := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    omega

namespace Graph
variable (G : Graph)

/-- If a height changing by at most 1 along edges takes all of the values 0, …, n-1, then n ≤ T². -/
theorem burn_lower (ht : G.V → Nat)
    (lip : ∀ x y, G.adj x y = true → ht y ≤ ht x + 1 ∧ ht x ≤ ht y + 1)
    (n : Nat) (onto : ∀ i, i < n → ∃ y, ht y = i) (T : Nat) (hb : G.Burnable T) : n ≤ T * T := by
  have walk : ∀ {r x y}, G.Within r x y → ht y ≤ ht x + r ∧ ht x ≤ ht y + r := by
    intro r x y w
    induction w with
    | refl => omega
    | step _ e ih =>
      have := lip _ _ e
      omega
  obtain ⟨c, hc⟩ := hb
  let centre : Nat → Nat := fun j => if h : j < T then ht (c ⟨j, h⟩) else 0
  have key := cover_le_sq centre T (List.range n) List.nodup_range (by
    intro i hi
    obtain ⟨y, hy⟩ := onto i (List.mem_range.mp hi)
    obtain ⟨j, w⟩ := hc y
    have := walk w
    have ec : centre j.val = ht (c j) := by simp [centre, j.isLt]
    exact ⟨j.val, j.isLt, by omega, by omega⟩)
  simpa using key

/-- In a non-increasing list, an element at least as large as all the others comes first. -/
theorem head_max (s r : List Nat) (a : Nat) (sorted : s.Pairwise (fun x y => y ≤ x))
    (perm : s.Perm (a :: r)) (top : ∀ x ∈ r, x ≤ a) :
    ∃ s', s = a :: s' ∧ s'.Perm r ∧ s'.Pairwise (fun x y => y ≤ x) := by
  cases s with
  | nil => simpa using perm.length_eq
  | cons h s' =>
    rw [List.pairwise_cons] at sorted
    have h_le : h ≤ a := by
      have : h ∈ a :: r := perm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp this with e | e
      · omega
      · exact top h e
    have a_le : a ≤ h := by
      have : a ∈ h :: s' := perm.mem_iff.mpr (by simp)
      rcases List.mem_cons.mp this with e | e
      · omega
      · exact sorted.1 a e
    have e : h = a := by omega
    subst e
    exact ⟨s', rfl, perm.cons_inv, sorted.2⟩

/-- Two hubs whose degrees together reach n make both degree invariants equal to 2. -/
theorem two_hubs (u v : G.V) (ne : v ≠ u) (low : ∀ x, x ≠ u → x ≠ v → G.degree x ≤ G.degree v)
    (vu : G.degree v ≤ G.degree u) (enough : G.vs.length ≤ G.degree u + G.degree v)
    (one : G.degree u + 1 < G.vs.length) : G.IsSlater 2 ∧ G.IsSubTotal 2 := by
  let others := (G.vs.erase u).erase v
  have p1 : G.vs.Perm (u :: G.vs.erase u) := List.perm_cons_erase (G.complete u)
  have p2 : (G.vs.erase u).Perm (v :: others) :=
    List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr (G.complete v))
  have rest : ∀ d ∈ others.map G.degree, d ≤ G.degree v := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have hx1 := (List.Nodup.mem_erase_iff (G.nodup.erase u)).mp hx
    have hx2 := (List.Nodup.mem_erase_iff G.nodup).mp hx1.2
    exact low x hx2.1 hx1.1
  let sorted := (G.vs.map G.degree).mergeSort (fun a b => decide (b ≤ a))
  have perm : sorted.Perm (G.degree u :: G.degree v :: others.map G.degree) :=
    (List.mergeSort_perm _ _).trans ((p1.trans (p2.cons u)).map G.degree)
  have ord : sorted.Pairwise (fun x y => y ≤ x) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (b ≤ a))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) (G.vs.map G.degree)
    exact this.imp fun h => by simpa using h
  obtain ⟨s1, e1, q1, o1⟩ := head_max _ _ _ ord perm (by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · omega
    · have := rest x e; omega)
  obtain ⟨s2, e2, _, _⟩ := head_max _ _ _ o1 q1 rest
  have shape : sorted = G.degree u :: G.degree v :: s2 := by rw [e1, e2]
  have t0 : G.topSum 0 = 0 := by simp [topSum]
  have t1 : G.topSum 1 = G.degree u := by
    show (sorted.take 1).sum = _
    simp [shape]
  have t2 : G.topSum 2 = G.degree u + G.degree v := by
    show (sorted.take 2).sum = _
    simp [shape]
  refine ⟨⟨by omega, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩⟩
  all_goals
    match j, hj with
    | 0, hj => omega
    | 1, hj => omega
    | n + 2, _ => omega

end Graph

/-! ### Theorem A: two hubs with k common neighbours and a chain of c squares -/

namespace A

inductive V (c k : Nat)
  | u
  | v
  | m (i : Fin k)
  | a (i : Fin c)
  | b (i : Fin c)
  | j (i : Fin c)   -- `j i` is the joint closing square number i+1
  deriving DecidableEq

variable {c k : Nat}

def edge : V c k → V c k → Bool
  | .u, .m _ => true
  | .v, .m _ => true
  | .u, .a i => i.val == 0
  | .u, .b i => i.val == 0
  | .j p, .a i => i.val == p.val + 1
  | .j p, .b i => i.val == p.val + 1
  | .a i, .j p => i.val == p.val
  | .b i, .j p => i.val == p.val
  | _, _ => false

def verts (c k : Nat) : List (V c k) :=
  [.u, .v] ++ (List.finRange k).map .m ++ (List.finRange c).map .a ++ (List.finRange c).map .b
    ++ (List.finRange c).map .j

theorem nodup_map {α β : Type} (f : α → β) (inj : ∀ x y, f x = f y → x = y) (l : List α) (nd : l.Nodup) :
    (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact nd.imp fun h e => h (inj _ _ e)

theorem verts_nodup : (verts c k).Nodup := by
  have hm := nodup_map (V.m (c := c) (k := k)) (fun _ _ => V.m.inj) _ (List.nodup_finRange k)
  have ha := nodup_map (V.a (c := c) (k := k)) (fun _ _ => V.a.inj) _ (List.nodup_finRange c)
  have hb := nodup_map (V.b (c := c) (k := k)) (fun _ _ => V.b.inj) _ (List.nodup_finRange c)
  have hj := nodup_map (V.j (c := c) (k := k)) (fun _ _ => V.j.inj) _ (List.nodup_finRange c)
  simp [verts, List.nodup_append, hm, ha, hb, hj]
  refine ⟨fun i x h => ?_, fun i x h => ?_⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro e <;> cases e
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro e <;> cases e

def G (c k : Nat) : Graph where
  V := V c k
  vs := verts c k
  adj x y := edge x y || edge y x
  nodup := verts_nodup
  complete x := by cases x <;> simp [verts]
  symm x y := Bool.or_comm _ _
  loopless x := by cases x <;> simp [edge]

theorem adj_of {x y : V c k} (h : (edge x y || edge y x) = true) : (G c k).adj x y = true := h

/-- The joint at which square number i+1 starts. -/
def prev (i : Fin c) : V c k := if h : i.val = 0 then .u else .j ⟨i.val - 1, by omega⟩

def nbrs (hc : 0 < c) : V c k → List (V c k)
  | .u => (List.finRange k).map .m ++ [.a ⟨0, hc⟩, .b ⟨0, hc⟩]
  | .v => (List.finRange k).map .m
  | .m _ => [.u, .v]
  | .a i => [prev i, .j i]
  | .b i => [prev i, .j i]
  | .j i => [.a i, .b i] ++ (if h : i.val + 1 < c then [.a ⟨i.val + 1, h⟩, .b ⟨i.val + 1, h⟩] else [])

theorem mem_nbrs (hc : 0 < c) (x y : V c k) : (G c k).adj x y = true ↔ y ∈ nbrs hc x := by
  show (edge x y || edge y x) = true ↔ _
  cases x <;> cases y <;> simp [edge, nbrs, prev, Fin.ext_iff] <;> (repeat' split) <;>
    (try simp [Fin.ext_iff]) <;> (try omega) <;> constructor <;> intro <;> omega

theorem nbrs_nodup (hc : 0 < c) (x : V c k) : (nbrs hc x).Nodup := by
  have hm := nodup_map (V.m (c := c) (k := k)) (fun _ _ => V.m.inj) _ (List.nodup_finRange k)
  cases x with
  | u => simp [nbrs, List.nodup_append, hm]
  | v => exact hm
  | m i => simp [nbrs]
  | a i => simp only [nbrs, prev]; split <;> simp [Fin.ext_iff] <;> omega
  | b i => simp only [nbrs, prev]; split <;> simp [Fin.ext_iff] <;> omega
  | j i => simp only [nbrs]; split <;> simp [Fin.ext_iff]

theorem degree_eq (hc : 0 < c) (x : V c k) : (G c k).degree x = (nbrs hc x).length :=
  (G c k).degree_eq x _ (nbrs_nodup hc x) (mem_nbrs hc x)

theorem length_verts : (G c k).vs.length = k + 3 * c + 2 := by
  show (verts c k).length = _
  simp [verts]; omega

theorem connected (hk : 0 < k) : (G c k).Connected := by
  let rank : V c k → Nat := fun x => match x with
    | .u => 0 | .m _ => 1 | .v => 2 | .a i => 2 * i.val + 1 | .b i => 2 * i.val + 1 | .j i => 2 * i.val + 2
  apply (G c k).connected_of_rank V.u rank
  intro x hx
  have down : ∀ i : Fin c, ∃ y : V c k, (edge y (.a i) || edge (.a i) y) = true ∧
      (edge y (.b i) || edge (.b i) y) = true ∧ rank y < 2 * i.val + 1 := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨.u, by simp [edge, h], by simp [edge, h], by simp [rank]⟩
    · refine ⟨.j ⟨i.val - 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [edge]; omega
      · simp [edge]; omega
      · simp [rank]; omega
  cases x with
  | u => exact absurd rfl hx
  | v => exact ⟨V.m ⟨0, hk⟩, adj_of (by simp [edge]), by show (1 : Nat) < 2; omega⟩
  | m i => exact ⟨V.u, adj_of (by simp [edge]), by show (0 : Nat) < 1; omega⟩
  | a i => obtain ⟨y, h, _, lt⟩ := down i; exact ⟨y, h, lt⟩
  | b i => obtain ⟨y, _, h, lt⟩ := down i; exact ⟨y, h, lt⟩
  | j i =>
    exact ⟨V.a i, adj_of (by simp [edge]),
      by show 2 * i.val + 1 < 2 * i.val + 2; omega⟩

def colour : V c k → Bool
  | .m _ => true
  | .a _ => true
  | .b _ => true
  | _ => false

theorem triangleFree : (G c k).TriangleFree := by
  apply (G c k).triangleFree_of_colouring colour
  intro x y h
  change (edge x y || edge y x) = true at h
  cases x <;> cases y <;> simp [edge, colour] at h ⊢

theorem eulerian (hc : 0 < c) (hk : 0 < k) (even : k % 2 = 0) : (G c k).Eulerian := by
  refine ⟨connected hk, fun x => ?_⟩
  change V c k at x
  rw [degree_eq hc]
  cases x with
  | u => simp [nbrs]; omega
  | v => simp [nbrs]; omega
  | m i => simp [nbrs]
  | a i => simp [nbrs]
  | b i => simp [nbrs]
  | j i => simp only [nbrs]; split <;> simp

theorem invariants (hc : 0 < c) (hk : 3 * c ≤ k) : (G c k).IsSlater 2 ∧ (G c k).IsSubTotal 2 := by
  have du : (G c k).degree V.u = k + 2 := by rw [degree_eq hc]; simp [nbrs]
  have dv : (G c k).degree V.v = k := by rw [degree_eq hc]; simp [nbrs]
  have n := length_verts (c := c) (k := k)
  apply (G c k).two_hubs V.u V.v (show (V.v : V c k) ≠ V.u from fun h => by cases h)
  · intro x hu hv
    change V c k at x
    rw [dv, degree_eq hc]
    cases x with
    | u => exact absurd rfl hu
    | v => exact absurd rfl hv
    | m i => simp [nbrs]; omega
    | a i => simp [nbrs]; omega
    | b i => simp [nbrs]; omega
    | j i => simp only [nbrs]; split <;> simp <;> omega
  · omega
  · omega
  · omega

theorem lower (hk : 0 < k) (T : Nat) (hb : (G c k).Burnable T) : 2 * c + 3 ≤ T * T := by
  let ht : V c k → Nat := fun x => match x with
    | .v => 0 | .m _ => 1 | .u => 2 | .a i => 2 * i.val + 3 | .b i => 2 * i.val + 3 | .j i => 2 * i.val + 4
  apply (G c k).burn_lower ht ?_ _ ?_ T hb
  · intro x y h
    change (edge x y || edge y x) = true at h
    cases x <;> cases y <;> simp [edge, ht] at h ⊢ <;> omega
  · intro i hi
    by_cases h0 : i = 0
    · exact ⟨V.v, by show 0 = i; omega⟩
    by_cases h1 : i = 1
    · exact ⟨V.m ⟨0, hk⟩, by show 1 = i; omega⟩
    by_cases h2 : i = 2
    · exact ⟨V.u, by show 2 = i; omega⟩
    by_cases odd : i % 2 = 1
    · exact ⟨V.a ⟨(i - 3) / 2, by omega⟩, by show 2 * ((i - 3) / 2) + 3 = i; omega⟩
    · exact ⟨V.j ⟨(i - 4) / 2, by omega⟩, by show 2 * ((i - 4) / 2) + 4 = i; omega⟩

end A

/-! ### Theorem B: a complete graph on r+1 vertices and a chain of c triangles -/

namespace B

inductive V (c r : Nat)
  | u
  | o (i : Fin r)   -- the other clique vertices
  | a (i : Fin c)
  | j (i : Fin c)   -- `j i` is the joint closing triangle number i+1
  deriving DecidableEq

variable {c r : Nat}

def edge : V c r → V c r → Bool
  | .u, .o _ => true
  | .o i, .o i' => decide (i.val < i'.val)
  | .u, .a i => i.val == 0
  | .u, .j i => i.val == 0
  | .j p, .a i => i.val == p.val + 1
  | .j p, .j i => i.val == p.val + 1
  | .a i, .j p => i.val == p.val
  | _, _ => false

def verts (c r : Nat) : List (V c r) :=
  [.u] ++ (List.finRange r).map .o ++ (List.finRange c).map .a ++ (List.finRange c).map .j

theorem verts_nodup : (verts c r).Nodup := by
  have ho := A.nodup_map (V.o (c := c) (r := r)) (fun _ _ => V.o.inj) _ (List.nodup_finRange r)
  have ha := A.nodup_map (V.a (c := c) (r := r)) (fun _ _ => V.a.inj) _ (List.nodup_finRange c)
  have hj := A.nodup_map (V.j (c := c) (r := r)) (fun _ _ => V.j.inj) _ (List.nodup_finRange c)
  simp [verts, List.nodup_append, ho, ha, hj]
  intro i x h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro e <;> cases e

def G (c r : Nat) : Graph where
  V := V c r
  vs := verts c r
  adj x y := edge x y || edge y x
  nodup := verts_nodup
  complete x := by cases x <;> simp [verts]
  symm x y := Bool.or_comm _ _
  loopless x := by cases x <;> simp [edge]

theorem adj_of {x y : V c r} (h : (edge x y || edge y x) = true) : (G c r).adj x y = true := h

def prev (i : Fin c) : V c r := if h : i.val = 0 then .u else .j ⟨i.val - 1, by omega⟩

def nbrs (hc : 0 < c) : V c r → List (V c r)
  | .u => (List.finRange r).map .o ++ [.a ⟨0, hc⟩, .j ⟨0, hc⟩]
  | .o i => .u :: ((List.finRange r).erase i).map .o
  | .a i => [prev i, .j i]
  | .j i => [prev i, .a i] ++ (if h : i.val + 1 < c then [.a ⟨i.val + 1, h⟩, .j ⟨i.val + 1, h⟩] else [])

theorem mem_erase_finRange (i x : Fin r) : x ∈ (List.finRange r).erase i ↔ x ≠ i := by
  rw [List.Nodup.mem_erase_iff (List.nodup_finRange r)]
  simp

theorem mem_nbrs (hc : 0 < c) (x y : V c r) : (G c r).adj x y = true ↔ y ∈ nbrs hc x := by
  show (edge x y || edge y x) = true ↔ _
  cases x <;> cases y
  case o.o i i' =>
    simp [edge, nbrs, mem_erase_finRange, Fin.ext_iff]
    constructor
    · intro h; exact ⟨i', by omega, rfl⟩
    · rintro ⟨a, h1, h2⟩; omega
  all_goals
    simp [edge, nbrs, prev, mem_erase_finRange, Fin.ext_iff] <;> (repeat' split) <;>
      (try simp [Fin.ext_iff]) <;> (try omega) <;> constructor <;> intro <;> omega

theorem nbrs_nodup (hc : 0 < c) (x : V c r) : (nbrs hc x).Nodup := by
  have ho := A.nodup_map (V.o (c := c) (r := r)) (fun _ _ => V.o.inj) _ (List.nodup_finRange r)
  cases x with
  | u => simp [nbrs, List.nodup_append, ho]
  | o i =>
    have := A.nodup_map (V.o (c := c) (r := r)) (fun _ _ => V.o.inj) _ ((List.nodup_finRange r).erase i)
    simp [nbrs, this]
  | a i => simp only [nbrs, prev]; split <;> simp [Fin.ext_iff] <;> omega
  | j i => simp only [nbrs, prev]; (repeat' split) <;> simp [Fin.ext_iff] <;> omega

theorem degree_eq (hc : 0 < c) (x : V c r) : (G c r).degree x = (nbrs hc x).length :=
  (G c r).degree_eq x _ (nbrs_nodup hc x) (mem_nbrs hc x)

theorem length_verts : (G c r).vs.length = r + 2 * c + 1 := by
  show (verts c r).length = _
  simp [verts]; omega

theorem degree_o (hc : 0 < c) (i : Fin r) : (G c r).degree (V.o i) = r := by
  rw [degree_eq hc]
  have := i.isLt
  simp [nbrs, List.length_erase]
  omega

theorem connected : (G c r).Connected := by
  let rank : V c r → Nat := fun x => match x with
    | .u => 0 | .o _ => 1 | .a i => i.val + 1 | .j i => i.val + 1
  apply (G c r).connected_of_rank V.u rank
  intro x hx
  have down : ∀ i : Fin c, ∃ y : V c r, (edge y (.a i) || edge (.a i) y) = true ∧
      (edge y (.j i) || edge (.j i) y) = true ∧ rank y < i.val + 1 := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨.u, by simp [edge, h], by simp [edge, h], by simp [rank]⟩
    · refine ⟨.j ⟨i.val - 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [edge]; omega
      · simp [edge]; omega
      · simp [rank]; omega
  cases x with
  | u => exact absurd rfl hx
  | o i => exact ⟨V.u, adj_of (by simp [edge]), by show (0 : Nat) < 1; omega⟩
  | a i => obtain ⟨y, h, _, lt⟩ := down i; exact ⟨y, h, lt⟩
  | j i => obtain ⟨y, _, h, lt⟩ := down i; exact ⟨y, h, lt⟩

theorem eulerian (hc : 0 < c) (even : r % 2 = 0) : (G c r).Eulerian := by
  refine ⟨connected, fun x => ?_⟩
  change V c r at x
  cases x with
  | u => rw [degree_eq hc]; simp [nbrs]; omega
  | o i => rw [degree_o hc]; exact even
  | a i => rw [degree_eq hc]; simp [nbrs]
  | j i => rw [degree_eq hc]; simp only [nbrs]; split <;> simp

/-- Which of the two cliques around x the neighbour y belongs to. -/
def side : V c r → V c r → Bool
  | .u, .a _ => true
  | .u, .j _ => true
  | .j i, .a i' => decide (i'.val = i.val + 1)
  | .j i, .j i' => decide (i'.val = i.val + 1)
  | _, _ => false

theorem val_ne_o {i i' : Fin r} (h : (V.o i : V c r) ≠ V.o i') : i.val ≠ i'.val :=
  fun e => h (congrArg V.o (Fin.ext e))
theorem val_ne_a {i i' : Fin c} (h : (V.a i : V c r) ≠ V.a i') : i.val ≠ i'.val :=
  fun e => h (congrArg V.a (Fin.ext e))
theorem val_ne_j {i i' : Fin c} (h : (V.j i : V c r) ≠ V.j i') : i.val ≠ i'.val :=
  fun e => h (congrArg V.j (Fin.ext e))

theorem clawFree : (G c r).ClawFree := by
  apply (G c r).clawFree_of_two_cliques side
  intro x a b ha hb ne same
  change (edge x a || edge a x) = true at ha
  change (edge x b || edge b x) = true at hb
  change (edge a b || edge b a) = true
  change V c r at x a b
  cases x <;> cases a <;> simp [edge, side] at ha same ⊢ <;> cases b <;>
    simp [edge, side, Fin.ext_iff] at ha hb same ⊢ <;>
    (try exact absurd rfl ne) <;> (try have := val_ne_o ne) <;> (try have := val_ne_a ne) <;>
    (try have := val_ne_j ne) <;> omega

theorem invariants (hc : 2 ≤ c) (hr : 4 ≤ r) (big : 2 * c ≤ r) :
    (G c r).IsSlater 2 ∧ (G c r).IsSubTotal 2 := by
  have h0 : 0 < c := by omega
  have du : (G c r).degree V.u = r + 2 := by rw [degree_eq h0]; simp [nbrs]
  have dv := degree_o (r := r) h0 ⟨0, by omega⟩
  have n := length_verts (c := c) (r := r)
  apply (G c r).two_hubs V.u (V.o ⟨0, by omega⟩) (show (V.o ⟨0, by omega⟩ : V c r) ≠ V.u from fun h => by cases h)
  · intro x hu _
    change V c r at x
    rw [dv]
    cases x with
    | u => exact absurd rfl hu
    | o i => rw [degree_o h0]; omega
    | a i => rw [degree_eq h0]; simp [nbrs]; omega
    | j i => rw [degree_eq h0]; simp only [nbrs]; split <;> simp <;> omega
  · omega
  · omega
  · omega

theorem lower (hr : 0 < r) (T : Nat) (hb : (G c r).Burnable T) : c + 2 ≤ T * T := by
  let ht : V c r → Nat := fun x => match x with
    | .u => 1 | .o _ => 0 | .a i => i.val + 2 | .j i => i.val + 2
  apply (G c r).burn_lower ht ?_ _ ?_ T hb
  · intro x y h
    change (edge x y || edge y x) = true at h
    cases x <;> cases y <;> simp [edge, ht] at h ⊢ <;> omega
  · intro i hi
    by_cases h0 : i = 0
    · exact ⟨V.o ⟨0, hr⟩, by show 0 = i; omega⟩
    by_cases h1 : i = 1
    · exact ⟨V.u, by show 1 = i; omega⟩
    · exact ⟨V.a ⟨i - 2, by omega⟩, by show i - 2 + 2 = i; omega⟩

end B

/-! ### The five refuted statements

Each theorem exhibits a nontrivial graph in the stated class, shows that it has a burning number
(`∃ b, Burnable b`), and shows that every such b violates the stated inequality. -/

theorem four_le {T n : Nat} (h : n ≤ T * T) (big : 10 ≤ n) : 4 ≤ T := by
  apply Nat.le_of_not_lt
  intro lt
  have : T * T ≤ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Facts about the instance c = 4, k = 12 (26 vertices). -/
theorem instanceA :
    let G := A.G 4 12
    2 ≤ G.vs.length ∧ G.Eulerian ∧ G.TriangleFree ∧ G.K4Free ∧ G.IsSlater 2 ∧ G.IsSubTotal 2 ∧
      (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → 4 ≤ b := by
  intro G
  have e : G.Eulerian := A.eulerian (by omega) (by omega) (by omega)
  have inv := A.invariants (c := 4) (k := 12) (by omega) (by omega)
  refine ⟨?_, e, A.triangleFree, G.k4Free_of_triangleFree A.triangleFree, inv.1, inv.2,
    G.burnable_exists e.1 (A.V.u), fun b hb => ?_⟩
  · have := A.length_verts (c := 4) (k := 12)
    show 2 ≤ (A.G 4 12).vs.length
    omega
  · exact four_le (A.lower (by omega) b hb) (by omega)

/-- Facts about the instance c = 8, r = 16 (33 vertices). -/
theorem instanceB :
    let G := B.G 8 16
    2 ≤ G.vs.length ∧ G.Eulerian ∧ G.ClawFree ∧ G.IsSlater 2 ∧
      (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → 4 ≤ b := by
  intro G
  have e : G.Eulerian := B.eulerian (by omega) (by omega)
  have inv := B.invariants (c := 8) (r := 16) (by omega) (by omega) (by omega)
  refine ⟨?_, e, B.clawFree, inv.1, G.burnable_exists e.1 (B.V.u), fun b hb => ?_⟩
  · have := B.length_verts (c := 8) (r := 16)
    show 2 ≤ (B.G 8 16).vs.length
    omega
  · exact four_le (B.lower (by omega) b hb) (by omega)

/-- Line 575: K4-free, Eulerian ⇒ burning ≤ (3/2) · sub-total. FALSE. -/
theorem refutes_575 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.K4Free ∧ G.Eulerian ∧
    ∃ st, G.IsSubTotal st ∧ (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → ¬ (2 * b ≤ 3 * st) := by
  obtain ⟨n, e, _, k, _, s, ex, low⟩ := instanceA
  exact ⟨_, n, k, e, 2, s, ex, fun b hb => by have := low b hb; omega⟩

/-- Line 789: Eulerian, triangle-free ⇒ burning ≤ (3/2) · Slater. FALSE. -/
theorem refutes_789 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Eulerian ∧ G.TriangleFree ∧
    ∃ sl, G.IsSlater sl ∧ (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → ¬ (2 * b ≤ 3 * sl) := by
  obtain ⟨n, e, t, _, s, _, ex, low⟩ := instanceA
  exact ⟨_, n, e, t, 2, s, ex, fun b hb => by have := low b hb; omega⟩

/-- Line 1952: Eulerian, triangle-free ⇒ burning ≤ Slater/3 + 3. FALSE. -/
theorem refutes_1952 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.Eulerian ∧ G.TriangleFree ∧
    ∃ sl, G.IsSlater sl ∧ (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → ¬ (3 * b ≤ sl + 9) := by
  obtain ⟨n, e, t, _, s, _, ex, low⟩ := instanceA
  exact ⟨_, n, e, t, 2, s, ex, fun b hb => by have := low b hb; omega⟩

/-- Line 944: claw-free, Eulerian ⇒ burning ≤ Slater/2 + 2. FALSE. -/
theorem refutes_944 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.ClawFree ∧ G.Eulerian ∧
    ∃ sl, G.IsSlater sl ∧ (∃ b, G.Burnable b) ∧ ∀ b, G.Burnable b → ¬ (2 * b ≤ sl + 4) := by
  obtain ⟨n, e, cf, s, ex, low⟩ := instanceB
  exact ⟨_, n, cf, e, 2, s, ex, fun b hb => by have := low b hb; omega⟩

/-- Line 945: claw-free, Eulerian ⇒ 2 · burning - 4 ≤ Slater. FALSE. -/
theorem refutes_945 : ∃ G : Graph, 2 ≤ G.vs.length ∧ G.ClawFree ∧ G.Eulerian ∧
    ∃ sl : Nat, G.IsSlater sl ∧ (∃ b, G.Burnable b) ∧ ∀ b : Nat, G.Burnable b → ¬ (2 * (b : Int) - 4 ≤ (sl : Int)) := by
  obtain ⟨n, e, cf, s, ex, low⟩ := instanceB
  exact ⟨_, n, cf, e, 2, s, ex, fun b hb => by have := low b hb; omega⟩

#print axioms refutes_575
#print axioms refutes_789
#print axioms refutes_1952
#print axioms refutes_944
#print axioms refutes_945
