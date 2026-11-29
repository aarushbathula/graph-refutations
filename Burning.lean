/-
Burning number is not bounded by the Slater or sub-total domination number.
Lean 4.36.0, core library only (no Mathlib). Written by an AI model (Claude Sonnet 5.5); not reviewed by a human. No priority is claimed.
Formalised: the burning lower bound, Slater = sub-total = 2, unboundedness, connectivity and a 2-colouring.
NOT formalised: planarity, or that these definitions agree with any library's definitions.
Check with:  lean Burning.lean   (expect only the three axiom reports, with no sorryAx)
This family overlaps earlier work: see PROOF.md, "Prior work".
-/

namespace Burning

/-- Vertices of G(L): two hubs, L+1 middle vertices, and a tail t 0, …, t (L-1). -/
inductive V (L : Nat)
  | u
  | v
  | m (i : Fin (L + 1))
  | t (i : Fin L)
  deriving DecidableEq

variable {L : Nat}

/-- One orientation of each edge. -/
def edge : V L → V L → Bool
  | .u, .m _ => true
  | .v, .m _ => true
  | .u, .t i => i.val == 0
  | .t i, .t j => j.val == i.val + 1
  | _, _ => false

def adj (x y : V L) : Bool := edge x y || edge y x

/-- `Within r x y`: there is a walk of length at most r from x to y. -/
inductive Within : Nat → V L → V L → Prop
  | refl (r : Nat) (x : V L) : Within r x x
  | step {r : Nat} {x y z : V L} : Within r x y → adj y z = true → Within (r + 1) x z

/-- The graph burns within T rounds: T fires, with radii 0, …, T-1, cover every vertex. -/
def Burnable (L T : Nat) : Prop :=
  ∃ c : Fin T → V L, ∀ y : V L, ∃ j : Fin T, Within j.val (c j) y

/-! ### Burning lower bound -/

/-- Height along the tail; it changes by at most 1 across every edge. -/
def height : V L → Nat
  | .t i => i.val + 1
  | _ => 0

theorem height_adj {x y : V L} (h : adj x y = true) :
    height y ≤ height x + 1 ∧ height x ≤ height y + 1 := by
  cases x <;> cases y <;> simp [adj, edge, height] at h ⊢ <;> omega

theorem height_within {r : Nat} {x y : V L} (h : Within r x y) :
    height y ≤ height x + r ∧ height x ≤ height y + r := by
  induction h with
  | refl => omega
  | step _ ha ih =>
    have := height_adj ha
    omega

/-- A duplicate-free list inside a window of w consecutive numbers has length at most w. -/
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

/-- Intervals of radius 0, …, T-1 can cover at most T² distinct numbers. -/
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

/-- If G(L) burns within T rounds then L ≤ T². -/
theorem burning_lower_bound (T : Nat) (hb : Burnable L T) : L ≤ T * T := by
  obtain ⟨c, hc⟩ := hb
  let centre : Nat → Nat := fun j => if h : j < T then height (c ⟨j, h⟩) else 0
  have key := cover_le_sq centre T (List.range' 1 L) List.nodup_range' (by
    intro x hx
    have hx' := List.mem_range'_1.mp hx
    have hi : x - 1 < L := by omega
    obtain ⟨j, hj⟩ := hc (.t ⟨x - 1, hi⟩)
    have hh := height_within hj
    have e : height (V.t ⟨x - 1, hi⟩ : V L) = x := by
      simp [height]
      omega
    rw [e] at hh
    refine ⟨j.val, j.isLt, ?_⟩
    have ec : centre j.val = height (c j) := by simp [centre, j.isLt]
    rw [ec]
    omega)
  simpa using key

/-! ### Degree invariants -/

def vertices (L : Nat) : List (V L) :=
  [.u, .v] ++ (List.finRange (L + 1)).map .m ++ (List.finRange L).map .t

def degree (x : V L) : Nat := ((vertices L).filter (adj x)).length

/-- Degrees in non-increasing order. -/
def degrees (L : Nat) : List Nat :=
  ((vertices L).map degree).mergeSort (fun a b => decide (b ≤ a))

def topSum (L k : Nat) : Nat := ((degrees L).take k).sum

/-- `IsLeast P k`: k is the least number satisfying P. -/
def IsLeast (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ j, P j → k ≤ j

/-- t is the Slater number of G(L). -/
def IsSlater (L k : Nat) : Prop := IsLeast (fun t => (vertices L).length ≤ t + topSum L t) k

/-- t is the sub-total domination number of G(L). -/
def IsSubTotal (L k : Nat) : Prop := IsLeast (fun t => (vertices L).length ≤ topSum L t) k

theorem vertices_complete (x : V L) : x ∈ vertices L := by
  cases x <;> simp [vertices]

theorem vertices_length : (vertices L).length = 2 * L + 3 := by
  simp [vertices]
  omega

theorem vertices_nodup : (vertices L).Nodup := by
  have hm : ((List.finRange (L + 1)).map (V.m (L := L))).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange _).imp fun h e => h (V.m.inj e)
  have ht : ((List.finRange L).map (V.t (L := L))).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange _).imp fun h e => h (V.t.inj e)
  simp [vertices, List.nodup_append, hm, ht]

theorem degree_u (hL : 1 ≤ L) : degree (V.u : V L) = L + 2 := by
  have h1 : (adj (V.u : V L) ∘ V.m) = fun _ => true := by
    funext i; simp [adj, edge]
  have h2 : (adj (V.u : V L) ∘ V.t) = fun i : Fin L => i.val == 0 := by
    funext i; simp [adj, edge]
  have one : ((List.finRange L).filter (fun i : Fin L => i.val == 0)).length = 1 := by
    cases L with
    | zero => omega
    | succ n => simp [List.finRange_succ, List.filter_map, Function.comp_def]
  have all : ((List.finRange (L + 1)).filter (fun _ => true)).length = L + 1 := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
  simp [degree, vertices, List.filter_append, List.filter_map, h1, h2, one, all, adj, edge]

theorem degree_v : degree (V.v : V L) = L + 1 := by
  have h1 : (adj (V.v : V L) ∘ V.m) = fun _ => true := by
    funext i; simp [adj, edge]
  have h2 : (adj (V.v : V L) ∘ V.t) = fun _ => false := by
    funext i; simp [adj, edge]
  have all : ((List.finRange (L + 1)).filter (fun _ => true)).length = L + 1 := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
  have none : (List.finRange L).filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (by simp)
  simp [degree, vertices, List.filter_append, List.filter_map, h1, h2, all, none, adj, edge]

theorem length_le_two {α : Type} (l : List α) (nd : l.Nodup) (a b : α)
    (h : ∀ x ∈ l, x = a ∨ x = b) : l.length ≤ 2 := by
  match l, nd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: rest, nd, h =>
    simp at nd h
    obtain ⟨hx, hy, hz, _⟩ := h
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp_all

theorem degree_other (x : V L) (hu : x ≠ .u) (hv : x ≠ .v) : degree x ≤ 2 := by
  have nd : ((vertices L).filter (adj x)).Nodup := vertices_nodup.filter _
  cases x with
  | u => exact absurd rfl hu
  | v => exact absurd rfl hv
  | m i =>
    apply length_le_two _ nd .u .v
    intro y hy
    have ha := (List.mem_filter.mp hy).2
    cases y <;> simp [adj, edge] at ha ⊢
  | t i =>
    let a : V L := if _ : i.val = 0 then .u else .t ⟨i.val - 1, by omega⟩
    let b : V L := if h : i.val + 1 < L then .t ⟨i.val + 1, h⟩ else a
    apply length_le_two _ nd a b
    intro y hy
    have ha := (List.mem_filter.mp hy).2
    cases y with
    | u =>
      simp [adj, edge] at ha
      left; simp [a, ha]
    | v => simp [adj, edge] at ha
    | m j => simp [adj, edge] at ha
    | t j =>
      simp [adj, edge] at ha
      rcases ha with ha | ha
      · right
        have : i.val + 1 < L := by omega
        simp only [b, dite_eq_left this]
        exact congrArg V.t (Fin.ext (by simp; omega))
      · left
        have : ¬ i.val = 0 := by omega
        simp only [a, dite_eq_right this]
        exact congrArg V.t (Fin.ext (by simp; omega))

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

theorem degrees_top (hL : 1 ≤ L) : ∃ rest, degrees L = (L + 2) :: (L + 1) :: rest := by
  let others : List (V L) := (List.finRange (L + 1)).map .m ++ (List.finRange L).map .t
  have low : ∀ d ∈ others.map degree, d ≤ 2 := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    apply degree_other
    · intro e; subst e; simp [others] at hx
    · intro e; subst e; simp [others] at hx
  have shape : (vertices L).map degree = (L + 2) :: (L + 1) :: others.map degree := by
    simp [vertices, others, degree_u hL, degree_v]
  have perm : (degrees L).Perm ((L + 2) :: (L + 1) :: others.map degree) := by
    rw [← shape]; exact List.mergeSort_perm _ _
  have sorted : (degrees L).Pairwise (fun x y => y ≤ x) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (b ≤ a))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) ((vertices L).map degree)
    exact this.imp fun h => by simpa using h
  obtain ⟨s1, e1, p1, q1⟩ := head_max _ _ _ sorted perm (by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · omega
    · have := low x e; omega)
  obtain ⟨s2, e2, _, _⟩ := head_max _ _ _ q1 p1 (by
    intro x hx
    have := low x hx; omega)
  exact ⟨s2, by rw [e1, e2]⟩

theorem slater_eq_two (hL : 1 ≤ L) : IsSlater L 2 := by
  obtain ⟨rest, h⟩ := degrees_top hL
  refine ⟨?_, ?_⟩
  · simp [topSum, h, vertices_length]; omega
  · intro j hj
    match j, hj with
    | 0, hj => simp [topSum, vertices_length] at hj
    | 1, hj => simp [topSum, h, vertices_length] at hj; omega
    | n + 2, _ => omega

theorem subTotal_eq_two (hL : 1 ≤ L) : IsSubTotal L 2 := by
  obtain ⟨rest, h⟩ := degrees_top hL
  refine ⟨?_, ?_⟩
  · simp [topSum, h, vertices_length]; omega
  · intro j hj
    match j, hj with
    | 0, hj => simp [topSum, vertices_length] at hj
    | 1, hj => simp [topSum, h, vertices_length] at hj; omega
    | n + 2, _ => omega

/-! ### The graph is connected and bipartite -/

theorem connected (y : V L) : ∃ r, r ≤ L + 2 ∧ Within r (.u : V L) y := by
  have tail : ∀ k (h : k < L), Within (k + 1) (.u : V L) (.t ⟨k, h⟩) := by
    intro k
    induction k with
    | zero => intro h; exact .step (.refl 0 _) (by simp [adj, edge])
    | succ k ih => intro h; exact .step (ih (by omega)) (by simp [adj, edge])
  have middle : ∀ i, Within 1 (.u : V L) (.m i) := fun i => .step (.refl 0 _) (by simp [adj, edge])
  cases y with
  | u => exact ⟨0, by omega, .refl 0 _⟩
  | v => exact ⟨2, by omega, .step (middle 0) (by simp [adj, edge])⟩
  | m i => exact ⟨1, by omega, middle i⟩
  | t i => exact ⟨i.val + 1, by omega, tail i.val i.isLt⟩

/-- Sanity check that the main theorem is not vacuous: every G(L) does burn in some number of rounds. -/
theorem burnable_exists (L : Nat) : ∃ T, Burnable L T := by
  refine ⟨L + 3, fun _ => .u, fun y => ?_⟩
  obtain ⟨r, hr, w⟩ := connected y
  exact ⟨⟨r, by omega⟩, w⟩

def colour : V L → Bool
  | .u => false
  | .v => false
  | .m _ => true
  | .t i => i.val % 2 == 0

theorem edge_colour {x y : V L} (h : edge x y = true) : colour x ≠ colour y := by
  cases x <;> cases y <;> simp [edge] at h
  case u.m => simp [colour]
  case v.m => simp [colour]
  case u.t i => simp [colour, h]
  case t.t i j =>
    have step : (i.val % 2 = 0 ∧ j.val % 2 = 1) ∨ (i.val % 2 = 1 ∧ j.val % 2 = 0) := by omega
    rcases step with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [colour, a, b]

theorem bipartite {x y : V L} (h : adj x y = true) : colour x ≠ colour y := by
  rcases Bool.or_eq_true_iff.mp h with e | e
  · exact edge_colour e
  · exact (edge_colour e).symm

/-! ### Main results -/

/-- No function of the Slater number (equivalently here, of the sub-total number) bounds the burning number. -/
theorem burning_not_bounded (f : Nat → Nat) :
    ∃ L, 1 ≤ L ∧ IsSlater L 2 ∧ IsSubTotal L 2 ∧ ∀ T, Burnable L T → f 2 < T := by
  let k := f 2 + 1
  have hL : 1 ≤ k * k := Nat.mul_le_mul (show 1 ≤ k by omega) (show 1 ≤ k by omega)
  refine ⟨k * k, hL, slater_eq_two hL, subTotal_eq_two hL, ?_⟩
  intro T hT
  have lower := burning_lower_bound T hT
  apply Nat.lt_of_not_le
  intro hle
  have h1 : T * T ≤ f 2 * f 2 := Nat.mul_le_mul hle hle
  have h2 : k * k = f 2 * f 2 + (2 * f 2 + 1) := by
    simp [k, Nat.add_mul, Nat.mul_add]; omega
  omega

/-- The concrete refutation: on G(10), Slater = sub-total = 2, yet three rounds cannot burn the graph. -/
theorem refutes_at_ten : IsSlater 10 2 ∧ IsSubTotal 10 2 ∧ ¬ Burnable 10 3 := by
  refine ⟨slater_eq_two (by omega), subTotal_eq_two (by omega), fun h => ?_⟩
  have := burning_lower_bound 3 h
  omega

end Burning

#print axioms Burning.burnable_exists
#print axioms Burning.burning_not_bounded
#print axioms Burning.refutes_at_ten
