/-
  FORM-21220: Non-Bipartite k-Matching Lower Bounds in Regular Multigraphs
  Resolving Friedland's Section 6 Conjecture (arXiv:1112.5632, lines 574-575)
  and establishing explicit non-bipartite monomer-dimer lower bounds.

  100% standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace Form21220

/-! ### Section 1: Elementary Combinatorial & List-Sum Utilities -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_nil : sumList [] = 0 := rfl

theorem sumList_cons (x : Nat) (xs : List Nat) : sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append (xs ys : List Nat) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.add_assoc]

theorem sumList_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList (l.map (fun x => f x + g x)) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih]
    omega

theorem sumList_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList (l.map (fun x => c * f x)) = c * sumList (l.map f) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.mul_add]

theorem sumList_map_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList (l.map (fun x => f x * c)) = sumList (l.map f) * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.add_mul]

theorem sumList_map_const {α : Type} (l : List α) (c : Nat) :
    sumList (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp [sumList, ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumList (l.map f) ≤ sumList (l.map g) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have hxs : sumList (xs.map f) ≤ sumList (xs.map g) :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumList_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_map_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) :
    sumList (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_perm {l1 l2 : List Nat} (h : l1.Perm l2) : sumList l1 = sumList l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l =>
    simp [sumList]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_map_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Nat) :
    sumList (l1.map f) = sumList (l2.map f) :=
  sumList_perm (h.map f)

theorem sumList_map_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumList (xs.map (fun x => sumList (ys.map (fun y => f x y)))) =
    sumList (ys.map (fun y => sumList (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumList]
    symm
    exact sumList_map_zero ys _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    rw [ih, ← sumList_map_add]

theorem mem_le_sumList_map {α : Type} {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) :
    f x ≤ sumList (l.map f) := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, sumList]
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; omega
    | inr hmem => have := ih hmem; omega

theorem sumList_map_erase {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) :
    f x + sumList ((l.erase x).map f) = sumList (l.map f) := by
  have hp : (x :: l.erase x).Perm l := (List.perm_cons_erase hx).symm
  have := sumList_map_perm hp f
  simpa [sumList] using this

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih]
    have h0 : choose n (n + 1) = 0 := by
      clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        simp only [choose]
        have h1 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' =>
              simp only [choose]
              rw [iha b' (by omega), iha (b' + 1) (by omega)]
        rw [h1 m (m + 1) (by omega), h1 m (m + 2) (by omega)]
    omega

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 1 ≤ choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl 1
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ k' =>
      simp only [choose]
      have := ih (k := k') (by omega)
      omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [fact]
    have : 1 ≤ n + 1 := by omega
    exact Nat.mul_pos (by omega) ih

def finSum (N : Nat) (f : Fin N → Nat) : Nat :=
  sumList ((List.finRange N).map f)

theorem finSum_add (N : Nat) (f g : Fin N → Nat) :
    finSum N (fun i => f i + g i) = finSum N f + finSum N g :=
  sumList_map_add (List.finRange N) f g

theorem finSum_mul_left (N : Nat) (c : Nat) (f : Fin N → Nat) :
    finSum N (fun i => c * f i) = c * finSum N f :=
  sumList_map_mul_left (List.finRange N) c f

theorem finSum_comm (N M : Nat) (f : Fin N → Fin M → Nat) :
    finSum N (fun i => finSum M (fun j => f i j)) =
    finSum M (fun j => finSum N (fun i => f i j)) :=
  sumList_map_comm (List.finRange N) (List.finRange M) f

theorem finSum_const (N c : Nat) : finSum N (fun _ => c) = N * c := by
  simp [finSum, sumList_map_const, List.length_finRange]

theorem finSum_le (N : Nat) (f g : Fin N → Nat) (h : ∀ i, f i ≤ g i) :
    finSum N f ≤ finSum N g :=
  sumList_map_le (List.finRange N) f g (fun i _ => h i)

theorem finSum_congr (N : Nat) (f g : Fin N → Nat) (h : ∀ i, f i = g i) :
    finSum N f = finSum N g :=
  sumList_map_congr (List.finRange N) f g (fun i _ => h i)

theorem finSum_ite_eq (N : Nat) (a : Fin N) (c : Nat) :
    finSum N (fun i => if i = a then c else 0) = c := by
  unfold finSum
  have hmem : a ∈ List.finRange N := List.mem_finRange a
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  have h := sumList_map_erase hmem (fun i => if i = a then c else 0)
  have hzero : sumList (((List.finRange N).erase a).map (fun i => if i = a then c else 0)) = 0 := by
    apply sumList_map_zero
    intro x hx
    have hne : x ≠ a := (List.Nodup.not_mem_erase hnd |> fun hna => fun heq => hna (heq ▸ hx))
    simp [hne]
  rw [ite_eq_left rfl, hzero, Nat.add_zero] at h
  exact h.symm

theorem finSum_ite_eq' (N : Nat) (a : Fin N) (c : Nat) :
    finSum N (fun i => if a = i then c else 0) = c := by
  rw [finSum_congr N _ (fun i => if i = a then c else 0) (fun i => by
    by_cases h : a = i <;> simp [h, eq_comm])]
  exact finSum_ite_eq N a c

/-! ### Section 2: Loopless Multigraphs and Weighted k-Matchings (k-Haffnian) -/

structure Multigraph (N : Nat) where
  adj : Fin N → Fin N → Nat
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = 0

def deg {N : Nat} (G : Multigraph N) (i : Fin N) : Nat :=
  finSum N (fun j => G.adj i j)

def IsRegular {N : Nat} (G : Multigraph N) (r : Nat) : Prop :=
  ∀ i : Fin N, deg G i = r

def Multigraph.scale {N : Nat} (c : Nat) (G : Multigraph N) : Multigraph N where
  adj i j := c * G.adj i j
  symm i j := by rw [G.symm]
  loopless i := by rw [G.loopless, Nat.mul_zero]

theorem deg_scale {N : Nat} (c : Nat) (G : Multigraph N) (i : Fin N) :
    deg (G.scale c) i = c * deg G i := by
  simp [deg, Multigraph.scale, finSum_mul_left]

theorem isRegular_scale {N : Nat} {G : Multigraph N} {r : Nat} (c : Nat)
    (h : IsRegular G r) : IsRegular (G.scale c) (c * r) := by
  intro i
  rw [deg_scale, h i]

def Multigraph.le {N : Nat} (H G : Multigraph N) : Prop :=
  ∀ i j : Fin N, H.adj i j ≤ G.adj i j

/-- Canonical recursive definition of the weighted k-matching count (k-haffnian)
    restricted to a duplicate-free vertex list `vs`. -/
def phiOn {N : Nat} (A : Fin N → Fin N → Nat) : Nat → List (Fin N) → Nat
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, u :: rest =>
      phiOn A (k + 1) rest +
      sumList (rest.map (fun v => A u v * phiOn A k (rest.erase v)))

/-- The number of k-matchings phi(k, G) = haf_k(A(G)) of a loopless multigraph G. -/
def phi {N : Nat} (G : Multigraph N) (k : Nat) : Nat :=
  phiOn G.adj k (List.finRange N)

theorem phiOn_scale {N : Nat} (A : Fin N → Fin N → Nat) (c : Nat) :
    ∀ (k : Nat) (vs : List (Fin N)),
      phiOn (fun i j => c * A i j) k vs = c ^ k * phiOn A k vs
  | 0, _ => by simp [phiOn]
  | _ + 1, [] => by simp [phiOn]
  | k + 1, u :: rest => by
    simp only [phiOn]
    rw [phiOn_scale A c (k + 1) rest]
    have hmap : sumList (rest.map (fun v => (c * A u v) * phiOn (fun i j => c * A i j) k (rest.erase v))) =
                c ^ (k + 1) * sumList (rest.map (fun v => A u v * phiOn A k (rest.erase v))) := by
      rw [← sumList_map_mul_left]
      apply sumList_map_congr
      intro v _
      rw [phiOn_scale A c k (rest.erase v)]
      rw [Nat.pow_succ]
      -- (c * A u v) * (c ^ k * X) = (c ^ k * c) * (A u v * X)
      have h1 : (c * A u v) * (c ^ k * phiOn A k (rest.erase v)) =
                (c ^ k * c) * (A u v * phiOn A k (rest.erase v)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (A u v) (c ^ k), ← Nat.mul_assoc c (c ^ k),
            Nat.mul_comm c (c ^ k), Nat.mul_assoc]
      exact h1
    rw [hmap, ← Nat.mul_add]

theorem phi_scale {N : Nat} (c : Nat) (G : Multigraph N) (k : Nat) :
    phi (G.scale c) k = c ^ k * phi G k :=
  phiOn_scale G.adj c k (List.finRange N)

theorem phiOn_mono {N : Nat} {A B : Fin N → Fin N → Nat} (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ (k : Nat) (vs : List (Fin N)), phiOn A k vs ≤ phiOn B k vs
  | 0, _ => by simp [phiOn]
  | _ + 1, [] => by simp [phiOn]
  | k + 1, u :: rest => by
    simp only [phiOn]
    have h1 := phiOn_mono hAB (k + 1) rest
    have h2 : sumList (rest.map (fun v => A u v * phiOn A k (rest.erase v))) ≤
              sumList (rest.map (fun v => B u v * phiOn B k (rest.erase v))) := by
      apply sumList_map_le
      intro v _
      exact Nat.mul_le_mul (hAB u v) (phiOn_mono hAB k (rest.erase v))
    omega

theorem phi_mono {N : Nat} {H G : Multigraph N} (h : H.le G) (k : Nat) :
    phi H k ≤ phi G k :=
  phiOn_mono h k (List.finRange N)

/-! Permutation invariance of `phiOn` on duplicate-free lists for symmetric matrices. -/

theorem erase_comm_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (a b : α) :
    (l.erase a).erase b = (l.erase b).erase a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      by_cases hxb : x = b
      · subst hxb; simp
      · simp [hxb]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb, ih]

theorem sumList_double_erase_comm {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → α → Nat) :
    sumList (l.map (fun w => sumList ((l.erase w).map (fun x => f w x)))) =
    sumList (l.map (fun x => sumList ((l.erase x).map (fun w => f w x)))) := by
  have h1 : sumList (l.map (fun w => sumList ((l.erase w).map (fun x => f w x)))) =
            sumList (l.map (fun w => sumList (l.map (fun x => if x = w then 0 else f w x)))) := by
    apply sumList_map_congr
    intro w hw
    have he := sumList_map_erase hw (fun x => if x = w then 0 else f w x)
    simp only [↓reduceIte, Nat.zero_add] at he
    rw [← he]
    apply sumList_map_congr
    intro x hx
    have hne : x ≠ w := fun heq => (List.Nodup.not_mem_erase hnd) (heq ▸ hx)
    simp [hne]
  have h2 : sumList (l.map (fun x => sumList ((l.erase x).map (fun w => f w x)))) =
            sumList (l.map (fun x => sumList (l.map (fun w => if w = x then 0 else f w x)))) := by
    apply sumList_map_congr
    intro x hx
    have he := sumList_map_erase hx (fun w => if w = x then 0 else f w x)
    simp only [↓reduceIte, Nat.zero_add] at he
    rw [← he]
    apply sumList_map_congr
    intro w hw
    have hne : w ≠ x := fun heq => (List.Nodup.not_mem_erase hnd) (heq ▸ hw)
    simp [hne]
  rw [h1, h2, sumList_map_comm]
  apply sumList_map_congr
  intro x _
  apply sumList_map_congr
  intro w _
  by_cases hwx : w = x
  · subst hwx; simp
  · have hxw : x ≠ w := Ne.symm hwx
    simp [hwx, hxw]

theorem phiOn_swap {N : Nat} (A : Fin N → Fin N → Nat) (hsym : ∀ i j, A i j = A j i) :
    ∀ (k : Nat) (u v : Fin N) (rest : List (Fin N)),
      (u :: v :: rest).Nodup →
      phiOn A k (u :: v :: rest) = phiOn A k (v :: u :: rest)
  | 0, _, _, _, _ => by simp [phiOn]
  | k + 1, u, v, rest, hnd => by
    have huv : u ≠ v := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro heq; subst heq; exact h1 (List.mem_cons_self ..)
    have hvu : v ≠ u := Ne.symm huv
    have hu_rest : u ∉ rest := fun h => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem v h)
    have hv_rest : v ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have expand : ∀ (a b : Fin N), a ≠ b → b ∉ rest →
        phiOn A (k + 1) (a :: b :: rest) =
          phiOn A (k + 1) rest +
          A a b * phiOn A k rest +
          sumList (rest.map (fun w => A b w * phiOn A k (rest.erase w))) +
          sumList (rest.map (fun w => A a w * phiOn A k (rest.erase w))) +
          (match k with
           | 0 => 0
           | k' + 1 =>
             sumList (rest.map (fun w =>
               sumList ((rest.erase w).map (fun x =>
                 A a w * (A b x * phiOn A k' ((rest.erase w).erase x))))))) := by
      intro a b hab hb_rest
      simp only [phiOn, List.map_cons, sumList, List.erase_cons_head]
      have herase : ∀ w ∈ rest, (b :: rest).erase w = b :: rest.erase w := by
        intro w hw
        have hbw : b ≠ w := fun heq => hb_rest (heq ▸ hw)
        simp [hbw]
      have hsub : sumList (rest.map (fun w => A a w * phiOn A k ((b :: rest).erase w))) =
                  sumList (rest.map (fun w => A a w * phiOn A k (b :: rest.erase w))) := by
        apply sumList_map_congr
        intro w hw
        rw [herase w hw]
      rw [hsub]
      cases k with
      | zero =>
        simp only [phiOn]
        omega
      | succ k' =>
        simp only [phiOn]
        have hsplit : sumList (rest.map (fun w =>
              A a w * (phiOn A (k' + 1) (rest.erase w) +
                sumList ((rest.erase w).map (fun x => A b x * phiOn A k' ((rest.erase w).erase x)))))) =
            sumList (rest.map (fun w => A a w * phiOn A (k' + 1) (rest.erase w))) +
            sumList (rest.map (fun w =>
              sumList ((rest.erase w).map (fun x =>
                A a w * (A b x * phiOn A k' ((rest.erase w).erase x)))))) := by
          rw [← sumList_map_add]
          apply sumList_map_congr
          intro w _
          rw [Nat.mul_add, sumList_map_mul_left]
        rw [hsplit]
        omega
    rw [expand u v huv hv_rest, expand v u hvu hu_rest, hsym u v]
    cases k with
    | zero =>
      dsimp only
      omega
    | succ k' =>
      dsimp only
      have hcomm :
          sumList (rest.map (fun w =>
            sumList ((rest.erase w).map (fun x =>
              A u w * (A v x * phiOn A k' ((rest.erase w).erase x)))))) =
          sumList (rest.map (fun w =>
            sumList ((rest.erase w).map (fun x =>
              A v w * (A u x * phiOn A k' ((rest.erase w).erase x)))))) := by
        rw [sumList_double_erase_comm rest hnd_rest]
        apply sumList_map_congr
        intro x _
        apply sumList_map_congr
        intro w _
        rw [erase_comm_nodup w x]
        rw [Nat.mul_left_comm (A u w) (A v x)]
      rw [hcomm]
      omega

theorem phiOn_perm {N : Nat} (A : Fin N → Fin N → Nat) (hsym : ∀ i j, A i j = A j i) :
    ∀ (k : Nat) {vs ws : List (Fin N)}, vs.Perm ws → vs.Nodup →
      phiOn A k vs = phiOn A k ws := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [phiOn]
  | succ k ihk =>
    intro vs ws hp hnd
    induction hp with
    | nil => rfl
    | @cons u l1 l2 hp' ih =>
      have hnd1 : l1.Nodup := (List.nodup_cons.mp hnd).2
      simp only [phiOn]
      rw [ih hnd1]
      have hcongr : sumList (l1.map (fun v => A u v * phiOn A k (l1.erase v))) =
                    sumList (l1.map (fun v => A u v * phiOn A k (l2.erase v))) := by
        apply sumList_map_congr
        intro v _
        rw [ihk (hp'.erase v) (hnd1.erase v)]
      rw [hcongr, sumList_map_perm hp']
    | @swap u v rest =>
      have h1 := (List.nodup_cons.mp hnd).1
      have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      have h3 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hnd' : (u :: v :: rest).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun h => ?_, fun h => h1 (List.mem_cons_of_mem u h), h3⟩
        cases List.mem_cons.mp h with
        | inl heq => exact h1 (heq ▸ List.mem_cons_self ..)
        | inr hmem => exact h2 hmem
      exact (phiOn_swap A hsym (k + 1) u v rest hnd').symm
    | trans hp1 hp2 ih1 ih2 =>
      exact (ih1 hnd).trans (ih2 (hp1.nodup_iff.mp hnd))

/-! ### Section 3: Disjoint Union Convolution, Path/Cycle Polynomials, and FKM 2-Regular Bounds -/

def polyOne (k : Nat) : Nat := if k = 0 then 1 else 0

def polyMul (f g : Nat → Nat) (k : Nat) : Nat :=
  sumList ((List.range (k + 1)).map (fun i => f i * g (k - i)))

def PolyGe (f g : Nat → Nat) : Prop :=
  ∀ k : Nat, g k ≤ f k

theorem polyGe_refl (f : Nat → Nat) : PolyGe f f := fun _ => Nat.le_refl _

theorem polyGe_trans {f g h : Nat → Nat} (h1 : PolyGe f g) (h2 : PolyGe g h) : PolyGe f h :=
  fun k => Nat.le_trans (h2 k) (h1 k)

theorem polyMul_mono {f1 f2 g1 g2 : Nat → Nat} (hf : PolyGe f1 f2) (hg : PolyGe g1 g2) :
    PolyGe (polyMul f1 g1) (polyMul f2 g2) := by
  intro k
  unfold polyMul
  apply sumList_map_le
  intro i _
  exact Nat.mul_le_mul (hf i) (hg (k - i))

theorem polyMul_zero (f g : Nat → Nat) : polyMul f g 0 = f 0 * g 0 := by
  simp [polyMul, sumList]

theorem polyMul_succ_range (f : Nat → Nat) (k : Nat) :
    sumList ((List.range (k + 1)).map f) = f 0 + sumList ((List.range k).map (fun i => f (i + 1))) := by
  induction k with
  | zero => simp [sumList]
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumList_append, ih]
    rw [List.range_succ, List.map_append, sumList_append]
    simp [sumList, Nat.add_assoc]

theorem polyMul_one_left (g : Nat → Nat) (k : Nat) : polyMul polyOne g k = g k := by
  unfold polyMul
  rw [polyMul_succ_range]
  simp only [polyOne, ↓reduceIte, Nat.sub_zero, Nat.one_mul]
  have h0 : sumList ((List.range k).map (fun i => (if i + 1 = 0 then 1 else 0) * g (k - (i + 1)))) = 0 := by
    apply sumList_map_zero
    intro i _
    simp
  rw [h0, Nat.add_zero]

theorem polyMul_comm (f g : Nat → Nat) (k : Nat) : polyMul f g k = polyMul g f k := by
  unfold polyMul
  have hrev : (List.range (k + 1)).Perm ((List.range (k + 1)).map (fun i => k - i)) := by
    have hlen : (List.range (k + 1)).reverse = (List.range (k + 1)).map (fun i => k - i) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp at hi1
        simp [List.getElem_reverse]
    rw [← hlen]
    exact (List.reverse_perm (List.range (k + 1))).symm
  rw [sumList_map_perm hrev]
  rw [List.map_map]
  apply sumList_map_congr
  intro i hi
  have hik : i ≤ k := by
    have := List.mem_range.mp hi
    omega
  simp only [Function.comp_apply]
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Nat.mul_comm]

theorem polyMul_one_right (f : Nat → Nat) (k : Nat) : polyMul f polyOne k = f k := by
  rw [polyMul_comm, polyMul_one_left]

theorem polyMul_one_left_fn (g : Nat → Nat) : polyMul polyOne g = g :=
  funext (polyMul_one_left g)

theorem polyMul_comm_fn (f g : Nat → Nat) : polyMul f g = polyMul g f :=
  funext (polyMul_comm f g)

theorem polyMul_one_right_fn (f : Nat → Nat) : polyMul f polyOne = f :=
  funext (polyMul_one_right f)

theorem polyMul_assoc (f g h : Nat → Nat) (k : Nat) :
    polyMul (polyMul f g) h k = polyMul f (polyMul g h) k := by
  -- Both sides equal sum over a + b + c = k of f a * g b * h c
  -- We prove by induction on k? Easier: double sum reindexing!
  unfold polyMul
  have hL : sumList ((List.range (k + 1)).map (fun s =>
              sumList ((List.range (s + 1)).map (fun a => f a * g (s - a))) * h (k - s))) =
            sumList ((List.range (k + 1)).map (fun s =>
              sumList ((List.range (k + 1)).map (fun a =>
                if a ≤ s then f a * (g (s - a) * h (k - s)) else 0)))) := by
    apply sumList_map_congr
    intro s hs
    have hsk : s ≤ k := by have := List.mem_range.mp hs; omega
    rw [← sumList_map_mul_right]
    have hsplit : List.range (k + 1) = List.range (s + 1) ++ (List.range (k - s)).map (fun d => s + 1 + d) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp at hi1
        by_cases his : i < s + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp
          omega
    have hfirst : sumList ((List.range (s + 1)).map (fun a =>
        if a ≤ s then f a * (g (s - a) * h (k - s)) else 0)) =
        sumList ((List.range (s + 1)).map (fun a => f a * g (s - a) * h (k - s))) := by
      apply sumList_map_congr
      intro a ha
      have has : a ≤ s := by have := List.mem_range.mp ha; omega
      simp [has, Nat.mul_assoc]
    have hsecond : sumList (((List.range (k - s)).map (fun d => s + 1 + d)).map (fun a =>
        if a ≤ s then f a * (g (s - a) * h (k - s)) else 0)) = 0 := by
      rw [List.map_map]
      apply sumList_map_zero
      intro d _
      have : ¬ (s + 1 + d ≤ s) := by omega
      simp [this]
    rw [hsplit, List.map_append, sumList_append, hfirst, hsecond, Nat.add_zero]
    rfl
  rw [hL, sumList_map_comm]
  apply sumList_map_congr
  intro a ha
  have hak : a ≤ k := by have := List.mem_range.mp ha; omega
  rw [← sumList_map_mul_left]
  have hsplit : List.range (k + 1) = List.range a ++ (List.range (k - a + 1)).map (fun b => a + b) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp at hi1
      by_cases hia : i < a
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp
        omega
  rw [hsplit, List.map_append, sumList_append]
  have hfirst : sumList ((List.range a).map (fun s =>
      if a ≤ s then f a * (g (s - a) * h (k - s)) else 0)) = 0 := by
    apply sumList_map_zero
    intro s hs
    have hsa : ¬ (a ≤ s) := by have := List.mem_range.mp hs; omega
    simp [hsa]
  have hsecond : sumList (((List.range (k - a + 1)).map (fun b => a + b)).map (fun s =>
      if a ≤ s then f a * (g (s - a) * h (k - s)) else 0)) =
      sumList ((List.range (k - a + 1)).map (fun b => f a * (g b * h (k - a - b)))) := by
    rw [List.map_map]
    apply sumList_map_congr
    intro b _
    have hab : a ≤ a + b := by omega
    have hsub1 : a + b - a = b := by omega
    have hsub2 : k - (a + b) = k - a - b := by omega
    simp [hab, hsub1, hsub2]
  rw [hfirst, Nat.zero_add, hsecond]

theorem polyMul_assoc_fn (f g h : Nat → Nat) :
    polyMul (polyMul f g) h = polyMul f (polyMul g h) :=
  funext (polyMul_assoc f g h)

theorem phiOn_disjoint_append_aux {N : Nat} (A : Fin N → Fin N → Nat) (ys : List (Fin N)) :
    ∀ (n : Nat) (xs : List (Fin N)), xs.length ≤ n →
      (∀ u ∈ xs, ∀ v ∈ ys, A u v = 0) →
      ∀ k : Nat, phiOn A k (xs ++ ys) =
        polyMul (fun a => phiOn A a xs) (fun b => phiOn A b ys) k := by
  intro n
  induction n with
  | zero =>
    intro xs hlen _ k
    cases xs with
    | nil =>
      simp only [List.nil_append]
      have h1 : (fun a => phiOn A a ([] : List (Fin N))) = polyOne := by
        funext a
        cases a <;> simp [phiOn, polyOne]
      rw [h1, polyMul_one_left]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen hdisj k
    cases xs with
    | nil =>
      simp only [List.nil_append]
      have h1 : (fun a => phiOn A a ([] : List (Fin N))) = polyOne := by
        funext a
        cases a <;> simp [phiOn, polyOne]
      rw [h1, polyMul_one_left]
    | cons u rest =>
      have hlen_rest : rest.length ≤ n := by simp at hlen; omega
      have hdisj_rest : ∀ x ∈ rest, ∀ v ∈ ys, A x v = 0 :=
        fun x hx v hv => hdisj x (List.mem_cons_of_mem u hx) v hv
      cases k with
      | zero =>
        simp [phiOn, polyMul_zero]
      | succ k' =>
        simp only [List.cons_append, phiOn]
        rw [ih rest hlen_rest hdisj_rest (k' + 1)]
        have hmap_append :
            sumList ((rest ++ ys).map (fun v => A u v * phiOn A k' ((rest ++ ys).erase v))) =
            sumList (rest.map (fun v => A u v * phiOn A k' (rest.erase v ++ ys))) := by
          rw [List.map_append, sumList_append]
          have hy0 : sumList (ys.map (fun v => A u v * phiOn A k' ((rest ++ ys).erase v))) = 0 := by
            apply sumList_map_zero
            intro v hv
            rw [hdisj u (List.mem_cons_self ..) v hv, Nat.zero_mul]
          rw [hy0, Nat.add_zero]
          apply sumList_map_congr
          intro v hv
          rw [List.erase_append_left ys hv]
        rw [hmap_append]
        have hmap_ih :
            sumList (rest.map (fun v => A u v * phiOn A k' (rest.erase v ++ ys))) =
            sumList (rest.map (fun v => A u v *
              polyMul (fun a => phiOn A a (rest.erase v)) (fun b => phiOn A b ys) k')) := by
          apply sumList_map_congr
          intro v hv
          have hlen_er : (rest.erase v).length ≤ n :=
            Nat.le_trans (List.length_erase_le) hlen_rest
          have hdisj_v : ∀ x ∈ rest.erase v, ∀ y ∈ ys, A x y = 0 :=
            fun x hx y hy => hdisj_rest x (List.mem_of_mem_erase hx) y hy
          rw [ih (rest.erase v) hlen_er hdisj_v k']
        rw [hmap_ih]
        -- Now match with RHS polyMul
        unfold polyMul
        rw [polyMul_succ_range (fun i => phiOn A i (u :: rest) * phiOn A (k' + 1 - i) ys) (k' + 1)]
        rw [polyMul_succ_range (fun i => phiOn A i rest * phiOn A (k' + 1 - i) ys) (k' + 1)]
        simp only [phiOn, Nat.sub_zero, Nat.one_mul]
        have htail :
            sumList ((List.range (k' + 1)).map (fun i =>
              (phiOn A (i + 1) rest +
                sumList (rest.map (fun v => A u v * phiOn A i (rest.erase v)))) *
              phiOn A (k' + 1 - (i + 1)) ys)) =
            sumList ((List.range (k' + 1)).map (fun i =>
              phiOn A (i + 1) rest * phiOn A (k' + 1 - (i + 1)) ys)) +
            sumList (rest.map (fun v => A u v *
              sumList ((List.range (k' + 1)).map (fun i =>
                phiOn A i (rest.erase v) * phiOn A (k' - i) ys)))) := by
          have h1 : sumList ((List.range (k' + 1)).map (fun i =>
              (phiOn A (i + 1) rest +
                sumList (rest.map (fun v => A u v * phiOn A i (rest.erase v)))) *
              phiOn A (k' + 1 - (i + 1)) ys)) =
            sumList ((List.range (k' + 1)).map (fun i =>
              phiOn A (i + 1) rest * phiOn A (k' + 1 - (i + 1)) ys)) +
            sumList ((List.range (k' + 1)).map (fun i =>
              sumList (rest.map (fun v => A u v * phiOn A i (rest.erase v))) *
              phiOn A (k' - i) ys)) := by
            rw [← sumList_map_add]
            apply sumList_map_congr
            intro i _
            have hsub : k' + 1 - (i + 1) = k' - i := by omega
            rw [Nat.add_mul, hsub]
          rw [h1]
          congr 1
          have h2 : sumList ((List.range (k' + 1)).map (fun i =>
              sumList (rest.map (fun v => A u v * phiOn A i (rest.erase v))) *
              phiOn A (k' - i) ys)) =
            sumList ((List.range (k' + 1)).map (fun i =>
              sumList (rest.map (fun v => A u v * (phiOn A i (rest.erase v) * phiOn A (k' - i) ys))))) := by
            apply sumList_map_congr
            intro i _
            rw [← sumList_map_mul_right]
            apply sumList_map_congr
            intro v _
            rw [Nat.mul_assoc]
          rw [h2, sumList_map_comm]
          apply sumList_map_congr
          intro v _
          rw [sumList_map_mul_left]
        rw [htail]
        omega

theorem phiOn_disjoint_append {N : Nat} (A : Fin N → Fin N → Nat)
    (xs ys : List (Fin N)) (hdisj : ∀ u ∈ xs, ∀ v ∈ ys, A u v = 0) (k : Nat) :
    phiOn A k (xs ++ ys) =
      polyMul (fun a => phiOn A a xs) (fun b => phiOn A b ys) k :=
  phiOn_disjoint_append_aux A ys xs.length xs (Nat.le_refl _) hdisj k

/-! Path and cycle matching polynomials and exact FKM inequalities. -/

def pathPoly : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | _ + 2, 0 => 1
  | n + 2, k + 1 => pathPoly (n + 1) (k + 1) + pathPoly n k

theorem pathPoly_zero (n : Nat) : pathPoly n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

def cyclePoly : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | 2, k => if k = 0 then 1 else if k = 1 then 2 else 0
  | _ + 3, 0 => 1
  | m + 3, k + 1 => pathPoly (m + 2) (k + 1) + 2 * pathPoly (m + 1) k

theorem cyclePoly_zero (m : Nat) : cyclePoly m 0 = 1 := by
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' <;> rfl

theorem cyclePoly_rec (n k : Nat) :
    cyclePoly (n + 5) (k + 1) = cyclePoly (n + 4) (k + 1) + cyclePoly (n + 3) k := by
  cases k with
  | zero =>
    simp only [cyclePoly, pathPoly, pathPoly_zero]
  | succ k' =>
    simp only [cyclePoly, pathPoly]
    omega

theorem polyMul_c3 (f : Nat → Nat) (k : Nat) :
    polyMul (cyclePoly 3) f k =
      match k with
      | 0 => f 0
      | k' + 1 => f (k' + 1) + 3 * f k' := by
  unfold polyMul
  cases k with
  | zero =>
    simp [cyclePoly, sumList]
  | succ k' =>
    rw [polyMul_succ_range]
    rw [polyMul_succ_range (fun i => cyclePoly 3 (i + 1) * f (k' + 1 - (i + 1))) k']
    have h0 : cyclePoly 3 0 = 1 := rfl
    have h1 : cyclePoly 3 1 = 3 := rfl
    have h2 : ∀ j, cyclePoly 3 (j + 2) = 0 := by
      intro j
      simp [cyclePoly, pathPoly]
    have htail : sumList ((List.range k').map (fun i =>
        cyclePoly 3 (i + 1 + 1) * f (k' + 1 - (i + 1 + 1)))) = 0 := by
      apply sumList_map_zero
      intro i _
      rw [h2 i, Nat.zero_mul]
    rw [h0, h1, htail]
    simp

theorem cyclePoly_ge_c3_mul_aux : ∀ (n : Nat),
    PolyGe (cyclePoly (n + 6)) (polyMul (cyclePoly 3) (cyclePoly (n + 3))) := by
  intro n
  have hstrong : ∀ (m : Nat), ∀ n ≤ m,
      PolyGe (cyclePoly (n + 6)) (polyMul (cyclePoly 3) (cyclePoly (n + 3))) := by
    intro m
    induction m with
    | zero =>
      intro n hn k
      have : n = 0 := by omega
      subst this
      rw [polyMul_c3]
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ k =>
          cases k with
          | zero => decide
          | succ k =>
            cases k with
            | zero => decide
            | succ k => simp [cyclePoly, pathPoly]
    | succ m ih =>
      intro n hn k
      by_cases hnm : n ≤ m
      · exact ih n hnm k
      · have hne : n = m + 1 := by omega
        subst hne
        cases m with
        | zero =>
          rw [polyMul_c3]
          cases k with
          | zero => decide
          | succ k =>
            cases k with
            | zero => decide
            | succ k =>
              cases k with
              | zero => decide
              | succ k =>
                cases k with
                | zero => decide
                | succ k => simp [cyclePoly, pathPoly]
        | succ m' =>
          rw [polyMul_c3]
          cases k with
          | zero =>
            dsimp only
            simp only [cyclePoly_zero]
            exact Nat.le_refl 1
          | succ k' =>
            dsimp only
            have h1 := ih (m' + 1) (by omega) (k' + 1)
            rw [polyMul_c3] at h1
            dsimp only at h1
            have hrec1 : cyclePoly (m' + 1 + 1 + 6) (k' + 1) =
                         cyclePoly (m' + 1 + 6) (k' + 1) + cyclePoly (m' + 6) k' :=
              cyclePoly_rec (m' + 3) k'
            have hrec2 : cyclePoly (m' + 1 + 1 + 3) (k' + 1) =
                         cyclePoly (m' + 1 + 3) (k' + 1) + cyclePoly (m' + 3) k' :=
              cyclePoly_rec m' k'
            rw [hrec1, hrec2]
            cases k' with
            | zero =>
              simp only [cyclePoly_zero] at h1 ⊢
              omega
            | succ k'' =>
              have hrec3 : cyclePoly (m' + 1 + 1 + 3) (k'' + 1) =
                           cyclePoly (m' + 1 + 3) (k'' + 1) + cyclePoly (m' + 3) k'' :=
                cyclePoly_rec m' k''
              rw [hrec3]
              have h2 := ih m' (by omega) (k'' + 1)
              rw [polyMul_c3] at h2
              dsimp only at h2
              omega
  exact hstrong n n (Nat.le_refl n)

/-! Small cycle polynomial inequalities (kernel-verified finite coefficient checks). -/

theorem polyGe_c2_mul_c2_c4 : PolyGe (polyMul (cyclePoly 2) (cyclePoly 2)) (cyclePoly 4) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => simp [cyclePoly, pathPoly]

theorem polyGe_c2_mul_c3_c5 : PolyGe (polyMul (cyclePoly 2) (cyclePoly 3)) (cyclePoly 5) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => simp [cyclePoly, pathPoly]

theorem polyGe_c2_mul_c4_c3_c3 :
    PolyGe (polyMul (cyclePoly 2) (cyclePoly 4)) (polyMul (cyclePoly 3) (cyclePoly 3)) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        rw [polyMul_c3]
        simp [cyclePoly, pathPoly]

theorem polyGe_c2_mul_c5_c3_c4 :
    PolyGe (polyMul (cyclePoly 2) (cyclePoly 5)) (polyMul (cyclePoly 3) (cyclePoly 4)) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ k =>
          rw [polyMul_c3]
          simp [cyclePoly, pathPoly]

theorem polyGe_c4_mul_c4_c3_c5 :
    PolyGe (polyMul (cyclePoly 4) (cyclePoly 4)) (polyMul (cyclePoly 3) (cyclePoly 5)) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ k =>
          rw [polyMul_c3]
          simp [cyclePoly, pathPoly]

theorem polyGe_c4_mul_c5_c3_c3_c3 :
    PolyGe (polyMul (cyclePoly 4) (cyclePoly 5))
           (polyMul (cyclePoly 3) (polyMul (cyclePoly 3) (cyclePoly 3))) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ k =>
          rw [polyMul_c3]; dsimp only
          rw [polyMul_c3, polyMul_c3]; dsimp only
          simp [cyclePoly, pathPoly]

theorem polyGe_c5_mul_c5_c3_c3_c4 :
    PolyGe (polyMul (cyclePoly 5) (cyclePoly 5))
           (polyMul (cyclePoly 3) (polyMul (cyclePoly 3) (cyclePoly 4))) := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ k =>
          cases k with
          | zero => decide
          | succ k =>
            rw [polyMul_c3]; dsimp only
            rw [polyMul_c3, polyMul_c3]; dsimp only
            simp [cyclePoly, pathPoly]

theorem polyGe_c4_c3 : PolyGe (cyclePoly 4) (cyclePoly 3) := by
  intro k
  cases k with
  | zero => simp [cyclePoly]
  | succ k =>
    cases k with
    | zero => simp [cyclePoly, pathPoly]
    | succ k => simp [cyclePoly, pathPoly]

theorem polyGe_c5_c3 : PolyGe (cyclePoly 5) (cyclePoly 3) := by
  intro k
  cases k with
  | zero => simp [cyclePoly]
  | succ k =>
    cases k with
    | zero => simp [cyclePoly, pathPoly]
    | succ k => simp [cyclePoly, pathPoly]

theorem polyGe_c2_one : PolyGe (cyclePoly 2) polyOne := by
  intro k
  cases k <;> simp [cyclePoly, polyOne]

/-- Power of `(1 + 3t)` equals `k ↦ choose q k * 3 ^ k`. -/
def c3Pow : Nat → Nat → Nat
  | 0 => polyOne
  | q + 1 => polyMul (cyclePoly 3) (c3Pow q)

theorem c3Pow_eq (q k : Nat) : c3Pow q k = choose q k * 3 ^ k := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => simp [c3Pow, polyOne, choose]
    | succ k => simp [c3Pow, polyOne, choose]
  | succ q ih =>
    simp only [c3Pow]
    rw [polyMul_c3]
    cases k with
    | zero =>
      dsimp only
      rw [ih 0]
      simp [choose]
    | succ k' =>
      dsimp only
      rw [ih (k' + 1), ih k']
      simp only [choose, Nat.add_mul, Nat.pow_succ]
      rw [Nat.mul_left_comm 3 (choose q k') (3 ^ k'), Nat.mul_comm 3 (3 ^ k')]
      omega

/-- Exact FKM 2-regular minimizer matching polynomial on N vertices (N ≥ 0). -/
def fkmMin (N : Nat) : Nat → Nat :=
  if N = 0 then polyOne
  else if N = 1 then polyOne
  else if N = 2 then cyclePoly 2
  else if N % 3 = 0 then c3Pow (N / 3)
  else if N % 3 = 1 then polyMul (c3Pow ((N - 4) / 3)) (cyclePoly 4)
  else polyMul (c3Pow ((N - 5) / 3)) (cyclePoly 5)

theorem fkmMin_ge_c3Pow (N : Nat) : PolyGe (fkmMin N) (c3Pow (N / 3)) := by
  unfold fkmMin
  by_cases h0 : N = 0
  · subst h0; exact polyGe_refl _
  by_cases h1 : N = 1
  · subst h1; exact polyGe_refl _
  by_cases h2 : N = 2
  · subst h2; exact polyGe_c2_one
  simp only [h0, h1, h2, ↓reduceIte]
  by_cases hm0 : N % 3 = 0
  · simp [hm0, polyGe_refl]
  by_cases hm1 : N % 3 = 1
  · simp only [hm1, ↓reduceIte]
    have hq : N / 3 = (N - 4) / 3 + 1 := by omega
    rw [hq]
    simp only [c3Pow]
    rw [polyMul_comm_fn (cyclePoly 3) (c3Pow ((N - 4) / 3))]
    exact polyMul_mono (polyGe_refl _) polyGe_c4_c3
  · simp only [hm0, hm1, ↓reduceIte]
    have hq : N / 3 = (N - 5) / 3 + 1 := by omega
    rw [hq]
    simp only [c3Pow]
    rw [polyMul_comm_fn (cyclePoly 3) (c3Pow ((N - 5) / 3))]
    exact polyMul_mono (polyGe_refl _) polyGe_c5_c3

/-- Product of cycle polynomials for a list of cycle lengths. -/
def cycleProd : List Nat → Nat → Nat
  | [] => polyOne
  | m :: ms => polyMul (cyclePoly m) (cycleProd ms)

theorem c3Pow_mul_c3Pow_fn (a b : Nat) :
    polyMul (c3Pow a) (c3Pow b) = c3Pow (a + b) := by
  induction a with
  | zero =>
    simp [c3Pow, polyMul_one_left_fn]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [c3Pow]
    rw [polyMul_assoc_fn, ih]

theorem cyclePoly_ge_fkmMin (m : Nat) (hm : 2 ≤ m) :
    PolyGe (cyclePoly m) (fkmMin m) := by
  have hstrong : ∀ M, ∀ m ≤ M, 2 ≤ m → PolyGe (cyclePoly m) (fkmMin m) := by
    intro M
    induction M with
    | zero => intro m hm h2; omega
    | succ M ih =>
      intro m hm h2
      by_cases h6 : m < 6
      · have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact polyGe_refl _
        · intro k; simp [fkmMin, c3Pow, polyMul_one_right]
        · intro k; simp [fkmMin, c3Pow, polyMul_one_left]
        · intro k; simp [fkmMin, c3Pow, polyMul_one_left]
      · have hm6 : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
        rcases hm6 with ⟨n, rfl⟩
        have hstep := cyclePoly_ge_c3_mul_aux n
        have hih := ih (n + 3) (by omega) (by omega)
        have hcomb : PolyGe (cyclePoly (n + 6)) (polyMul (cyclePoly 3) (fkmMin (n + 3))) :=
          polyGe_trans hstep (polyMul_mono (polyGe_refl _) hih)
        have heq : polyMul (cyclePoly 3) (fkmMin (n + 3)) = fkmMin (n + 6) := by
          unfold fkmMin
          have hne : n + 3 ≠ 0 ∧ n + 3 ≠ 1 ∧ n + 3 ≠ 2 ∧ n + 6 ≠ 0 ∧ n + 6 ≠ 1 ∧ n + 6 ≠ 2 := by omega
          simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
          have hmod : (n + 6) % 3 = (n + 3) % 3 := by omega
          rw [hmod]
          by_cases hm0 : (n + 3) % 3 = 0
          · simp only [hm0, ↓reduceIte]
            have hq : (n + 6) / 3 = (n + 3) / 3 + 1 := by omega
            rw [hq]; rfl
          by_cases hm1 : (n + 3) % 3 = 1
          · simp only [hm1, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
            have hq : (n + 6 - 4) / 3 = (n + 3 - 4) / 3 + 1 := by omega
            rw [hq, ← polyMul_assoc_fn]; rfl
          · simp only [hm0, hm1, ↓reduceIte]
            have hq : (n + 6 - 5) / 3 = (n + 3 - 5) / 3 + 1 := by omega
            rw [hq, ← polyMul_assoc_fn]; rfl
        rw [← heq]
        exact hcomb
  exact hstrong m m (Nat.le_refl m) hm

theorem fkmMin_mul_fkmMin (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PolyGe (polyMul (fkmMin a) (fkmMin b)) (fkmMin (a + b)) := by
  have hrep : ∀ n, 2 ≤ n →
      ∃ q d, n = 3 * q + d ∧ (d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 5) ∧
        fkmMin n = polyMul (c3Pow q) (if d = 0 then polyOne else cyclePoly d) := by
    intro n hn
    by_cases h2 : n = 2
    · subst h2
      refine ⟨0, 2, rfl, Or.inr (Or.inl rfl), ?_⟩
      simp [fkmMin, c3Pow, polyMul_one_left_fn]
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      by_cases hm0 : n % 3 = 0
      · refine ⟨n / 3, 0, by omega, Or.inl rfl, ?_⟩
        simp [fkmMin, hne0, hne1, h2, hm0, polyMul_one_right_fn]
      · by_cases hm1 : n % 3 = 1
        · refine ⟨(n - 4) / 3, 4, by omega, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          simp [fkmMin, hne0, hne1, h2, hm1]
        · refine ⟨(n - 5) / 3, 5, by omega, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          simp [fkmMin, hne0, hne1, h2, hm0, hm1]
  have hmul_c3 : ∀ q1 q2 (r1 r2 : Nat → Nat),
      polyMul (polyMul (c3Pow q1) r1) (polyMul (c3Pow q2) r2) =
      polyMul (c3Pow (q1 + q2)) (polyMul r1 r2) := by
    intro q1 q2 r1 r2
    rw [polyMul_assoc_fn, ← polyMul_assoc_fn r1 (c3Pow q2) r2,
        polyMul_comm_fn r1 (c3Pow q2), polyMul_assoc_fn (c3Pow q2) r1 r2,
        ← polyMul_assoc_fn (c3Pow q1) (c3Pow q2), c3Pow_mul_c3Pow_fn]
  rcases hrep a ha with ⟨qa, da, hea, hda, hfa⟩
  rcases hrep b hb with ⟨qb, db, heb, hdb, hfb⟩
  rw [hfa, hfb, hmul_c3]
  have hfkm_eval : ∀ (q d : Nat), a + b = 3 * q + d →
      (d = 0 → fkmMin (a + b) = c3Pow q) ∧
      (d = 4 → fkmMin (a + b) = polyMul (c3Pow q) (cyclePoly 4)) ∧
      (d = 5 → fkmMin (a + b) = polyMul (c3Pow q) (cyclePoly 5)) := by
    intro q d hq
    have hne : a + b ≠ 0 ∧ a + b ≠ 1 ∧ a + b ≠ 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hd; subst hd
      have hm0 : (a + b) % 3 = 0 := by omega
      have hdiv : (a + b) / 3 = q := by omega
      unfold fkmMin; simp only [hne.1, hne.2.1, hne.2.2, hm0, hdiv, ↓reduceIte]
    · intro hd; subst hd
      have hm1 : (a + b) % 3 = 1 := by omega
      have hdiv : (a + b - 4) / 3 = q := by omega
      unfold fkmMin; simp only [hne.1, hne.2.1, hne.2.2, hm1, hdiv, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    · intro hd; subst hd
      have hm0 : (a + b) % 3 ≠ 0 := by omega
      have hm1 : (a + b) % 3 ≠ 1 := by omega
      have hdiv : (a + b - 5) / 3 = q := by omega
      unfold fkmMin; simp only [hne.1, hne.2.1, hne.2.2, hm0, hm1, hdiv, ↓reduceIte]
  rcases hda with rfl | rfl | rfl | rfl <;> rcases hdb with rfl | rfl | rfl | rfl
  · -- (0, 0)
    rw [(hfkm_eval (qa + qb) 0 (by omega)).1 rfl]
    simp only [↓reduceIte, polyMul_one_right_fn]
    exact polyGe_refl _
  · -- (0, 2): qa >= 1
    have hqa : 1 ≤ qa := by omega
    rw [(hfkm_eval (qa - 1 + qb) 5 (by omega)).2.2 rfl]
    have hsplit : qa + qb = (qa - 1 + qb) + 1 := by omega
    rw [hsplit]
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, polyMul_one_left_fn, c3Pow]
    rw [polyMul_comm_fn (cyclePoly 3) (c3Pow (qa - 1 + qb)), polyMul_assoc_fn,
        polyMul_comm_fn (cyclePoly 3) (cyclePoly 2)]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c3_c5
  · -- (0, 4)
    rw [(hfkm_eval (qa + qb) 4 (by omega)).2.1 rfl]
    simp only [↓reduceIte, polyMul_one_left_fn]
    exact polyGe_refl _
  · -- (0, 5)
    rw [(hfkm_eval (qa + qb) 5 (by omega)).2.2 rfl]
    simp only [↓reduceIte, polyMul_one_left_fn]
    exact polyGe_refl _
  · -- (2, 0): qb >= 1
    have hqb : 1 ≤ qb := by omega
    rw [(hfkm_eval (qa + qb - 1) 5 (by omega)).2.2 rfl]
    have hsplit : qa + qb = (qa + qb - 1) + 1 := by omega
    rw [hsplit]
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, polyMul_one_right_fn, c3Pow]
    rw [polyMul_comm_fn (cyclePoly 3) (c3Pow (qa + qb - 1)), polyMul_assoc_fn,
        polyMul_comm_fn (cyclePoly 3) (cyclePoly 2)]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c3_c5
  · -- (2, 2) -> (0, 4)
    rw [(hfkm_eval (qa + qb) 4 (by omega)).2.1 rfl]
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c2_c4
  · -- (2, 4) -> (2, 0)
    rw [(hfkm_eval (qa + qb + 2) 0 (by omega)).1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 2]
    simp only [show (2 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c4_c3_c3
  · -- (2, 5) -> (1, 4)
    rw [(hfkm_eval (qa + qb + 1) 4 (by omega)).2.1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 1, polyMul_assoc_fn]
    simp only [show (2 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c5_c3_c4
  · -- (4, 0)
    rw [(hfkm_eval (qa + qb) 4 (by omega)).2.1 rfl]
    simp only [↓reduceIte, polyMul_one_right_fn]
    exact polyGe_refl _
  · -- (4, 2) -> (2, 0)
    rw [(hfkm_eval (qa + qb + 2) 0 (by omega)).1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 2]
    simp only [show (2 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    rw [polyMul_comm_fn (cyclePoly 4) (cyclePoly 2)]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c4_c3_c3
  · -- (4, 4) -> (1, 5)
    rw [(hfkm_eval (qa + qb + 1) 5 (by omega)).2.2 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 1, polyMul_assoc_fn]
    simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte, c3Pow, polyMul_one_right_fn]
    exact polyMul_mono (polyGe_refl _) polyGe_c4_mul_c4_c3_c5
  · -- (4, 5) -> (3, 0)
    rw [(hfkm_eval (qa + qb + 3) 0 (by omega)).1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 3]
    simp only [show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    exact polyMul_mono (polyGe_refl _) polyGe_c4_mul_c5_c3_c3_c3
  · -- (5, 0)
    rw [(hfkm_eval (qa + qb) 5 (by omega)).2.2 rfl]
    simp only [↓reduceIte, polyMul_one_right_fn]
    exact polyGe_refl _
  · -- (5, 2) -> (1, 4)
    rw [(hfkm_eval (qa + qb + 1) 4 (by omega)).2.1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 1, polyMul_assoc_fn]
    simp only [show (2 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    rw [polyMul_comm_fn (cyclePoly 5) (cyclePoly 2)]
    exact polyMul_mono (polyGe_refl _) polyGe_c2_mul_c5_c3_c4
  · -- (5, 4) -> (3, 0)
    rw [(hfkm_eval (qa + qb + 3) 0 (by omega)).1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 3]
    simp only [show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, ↓reduceIte,
               c3Pow, polyMul_one_right_fn]
    rw [polyMul_comm_fn (cyclePoly 5) (cyclePoly 4)]
    exact polyMul_mono (polyGe_refl _) polyGe_c4_mul_c5_c3_c3_c3
  · -- (5, 5) -> (2, 4)
    rw [(hfkm_eval (qa + qb + 2) 4 (by omega)).2.1 rfl, ← c3Pow_mul_c3Pow_fn (qa + qb) 2, polyMul_assoc_fn]
    simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte, c3Pow, polyMul_one_right_fn, polyMul_assoc_fn]
    exact polyMul_mono (polyGe_refl _) polyGe_c5_mul_c5_c3_c3_c4

theorem cycleProd_ge_fkmMin (ms : List Nat) (hms : ∀ m ∈ ms, 2 ≤ m) :
    PolyGe (cycleProd ms) (fkmMin (sumList ms)) := by
  induction ms with
  | nil =>
    simp [cycleProd, sumList, fkmMin, polyGe_refl]
  | cons m ms ih =>
    have hm : 2 ≤ m := hms m (List.mem_cons_self ..)
    have hms' : ∀ x ∈ ms, 2 ≤ x := fun x hx => hms x (List.mem_cons_of_mem m hx)
    simp only [cycleProd, sumList]
    cases ms with
    | nil =>
      simp only [cycleProd, sumList, Nat.add_zero]
      intro k
      rw [polyMul_one_right]
      exact cyclePoly_ge_fkmMin m hm k
    | cons m2 ms2 =>
      have hsum2 : 2 ≤ sumList (m2 :: ms2) := by
        have := hms' m2 (List.mem_cons_self ..)
        simp [sumList]; omega
      have h1 := cyclePoly_ge_fkmMin m hm
      have h2 := ih hms'
      exact polyGe_trans (polyMul_mono h1 h2) (fkmMin_mul_fkmMin m (sumList (m2 :: ms2)) hm hsum2)

theorem cycleProd_ge_binom (ms : List Nat) (hms : ∀ m ∈ ms, 2 ≤ m) (k : Nat) :
    choose (sumList ms / 3) k * 3 ^ k ≤ cycleProd ms k := by
  rw [← c3Pow_eq]
  exact polyGe_trans (cycleProd_ge_fkmMin ms hms) (fkmMin_ge_c3Pow (sumList ms)) k

/-! ### Section 4: Cycle Decomposition and Exact Lower Bound for Loopless 2-Regular Multigraphs -/

/-- A duplicate-free list `p` is a simple path in `H` if consecutive vertices have adjacency 1
    and non-consecutive vertices in `p` have adjacency 0. -/
def IsPath {N : Nat} (A : Fin N → Fin N → Nat) : List (Fin N) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest =>
      A u v = 1 ∧ (∀ w ∈ rest, A u w = 0) ∧ IsPath A (v :: rest)

theorem phiOn_isPath_aux {N : Nat} (A : Fin N → Fin N → Nat) :
    ∀ (M : Nat) (p : List (Fin N)), p.length ≤ M → p.Nodup → IsPath A p →
      ∀ k : Nat, phiOn A k p = pathPoly p.length k := by
  intro M
  induction M with
  | zero =>
    intro p hlen _ _ k
    cases p with
    | nil => cases k <;> simp [phiOn, pathPoly]
    | cons _ _ => simp at hlen
  | succ M ih =>
    intro p hlen hnd hp k
    cases p with
    | nil => cases k <;> simp [phiOn, pathPoly]
    | cons u rest =>
      cases rest with
      | nil => cases k <;> simp [phiOn, pathPoly, sumList]
      | cons v rest' =>
        rcases hp with ⟨huv, hzero, hprest⟩
        have hnd_v : (v :: rest').Nodup := (List.nodup_cons.mp hnd).2
        have hnd_r : rest'.Nodup := (List.nodup_cons.mp hnd_v).2
        have hpr : IsPath A rest' := by
          cases rest' with
          | nil => trivial
          | cons _ _ => exact hprest.2.2
        have hlen_v : (v :: rest').length ≤ M := by simp at hlen; omega
        have hlen_r : rest'.length ≤ M := by simp at hlen; omega
        cases k with
        | zero =>
          simp [phiOn, pathPoly_zero]
        | succ k' =>
          rw [phiOn]
          rw [List.map_cons, sumList, List.erase_cons_head]
          have hsum0 : sumList (rest'.map (fun w => A u w * phiOn A k' ((v :: rest').erase w))) = 0 := by
            apply sumList_map_zero
            intro w hw
            rw [hzero w hw, Nat.zero_mul]
          rw [huv, Nat.one_mul, hsum0, Nat.add_zero]
          rw [ih (v :: rest') hlen_v hnd_v hprest (k' + 1)]
          rw [ih rest' hlen_r hnd_r hpr k']
          simp [pathPoly]

theorem phiOn_isPath {N : Nat} (A : Fin N → Fin N → Nat)
    (p : List (Fin N)) (hnd : p.Nodup) (hp : IsPath A p) (k : Nat) :
    phiOn A k p = pathPoly p.length k :=
  phiOn_isPath_aux A p.length p (Nat.le_refl _) hnd hp k

theorem isPath_dropLast {N : Nat} (A : Fin N → Fin N → Nat) :
    ∀ (p : List (Fin N)), IsPath A p → IsPath A p.dropLast := by
  intro p
  induction p with
  | nil => intro _; simp [IsPath]
  | cons u rest ih =>
    intro hp
    cases rest with
    | nil => simp [IsPath]
    | cons v rest' =>
      cases rest' with
      | nil => simp [IsPath]
      | cons w rest'' =>
        rcases hp with ⟨huv, hzero, hprest⟩
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        refine ⟨huv, ?_, ih hprest⟩
        intro x hx
        have hmem : x ∈ w :: rest'' := (List.dropLast_sublist _).subset hx
        exact hzero x hmem

theorem erase_last_of_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α) (h : l ≠ []), l.Nodup → l.erase (l.getLast h) = l.dropLast := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hnd
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hne : a ≠ (b :: rest').getLast (List.cons_ne_nil _ _) := by
        have hmem : (b :: rest').getLast (List.cons_ne_nil _ _) ∈ b :: rest' :=
          List.getLast_mem (List.cons_ne_nil _ _)
        exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hmem)
      simp only [List.getLast_cons (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      rw [List.erase_cons_tail (by simp [hne])]
      rw [ih (List.cons_ne_nil _ _) (List.nodup_cons.mp hnd).2]

theorem phiOn_cycle_ge3 {N : Nat} (A : Fin N → Fin N → Nat)
    (u : Fin N) (rest : List (Fin N)) (hnd : (u :: rest).Nodup)
    (hlen : 2 ≤ rest.length) (hpath : IsPath A rest)
    (hhead : A u (rest.head (by intro h; simp [h] at hlen)) = 1)
    (hlast : A u (rest.getLast (by intro h; simp [h] at hlen)) = 1)
    (hmid : ∀ w ∈ rest, w ≠ rest.head (by intro h; simp [h] at hlen) →
                        w ≠ rest.getLast (by intro h; simp [h] at hlen) → A u w = 0) :
    ∀ k : Nat, phiOn A k (u :: rest) = cyclePoly (rest.length + 1) k := by
  cases rest with
  | nil => simp at hlen
  | cons v rest' =>
    cases rest' with
    | nil => simp at hlen
    | cons w rest'' =>
      intro k
      have hne_r : v :: w :: rest'' ≠ [] := List.cons_ne_nil _ _
      have hnd_r : (v :: w :: rest'').Nodup := (List.nodup_cons.mp hnd).2
      have hnd_t : (w :: rest'').Nodup := (List.nodup_cons.mp hnd_r).2
      have hlast_mem : (w :: rest'').getLast (List.cons_ne_nil _ _) ∈ w :: rest'' :=
        List.getLast_mem (List.cons_ne_nil _ _)
      cases k with
      | zero =>
        simp [phiOn, cyclePoly_zero]
      | succ k' =>
        rw [phiOn]
        rw [List.map_cons, sumList, List.erase_cons_head]
        rw [phiOn_isPath A (v :: w :: rest'') hnd_r hpath (k' + 1)]
        have hhead' : A u v = 1 := hhead
        rw [hhead', Nat.one_mul]
        rw [phiOn_isPath A (w :: rest'') hnd_t hpath.2.2 k']
        let z := (w :: rest'').getLast (List.cons_ne_nil _ _)
        have hsum_z :
            sumList ((w :: rest'').map (fun x => A u x * phiOn A k' ((v :: w :: rest'').erase x))) =
            A u z * phiOn A k' ((v :: w :: rest'').erase z) := by
          have he := sumList_map_erase hlast_mem
            (fun x => A u x * phiOn A k' ((v :: w :: rest'').erase x))
          have hrest0 : sumList (((w :: rest'').erase z).map
              (fun x => A u x * phiOn A k' ((v :: w :: rest'').erase x))) = 0 := by
            apply sumList_map_zero
            intro x hx
            have hxz : x ≠ z := fun heq => (List.Nodup.not_mem_erase hnd_t) (heq ▸ hx)
            have hxm : x ∈ w :: rest'' := List.mem_of_mem_erase hx
            have hxv : x ≠ v := fun heq => (List.nodup_cons.mp hnd_r).1 (heq ▸ hxm)
            rw [hmid x (List.mem_cons_of_mem v hxm) hxv hxz, Nat.zero_mul]
          rw [hrest0, Nat.add_zero] at he
          exact he.symm
        rw [hsum_z]
        have hz1 : A u z = 1 := hlast
        rw [hz1, Nat.one_mul]
        have herase_z : (v :: w :: rest'').erase z = (v :: w :: rest'').dropLast :=
          erase_last_of_nodup (v :: w :: rest'') hne_r hnd_r
        rw [herase_z]
        have hnd_dl : (v :: w :: rest'').dropLast.Nodup :=
          hnd_r.sublist (List.dropLast_sublist _)
        rw [phiOn_isPath A _ hnd_dl (isPath_dropLast A _ hpath) k']
        simp only [List.length_cons, List.length_dropLast, Nat.add_sub_cancel]
        have hlen_eq : rest''.length + 1 + 1 + 1 = rest''.length + 3 := by omega
        rw [hlen_eq]
        have h1 : rest''.length + 1 + 1 = rest''.length + 2 := by omega
        rw [h1]
        simp only [cyclePoly]
        omega

theorem phiOn_cycle_2 {N : Nat} (A : Fin N → Fin N → Nat) (u v : Fin N) (huv : A u v = 2) :
    ∀ k : Nat, phiOn A k [u, v] = cyclePoly 2 k := by
  intro k
  cases k with
  | zero => simp [phiOn, cyclePoly]
  | succ k =>
    cases k with
    | zero => simp [phiOn, sumList, huv, cyclePoly]
    | succ k => simp [phiOn, sumList, cyclePoly]

/-! Helper lemmas for degree-2 multigraphs and cycle tracing. -/

theorem finSum_eq_two_cases {N : Nat} (f : Fin N → Nat) (hsum : finSum N f = 2) :
    (∃ a, f a = 2 ∧ ∀ x, x ≠ a → f x = 0) ∨
    (∃ a b, a ≠ b ∧ f a = 1 ∧ f b = 1 ∧ ∀ x, x ≠ a → x ≠ b → f x = 0) := by
  have haux : ∀ (l : List (Fin N)), l.Nodup → sumList (l.map f) = 2 →
      (∃ a ∈ l, f a = 2 ∧ ∀ x ∈ l, x ≠ a → f x = 0) ∨
      (∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ f a = 1 ∧ f b = 1 ∧ ∀ x ∈ l, x ≠ a → x ≠ b → f x = 0) := by
    intro l
    induction l with
    | nil => intro _ h; simp [sumList] at h
    | cons u rest ih =>
      intro hnd h
      simp only [List.map_cons, sumList] at h
      have hu_not : u ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hzero_all : ∀ (xs : List (Fin N)), sumList (xs.map f) = 0 → ∀ x ∈ xs, f x = 0 := by
        intro xs hs x hx
        have hle := mem_le_sumList_map hx f
        omega
      have hone_ex : ∀ (xs : List (Fin N)), xs.Nodup → sumList (xs.map f) = 1 →
          ∃ b ∈ xs, f b = 1 ∧ ∀ x ∈ xs, x ≠ b → f x = 0 := by
        intro xs
        induction xs with
        | nil => intro _ hs; simp [sumList] at hs
        | cons y ys ihy =>
          intro hndy hs
          simp only [List.map_cons, sumList] at hs
          by_cases hfy : f y = 0
          · rw [hfy, Nat.zero_add] at hs
            rcases ihy (List.nodup_cons.mp hndy).2 hs with ⟨b, hb, hfb, hrest⟩
            refine ⟨b, List.mem_cons_of_mem y hb, hfb, ?_⟩
            intro x hx hxb
            cases List.mem_cons.mp hx with
            | inl hxy => subst hxy; exact hfy
            | inr hxs => exact hrest x hxs hxb
          · have hfy1 : f y = 1 := by omega
            have hys0 : sumList (ys.map f) = 0 := by omega
            refine ⟨y, List.mem_cons_self .., hfy1, ?_⟩
            intro x hx hxy
            cases List.mem_cons.mp hx with
            | inl h => exact absurd h hxy
            | inr hxs => exact hzero_all ys hys0 x hxs
      by_cases hfu0 : f u = 0
      · rw [hfu0, Nat.zero_add] at h
        rcases ih hnd_r h with ⟨a, ha, hfa, hrest⟩ | ⟨a, ha, b, hb, hab, hfa, hfb, hrest⟩
        · left
          refine ⟨a, List.mem_cons_of_mem u ha, hfa, ?_⟩
          intro x hx hxa
          cases List.mem_cons.mp hx with
          | inl hxu => subst hxu; exact hfu0
          | inr hxr => exact hrest x hxr hxa
        · right
          refine ⟨a, List.mem_cons_of_mem u ha, b, List.mem_cons_of_mem u hb, hab, hfa, hfb, ?_⟩
          intro x hx hxa hxb
          cases List.mem_cons.mp hx with
          | inl hxu => subst hxu; exact hfu0
          | inr hxr => exact hrest x hxr hxa hxb
      · by_cases hfu1 : f u = 1
        · have hrest1 : sumList (rest.map f) = 1 := by omega
          rcases hone_ex rest hnd_r hrest1 with ⟨b, hb, hfb, hrest0⟩
          have hub : u ≠ b := fun heq => hu_not (heq ▸ hb)
          right
          refine ⟨u, List.mem_cons_self .., b, List.mem_cons_of_mem u hb, hub, hfu1, hfb, ?_⟩
          intro x hx hxu hxb
          cases List.mem_cons.mp hx with
          | inl h => exact absurd h hxu
          | inr hxr => exact hrest0 x hxr hxb
        · have hfu2 : f u = 2 := by omega
          have hrest0 : sumList (rest.map f) = 0 := by omega
          left
          refine ⟨u, List.mem_cons_self .., hfu2, ?_⟩
          intro x hx hxu
          cases List.mem_cons.mp hx with
          | inl h => exact absurd h hxu
          | inr hxr => exact hzero_all rest hrest0 x hxr
  rcases haux (List.finRange N) (List.nodup_finRange N) hsum with
    ⟨a, _, hfa, hrest⟩ | ⟨a, _, b, _, hab, hfa, hfb, hrest⟩
  · left; exact ⟨a, hfa, fun x hxa => hrest x (List.mem_finRange x) hxa⟩
  · right; exact ⟨a, b, hab, hfa, hfb, fun x hxa hxb => hrest x (List.mem_finRange x) hxa hxb⟩

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro l2 hnd hsub
    have ha_mem : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hsub_er : ∀ x ∈ rest, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => ha_not (heq ▸ hx)
      rw [List.mem_erase_of_ne hxa]
      exact hsub x (List.mem_cons_of_mem a hx)
    have hle := ih (l2.erase a) hnd_r hsub_er
    have hlen_er : (l2.erase a).length + 1 = l2.length := by
      have hp : (a :: l2.erase a).Perm l2 := (List.perm_cons_erase ha_mem).symm
      have := hp.length_eq
      simp at this
      omega
    simp only [List.length_cons]
    omega

theorem nodup_fin_length_le {N : Nat} (l : List (Fin N)) (hnd : l.Nodup) : l.length ≤ N := by
  have h := nodup_length_le_of_subset l (List.finRange N) hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using h

/-- Given a loopless 2-regular multigraph `H` and a non-empty closed duplicate-free vertex list `vs`,
    extract a cycle component `c` of length ≥ 2 contained in `vs` with no edges leaving `c`,
    such that `phiOn H.adj k c = cyclePoly c.length k`. -/
theorem extract_cycle_component {N : Nat} (H : Multigraph N) (hreg : IsRegular H 2)
    (vs : List (Fin N)) (_hnd : vs.Nodup)
    (hclosed : ∀ u ∈ vs, ∀ w, 0 < H.adj u w → w ∈ vs)
    (hne : vs ≠ []) :
    ∃ c : List (Fin N), c.Nodup ∧ 2 ≤ c.length ∧
      (∀ x ∈ c, x ∈ vs) ∧
      (∀ x ∈ c, ∀ w, w ∉ c → H.adj x w = 0) ∧
      (∀ k, phiOn H.adj k c = cyclePoly c.length k) := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons u0 vs_tail =>
    let vs0 := u0 :: vs_tail
    have hu0_mem : u0 ∈ vs0 := List.mem_cons_self ..
    rcases finSum_eq_two_cases (fun j => H.adj u0 j) (hreg u0) with
      ⟨v, huv2, hrest0⟩ | ⟨v1, v2, hv12, huv1, huv2, hrest0⟩
    · -- Case A: 2-cycle [u0, v]
      have huv_ne : u0 ≠ v := by
        intro heq; subst heq; rw [H.loopless] at huv2; omega
      have hv_mem : v ∈ vs0 := hclosed u0 hu0_mem v (by omega)
      have hvu2 : H.adj v u0 = 2 := by rw [H.symm]; exact huv2
      have hv_zero : ∀ w, w ≠ u0 → H.adj v w = 0 := by
        intro w hwu
        have hsum := hreg v
        unfold deg finSum at hsum
        have he := sumList_map_erase (List.mem_finRange u0) (fun j => H.adj v j)
        rw [hvu2] at he
        have hr0 : sumList (((List.finRange N).erase u0).map (fun j => H.adj v j)) = 0 := by omega
        have hw_er : w ∈ (List.finRange N).erase u0 := by
          rw [List.mem_erase_of_ne hwu]
          exact List.mem_finRange w
        have hle := mem_le_sumList_map hw_er (fun j => H.adj v j)
        omega
      refine ⟨[u0, v], ?_, Nat.le_refl 2, ?_, ?_, ?_⟩
      · simp [huv_ne]
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx w hwn
        simp at hx
        rcases hx with rfl | rfl
        · exact hrest0 w (fun heq => hwn (by simp [heq]))
        · exact hv_zero w (fun heq => hwn (by simp [heq]))
      · intro k; exact phiOn_cycle_2 H.adj u0 v huv2 k
    · -- Case B: u0 has two distinct neighbors v1, v2 with adj = 1.
      have hu0_ne_v1 : u0 ≠ v1 := by intro heq; subst heq; rw [H.loopless] at huv1; omega
      have hu0_ne_v2 : u0 ≠ v2 := by intro heq; subst heq; rw [H.loopless] at huv2; omega
      have hv1_mem : v1 ∈ vs0 := hclosed u0 hu0_mem v1 (by omega)
      have hnext : ∀ cur prev, H.adj cur prev = 1 →
          ∃ nxt, nxt ≠ prev ∧ nxt ≠ cur ∧ H.adj cur nxt = 1 ∧
            ∀ w, w ≠ prev → w ≠ nxt → H.adj cur w = 0 := by
        intro cur prev hcp
        rcases finSum_eq_two_cases (fun j => H.adj cur j) (hreg cur) with
          ⟨a, ha2, ha0⟩ | ⟨a, b, hab, ha1, hb1, hab0⟩
        · by_cases hpa : prev = a
          · subst hpa; omega
          · have := ha0 prev hpa; omega
        · by_cases hpa : prev = a
          · subst hpa
            have hbc : b ≠ cur := by intro h; subst h; rw [H.loopless] at hb1; omega
            exact ⟨b, Ne.symm hab, hbc, hb1, hab0⟩
          · by_cases hpb : prev = b
            · subst hpb
              have hac : a ≠ cur := by intro h; subst h; rw [H.loopless] at ha1; omega
              exact ⟨a, hab, hac, ha1, fun w h1 h2 => hab0 w h2 h1⟩
            · have := hab0 prev hpa hpb; omega
      -- Walk forward extending `cur :: rest` (stored in reverse, so `IsPath H.adj (cur :: rest)`!)
      -- until `nxt = u0`.
      have hwalk : ∀ (fuel : Nat) (cur prev : Fin N) (rest : List (Fin N)),
          (cur :: rest).Nodup →
          u0 ∉ cur :: rest →
          (∀ x ∈ cur :: rest, x ∈ vs0) →
          (cur :: rest).length + fuel = N →
          (cur :: rest).getLast (List.cons_ne_nil _ _) = v1 →
          IsPath H.adj (cur :: rest) →
          H.adj cur prev = 1 →
          ((rest = [] ∧ prev = u0) ∨ (∃ rest', rest = prev :: rest')) →
          -- Every vertex in `rest` has NO edges outside `u0 :: cur :: rest`
          (∀ x ∈ rest, ∀ w, w ∉ u0 :: cur :: rest → H.adj x w = 0) →
          -- Every vertex in `rest` has NO edge to `cur` except `prev`
          (∀ x ∈ rest, x ≠ prev → H.adj x cur = 0) →
          ∃ (p : List (Fin N)) (hpne : p ≠ []), p.Nodup ∧ 2 ≤ p.length ∧ u0 ∉ p ∧
            (∀ x ∈ p, x ∈ vs0) ∧
            IsPath H.adj p ∧
            p.head hpne = v2 ∧
            p.getLast hpne = v1 ∧
            (∀ x ∈ p, ∀ w, w ∉ u0 :: p → H.adj x w = 0) := by
        intro fuel
        induction fuel with
        | zero =>
          intro cur prev rest hndp hu0p _ hlen _ _ _ _ _ _
          have hnd_u0 : (u0 :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hu0p, hndp⟩
          have hle := nodup_fin_length_le (u0 :: cur :: rest) hnd_u0
          simp only [List.length_cons] at hle hlen
          omega
        | succ fuel ih =>
          intro cur prev rest hndp hu0p hsub hlen hlast hpath hcp hprev hrest_out hrest_cur
          rcases hnext cur prev hcp with ⟨nxt, hnp, hnc, hcn, hcur0⟩
          by_cases hnu0 : nxt = u0
          · -- Closed the cycle! cur must be v2.
            rw [hnu0] at hnp hnc hcn hcur0
            have hcur_v2 : cur = v2 := by
              have huc : H.adj u0 cur = 1 := by rw [H.symm]; exact hcn
              by_cases hcv1 : cur = v1
              · rcases hprev with ⟨rfl, rfl⟩ | ⟨rest', hreq⟩
                · exact absurd rfl hnp
                · have hlast_mem : (cur :: prev :: rest').getLast (List.cons_ne_nil _ _) ∈ prev :: rest' := by
                    simp only [List.getLast_cons (List.cons_ne_nil _ _)]
                    exact List.getLast_mem (List.cons_ne_nil _ _)
                  rw [← hreq, hlast, ← hcv1] at hlast_mem
                  exact absurd hlast_mem (List.nodup_cons.mp hndp).1
              · by_cases hcv2 : cur = v2
                · exact hcv2
                · have := hrest0 cur hcv1 hcv2; omega
            have hlen2 : 2 ≤ (cur :: rest).length := by
              cases rest with
              | nil =>
                have : cur = v1 := by simpa using hlast
                rw [hcur_v2] at this
                exact absurd this.symm hv12
              | cons _ _ => simp
            refine ⟨cur :: rest, List.cons_ne_nil _ _, hndp, hlen2, hu0p, hsub, hpath, hcur_v2, hlast, ?_⟩
            intro x hx w hwn
            cases List.mem_cons.mp hx with
            | inl hxc =>
              rw [hxc]
              have hwu0 : w ≠ u0 := fun heq => hwn (heq ▸ List.mem_cons_self ..)
              have hwp : w ≠ prev := by
                rcases hprev with ⟨_, rfl⟩ | ⟨rest', hreq⟩
                · exact hwu0
                · intro heq; rw [heq] at hwn
                  exact hwn (List.mem_cons_of_mem u0 (List.mem_cons_of_mem cur (hreq ▸ List.mem_cons_self ..)))
              exact hcur0 w hwp hwu0
            | inr hxr =>
              exact hrest_out x hxr w hwn
          · -- Continue walking to nxt! First show nxt ∉ cur :: rest.
            have hnxt_not : nxt ∉ cur :: rest := by
              intro hmem
              cases List.mem_cons.mp hmem with
              | inl h => exact hnc h
              | inr hxr =>
                have := hrest_cur nxt hxr hnp
                rw [H.symm] at this
                omega
            have hnxt_mem : nxt ∈ vs0 := hclosed cur (hsub cur (List.mem_cons_self ..)) nxt (by omega)
            have hnd_new : (nxt :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hnxt_not, hndp⟩
            have hu0_new : u0 ∉ nxt :: cur :: rest := by
              intro h
              cases List.mem_cons.mp h with
              | inl heq => exact hnu0 heq.symm
              | inr hm => exact hu0p hm
            have hsub_new : ∀ x ∈ nxt :: cur :: rest, x ∈ vs0 := by
              intro x hx
              cases List.mem_cons.mp hx with
              | inl heq => subst heq; exact hnxt_mem
              | inr hm => exact hsub x hm
            have hlen_new : (nxt :: cur :: rest).length + fuel = N := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hlast_new : (nxt :: cur :: rest).getLast (List.cons_ne_nil _ _) = v1 := by
              simp only [List.getLast_cons (List.cons_ne_nil _ _)]; exact hlast
            have hnxt_rest0 : ∀ w ∈ rest, H.adj nxt w = 0 := by
              intro w hw
              rw [H.symm]
              exact hrest_out w hw nxt (by
                intro hm
                cases List.mem_cons.mp hm with
                | inl heq => exact hnu0 heq
                | inr hm2 => exact hnxt_not hm2)
            have hpath_new : IsPath H.adj (nxt :: cur :: rest) :=
              ⟨by rw [H.symm]; exact hcn, hnxt_rest0, hpath⟩
            have hrest_out_new : ∀ x ∈ cur :: rest, ∀ w, w ∉ u0 :: nxt :: cur :: rest → H.adj x w = 0 := by
              intro x hx w hwn
              cases List.mem_cons.mp hx with
              | inl hxc =>
                rw [hxc]
                have hwnxt : w ≠ nxt := fun heq => hwn (heq ▸ List.mem_cons_of_mem u0 (List.mem_cons_self ..))
                have hwp : w ≠ prev := by
                  rcases hprev with ⟨_, rfl⟩ | ⟨rest', hreq⟩
                  · exact fun heq => hwn (heq ▸ List.mem_cons_self ..)
                  · exact fun heq => hwn (heq ▸ List.mem_cons_of_mem u0 (List.mem_cons_of_mem nxt
                      (List.mem_cons_of_mem cur (hreq ▸ List.mem_cons_self ..))))
                exact hcur0 w hwp hwnxt
              | inr hxr =>
                exact hrest_out x hxr w (fun hm => by
                  cases List.mem_cons.mp hm with
                  | inl heq => exact hwn (heq ▸ List.mem_cons_self ..)
                  | inr hm2 => exact hwn (List.mem_cons_of_mem u0 (List.mem_cons_of_mem nxt hm2)))
            have hrest_cur_new : ∀ x ∈ cur :: rest, x ≠ cur → H.adj x nxt = 0 := by
              intro x hx hxc
              cases List.mem_cons.mp hx with
              | inl h => exact absurd h hxc
              | inr hxr => rw [H.symm]; exact hnxt_rest0 x hxr
            exact ih nxt cur (cur :: rest) hnd_new hu0_new hsub_new hlen_new hlast_new
              hpath_new (by rw [H.symm]; exact hcn) (Or.inr ⟨rest, rfl⟩)
              hrest_out_new hrest_cur_new
      have hNpos : 1 ≤ N := by
        have := nodup_fin_length_le [v1] (by simp)
        simpa using this
      rcases hwalk (N - 1) v1 u0 [] (by simp) (by simp [hu0_ne_v1])
        (by intro x hx; simp at hx; subst hx; exact hv1_mem)
        (by simp; omega) rfl trivial (by rw [H.symm]; exact huv1)
        (Or.inl ⟨rfl, rfl⟩) (by intro x hx; cases hx) (by intro x hx; cases hx)
        with ⟨p, hpne, hndp, hlenp, hu0p, hsubp, hpathp, hheadp, hlastp, hpout⟩
      refine ⟨u0 :: p, List.nodup_cons.mpr ⟨hu0p, hndp⟩, by simp; omega, ?_, ?_, ?_⟩
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl heq => subst heq; exact hu0_mem
        | inr hm => exact hsubp x hm
      · intro x hx w hwn
        cases List.mem_cons.mp hx with
        | inl heq =>
          rw [heq]
          have hwv1 : w ≠ v1 := by
            intro h; rw [h] at hwn
            have : v1 ∈ p := by rw [← hlastp]; exact List.getLast_mem hpne
            exact hwn (List.mem_cons_of_mem u0 this)
          have hwv2 : w ≠ v2 := by
            intro h; rw [h] at hwn
            have : v2 ∈ p := by rw [← hheadp]; exact List.head_mem hpne
            exact hwn (List.mem_cons_of_mem u0 this)
          exact hrest0 w hwv1 hwv2
        | inr hm => exact hpout x hm w hwn
      · intro k
        have hmid : ∀ w ∈ p, w ≠ p.head (by intro h; simp [h] at hlenp) →
            w ≠ p.getLast (by intro h; simp [h] at hlenp) → H.adj u0 w = 0 := by
          intro w _ hw1 hw2
          rw [hheadp] at hw1
          rw [hlastp] at hw2
          exact hrest0 w hw2 hw1
        have h1 := phiOn_cycle_ge3 H.adj u0 p (List.nodup_cons.mpr ⟨hu0p, hndp⟩) hlenp hpathp
          (by rw [hheadp]; exact huv2) (by rw [hlastp]; exact huv1) hmid k
        simpa using h1

theorem perm_of_nodup_mem {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1.Perm l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hiff
    cases l2 with
    | nil => exact List.Perm.nil
    | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (by simp)
  | cons a rest ih =>
    intro l2 hnd1 hnd2 hiff
    have ha_l2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd1).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd1).2
    have hnd_er : (l2.erase a).Nodup := hnd2.erase a
    have hiff_er : ∀ x, x ∈ rest ↔ x ∈ l2.erase a := by
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := fun heq => ha_not (heq ▸ hx)
        rw [List.mem_erase_of_ne hxa]
        exact (hiff x).mp (List.mem_cons_of_mem a hx)
      · intro hx
        have hxa : x ≠ a := fun heq => (List.Nodup.not_mem_erase hnd2) (heq ▸ hx)
        have hxl2 : x ∈ l2 := List.mem_of_mem_erase hx
        cases List.mem_cons.mp ((hiff x).mpr hxl2) with
        | inl heq => exact absurd heq hxa
        | inr hr => exact hr
    have hperm_r : rest.Perm (l2.erase a) := ih (l2.erase a) hnd_r hnd_er hiff_er
    exact (List.Perm.cons a hperm_r).trans (List.perm_cons_erase ha_l2).symm

theorem two_regular_cycle_decomp_aux {N : Nat} (H : Multigraph N) (hreg : IsRegular H 2) :
    ∀ (M : Nat) (vs : List (Fin N)), vs.length ≤ M → vs.Nodup →
      (∀ u ∈ vs, ∀ w, 0 < H.adj u w → w ∈ vs) →
      ∃ ms : List Nat, (∀ m ∈ ms, 2 ≤ m) ∧ sumList ms = vs.length ∧
        (∀ k, phiOn H.adj k vs = cycleProd ms k) := by
  intro M
  induction M with
  | zero =>
    intro vs hlen _ _
    cases vs with
    | nil =>
      refine ⟨[], by simp, rfl, ?_⟩
      intro k; cases k <;> simp [phiOn, cycleProd, polyOne]
    | cons _ _ => simp at hlen
  | succ M ih =>
    intro vs hlen hnd hclosed
    cases vs with
    | nil =>
      refine ⟨[], by simp, rfl, ?_⟩
      intro k; cases k <;> simp [phiOn, cycleProd, polyOne]
    | cons u rest =>
      let vs0 := u :: rest
      rcases extract_cycle_component H hreg vs0 hnd hclosed (List.cons_ne_nil _ _) with
        ⟨c, hndc, hlenc, hcsub, hcout, hcphi⟩
      let rem := vs0.filter (fun x => !c.contains x)
      have hnd_rem : rem.Nodup := hnd.filter _
      have hdisj_c_rem : ∀ x ∈ c, ∀ y ∈ rem, H.adj x y = 0 := by
        intro x hx y hy
        have hy_not_c : y ∉ c := by
          have := (List.mem_filter.mp hy).2
          simpa using this
        exact hcout x hx y hy_not_c
      have hperm : vs0.Perm (c ++ rem) := by
        have hnd_app : (c ++ rem).Nodup := by
          rw [List.nodup_append]
          refine ⟨hndc, hnd_rem, ?_⟩
          intro x hx y hy hxy
          subst hxy
          have := (List.mem_filter.mp hy).2
          simp [hx] at this
        apply perm_of_nodup_mem vs0 (c ++ rem) hnd hnd_app
        intro x
        constructor
        · intro hx_vs
          rw [List.mem_append]
          by_cases hxc : x ∈ c
          · exact Or.inl hxc
          · exact Or.inr (List.mem_filter.mpr ⟨hx_vs, by simp [hxc]⟩)
        · intro hx_app
          rw [List.mem_append] at hx_app
          rcases hx_app with hxc | hxr
          · exact hcsub x hxc
          · exact (List.mem_filter.mp hxr).1
      have hlen_rem : rem.length ≤ M := by
        have heq := hperm.length_eq
        rw [List.length_append] at heq
        have hvs_len : vs0.length ≤ M + 1 := hlen
        omega
      have hclosed_rem : ∀ x ∈ rem, ∀ w, 0 < H.adj x w → w ∈ rem := by
        intro x hx w hxw
        have hx_vs : x ∈ vs0 := (List.mem_filter.mp hx).1
        have hx_not_c : x ∉ c := by
          have := (List.mem_filter.mp hx).2; simpa using this
        have hw_vs : w ∈ vs0 := hclosed x hx_vs w hxw
        have hw_not_c : w ∉ c := by
          intro hwc
          have := hcout w hwc x hx_not_c
          rw [H.symm] at this
          omega
        exact List.mem_filter.mpr ⟨hw_vs, by simp [hw_not_c]⟩
      rcases ih rem hlen_rem hnd_rem hclosed_rem with ⟨ms, hms2, hms_sum, hms_phi⟩
      refine ⟨c.length :: ms, ?_, ?_, ?_⟩
      · intro m hm
        cases List.mem_cons.mp hm with
        | inl heq => subst heq; exact hlenc
        | inr h => exact hms2 m h
      · simp only [sumList, hms_sum]
        have heq := hperm.length_eq
        rw [List.length_append] at heq
        exact heq.symm
      · intro k
        rw [phiOn_perm H.adj H.symm k hperm hnd]
        rw [phiOn_disjoint_append H.adj c rem hdisj_c_rem k]
        simp only [cycleProd]
        unfold polyMul
        apply sumList_map_congr
        intro i _
        dsimp only
        rw [hcphi i, hms_phi (k - i)]

/-- Exact FKM lower bound for every loopless 2-regular multigraph H on N vertices. -/
theorem two_regular_fkm_lower_bound {N : Nat} (H : Multigraph N) (hreg : IsRegular H 2)
    (k : Nat) : fkmMin N k ≤ phi H k := by
  rcases two_regular_cycle_decomp_aux H hreg N (List.finRange N)
    (by simp [List.length_finRange]) (List.nodup_finRange N)
    (fun _ _ w _ => List.mem_finRange w) with ⟨ms, hms2, hms_sum, hms_phi⟩
  have hsumN : sumList ms = N := by simpa [List.length_finRange] using hms_sum
  unfold phi
  rw [hms_phi k, ← hsumN]
  exact cycleProd_ge_fkmMin ms hms2 k

/-- Unified binomial lower bound for every loopless 2-regular multigraph H on N vertices:
    phi(k, H) >= C(floor(N / 3), k) * 3^k. -/
theorem two_regular_matching_lower_bound {N : Nat} (H : Multigraph N) (hreg : IsRegular H 2)
    (k : Nat) : choose (N / 3) k * 3 ^ k ≤ phi H k := by
  rw [← c3Pow_eq]
  exact Nat.le_trans (fkmMin_ge_c3Pow N k) (two_regular_fkm_lower_bound H hreg k)

/-! ### Section 5: Petersen's 2-Factor Theorem (Eulerian Orientation + Hall's Theorem) -/

/-! #### Part 5a: Eulerian Orientation of Loopless Even-Degree Multigraphs -/

def dirAdj {N : Nat} (es : List (Fin N × Fin N)) (i j : Fin N) : Nat :=
  sumList (es.map (fun e => if e.1 = i ∧ e.2 = j then 1 else 0))

def undirAdj {N : Nat} (es : List (Fin N × Fin N)) (i j : Fin N) : Nat :=
  dirAdj es i j + dirAdj es j i

theorem dirAdj_nil {N : Nat} (i j : Fin N) : dirAdj ([] : List (Fin N × Fin N)) i j = 0 := rfl

theorem dirAdj_append {N : Nat} (es1 es2 : List (Fin N × Fin N)) (i j : Fin N) :
    dirAdj (es1 ++ es2) i j = dirAdj es1 i j + dirAdj es2 i j := by
  simp [dirAdj, List.map_append, sumList_append]

theorem undirAdj_append {N : Nat} (es1 es2 : List (Fin N × Fin N)) (i j : Fin N) :
    undirAdj (es1 ++ es2) i j = undirAdj es1 i j + undirAdj es2 i j := by
  simp only [undirAdj, dirAdj_append]; omega

theorem undirAdj_symm {N : Nat} (es : List (Fin N × Fin N)) (i j : Fin N) :
    undirAdj es i j = undirAdj es j i := by
  simp only [undirAdj, Nat.add_comm]

theorem dirAdj_loopless {N : Nat} (es : List (Fin N × Fin N)) (h : ∀ e ∈ es, e.1 ≠ e.2)
    (i : Fin N) : dirAdj es i i = 0 := by
  unfold dirAdj
  apply sumList_map_zero
  intro e he
  have hne := h e he
  by_cases h1 : e.1 = i ∧ e.2 = i
  · exact absurd (h1.1.trans h1.2.symm) hne
  · simp [h1]

def dirOut {N : Nat} (es : List (Fin N × Fin N)) (i : Fin N) : Nat :=
  finSum N (fun j => dirAdj es i j)

def dirIn {N : Nat} (es : List (Fin N × Fin N)) (i : Fin N) : Nat :=
  finSum N (fun j => dirAdj es j i)

theorem dirOut_nil {N : Nat} (i : Fin N) : dirOut ([] : List (Fin N × Fin N)) i = 0 := by
  unfold dirOut finSum
  apply sumList_map_zero; intro _ _; rfl

theorem dirIn_nil {N : Nat} (i : Fin N) : dirIn ([] : List (Fin N × Fin N)) i = 0 := by
  unfold dirIn finSum
  apply sumList_map_zero; intro _ _; rfl

theorem dirOut_cons {N : Nat} (u v : Fin N) (es : List (Fin N × Fin N)) (i : Fin N) :
    dirOut ((u, v) :: es) i = (if u = i then 1 else 0) + dirOut es i := by
  unfold dirOut dirAdj
  simp only [List.map_cons, sumList]
  rw [finSum_add]
  congr 1
  by_cases hui : u = i
  · subst hui
    have hcongr : finSum N (fun j => if u = u ∧ v = j then 1 else 0) =
                  finSum N (fun j => if v = j then 1 else 0) :=
      finSum_congr N _ _ (fun j => by simp)
    rw [hcongr, finSum_ite_eq']
    simp
  · simp only [hui, ↓reduceIte]
    unfold finSum
    apply sumList_map_zero
    intro j _
    simp

theorem dirIn_cons {N : Nat} (u v : Fin N) (es : List (Fin N × Fin N)) (i : Fin N) :
    dirIn ((u, v) :: es) i = (if v = i then 1 else 0) + dirIn es i := by
  unfold dirIn dirAdj
  simp only [List.map_cons, sumList]
  rw [finSum_add]
  congr 1
  by_cases hvi : v = i
  · subst hvi
    have hcongr : finSum N (fun j => if u = j ∧ v = v then 1 else 0) =
                  finSum N (fun j => if u = j then 1 else 0) :=
      finSum_congr N _ _ (fun j => by simp)
    rw [hcongr, finSum_ite_eq']
    simp
  · simp only [hvi, ↓reduceIte]
    unfold finSum
    apply sumList_map_zero
    intro j _
    simp

theorem dirOut_append {N : Nat} (es1 es2 : List (Fin N × Fin N)) (i : Fin N) :
    dirOut (es1 ++ es2) i = dirOut es1 i + dirOut es2 i := by
  induction es1 with
  | nil => simp [dirOut_nil]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [List.cons_append, dirOut_cons, ih, Nat.add_assoc]

theorem dirIn_append {N : Nat} (es1 es2 : List (Fin N × Fin N)) (i : Fin N) :
    dirIn (es1 ++ es2) i = dirIn es1 i + dirIn es2 i := by
  induction es1 with
  | nil => simp [dirIn_nil]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [List.cons_append, dirIn_cons, ih, Nat.add_assoc]

/-- A directed chain from `s` to `t`. -/
def IsChain {N : Nat} : List (Fin N × Fin N) → Fin N → Fin N → Prop
  | [], s, t => s = t
  | (u, v) :: rest, s, t => u = s ∧ IsChain rest v t

theorem isChain_append {N : Nat} {es1 es2 : List (Fin N × Fin N)} {a b c : Fin N}
    (h1 : IsChain es1 a b) (h2 : IsChain es2 b c) : IsChain (es1 ++ es2) a c := by
  induction es1 generalizing a with
  | nil => rw [h1]; exact h2
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    exact ⟨h1.1, ih h1.2⟩

theorem isChain_balance {N : Nat} :
    ∀ (es : List (Fin N × Fin N)) (s t i : Fin N),
      IsChain es s t →
      dirOut es i + (if t = i then 1 else 0) = dirIn es i + (if s = i then 1 else 0) := by
  intro es
  induction es with
  | nil =>
    intro s t i h
    rw [h, dirOut_nil, dirIn_nil]
  | cons e rest ih =>
    intro s t i h
    rcases e with ⟨u, v⟩
    rcases h with ⟨rfl, hrest⟩
    rw [dirOut_cons, dirIn_cons]
    have h1 := ih v t i hrest
    omega

theorem isChain_closed_balance {N : Nat} {es : List (Fin N × Fin N)} {s : Fin N}
    (h : IsChain es s s) (i : Fin N) : dirOut es i = dirIn es i := by
  have := isChain_balance es s s i h
  omega

theorem isChain_split_at_mem {N : Nat} :
    ∀ (es : List (Fin N × Fin N)) (s t w : Fin N),
      IsChain es s t → w ∈ es.map Prod.snd →
      ∃ pref suf, es = pref ++ suf ∧ IsChain pref s w ∧ IsChain suf w t := by
  intro es
  induction es with
  | nil => intro _ _ _ _ h; simp at h
  | cons e rest ih =>
    intro s t w h hmem
    rcases e with ⟨u, v⟩
    rcases h with ⟨rfl, hrest⟩
    simp only [List.map_cons, List.mem_cons] at hmem
    by_cases hvw : v = w
    · subst hvw
      exact ⟨[(u, v)], rest, rfl, ⟨rfl, rfl⟩, hrest⟩
    · have hw_rest : w ∈ rest.map Prod.snd := by
        rcases hmem with heq | hm
        · exact absurd heq.symm hvw
        · exact hm
      rcases ih v t w hrest hw_rest with ⟨pref, suf, heq, hp, hs⟩
      refine ⟨(u, v) :: pref, suf, ?_, ⟨rfl, hp⟩, hs⟩
      simp [heq]

/-- Subtract one undirected edge `{u, v}` (with `u ≠ v` and `0 < G.adj u v`) from `G`. -/
def subEdge {N : Nat} (G : Multigraph N) (u v : Fin N) : Multigraph N where
  adj i j := G.adj i j - (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 1 else 0)
  symm i j := by
    rw [G.symm i j]
    congr 1
    by_cases h1 : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have h2 : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp [h1, h2]
    · have h2 : ¬((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 (Or.inr ⟨rfl, rfl⟩)
        · exact h1 (Or.inl ⟨rfl, rfl⟩)
      simp [h1, h2]
  loopless i := by simp [G.loopless]

theorem subEdge_add_eq {N : Nat} (G : Multigraph N) (u v : Fin N)
    (hne : u ≠ v) (hpos : 0 < G.adj u v) (i j : Fin N) :
    (subEdge G u v).adj i j + undirAdj [(u, v)] i j = G.adj i j := by
  simp only [subEdge, undirAdj, dirAdj, List.map_cons, List.map_nil, sumList, Nat.add_zero]
  by_cases h1 : i = u ∧ j = v
  · rw [h1.1, h1.2]
    have h2 : ¬ (u = v ∧ v = u) := fun ⟨h, _⟩ => hne h
    simp [h2]
    omega
  · by_cases h2 : i = v ∧ j = u
    · rw [h2.1, h2.2]
      have h1' : ¬ (v = u ∧ u = v) := fun ⟨h, _⟩ => hne h.symm
      have h2' : ¬ (u = v ∧ v = u) := fun ⟨h, _⟩ => hne h
      have hpos' : 0 < G.adj v u := by rw [G.symm]; exact hpos
      simp [h1', h2']
      omega
    · have h1' : ¬ (u = i ∧ v = j) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
      have h2' : ¬ (u = j ∧ v = i) := fun ⟨a, b⟩ => h2 ⟨b.symm, a.symm⟩
      simp [h1, h2, h1', h2']

def totalDeg {N : Nat} (G : Multigraph N) : Nat :=
  finSum N (fun i => deg G i)

theorem exists_edge_of_deg_pos {N : Nat} (G : Multigraph N) (u : Fin N) (h : 0 < deg G u) :
    ∃ v : Fin N, 0 < G.adj u v := by
  have haux : ∀ (l : List (Fin N)), 0 < sumList (l.map (fun v => G.adj u v)) →
      ∃ v ∈ l, 0 < G.adj u v := by
    intro l
    induction l with
    | nil => intro hs; simp [sumList] at hs
    | cons x xs ih =>
      intro hs
      simp only [List.map_cons, sumList] at hs
      by_cases hx : 0 < G.adj u x
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · have : 0 < sumList (xs.map (fun v => G.adj u v)) := by omega
        rcases ih this with ⟨v, hv, hgv⟩
        exact ⟨v, List.mem_cons_of_mem x hv, hgv⟩
  rcases haux (List.finRange N) h with ⟨v, _, hgv⟩
  exact ⟨v, hgv⟩

theorem exists_pos_deg_of_totalDeg_pos {N : Nat} (G : Multigraph N) (h : 0 < totalDeg G) :
    ∃ u : Fin N, 0 < deg G u := by
  have haux : ∀ (l : List (Fin N)), 0 < sumList (l.map (fun u => deg G u)) →
      ∃ u ∈ l, 0 < deg G u := by
    intro l
    induction l with
    | nil => intro hs; simp [sumList] at hs
    | cons x xs ih =>
      intro hs
      simp only [List.map_cons, sumList] at hs
      by_cases hx : 0 < deg G x
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · have : 0 < sumList (xs.map (fun u => deg G u)) := by omega
        rcases ih this with ⟨u, hu, hgu⟩
        exact ⟨u, List.mem_cons_of_mem x hu, hgu⟩
  rcases haux (List.finRange N) h with ⟨u, _, hgu⟩
  exact ⟨u, hgu⟩

/-- Add undirected edges from `es` (loopless) to a multigraph `R`. -/
def addUndir {N : Nat} (R : Multigraph N) (es : List (Fin N × Fin N))
    (hnl : ∀ e ∈ es, e.1 ≠ e.2) : Multigraph N where
  adj i j := R.adj i j + undirAdj es i j
  symm i j := by rw [R.symm, undirAdj_symm]
  loopless i := by simp [R.loopless, undirAdj, dirAdj_loopless es hnl i]

theorem isChain_last_mem {N : Nat} :
    ∀ (es : List (Fin N × Fin N)) (s t : Fin N),
      es ≠ [] → IsChain es s t → t ∈ es.map Prod.snd := by
  intro es
  induction es with
  | nil => intro _ _ h; exact absurd rfl h
  | cons e rest ih =>
    intro s t _ hch
    rcases e with ⟨a, b⟩
    cases rest with
    | nil =>
      have hbt : b = t := hch.2
      subst hbt
      simp
    | cons e2 rest2 =>
      exact List.mem_cons_of_mem b (ih b t (List.cons_ne_nil _ _) hch.2)

/-- Peel a non-empty closed directed walk from any non-empty loopless even-degree multigraph. -/
theorem peel_closed_walk {N : Nat} (G : Multigraph N) (heven : ∀ i, deg G i % 2 = 0)
    (hpos : 0 < totalDeg G) :
    ∃ (R : Multigraph N) (cyc : List (Fin N × Fin N)) (s : Fin N),
      cyc ≠ [] ∧ IsChain cyc s s ∧ (∀ e ∈ cyc, e.1 ≠ e.2) ∧
      (∀ i j, R.adj i j + undirAdj cyc i j = G.adj i j) := by
  rcases exists_pos_deg_of_totalDeg_pos G hpos with ⟨u0, hu0_pos⟩
  rcases exists_edge_of_deg_pos G u0 hu0_pos with ⟨u1, hu01⟩
  have hne01 : u0 ≠ u1 := by intro h; subst h; rw [G.loopless] at hu01; omega
  have hwalk : ∀ (fuel : Nat) (R : Multigraph N) (es : List (Fin N × Fin N)) (cur : Fin N),
      es ≠ [] →
      IsChain es u0 cur →
      (∀ e ∈ es, e.1 ≠ e.2) →
      (u0 :: es.map Prod.snd).Nodup →
      (u0 :: es.map Prod.snd).length + fuel = N →
      (∀ i j, R.adj i j + undirAdj es i j = G.adj i j) →
      ∃ (R' : Multigraph N) (cyc : List (Fin N × Fin N)) (s : Fin N),
        cyc ≠ [] ∧ IsChain cyc s s ∧ (∀ e ∈ cyc, e.1 ≠ e.2) ∧
        (∀ i j, R'.adj i j + undirAdj cyc i j = G.adj i j) := by
    intro fuel
    induction fuel with
    | zero =>
      intro R es cur hne hch hnl hnd hlen hsum
      have hcur_mem : cur ∈ es.map Prod.snd := isChain_last_mem es u0 cur hne hch
      have hcur_ne_u0 : cur ≠ u0 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hcur_mem)
      have hdeg_eq : deg R cur + dirOut es cur + dirIn es cur = deg G cur := by
        unfold deg
        have h1 : finSum N (fun j => R.adj cur j + undirAdj es cur j) = finSum N (fun j => G.adj cur j) :=
          finSum_congr N _ _ (fun j => hsum cur j)
        rw [finSum_add] at h1
        have h2 : finSum N (fun j => undirAdj es cur j) = dirOut es cur + dirIn es cur :=
          finSum_add N _ _
        rw [h2] at h1
        change deg R cur + (dirOut es cur + dirIn es cur) = deg G cur at h1
        unfold deg at h1
        omega
      have hbal := isChain_balance es u0 cur cur hch
      simp only [↓reduceIte, show u0 ≠ cur from Ne.symm hcur_ne_u0] at hbal
      have hge := heven cur
      have hrpos : 0 < deg R cur := by omega
      rcases exists_edge_of_deg_pos R cur hrpos with ⟨nxt, hcn⟩
      have hne_cn : cur ≠ nxt := by intro h; subst h; rw [R.loopless] at hcn; omega
      have hnxt_mem : nxt ∈ u0 :: es.map Prod.snd := by
        apply Classical.byContradiction
        intro hnot
        have hle := nodup_fin_length_le (nxt :: u0 :: es.map Prod.snd) (List.nodup_cons.mpr ⟨hnot, hnd⟩)
        simp only [List.length_cons] at hle hlen
        omega
      let R1 := subEdge R cur nxt
      have hsum1 : ∀ i j, R1.adj i j + undirAdj (es ++ [(cur, nxt)]) i j = G.adj i j := by
        intro i j
        rw [undirAdj_append]
        have ha := subEdge_add_eq R cur nxt hne_cn hcn i j
        have hb := hsum i j
        change (subEdge R cur nxt).adj i j + (undirAdj es i j + undirAdj [(cur, nxt)] i j) = G.adj i j
        omega
      have hnl1 : ∀ e ∈ es ++ [(cur, nxt)], e.1 ≠ e.2 := by
        intro e he
        rw [List.mem_append] at he
        rcases he with h1 | h2
        · exact hnl e h1
        · simp at h2; subst h2; exact hne_cn
      cases List.mem_cons.mp hnxt_mem with
      | inl hnu0 =>
        subst hnu0
        exact ⟨R1, es ++ [(cur, nxt)], nxt, by simp, isChain_append hch ⟨rfl, rfl⟩, hnl1, hsum1⟩
      | inr hnsnd =>
        rcases isChain_split_at_mem es u0 cur nxt hch hnsnd with ⟨pref, suf, heq, _, hsuf⟩
        have hnl_pref : ∀ e ∈ pref, e.1 ≠ e.2 := fun e he => hnl e (heq ▸ List.mem_append_left suf he)
        have hnl_cyc : ∀ e ∈ suf ++ [(cur, nxt)], e.1 ≠ e.2 := by
          intro e he
          rw [List.mem_append] at he
          rcases he with h1 | h2
          · exact hnl e (heq ▸ List.mem_append_right pref h1)
          · simp at h2; subst h2; exact hne_cn
        refine ⟨addUndir R1 pref hnl_pref, suf ++ [(cur, nxt)], nxt, by simp,
          isChain_append hsuf ⟨rfl, rfl⟩, hnl_cyc, ?_⟩
        intro i j
        simp only [addUndir]
        have h1 := hsum1 i j
        rw [heq, List.append_assoc, undirAdj_append] at h1
        omega
    | succ fuel ih =>
      intro R es cur hne hch hnl hnd hlen hsum
      have hcur_mem : cur ∈ es.map Prod.snd := isChain_last_mem es u0 cur hne hch
      have hcur_ne_u0 : cur ≠ u0 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hcur_mem)
      have hdeg_eq : deg R cur + dirOut es cur + dirIn es cur = deg G cur := by
        unfold deg
        have h1 : finSum N (fun j => R.adj cur j + undirAdj es cur j) = finSum N (fun j => G.adj cur j) :=
          finSum_congr N _ _ (fun j => hsum cur j)
        rw [finSum_add] at h1
        have h2 : finSum N (fun j => undirAdj es cur j) = dirOut es cur + dirIn es cur :=
          finSum_add N _ _
        rw [h2] at h1
        change deg R cur + (dirOut es cur + dirIn es cur) = deg G cur at h1
        unfold deg at h1
        omega
      have hbal := isChain_balance es u0 cur cur hch
      simp only [↓reduceIte, show u0 ≠ cur from Ne.symm hcur_ne_u0] at hbal
      have hge := heven cur
      have hrpos : 0 < deg R cur := by omega
      rcases exists_edge_of_deg_pos R cur hrpos with ⟨nxt, hcn⟩
      have hne_cn : cur ≠ nxt := by intro h; subst h; rw [R.loopless] at hcn; omega
      let R1 := subEdge R cur nxt
      have hsum1 : ∀ i j, R1.adj i j + undirAdj (es ++ [(cur, nxt)]) i j = G.adj i j := by
        intro i j
        rw [undirAdj_append]
        have ha := subEdge_add_eq R cur nxt hne_cn hcn i j
        have hb := hsum i j
        change (subEdge R cur nxt).adj i j + (undirAdj es i j + undirAdj [(cur, nxt)] i j) = G.adj i j
        omega
      have hnl1 : ∀ e ∈ es ++ [(cur, nxt)], e.1 ≠ e.2 := by
        intro e he
        rw [List.mem_append] at he
        rcases he with h1 | h2
        · exact hnl e h1
        · simp at h2; subst h2; exact hne_cn
      by_cases hnxt_mem : nxt ∈ u0 :: es.map Prod.snd
      · cases List.mem_cons.mp hnxt_mem with
        | inl hnu0 =>
          subst hnu0
          exact ⟨R1, es ++ [(cur, nxt)], nxt, by simp, isChain_append hch ⟨rfl, rfl⟩, hnl1, hsum1⟩
        | inr hnsnd =>
          rcases isChain_split_at_mem es u0 cur nxt hch hnsnd with ⟨pref, suf, heq, _, hsuf⟩
          have hnl_pref : ∀ e ∈ pref, e.1 ≠ e.2 := fun e he => hnl e (heq ▸ List.mem_append_left suf he)
          have hnl_cyc : ∀ e ∈ suf ++ [(cur, nxt)], e.1 ≠ e.2 := by
            intro e he
            rw [List.mem_append] at he
            rcases he with h1 | h2
            · exact hnl e (heq ▸ List.mem_append_right pref h1)
            · simp at h2; subst h2; exact hne_cn
          refine ⟨addUndir R1 pref hnl_pref, suf ++ [(cur, nxt)], nxt, by simp,
            isChain_append hsuf ⟨rfl, rfl⟩, hnl_cyc, ?_⟩
          intro i j
          simp only [addUndir]
          have h1 := hsum1 i j
          rw [heq, List.append_assoc, undirAdj_append] at h1
          change R1.adj i j + undirAdj pref i j + undirAdj (suf ++ [(cur, nxt)]) i j = G.adj i j
          omega
      · have hnd1 : (u0 :: (es ++ [(cur, nxt)]).map Prod.snd).Nodup := by
          rw [List.map_append]
          have hp : (u0 :: (es.map Prod.snd ++ [nxt])).Perm (nxt :: u0 :: es.map Prod.snd) := by
            have h1 : (es.map Prod.snd ++ [nxt]).Perm (nxt :: es.map Prod.snd) :=
              List.perm_append_singleton nxt (es.map Prod.snd)
            exact (List.Perm.cons u0 h1).trans (List.Perm.swap nxt u0 _)
          exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnxt_mem, hnd⟩)
        have hlen1 : (u0 :: (es ++ [(cur, nxt)]).map Prod.snd).length + fuel = N := by
          simp only [List.length_cons, List.length_map, List.length_append, List.length_nil] at hlen ⊢
          omega
        exact ih R1 (es ++ [(cur, nxt)]) nxt (by simp) (isChain_append hch ⟨rfl, rfl⟩)
          hnl1 hnd1 hlen1 hsum1
  have hN2 : 2 ≤ N := by
    have := nodup_fin_length_le [u0, u1] (by simp [hne01])
    simpa using this
  exact hwalk (N - 2) (subEdge G u0 u1) [(u0, u1)] u1 (by simp) ⟨rfl, rfl⟩
    (by intro e he; simp at he; subst he; exact hne01)
    (by simp [hne01]) (by simp; omega)
    (fun i j => subEdge_add_eq G u0 u1 hne01 hu01 i j)

/-- Eulerian Orientation Theorem: Every loopless even-degree multigraph `G` has a
    directed orientation `D` with `D i i = 0`, `D i j + D j i = G.adj i j`, and
    equal out-degree and in-degree at every vertex. -/
theorem eulerian_orientation {N : Nat} (G : Multigraph N) (heven : ∀ i, deg G i % 2 = 0) :
    ∃ D : Fin N → Fin N → Nat,
      (∀ i, D i i = 0) ∧
      (∀ i j, D i j + D j i = G.adj i j) ∧
      (∀ i, finSum N (fun j => D i j) = finSum N (fun j => D j i)) := by
  have hstrong : ∀ M, ∀ (G : Multigraph N), totalDeg G ≤ M → (∀ i, deg G i % 2 = 0) →
      ∃ D : Fin N → Fin N → Nat,
        (∀ i, D i i = 0) ∧
        (∀ i j, D i j + D j i = G.adj i j) ∧
        (∀ i, finSum N (fun j => D i j) = finSum N (fun j => D j i)) := by
    intro M
    induction M with
    | zero =>
      intro G hle _
      refine ⟨fun _ _ => 0, fun _ => rfl, ?_, fun _ => rfl⟩
      intro i j
      have hdeg0 : deg G i = 0 := by
        have := mem_le_sumList_map (List.mem_finRange i) (fun x => deg G x)
        unfold totalDeg finSum at hle
        omega
      have hadj0 : G.adj i j = 0 := by
        have := mem_le_sumList_map (List.mem_finRange j) (fun y => G.adj i y)
        unfold deg finSum at hdeg0
        omega
      dsimp only
      omega
    | succ M ih =>
      intro G hle hev
      by_cases h0 : totalDeg G = 0
      · exact ih G (by omega) hev
      · rcases peel_closed_walk G hev (by omega) with ⟨R, cyc, s, hne, hch, hnl, hsum⟩
        have hbal : ∀ i, dirOut cyc i = dirIn cyc i := isChain_closed_balance hch
        have hdeg_R : ∀ i, deg R i + 2 * dirOut cyc i = deg G i := by
          intro i
          unfold deg
          have h1 : finSum N (fun j => R.adj i j + undirAdj cyc i j) = finSum N (fun j => G.adj i j) :=
            finSum_congr N _ _ (fun j => hsum i j)
          rw [finSum_add] at h1
          have h2 : finSum N (fun j => undirAdj cyc i j) = dirOut cyc i + dirIn cyc i := by
            unfold undirAdj dirOut dirIn
            exact finSum_add N _ _
          rw [h2, ← hbal i] at h1
          change deg R i + (dirOut cyc i + dirOut cyc i) = deg G i at h1
          unfold deg at h1
          omega
        have hev_R : ∀ i, deg R i % 2 = 0 := by
          intro i
          have := hdeg_R i
          have := hev i
          omega
        have htot_lt : totalDeg R < totalDeg G := by
          cases cyc with
          | nil => exact absurd rfl hne
          | cons e rest =>
            rcases e with ⟨u, v⟩
            have hpos_u : 0 < dirOut ((u, v) :: rest) u := by
              rw [dirOut_cons]; simp; omega
            have hlt_u : deg R u < deg G u := by
              have := hdeg_R u; omega
            have hle_all : ∀ i, deg R i ≤ deg G i := fun i => by have := hdeg_R i; omega
            unfold totalDeg finSum
            have he1 := sumList_map_erase (List.mem_finRange u) (fun i => deg R i)
            have he2 := sumList_map_erase (List.mem_finRange u) (fun i => deg G i)
            have hrest_le : sumList (((List.finRange N).erase u).map (fun i => deg R i)) ≤
                            sumList (((List.finRange N).erase u).map (fun i => deg G i)) :=
              sumList_map_le _ _ _ (fun i _ => hle_all i)
            omega
        rcases ih R (by omega) hev_R with ⟨D', hD'loop, hD'sum, hD'bal⟩
        refine ⟨fun i j => D' i j + dirAdj cyc i j, ?_, ?_, ?_⟩
        · intro i; dsimp only; rw [hD'loop i, dirAdj_loopless cyc hnl i]
        · intro i j
          dsimp only
          have h1 := hD'sum i j
          have h2 := hsum i j
          unfold undirAdj at h2
          omega
        · intro i
          dsimp only
          rw [finSum_add, finSum_add, hD'bal i]
          exact congrArg (fun x => finSum N (fun j => D' j i) + x) (hbal i)
  exact hstrong (totalDeg G) G (Nat.le_refl _) heven

/-! #### Part 5b: Hall's Marriage Theorem for Regular Bipartite Multigraphs & Petersen's 2-Factor Theorem -/

def IsBipMatching {N : Nat} (D : Fin N → Fin N → Nat) (M : List (Fin N × Fin N)) : Prop :=
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧ ∀ e ∈ M, 0 < D e.1 e.2

theorem bipMatching_fst_unique {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)}
    (hM : IsBipMatching D M) {u v1 v2 : Fin N} (h1 : (u, v1) ∈ M) (h2 : (u, v2) ∈ M) :
    v1 = v2 := by
  induction M with
  | nil => cases h1
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    have hnd := hM.1
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases List.mem_cons.mp h1 with
    | inl he1 =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        have : (u, v1) = (u, v2) := he1.trans he2.symm
        exact (Prod.mk.inj this).2
      | inr hr2 =>
        have ha : u = a := (Prod.mk.inj he1).1
        have : a ∈ rest.map Prod.fst := ha ▸ List.mem_map.mpr ⟨(u, v2), hr2, rfl⟩
        exact absurd this hnd.1
    | inr hr1 =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        have ha : u = a := (Prod.mk.inj he2).1
        have : a ∈ rest.map Prod.fst := ha ▸ List.mem_map.mpr ⟨(u, v1), hr1, rfl⟩
        exact absurd this hnd.1
      | inr hr2 =>
        exact ih ⟨hnd.2, (List.nodup_cons.mp hM.2.1).2, fun e he => hM.2.2 e (List.mem_cons_of_mem _ he)⟩ hr1 hr2

theorem bipMatching_snd_unique {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)}
    (hM : IsBipMatching D M) {u1 u2 v : Fin N} (h1 : (u1, v) ∈ M) (h2 : (u2, v) ∈ M) :
    u1 = u2 := by
  induction M with
  | nil => cases h1
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    have hnd := hM.2.1
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases List.mem_cons.mp h1 with
    | inl he1 =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        have : (u1, v) = (u2, v) := he1.trans he2.symm
        exact (Prod.mk.inj this).1
      | inr hr2 =>
        have hb : v = b := (Prod.mk.inj he1).2
        have : b ∈ rest.map Prod.snd := hb ▸ List.mem_map.mpr ⟨(u2, v), hr2, rfl⟩
        exact absurd this hnd.1
    | inr hr1 =>
      cases List.mem_cons.mp h2 with
      | inl he2 =>
        have hb : v = b := (Prod.mk.inj he2).2
        have : b ∈ rest.map Prod.snd := hb ▸ List.mem_map.mpr ⟨(u1, v), hr1, rfl⟩
        exact absurd this hnd.1
      | inr hr2 =>
        exact ih ⟨(List.nodup_cons.mp hM.1).2, hnd.2, fun e he => hM.2.2 e (List.mem_cons_of_mem _ he)⟩ hr1 hr2

inductive AltReach {N : Nat} (D : Fin N → Fin N → Nat) (M : List (Fin N × Fin N)) (u0 : Fin N) :
    Bool → Fin N → Prop where
  | start : AltReach D M u0 false u0
  | stepR {u v : Fin N} : AltReach D M u0 false u → 0 < D u v → AltReach D M u0 true v
  | stepL {v u : Fin N} : AltReach D M u0 true v → (u, v) ∈ M → AltReach D M u0 false u

def IsAltWalk {N : Nat} (D : Fin N → Fin N → Nat) (M : List (Fin N × Fin N)) :
    List (Fin N × Fin N) → Fin N → Fin N → Prop
  | [], _, _ => False
  | [(u, v)], s, t => u = s ∧ v = t ∧ 0 < D u v
  | (u, v) :: (u', v') :: rest, s, t =>
      u = s ∧ 0 < D u v ∧ (u', v) ∈ M ∧ IsAltWalk D M ((u', v') :: rest) u' t

theorem isAltWalk_append {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)}
    {w1 w2 : List (Fin N × Fin N)} {s v_mid u_mid t : Fin N}
    (h1 : IsAltWalk D M w1 s v_mid) (hm : (u_mid, v_mid) ∈ M) (h2 : IsAltWalk D M w2 u_mid t) :
    IsAltWalk D M (w1 ++ w2) s t := by
  induction w1 generalizing s with
  | nil => exact False.elim h1
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    cases rest with
    | nil =>
      rcases h1 with ⟨rfl, rfl, hduv⟩
      cases w2 with
      | nil => exact False.elim h2
      | cons e2 rest2 =>
        rcases e2 with ⟨u2, v2⟩
        have hu2 : u2 = u_mid := by
          cases rest2 with
          | nil => exact h2.1
          | cons _ _ => exact h2.1
        subst hu2
        exact ⟨rfl, hduv, hm, h2⟩
    | cons e1 rest1 =>
      rcases e1 with ⟨u1, v1⟩
      rcases h1 with ⟨rfl, hduv, hm1, hrest⟩
      exact ⟨rfl, hduv, hm1, ih hrest⟩

theorem altReach_to_walk {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)} {u0 : Fin N}
    {b : Bool} {x : Fin N} (hr : AltReach D M u0 b x) :
    match b with
    | false => x = u0 ∨ ∃ w v, IsAltWalk D M w u0 v ∧ (x, v) ∈ M
    | true => ∃ w, IsAltWalk D M w u0 x := by
  induction hr with
  | start => exact Or.inl rfl
  | @stepR u v _ hduv ih =>
    rcases ih with rfl | ⟨w, vm, hw, hmuv⟩
    · exact ⟨[(u, v)], rfl, rfl, hduv⟩
    · exact ⟨w ++ [(u, v)], isAltWalk_append hw hmuv ⟨rfl, rfl, hduv⟩⟩
  | @stepL v u _ hmuv ih =>
    rcases ih with ⟨w, hw⟩
    exact Or.inr ⟨w, v, hw, hmuv⟩

theorem isAltWalk_split_snd {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)} :
    ∀ (w : List (Fin N × Fin N)) (s t v : Fin N),
      IsAltWalk D M w s t → v ∈ w.map Prod.snd →
      (v = t) ∨ (∃ u' w2, (u', v) ∈ M ∧ IsAltWalk D M w2 u' t ∧ w2.length < w.length) := by
  intro w
  induction w with
  | nil => intro _ _ _ h; exact False.elim h
  | cons e rest ih =>
    intro s t v hw hmem
    rcases e with ⟨a, b⟩
    cases rest with
    | nil =>
      rcases hw with ⟨_, rfl, _⟩
      simp at hmem
      exact Or.inl hmem
    | cons e2 rest2 =>
      rcases e2 with ⟨u', v'⟩
      rcases hw with ⟨_, _, hm, hrest⟩
      rw [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem2
      · exact Or.inr ⟨u', (u', v') :: rest2, hm, hrest, by simp⟩
      · rcases ih u' t v hrest hmem2 with rfl | ⟨u'', w2, hm2, hw2, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u'', w2, hm2, hw2, by simp at hlt ⊢; omega⟩

theorem shorten_altWalk_strong {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)} :
    ∀ (L : Nat) (w : List (Fin N × Fin N)) (s t : Fin N),
      w.length ≤ L → IsAltWalk D M w s t →
      ∃ w' : List (Fin N × Fin N), IsAltWalk D M w' s t ∧ (w'.map Prod.snd).Nodup ∧ w'.length ≤ w.length := by
  intro L
  induction L with
  | zero =>
    intro w _ _ hlen hw
    cases w with
    | nil => exact False.elim hw
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro w s t hlen hw
    cases w with
    | nil => exact False.elim hw
    | cons e rest =>
      rcases e with ⟨u, v⟩
      cases rest with
      | nil => exact ⟨[(u, v)], hw, by simp, Nat.le_refl _⟩
      | cons e2 rest2 =>
        rcases e2 with ⟨u2, v2⟩
        rcases hw with ⟨rfl, hduv, hm, hrest⟩
        have hlen_r : ((u2, v2) :: rest2).length ≤ L := by simp at hlen; omega
        rcases ih ((u2, v2) :: rest2) u2 t hlen_r hrest with ⟨w', hw', hnd', hle'⟩
        by_cases hv_mem' : v ∈ w'.map Prod.snd
        · rcases isAltWalk_split_snd w' u2 t v hw' hv_mem' with
            rfl | ⟨u', w2, hm2, hw2, hlt⟩
          · exact ⟨[(u, v)], ⟨rfl, rfl, hduv⟩, by simp, by simp⟩
          · have hshort : IsAltWalk D M ((u, v) :: w2) u t := by
              cases w2 with
              | nil => exact False.elim hw2
              | cons e3 rest3 =>
                rcases e3 with ⟨u3, v3⟩
                have hu3 : u3 = u' := by
                  cases rest3 with | nil => exact hw2.1 | cons _ _ => exact hw2.1
                subst hu3
                exact ⟨rfl, hduv, hm2, hw2⟩
            have hlen_s : ((u, v) :: w2).length ≤ L := by
              simp only [List.length_cons] at hlen hle' hlt ⊢; omega
            rcases ih ((u, v) :: w2) u t hlen_s hshort with ⟨w'', hw'', hnd'', hle''⟩
            refine ⟨w'', hw'', hnd'', ?_⟩
            simp only [List.length_cons] at hle' hlt hle'' ⊢
            omega
        · have hwalk' : IsAltWalk D M ((u, v) :: w') u t := by
            cases w' with
            | nil => exact False.elim hw'
            | cons e3 rest3 =>
              rcases e3 with ⟨u3, v3⟩
              have hu3 : u3 = u2 := by
                cases rest3 with | nil => exact hw'.1 | cons _ _ => exact hw'.1
              subst hu3
              exact ⟨rfl, hduv, hm, hw'⟩
          exact ⟨(u, v) :: w', hwalk', List.nodup_cons.mpr ⟨hv_mem', hnd'⟩, by simp; omega⟩

theorem isAltWalk_edges_pos {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)} :
    ∀ (w : List (Fin N × Fin N)) (s t : Fin N),
      IsAltWalk D M w s t → ∀ e ∈ w, 0 < D e.1 e.2 := by
  intro w
  induction w with
  | nil => intro _ _ h; exact False.elim h
  | cons a rest ih =>
    intro s t hw e he
    rcases a with ⟨u, v⟩
    cases rest with
    | nil =>
      simp at he; subst he; exact hw.2.2
    | cons b rest2 =>
      rcases b with ⟨u2, v2⟩
      cases List.mem_cons.mp he with
      | inl h => subst h; exact hw.2.1
      | inr hr => exact ih u2 t hw.2.2.2 e hr

theorem isAltWalk_props {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)} :
    ∀ (w : List (Fin N × Fin N)) (s t : Fin N),
      IsAltWalk D M w s t →
      (w ≠ []) ∧
      (∀ u ∈ w.map Prod.fst, u = s ∨ ∃ v ∈ w.map Prod.snd, (u, v) ∈ M) ∧
      (∀ v ∈ w.map Prod.snd, v = t ∨ ∃ u, (u, v) ∈ M) ∧
      (t ∈ w.map Prod.snd) := by
  intro w
  induction w with
  | nil => intro _ _ h; exact False.elim h
  | cons a rest ih =>
    intro s t hw
    rcases a with ⟨u, v⟩
    cases rest with
    | nil =>
      rcases hw with ⟨rfl, rfl, _⟩
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, by simp⟩
      · intro x hx; simp at hx; exact Or.inl hx
      · intro y hy; simp at hy; exact Or.inl hy
    | cons b rest2 =>
      rcases b with ⟨u2, v2⟩
      rcases hw with ⟨rfl, _, hm, hrest⟩
      rcases ih u2 t hrest with ⟨_, hfst, hsnd, htmem⟩
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, List.mem_cons_of_mem v htmem⟩
      · intro x hx
        rw [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hfst x hx' with rfl | ⟨vm, hvm, hm'⟩
          · exact Or.inr ⟨v, List.mem_cons_self .., hm⟩
          · exact Or.inr ⟨vm, List.mem_cons_of_mem v hvm, hm'⟩
      · intro y hy
        rw [List.map_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact Or.inr ⟨u2, hm⟩
        · exact hsnd y hy'

theorem isAltWalk_fst_nodup {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)}
    (hM : IsBipMatching D M) :
    ∀ (w : List (Fin N × Fin N)) (s t : Fin N),
      IsAltWalk D M w s t → (w.map Prod.snd).Nodup → s ∉ M.map Prod.fst →
      (w.map Prod.fst).Nodup := by
  intro w
  induction w with
  | nil => intro _ _ h; exact False.elim h
  | cons a rest ih =>
    intro s t hw hnd_s hs_not
    rcases a with ⟨u, v⟩
    cases rest with
    | nil => simp
    | cons b rest2 =>
      rcases b with ⟨u2, v2⟩
      rcases hw with ⟨rfl, _, hm, hrest⟩
      have hv_not : v ∉ ((u2, v2) :: rest2).map Prod.snd := (List.nodup_cons.mp hnd_s).1
      have hnd_s' : (((u2, v2) :: rest2).map Prod.snd).Nodup := (List.nodup_cons.mp hnd_s).2
      -- Prove tail is nodup directly: every x in tail.map fst has a UNIQUE M-partner in w.map snd!
      have htail_nodup : ∀ (w2 : List (Fin N × Fin N)) (s2 t2 : Fin N),
          IsAltWalk D M w2 s2 t2 → (w2.map Prod.snd).Nodup →
          (∃ v_prev, v_prev ∉ w2.map Prod.snd ∧ (s2, v_prev) ∈ M) →
          (w2.map Prod.fst).Nodup := by
        intro w2
        induction w2 with
        | nil => intro _ _ h; exact False.elim h
        | cons c rest3 ih3 =>
          intro s2 t2 hw2 hnd2 ⟨vp, hvp_not, hmvp⟩
          rcases c with ⟨a3, b3⟩
          cases rest3 with
          | nil => simp
          | cons d rest4 =>
            rcases d with ⟨u4, v4⟩
            rcases hw2 with ⟨rfl, _, hm4, hrest4⟩
            have hb3_not : b3 ∉ ((u4, v4) :: rest4).map Prod.snd := (List.nodup_cons.mp hnd2).1
            have hnd4 : (((u4, v4) :: rest4).map Prod.snd).Nodup := (List.nodup_cons.mp hnd2).2
            have htail4 := ih3 u4 t2 hrest4 hnd4 ⟨b3, hb3_not, hm4⟩
            refine List.nodup_cons.mpr ⟨?_, htail4⟩
            intro ha3_mem
            have hprops := (isAltWalk_props ((u4, v4) :: rest4) u4 t2 hrest4).2.1 a3 ha3_mem
            rcases hprops with heq | ⟨vm, hvm, hm_a3⟩
            · -- a3 = u4, so (a3, b3) ∈ M and (a3, vp) ∈ M, hence b3 = vp, contradicting vp ∉ w2.map snd!
              have : vp = b3 := bipMatching_fst_unique hM hmvp (heq ▸ hm4)
              exact hvp_not (this ▸ List.mem_cons_self ..)
            · have : vp = vm := bipMatching_fst_unique hM hmvp hm_a3
              exact hvp_not (this ▸ List.mem_cons_of_mem b3 hvm)
      have hrest_nd := htail_nodup ((u2, v2) :: rest2) u2 t hrest hnd_s' ⟨v, hv_not, hm⟩
      refine List.nodup_cons.mpr ⟨?_, hrest_nd⟩
      intro hu_mem
      have hprops := (isAltWalk_props ((u2, v2) :: rest2) u2 t hrest).2.1 u hu_mem
      rcases hprops with heq | ⟨vm, _, hm_u⟩
      · exact hs_not (List.mem_map.mpr ⟨(u2, v), hm, heq.symm⟩)
      · exact hs_not (List.mem_map.mpr ⟨(u, vm), hm_u, rfl⟩)

theorem filter_length_add_removed {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases h : p a <;> simp [h] <;> omega

theorem augment_matching {N : Nat} {D : Fin N → Fin N → Nat} {M : List (Fin N × Fin N)}
    (hM : IsBipMatching D M) {u0 v_end : Fin N}
    (hu0 : u0 ∉ M.map Prod.fst) (hvend : v_end ∉ M.map Prod.snd)
    {w : List (Fin N × Fin N)} (hw : IsAltWalk D M w u0 v_end) (hnd_ws : (w.map Prod.snd).Nodup) :
    ∃ M' : List (Fin N × Fin N), IsBipMatching D M' ∧ M'.length = M.length + 1 := by
  let ws := w.map Prod.snd
  let kept := M.filter (fun e => !ws.contains e.2)
  let rem := M.filter (fun e => ws.contains e.2)
  let M' := kept ++ w
  have hnd_wf : (w.map Prod.fst).Nodup := isAltWalk_fst_nodup hM w u0 v_end hw hnd_ws hu0
  have hprops := isAltWalk_props w u0 v_end hw
  -- Show rem.length = w.length - 1 by showing (rem.map Prod.snd).Perm (ws.erase v_end)!
  have hrem_snd_nd : (rem.map Prod.snd).Nodup :=
    hM.2.1.sublist ((List.filter_sublist).map Prod.snd)
  have hws_er_nd : (ws.erase v_end).Nodup := hnd_ws.erase v_end
  have hrem_perm : (rem.map Prod.snd).Perm (ws.erase v_end) := by
    apply perm_of_nodup_mem _ _ hrem_snd_nd hws_er_nd
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      have heM : e ∈ M := (List.mem_filter.mp he).1
      have he_ws : e.2 ∈ ws := by
        have := (List.mem_filter.mp he).2; simpa using this
      have hne : e.2 ≠ v_end := fun h => hvend (h ▸ List.mem_map.mpr ⟨e, heM, rfl⟩)
      rw [List.mem_erase_of_ne hne]
      exact he_ws
    · intro hy
      have hne : y ≠ v_end := fun h => (List.Nodup.not_mem_erase hnd_ws) (h ▸ hy)
      have hy_ws : y ∈ ws := List.mem_of_mem_erase hy
      rcases hprops.2.2.1 y hy_ws with heq | ⟨u, hmu⟩
      · exact absurd heq hne
      · exact List.mem_map.mpr ⟨(u, y), List.mem_filter.mpr ⟨hmu, by simp [hy_ws]⟩, rfl⟩
  have hrem_len : rem.length + 1 = w.length := by
    have h1 : (rem.map Prod.snd).length = (ws.erase v_end).length := hrem_perm.length_eq
    rw [List.length_map] at h1
    have h2 : (v_end :: ws.erase v_end).Perm ws := (List.perm_cons_erase hprops.2.2.2).symm
    have h3 := h2.length_eq
    simp only [ws, List.length_cons, List.length_map] at h1 h3
    omega
  have hlen_split : kept.length + rem.length = M.length := by
    have := filter_length_add_removed M (fun e => !ws.contains e.2)
    have hEq : M.filter (fun e => !!ws.contains e.2) = rem := by
      apply List.filter_congr; intro e _; simp
    rw [hEq] at this
    exact this
  refine ⟨M', ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (M'.map Prod.fst).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨hM.1.sublist (List.filter_sublist.map Prod.fst), hnd_wf, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have heM : e ∈ M := (List.mem_filter.mp he).1
    have he_not_ws : e.2 ∉ ws := by
      have := (List.mem_filter.mp he).2; simpa using this
    rcases hprops.2.1 e.1 hy with heq | ⟨vm, hvm, hm_e⟩
    · exact hu0 (heq ▸ List.mem_map.mpr ⟨e, heM, rfl⟩)
    · have : e.2 = vm := bipMatching_fst_unique hM heM hm_e
      exact he_not_ws (this ▸ hvm)
  · -- (M'.map Prod.snd).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨hM.2.1.sublist (List.filter_sublist.map Prod.snd), hnd_ws, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have he_not_ws : e.2 ∉ ws := by
      have := (List.mem_filter.mp he).2; simpa using this
    exact he_not_ws hy
  · -- ∀ e ∈ M', 0 < D e.1 e.2
    intro e he
    rw [List.mem_append] at he
    rcases he with hk | hw_e
    · exact hM.2.2 e (List.mem_filter.mp hk).1
    · exact isAltWalk_edges_pos w u0 v_end hw e hw_e
  · -- M'.length = M.length + 1
    simp only [M', List.length_append]
    omega

/-- Hall's Marriage Theorem for `r`-regular bipartite multigraphs (`r ≥ 1`):
    there exists a bijection `π : Fin N → Fin N` with `0 < D i (π i)` for all `i`. -/
theorem regular_bipartite_matching {N r : Nat} (D : Fin N → Fin N → Nat)
    (hr : 1 ≤ r)
    (hrow : ∀ i : Fin N, finSum N (fun j => D i j) = r)
    (hcol : ∀ j : Fin N, finSum N (fun i => D i j) = r) :
    ∃ π : Fin N → Fin N, (∀ i j, π i = π j → i = j) ∧ (∀ j, ∃ i, π i = j) ∧
      (∀ i, 0 < D i (π i)) := by
  -- Build a matching of size k by induction on k ≤ N
  have hex : ∀ k ≤ N, ∃ M : List (Fin N × Fin N), IsBipMatching D M ∧ M.length = k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], ⟨by simp, by simp, fun _ h => nomatch h⟩, rfl⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨M, hM, hMlen⟩
      -- Find an unmatched left vertex u0 ∉ M.map Prod.fst
      have hu0_ex : ∃ u0 : Fin N, u0 ∉ M.map Prod.fst := by
        apply Classical.byContradiction
        intro hall
        have hsub : ∀ x ∈ List.finRange N, x ∈ M.map Prod.fst := by
          intro x _
          apply Classical.byContradiction
          intro hnot
          exact hall ⟨x, hnot⟩
        have hle := nodup_length_le_of_subset (List.finRange N) (M.map Prod.fst)
          (List.nodup_finRange N) hsub
        simp [List.length_finRange, hMlen] at hle
        omega
      rcases hu0_ex with ⟨u0, hu0⟩
      -- Use Classical decidability for AltReach
      letI : DecidablePred (fun u => AltReach D M u0 false u) := fun _ => Classical.propDecidable _
      letI : DecidablePred (fun v => AltReach D M u0 true v) := fun _ => Classical.propDecidable _
      let RL := (List.finRange N).filter (fun u => decide (AltReach D M u0 false u))
      let RR := (List.finRange N).filter (fun v => decide (AltReach D M u0 true v))
      have hRL_nd : RL.Nodup := (List.nodup_finRange N).filter _
      have hRR_nd : RR.Nodup := (List.nodup_finRange N).filter _
      -- Prove there exists an unmatched v_end ∈ RR
      have hvend_ex : ∃ v_end : Fin N, AltReach D M u0 true v_end ∧ v_end ∉ M.map Prod.snd := by
        apply Classical.byContradiction
        intro hno
        -- Every v ∈ RR is matched in M to some u ∈ RL \ {u0}
        have hRR_le : RR.length ≤ (RL.erase u0).length := by
          -- Map each v ∈ RR to its matched u via M.filter (e.2 ∈ RR)
          let M_RR := M.filter (fun e => RR.contains e.2)
          have hM_RR_snd : (M_RR.map Prod.snd).Perm RR := by
            apply perm_of_nodup_mem _ _ (hM.2.1.sublist (List.filter_sublist.map Prod.snd)) hRR_nd
            intro v
            constructor
            · intro hv
              rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
              have := (List.mem_filter.mp he).2; simpa using this
            · intro hv
              have hreach : AltReach D M u0 true v := by
                have := (List.mem_filter.mp hv).2; simpa using this
              have hv_mat : v ∈ M.map Prod.snd :=
                Classical.byContradiction (fun hnot => hno ⟨v, hreach, hnot⟩)
              rcases List.mem_map.mp hv_mat with ⟨e, heM, rfl⟩
              exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heM, by simp [hv]⟩, rfl⟩
          have hM_RR_fst_sub : ∀ u ∈ M_RR.map Prod.fst, u ∈ RL.erase u0 := by
            intro u hu
            rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
            have heM : e ∈ M := (List.mem_filter.mp he).1
            have he2_RR : e.2 ∈ RR := by have := (List.mem_filter.mp he).2; simpa using this
            have hreach_v : AltReach D M u0 true e.2 := by
              have := (List.mem_filter.mp he2_RR).2; simpa using this
            have hreach_u : AltReach D M u0 false e.1 := AltReach.stepL hreach_v heM
            have hu_ne : e.1 ≠ u0 := fun h => hu0 (h ▸ List.mem_map.mpr ⟨e, heM, rfl⟩)
            rw [List.mem_erase_of_ne hu_ne]
            exact List.mem_filter.mpr ⟨List.mem_finRange e.1, by simp [hreach_u]⟩
          have hle := nodup_length_le_of_subset (M_RR.map Prod.fst) (RL.erase u0)
            (hM.1.sublist (List.filter_sublist.map Prod.fst)) hM_RR_fst_sub
          have hlen_eq := hM_RR_snd.length_eq
          simp only [List.length_map] at hle hlen_eq
          omega
        have hu0_RL : u0 ∈ RL :=
          List.mem_filter.mpr ⟨List.mem_finRange u0, by simp [AltReach.start]⟩
        have hlt : RR.length < RL.length := by
          have hp := (List.perm_cons_erase hu0_RL).symm.length_eq
          simp at hp; omega
        -- Now double count D over RL × RR: r * RL.length ≤ r * RR.length!
        have hdouble : RL.length * r ≤ RR.length * r := by
          have hL : sumList (RL.map (fun u => finSum N (fun v => D u v))) = RL.length * r := by
            rw [sumList_map_congr RL _ (fun _ => r) (fun u _ => hrow u), sumList_map_const]
          have hR : sumList (RR.map (fun v => finSum N (fun u => D u v))) = RR.length * r := by
            rw [sumList_map_congr RR _ (fun _ => r) (fun v _ => hcol v), sumList_map_const]
          rw [← hL, ← hR]
          -- For every u ∈ RL, finSum N (D u) = sumList (RR.map (D u))
          have hrow_RR : ∀ u ∈ RL, finSum N (fun v => D u v) = sumList (RR.map (fun v => D u v)) := by
            intro u hu
            have hreach_u : AltReach D M u0 false u := by
              have := (List.mem_filter.mp hu).2; simpa using this
            let RRc := (List.finRange N).filter (fun v => !decide (AltReach D M u0 true v))
            have hperm_fin : (List.finRange N).Perm (RR ++ RRc) := by
              have hnd_app : (RR ++ RRc).Nodup := by
                rw [List.nodup_append]
                refine ⟨hRR_nd, (List.nodup_finRange N).filter _, ?_⟩
                intro x hx y hy hxy; subst hxy
                have h1 := (List.mem_filter.mp hx).2
                have h2 := (List.mem_filter.mp hy).2
                simp at h1 h2; exact h2 h1
              apply perm_of_nodup_mem _ _ (List.nodup_finRange N) hnd_app
              intro v
              constructor
              · intro hv
                rw [List.mem_append]
                by_cases h : AltReach D M u0 true v
                · exact Or.inl (List.mem_filter.mpr ⟨hv, by simp [h]⟩)
                · exact Or.inr (List.mem_filter.mpr ⟨hv, by simp [h]⟩)
              · intro _; exact List.mem_finRange v
            unfold finSum
            rw [sumList_map_perm hperm_fin, List.map_append, sumList_append]
            have hzero : sumList (RRc.map (fun v => D u v)) = 0 := by
              apply sumList_map_zero
              intro v hv
              have hnot : ¬ AltReach D M u0 true v := by
                have := (List.mem_filter.mp hv).2; simpa using this
              by_cases hpos : 0 < D u v
              · exact absurd (AltReach.stepR hreach_u hpos) hnot
              · omega
            rw [hzero, Nat.add_zero]
          rw [sumList_map_congr RL _ (fun u => sumList (RR.map (fun v => D u v))) hrow_RR]
          rw [sumList_map_comm]
          apply sumList_map_le
          intro v _
          -- sumList (RL.map (fun u => D u v)) ≤ finSum N (fun u => D u v)
          let RLc := (List.finRange N).filter (fun u => !decide (AltReach D M u0 false u))
          have hperm_fin : (List.finRange N).Perm (RL ++ RLc) := by
            have hnd_app : (RL ++ RLc).Nodup := by
              rw [List.nodup_append]
              refine ⟨hRL_nd, (List.nodup_finRange N).filter _, ?_⟩
              intro x hx y hy hxy; subst hxy
              have h1 := (List.mem_filter.mp hx).2
              have h2 := (List.mem_filter.mp hy).2
              simp at h1 h2; exact h2 h1
            apply perm_of_nodup_mem _ _ (List.nodup_finRange N) hnd_app
            intro u
            constructor
            · intro hu
              rw [List.mem_append]
              by_cases h : AltReach D M u0 false u
              · exact Or.inl (List.mem_filter.mpr ⟨hu, by simp [h]⟩)
              · exact Or.inr (List.mem_filter.mpr ⟨hu, by simp [h]⟩)
            · intro _; exact List.mem_finRange u
          unfold finSum
          rw [sumList_map_perm hperm_fin, List.map_append, sumList_append]
          omega
        have hle_len : RL.length ≤ RR.length := Nat.le_of_mul_le_mul_right hdouble (by omega)
        omega
      rcases hvend_ex with ⟨v_end, hreach_v, hvend⟩
      rcases altReach_to_walk hreach_v with ⟨w, hw⟩
      rcases shorten_altWalk_strong w.length w u0 v_end (Nat.le_refl _) hw with ⟨w', hw', hnd_ws, _⟩
      rcases augment_matching hM hu0 hvend hw' hnd_ws with ⟨M', hM', hM'len⟩
      exact ⟨M', hM', by omega⟩
  rcases hex N (Nat.le_refl N) with ⟨M, hM, hMlen⟩
  -- Every left vertex i ∈ Fin N is in M.map Prod.fst, and every right vertex j ∈ Fin N is in M.map Prod.snd!
  have hfst_all : ∀ i : Fin N, i ∈ M.map Prod.fst := by
    intro i
    apply Classical.byContradiction
    intro hnot
    have hle := nodup_fin_length_le (i :: M.map Prod.fst) (List.nodup_cons.mpr ⟨hnot, hM.1⟩)
    simp only [List.length_cons, List.length_map, hMlen] at hle
    omega
  have hsnd_all : ∀ j : Fin N, j ∈ M.map Prod.snd := by
    intro j
    apply Classical.byContradiction
    intro hnot
    have hle := nodup_fin_length_le (j :: M.map Prod.snd) (List.nodup_cons.mpr ⟨hnot, hM.2.1⟩)
    simp only [List.length_cons, List.length_map, hMlen] at hle
    omega
  let π : Fin N → Fin N := fun i =>
    Classical.choose (List.mem_map.mp (hfst_all i)) |>.2
  have hπ_mem : ∀ i : Fin N, (i, π i) ∈ M := by
    intro i
    have hspec := Classical.choose_spec (List.mem_map.mp (hfst_all i))
    have heq : (i, π i) = Classical.choose (List.mem_map.mp (hfst_all i)) := by
      cases hc : Classical.choose (List.mem_map.mp (hfst_all i)) with
      | mk a b =>
        simp only [π, hc] at hspec ⊢
        exact Prod.ext hspec.2.symm rfl
    rw [heq]
    exact hspec.1
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i j hij
    exact bipMatching_snd_unique hM (hπ_mem i) (hij ▸ hπ_mem j)
  · intro j
    rcases List.mem_map.mp (hsnd_all j) with ⟨e, heM, rfl⟩
    refine ⟨e.1, ?_⟩
    exact bipMatching_fst_unique hM (hπ_mem e.1) heM
  · intro i
    exact hM.2.2 (i, π i) (hπ_mem i)

/-- Petersen's 2-Factor Theorem (1891): Every loopless `2r`-regular multigraph (`r ≥ 1`)
    contains a loopless 2-regular spanning sub-multigraph (2-factor). -/
theorem petersen_two_factor {N r : Nat} (G : Multigraph N) (hr : 1 ≤ r)
    (hreg : IsRegular G (2 * r)) :
    ∃ H : Multigraph N, IsRegular H 2 ∧ H.le G := by
  have heven : ∀ i, deg G i % 2 = 0 := by
    intro i; rw [hreg i]; omega
  rcases eulerian_orientation G heven with ⟨D, hDloop, hDsum, hDbal⟩
  have hrow : ∀ i, finSum N (fun j => D i j) = r := by
    intro i
    have h1 : finSum N (fun j => D i j + D j i) = finSum N (fun j => G.adj i j) :=
      finSum_congr N _ _ (fun j => hDsum i j)
    rw [finSum_add] at h1
    have hb : finSum N (fun j => D j i) = finSum N (fun j => D i j) := (hDbal i).symm
    have h2 : finSum N (fun j => G.adj i j) = 2 * r := hreg i
    rw [hb, h2] at h1
    change finSum N (fun j => D i j) + finSum N (fun j => D i j) = 2 * r at h1
    omega
  have hcol : ∀ j, finSum N (fun i => D i j) = r := by
    intro j; rw [← hDbal j, hrow j]
  rcases regular_bipartite_matching D hr hrow hcol with ⟨π, hinj, hsurj, hpos⟩
  have hne_diag : ∀ i, π i ≠ i := by
    intro i heq
    have h1 := hpos i
    rw [heq, hDloop i] at h1
    omega
  let H : Multigraph N := {
    adj := fun i j => (if j = π i then 1 else 0) + (if i = π j then 1 else 0)
    symm := fun i j => Nat.add_comm _ _
    loopless := fun i => by
      have h1 : i ≠ π i := Ne.symm (hne_diag i)
      simp [h1]
  }
  refine ⟨H, ?_, ?_⟩
  · intro i
    unfold deg
    simp only [H]
    rw [finSum_add, finSum_ite_eq N (π i) 1]
    rcases hsurj i with ⟨k, hk⟩
    have hcongr : finSum N (fun j => if i = π j then 1 else 0) =
                  finSum N (fun j => if j = k then 1 else 0) := by
      apply finSum_congr
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [hk]
      · have hne : i ≠ π j := fun h => hjk (hinj j k (h.symm.trans hk.symm))
        simp [hjk, hne]
    rw [hcongr, finSum_ite_eq N k 1]
  · intro i j
    simp only [H]
    rw [← hDsum i j]
    have h1 : (if j = π i then 1 else 0) ≤ D i j := by
      by_cases h : j = π i
      · subst h; have := hpos i; simp; omega
      · simp [h]
    have h2 : (if i = π j then 1 else 0) ≤ D j i := by
      by_cases h : i = π j
      · subst h; have := hpos j; simp; omega
      · simp [h]
    omega

/-! ### Section 6: Main Theorems (Resolution of Friedland's Section 6 Conjecture & Complementary Bounds) -/

/-- Even-degree lower bound (exact FKM): For every loopless `2l`-regular multigraph `G` (`l ≥ 1`)
    on `N` vertices and every `k`, `phi(k, G) >= fkmMin N k`. -/
theorem even_regular_fkm_lower_bound {N l : Nat} (G : Multigraph N) (hl : 1 ≤ l)
    (hreg : IsRegular G (2 * l)) (k : Nat) :
    fkmMin N k ≤ phi G k := by
  rcases petersen_two_factor G hl hreg with ⟨H, hHreg, hHle⟩
  exact Nat.le_trans (two_regular_fkm_lower_bound H hHreg k) (phi_mono hHle k)

/-- Even-degree unified binomial lower bound: For every loopless `2l`-regular multigraph `G` (`l ≥ 1`)
    on `N` vertices and every `k`, `phi(k, G) >= C(floor(N / 3), k) * 3^k`. -/
theorem even_regular_matching_lower_bound {N l : Nat} (G : Multigraph N) (hl : 1 ≤ l)
    (hreg : IsRegular G (2 * l)) (k : Nat) :
    choose (N / 3) k * 3 ^ k ≤ phi G k := by
  rw [← c3Pow_eq]
  exact Nat.le_trans (fkmMin_ge_c3Pow N k) (even_regular_fkm_lower_bound G hl hreg k)

/-- General `r`-regular lower bound (exact FKM / 2^k): For every loopless `r`-regular multigraph `G`
    (`r ≥ 1`) on `N` vertices and every `k`, `2^k * phi(k, G) >= fkmMin N k`. -/
theorem regular_fkm_lower_bound {N r : Nat} (G : Multigraph N) (hr : 1 ≤ r)
    (hreg : IsRegular G r) (k : Nat) :
    fkmMin N k ≤ 2 ^ k * phi G k := by
  rw [← phi_scale 2 G k]
  exact even_regular_fkm_lower_bound (G.scale 2) hr (isRegular_scale 2 hreg) k

/-- Main Theorem: For every loopless `r`-regular multigraph `G` (`r ≥ 1`) on `N` vertices
    and every `k`, `2^k * phi(k, G) >= C(floor(N / 3), k) * 3^k`. -/
theorem regular_matching_lower_bound {N r : Nat} (G : Multigraph N) (hr : 1 ≤ r)
    (hreg : IsRegular G r) (k : Nat) :
    choose (N / 3) k * 3 ^ k ≤ 2 ^ k * phi G k := by
  rw [← c3Pow_eq]
  exact Nat.le_trans (fkmMin_ge_c3Pow N k) (regular_fkm_lower_bound G hr hreg k)

/-- Direct Resolution of Friedland's Section 6 Conjecture (arXiv:1112.5632, lines 574-575):
    For every `n, r, k` with `r ≥ 1` and `k ≤ (2n)/3`, and every loopless `r`-regular multigraph `G`
    on `2n` vertices:
      (1) `3^k ≤ 2^k * phi(k, G)` (i.e. `phi(k, G) ≥ (3/2)^k`), and
      (2) for any positive rational density `a / b` with `a * n ≤ b * k`,
          `3^(a * n) ≤ 2^(b * k) * (phi(k, G))^b`,
    establishing uniform exponential growth `phi(k, G) ≥ (3/2)^((a/b) * n)` for all `k ∈ [(a/b)n, 2n/3]`,
    and hence resolving the conjecture for both `theta(k, n, r)` and `omega(k, n, r)`. -/
theorem friedland_sec6_exponential_growth {n r k : Nat} (G : Multigraph (2 * n))
    (hr : 1 ≤ r) (hreg : IsRegular G r) (hk : k ≤ (2 * n) / 3) :
    3 ^ k ≤ 2 ^ k * phi G k := by
  have h1 := regular_matching_lower_bound G hr hreg k
  have hc : 1 ≤ choose ((2 * n) / 3) k := choose_pos hk
  have h2 : 1 * 3 ^ k ≤ choose ((2 * n) / 3) k * 3 ^ k := Nat.mul_le_mul_right (3 ^ k) hc
  rw [Nat.one_mul] at h2
  exact Nat.le_trans h2 h1

theorem friedland_sec6_density_exponential {n r k a b : Nat} (G : Multigraph (2 * n))
    (hr : 1 ≤ r) (hreg : IsRegular G r) (hk : k ≤ (2 * n) / 3) (hden : a * n ≤ b * k) :
    3 ^ (a * n) ≤ 2 ^ (b * k) * phi G k ^ b := by
  have h1 : 3 ^ k ≤ 2 ^ k * phi G k := friedland_sec6_exponential_growth G hr hreg hk
  have hpow : (3 ^ k) ^ b ≤ (2 ^ k * phi G k) ^ b := Nat.pow_le_pow_left h1 b
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k b] at hpow
  have hmono : 3 ^ (a * n) ≤ 3 ^ (b * k) := Nat.pow_le_pow_right (by omega) hden
  exact Nat.le_trans hmono hpow

/-! Complementary `r`-dependent greedy lower bound for `k ≤ r/(2r-1) * n`. -/

/-- Ordered-and-oriented k-matching count: equals `2^k * k! * phiOn A k vs`. -/
def dirOrdPhi {N : Nat} (A : Fin N → Fin N → Nat) : Nat → List (Fin N) → Nat
  | 0, _ => 1
  | k + 1, vs =>
      sumList (vs.map (fun u =>
        sumList ((vs.erase u).map (fun v => A u v * dirOrdPhi A k ((vs.erase u).erase v)))))

theorem dirOrdPhi_perm {N : Nat} (A : Fin N → Fin N → Nat) :
    ∀ (k : Nat) {vs ws : List (Fin N)}, vs.Perm ws → vs.Nodup →
      dirOrdPhi A k vs = dirOrdPhi A k ws := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro vs ws hp hnd
    simp only [dirOrdPhi]
    have hcongr : sumList (vs.map (fun u =>
        sumList ((vs.erase u).map (fun v => A u v * dirOrdPhi A k ((vs.erase u).erase v))))) =
      sumList (vs.map (fun u =>
        sumList ((ws.erase u).map (fun v => A u v * dirOrdPhi A k ((ws.erase u).erase v))))) := by
      apply sumList_map_congr
      intro u _
      have hpu : (vs.erase u).Perm (ws.erase u) := hp.erase u
      have hndu : (vs.erase u).Nodup := hnd.erase u
      have hinner : sumList ((vs.erase u).map (fun v => A u v * dirOrdPhi A k ((vs.erase u).erase v))) =
                    sumList ((vs.erase u).map (fun v => A u v * dirOrdPhi A k ((ws.erase u).erase v))) := by
        apply sumList_map_congr
        intro v _
        rw [ih (hpu.erase v) (hndu.erase v)]
      rw [hinner, sumList_map_perm hpu]
    rw [hcongr, sumList_map_perm hp]

theorem dirOrdPhi_eq_strong {N : Nat} (A : Fin N → Fin N → Nat) (hsym : ∀ i j, A i j = A j i) :
    ∀ (K : Nat) (k : Nat), k ≤ K → ∀ (vs : List (Fin N)), vs.Nodup →
      dirOrdPhi A k vs = 2 ^ k * fact k * phiOn A k vs := by
  intro K
  induction K with
  | zero =>
    intro k hk vs _
    have : k = 0 := by omega
    subst this
    simp [dirOrdPhi, fact, phiOn]
  | succ K ihK =>
    intro k hk vs hnd
    by_cases hkK : k ≤ K
    · exact ihK k hkK vs hnd
    · have hkeq : k = K + 1 := by omega
      subst hkeq
      induction vs with
      | nil => simp [dirOrdPhi, phiOn, sumList]
      | cons u rest ihr =>
        have hu_not : u ∉ rest := (List.nodup_cons.mp hnd).1
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
        rw [phiOn]
        simp only [dirOrdPhi, List.map_cons, sumList, List.erase_cons_head]
        have hsplit_rest :
            sumList (rest.map (fun x =>
              sumList (((u :: rest).erase x).map (fun v =>
                A x v * dirOrdPhi A K (((u :: rest).erase x).erase v))))) =
            sumList (rest.map (fun x => A u x * dirOrdPhi A K (rest.erase x))) +
            sumList (rest.map (fun x =>
              sumList ((rest.erase x).map (fun v =>
                A x v * dirOrdPhi A K (u :: (rest.erase x).erase v))))) := by
          rw [← sumList_map_add]
          apply sumList_map_congr
          intro x hx
          have hux : u ≠ x := fun h => hu_not (h ▸ hx)
          have her1 : (u :: rest).erase x = u :: rest.erase x := by simp [hux]
          rw [her1, List.map_cons, sumList, List.erase_cons_head, hsym x u]
          congr 1
          apply sumList_map_congr
          intro v hv
          have huv : u ≠ v := fun h => hu_not (h ▸ List.mem_of_mem_erase hv)
          have her2 : (u :: rest.erase x).erase v = u :: (rest.erase x).erase v := by simp [huv]
          rw [her2]
        rw [hsplit_rest]
        have h1 : sumList (rest.map (fun v => A u v * dirOrdPhi A K (rest.erase v))) =
                  2 ^ K * fact K * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) := by
          rw [← sumList_map_mul_left]
          apply sumList_map_congr
          intro v _
          rw [ihK K (Nat.le_refl K) (rest.erase v) (hnd_r.erase v)]
          rw [Nat.mul_left_comm (A u v) (2 ^ K * fact K)]
        let tailTerm : Nat → Fin N → Fin N → Nat
          | 0, _, _ => 0
          | k' + 1, x, v =>
              sumList (((rest.erase x).erase v).map (fun w =>
                A u w * phiOn A k' (((rest.erase x).erase v).erase w)))
        have h2 : sumList (rest.map (fun x =>
              sumList ((rest.erase x).map (fun v =>
                A x v * dirOrdPhi A K (u :: (rest.erase x).erase v))))) =
            2 ^ K * fact K * (
              sumList (rest.map (fun x =>
                sumList ((rest.erase x).map (fun v => A x v * phiOn A K ((rest.erase x).erase v))))) +
              sumList (rest.map (fun x =>
                sumList ((rest.erase x).map (fun v => A x v * tailTerm K x v))))) := by
          rw [← sumList_map_add, ← sumList_map_mul_left]
          apply sumList_map_congr
          intro x _
          rw [← sumList_map_add, ← sumList_map_mul_left]
          apply sumList_map_congr
          intro v _
          have hnd_uxv : (u :: (rest.erase x).erase v).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, (hnd_r.erase x).erase v⟩
            intro h; exact hu_not (List.mem_of_mem_erase (List.mem_of_mem_erase h))
          rw [ihK K (Nat.le_refl K) _ hnd_uxv]
          cases K with
          | zero => simp [phiOn, fact, tailTerm]
          | succ k' =>
            simp only [tailTerm]
            rw [phiOn]
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
                Nat.mul_left_comm (A x v) (2 ^ (k' + 1) * fact (k' + 1)),
                Nat.mul_left_comm (A x v) (2 ^ (k' + 1) * fact (k' + 1))]
        have hterm1 : sumList (rest.map (fun x =>
              sumList ((rest.erase x).map (fun v => A x v * dirOrdPhi A K ((rest.erase x).erase v))))) =
            2 ^ (K + 1) * fact (K + 1) * phiOn A (K + 1) rest := ihr hnd_r
        have hterm1' : 2 ^ K * fact K * sumList (rest.map (fun x =>
              sumList ((rest.erase x).map (fun v => A x v * phiOn A K ((rest.erase x).erase v))))) =
            2 ^ (K + 1) * fact (K + 1) * phiOn A (K + 1) rest := by
          rw [← hterm1, ← sumList_map_mul_left]
          apply sumList_map_congr
          intro x _
          rw [← sumList_map_mul_left]
          apply sumList_map_congr
          intro v _
          rw [ihK K (Nat.le_refl K) ((rest.erase x).erase v) ((hnd_r.erase x).erase v)]
          rw [Nat.mul_left_comm (A x v) (2 ^ K * fact K)]
        have hterm2 : 2 ^ K * fact K * sumList (rest.map (fun x =>
              sumList ((rest.erase x).map (fun v => A x v * tailTerm K x v)))) =
            2 * K * (2 ^ K * fact K) * sumList (rest.map (fun w => A u w * phiOn A K (rest.erase w))) := by
          cases K with
          | zero =>
            simp only [tailTerm, Nat.mul_zero, Nat.zero_mul]
            have h0 : sumList (rest.map (fun x => sumList ((rest.erase x).map (fun _ => 0)))) = 0 := by
              apply sumList_map_zero; intro x _
              apply sumList_map_zero; intro _ _; rfl
            rw [h0, Nat.mul_zero]
          | succ k' =>
            simp only [tailTerm]
            have hpull :
                sumList (rest.map (fun x =>
                  sumList ((rest.erase x).map (fun v =>
                    A x v * sumList (((rest.erase x).erase v).map (fun w =>
                      A u w * phiOn A k' (((rest.erase x).erase v).erase w))))))) =
                sumList (rest.map (fun w => A u w *
                  sumList ((rest.erase w).map (fun x =>
                    sumList (((rest.erase w).erase x).map (fun v =>
                      A x v * phiOn A k' (((rest.erase w).erase x).erase v))))))) := by
              have hstep1 : ∀ x ∈ rest,
                  sumList ((rest.erase x).map (fun v =>
                    A x v * sumList (((rest.erase x).erase v).map (fun w =>
                      A u w * phiOn A k' (((rest.erase x).erase v).erase w))))) =
                  sumList ((rest.erase x).map (fun w =>
                    A u w * sumList (((rest.erase x).erase w).map (fun v =>
                      A x v * phiOn A k' (((rest.erase x).erase w).erase v))))) := by
                intro x _
                have hnd_x : (rest.erase x).Nodup := hnd_r.erase x
                have ha : sumList ((rest.erase x).map (fun v =>
                    A x v * sumList (((rest.erase x).erase v).map (fun w =>
                      A u w * phiOn A k' (((rest.erase x).erase v).erase w))))) =
                  sumList ((rest.erase x).map (fun v =>
                    sumList (((rest.erase x).erase v).map (fun w =>
                      A x v * (A u w * phiOn A k' (((rest.erase x).erase v).erase w)))))) := by
                  apply sumList_map_congr; intro v _; rw [sumList_map_mul_left]
                rw [ha, sumList_double_erase_comm (rest.erase x) hnd_x]
                apply sumList_map_congr; intro w _
                rw [← sumList_map_mul_left]
                apply sumList_map_congr; intro v _
                rw [erase_comm_nodup v w, Nat.mul_left_comm (A x v) (A u w)]
              rw [sumList_map_congr rest _ _ hstep1]
              rw [sumList_double_erase_comm rest hnd_r]
              apply sumList_map_congr; intro w _
              rw [← sumList_map_mul_left]
              apply sumList_map_congr; intro x _
              rw [erase_comm_nodup x w]
            rw [hpull]
            have hinner_eq : ∀ w ∈ rest,
                2 ^ k' * fact k' * sumList ((rest.erase w).map (fun x =>
                  sumList (((rest.erase w).erase x).map (fun v =>
                    A x v * phiOn A k' (((rest.erase w).erase x).erase v))))) =
                2 ^ (k' + 1) * fact (k' + 1) * phiOn A (k' + 1) (rest.erase w) := by
              intro w _
              have hihw := ihK (k' + 1) (Nat.le_refl _) (rest.erase w) (hnd_r.erase w)
              rw [← hihw]
              simp only [dirOrdPhi]
              rw [← sumList_map_mul_left]
              apply sumList_map_congr; intro x _
              rw [← sumList_map_mul_left]
              apply sumList_map_congr; intro v _
              rw [ihK k' (by omega) (((rest.erase w).erase x).erase v) (((hnd_r.erase w).erase x).erase v)]
              rw [Nat.mul_left_comm (A x v) (2 ^ k' * fact k')]
            have hfac : 2 ^ (k' + 1) * fact (k' + 1) = 2 * (k' + 1) * (2 ^ k' * fact k') := by
              simp only [Nat.pow_succ, fact]
              rw [Nat.mul_assoc (2 ^ k') 2, Nat.mul_left_comm (2 ^ k') 2,
                  Nat.mul_left_comm (2 ^ k') (k' + 1), ← Nat.mul_assoc 2 (k' + 1)]
            have hrew : sumList (rest.map (fun w =>
                (2 ^ k' * fact k') * (A u w * sumList ((rest.erase w).map (fun x =>
                  sumList (((rest.erase w).erase x).map (fun v =>
                    A x v * phiOn A k' (((rest.erase w).erase x).erase v)))))))) =
              (2 ^ (k' + 1) * fact (k' + 1)) *
                sumList (rest.map (fun w => A u w * phiOn A (k' + 1) (rest.erase w))) := by
              rw [← sumList_map_mul_left]
              apply sumList_map_congr; intro w hw
              rw [Nat.mul_left_comm (2 ^ k' * fact k') (A u w), hinner_eq w hw,
                  Nat.mul_left_comm (A u w) (2 ^ (k' + 1) * fact (k' + 1))]
            calc
              2 ^ (k' + 1) * fact (k' + 1) * sumList (rest.map (fun w => A u w *
                sumList ((rest.erase w).map (fun x =>
                  sumList (((rest.erase w).erase x).map (fun v =>
                    A x v * phiOn A k' (((rest.erase w).erase x).erase v)))))))
                = 2 * (k' + 1) * (2 ^ k' * fact k') * sumList (rest.map (fun w => A u w *
                    sumList ((rest.erase w).map (fun x =>
                      sumList (((rest.erase w).erase x).map (fun v =>
                        A x v * phiOn A k' (((rest.erase w).erase x).erase v))))))) := by rw [hfac]
              _ = 2 * (k' + 1) * sumList (rest.map (fun w =>
                    (2 ^ k' * fact k') * (A u w * sumList ((rest.erase w).map (fun x =>
                      sumList (((rest.erase w).erase x).map (fun v =>
                        A x v * phiOn A k' (((rest.erase w).erase x).erase v)))))))) := by
                    rw [Nat.mul_assoc, ← sumList_map_mul_left]
              _ = 2 * (k' + 1) * (2 ^ (k' + 1) * fact (k' + 1)) *
                    sumList (rest.map (fun w => A u w * phiOn A (k' + 1) (rest.erase w))) := by
                    rw [hrew, ← Nat.mul_assoc]
        rw [h1, h2, Nat.mul_add (2 ^ K * fact K), hterm1', hterm2]
        have hfacK : 2 ^ (K + 1) * fact (K + 1) = 2 * (K + 1) * (2 ^ K * fact K) := by
          simp only [Nat.pow_succ, fact]
          rw [Nat.mul_assoc (2 ^ K) 2, Nat.mul_left_comm (2 ^ K) 2,
              Nat.mul_left_comm (2 ^ K) (K + 1), ← Nat.mul_assoc 2 (K + 1)]
        rw [Nat.mul_add (2 ^ (K + 1) * fact (K + 1))]
        have h2K : (2 ^ K * fact K) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) +
                   (2 ^ K * fact K) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) +
                   2 * K * (2 ^ K * fact K) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) =
                   (2 * (K + 1) * (2 ^ K * fact K)) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) := by
          have : 2 * K * (2 ^ K * fact K) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v))) =
                 (2 * K) * ((2 ^ K * fact K) * sumList (rest.map (fun v => A u v * phiOn A K (rest.erase v)))) :=
            Nat.mul_assoc _ _ _
          rw [this, Nat.mul_assoc (2 * (K + 1))]
          have hcoef : ∀ (X : Nat), X + X + 2 * K * X = 2 * (K + 1) * X := by
            intro X
            rw [Nat.mul_add 2 K 1, Nat.add_mul]
            omega
          exact hcoef _
        rw [← hfacK] at h2K
        omega

theorem dirOrdPhi_eq {N : Nat} (A : Fin N → Fin N → Nat) (hsym : ∀ i j, A i j = A j i)
    (k : Nat) (vs : List (Fin N)) (hnd : vs.Nodup) :
    dirOrdPhi A k vs = 2 ^ k * fact k * phiOn A k vs :=
  dirOrdPhi_eq_strong A hsym k k (Nat.le_refl k) vs hnd

def greedyShiftProd (n r i : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => greedyShiftProd n r i m * (n * r - (i + m) * (2 * r - 1))

def greedyProd (n r : Nat) (k : Nat) : Nat := greedyShiftProd n r 0 k

theorem greedyShiftProd_succ_left (n r : Nat) :
    ∀ (m i : Nat), greedyShiftProd n r i (m + 1) =
      (n * r - i * (2 * r - 1)) * greedyShiftProd n r (i + 1) m := by
  intro m
  induction m with
  | zero =>
    intro i; simp [greedyShiftProd]
  | succ m ih =>
    intro i
    rw [greedyShiftProd, ih i, greedyShiftProd, Nat.mul_assoc]
    congr 2
    have hidx : i + (m + 1) = i + 1 + m := by omega
    rw [hidx]

/-- Complementary `r`-dependent greedy lower bound:
    For every loopless `r`-regular multigraph `G` on `2n` vertices and every `k`:
      `k! * phi(k, G) >= prod_{i=0}^{k-1} (n * r - i * (2 * r - 1))`. -/
theorem greedy_matching_lower_bound {n r : Nat} (G : Multigraph (2 * n))
    (hreg : IsRegular G r) (k : Nat) :
    greedyProd n r k ≤ fact k * phi G k := by
  have haux : ∀ (m : Nat) (i : Nat) (vs S : List (Fin (2 * n))),
      (List.finRange (2 * n)).Perm (vs ++ S) →
      S.length = 2 * i →
      2 * i ≤ sumList (S.map (fun x => sumList (S.map (fun y => G.adj x y)))) →
      2 ^ m * greedyShiftProd n r i m ≤ dirOrdPhi G.adj m vs := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _ _
      simp [dirOrdPhi, greedyShiftProd]
    | succ m ih =>
      intro i vs S hperm hSlen hSedges
      have hnd_all : (vs ++ S).Nodup := hperm.nodup_iff.mp (List.nodup_finRange (2 * n))
      have hnd_vs : vs.Nodup := (List.nodup_append.mp hnd_all).1
      have hrem_edges :
          2 * (n * r - i * (2 * r - 1)) ≤
          sumList (vs.map (fun u => sumList ((vs.erase u).map (fun v => G.adj u v)))) := by
        have hdiag : sumList (vs.map (fun u => sumList ((vs.erase u).map (fun v => G.adj u v)))) =
                     sumList (vs.map (fun u => sumList (vs.map (fun v => G.adj u v)))) := by
          apply sumList_map_congr; intro u hu
          have he := sumList_map_erase hu (fun v => G.adj u v)
          rw [G.loopless u, Nat.zero_add] at he
          exact he
        rw [hdiag]
        have htot : sumList (vs.map (fun u => deg G u)) + sumList (S.map (fun u => deg G u)) = 2 * n * r := by
          have h1 : sumList ((List.finRange (2 * n)).map (fun u => deg G u)) = 2 * n * r := by
            have := finSum_congr (2 * n) (fun u => deg G u) (fun _ => r) hreg
            rw [finSum_const] at this
            exact this
          rw [← h1, sumList_map_perm hperm, List.map_append, sumList_append]
        have hSdeg : sumList (S.map (fun u => deg G u)) = 2 * i * r := by
          rw [sumList_map_congr S _ (fun _ => r) (fun u _ => hreg u), sumList_map_const, hSlen]
        have hsplit_row : ∀ u : Fin (2 * n),
            deg G u = sumList (vs.map (fun v => G.adj u v)) + sumList (S.map (fun v => G.adj u v)) := by
          intro u
          unfold deg finSum
          rw [sumList_map_perm hperm, List.map_append, sumList_append]
        have hvs_deg : sumList (vs.map (fun u => deg G u)) =
            sumList (vs.map (fun u => sumList (vs.map (fun v => G.adj u v)))) +
            sumList (vs.map (fun u => sumList (S.map (fun v => G.adj u v)))) := by
          rw [← sumList_map_add]
          apply sumList_map_congr; intro u _; exact hsplit_row u
        have hS_deg_split : sumList (S.map (fun u => deg G u)) =
            sumList (S.map (fun u => sumList (vs.map (fun v => G.adj u v)))) +
            sumList (S.map (fun u => sumList (S.map (fun v => G.adj u v)))) := by
          rw [← sumList_map_add]
          apply sumList_map_congr; intro u _; exact hsplit_row u
        have hcross_eq :
            sumList (vs.map (fun u => sumList (S.map (fun v => G.adj u v)))) =
            sumList (S.map (fun u => sumList (vs.map (fun v => G.adj u v)))) := by
          rw [sumList_map_comm]
          apply sumList_map_congr; intro u _
          apply sumList_map_congr; intro v _; exact G.symm v u
        have h2mul : 2 * (n * r - i * (2 * r - 1)) = 2 * (n * r) - 2 * (i * (2 * r - 1)) :=
          Nat.mul_sub 2 (n * r) (i * (2 * r - 1))
        have h2nr : 2 * (n * r) = 2 * n * r := (Nat.mul_assoc 2 n r).symm
        have h2ir : 2 * (i * (2 * r - 1)) + 2 * i = 4 * i * r ∨ r = 0 := by
          cases r with
          | zero => exact Or.inr rfl
          | succ r' =>
            left
            have h1 : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
            rw [h1, Nat.mul_add i (2 * r') 1, Nat.mul_one, Nat.mul_add 2,
                Nat.mul_add (4 * i) r' 1, Nat.mul_one]
            have h2 : 2 * (i * (2 * r')) = 4 * i * r' := by
              rw [← Nat.mul_assoc, Nat.mul_left_comm (2 * i) 2 r', ← Nat.mul_assoc,
                  ← Nat.mul_assoc 2 2 i]
            omega
        rw [h2mul, h2nr]
        rcases h2ir with hlin | rfl
        · have h4 : 2 * (2 * i * r) = 4 * i * r := by
            rw [← Nat.mul_assoc 2 (2 * i), ← Nat.mul_assoc 2 2 i]
          omega
        · simp at htot ⊢
      simp only [dirOrdPhi]
      have hstep_le : ∀ u ∈ vs, ∀ v ∈ vs.erase u,
          G.adj u v * (2 ^ m * greedyShiftProd n r (i + 1) m) ≤
          G.adj u v * dirOrdPhi G.adj m ((vs.erase u).erase v) := by
        intro u hu v hv
        by_cases hpos : 0 < G.adj u v
        · apply Nat.mul_le_mul_left
          have hperm' : (List.finRange (2 * n)).Perm (((vs.erase u).erase v) ++ (u :: v :: S)) := by
            have hp1 : vs.Perm (u :: vs.erase u) := List.perm_cons_erase hu
            have hp2 : (vs.erase u).Perm (v :: (vs.erase u).erase v) := List.perm_cons_erase hv
            have hp3 : vs.Perm (u :: v :: (vs.erase u).erase v) := hp1.trans (List.Perm.cons u hp2)
            have hp4 : (vs ++ S).Perm ((u :: v :: (vs.erase u).erase v) ++ S) := hp3.append_right S
            have hp5 : ((u :: v :: (vs.erase u).erase v) ++ S).Perm (((vs.erase u).erase v) ++ (u :: v :: S)) := by
              simp only [List.cons_append]
              have h1 : (v :: ((vs.erase u).erase v ++ S)).Perm ((vs.erase u).erase v ++ v :: S) :=
                List.perm_middle.symm
              have h2 : (u :: ((vs.erase u).erase v ++ v :: S)).Perm ((vs.erase u).erase v ++ u :: v :: S) :=
                List.perm_middle.symm
              exact (List.Perm.cons u h1).trans h2
            exact (hperm.trans hp4).trans hp5
          have hSedges' : 2 * (i + 1) ≤
              sumList ((u :: v :: S).map (fun x => sumList ((u :: v :: S).map (fun y => G.adj x y)))) := by
            simp only [List.map_cons, sumList]
            have hvu : 0 < G.adj v u := by rw [G.symm]; exact hpos
            have hS_sub : sumList (S.map (fun x => sumList (S.map (fun y => G.adj x y)))) ≤
                          sumList (S.map (fun x => G.adj x u + (G.adj x v + sumList (S.map (fun y => G.adj x y))))) := by
              apply sumList_map_le; intro x _; omega
            omega
          exact ih (i + 1) ((vs.erase u).erase v) (u :: v :: S) hperm' (by simp [hSlen]; omega) hSedges'
        · have hz : G.adj u v = 0 := by omega
          rw [hz, Nat.zero_mul, Nat.zero_mul]
          exact Nat.le_refl 0
      have hsum_le :
          sumList (vs.map (fun u => sumList ((vs.erase u).map (fun v => G.adj u v)))) *
            (2 ^ m * greedyShiftProd n r (i + 1) m) ≤
          sumList (vs.map (fun u => sumList ((vs.erase u).map (fun v => G.adj u v * dirOrdPhi G.adj m ((vs.erase u).erase v))))) := by
        rw [← sumList_map_mul_right]
        apply sumList_map_le; intro u hu
        rw [← sumList_map_mul_right]
        apply sumList_map_le; intro v hv
        exact hstep_le u hu v hv
      have hprod_eq :
          2 ^ (m + 1) * greedyShiftProd n r i (m + 1) =
          2 * (n * r - i * (2 * r - 1)) * (2 ^ m * greedyShiftProd n r (i + 1) m) := by
        rw [greedyShiftProd_succ_left, Nat.pow_succ]
        rw [Nat.mul_assoc (2 ^ m) 2, Nat.mul_left_comm (2 ^ m) 2,
            Nat.mul_left_comm (2 ^ m) (n * r - i * (2 * r - 1)), ← Nat.mul_assoc 2]
      rw [hprod_eq]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hrem_edges) hsum_le
  have hmain := haux k 0 (List.finRange (2 * n)) [] (by simp) (by simp) (by simp [sumList])
  rw [dirOrdPhi_eq G.adj G.symm k (List.finRange (2 * n)) (List.nodup_finRange (2 * n))] at hmain
  unfold greedyProd phi
  rw [Nat.mul_assoc (2 ^ k) (fact k)] at hmain
  have h2pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_left hmain h2pos

end Form21220

/-! ### Section 7: Axiom Audit -/

#print axioms Form21220.petersen_two_factor
#print axioms Form21220.two_regular_fkm_lower_bound
#print axioms Form21220.two_regular_matching_lower_bound
#print axioms Form21220.even_regular_fkm_lower_bound
#print axioms Form21220.even_regular_matching_lower_bound
#print axioms Form21220.regular_fkm_lower_bound
#print axioms Form21220.regular_matching_lower_bound
#print axioms Form21220.friedland_sec6_exponential_growth
#print axioms Form21220.friedland_sec6_density_exponential
#print axioms Form21220.greedy_matching_lower_bound




