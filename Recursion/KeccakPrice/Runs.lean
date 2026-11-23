/-
  Recursion.KeccakPrice.Runs

  The runs of the program's bodies, with their prices.
-/

module

public import Recursion.KeccakPrice.Lanes

/-!
# The program's runs

The bodies of `keccakFProgram` run as `Lanes.lean` describes them: the entry on a state's array
calls round `0`'s `θ` on the state complemented by `complementPattern 0` (`runs_entryBody`), `θ`
on a state calls `χ` on its lanes `bLane` (`runs_thetaBody`), `χ` of round `k` on them calls the
next round's `θ` on `roundModel k` of the state or, in the last round, returns its array
(`runs_chiBody`, `runs_lastChiBody`). The prices: the entry `entryPrice`, `θ` at most `402`, `χ`
exactly `chiPrice k`, its lanes' prices `chiLanePrice` and the call or the array; all values are
below `2^64` except the products of the rotations, below `2^128`.
-/

namespace Recursion.KeccakPrice

open LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak
open LeanVM.Cost.Rule (wXor wAnd wOr wordLit word₂ nat₂)

@[expose] public section

/-! ## Values -/

/-- A round's arguments: the state's lanes. -/
def laneArgs (s : KeccakState) : List MachineValue :=
  List.ofFn fun i : Fin 25 ↦ encodeValue (lane s i)

/-- `χ`'s arguments: the lanes `bLane` of the state. -/
def bArgs (s : KeccakState) : List MachineValue :=
  List.ofFn fun j : Fin 25 ↦ encodeValue (bLane s j)

/-- The five parities, as `θ`'s `let`s leave them: `C 4` first. -/
def columnVals (s : KeccakState) : List MachineValue :=
  List.ofFn fun m : Fin 5 ↦ encodeValue (column s (4 - m))

/-- The five values `D`, `D 4` first. -/
def dVals (s : KeccakState) : List MachineValue :=
  List.ofFn fun m : Fin 5 ↦ encodeValue (dLane s (4 - m))

theorem getElem?_ofFn_of_lt {n : ℕ} {f : Fin n → MachineValue} {i : ℕ} (hi : i < n) :
    (List.ofFn f)[i]? = some (f ⟨i, hi⟩) := by
  simp [hi]

/-! ## Sums of lists of terms -/

section Lists

variable {P : MachineProgram} {env : List MachineValue}

theorem runsList_ofFn : ∀ {n : ℕ} {ts : Fin n → Term} {vs : Fin n → MachineValue} {cs : Fin n → ℕ},
    (∀ i, Runs P env (ts i) (vs i) (cs i)) →
      RunsList P env (List.ofFn ts) (List.ofFn vs) (List.ofFn cs).sum
  | 0, _, _, _, _ => by simpa using RunsList.nil
  | n + 1, ts, vs, cs, h => by
    simp only [List.ofFn_succ, List.sum_cons]
    exact RunsList.cons (h 0) (runsList_ofFn fun i ↦ h i.succ)

theorem runsList_ofFn_le : ∀ {n : ℕ} {ts : Fin n → Term} {vs : Fin n → MachineValue} {B : Fin n → ℕ},
    (∀ i, ∃ c ≤ B i, Runs P env (ts i) (vs i) c) →
      ∃ c ≤ (List.ofFn B).sum, RunsList P env (List.ofFn ts) (List.ofFn vs) c
  | 0, _, _, _, _ => ⟨0, by simp, by simpa using RunsList.nil⟩
  | n + 1, ts, vs, B, h => by
    obtain ⟨c₀, h₀, r₀⟩ := h 0
    obtain ⟨c, hc, r⟩ := runsList_ofFn_le (n := n) (ts := fun i ↦ ts i.succ)
      (vs := fun i ↦ vs i.succ) (B := fun i ↦ B i.succ) fun i ↦ h i.succ
    refine ⟨c₀ + c, ?_, ?_⟩
    · simp only [List.ofFn_succ, List.sum_cons]; omega
    · simp only [List.ofFn_succ]
      exact RunsList.cons r₀ r

/-- A list of `n` values built by `listT`: `3` a cell and `1`. -/
theorem runs_listT : ∀ {n : ℕ} {ts : Fin n → Term} {vs : Fin n → MachineValue} {cs : Fin n → ℕ},
    (∀ i, Runs P env (ts i) (vs i) (cs i)) →
      Runs P env (listT (List.ofFn ts)) (MachineValue.ofList (List.ofFn vs))
        ((List.ofFn cs).sum + 3 * n + 1)
  | 0, _, _, _, _ => by simpa [listT, MachineValue.ofList] using Runs.ctor (k := 0) (P := P) (env := env) RunsList.nil
  | n + 1, ts, vs, cs, h => by
    have r := runs_listT (n := n) (ts := fun i ↦ ts i.succ) (vs := fun i ↦ vs i.succ)
      (cs := fun i ↦ cs i.succ) fun i ↦ h i.succ
    have := Runs.ctor (k := 1) (RunsList.cons (h 0) (RunsList.cons r RunsList.nil))
    simp only [List.ofFn_succ, listT, MachineValue.ofList, List.sum_cons]
    exact this.cost_eq (by simp; omega)

theorem toList?_ofList_eq : ∀ l : List MachineValue, MachineValue.toList? (MachineValue.ofList l) = some l
  | [] => rfl
  | x :: xs => by simp [MachineValue.ofList, MachineValue.toList?, toList?_ofList_eq xs]

end Lists

/-! ## Lanes -/

section LaneRuns

variable {P : MachineProgram} {env : List MachineValue}

/-- A lane, complemented if `b`: `2` for the complement. -/
theorem runs_notIfT {t : Term} {x : UInt64} {c : ℕ} (h : Runs P env t (encodeValue x) c) (b : Bool) :
    Runs P env (notIfT b t) (encodeValue (notIfW b x)) (c + if b then 2 else 0) := by
  cases b
  · simpa [notIfT, notIfW, xor_maskOf_false] using h
  · exact (wXor h (wordLit (maskOf true) rfl)).cost_eq (by simp)

/-- **A lane rotated by one**: `9` on a position. -/
theorem runs_rotOneT {t : Term} {x : UInt64} {c : ℕ} (h : Runs P env t (encodeValue x) c) :
    Runs P env (rotOneT t) (encodeValue (rot x 1)) (c + c + 7) := by
  have hx := x.toNat_lt
  rw [enc_word] at h
  have hm : x.toNat &&& 9223372036854775807 ≤ 9223372036854775807 := Nat.and_le_right
  have h1 := word₂ h (Runs.val (.nat 63)) (o := .shiftRight) (v := .nat (x.toNat >>> 63)) (by
      simp only [PrimitiveOperation.apply]
      exact linearlyPriced_one (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx) hx (by decide))
  have h2 := word₂ h (Runs.val (.nat 9223372036854775807)) (o := .bitwiseAnd)
    (v := .nat (x.toNat &&& 9223372036854775807)) (by
      simp only [PrimitiveOperation.apply]
      exact linearlyPriced_one (by omega) hx (by decide))
  have h3 := word₂ h2 (Runs.val (.nat 1)) (o := .shiftLeft)
    (v := .nat ((x.toNat &&& 9223372036854775807) <<< 1)) (by
      simp only [PrimitiveOperation.apply]
      exact linearlyPriced_one (by rw [Nat.shiftLeft_eq]; omega) (by omega) (by decide))
  have h4 := word₂ h1 h3 (o := .bitwiseOr)
    (v := .nat ((x.toNat >>> 63) ||| ((x.toNat &&& 9223372036854775807) <<< 1))) (by
    simp only [PrimitiveOperation.apply]
    exact linearlyPriced_one (by rw [← toNat_rot_one]; exact (rot x 1).toNat_lt)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx) (by rw [Nat.shiftLeft_eq]; omega))
  rw [enc_word, toNat_rot_one]
  exact h4.cost_eq (by omega)

theorem limbs_le_two {n : ℕ} (h : n < 2 ^ 128) : limbCount n ≤ 2 :=
  (limbs_le_iff (by decide)).2 h

/-- **A lane rotated by `r < 64`** through its doubled word: at most `9` besides the lane, `0` at
`r = 0`. -/
theorem runs_rotT {t : Term} {x : UInt64} {c : ℕ} (h : Runs P env t (encodeValue x) c) {r : ℕ}
    (hr : r < 64) :
    ∃ p ≤ c + (if r = 0 then 0 else 9), Runs P env (rotT t r) (encodeValue (rot x r)) p := by
  by_cases h0 : r = 0
  · subst h0
    refine ⟨c, by simp, ?_⟩
    simpa [rotT, rot] using h
  · have hx := x.toNat_lt
    rw [enc_word] at h
    have hK : limbCount 18446744073709551617 = 2 := limbs_two (by decide) (by decide)
    have hp : x.toNat * 18446744073709551617 < 2 ^ 128 := by omega
    have h1 : Runs P env (mulT t (litT 18446744073709551617))
        (.nat (x.toNat * 18446744073709551617)) (c + 1 + 2) :=
      nat₂ h (Runs.val _) (by
        simp only [PrimitiveOperation.apply, quadraticallyPricedResult, limbs_of_lt hx, hK,
          Nat.one_mul]
        rw [Nat.max_eq_right (limbs_le_two hp)])
    have hs : 64 - r < 2 ^ 64 := by omega
    have hq : (x.toNat * 18446744073709551617) >>> (64 - r) < 2 ^ 128 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hp
    have h2 := nat₂ h1 (Runs.val (.nat (64 - r))) (o := .shiftRight) (by
      simp only [PrimitiveOperation.apply, linearlyPricedResult]; rfl)
    have h3 := nat₂ h2 (Runs.val (.nat wordMask)) (o := .bitwiseAnd) (by
      simp only [PrimitiveOperation.apply, linearlyPricedResult]; rfl)
    rw [rotT, ite_eq_right h0, ite_eq_right h0, enc_word, toNat_rot_mul x (by omega) hr]
    refine ⟨_, ?_, h3⟩
    · have e1 := limbs_le_two hq
      have e2 : limbCount ((x.toNat * 18446744073709551617) >>> (64 - r) &&& wordMask) ≤ 2 :=
        limbs_le_two (Nat.lt_of_le_of_lt Nat.and_le_left hq)
      have e3 := limbs_le_two hp
      have e4 : limbCount (64 - r) ≤ 2 := (limbs_of_lt hs).le.trans (by decide)
      have e5 : limbCount wordMask ≤ 2 := (limbs_of_lt (show wordMask < 2 ^ 64 by decide)).le.trans
        (by decide)
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.max_le.2 ⟨e1, Nat.max_le.2 ⟨e3, e4⟩⟩) (c + 1 + 2 + 1)) 1)
        (Nat.max_le.2 ⟨e2, Nat.max_le.2 ⟨e1, e5⟩⟩)) ?_
      omega

/-- **A lane of `χ`** on the lanes at positions `i₀, i₁, i₂` with the literal `k`: `5`, and `2`
for the literal and each complement. -/
theorem runs_chiLaneT (f : ChiLane) (k : UInt64) {i₀ i₁ i₂ : ℕ} {x₀ x₁ x₂ : UInt64}
    (h₀ : env[i₀]? = some (encodeValue x₀)) (h₁ : env[i₁]? = some (encodeValue x₁))
    (h₂ : env[i₂]? = some (encodeValue x₂)) :
    Runs P env (chiLaneT f k.toNat i₀ i₁ i₂) (encodeValue (chiWord f k x₀ x₁ x₂))
      (5 + (if k.toNat = 0 then 0 else 2) + (if f.notY then 2 else 0) +
        (if f.notZ then 2 else 0)) := by
  have hX : Runs P env (if k.toNat = 0 then .position i₀ else xorT (.position i₀) (litT k.toNat))
      (encodeValue (x₀ ^^^ k)) (1 + if k.toNat = 0 then 0 else 2) := by
    by_cases hk : k.toNat = 0
    · have : k = 0 := UInt64.toNat_inj.1 (by simpa using hk)
      subst this
      simpa [hk] using Runs.var (P := P) h₀
    · simp only [hk, ite_false]
      exact (wXor (Runs.var h₀) (wordLit k rfl)).cost_eq (by omega)
  have hY := runs_notIfT (Runs.var (P := P) h₁) f.notY
  have hZ := runs_notIfT (Runs.var (P := P) h₂) f.notZ
  unfold chiLaneT chiWord
  cases f.isAnd
  · exact (wXor hX (wOr hY hZ)).cost_eq (by omega)
  · exact (wXor hX (wAnd hY hZ)).cost_eq (by omega)

end LaneRuns

/-! ## The bodies -/

section Bodies

variable {P : MachineProgram}

theorem laneArgs_get (s : KeccakState) {i : ℕ} (hi : i < 25) :
    (laneArgs s)[i]? = some (encodeValue (lane s i)) :=
  getElem?_ofFn_of_lt (f := fun i : Fin 25 ↦ encodeValue (lane s i)) hi

theorem bArgs_get (s : KeccakState) {j : ℕ} (hj : j < 25) :
    (bArgs s)[j]? = some (encodeValue (bLane s j)) :=
  getElem?_ofFn_of_lt (f := fun j : Fin 25 ↦ encodeValue (bLane s j)) hj

/-- Column `x`'s parity below `x` values: `9`. -/
theorem runs_columnT (s : KeccakState) (pre : List MachineValue) {x : ℕ} (hx : x < 5)
    (hpre : pre.length = x) :
    Runs P (pre ++ laneArgs s) (columnT x) (encodeValue (column s x)) 9 := by
  have get : ∀ y < 5, (pre ++ laneArgs s)[x + x + 5 * y]? = some (encodeValue (lane s (x + 5 * y))) := by
    intro y hy
    rw [show x + x + 5 * y = pre.length + (x + 5 * y) by omega, List.getElem?_append_right (by omega),
      show pre.length + (x + 5 * y) - pre.length = x + 5 * y by omega, laneArgs_get s (by omega)]
  have g0 := get 0 (by decide)
  have g1 := get 1 (by decide)
  have g2 := get 2 (by decide)
  have g3 := get 3 (by decide)
  have g4 := get 4 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at g0 g1 g2 g3 g4
  rw [show x + x + 5 * 2 = x + x + 10 by omega, show x + 5 * 2 = x + 10 by omega] at g2
  rw [show x + x + 5 * 3 = x + x + 15 by omega, show x + 5 * 3 = x + 15 by omega] at g3
  rw [show x + x + 5 * 4 = x + x + 20 by omega, show x + 5 * 4 = x + 20 by omega] at g4
  exact wXor (wXor (wXor (wXor (Runs.var g0) (Runs.var g1)) (Runs.var g2)) (Runs.var g3))
    (Runs.var g4)

theorem columnVals_get (s : KeccakState) {j : ℕ} (hj : j < 5) :
    (columnVals s)[4 - j]? = some (encodeValue (column s j)) := by
  rw [columnVals, getElem?_ofFn_of_lt (by omega)]
  simp only [show 4 - (4 - j) = j by omega]

theorem dVals_get (s : KeccakState) {x : ℕ} (hx : x < 5) :
    (dVals s)[4 - x]? = some (encodeValue (dLane s x)) := by
  rw [dVals, getElem?_ofFn_of_lt (by omega)]
  simp only [show 4 - (4 - x) = x by omega]

/-- `D x` below `x` values and the parities: `11`. -/
theorem runs_dT (s : KeccakState) (pre : List MachineValue) {x : ℕ} (hx : x < 5)
    (hpre : pre.length = x) :
    Runs P (pre ++ (columnVals s ++ laneArgs s)) (dT x) (encodeValue (dLane s x)) 11 := by
  have get : ∀ j < 5, (pre ++ (columnVals s ++ laneArgs s))[x + 4 - j]? =
      some (encodeValue (column s j)) := by
    intro j hj
    rw [show x + 4 - j = pre.length + (4 - j) by omega, List.getElem?_append_right (by omega),
      show pre.length + (4 - j) - pre.length = 4 - j by omega,
      List.getElem?_append_left (by simp [columnVals]; omega), columnVals_get s hj]
  have := wXor (Runs.var (get ((x + 4) % 5) (Nat.mod_lt _ (show 0 < 5 by decide))))
    (runs_rotOneT (Runs.var (P := P) (get ((x + 1) % 5) (Nat.mod_lt _ (show 0 < 5 by decide)))))
  exact this.cost_eq (by omega)

theorem dLane_mod (s : KeccakState) (i : ℕ) : dLane s (i % 5) = dLane s i := by
  simp only [dLane, show (i % 5 + 4) % 5 = (i + 4) % 5 by omega,
    show (i % 5 + 1) % 5 = (i + 1) % 5 by omega]

/-- Lane `j` of `B` below `D` and the parities: `3`, and at most `9` for its rotation. -/
theorem runs_bT (s : KeccakState) {j : ℕ} (hj : j < 25) :
    ∃ c ≤ 3 + (if rhoAt j = 0 then 0 else 9),
      Runs P (dVals s ++ (columnVals s ++ laneArgs s)) (bT j) (encodeValue (bLane s j)) c := by
  have hi := piInv_lt hj
  have ga : (dVals s ++ (columnVals s ++ laneArgs s))[10 + piInv j]? =
      some (encodeValue (lane s (piInv j))) := by
    rw [List.getElem?_append_right (by simp only [dVals, List.length_ofFn]; omega),
      List.getElem?_append_right (by simp only [dVals, columnVals, List.length_ofFn]; omega)]
    simp only [dVals, columnVals, List.length_ofFn]
    rw [show 10 + piInv j - 5 - 5 = piInv j by omega, laneArgs_get s hi]
  have gd : (dVals s ++ (columnVals s ++ laneArgs s))[4 - piInv j % 5]? =
      some (encodeValue (dLane s (piInv j % 5))) := by
    rw [List.getElem?_append_left (by simp [dVals]; omega),
      dVals_get s (Nat.mod_lt _ (show 0 < 5 by decide))]
  have hv := wXor (Runs.var (P := P) ga) (Runs.var gd)
  rw [dLane_mod] at hv
  obtain ⟨p, hp, hr⟩ := runs_rotT hv (rhoAt_lt hj)
  exact ⟨p, by omega, hr⟩

/-- **`θ`, `ρ` and `π`** on a state's lanes: the call of `χ` on `bArgs`, at most `402` besides
it. -/
theorem runs_thetaBody (s : KeccakState) {chi : ℕ} {w : MachineValue} {d : ℕ}
    (hχ : RunsBody P chi (bArgs s) w d) :
    ∃ c ≤ 402, Runs P (laneArgs s) (thetaBody chi) w (c + d) := by
  obtain ⟨cb, hcb, hB⟩ := runsList_ofFn_le (P := P) (env := dVals s ++ (columnVals s ++ laneArgs s))
    (ts := fun j : Fin 25 ↦ bT j) (vs := fun j : Fin 25 ↦ encodeValue (bLane s j))
    (B := fun j : Fin 25 ↦ 3 + if rhoAt j = 0 then 0 else 9) fun j ↦ runs_bT s j.isLt
  have hsum : (List.ofFn fun j : Fin 25 ↦ 3 + if rhoAt j = 0 then 0 else 9).sum = 291 := by decide
  have hcall := Runs.call hB hχ
  have d4 := runs_dT (P := P) s [encodeValue (dLane s 3), encodeValue (dLane s 2),
    encodeValue (dLane s 1), encodeValue (dLane s 0)] (x := 4) (by decide) rfl
  have d3 := runs_dT (P := P) s [encodeValue (dLane s 2), encodeValue (dLane s 1),
    encodeValue (dLane s 0)] (x := 3) (by decide) rfl
  have d2 := runs_dT (P := P) s [encodeValue (dLane s 1), encodeValue (dLane s 0)] (x := 2)
    (by decide) rfl
  have d1 := runs_dT (P := P) s [encodeValue (dLane s 0)] (x := 1) (by decide) rfl
  have d0 := runs_dT (P := P) s [] (x := 0) (by decide) rfl
  have c4 := runs_columnT (P := P) s [encodeValue (column s 3), encodeValue (column s 2),
    encodeValue (column s 1), encodeValue (column s 0)] (x := 4) (by decide) rfl
  have c3 := runs_columnT (P := P) s [encodeValue (column s 2), encodeValue (column s 1),
    encodeValue (column s 0)] (x := 3) (by decide) rfl
  have c2 := runs_columnT (P := P) s [encodeValue (column s 1), encodeValue (column s 0)] (x := 2)
    (by decide) rfl
  have c1 := runs_columnT (P := P) s [encodeValue (column s 0)] (x := 1) (by decide) rfl
  have c0 := runs_columnT (P := P) s [] (x := 0) (by decide) rfl
  refine ⟨110 + cb + 1, by omega, ?_⟩
  have := Runs.letIn c0 (Runs.letIn c1 (Runs.letIn c2 (Runs.letIn c3 (Runs.letIn c4
    (Runs.letIn d0 (Runs.letIn d1 (Runs.letIn d2 (Runs.letIn d3 (Runs.letIn d4 hcall)))))))))
  exact this.cost_eq (by omega)

/-- The price of lane `i` of round `k`'s `χ`. -/
def chiLanePrice (k i : ℕ) : ℕ :=
  let f := chiLaneAt (complementPattern k) (complementPattern (k + 1)) i
  5 + (if chiConst f (roundConstant k) i = 0 then 0 else 2) + (if f.notY then 2 else 0) +
    (if f.notZ then 2 else 0)

theorem runs_chiOutT (s : KeccakState) (k : ℕ) {i : ℕ} (hi : i < 25) :
    Runs P (bArgs s) (chiOutT k i) (encodeValue (lane (roundModel k s) i)) (chiLanePrice k i) := by
  have := runs_chiLaneT (P := P) (chiLaneAt (complementPattern k) (complementPattern (k + 1)) i)
    (chiConstW (chiLaneAt (complementPattern k) (complementPattern (k + 1)) i) (roundConstantW k) i)
    (bArgs_get s hi) (bArgs_get s (show i - i % 5 + (i + 1) % 5 < 25 by omega))
    (bArgs_get s (show i - i % 5 + (i + 2) % 5 < 25 by omega))
  rw [toNat_chiConstW] at this
  rw [roundModel, lane_ofFn hi]
  exact this

/-- The price of round `k`'s `χ` besides the next round: its lanes and the call. -/
def chiPrice (k : ℕ) : ℕ := (List.ofFn fun i : Fin 25 ↦ chiLanePrice k i).sum + 1

/-- **`χ` and `ι` of round `k < 23`**: the call of round `k + 1`'s `θ` on `roundModel k`, at
`chiPrice k` besides it. -/
theorem runs_chiBody (s : KeccakState) {k : ℕ} (hk : k ≠ 23) {w : MachineValue} {d : ℕ}
    (hn : RunsBody P (2 * k + 3) (laneArgs (roundModel k s)) w d) :
    Runs P (bArgs s) (chiBody k) w (chiPrice k + d) := by
  have hl := runsList_ofFn (P := P) (env := bArgs s) (ts := fun i : Fin 25 ↦ chiOutT k i)
    (vs := fun i : Fin 25 ↦ encodeValue (lane (roundModel k s) i))
    (cs := fun i : Fin 25 ↦ chiLanePrice k i) fun i ↦ runs_chiOutT s k i.isLt
  rw [chiBody, ite_eq_right hk]
  exact (Runs.call hl hn).cost_eq (by unfold chiPrice; omega)

/-- The price of the last round's `χ`: its lanes, the list and the array. -/
def lastChiPrice : ℕ := (List.ofFn fun i : Fin 25 ↦ chiLanePrice 23 i).sum + 3 * 25 + 1 + 26

theorem encodeValue_state (a : KeccakState) :
    MachineValue.array (List.ofFn fun i : Fin 25 ↦ encodeValue (lane a i)).toArray = encodeValue a := by
  show _ = MachineValue.array (a.toArray.map encodeValue)
  congr 1
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_toArray, List.getElem_ofFn, Array.getElem_map]
    simp at h₁
    rw [lane_eq_getElem a h₁]
    rfl

/-- **The last round's `χ` and `ι`**: the array of `roundModel 23`'s lanes. -/
theorem runs_lastChiBody (s : KeccakState) :
    Runs P (bArgs s) (chiBody 23) (encodeValue (roundModel 23 s)) lastChiPrice := by
  have hl := runs_listT (P := P) (env := bArgs s) (ts := fun i : Fin 25 ↦ chiOutT 23 i)
    (vs := fun i : Fin 25 ↦ encodeValue (lane (roundModel 23 s) i))
    (cs := fun i : Fin 25 ↦ chiLanePrice 23 i) fun i ↦ runs_chiOutT s 23 i.isLt
  have := Runs.op (RunsList.cons hl RunsList.nil) (o := .arrayOfList) (by
    simp only [PrimitiveOperation.apply, toList?_ofList_eq, Option.map_some]; rfl)
  rw [chiBody, ite_eq_left rfl, ← encodeValue_state]
  exact this.cost_eq (by simp only [List.length_ofFn, lastChiPrice])

/-- The price of the entry besides the call's body: `4` a lane, `2` a complement, the call. -/
def entryPrice : ℕ :=
  (List.ofFn fun i : Fin 25 ↦ 4 + if complemented (complementPattern 0) i then 2 else 0).sum + 1

/-- **The entry**: on a state's array, the call of round `0`'s `θ` on the state complemented by
`complementPattern 0`. -/
theorem runs_entryBody (a : KeccakState) {w : MachineValue} {d : ℕ}
    (hn : RunsBody P 1 (laneArgs (masked (complementPattern 0) a)) w d) :
    Runs P [encodeValue a] entryBody w (entryPrice + d) := by
  have hget : ∀ i : Fin 25, Runs P [encodeValue a] (.primitive .arrayGet [.position 0, litT i, litT 0])
      (encodeValue (lane a i)) 4 := by
    intro i
    have := Runs.op (P := P) (env := [encodeValue a]) (o := .arrayGet)
      (RunsList.cons (Runs.var (i := 0) rfl) (RunsList.cons (Runs.val (.nat i)) (RunsList.cons
        (Runs.val (.nat 0)) RunsList.nil))) (v := encodeValue (lane a i)) (d := 1) (by
        show some ((a.toArray.map encodeValue).getD i (.nat 0), 1) = _
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, lane, Array.getD_eq_getD_getElem?]
        simp [i.isLt])
    exact this.cost_eq rfl
  have hl := runsList_ofFn (P := P) (env := [encodeValue a])
    (ts := fun i : Fin 25 ↦ notIfT (complemented (complementPattern 0) i)
      (.primitive .arrayGet [.position 0, litT i, litT 0]))
    (vs := fun i : Fin 25 ↦ encodeValue (lane (masked (complementPattern 0) a) i))
    (cs := fun i : Fin 25 ↦ 4 + if complemented (complementPattern 0) i then 2 else 0) fun i ↦ by
      rw [lane_masked _ _ i.isLt]
      exact runs_notIfT (hget i) _
  exact (Runs.call hl hn).cost_eq (by unfold entryPrice; omega)

end Bodies

/-! ## The rounds -/

theorem keccakFProgram_get {n : ℕ} (hn : n < 49) : keccakFProgram[n]? = some (keccakFBody n) := by
  simp [keccakFProgram, hn]

/-- The price of the last `n` rounds. -/
def roundsPrice : ℕ → ℕ
  | 0 => 0
  | n + 1 => 402 + (if n = 0 then lastChiPrice else chiPrice (23 - n)) + roundsPrice n

/-- **The rounds from `k` on**: round `k`'s `θ` on a state returns the array of `outFrom k` of it,
within `roundsPrice (24 - k)`. -/
theorem runs_rounds : ∀ n k, 24 - k = n + 1 → k ≤ 23 → ∀ s : KeccakState,
    ∃ c ≤ roundsPrice (n + 1),
      RunsBody keccakFProgram (2 * k + 1) (laneArgs s) (encodeValue (outFrom k s)) c := by
  intro n
  induction n with
  | zero =>
    intro k hk _ s
    have hk23 : k = 23 := by omega
    subst hk23
    have hχ : RunsBody keccakFProgram 48 (bArgs s) (encodeValue (roundModel 23 s)) lastChiPrice :=
      RunsBody.intro (keccakFProgram_get (by decide)) (by
        simpa [keccakFBody] using runs_lastChiBody (P := keccakFProgram) s)
    obtain ⟨c, hc, hθ⟩ := runs_thetaBody (P := keccakFProgram) s hχ
    have e : roundsPrice (0 + 1) = 402 + lastChiPrice := by simp [roundsPrice]
    refine ⟨c + lastChiPrice, by omega, ?_⟩
    have hout : outFrom 23 s = roundModel 23 s := by
      rw [outFrom, dite_eq_left (by decide), outFrom, dite_eq_right (by decide)]
    rw [hout]
    exact RunsBody.intro (keccakFProgram_get (by decide)) (by simpa [keccakFBody] using hθ)
  | succ n ih =>
    intro k hk hk23 s
    obtain ⟨c', hc', hnext⟩ := ih (k + 1) (by omega) (by omega) (roundModel k s)
    have hχ := runs_chiBody (P := keccakFProgram) s (k := k) (by omega)
      (show RunsBody keccakFProgram (2 * k + 3) _ _ _ from by
        rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]; exact hnext)
    have hχb : RunsBody keccakFProgram (2 * k + 2) (bArgs s) (encodeValue (outFrom (k + 1) (roundModel k s)))
        (chiPrice k + c') :=
      RunsBody.intro (keccakFProgram_get (by omega)) (by
        rw [keccakFBody, ite_eq_right (by omega), ite_eq_right (by omega),
          show (2 * k + 2 - 2) / 2 = k by omega]
        exact hχ)
    obtain ⟨c, hc, hθ⟩ := runs_thetaBody (P := keccakFProgram) s hχb
    refine ⟨c + (chiPrice k + c'), ?_, ?_⟩
    · have e : roundsPrice (n + 1 + 1) = 402 + chiPrice k + roundsPrice (n + 1) := by
        rw [roundsPrice, ite_eq_right (show n + 1 ≠ 0 by omega), show 23 - (n + 1) = k by omega]
      omega
    · have hout : outFrom k s = outFrom (k + 1) (roundModel k s) := by
        rw [outFrom, dite_eq_left (by omega)]
      rw [hout]
      exact RunsBody.intro (keccakFProgram_get (by omega)) (by
        rw [keccakFBody, ite_eq_right (by omega), ite_eq_left (by omega),
          show 2 * k + 1 + 1 = 2 * k + 2 by omega]
        exact hθ)

/-- **The program's price bound**: the entry and the `24` rounds. -/
def keccakFPriceBound : ℕ := entryPrice + roundsPrice 24

/-- **The program computes Keccak-f[1600]** within `keccakFPriceBound`. -/
theorem runs_keccakF (a : KeccakState) :
    ∃ c ≤ keccakFPriceBound,
      RunsBody keccakFProgram 0 [encodeValue a] (encodeValue (keccakF1600 a)) c := by
  obtain ⟨c, hc, h⟩ := runs_rounds 23 0 rfl (by decide) (masked (complementPattern 0) a)
  rw [outFrom_zero] at h
  have e : roundsPrice (23 + 1) = roundsPrice 24 := rfl
  refine ⟨entryPrice + c, by unfold keccakFPriceBound; omega, ?_⟩
  exact RunsBody.intro (keccakFProgram_get (by decide)) (by
    simpa [keccakFBody] using runs_entryBody (P := keccakFProgram) a h)

theorem keccakFPriceBound_eq : keccakFPriceBound = 13196 := by decide

end

end Recursion.KeccakPrice
