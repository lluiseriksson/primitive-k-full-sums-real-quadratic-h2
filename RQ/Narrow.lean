import RQ.Product
namespace RQ
set_option maxHeartbeats 3000000
variable {d : Nat} {I J : Lattice}

theorem posSquare {a : Int} (h : a ≠ 0) : 0 < a*a := by
  have := sqPos a
  have := Int.mul_ne_zero h h
  omega
theorem forget (h : strict d I J) : wide d I J := by
  obtain ⟨x,y,v,w⟩ := h
  exact ⟨x,y,fun r => by rw [r,Int.zero_mul] at v; omega,
    fun r => by rw [r,Int.mul_zero] at v; omega,w⟩
theorem unitAction {x : Z} (h : Closed d I) (u : mul d x (conj d x) = (1,0) ∨
    mul d x (neg (conj d x)) = (1,0)) : sc d x I = I := by
  have inv : ∃ y, mul d x y = (1,0) := by
    rcases u with a|a <;> exact ⟨_,a⟩
  obtain ⟨y,hy⟩ := inv
  funext z
  apply propext
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact h.times ha x
  · exact fun hz => ⟨_,h.times hz y,by rw [← assoc,hy,oneMul]⟩

theorem signs (e : Entry) (he : e ∈ entries) :
    N e.D (unit e.D) = (if e.D = 60 then 1 else -1) ∧
    mul e.D (unit e.D) (conj e.D (unit e.D)) = (1,0) ∨
    N e.D (unit e.D) = -1 ∧ mul e.D (unit e.D) (neg (conj e.D (unit e.D))) = (1,0) := by
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
theorem narrowTwo (e : Entry) (he : e ∈ entries) (hd : e.D ≠ 60)
    (hj : Closed e.D J) : strict e.D I J ↔ wide e.D I J := by
  refine ⟨forget,?_⟩
  rintro ⟨x,y,hx,hy,w⟩
  have u := signs e he
  simp only [hd,ite_false] at u
  have hn := u.elim And.left And.left
  have a := unitAction hj (x:=unit e.D) (u.imp And.right And.right)
  by_cases h : 0 < N e.D x * N e.D y
  · exact ⟨x,y,h,w⟩
  have n := Int.mul_ne_zero hx hy
  exact ⟨x,mul e.D y (unit e.D),by rw [normStep,hn,Int.mul_neg_one,Int.mul_neg]; omega,
    by rw [← scSc,a,w]⟩

def twist (b : Bool) : Z := if b then (3,-1) else (1,0)
def four (a b : Bool) := sc 60 (twist b) (rep 60 a)
theorem twistNorm (b : Bool) : N 60 (twist b) = if b then -6 else 1 := by cases b <;> decide
theorem twistNZ (b : Bool) : N 60 (twist b) ≠ 0 := by cases b <;> decide
theorem narrowCover {I : Lattice} (h : Ideal 60 I) :
    ∃ a b, strict 60 I (four a b) := by
  obtain ⟨a,x,y,hx,hy,w⟩ := twoClasses ⟨60⟩ (by simp [entries]) h
  change N 60 x ≠ 0 at hx
  change N 60 y ≠ 0 at hy
  change sc 60 x I = sc 60 y (rep 60 a) at w
  have n := Int.mul_ne_zero hx hy
  by_cases p : 0 < N 60 x * N 60 y
  · exact ⟨a,false,x,y,p,by simpa [four,twist] using w⟩
  refine ⟨a,true,mul 60 (twist true) x,y,?_,?_⟩
  · rw [normStep,twistNorm,Int.mul_assoc]
    simp
    omega
  · rw [four,← scSc,w,scSwap]
theorem sameNorm60 {x y : Z} (hx : N 60 x ≠ 0)
    (h : prin 60 x = prin 60 y) : N 60 y = N 60 x := by
  have hy : prin 60 x y := by rw [h]; exact ⟨(1,0),trivial,by simp⟩
  obtain ⟨u,_,rfl⟩ := hy
  have g := equalPrin h
  rw [normStep] at g ⊢
  have no := excludes (show impossible 60 3 (-1) = true by decide) u
  have t : N 60 u = 1 := by
    rcases Int.natAbs_eq (N 60 x * N 60 u) with a|a <;>
      rw [← g] at a <;> rcases Int.natAbs_eq (N 60 x) with b|b
    all_goals
      have z : N 60 u = 1 ∨ N 60 u = -1 := by
        first
        | left; apply Int.eq_of_mul_eq_mul_left hx; rw [Int.mul_one]; omega
        | right; apply Int.eq_of_mul_eq_mul_left hx; rw [Int.mul_neg_one]; omega
      omega
  rw [t,Int.mul_one]
theorem fixesNorm (a : Bool) {x y : Z} (hx : N 60 x ≠ 0)
    (w : sc 60 x (rep 60 a) = sc 60 y (rep 60 a)) : N 60 y = N 60 x := by
  cases a
  · exact sameNorm60 hx w
  change sc 60 x (Q 60) = sc 60 y (Q 60) at w
  have z := congrArg (fun A => prod 60 A (Q 60)) w
  have sq : prod 60 (Q 60) (Q 60) = prin 60 (delta 60) := qSquare ⟨60⟩ (by simp [entries])
  rw [prodSc,prodSc,sq,prin,scSwap,scSwap 60 y] at z
  exact sameNorm60 hx (scCancel (by decide : N 60 (delta 60) ≠ 0) z)

theorem narrowDistinct (a b c f : Bool) :
    strict 60 (four a b) (four c f) ↔ a=c ∧ b=f := by
  constructor
  · intro h
    have hc : a = c := uniqueBit ⟨60⟩ (by simp [entries])
      (wTrans (wSymm (wSc _ (twistNZ b))) (wTrans (forget h) (wSc _ (twistNZ f))))
    subst c
    obtain ⟨x,y,g,w⟩ := h
    rw [four,four,scSc,scSc] at w
    have hx : N 60 x ≠ 0 := fun r => by rw [r,Int.zero_mul] at g; omega
    have v := fixesNorm a (nw hx (twistNZ b)) w
    rw [normStep,normStep,twistNorm,twistNorm] at v
    have gx := congrArg (fun u => N 60 x*u) v
    have sx := posSquare hx
    have hy : N 60 y ≠ 0 := fun r => by rw [r,Int.mul_zero] at g; omega
    have gy := congrArg (fun u => N 60 y*u) v
    have sy := posSquare hy
    cases b <;> cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true,← Int.mul_assoc,
      Int.mul_one,Int.mul_comm (N 60 y) (N 60 x)] at gx gy <;> simp <;> omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨(1,0),(1,0),by decide,rfl⟩
end RQ
