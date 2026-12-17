import RQ.Narrow
namespace RQ
set_option maxHeartbeats 6000000

def invE (d : Nat) := if d = 60 then conj d (unit d) else neg (conj d (unit d))
def generator (d : Nat) (rev : Bool) := if rev then invE d else unit d
def signed (s : Bool) (x : Z) := if s then neg x else x
def word (d : Nat) (s rev : Bool) (j : Nat) := signed s (power d (generator d rev) j)

theorem invData (e : Entry) (he : e ∈ entries) (r : Bool) :
    mul e.D (generator e.D r) (generator e.D (!r)) = (1,0) ∧
    (N e.D (generator e.D r)).natAbs = 1 ∧
    N e.D (unit e.D) = (if e.D=60 then 1 else -1) := by
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> cases r <;> decide

theorem sqLess {x y : Int} (h : x*x < y*y) : x.natAbs < y.natAbs := by
  by_cases g : x.natAbs < y.natAbs
  · exact g
  rcases Int.natAbs_eq x with a|a
  · have := sqMono (x:=y) (a:=x) (by omega) (by omega)
    omega
  · have g1 := sqMono (x:=y) (a:=-x) (by omega) (by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at g1
    omega
theorem shrink (e : Entry) (he : e ∈ entries) (x : Z)
    (hu : (N e.D x).natAbs = 1) (hb : x.2 ≠ 0) :
    ∃ r : Bool, (mul e.D (generator e.D r) x).2.natAbs < x.2.natAbs := by
  let b := x.2
  let t := tr e.D x
  have pos := posSquare hb
  have h := traceDisc e he x
  change 4*N e.D x = t*t - (e.D:Int)*b*b at h
  change 0 < b*b at pos
  let w := unit e.D
  have bounds : ((tr e.D w-2)*b).natAbs < (w.2*t).natAbs ∧
      (w.2*t).natAbs < ((tr e.D w+2)*b).natAbs := by
    constructor <;> apply sqLess <;>
      have hv : -1 ≤ N e.D x ∧ N e.D x ≤ 1 := by omega
    all_goals
      clear hu
      generalize N e.D x = n at *
      have sq (u v : Int) : u*v*(u*v) = u*u*(v*v) := by rw [Int.mul_assoc,Int.mul_left_comm v,← Int.mul_assoc]
      rw [Int.mul_assoc (e.D:Int)] at h
      rw [sq,sq]

      simp [entries] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;>
        simp [tr,w,unit] at h ⊢ <;> omega
  have hp : 2 < tr e.D w := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have g : 0 ≤ (tr e.D w-2)*(b.natAbs:Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have f : (tr e.D w-2)*(b.natAbs:Int) < ((w.2*t).natAbs:Int) ∧
      ((w.2*t).natAbs:Int) < (tr e.D w+2)*(b.natAbs:Int) := by
    rw [Int.natAbs_mul,Int.natAbs_mul (tr e.D w+2)] at bounds
    have e1 := Int.ofNat_lt.mpr bounds.1
    have e2 := Int.ofNat_lt.mpr bounds.2
    rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega : 0 ≤ tr e.D w-2)] at e1
    rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega : 0 ≤ tr e.D w+2)] at e2
    exact ⟨e1,e2⟩
  have step : 2*(mul e.D (generator e.D false) x).2 = tr e.D w*b + w.2*t ∧
      (2*(mul e.D (generator e.D true) x).2 = tr e.D w*b - w.2*t ∨
       2*(mul e.D (generator e.D true) x).2 = -(tr e.D w*b - w.2*t)) := by
    unfold generator invE
    dsimp only [w,t,b]
    by_cases h60 : e.D = 60
    · simp only [h60,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨by dsimp only [mul,tr]; expandInt,Or.inl (by dsimp only [mul,tr,conj]; expandInt)⟩
    · simp only [h60,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨by dsimp only [mul,tr]; expandInt,Or.inr (by dsimp only [mul,tr,conj,neg]; expandInt)⟩
  change ∃ r, (mul e.D (generator e.D r) x).2.natAbs < b.natAbs
  rw [Int.sub_mul,Int.add_mul] at f
  have a : tr e.D w*b = tr e.D w*(b.natAbs:Int) ∨
           tr e.D w*b = -(tr e.D w*(b.natAbs:Int)) := by
    rcases Int.natAbs_eq b with h1|h1
    · exact Or.inl (congrArg (fun k => tr e.D w*k) h1)
    · exact Or.inr ((congrArg (fun k => tr e.D w*k) h1).trans (Int.mul_neg ..))
  by_cases y : (mul e.D (generator e.D false) x).2.natAbs < b.natAbs
  · exact ⟨false,y⟩
  exact ⟨true,by omega⟩

theorem mulSigned (d : Nat) (x y : Z) (s : Bool) :
    mul d x (signed s y) = signed s (mul d x y) := by
  cases s
  · rfl
  · apply Prod.ext <;> simp [mul,signed,neg,Int.mul_neg,Int.neg_add]

theorem unitGeneration (e : Entry) (he : e ∈ entries) (x : Z)
    (hu : (N e.D x).natAbs = 1) : ∃ s r j, x = word e.D s r j := by
  generalize hi : x.2.natAbs = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hz : x.2 = 0
    · obtain ⟨a,b⟩ := x
      change b = 0 at hz
      subst b
      rw [normRat,Int.natAbs_mul] at hu
      have := Nat.eq_one_of_mul_eq_one_right hu
      rcases Int.natAbs_eq_iff.mp this with w|w
      · exact ⟨false,false,0,by rw [w]; rfl⟩
      · exact ⟨true,false,0,by rw [w]; rfl⟩
    obtain ⟨r,lt⟩ := shrink e he x hu hz
    let y := mul e.D (generator e.D r) x
    have hy : (N e.D y).natAbs = 1 := by
      rw [show y = _ from rfl,normStep,Int.natAbs_mul,(invData e he r).2.1,hu]
    obtain ⟨s,t,j,g⟩ := ih y.2.natAbs (by rwa [← hi]) y hy rfl
    have f : x = signed s (mul e.D (generator e.D (!r)) (power e.D (generator e.D t) j)) := by
      rw [← mulSigned,← word,← g]
      unfold y
      rw [← assoc,comm _ (generator _ (!r)),(invData e he r).1,oneMul]
    by_cases h : t = !r
    · subst t
      exact ⟨s,!r,j+1,f⟩
    have v : t = r := by cases r <;> cases t <;> simp_all
    subst t
    cases j with
    | zero =>
      rw [power,mulOne] at f
      exact ⟨s,!r,1,by simpa [word,power] using f⟩
    | succ j =>
      rw [power,← assoc,comm _ (generator _ (!r)),(invData e he r).1,oneMul] at f
      exact ⟨s,r,j,f⟩

def reciprocalUnit (d : Nat) (x : Z) :=
  if N d x = 1 then conj d x else neg (conj d x)
theorem inverseUnit {d : Nat} {x : Z} (h : (N d x).natAbs = 1) :
    mul d (reciprocalUnit d x) x = (1,0) ∧ (N d (reciprocalUnit d x)).natAbs = 1 := by
  have v : mul d (reciprocalUnit d x) x = (1,0) := by
    unfold reciprocalUnit
    split
    · rw [barMul]; congr 1
    · have h1 : N d x = -1 := by omega
      rw [comm,show neg (conj d x) = signed true (conj d x) from rfl,mulSigned,comm,barMul,h1]
      rfl
  have z := congrArg (fun y => (N d y).natAbs) v
  simp only [normStep,Int.natAbs_mul,h,Nat.mul_one,normRat] at z
  exact ⟨v,z⟩

theorem powersInverse (e : Entry) (he : e ∈ entries) (j : Nat) :
    mul e.D (power e.D (invE e.D) j) (power e.D (unit e.D) j) = (1,0) := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    have h : mul e.D (invE e.D) (unit e.D) = (1,0) := (invData e he true).1
    rw [power,power,assoc,interchange _ (power ..),← assoc,h,oneMul,ih]

theorem twoUnit (e : Entry) (he : e ∈ entries) (x y : Z)
    (hx : (N e.D x).natAbs = 1) (hy : (N e.D y).natAbs = 1) :
    ∃ s j, y = mul e.D x (word e.D s false j) ∨ x = mul e.D y (word e.D s false j) := by
  obtain ⟨f,g⟩ := inverseUnit hx
  obtain ⟨s,r,j,w⟩ := unitGeneration e he (mul e.D (reciprocalUnit e.D x) y)
    (by rw [normStep,Int.natAbs_mul,g,hy])
  have v : y = mul e.D x (word e.D s r j) := by
    rw [← w,← assoc,comm _ x,f,oneMul]
  refine ⟨s,j,?_⟩
  cases r
  · exact Or.inl v
  right
  rw [v,assoc]
  have z : mul e.D (word e.D s true j) (word e.D s false j) = (1,0) := by
    change mul _ (signed s (power _ (invE _) _)) (signed s (power _ (unit _) _)) = _
    rw [mulSigned,comm,mulSigned,comm,powersInverse e he]
    cases s <;> rfl
  rw [z,mulOne]

theorem noThree (e : Entry) (he : e ∈ entries) (x : Z)
    (hu : (N e.D x).natAbs = 1) : (N e.D (add (1,0) x)).natAbs ≠ 1 := by
  rw [(signedNorms e.D x).1]
  intro hv
  have b : -3 ≤ tr e.D x ∧ tr e.D x ≤ 3 := by omega
  have z := sqMono b.1 b.2
  have t := traceDisc e he x
  by_cases h : x.2 = 0
  · obtain ⟨a,r⟩ := x
    change r = 0 at h
    subst r
    rw [normRat] at hu hv
    have := sqPos a
    simp [tr] at hv
    omega
  have m : (40:Int) ≤ e.D := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.2*x.2 from posSquare h)
    (show 0 ≤ (e.D:Int) by omega)
  rw [Int.mul_assoc (e.D:Int)] at t
  omega
end RQ
