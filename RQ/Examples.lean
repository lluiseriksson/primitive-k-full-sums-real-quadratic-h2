import RQ.Generator
namespace RQ
set_option maxHeartbeats 4000000
abbrev Triple := Z × Z × Z
def heightSquared (d : Nat) (t : Triple) : Z :=
  let (x,y,z) := t
  let m := fun (a b c : Z) => larger d (ab d a) (larger d (ab d b) (ab d c))
  mul d (m x y z) (m (conj d x) (conj d y) (conj d z))
def exception : Triple := ((-4,-1),(-4,1),(8,0))
def inside (d : Nat) (t : Triple) : Prop :=
  pos d (add (heightSquared d t) (-(2^(2*bits)),0)) = false

def diff (d : Nat) (s : Bool) (j : Nat) := add (1,0) (word d s false j)
def pairPow (d : Nat) (A : Lattice) : Nat → Lattice
  | 0 => whole
  | n+1 => prod d (prod d A A) (pairPow d A n)
theorem prinProd (d : Nat) (x y : Z) :
    prod d (prin d x) (prin d y) = prin d (mul d x y) := by
  rw [prin,prin,prodSc,prodWhole (scClosed (wholeClosed _) _),scSc,prin]
theorem paired (d : Nat) (A : Lattice) (g : Z) (h : prod d A A = prin d g) (n : Nat) :
    pairPow d A n = prin d (power d g n) := by
  induction n with
  | zero => simp [pairPow,power,prin]
  | succ n ih => rw [pairPow,h,ih,prinProd,power]

theorem associate {d : Nat} {u x y : Z} (hu : (N d u).natAbs = 1)
    (h : x = mul d y u) : prin d x = prin d y := by
  have v : sc d u whole = whole := by
    funext a
    apply propext
    exact ⟨fun _ => trivial,fun _ => ⟨mul d (reciprocalUnit d u) a,trivial,by
      rw [← assoc,comm _ u,(inverseUnit hu).1,oneMul]⟩⟩
  rw [h,prin,← scSc,v,prin]

theorem orderSix :
    prin 60 (diff 60 false 2) = pairPow 60 (Q 60) 3 ∧
    prin 60 (8,0) = pairPow 60 (Q 60) 3 ∧
    heightSquared 60 exception = (64,0) ∧
    mul 60 (-4,-1) (4,-1) = (-1,0) ∧ mul 60 (-4,1) (4,1) = (-1,0) ∧
    add (-4,-1) (add (-4,1) (8,0)) = (0,0) := by
  rw [paired 60 _ _ (qSquare ⟨60⟩ (by simp [entries]))]
  exact ⟨associate (u:=(4,1)) (by decide) (by decide),rfl,by decide,by decide,by decide,by decide⟩

theorem repeated (e : Entry) (he : e ∈ entries) (hd : e.D%2 = 0) :
    prin e.D (diff e.D false 0) = prod e.D (Q e.D) (Q e.D) := by
  rw [qSquare e he]
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction

def other (d : Nat) := lat (p0 d) (-1)
theorem splitPair (d : Nat) (hd : d=65 ∨ d=85) :
    prod d (Q d) (other d) = prin d (p0 d,0) := by
  have H : b0 d = 0 ∧ T d = 1 ∧ F d = p0 d*(if d=65 then 8 else 7) := by
    rcases hd with rfl|rfl <;> decide
  unfold Q other
  rw [H.1]
  funext z
  apply propext
  constructor
  · intro h
    apply h _ (scClosed (wholeClosed d) (p0 d,0))
    rintro _ _ ⟨i,j,rfl⟩ ⟨u,v,rfl⟩
    refine ⟨(i*(p0 d*u-v)+(if d=65 then 8 else 7)*j*v,i*v+j*u),trivial,?_⟩
    unfold F T at H
    simp only [mul,H.2.1,H.2.2,Int.zero_mul,Int.add_zero]
    apply Prod.ext <;> dsimp only <;> expandInt
  · rintro ⟨a,_,rfl⟩
    have q : lat (p0 d) 0 (p0 d,0) := ⟨1,0,by simp⟩
    have r : lat (p0 d) (-1) (p0 d,0) := ⟨1,0,by simp⟩
    have f : lat (p0 d) 0 (0,1) := ⟨0,1,by simp⟩
    have g : lat (p0 d) (-1) (-1,1) := ⟨0,1,by simp⟩
    have C := prodClosed d (lat (p0 d) 0) (lat (p0 d) (-1))
    have v := C.comb (pair f r) (pair q g) 1 (-1)
    have E : lin 1 (-1) (mul d (0,1) (p0 d,0)) (mul d (p0 d,0) (-1,1)) = (p0 d,0) := by
      simp [mul,lin,Int.add_right_neg]
    rw [E] at v
    rw [comm]
    exact C.times v a

theorem orderFour : prin 65 (diff 65 true 2) =
    prod 65 (prod 65 (prod 65 (Q 65) (other 65)) (prod 65 (Q 65) (other 65)))
      (prod 65 (prod 65 (Q 65) (other 65)) (prod 65 (Q 65) (other 65))) := by
  rw [splitPair 65 (by decide),prinProd,prinProd]
  exact associate (u:=(-7,-2)) (by decide) (by decide)
theorem orderTwo85 :
    prin 85 (diff 85 true 1) = prod 85 (Q 85) (Q 85) ∧
    prin 85 (diff 85 false 1) = prin 85 (conj 85 (delta 85)) ∧
    prin 85 (diff 85 true 2) =
      prod 85 (prod 85 (Q 85) (other 85)) (prod 85 (Q 85) (other 85)) := by
  rw [splitPair 85 (by decide),prinProd,
    show prod 85 (Q 85) (Q 85) = prin 85 (delta 85) from qSquare ⟨85⟩ (by simp [entries])]
  exact ⟨associate (u:=(-1,0)) (by decide) (by decide),
    associate (u:=(-4,-1)) (by decide) (by decide),
    associate (u:=(-4,-1)) (by decide) (by decide)⟩
end RQ
