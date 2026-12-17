import RQ.Reduction
namespace RQ
set_option maxHeartbeats 4000000
variable {d : Nat} {I J K : Lattice}

theorem wholeClosed (d : Nat) : Closed d whole := ⟨by intros; trivial,by intros; trivial⟩
theorem scClosed (h : Closed d I) (x : Z) : Closed d (sc d x I) := by
  constructor
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ i j
    exact ⟨_,h.comb hu hv i j,(linMul ..).symm⟩
  · rintro _ ⟨u,hu,rfl⟩ z
    exact ⟨_,h.times hu z,interchange ..⟩
theorem pair {x y : Z} (hx : I x) (hy : J y) : prod d I J (mul d x y) :=
  fun _ _ f => f _ _ hx hy
theorem prodClosed (d : Nat) (I J : Lattice) : Closed d (prod d I J) :=
  ⟨fun h g i j _ C f => C.comb (h _ C f) (g _ C f) i j,
   fun h z _ C f => C.times (h _ C f) z⟩
theorem prodComm (d : Nat) (I J : Lattice) : prod d I J = prod d J I := by
  have v {A B : Lattice} {x : Z} (h : prod d A B x) : prod d B A x :=
    fun K C f => h K C (fun a b ha hb => by rw [comm]; exact f b a hb ha)
  exact funext fun _ => propext ⟨v,v⟩
theorem prodWhole (h : Closed d I) : prod d whole I = I := by
  funext x
  apply propext
  exact ⟨fun w => w I h (fun a _ _ hy => h.times hy a),
    fun hx => by simpa using (pair (d:=d) (show whole (1,0) from trivial) hx)⟩
theorem prodSc (d : Nat) (x : Z) (I J : Lattice) :
    prod d (sc d x I) J = sc d x (prod d I J) := by
  funext z
  apply propext
  constructor
  · intro h
    apply h _ (scClosed (prodClosed d I J) x)
    rintro _ v ⟨u,hu,rfl⟩ hv
    exact ⟨_,pair hu hv,assoc ..⟩
  · rintro ⟨u,hu,rfl⟩
    let A : Lattice := fun a => prod d (sc d x I) J (mul d x a)
    have C := prodClosed d (sc d x I) J
    have ca : Closed d A := by
      constructor
      · intro a b ha hb i j
        unfold A
        rw [linMul]
        exact C.comb ha hb i j
      · intro a ha y
        unfold A
        rw [interchange]
        exact C.times ha y
    apply hu A ca
    intro a b ha hb
    unfold A
    rw [← assoc]
    exact pair ⟨a,ha,rfl⟩ hb
theorem wProd (h : wide d I J) (K : Lattice) : wide d (prod d I K) (prod d J K) := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  exact ⟨x,y,hx,hy,by rw [← prodSc,e,prodSc]⟩

def P (d : Nat) : Z := (p0 d,0)
def W (d : Nat) : Z := (b0 d,1)
def coeff (d : Nat) : Int := if d = 104 then -6 else if d = 60 ∨ d = 65 then -3 else -2
def divBy (d : Nat) (g x : Z) : Bool :=
  let v := mul d (conj d g) x
  decide (x = mul d g (v.1/N d g,v.2/N d g))

theorem squareData : entries.all (fun e =>
    let r := e.D
    let a := mul r (P r) (P r)
    let b := mul r (P r) (W r)
    let c := mul r (W r) (W r)
    decide (p0 r ∣ N r (W r) ∧ (N r (delta r)).natAbs = (p0 r).natAbs^2 ∧
      delta r = lin 1 1 (lin (coeff r) (-b0 r) a b) c) &&
    divBy r (delta r) a && divBy r (delta r) b && divBy r (delta r) c) = true :=
  by decide +kernel
theorem qIdeal (e : Entry) (he : e ∈ entries) : Ideal e.D (Q e.D) := by
  have h := List.all_eq_true.mp squareData e he
  have t := List.all_eq_true.mp routes e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h t
  exact ⟨latClosed h.1.1.1.1,_,t.1.2,1,0,by simp⟩
theorem divided {g x : Z} (h : divBy d g x = true) : prin d g x := by
  simp only [divBy,decide_eq_true_eq] at h
  exact ⟨_,trivial,h⟩
theorem qSquare (e : Entry) (he : e ∈ entries) :
    prod e.D (Q e.D) (Q e.D) = prin e.D (delta e.D) := by
  have h := List.all_eq_true.mp squareData e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,_,hd⟩,ha⟩,hb⟩,hc⟩ := h
  have hp : Q e.D (P e.D) := ⟨1,0,by simp [P]⟩
  have hw : Q e.D (W e.D) := ⟨0,1,by simp [W]⟩
  have C := scClosed (wholeClosed e.D) (delta e.D)
  have gen {a : Z} (i j : Int) :
      mul e.D (p0 e.D*i+b0 e.D*j,j) a =
        lin i j (mul e.D (P e.D) a) (mul e.D (W e.D) a) := by
    rw [comm,comm _ (P _),comm _ (W _),← linMul]
    simp [lin,P,W,Int.mul_comm]
  funext x
  apply propext
  constructor
  · intro hz
    apply hz _ C
    rintro _ _ ⟨i,j,rfl⟩ ⟨u,v,rfl⟩
    rw [gen,comm _ (P _),comm _ (W _),gen,gen,comm _ (W _) (P _)]
    exact C.comb (C.comb (divided ha) (divided hb) u v) (C.comb (divided hb) (divided hc) u v) i j
  · rintro ⟨y,_,rfl⟩
    have A := prodClosed e.D (Q e.D) (Q e.D)
    rw [comm,hd]
    exact A.times (A.comb (A.comb (pair hp hp) (pair hp hw) _ _) (pair hw hw) _ _) _

theorem equalPrin {u v : Z} (h : prin d u = prin d v) : (N d u).natAbs = (N d v).natAbs := by
  have step {a b : Z} (g : prin d a = prin d b) : (N d b).natAbs ∣ (N d a).natAbs := by
    have ha : prin d b a := by rw [← g]; exact ⟨(1,0),trivial,by simp⟩
    obtain ⟨x,_,e⟩ := ha
    rw [e,normStep,Int.natAbs_mul]
    exact ⟨_,rfl⟩
  exact Nat.dvd_antisymm (step h.symm) (step h)
theorem widePrincipal {I : Lattice} : wide d I whole ↔ ∃ x, N d x ≠ 0 ∧ I = prin d x := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have v : sc d x I y := by rw [h]; exact ⟨(1,0),trivial,by simp⟩
    obtain ⟨u,_,rfl⟩ := v
    rw [normStep] at hy
    refine ⟨u,fun w => hy (by rw [w,Int.mul_zero]),scCancel hx ?_⟩
    rw [h,prin,scSc]
  · rintro ⟨x,hx,rfl⟩
    exact wSc _ hx

def modulus (d : Nat) : Int := if d = 104 then 13 else 5
theorem normMod (d : Nat) (x : Z) (p : Int) :
    N d x % p = N d (x.1%p,x.2%p) % p := by
  dsimp only [N,binaryNorm]
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod x.1 x.1,Int.mul_emod (_ * x.1),
      Int.mul_emod _ x.1,Int.mul_emod (_ * x.2),Int.mul_emod _ x.2]
  symm
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod (x.1%p) (x.1%p),Int.mul_emod (_ * (x.1%p)),
      Int.mul_emod _ (x.1%p),Int.mul_emod (_ * (x.2%p)),Int.mul_emod _ (x.2%p)]
  simp

def impossible (d : Nat) (m n : Int) := decide (0 < m) &&
  (List.range m.toNat).all fun i => (List.range m.toNat).all fun j =>
    decide (N d (i,j)%m ≠ n%m)
theorem excludes {m n : Int} (h : impossible d m n = true) (x : Z) : N d x ≠ n := by
  simp only [impossible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have a := Int.emod_nonneg x.1 (by omega : m ≠ 0)
  have b := Int.emod_nonneg x.2 (by omega : m ≠ 0)
  have c := Int.emod_lt_of_pos x.1 h.1
  have f := Int.emod_lt_of_pos x.2 h.1
  have t := h.2 (x.1%m).toNat (by omega) (x.2%m).toNat (by omega)
  rw [Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,← normMod] at t
  exact fun g => t (by rw [g])
theorem normObstruction (e : Entry) (he : e ∈ entries) (x : Z) :
    (N e.D x).natAbs ≠ (p0 e.D).natAbs := by
  have cert : entries.all (fun r => impossible r.D (modulus r.D) (p0 r.D) &&
    impossible r.D (modulus r.D) (-p0 r.D)) = true := by decide +kernel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert e he)
  have := excludes a x
  have := excludes b x
  omega

theorem qNonprincipal (e : Entry) (he : e ∈ entries) : ¬wide e.D (Q e.D) whole := by
  intro h
  obtain ⟨u,_,hu⟩ := widePrincipal.mp h
  have f := qSquare e he
  rw [hu,prin,prodSc,prodWhole (scClosed (wholeClosed _) _),scSc] at f
  have g := equalPrin (u:=mul e.D u u) f
  have c := List.all_eq_true.mp squareData e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c
  rw [normStep,Int.natAbs_mul,c.1.1.1.2.1,Nat.pow_two] at g
  have z {a b : Nat} (h : a < b) : a*a < b*b :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_left h (by omega))
  have w := normObstruction e he u
  rcases Nat.lt_or_gt_of_ne w with v|v
  · exact Nat.ne_of_lt (z v) g
  · exact Nat.ne_of_lt (z v) g.symm

theorem uniqueBit (e : Entry) (he : e ∈ entries) {a b : Bool}
    (h : wide e.D (rep e.D a) (rep e.D b)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (qNonprincipal e he (wSymm h))
  · exact False.elim (qNonprincipal e he h)
  · rfl
theorem repProduct (e : Entry) (he : e ∈ entries) (a b : Bool) :
    wide e.D (prod e.D (rep e.D a) (rep e.D b)) (rep e.D (a ^^ b)) := by
  cases a <;> cases b <;> simp only [rep,Bool.false_xor,Bool.true_xor,Bool.not_false,
    Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
  · rw [prodWhole (wholeClosed _)]
    exact wRefl ..
  · rw [prodWhole (qIdeal e he).1]
    exact wRefl ..
  · rw [prodComm,prodWhole (qIdeal e he).1]
    exact wRefl ..
  · rw [qSquare e he]
    apply wSc
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide

theorem productBit (e : Entry) (he : e ∈ entries) {a b : Bool}
    (h : wide e.D I (rep e.D a)) (g : wide e.D J (rep e.D b)) :
    wide e.D (prod e.D I J) (rep e.D (a ^^ b)) := by
  apply wTrans (wProd h J)
  rw [prodComm]
  exact wTrans (wProd g _) (by rw [prodComm]; exact repProduct e he a b)

theorem classIso (e : Entry) (he : e ∈ entries) :
    (∀ A, Ideal e.D A → ∃ b, wide e.D A (rep e.D b)) ∧
    (∀ a b, wide e.D (rep e.D a) (rep e.D b) ↔ a=b) ∧
    (∀ a b, wide e.D (prod e.D (rep e.D a) (rep e.D b)) (rep e.D (a ^^ b))) :=
  ⟨fun _ h => twoClasses e he h,fun _ _ => ⟨uniqueBit e he,by rintro rfl; exact wRefl ..⟩,repProduct e he⟩

def factors (d : Nat) : List (Lattice × Bool) → Lattice
  | [] => whole
  | (I,_)::xs => prod d I (factors d xs)
def parity : List (Lattice × Bool) → Bool
  | [] => false
  | (_,b)::xs => b ^^ parity xs
theorem parityCriterion (e : Entry) (he : e ∈ entries) (xs : List (Lattice × Bool))
    (h : ∀ p ∈ xs, wide e.D p.1 (rep e.D p.2)) :
    (∃ x, N e.D x ≠ 0 ∧ factors e.D xs = prin e.D x) ↔ parity xs = false := by
  have hw : wide e.D (factors e.D xs) (rep e.D (parity xs)) := by
    induction xs with
    | nil => exact wRefl ..
    | cons p xs ih =>
      exact productBit e he (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  rw [← widePrincipal]
  exact ⟨fun hh => uniqueBit e he (b:=false) (wTrans (wSymm hw) hh),fun hh => by
    rw [hh] at hw
    exact hw⟩
end RQ
