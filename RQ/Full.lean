import RQ.Examples
namespace RQ
set_option maxHeartbeats 6000000

structure Prime (d : Nat) (A : Lattice) : Prop where
  ideal : Ideal d A
  proper : ¬A (1,0)
  test : ∀ x y, A (mul d x y) → A x ∨ A y

def ipow (d : Nat) (A : Lattice) : Nat → Lattice
  | 0 => whole
  | j+1 => prod d (ipow d A j) A
def FullAt (d k : Nat) (x : Z) := ∀ A, Prime d A → A x → ipow d A k x
def ExactAt (d k : Nat) (x : Z) := FullAt d k x ∧ ¬ FullAt d (k+1) x

variable {d : Nat} {A B : Lattice} {x y : Z}

theorem ipowClosed (d : Nat) (A : Lattice) (k : Nat) : Closed d (ipow d A k) := by
  cases k
  · exact wholeClosed d
  · exact prodClosed ..
theorem ipowLe (d : Nat) (h : ∀ u, A u → B u) (k : Nat) (x : Z) :
    ipow d A k x → ipow d B k x := by
  induction k generalizing x with
  | zero => exact id
  | succ k ih =>
    exact fun w => w _ (prodClosed d (ipow d B k) B) (fun u v f g => pair (ih u f) (h v g))

theorem latMem (a b : Int) (x : Z) : lat a b x ↔ (x.1-b*x.2)%a = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,by simp⟩
  · rintro ⟨i,h⟩
    exact ⟨i,x.2,Prod.ext (by dsimp only; omega) rfl⟩

theorem smallPrime {a b : Int} (hp : a = 2 ∨ a = 3)
    (h : a ∣ N d (b,1)) : Prime d (lat a b) := by
  refine ⟨⟨latClosed h,a,by omega,1,0,by simp⟩,?_,?_⟩
  · rw [latMem]
    simp
    rcases hp with rfl|rfl <;> decide
  intro x y he
  rw [latMem] at he
  rw [latMem,latMem]
  have z : (x.1-b*x.2)*(y.1-b*y.2) =
      (mul d x y).1-b*(mul d x y).2 + N d (b,1)*(x.2*y.2) := by
    dsimp only [mul,N,binaryNorm]
    expandInt
  have v := Int.dvd_add (Int.dvd_iff_emod_eq_zero.mpr he) (show a ∣ N d (b,1)*(x.2*y.2) from Int.dvd_mul_of_dvd_left h)
  rw [← z,Int.dvd_iff_emod_eq_zero,Int.mul_emod] at v
  generalize (x.1-b*x.2) = u at *
  generalize (y.1-b*y.2) = w at *
  have hu := Int.emod_nonneg u (show a ≠ 0 by omega)
  have hw := Int.emod_nonneg w (show a ≠ 0 by omega)
  have e := Int.emod_lt_of_pos u (show 0 < a by omega)
  have f := Int.emod_lt_of_pos w (show 0 < a by omega)
  have l : u%a=0 ∨ u%a=1 ∨ u%a=2 := by omega
  have r : w%a=0 ∨ w%a=1 ∨ w%a=2 := by omega
  rcases l with i|i|i <;> rcases r with j|j|j <;>
    rcases hp with rfl|rfl <;> rw [i,j] at v <;> omega
theorem primeQ (e : Entry) (he : e ∈ entries) : Prime e.D (Q e.D) :=
  smallPrime (by unfold p0; split <;> simp) (latDvd (qIdeal e he).1)
theorem noUnitIn (h : Prime d A) (u : (N d x).natAbs = 1) : ¬A x := by
  intro g
  have z := h.ideal.1.times g (reciprocalUnit d x)
  rw [(inverseUnit u).1] at z
  exact h.proper z
theorem inBase (h : Prime d A) (k : Nat) (w : A (power d x k)) : A x := by
  induction k with
  | zero => exact False.elim (h.proper w)
  | succ k ih => exact (h.test x _ w).elim id ih
theorem powSquare (h : Closed d A) (sq : prod d A A = prin d x) (m : Nat) :
    ipow d A (2*m) = prin d (power d x m) := by
  induction m with
  | zero => simp [ipow,prin,power]
  | succ n ih =>
    rw [Nat.mul_succ,ipow,ipow,ih,prin,prodSc,prodWhole h,prodSc,sq,prin,scSc,power,comm]; rfl
theorem squareFull (h : Prime d A) (sq : prod d A A = prin d x) (hx : N d x ≠ 0)
    (m : Nat) (hm : 0 < m) (u : Z) (hu : (N d u).natAbs = 1)
    (w : y = mul d (power d x m) u) : ExactAt d (2*m) y := by
  have f : ipow d A (2*m) y := by
    rw [powSquare h.ideal.1 sq]
    exact ⟨u,trivial,w⟩
  constructor
  · intro P0 hp hy
    rw [w] at hy
    have hg := inBase hp m ((hp.test _ _ hy).resolve_right (noUnitIn hp hu))
    have sub (v : Z) (hv : A v) : P0 v := by
      have hh := pair (d:=d) hv hv
      rw [sq] at hh
      obtain ⟨z,_,e⟩ := hh
      have := hp.ideal.1.times hg z
      rw [comm,← e] at this
      exact (hp.test v v this).elim id id
    exact ipowLe d sub _ _ f
  · intro larger
    have g : A y := by
      have gg : A x := by
        have v : prod d A A x := by rw [sq]; exact ⟨(1,0),trivial,by simp⟩
        exact v _ h.ideal.1 (fun _ z h1 _ => by rw [comm]; exact h.ideal.1.times h1 z)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [w,power,comm,comm d x]
      exact h.ideal.1.times (h.ideal.1.times gg _) _
    have hl := larger A h g
    rw [ipow,powSquare h.ideal.1 sq,prin,prodSc,prodWhole h.ideal.1] at hl
    obtain ⟨v,hv,eq⟩ := hl
    have nz (n : Nat) : N d (power d x n) ≠ 0 := by
      induction n with
      | zero => simp [power]
      | succ n ih => exact nw hx ih
    have := cancel (nz m) (w.symm.trans eq)
    exact noUnitIn h hu (this.symm ▸ hv)

theorem powerFull (d m : Nat) (x u : Z) (hu : (N d u).natAbs = 1) :
    FullAt d m (mul d (power d x m) u) := by
  intro A h hy
  have hx := inBase h m ((h.test _ _ hy).resolve_right (noUnitIn h hu))
  have g (n : Nat) : ipow d A n (power d x n) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [power,comm]
      exact pair ih hx
  rw [comm]
  exact (ipowClosed d A m).times (g m) u

theorem squareOther85 : prod 85 (other 85) (other 85) = prin 85 (4,-1) := by
  let a : Z := (3,0)
  let b : Z := (-1,1)
  have ha : other 85 a := ⟨1,0,by decide⟩
  have hb : other 85 b := ⟨0,1,by decide⟩
  have gen (i j : Int) (z : Z) : mul 85 (3*i+(-1)*j,j) z =
      lin i j (mul 85 a z) (mul 85 b z) := by
    rw [comm,comm _ a,comm _ b,← linMul]
    simp [lin,a,b,Int.mul_comm]
  funext z
  apply propext
  constructor
  · intro h
    have C := scClosed (wholeClosed 85) (4,-1)
    apply h _ C
    change ∀ x y, lat 3 (-1) x → lat 3 (-1) y → _
    rintro _ _ ⟨i,j,rfl⟩ ⟨u,v,rfl⟩
    rw [gen,comm _ a,comm _ b,gen,gen,comm _ b a]
    exact C.comb (C.comb (divided (by decide)) (divided (by decide)) u v)
      (C.comb (divided (by decide)) (divided (by decide)) u v) i j
  · rintro ⟨v,_,rfl⟩
    have C := prodClosed 85 (other 85) (other 85)
    have h := C.comb (pair ha ha) (pair hb hb) (-2) 1
    rw [show lin (-2) 1 (mul 85 a a) (mul 85 b b) = (4,-1) by decide] at h
    rw [comm]
    exact C.times h v

theorem upperSplit (e : Entry) (he : e ∈ entries) (m : Nat) (x v : Z)
    (h : Q e.D x) (g : x = mul e.D (power e.D (delta e.D) m) v)
    (nz : N e.D (power e.D (delta e.D) m) ≠ 0) (out : ¬Q e.D v) :
    ¬FullAt e.D (2*m+1) x := by
  intro t
  have y := t _ (primeQ e he) h
  rw [ipow,powSquare (qIdeal e he).1 (qSquare e he),prin,prodSc,prodWhole (qIdeal e he).1] at y
  obtain ⟨z,hz,w⟩ := y
  exact out ((cancel nz (g.symm.trans w)).symm ▸ hz)

theorem exactRepeated (e : Entry) (he : e ∈ entries) (hd : e.D%2 = 0) :
    ExactAt e.D 2 (diff e.D false 0) := by
  apply squareFull (primeQ e he) (qSquare e he) _ 1 (by decide) (1,0) (by simp)
  all_goals
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

theorem exact60 : ExactAt 60 6 (diff 60 false 2) ∧ ExactAt 60 6 (8,0) := by
  have h : Prime 60 (Q 60) := primeQ ⟨60⟩ (by simp [entries])
  have sq : prod 60 (Q 60) (Q 60) = prin 60 (2,0) := qSquare ⟨60⟩ (by simp [entries])
  exact ⟨squareFull h sq (by decide) 3 (by decide) (4,1) (by decide) (by decide),
    squareFull h sq (by decide) 3 (by decide) (1,0) (by decide) (by decide)⟩

theorem exact65 : ExactAt 65 4 (diff 65 true 2) := by
  refine ⟨?_,?_⟩
  · rw [show diff 65 true 2 = mul 65 (power 65 (2,0) 4) (-7,-2) by decide]
    exact powerFull 65 4 (2,0) (-7,-2) (by decide)
  apply upperSplit ⟨65⟩ (by simp [entries]) 2 _ (1,-1)
  all_goals first | decide | (unfold Q; rw [latMem]; decide)

theorem exact85 : ExactAt 85 2 (diff 85 true 1) ∧ ExactAt 85 2 (diff 85 false 1) ∧
    ExactAt 85 2 (diff 85 true 2) := by
  have h : Prime 85 (Q 85) := primeQ ⟨85⟩ (by simp [entries])
  have sq : prod 85 (Q 85) (Q 85) = prin 85 (3,1) := qSquare ⟨85⟩ (by simp [entries])
  have f : Prime 85 (other 85) := smallPrime (by decide) (by decide)
  refine ⟨squareFull h sq (by decide) 1 (by decide) (-1,0) (by decide) (by decide),
    squareFull f squareOther85 (by decide) 1 (by decide) (-4,-1) (by decide) (by decide),
    ?_,?_⟩
  · rw [show diff 85 true 2 = mul 85 (power 85 (3,0) 2) (-4,-1) by decide]
    exact powerFull 85 2 (3,0) (-4,-1) (by decide)
  apply upperSplit ⟨85⟩ (by simp [entries]) 1 _ (-5,-1)
  all_goals first | decide | (unfold Q; rw [latMem]; decide)

def PrimitiveFull (d k : Nat) (t : Triple) :=
  let (x,y,z) := t
  x ≠ (0,0) ∧ y ≠ (0,0) ∧ z ≠ (0,0) ∧ add x (add y z) = (0,0) ∧
  (∀ A, Prime d A → ¬(A x ∧ A y) ∧ ¬(A y ∧ A z) ∧ ¬(A x ∧ A z)) ∧
  FullAt d k x ∧ FullAt d k y ∧ FullAt d k z
theorem unitPairFull (d k : Nat) (x y z : Z)
    (hx : (N d x).natAbs = 1) (hy : (N d y).natAbs = 1)
    (hz : z ≠ (0,0)) (eq : add x (add y z) = (0,0)) (hf : FullAt d k z) :
    PrimitiveFull d k (x,y,z) := by
  refine ⟨fun h => by rw [h] at hx; simp at hx,fun h => by rw [h] at hy; simp at hy,hz,eq,?_,
    fun _ h h1 => False.elim (noUnitIn h hx h1),fun _ h h1 => False.elim (noUnitIn h hy h1),hf⟩
  exact fun _ h => ⟨fun g => noUnitIn h hx g.1,fun g => noUnitIn h hy g.1,fun g => noUnitIn h hx g.1⟩
theorem primitiveException : PrimitiveFull 60 6 exception ∧ ¬PrimitiveFull 60 7 exception := by
  exact ⟨unitPairFull 60 6 (-4,-1) (-4,1) (8,0) (by decide) (by decide) (by decide)
    (by decide) exact60.2.1,fun h => exact60.2.2 h.2.2.2.2.2.2.2⟩
end RQ
