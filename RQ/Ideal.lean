import RQ.Units
namespace RQ
set_option maxHeartbeats 3000000

abbrev Lattice := Z → Prop
def lin (i j : Int) (x y : Z) : Z := (i*x.1+j*y.1,i*x.2+j*y.2)
def whole : Lattice := fun _ => True
def lat (a b : Int) : Lattice := fun x => ∃ i j : Int, x = (a*i+b*j,j)
def sc (d : Nat) (u : Z) (I : Lattice) : Lattice := fun x => ∃ y, I y ∧ x = mul d u y
structure Closed (d : Nat) (I : Lattice) : Prop where
  comb : ∀ {x y}, I x → I y → ∀ i j, I (lin i j x y)
  times : ∀ {x}, I x → ∀ z, I (mul d z x)
def Ideal (d : Nat) (I : Lattice) := Closed d I ∧ ∃ a : Int, 0 < a ∧ I (a,0)
def wide (d : Nat) (I J : Lattice) :=
  ∃ x y, N d x ≠ 0 ∧ N d y ≠ 0 ∧ sc d x I = sc d y J
def strict (d : Nat) (I J : Lattice) :=
  ∃ x y, 0 < N d x * N d y ∧ sc d x I = sc d y J
def prin (d : Nat) (x : Z) := sc d x whole
def prod (d : Nat) (I J : Lattice) : Lattice :=
  fun z => ∀ K, Closed d K → (∀ x y, I x → J y → K (mul d x y)) → K z

variable {d : Nat} {I J K : Lattice}
theorem comm (d : Nat) (x y : Z) : mul d x y = mul d y x := by
  simp [mul,Int.mul_left_comm,Int.mul_comm,Int.add_comm]
theorem assoc (d : Nat) (x y z : Z) : mul d (mul d x y) z = mul d x (mul d y z) := by
  apply Prod.ext <;> dsimp only [mul] <;> expandInt
theorem interchange (d : Nat) (x y z : Z) : mul d x (mul d y z) = mul d y (mul d x z) := by
  rw [← assoc,comm d x y,assoc]
@[simp] theorem oneMul (d : Nat) (x : Z) : mul d (1,0) x = x := by simp [mul]
@[simp] theorem mulOne (d : Nat) (x : Z) : mul d x (1,0) = x := by rw [comm,oneMul]
@[simp] theorem normRat (d : Nat) (a : Int) : N d (a,0) = a*a := by simp [N,binaryNorm]
theorem barMul (d : Nat) (x : Z) : mul d (conj d x) x = (N d x,0) := by
  apply Prod.ext <;> dsimp only [mul,conj,N,binaryNorm] <;> expandInt
theorem cancel {x y z : Z} (h : N d x ≠ 0) (e : mul d x y = mul d x z) : y = z := by
  have t := congrArg (mul d (conj d x)) e
  rw [← assoc, ← assoc, barMul] at t
  simp [mul] at t
  exact Prod.ext (Int.eq_of_mul_eq_mul_left h t.1) (Int.eq_of_mul_eq_mul_left h t.2)
theorem linMul (d : Nat) (u x y : Z) (i j : Int) :
    mul d u (lin i j x y) = lin i j (mul d u x) (mul d u y) := by
  apply Prod.ext <;> dsimp only [mul,lin] <;> expandInt
@[simp] theorem scOne (d : Nat) (I : Lattice) : sc d (1,0) I = I := by
  funext x
  simp [sc]
theorem scSc (d : Nat) (x y : Z) (I : Lattice) :
    sc d x (sc d y I) = sc d (mul d x y) I := by
  funext z
  apply propext
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,(assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,assoc ..⟩
theorem scSwap (d : Nat) (x y : Z) (I : Lattice) :
    sc d x (sc d y I) = sc d y (sc d x I) := by rw [scSc,scSc,comm]
theorem scCancel {x : Z} (h : N d x ≠ 0) (e : sc d x I = sc d x J) : I = J := by
  have step {A B : Lattice} (f : sc d x A = sc d x B) (a : Z) (ha : A a) : B a := by
    have v : sc d x B (mul d x a) := f ▸ (show sc d x A _ from ⟨a,ha,rfl⟩)
    obtain ⟨b,hb,hx⟩ := v
    exact (cancel h hx).symm ▸ hb
  exact funext fun a => propext ⟨step e a,step e.symm a⟩
theorem nw {x y : Z} (h : N d x ≠ 0) (k : N d y ≠ 0) : N d (mul d x y) ≠ 0 := by
  rw [normStep]
  exact Int.mul_ne_zero h k
theorem wRefl (d : Nat) (I : Lattice) : wide d I I :=
  ⟨(1,0),(1,0),by simp,by simp,rfl⟩
theorem wSymm (h : wide d I J) : wide d J I := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  exact ⟨y,x,hy,hx,e.symm⟩
theorem wTrans (h : wide d I J) (g : wide d J K) : wide d I K := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  obtain ⟨u,v,hu,hv,f⟩ := g
  exact ⟨_,_,nw hu hx,nw hy hv,by rw [← scSc,e,scSwap,f,scSc]⟩
theorem wSc {x : Z} (I : Lattice) (h : N d x ≠ 0) : wide d (sc d x I) I :=
  ⟨(1,0),x,by simp,h,scOne ..⟩

theorem minimum (P : Int → Prop) (e : ∃ a, 0 < a ∧ P a) :
    ∃ a, 0 < a ∧ P a ∧ ∀ b, 0 < b → P b → a ≤ b := by
  obtain ⟨a,ha,hp⟩ := e
  generalize he : a.natAbs = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases w : ∃ b, 0 < b ∧ P b ∧ b < a
    · obtain ⟨b,hb,hq,hba⟩ := w
      exact ih b.natAbs (by omega) b hb hq rfl
    exact ⟨a,ha,hp,fun b hb hq => by
      by_cases v : a ≤ b
      · exact v
      exact False.elim (w ⟨b,hb,hq,by omega⟩)⟩

theorem hnf (h : Ideal d I) :
    ∃ a b : Int, 0 < a ∧ a ∣ N d (b,1) ∧ wide d I (lat a b) := by
  obtain ⟨C,E⟩ := h
  obtain ⟨m,hm,hmI,lm⟩ := minimum (fun a => I (a,0)) E
  obtain ⟨s,hs,⟨r,hr⟩,ls⟩ := minimum (fun s => ∃ r, I (r,s))
    ⟨m,hm,0,by simpa [mul] using C.times hmI (0,1)⟩
  have second {x y : Int} (hxy : I (x,y)) : s ∣ y := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    have h0 := Int.emod_nonneg y (show s ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos y hs
    by_cases e : y%s = 0
    · exact e
    have w := C.comb hxy hr 1 (-(y/s))
    have z := ls (y%s) (by omega) ⟨_,by
      rw [Int.emod_def,Int.mul_comm s,Int.sub_eq_add_neg,← Int.neg_mul]
      simpa [lin] using w⟩
    omega
  have first {x : Int} (hx : I (x,0)) : m ∣ x := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    have h0 := Int.emod_nonneg x (show m ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos x hm
    by_cases e : x%m = 0
    · exact e
    have z := lm (x%m) (by omega) (by
      rw [Int.emod_def,Int.mul_comm m,Int.sub_eq_add_neg,← Int.neg_mul]
      simpa [lin] using C.comb hx hmI 1 (-(x/m)))
    omega
  have sm : s ∣ m := second (by simpa [mul] using C.times hmI (0,1) : I (0,m))
  have sr : s ∣ r := by
    have z := C.times hr (0,1)
    simp [mul] at z
    simpa using Int.dvd_sub (second z) (show s ∣ (d:Int)%2*s from Int.dvd_mul_left _ s)
  obtain ⟨a,ea⟩ := sm
  obtain ⟨b,eb⟩ := sr
  subst m r
  have ha := Int.lt_of_mul_lt_mul_left (show s*0 < s*a by simpa using hm) (by omega)
  have he : I = sc d (s,0) (lat a b) := by
    funext x
    obtain ⟨x,y⟩ := x
    apply propext
    constructor
    · intro hw
      obtain ⟨j,rfl⟩ := second hw
      have hh : I (x-j*(s*b),0) := by
        simpa [lin,Int.sub_eq_add_neg,Int.add_right_neg,Int.neg_mul,Int.mul_comm j s] using C.comb hw hr 1 (-j)
      obtain ⟨i,hi⟩ := first hh
      refine ⟨_,⟨i,j,rfl⟩,?_⟩
      simp [mul,Int.mul_add,← Int.mul_assoc,Int.mul_comm j] at *
      omega
    · rintro ⟨_,⟨i,j,rfl⟩,e⟩
      rw [e]
      have hlin : mul d (s,0) (a*i+b*j,j) = lin i j (s*a,0) (s*b,s) := by
        apply Prod.ext <;> dsimp only [mul,lin] <;> expandInt
      rw [hlin]
      exact C.comb hmI hr i j
  have hn := C.times hr (conj d (b,1))
  have z : (s*b,s) = mul d (s,0) (b,1) := by simp [mul]
  rw [z,interchange,barMul] at hn
  simp [mul] at hn
  obtain ⟨k,hk⟩ := first hn
  exact ⟨a,b,ha,⟨k,Int.eq_of_mul_eq_mul_left (by omega : s ≠ 0) (by rw [hk,Int.mul_assoc])⟩,
    he.symm ▸ wSc _ (by simp [show s ≠ 0 by omega] : N d (s,0) ≠ 0)⟩
end RQ
