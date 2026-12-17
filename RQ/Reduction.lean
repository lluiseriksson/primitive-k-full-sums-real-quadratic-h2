import RQ.Ideal
namespace RQ
set_option maxHeartbeats 6000000
abbrev T (d : Nat) : Int := (d%2 : Nat)
abbrev F (d : Nat) : Int := (d/4 : Nat)
def p0 (d : Nat) : Int := if d = 85 then 3 else 2
def b0 (d : Nat) : Int := if d = 60 then 1 else 0
def Q (d : Nat) := lat (p0 d) (b0 d)
def delta (d : Nat) : Z := if d = 65 then (4,1) else if d = 85 then (3,1) else (2,0)

theorem latOne (b : Int) : lat 1 b = whole := by
  funext x
  exact propext ⟨fun _ => trivial,fun _ => ⟨x.1-b*x.2,x.2,by simp⟩⟩
theorem latNeg (a b : Int) : lat (-a) b = lat a b := by
  funext x
  apply propext
  constructor <;> rintro ⟨i,j,rfl⟩ <;> exact ⟨-i,j,by simp [Int.neg_mul,Int.mul_neg]⟩
theorem latShift (a b u : Int) : lat a (b+a*u) = lat a b := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i+u*j,j,by simp [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.add_left_comm,Int.add_comm]⟩
  · rintro ⟨i,j,rfl⟩
    refine ⟨i-u*j,j,?_⟩
    simp [Int.mul_sub,Int.add_mul,Int.mul_assoc]
    omega
theorem latMod (a b : Int) : lat a (b%a) = lat a b := by
  rw [Int.emod_def,Int.sub_eq_add_neg,← Int.mul_neg,latShift]
theorem latDvd {d : Nat} {a b : Int} (h : Closed d (lat a b)) : a ∣ N d (b,1) := by
  have hb : lat a b (b,1) := ⟨0,1,by simp⟩
  have z := h.times hb (conj d (b,1))
  rw [barMul] at z
  obtain ⟨i,j,e⟩ := z
  simp at e
  exact ⟨i,by rw [e.1,← e.2]; simp⟩
theorem latClosed {d : Nat} {a b : Int} (h : a ∣ N d (b,1)) : Closed d (lat a b) := by
  obtain ⟨k,hk⟩ := h
  constructor
  · rintro _ _ ⟨i,j,rfl⟩ ⟨u,v,rfl⟩ r s
    refine ⟨r*i+s*u,r*j+s*v,?_⟩
    apply Prod.ext <;> simp only [lin] <;> try expandInt
  · rintro _ ⟨i,j,rfl⟩ ⟨u,v⟩
    refine ⟨u*i-v*b*i-v*j*k,u*j+v*(a*i+b*j)+T d*v*j,?_⟩
    apply Prod.ext
    · change u*(a*i+b*j)+F d*v*j = _
      change _ = a*(u*i-v*b*i-v*j*k)+b*(u*j+v*(a*i+b*j)+T d*v*j)
      rw [Int.mul_sub,Int.mul_left_comm a (v*j) k,← hk]
      dsimp only [N,binaryNorm,T,F]
      expandInt
    · rfl

theorem flipLat {d : Nat} {a b m : Int} (ha : a ≠ 0) (hm : m ≠ 0)
    (h : N d (b,1) = a*m) : wide d (lat a b) (lat m (-b-T d)) := by
  refine ⟨(m,0),(b,1),by simp [hm],by rw [h]; exact Int.mul_ne_zero ha hm,?_⟩
  have eq (i j : Int) :
      mul d (m,0) (a*i+b*j,j) = mul d (b,1) (m*j+(-b-T d)*(-i),-i) := by
    apply Prod.ext
    · change m*(a*i+b*j)+F d*0*j = b*(m*j+(-b-T d)*(-i))+F d*1*(-i)
      rw [Int.mul_zero,Int.zero_mul]
      have := congrArg (fun z => z*i) h
      dsimp only [N,binaryNorm,T,F] at *
      expandInt
    · dsimp only [mul,T]
      simp only [Int.one_mul,Int.zero_mul,Int.mul_zero]
      expandInt
  funext x
  apply propext
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨_,⟨j,-i,rfl⟩,eq i j⟩
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨_,⟨-j,i,rfl⟩,by simpa using (eq (-j) i).symm⟩

theorem traceDisc (e : Entry) (he : e ∈ entries) (x : Z) :
    4*N e.D x = tr e.D x * tr e.D x - (e.D:Int)*x.2*x.2 := by
  have c : (e.D:Int) = 2*2*F e.D + T e.D*T e.D := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [c,show (4:Int)=2*2 by decide]
  dsimp only [F,T,N,binaryNorm,tr]
  expandInt
theorem sqMono {x a : Int} (h : -a ≤ x) (g : x ≤ a) : x*x ≤ a*a := by
  have z := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ a+x by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm x a] at z
  omega
theorem sqPos (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
theorem noSquare (e : Entry) (he : e ∈ entries) (x : Int) : x*x ≠ (e.D:Int) := by
  have v : entries.all (fun r => decide (r.D < 121) &&
      (List.range 11).all (fun n => decide (n*n ≠ r.D))) = true := by decide
  have t := List.all_eq_true.mp v e he
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at t
  intro eq
  have h : x.natAbs*x.natAbs = e.D := by
    rw [← Int.natAbs_mul,eq,Int.natAbs_natCast]
  by_cases p : x.natAbs < 11
  · exact t.2 _ p h
  have := Nat.mul_le_mul (Nat.le_of_not_gt p) (Nat.le_of_not_gt p)
  omega

theorem minkowski (e : Entry) (he : e ∈ entries) {I : Lattice} (h : Ideal e.D I) :
    ∃ a b : Int, 0 < a ∧ 4*(a*a) ≤ (e.D:Int) ∧ 0 ≤ b ∧ b < a ∧
      a ∣ N e.D (b,1) ∧ wide e.D I (lat a b) := by
  obtain ⟨a,b,ha,hb,hw⟩ := hnf h
  obtain ⟨u,hu,⟨v,hv,heq⟩,least⟩ := minimum
    (fun n => ∃ j, n ∣ N e.D (j,1) ∧ wide e.D I (lat n j)) ⟨a,ha,b,hb,hw⟩
  have shift {z : Int} (hz : lat u z = lat u v) : u ∣ N e.D (z,1) :=
    latDvd (by rw [hz]; exact latClosed hv)
  have hg := Int.emod_nonneg v (by omega : u ≠ 0)
  have hl := Int.emod_lt_of_pos v hu
  refine ⟨u,v%u,hu,?_,hg,hl,shift (latMod ..),by rwa [latMod]⟩
  let z := if 2*(v%u)+T e.D ≤ u then v%u else v%u-u
  have hz : lat u z = lat u v := by
    unfold z
    split
    · exact latMod ..
    rw [show v%u-u = v%u+u*(-1) by simp [Int.sub_eq_add_neg],latShift,latMod]
  have lt : -u ≤ tr e.D (z,1) ∧ tr e.D (z,1) ≤ u := by
    simp [tr,z,T]
    split <;> omega
  obtain ⟨m,hm⟩ := shift hz
  have g := traceDisc e he (z,1)
  simp only [Int.mul_one,hm] at g
  have hm0 : m ≠ 0 := by
    intro w
    rw [w,Int.mul_zero] at g
    exact noSquare e he (tr e.D (z,1)) (by omega)
  have w := flipLat (by omega) hm0 hm
  rw [hz] at w
  have wm := wTrans heq w
  have l : u ≤ (m.natAbs:Int) := by
    apply least _ (by omega)
    refine ⟨-z-T e.D,?_,?_⟩
    · have hcon : N e.D (-z-T e.D,1) = N e.D (z,1) := by
        dsimp only [N,binaryNorm,T]
        expandInt
      rw [hcon,hm]
      rcases Int.natAbs_eq m with r|r
      · exact ⟨u,by rw [r,Int.mul_comm] <;> simp⟩
      · exact ⟨-u,by rw [r,Int.mul_neg,Int.mul_comm,Int.mul_neg] <;> simp⟩
    · rcases Int.natAbs_eq m with r|r
      · rwa [← r]
      · rw [r,latNeg] at wm
        exact wm
  have s := sqMono lt.1 lt.2
  have p := sqPos (tr e.D (z,1))
  have g0 := Int.mul_pos hu hu
  by_cases mpos : 0 ≤ m
  · have := Int.mul_le_mul_of_nonneg_left (show u ≤ m by omega) (Int.le_of_lt hu)
    omega
  have := Int.mul_le_mul_of_nonneg_left (show u ≤ -m by omega) (Int.le_of_lt hu)
  rw [Int.mul_neg] at this
  omega

def route (d : Nat) (a b : Int) :=
  decide (a = 1 ∨ (a = p0 d ∧ b = b0 d)) ||
  (List.range 15).any fun i =>
    let z := (i:Int)-7
    let m := N d (z,1)/a
    decide (z%a = b ∧ N d (z,1) = a*m ∧
      (m = 1 ∨ m = -1 ∨ ((m = p0 d ∨ m = -p0 d) ∧ (-z-T d)%p0 d = b0 d)))

theorem routes : entries.all (fun e => decide (e.D < 144 ∧ 0 < p0 e.D) &&
    (List.range 6).all fun a => (List.range a).all fun b =>
      decide (4*(a*a) ≤ e.D ∧ (a:Int) ∣ N e.D (b,1)) == false || route e.D a b) = true :=
  by decide +kernel

def rep (d : Nat) (b : Bool) := if b then Q d else whole
theorem twoClasses (e : Entry) (he : e ∈ entries) {I : Lattice} (h : Ideal e.D I) :
    ∃ b, wide e.D I (rep e.D b) := by
  obtain ⟨a,b,ha,hk,hb,hl,hd,hw⟩ := minkowski e he h
  have t := List.all_eq_true.mp routes e he
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at t
  have ha6 : a.toNat < 6 := by
    by_cases w : a < 6
    · omega
    have := sqMono (x:=6) (a:=a) (by omega) (by omega)
    omega
  have r := t.2 a.toNat ha6 b.toNat (by omega)
  have hk' : 4*(a.toNat*a.toNat) ≤ e.D := by
    have ee : ((a.toNat*a.toNat : Nat):Int) = a*a := by simp [Int.toNat_of_nonneg (by omega : 0 ≤ a)]
    omega
  simp [hk',Int.toNat_of_nonneg (by omega : 0 ≤ a),Int.toNat_of_nonneg hb,hd] at r
  unfold route at r
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at r
  rcases r with (r|⟨r,s⟩)|⟨i,_,r⟩
  · rw [r,latOne] at hw
    exact ⟨false,hw⟩
  · rw [r,s] at hw
    exact ⟨true,hw⟩
  let z := (i:Int)-7
  let m := N e.D (z,1)/a
  change z%a = b ∧ N e.D (z,1) = a*m ∧ (m = 1 ∨ m = -1 ∨
    ((m = p0 e.D ∨ m = -p0 e.D) ∧ (-z-T e.D)%p0 e.D = b0 e.D)) at r
  obtain ⟨h1,h2,h3⟩ := r
  rw [← h1,latMod] at hw
  have hm : m ≠ 0 := by omega
  have v := wTrans hw (flipLat (by omega) hm h2)
  rcases h3 with y|y|⟨y|y,q0⟩
  · rw [y,latOne] at v
    exact ⟨false,v⟩
  · rw [y,latNeg,latOne] at v
    exact ⟨false,v⟩
  · rw [y,← latMod,q0] at v
    exact ⟨true,v⟩
  · rw [y,latNeg,← latMod,q0] at v
    exact ⟨true,v⟩
end RQ
