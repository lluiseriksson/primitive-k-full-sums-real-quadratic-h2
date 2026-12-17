import RQ.Quotient
import RQ.Full
import RQ.Pivot

namespace RQ
variable {d : Nat} {I J : Lattice}

theorem scaledIdeal (h : Ideal d I) {u : Z} (hu : N d u ≠ 0) : Ideal d (sc d u I) := by
  obtain ⟨C,m,hm,hI⟩ := h
  refine ⟨scClosed C u, N d u*N d u*m,Int.mul_pos (posSquare hu) hm,?_⟩
  refine ⟨mul d (conj d u) (mul d (N d u,0) (m,0)),?_,?_⟩
  · exact C.times (C.times hI _) _
  · rw [← assoc,comm _ u,barMul]
    simp [mul,Int.mul_assoc]
theorem representatives (e : Entry) (he : e ∈ entries) (a : Bool) : Ideal e.D (rep e.D a) := by
  cases a
  · exact ⟨wholeClosed _,1,by decide,trivial⟩
  · exact qIdeal e he
theorem narrowRepresentatives (a b : Bool) : Ideal 60 (four a b) :=
  scaledIdeal (representatives ⟨60⟩ (by simp [entries]) a) (twistNZ b)

def adjust (d : Nat) (I : Lattice) (a : Bool) := if a then prod d I (Q d) else I
theorem adjustedPrincipal (e : Entry) (he : e ∈ entries) (a : Bool) (h : Ideal e.D I) :
    (∃ x, N e.D x ≠ 0 ∧ adjust e.D I a = prin e.D x) ↔ wide e.D I (rep e.D a) := by
  rw [← widePrincipal]
  cases a
  · exact Iff.rfl
  change wide e.D (prod e.D I (Q e.D)) whole ↔ wide e.D I (Q e.D)
  obtain ⟨b,hb⟩ := twoClasses e he h
  have t := productBit e he hb (wRefl _ (rep e.D true))
  cases b
  · exact ⟨fun g => False.elim (qNonprincipal e he (wTrans (wSymm t) g)),
      fun g => False.elim (qNonprincipal e he (wTrans (wSymm g) hb))⟩
  · exact ⟨fun _ => hb,fun _ => t⟩

theorem unitPreserves {u : Z} (h : Closed d I) (hu : (N d u).natAbs = 1) :
    sc d u I = I := by
  apply unitAction h
  have v := (inverseUnit hu).1
  rw [comm] at v
  unfold reciprocalUnit at v
  split at v
  · exact Or.inl v
  · exact Or.inr v

theorem normalizedNode (e : Entry) (he : e ∈ entries) (a : Bool) (h : Ideal e.D I)
    {x u : Z} (hx : N e.D x ≠ 0) (hu : (N e.D u).natAbs = 1)
    (w : adjust e.D I a = prin e.D x) :
    wide e.D I (rep e.D a) ∧ adjust e.D I a = prin e.D (mul e.D u x) := by
  refine ⟨(adjustedPrincipal e he a h).mp ⟨x,hx,w⟩,?_⟩
  rw [w,prin,prin,← scSc,unitPreserves (scClosed (wholeClosed _) _) hu]

theorem fullLower {j k : Nat} {x : Z} (le : j ≤ k) (h : FullAt d k x) : FullAt d j x := by
  induction le with
  | refl => exact h
  | @step k _ ih =>
    apply ih
    intro P0 hp hx
    exact h P0 hp hx _ (ipowClosed d P0 k) (fun u v hu _ => by
      rw [comm]; exact (ipowClosed d P0 k).times hu v)

theorem primitiveLower {j k : Nat} {t : Triple} (le : j ≤ k)
    (h : PrimitiveFull d k t) : PrimitiveFull d j t := by
  obtain ⟨a,b,c,g,m,x,y,z⟩ := h
  exact ⟨a,b,c,g,m,fullLower le x,fullLower le y,fullLower le z⟩

def sameClass (d : Nat) (t r : Triple) : Prop :=
  ∃ u, (N d u).natAbs = 1 ∧
    [t.1,t.2.1,t.2.2].Perm ([r.1,r.2.1,r.2.2].map (mul d u))

theorem classified (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (h : PrimitiveFull x.D k t)
    (spectral : 1000*num x k < bits*ltwo*den k → inside x.D t)
    (search : ∀ w, inside x.D w → PrimitiveFull x.D 5 w →
      x.D = 60 ∧ sameClass x.D w exception ∧ ¬PrimitiveFull x.D 7 w) :
    x.D = 60 ∧ sameClass x.D t exception ∧ k = 6 := by
  obtain ⟨hd,ht,ho⟩ := search t (spectral (coverage x hx k hk)) (primitiveLower (by omega) h)
  have v : ¬7 ≤ k := fun le => ho (primitiveLower le h)
  exact ⟨hd,ht,by omega⟩

def unitExample (d : Nat) (s : Bool) (j : Nat) : Triple :=
  ((-1,0),neg (word d s false j),diff d s j)
theorem smallExamples :
    PrimitiveFull 40 2 (unitExample 40 false 0) ∧
    PrimitiveFull 60 2 (unitExample 60 false 0) ∧
    PrimitiveFull 104 2 (unitExample 104 false 0) ∧
    PrimitiveFull 60 3 (unitExample 60 false 2) ∧
    PrimitiveFull 65 3 (unitExample 65 true 2) ∧
    PrimitiveFull 85 2 (unitExample 85 true 1) ∧
    PrimitiveFull 85 2 (unitExample 85 false 1) ∧
    PrimitiveFull 85 2 (unitExample 85 true 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold unitExample; apply unitPairFull <;> try decide
  · exact (exactRepeated ⟨40⟩ (by simp [entries]) (by decide)).1
  · exact (exactRepeated ⟨60⟩ (by simp [entries]) (by decide)).1
  · exact (exactRepeated ⟨104⟩ (by simp [entries]) (by decide)).1
  · exact fullLower (by decide) exact60.1.1
  · exact fullLower (by decide) exact65.1
  · exact exact85.1.1
  · exact exact85.2.1.1
  · exact exact85.2.2.1

def fromBit (e : Entry) (he : e ∈ entries) (b : Bool) : Cl e.D :=
  cl ⟨rep e.D b,representatives e he b⟩
theorem quotientIso (e : Entry) (he : e ∈ entries) :
    (∀ a, fromBit e he (classBit e he a) = a) ∧
    (∀ b, classBit e he (fromBit e he b) = b) ∧
    (∀ a b, classBit e he (clMul a b) = (classBit e he a ^^ classBit e he b)) := by
  refine ⟨?_,?_,classBitMul e he⟩
  · intro a
    refine Quot.inductionOn a fun I => ?_
    exact Quot.sound (wSymm (Classical.choose_spec (twoClasses e he I.property)))
  · intro b
    exact uniqueBit e he (wSymm (Classical.choose_spec (twoClasses e he (representatives e he b))))
end RQ
