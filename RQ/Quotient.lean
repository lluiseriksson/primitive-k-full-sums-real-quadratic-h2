import RQ.Product
namespace RQ

abbrev Id (d : Nat) := {I : Lattice // Ideal d I}
def rel (d : Nat) (I J : Id d) := wide d I.val J.val
abbrev Cl (d : Nat) := Quot (rel d)
def cl {d : Nat} (I : Id d) : Cl d := Quot.mk (rel d) I

def idealMul {d : Nat} (I J : Id d) : Id d := by
  refine ⟨prod d I.val J.val, prodClosed .., ?_⟩
  obtain ⟨m,hm,hI⟩ := I.property.2
  obtain ⟨n,hn,hJ⟩ := J.property.2
  exact ⟨m*n,Int.mul_pos hm hn,by simpa [mul] using (pair (d:=d) hI hJ)⟩

def clMul {d : Nat} : Cl d → Cl d → Cl d :=
  Quot.lift (fun I => Quot.lift (fun J => cl (idealMul I J))
    (fun J K h => Quot.sound (show wide d (prod d I.val J.val) (prod d I.val K.val) by
      rw [prodComm,prodComm d I.val K.val]
      exact wProd h _)))
    (fun I K h => funext (fun z => Quot.inductionOn z fun J =>
      Quot.sound (show wide d (prod d I.val J.val) (prod d K.val J.val) from wProd h _)))

noncomputable def classBit (e : Entry) (he : e ∈ entries) : Cl e.D → Bool :=
  Quot.lift (fun I => Classical.choose (twoClasses e he I.property)) (by
    intro I J w
    exact uniqueBit e he (wTrans (wSymm (Classical.choose_spec (twoClasses e he I.property)))
      (wTrans w (Classical.choose_spec (twoClasses e he J.property)))))

theorem classBitMul (e : Entry) (he : e ∈ entries) (a b : Cl e.D) :
    classBit e he (clMul a b) = (classBit e he a ^^ classBit e he b) := by
  refine Quot.inductionOn a fun I => Quot.inductionOn b fun J => ?_
  exact uniqueBit e he (wTrans (wSymm (Classical.choose_spec
    (twoClasses e he (idealMul I J).property))) (productBit e he
    (Classical.choose_spec (twoClasses e he I.property))
    (Classical.choose_spec (twoClasses e he J.property))))

end RQ
