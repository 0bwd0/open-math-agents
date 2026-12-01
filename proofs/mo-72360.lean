import OMAStatements.S_mo_72360

namespace OMA.S_mo_72360
open Matrix
open scoped ComplexOrder

private theorem unique {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℂ}
    {X Y : Matrix n m ℂ} (hx : MoorePenrose A X) (hy : MoorePenrose A Y) : X=Y := by
  obtain ⟨ax,xa,px,qx⟩ := hx
  obtain ⟨ay,ya,py,qy⟩ := hy
  have p1 : (A*X)*(A*Y)=A*Y := by rw [← Matrix.mul_assoc,ax]
  have p2 : (A*Y)*(A*X)=A*X := by rw [← Matrix.mul_assoc,ay]
  have q1 : (X*A)*(Y*A)=X*A := by rw [Matrix.mul_assoc,← Matrix.mul_assoc A Y A,ay]
  have q2 : (Y*A)*(X*A)=Y*A := by rw [Matrix.mul_assoc,← Matrix.mul_assoc A X A,ax]
  have P : A*X=A*Y := by
    have h := congrArg Matrix.conjTranspose p1
    simpa only [conjTranspose_mul,px,py,p2] using h
  have Q : X*A=Y*A := by
    have h := congrArg Matrix.conjTranspose q1
    simpa only [conjTranspose_mul,qx,qy,q2] using h.symm
  calc
    X = X*(A*X) := by rw [← Matrix.mul_assoc,xa]
    _ = X*(A*Y) := by rw [P]
    _ = Y := by rw [← Matrix.mul_assoc,Q,ya]

private theorem transport {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (u : k ≃ n) (a : Matrix m n ℂ) (d : Matrix n m ℂ)
    (h : MoorePenrose a d) : MoorePenrose (a.submatrix id u) (d.submatrix u id) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have ad : a.submatrix id u * d.submatrix u id = a*d := submatrix_mul_equiv a d id u id
  have da : d.submatrix u id * a.submatrix id u = (d*a).submatrix u u :=
    submatrix_mul_equiv d a u (Equiv.refl m) u
  refine ⟨?_,?_,by rw [ad,h3],by rw [da,conjTranspose_submatrix,h4]⟩
  · rw [ad]
    exact (submatrix_mul_equiv (a*d) a id (Equiv.refl m) u).trans (congrArg (fun M => M.submatrix id u) h1)
  · rw [da,submatrix_mul_equiv,h2]

private theorem permute {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] (e : k ≃ n)
    (A : Matrix m n ℂ) (D : Matrix n m ℂ) : MoorePenrose A D ↔
      MoorePenrose (A.submatrix id e) (D.submatrix e id) := by
  refine ⟨transport e A D,fun h => ?_⟩
  simpa [submatrix_submatrix] using transport e.symm _ _ h

private theorem one_scalar (M : Matrix Unit Unit ℂ) : M=M () () • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i; cases j
  simp

private theorem left_scalar {n : Type*} (t : Matrix Unit Unit ℂ) (B : Matrix Unit n ℂ) :
    t * B = t () () • B := by
  conv_lhs => rw [one_scalar t]
  simp

private theorem right_scalar {n : Type*} (B : Matrix n Unit ℂ) (t : Matrix Unit Unit ℂ) :
    B * t = t () () • B := by
  conv_lhs => rw [one_scalar t]
  simp

private theorem deletion {m n : Type*} [Fintype m] [Fintype n]
    (a : Matrix m Unit ℂ) (B : Matrix m n ℂ) (d : Matrix Unit m ℂ) (G : Matrix n m ℂ)
    (h : MoorePenrose (fromCols a B) (fromRows d G)) :
    (1-(d*a) () ()=0 → (d*dᴴ) () () ≠ 0) ∧
    (1-(d*a) () ()≠0 ↔ ∃ u : Matrix n Unit ℂ, B*u=a) ∧ ∀ Z, MoorePenrose B Z ↔ Z=update a d G := by
  classical
  let P := a*d+B*G
  let V := G*a
  let R := (d*a) () ()
  let L := 1-R
  let S := G*B
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [fromCols_mul_fromRows,mul_fromCols] at h1
  rw [Matrix.mul_assoc,fromCols_mul_fromRows,fromRows_mul] at h2
  rw [fromCols_mul_fromRows] at h3
  rw [fromRows_mul_fromCols] at h4
  have Pa : P*a=a := by ext i j; exact congrFun (congrFun h1 i) (Sum.inl j)
  have PB : P*B=B := by ext i j; exact congrFun (congrFun h1 i) (Sum.inr j)
  have dP : d*P=d := by ext i j; exact congrFun (congrFun h2 (Sum.inl i)) j
  have GP : G*P=G := by ext i j; exact congrFun (congrFun h2 (Sum.inr i)) j
  have PH : Pᴴ=P := h3
  have SH : Sᴴ=S := by ext i j; exact congrFun (congrFun h4 (Sum.inr i)) (Sum.inr j)
  have VH : Vᴴ=d*B := by ext i j; exact congrFun (congrFun h4 (Sum.inl i)) (Sum.inr j)
  have RH : star R=R := congrFun (congrFun h4 (Sum.inl ())) (Sum.inl ())
  have LH : star L=L := by simp [L,RH]
  have BV : B*V=L • a := by
    have eq : R • a + B*V=a := by simpa only [P,Matrix.add_mul, Matrix.mul_assoc,right_scalar,V,R] using Pa
    unfold L
    rw [sub_smul,one_smul]
    exact eq_sub_of_add_eq' eq
  have SG : S*G=G-V*d := by
    have eq : V*d+S*G=G := by simpa only [P,Matrix.mul_add,← Matrix.mul_assoc,V,S] using GP
    exact eq_sub_of_add_eq' eq
  have Dnorm (hL : L=0) : (d*dᴴ) () () ≠ 0 := by
    intro hz
    have hmat : d*dᴴ=0 := by rw [one_scalar (d*dᴴ),hz,zero_smul]
    have hd : d=0 := Matrix.self_mul_conjTranspose_eq_zero.mp hmat
    simp [hd,L,R] at hL
  have Vzero (lz : L=0) : V=0 := by
    have bv0 : B*V=0 := by simpa [lz] using BV
    exact Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [VH,Matrix.mul_assoc,bv0,Matrix.mul_zero])
  refine ⟨Dnorm,⟨fun hn => ⟨L⁻¹ • V,?_⟩,?_⟩,?_⟩
  · rw [Matrix.mul_smul,BV,smul_smul,inv_mul_cancel₀ (show L≠0 from hn),one_smul]
  · rintro ⟨u,hu⟩ hz
    have db : d*B=0 := by rw [← VH,Vzero hz,conjTranspose_zero]
    have da : d*a=0 := by rw [← hu,← Matrix.mul_assoc,db,Matrix.zero_mul]
    simp [da] at hz
  suffices hz : MoorePenrose B (update a d G) by
    exact fun Z => ⟨fun hh => unique hh hz,fun e => e ▸ hz⟩
  by_cases lz : L=0
  · have vz : V=0 := Vzero lz
    have db : d*B=0 := by rw [← VH,vz,conjTranspose_zero]
    have sg : S*G=G := by simpa [vz] using SG
    have bgb : B*S=B := by
      have eq : a*(d*B)+B*S=B := by simpa only [P,Matrix.add_mul,Matrix.mul_assoc,S] using PB
      simpa [db] using eq
    let H := (d*dᴴ) () ()
    have H0 : H ≠ 0 := Dnorm lz
    have HH : star H=H := by
      have hh : (d*dᴴ)ᴴ=d*dᴴ := by simp
      exact congrFun (congrFun hh ()) ()
    let Z := G-H⁻¹ • ((G*dᴴ)*d)
    have ZB : Z*B=S := by simp only [Z,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,db,Matrix.mul_zero,smul_zero,sub_zero,S]
    have SZ : S*Z=Z := by simp only [Z,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,sg]
    have pd : P*dᴴ=dᴴ := by
      have e := congrArg Matrix.conjTranspose dP
      simpa only [conjTranspose_mul,PH] using e
    have bgg : B*(G*dᴴ)=dᴴ-H • a := by
      have e : H • a+B*(G*dᴴ)=dᴴ := by
        simpa only [P,Matrix.add_mul,Matrix.mul_assoc,right_scalar,H] using pd
      exact eq_sub_of_add_eq' e
    have BZ : B*Z=P-H⁻¹ • (dᴴ*d) := by
      unfold Z P
      rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc B, bgg,Matrix.sub_mul,Matrix.smul_mul,smul_sub,smul_smul,inv_mul_cancel₀ H0,one_smul]
      abel
    have BZH : (B*Z)ᴴ=B*Z := by rw [BZ]; simp [PH,HH]
    have sol : MoorePenrose B Z := ⟨by rw [Matrix.mul_assoc,ZB,bgb],by rw [ZB,SZ],BZH,by rw [ZB,SH]⟩
    simpa only [update,show 1-(d*a) () ()=0 from lz,if_true,Z,H] using sol
  · let Z := G+L⁻¹ • (V*d)
    have BZ : B*Z=P := by
      unfold Z P
      rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,BV,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ lz,one_smul,add_comm]
    have ZP : Z*P=Z := by simp only [Z,Matrix.add_mul,GP,Matrix.smul_mul,Matrix.mul_assoc,dP]
    have ZB : Z*B=S+L⁻¹ • (V*Vᴴ) := by
      simp only [Z,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,VH,S]
    have ZBH : (Z*B)ᴴ=Z*B := by rw [ZB]; simp [SH,LH]
    have sol : MoorePenrose B Z := ⟨by rw [BZ,PB],by rw [Matrix.mul_assoc,BZ,ZP],by rw [BZ,PH],ZBH⟩
    simpa only [update,show ¬(1-(d*a) () ()=0) from lz,if_false,Z,L,R,V] using sol

private theorem repeated {m : Type*} [Fintype m] {k n : ℕ} (s : Deletions k n)
    (A : Matrix m (Fin n) ℂ) (D : Matrix (Fin n) m ℂ) (h : MoorePenrose A D) :
    MoorePenrose (A.submatrix id s.kept) (s.run A D) := by
  classical
  induction s with
  | done => simpa [Deletions.kept,Deletions.run] using h
  | @drop j i rest ih =>
    let u : Unit ⊕ Fin j → Fin (j+1) := Sum.elim (fun _ => i) i.succAbove
    have bij : Function.Bijective u := by
      constructor
      · rintro (x|x) (y|y) eq
        · simp
        · exact False.elim ((i.succAbove_ne y) eq.symm)
        · exact False.elim ((i.succAbove_ne x) eq)
        · exact congrArg Sum.inr (Fin.succAbove_right_injective eq)
      · intro x
        by_cases eq : x=i
        · exact ⟨Sum.inl (),eq.symm⟩
        · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq eq
          exact ⟨Sum.inr j,hj⟩
    let e := Equiv.ofBijective u bij
    let a : Matrix m Unit ℂ := fun x _ => A x i
    let B := A.submatrix id i.succAbove
    let d : Matrix Unit m ℂ := fun _ x => D i x
    let G := D.submatrix i.succAbove id
    have he := (permute e A D).mp h
    have ac : A.submatrix id e=fromCols a B := by ext x (y|y) <;> rfl
    have dr : D.submatrix e id=fromRows d G := by ext (y|y) x <;> rfl
    rw [ac,dr] at he
    have step := ((deletion a B d G he).2.2 (update a d G)).mpr rfl
    exact ih B (update a d G) step

private theorem realize {k n : ℕ} (f : Fin k ↪o Fin n) : ∃ s : Deletions k n, s.kept=f := by
  classical
  have fixed {j : ℕ} (g : Fin j ↪o Fin j) : (Deletions.done : Deletions j j).kept = g := by
    apply DFunLike.ext
    intro x
    exact (congrFun g.strictMono.eq_id x).symm
  induction n with
  | zero =>
    have h : k=0 := by simpa using Fintype.card_le_of_injective f f.injective
    subst k
    exact ⟨.done,fixed f⟩
  | succ n ih =>
    by_cases same : k=n+1
    · subst k; exact ⟨.done,fixed f⟩
    · have miss : ∃ i, ∀ j, f j ≠ i := by
        by_contra! full
        exact same (by simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective,full⟩))
      obtain ⟨i,hi⟩ := miss
      choose g hg using (fun j => Fin.exists_succAbove_eq (hi j))
      have mg : StrictMono g := by
        intro a b h
        apply (Fin.strictMono_succAbove i).lt_iff_lt.mp
        simpa [hg] using f.strictMono h
      let e := OrderEmbedding.ofStrictMono g mg
      obtain ⟨s,hs⟩ := ih e
      refine ⟨.drop i s,?_⟩
      apply DFunLike.ext
      intro x
      change i.succAbove (s.kept x) = f x
      rw [hs]
      exact hg x

end OMA.S_mo_72360

open OMA.S_mo_72360 in
theorem OMA.solution : type_of% @OMA.S_mo_72360.main := ⟨deletion,permute,repeated,realize⟩
