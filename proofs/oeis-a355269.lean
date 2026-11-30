import OMAStatements.S_oeis_a355269

/-!
A refutation of the conjunction in OEIS A355269.
Authors of the source conjecture: David James Sycamore and Michael De Vlieger.
The recurrence, positivity, injectivity and coverage lemmas in Sequence355 adapt samyycX's
earlier public reduction, PR 112776. All numerical certificates below are checked
by the kernel from the arithmetic definitions.
-/

/- ReplayPrim -/
namespace A355269

structure State where
  oddRoot : Nat
  root : Nat
  normalFront : Nat
  normalBits : Nat
  thirdFront : Nat
  thirdBits : Nat
  deriving DecidableEq

def smallFactor (n : Nat) : Nat :=
  if n%2 = 0 then 2 else
  if n%3 = 0 then 3 else
  if n%5 = 0 then 5 else
  if n%7 = 0 then 7 else
  if n%11 = 0 then 11 else
  if n%13 = 0 then 13 else
  if Nat.gcd n 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d = 1 then n else (if Nat.gcd n 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad != 1 then (if Nat.gcd n 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 != 1 then (if Nat.gcd n 0x404b1388841c66fce98adf253f35b355 != 1 then (if Nat.gcd n 0xe3791ca76a32b9 != 1 then (if Nat.gcd n 0x65e88f != 1 then (if Nat.gcd n 0x143 != 1 then (if Nat.gcd n 0x11 != 1 then 17 else 19) else (if Nat.gcd n 0x17 != 1 then 23 else (if Nat.gcd n 0x1d != 1 then 29 else 31))) else (if Nat.gcd n 0xfecf != 1 then (if Nat.gcd n 0x25 != 1 then 37 else (if Nat.gcd n 0x29 != 1 then 41 else 43)) else (if Nat.gcd n 0x2f != 1 then 47 else (if Nat.gcd n 0x35 != 1 then 53 else 59)))) else (if Nat.gcd n 0x63bed507 != 1 then (if Nat.gcd n 0xff7 != 1 then (if Nat.gcd n 0x3d != 1 then 61 else 67) else (if Nat.gcd n 0x47 != 1 then 71 else (if Nat.gcd n 0x49 != 1 then 73 else 79))) else (if Nat.gcd n 0xaeefb != 1 then (if Nat.gcd n 0x53 != 1 then 83 else (if Nat.gcd n 0x59 != 1 then 89 else 97)) else (if Nat.gcd n 0x65 != 1 then 101 else (if Nat.gcd n 0x67 != 1 then 103 else 107))))) else (if Nat.gcd n 0x4f748b0ee77ed05306d1 != 1 then (if Nat.gcd n 0x689538671 != 1 then (if Nat.gcd n 0x301d != 1 then (if Nat.gcd n 0x6d != 1 then 109 else 113) else (if Nat.gcd n 0x7f != 1 then 127 else (if Nat.gcd n 0x83 != 1 then 131 else 137))) else (if Nat.gcd n 0x2fb841 != 1 then (if Nat.gcd n 0x8b != 1 then 139 else (if Nat.gcd n 0x95 != 1 then 149 else 151)) else (if Nat.gcd n 0x9d != 1 then 157 else (if Nat.gcd n 0xa3 != 1 then 163 else 167)))) else (if Nat.gcd n 0x2505159dd491 != 1 then (if Nat.gcd n 0x5586a3 != 1 then (if Nat.gcd n 0xad != 1 then 173 else (if Nat.gcd n 0xb3 != 1 then 179 else 181)) else (if Nat.gcd n 0xbf != 1 then 191 else (if Nat.gcd n 0xc1 != 1 then 193 else 197))) else (if Nat.gcd n 0x8ee05b != 1 then (if Nat.gcd n 0xc7 != 1 then 199 else (if Nat.gcd n 0xd3 != 1 then 211 else 223)) else (if Nat.gcd n 0xe3 != 1 then 227 else (if Nat.gcd n 0xe5 != 1 then 229 else 233)))))) else (if Nat.gcd n 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af != 1 then (if Nat.gcd n 0x17c4fc695247616a3f4e573 != 1 then (if Nat.gcd n 0xe384dd5e23 != 1 then (if Nat.gcd n 0xe0ff != 1 then (if Nat.gcd n 0xef != 1 then 239 else 241) else (if Nat.gcd n 0xfb != 1 then 251 else (if Nat.gcd n 0x101 != 1 then 257 else 263))) else (if Nat.gcd n 0x1341eff != 1 then (if Nat.gcd n 0x10d != 1 then 269 else (if Nat.gcd n 0x10f != 1 then 271 else 277)) else (if Nat.gcd n 0x119 != 1 then 281 else (if Nat.gcd n 0x11b != 1 then 283 else 293)))) else (if Nat.gcd n 0x2da147fe0d3 != 1 then (if Nat.gcd n 0x174f5 != 1 then (if Nat.gcd n 0x133 != 1 then 307 else 311) else (if Nat.gcd n 0x139 != 1 then 313 else (if Nat.gcd n 0x13d != 1 then 317 else 331))) else (if Nat.gcd n 0x26ebcbf != 1 then (if Nat.gcd n 0x151 != 1 then 337 else (if Nat.gcd n 0x15b != 1 then 347 else 349)) else (if Nat.gcd n 0x161 != 1 then 353 else (if Nat.gcd n 0x167 != 1 then 359 else 367))))) else (if Nat.gcd n 0x91df9acab83c34b6fdbbf061 != 1 then (if Nat.gcd n 0x79ad35eaf89 != 1 then (if Nat.gcd n 0x22837 != 1 then (if Nat.gcd n 0x175 != 1 then 373 else 379) else (if Nat.gcd n 0x17f != 1 then 383 else (if Nat.gcd n 0x185 != 1 then 389 else 397))) else (if Nat.gcd n 0x418949b != 1 then (if Nat.gcd n 0x191 != 1 then 401 else (if Nat.gcd n 0x199 != 1 then 409 else 419)) else (if Nat.gcd n 0x1a5 != 1 then 421 else (if Nat.gcd n 0x1af != 1 then 431 else 433)))) else (if Nat.gcd n 0x1e42a1927fce7f != 1 then (if Nat.gcd n 0x534666d != 1 then (if Nat.gcd n 0x1b7 != 1 then 439 else (if Nat.gcd n 0x1bb != 1 then 443 else 449)) else (if Nat.gcd n 0x1c9 != 1 then 457 else (if Nat.gcd n 0x1cd != 1 then 461 else 463))) else (if Nat.gcd n 0x67e44fb != 1 then (if Nat.gcd n 0x1d3 != 1 then 467 else (if Nat.gcd n 0x1df != 1 then 479 else 487)) else (if Nat.gcd n 0x1eb != 1 then 491 else (if Nat.gcd n 0x1f3 != 1 then 499 else 503))))))) else (if Nat.gcd n 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef != 1 then (if Nat.gcd n 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b != 1 then (if Nat.gcd n 0x11e07160deb2f40062420baf87 != 1 then (if Nat.gcd n 0x255420942871 != 1 then (if Nat.gcd n 0x40be5 != 1 then (if Nat.gcd n 0x1fd != 1 then 509 else 521) else (if Nat.gcd n 0x20b != 1 then 523 else (if Nat.gcd n 0x21d != 1 then 541 else 547))) else (if Nat.gcd n 0xaa2acff != 1 then (if Nat.gcd n 0x22d != 1 then 557 else (if Nat.gcd n 0x233 != 1 then 563 else 569)) else (if Nat.gcd n 0x23b != 1 then 571 else (if Nat.gcd n 0x241 != 1 then 577 else 587)))) else (if Nat.gcd n 0x483e9d684ad5 != 1 then (if Nat.gcd n 0x56b87 != 1 then (if Nat.gcd n 0x251 != 1 then 593 else 599) else (if Nat.gcd n 0x259 != 1 then 601 else (if Nat.gcd n 0x25f != 1 then 607 else 613))) else (if Nat.gcd n 0xe5d4485 != 1 then (if Nat.gcd n 0x269 != 1 then 617 else (if Nat.gcd n 0x26b != 1 then 619 else 631)) else (if Nat.gcd n 0x281 != 1 then 641 else (if Nat.gcd n 0x283 != 1 then 643 else 647))))) else (if Nat.gcd n 0xc8901778bf857346a67c98abb7 != 1 then (if Nat.gcd n 0x75dec461f00f != 1 then (if Nat.gcd n 0x690f7 != 1 then (if Nat.gcd n 0x28d != 1 then 653 else 659) else (if Nat.gcd n 0x295 != 1 then 661 else (if Nat.gcd n 0x2a1 != 1 then 673 else 677))) else (if Nat.gcd n 0x13b8340d != 1 then (if Nat.gcd n 0x2ab != 1 then 683 else (if Nat.gcd n 0x2b3 != 1 then 691 else 701)) else (if Nat.gcd n 0x2c5 != 1 then 709 else (if Nat.gcd n 0x2cf != 1 then 719 else 727)))) else (if Nat.gcd n 0x26a9c83b1da0183 != 1 then (if Nat.gcd n 0x17fd41e1 != 1 then (if Nat.gcd n 0x2dd != 1 then 733 else (if Nat.gcd n 0x2e3 != 1 then 739 else 743)) else (if Nat.gcd n 0x2ef != 1 then 751 else (if Nat.gcd n 0x2f5 != 1 then 757 else 761))) else (if Nat.gcd n 0x1be2655f != 1 then (if Nat.gcd n 0x301 != 1 then 769 else (if Nat.gcd n 0x305 != 1 then 773 else 787)) else (if Nat.gcd n 0x31d != 1 then 797 else (if Nat.gcd n 0x329 != 1 then 809 else 811)))))) else (if Nat.gcd n 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b != 1 then (if Nat.gcd n 0x805f914875686d3aa08ead1974f != 1 then (if Nat.gcd n 0x1617af25e97db != 1 then (if Nat.gcd n 0xa4f63 != 1 then (if Nat.gcd n 0x335 != 1 then 821 else 823) else (if Nat.gcd n 0x33b != 1 then 827 else (if Nat.gcd n 0x33d != 1 then 829 else 839))) else (if Nat.gcd n 0x256db61f != 1 then (if Nat.gcd n 0x355 != 1 then 853 else (if Nat.gcd n 0x359 != 1 then 857 else 859)) else (if Nat.gcd n 0x35f != 1 then 863 else (if Nat.gcd n 0x36d != 1 then 877 else 881)))) else (if Nat.gcd n 0x7aaea27de49124f != 1 then (if Nat.gcd n 0x2a578f87 != 1 then (if Nat.gcd n 0x373 != 1 then 883 else (if Nat.gcd n 0x377 != 1 then 887 else 907)) else (if Nat.gcd n 0x38f != 1 then 911 else (if Nat.gcd n 0x397 != 1 then 919 else 929))) else (if Nat.gcd n 0x31c4e00f != 1 then (if Nat.gcd n 0x3a9 != 1 then 937 else (if Nat.gcd n 0x3ad != 1 then 941 else 947)) else (if Nat.gcd n 0x3b9 != 1 then 953 else (if Nat.gcd n 0x3c7 != 1 then 967 else 971))))) else (if Nat.gcd n 0x370d4a30dc7c6a96bdf65cae84ef != 1 then (if Nat.gcd n 0x366c79245c90d != 1 then (if Nat.gcd n 0xea787 != 1 then (if Nat.gcd n 0x3d1 != 1 then 977 else 983) else (if Nat.gcd n 0x3df != 1 then 991 else (if Nat.gcd n 0x3e5 != 1 then 997 else 1009))) else (if Nat.gcd n 0x3ed19b5b != 1 then (if Nat.gcd n 0x3f5 != 1 then 1013 else (if Nat.gcd n 0x3fb != 1 then 1019 else 1021)) else (if Nat.gcd n 0x407 != 1 then 1031 else (if Nat.gcd n 0x409 != 1 then 1033 else 1039)))) else (if Nat.gcd n 0x140d45bb525c35eb != 1 then (if Nat.gcd n 0x45b8fd8f != 1 then (if Nat.gcd n 0x419 != 1 then 1049 else (if Nat.gcd n 0x41b != 1 then 1051 else 1061)) else (if Nat.gcd n 0x427 != 1 then 1063 else (if Nat.gcd n 0x42d != 1 then 1069 else 1087))) else (if Nat.gcd n 0x4df88247 != 1 then (if Nat.gcd n 0x443 != 1 then 1091 else (if Nat.gcd n 0x445 != 1 then 1093 else 1097)) else (if Nat.gcd n 0x44f != 1 then 1103 else (if Nat.gcd n 0x455 != 1 then 1109 else 1117))))))))

def strip : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0,0)
  | fuel+1, n, p, v =>
    if n % p = 0 then strip fuel (n/p) p (v+1) else (n,v)

def factorGcd : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then 3*acc else
    let w := strip 24 (n/p) p 1
    factorGcd fuel w.1 (acc*(2*w.2+1))

def firstAvailable (normal : Bool) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, front, bits =>
    let z := if normal then (3*front-1)/2 else 3*front
    if bits % 2 = 0 && Nat.gcd d z == 1 then z
    else firstAvailable normal d fuel (front+1) (bits/2)

def insertFront (front bits newValue : Nat) : Nat × Nat :=
  let marked := bits ||| (1 <<< (newValue-front))
  let shift := Nat.log2 (marked ^^^ (marked+1))
  (front+shift, marked >>> shift)

def step (s : State) : Option State := do
  let d := factorGcd 24 s.root 1
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
  let z ← if d%3=0 then some normal else do
    let third := firstAvailable false d 600 s.thirdFront s.thirdBits
    if third=0 then none else some (min normal third)
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A355269

/- Weights -/
namespace A355269

def factorWeight (weight : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then (weight+1)*acc else
    let w := strip 24 (n/p) p 1
    factorWeight weight fuel w.1 (acc*(weight*w.2+1))

theorem factorGcd_eq (k n acc : Nat) :
    factorGcd k n acc = factorWeight 2 k n acc := by
  induction k generalizing n acc with
  | zero => rfl
  | succ k ih => simp [factorGcd,factorWeight,ih]

end A355269

/- TreeBase -/
namespace A355269

inductive FactorTree
  | leaf (p : Nat)
  | pair (v : Nat) (left right : FactorTree)

def FactorTree.den : FactorTree → Nat
  | .leaf p | .pair p .. => p

def FactorTree.valid : FactorTree → Bool
  | .leaf p => decide (Nat.Prime p)
  | .pair v l r => (v == l.den*r.den) && l.valid && r.valid

def FactorTree.pick (t : FactorTree) (n : Nat) : Nat :=
  match t with
  | .leaf p => p
  | .pair _ l r => if Nat.gcd n l.den != 1 then l.pick n else r.pick n

theorem FactorTree.pick_spec (t : FactorTree) (n : Nat) (hv : t.valid = true)
    (h : ¬n.Coprime t.den) : (t.pick n).Prime ∧ t.pick n ∣ n := by
  induction t with
  | leaf p =>
    have hp : p.Prime := of_decide_eq_true hv
    exact ⟨hp, by by_contra hd; exact h (hp.coprime_iff_not_dvd.mpr hd).symm⟩
  | pair v l r il ir =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    change ¬n.Coprime v at h
    rw [hv.1.1,Nat.coprime_mul_iff_right] at h
    simp only [pick]
    split
    next hn => exact il hv.1.2 (by simpa [Nat.coprime_iff_gcd_eq_one] using hn)
    next hn => exact ir hv.2 (fun hc => h ⟨by simpa [Nat.coprime_iff_gcd_eq_one] using hn,hc⟩)

end A355269

/- PrimeTreeData -/
namespace A355269
def trialTree : FactorTree := (.pair 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d (.pair 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad (.pair 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 (.pair 0x404b1388841c66fce98adf253f35b355 (.pair 0xe3791ca76a32b9 (.pair 0x65e88f (.pair 0x143 (.leaf 17) (.leaf 19)) (.pair 0x50c5 (.leaf 23) (.pair 0x383 (.leaf 29) (.leaf 31)))) (.pair 0x23b6d0437 (.pair 0xfecf (.leaf 37) (.pair 0x6e3 (.leaf 41) (.leaf 43))) (.pair 0x23e19 (.leaf 47) (.pair 0xc37 (.leaf 53) (.leaf 59))))) (.pair 0x485b2c5de43e46e77d (.pair 0x63bed507 (.pair 0xff7 (.leaf 61) (.leaf 67)) (.pair 0x63f71 (.leaf 71) (.pair 0x1687 (.leaf 73) (.leaf 79)))) (.pair 0xb9b457e25b (.pair 0xaeefb (.leaf 83) (.pair 0x21b9 (.leaf 89) (.leaf 97))) (.pair 0x10fc21 (.leaf 101) (.pair 0x2b0d (.leaf 103) (.leaf 107)))))) (.pair 0x4a127bbc30ccd7c93308e020c1950bad110ef61be3d (.pair 0x4f748b0ee77ed05306d1 (.pair 0x689538671 (.pair 0x301d (.leaf 109) (.leaf 113)) (.pair 0x22c765 (.leaf 127) (.pair 0x461b (.leaf 131) (.leaf 137)))) (.pair 0xc27df857661 (.pair 0x2fb841 (.leaf 139) (.pair 0x57e3 (.leaf 149) (.leaf 151))) (.pair 0x413621 (.leaf 157) (.pair 0x6a55 (.leaf 163) (.leaf 167))))) (.pair 0xeea7f978100656605e2b3ad (.pair 0x2505159dd491 (.pair 0x5586a3 (.leaf 173) (.pair 0x7e8f (.leaf 179) (.leaf 181))) (.pair 0x6ecf3b (.leaf 191) (.pair 0x9485 (.leaf 193) (.leaf 197)))) (.pair 0x6725b4e64b5d (.pair 0x8ee05b (.leaf 199) (.pair 0xb7cd (.leaf 211) (.leaf 223))) (.pair 0xb8d0a7 (.leaf 227) (.pair 0xd06d (.leaf 229) (.leaf 233))))))) (.pair 0x5bc8ef210534f0333af65d67e30379b977d0929719bf4754265054647877b8356bd19434d66e3575554369f0c5413a6d (.pair 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af (.pair 0x17c4fc695247616a3f4e573 (.pair 0xe384dd5e23 (.pair 0xe0ff (.leaf 239) (.leaf 241)) (.pair 0x102dedd (.leaf 251) (.pair 0x10807 (.leaf 257) (.leaf 263)))) (.pair 0x1abeb5831c871 (.pair 0x1341eff (.leaf 269) (.pair 0x1253b (.leaf 271) (.leaf 277))) (.pair 0x163888f (.leaf 281) (.pair 0x143e7 (.leaf 283) (.leaf 293))))) (.pair 0x133b3c9f5f921d0507000bd5 (.pair 0x2da147fe0d3 (.pair 0x174f5 (.leaf 307) (.leaf 311)) (.pair 0x1f521a7 (.leaf 313) (.pair 0x199df (.leaf 317) (.leaf 331)))) (.pair 0x6be50caf337b7 (.pair 0x26ebcbf (.leaf 337) (.pair 0x1d90f (.leaf 347) (.leaf 349))) (.pair 0x2c5ab09 (.leaf 353) (.pair 0x202a9 (.leaf 359) (.leaf 367)))))) (.pair 0x3366efb5eeaf4a726f7f3e8d533f82c4f01179211ab55f560a3 (.pair 0x91df9acab83c34b6fdbbf061 (.pair 0x79ad35eaf89 (.pair 0x22837 (.leaf 373) (.leaf 379)) (.pair 0x386863f (.leaf 383) (.pair 0x25b41 (.leaf 389) (.leaf 397)))) (.pair 0x132e89e9376c19 (.pair 0x418949b (.leaf 401) (.pair 0x29d6b (.leaf 409) (.leaf 419))) (.pair 0x4aedb5b (.leaf 421) (.pair 0x2d8ff (.leaf 431) (.leaf 433))))) (.pair 0x5a353827d7e49aa3c7f5011bf83 (.pair 0x1e42a1927fce7f (.pair 0x534666d (.leaf 439) (.pair 0x308fb (.leaf 443) (.leaf 449))) (.pair 0x5d0651b (.leaf 457) (.pair 0x341c3 (.leaf 461) (.leaf 463)))) (.pair 0x2fb272597f54fd (.pair 0x67e44fb (.leaf 467) (.pair 0x38f39 (.leaf 479) (.leaf 487))) (.pair 0x7587c67 (.leaf 491) (.pair 0x3d475 (.leaf 499) (.leaf 503)))))))) (.pair 0x1e1b4cac263760e279761f88bfdd9093e3620e7921f6c95019ef1d0864c0937f95fbaa1c0c585c13834bae00be5b9ca3b1c9f7ff59f27528adf0eea2db2c1a9a2bfb67291385460946a0e4ca0231681ce9617ae2614ea3c72c39fcb6d0e9bc721a19bcde58ec3c89b82b2f688b81 (.pair 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef (.pair 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b (.pair 0x11e07160deb2f40062420baf87 (.pair 0x255420942871 (.pair 0x40be5 (.leaf 509) (.leaf 521)) (.pair 0x939999d (.leaf 523) (.pair 0x483f7 (.leaf 541) (.leaf 547)))) (.pair 0x7a994883349377 (.pair 0xaa2acff (.leaf 557) (.pair 0x4e35b (.leaf 563) (.leaf 569))) (.pair 0xb870189 (.leaf 571) (.pair 0x52b0b (.leaf 577) (.leaf 587))))) (.pair 0x406eaf02d7b8127a6cc98d7b5d (.pair 0x483e9d684ad5 (.pair 0x56b87 (.leaf 593) (.leaf 599)) (.pair 0xd5445c3 (.leaf 601) (.pair 0x5ad7b (.leaf 607) (.leaf 613)))) (.pair 0xe451352ebca269 (.pair 0xe5d4485 (.leaf 617) (.pair 0x5f5bd (.leaf 619) (.leaf 631))) (.pair 0xfe50d95 (.leaf 641) (.pair 0x65915 (.leaf 643) (.leaf 647)))))) (.pair 0x66d584dbfa932d0acc7c2a9235d025e0911769c9829f80eae5d552d (.pair 0xc8901778bf857346a67c98abb7 (.pair 0x75dec461f00f (.pair 0x690f7 (.leaf 653) (.leaf 659)) (.pair 0x11f36ba9 (.leaf 661) (.pair 0x6f3c5 (.leaf 673) (.leaf 677)))) (.pair 0x1b399405df9e1d9 (.pair 0x13b8340d (.leaf 683) (.pair 0x76427 (.leaf 691) (.leaf 701))) (.pair 0x1616f5fd (.leaf 709) (.pair 0x7f9d9 (.leaf 719) (.leaf 727))))) (.pair 0x8342192519f04a2da69675c044e3b (.pair 0x26a9c83b1da0183 (.pair 0x17fd41e1 (.leaf 733) (.pair 0x860d5 (.leaf 739) (.leaf 743))) (.pair 0x19c977e3 (.leaf 751) (.pair 0x8ca4d (.leaf 757) (.leaf 761)))) (.pair 0x36518f1ed35fae9 (.pair 0x1be2655f (.leaf 769) (.pair 0x9485f (.leaf 773) (.leaf 787))) (.pair 0x1f2afcb7 (.leaf 797) (.pair 0xa02e3 (.leaf 809) (.leaf 811))))))) (.pair 0x10a85a34d72271600d2e66862f14f42697f4569d1e66463d607df4ac3c34477f3f8371b586a24bb637c95b6bd7df423f7560e566bdb07b0858f (.pair 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b (.pair 0x805f914875686d3aa08ead1974f (.pair 0x1617af25e97db (.pair 0xa4f63 (.leaf 821) (.leaf 823)) (.pair 0x2248eb29 (.leaf 827) (.pair 0xa9ceb (.leaf 829) (.leaf 839)))) (.pair 0x5cf8b00af78429d (.pair 0x256db61f (.leaf 853) (.pair 0xb3ba3 (.leaf 857) (.leaf 859))) (.pair 0x27be57c3 (.leaf 863) (.pair 0xbca1d (.leaf 877) (.leaf 881))))) (.pair 0x4f8184524c2c10e41143a135300745 (.pair 0x7aaea27de49124f (.pair 0x2a578f87 (.leaf 883) (.pair 0xc469d (.leaf 887) (.leaf 907))) (.pair 0x2e5bc8f9 (.leaf 911) (.pair 0xd06f7 (.leaf 919) (.leaf 929)))) (.pair 0xa5e789be0bdcc2b (.pair 0x31c4e00f (.leaf 937) (.pair 0xd98f7 (.leaf 941) (.leaf 947))) (.pair 0x3555f625 (.leaf 953) (.pair 0xe53cd (.leaf 967) (.leaf 971)))))) (.pair 0x6af598df3aaa225a0f938180585901efd95add728543ffde043042964d (.pair 0x370d4a30dc7c6a96bdf65cae84ef (.pair 0x366c79245c90d (.pair 0xea787 (.leaf 977) (.leaf 983)) (.pair 0x3b6bc7cb (.leaf 991) (.pair 0xf5995 (.leaf 997) (.leaf 1009)))) (.pair 0x102f4743ff914eeb (.pair 0x3ed19b5b (.leaf 1013) (.pair 0xfe00f (.leaf 1019) (.leaf 1021))) (.pair 0x41f4bfb1 (.leaf 1031) (.pair 0x106087 (.leaf 1033) (.leaf 1039))))) (.pair 0x1f160b4ad00a9581484379d9bf47083 (.pair 0x140d45bb525c35eb (.pair 0x45b8fd8f (.leaf 1049) (.pair 0x1103e7 (.leaf 1051) (.leaf 1061))) (.pair 0x499fcbe5 (.leaf 1063) (.pair 0x11bb13 (.leaf 1069) (.leaf 1087)))) (.pair 0x18cdf977900c91c9 (.pair 0x4df88247 (.leaf 1091) (.pair 0x124bad (.leaf 1093) (.leaf 1097))) (.pair 0x5170c36f (.leaf 1103) (.pair 0x12e6e1 (.leaf 1109) (.leaf 1117)))))))))
private theorem good_leaf {p : Nat} (h : p.Prime) : (FactorTree.leaf p).valid=true :=
  decide_eq_true h
private theorem good_pair {p : Nat} {l r : FactorTree} (hp : p=l.den*r.den)
    (hl : l.valid=true) (hr : r.valid=true) : (FactorTree.pair p l r).valid=true := by simp [FactorTree.valid,hp,hl,hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trialTree_valid : trialTree.valid = true :=
  (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 17) (by norm_num)) (good_leaf (p := 19) (by norm_num))) (good_pair rfl (good_leaf (p := 23) (by norm_num)) (good_pair rfl (good_leaf (p := 29) (by norm_num)) (good_leaf (p := 31) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 37) (by norm_num)) (good_pair rfl (good_leaf (p := 41) (by norm_num)) (good_leaf (p := 43) (by norm_num)))) (good_pair rfl (good_leaf (p := 47) (by norm_num)) (good_pair rfl (good_leaf (p := 53) (by norm_num)) (good_leaf (p := 59) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 61) (by norm_num)) (good_leaf (p := 67) (by norm_num))) (good_pair rfl (good_leaf (p := 71) (by norm_num)) (good_pair rfl (good_leaf (p := 73) (by norm_num)) (good_leaf (p := 79) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 83) (by norm_num)) (good_pair rfl (good_leaf (p := 89) (by norm_num)) (good_leaf (p := 97) (by norm_num)))) (good_pair rfl (good_leaf (p := 101) (by norm_num)) (good_pair rfl (good_leaf (p := 103) (by norm_num)) (good_leaf (p := 107) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 109) (by norm_num)) (good_leaf (p := 113) (by norm_num))) (good_pair rfl (good_leaf (p := 127) (by norm_num)) (good_pair rfl (good_leaf (p := 131) (by norm_num)) (good_leaf (p := 137) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 139) (by norm_num)) (good_pair rfl (good_leaf (p := 149) (by norm_num)) (good_leaf (p := 151) (by norm_num)))) (good_pair rfl (good_leaf (p := 157) (by norm_num)) (good_pair rfl (good_leaf (p := 163) (by norm_num)) (good_leaf (p := 167) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 173) (by norm_num)) (good_pair rfl (good_leaf (p := 179) (by norm_num)) (good_leaf (p := 181) (by norm_num)))) (good_pair rfl (good_leaf (p := 191) (by norm_num)) (good_pair rfl (good_leaf (p := 193) (by norm_num)) (good_leaf (p := 197) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 199) (by norm_num)) (good_pair rfl (good_leaf (p := 211) (by norm_num)) (good_leaf (p := 223) (by norm_num)))) (good_pair rfl (good_leaf (p := 227) (by norm_num)) (good_pair rfl (good_leaf (p := 229) (by norm_num)) (good_leaf (p := 233) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 239) (by norm_num)) (good_leaf (p := 241) (by norm_num))) (good_pair rfl (good_leaf (p := 251) (by norm_num)) (good_pair rfl (good_leaf (p := 257) (by norm_num)) (good_leaf (p := 263) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 269) (by norm_num)) (good_pair rfl (good_leaf (p := 271) (by norm_num)) (good_leaf (p := 277) (by norm_num)))) (good_pair rfl (good_leaf (p := 281) (by norm_num)) (good_pair rfl (good_leaf (p := 283) (by norm_num)) (good_leaf (p := 293) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 307) (by norm_num)) (good_leaf (p := 311) (by norm_num))) (good_pair rfl (good_leaf (p := 313) (by norm_num)) (good_pair rfl (good_leaf (p := 317) (by norm_num)) (good_leaf (p := 331) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 337) (by norm_num)) (good_pair rfl (good_leaf (p := 347) (by norm_num)) (good_leaf (p := 349) (by norm_num)))) (good_pair rfl (good_leaf (p := 353) (by norm_num)) (good_pair rfl (good_leaf (p := 359) (by norm_num)) (good_leaf (p := 367) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 373) (by norm_num)) (good_leaf (p := 379) (by norm_num))) (good_pair rfl (good_leaf (p := 383) (by norm_num)) (good_pair rfl (good_leaf (p := 389) (by norm_num)) (good_leaf (p := 397) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 401) (by norm_num)) (good_pair rfl (good_leaf (p := 409) (by norm_num)) (good_leaf (p := 419) (by norm_num)))) (good_pair rfl (good_leaf (p := 421) (by norm_num)) (good_pair rfl (good_leaf (p := 431) (by norm_num)) (good_leaf (p := 433) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 439) (by norm_num)) (good_pair rfl (good_leaf (p := 443) (by norm_num)) (good_leaf (p := 449) (by norm_num)))) (good_pair rfl (good_leaf (p := 457) (by norm_num)) (good_pair rfl (good_leaf (p := 461) (by norm_num)) (good_leaf (p := 463) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 467) (by norm_num)) (good_pair rfl (good_leaf (p := 479) (by norm_num)) (good_leaf (p := 487) (by norm_num)))) (good_pair rfl (good_leaf (p := 491) (by norm_num)) (good_pair rfl (good_leaf (p := 499) (by norm_num)) (good_leaf (p := 503) (by norm_num))))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 509) (by norm_num)) (good_leaf (p := 521) (by norm_num))) (good_pair rfl (good_leaf (p := 523) (by norm_num)) (good_pair rfl (good_leaf (p := 541) (by norm_num)) (good_leaf (p := 547) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 557) (by norm_num)) (good_pair rfl (good_leaf (p := 563) (by norm_num)) (good_leaf (p := 569) (by norm_num)))) (good_pair rfl (good_leaf (p := 571) (by norm_num)) (good_pair rfl (good_leaf (p := 577) (by norm_num)) (good_leaf (p := 587) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 593) (by norm_num)) (good_leaf (p := 599) (by norm_num))) (good_pair rfl (good_leaf (p := 601) (by norm_num)) (good_pair rfl (good_leaf (p := 607) (by norm_num)) (good_leaf (p := 613) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 617) (by norm_num)) (good_pair rfl (good_leaf (p := 619) (by norm_num)) (good_leaf (p := 631) (by norm_num)))) (good_pair rfl (good_leaf (p := 641) (by norm_num)) (good_pair rfl (good_leaf (p := 643) (by norm_num)) (good_leaf (p := 647) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 653) (by norm_num)) (good_leaf (p := 659) (by norm_num))) (good_pair rfl (good_leaf (p := 661) (by norm_num)) (good_pair rfl (good_leaf (p := 673) (by norm_num)) (good_leaf (p := 677) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 683) (by norm_num)) (good_pair rfl (good_leaf (p := 691) (by norm_num)) (good_leaf (p := 701) (by norm_num)))) (good_pair rfl (good_leaf (p := 709) (by norm_num)) (good_pair rfl (good_leaf (p := 719) (by norm_num)) (good_leaf (p := 727) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 733) (by norm_num)) (good_pair rfl (good_leaf (p := 739) (by norm_num)) (good_leaf (p := 743) (by norm_num)))) (good_pair rfl (good_leaf (p := 751) (by norm_num)) (good_pair rfl (good_leaf (p := 757) (by norm_num)) (good_leaf (p := 761) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 769) (by norm_num)) (good_pair rfl (good_leaf (p := 773) (by norm_num)) (good_leaf (p := 787) (by norm_num)))) (good_pair rfl (good_leaf (p := 797) (by norm_num)) (good_pair rfl (good_leaf (p := 809) (by norm_num)) (good_leaf (p := 811) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 821) (by norm_num)) (good_leaf (p := 823) (by norm_num))) (good_pair rfl (good_leaf (p := 827) (by norm_num)) (good_pair rfl (good_leaf (p := 829) (by norm_num)) (good_leaf (p := 839) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 853) (by norm_num)) (good_pair rfl (good_leaf (p := 857) (by norm_num)) (good_leaf (p := 859) (by norm_num)))) (good_pair rfl (good_leaf (p := 863) (by norm_num)) (good_pair rfl (good_leaf (p := 877) (by norm_num)) (good_leaf (p := 881) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 883) (by norm_num)) (good_pair rfl (good_leaf (p := 887) (by norm_num)) (good_leaf (p := 907) (by norm_num)))) (good_pair rfl (good_leaf (p := 911) (by norm_num)) (good_pair rfl (good_leaf (p := 919) (by norm_num)) (good_leaf (p := 929) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 937) (by norm_num)) (good_pair rfl (good_leaf (p := 941) (by norm_num)) (good_leaf (p := 947) (by norm_num)))) (good_pair rfl (good_leaf (p := 953) (by norm_num)) (good_pair rfl (good_leaf (p := 967) (by norm_num)) (good_leaf (p := 971) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 977) (by norm_num)) (good_leaf (p := 983) (by norm_num))) (good_pair rfl (good_leaf (p := 991) (by norm_num)) (good_pair rfl (good_leaf (p := 997) (by norm_num)) (good_leaf (p := 1009) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1013) (by norm_num)) (good_pair rfl (good_leaf (p := 1019) (by norm_num)) (good_leaf (p := 1021) (by norm_num)))) (good_pair rfl (good_leaf (p := 1031) (by norm_num)) (good_pair rfl (good_leaf (p := 1033) (by norm_num)) (good_leaf (p := 1039) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 1049) (by norm_num)) (good_pair rfl (good_leaf (p := 1051) (by norm_num)) (good_leaf (p := 1061) (by norm_num)))) (good_pair rfl (good_leaf (p := 1063) (by norm_num)) (good_pair rfl (good_leaf (p := 1069) (by norm_num)) (good_leaf (p := 1087) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1091) (by norm_num)) (good_pair rfl (good_leaf (p := 1093) (by norm_num)) (good_leaf (p := 1097) (by norm_num)))) (good_pair rfl (good_leaf (p := 1103) (by norm_num)) (good_pair rfl (good_leaf (p := 1109) (by norm_num)) (good_leaf (p := 1117) (by norm_num))))))))))
def trialDen : Nat := 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d
theorem trialTree_den : trialTree.den = trialDen := rfl
theorem smallFactor_eq (n : Nat) : smallFactor n = if n%2 = 0 then 2 else if n%3 = 0 then 3 else if n%5 = 0 then 5 else if n%7 = 0 then 7 else if n%11 = 0 then 11 else if n%13 = 0 then 13 else if Nat.gcd n trialDen = 1 then n else trialTree.pick n := by rfl

end A355269

/- PrimeCover -/
namespace A355269

private def covered (q : Nat) : Bool :=
  q ≤ 1 || q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13 ||
    trialDen % q == 0 ||
    (List.range 35).any (fun k => 2 ≤ k && k < q && q%k == 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem all_covered : (List.range 1122).all covered = true := by decide +kernel

theorem trial_covers : ∀ q ∈ Finset.range 1122,
    q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 11 → q ≠ 13 → q ∣ trialDen := by
  intro q hq hp h2 h3 h5 h7 h11 h13
  have h := List.all_eq_true.mp all_covered q (List.mem_range.mpr (Finset.mem_range.mp hq))
  by_contra hn
  have hnd : trialDen%q ≠ 0 := fun hh => hn (Nat.dvd_of_mod_eq_zero hh)
  simp [covered,show ¬q≤1 from not_le.mpr hp.one_lt,h2,h3,h5,h7,h11,h13,hnd] at h
  obtain ⟨k,_,⟨h1,hk⟩,hdiv⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with e | e <;> omega
end A355269

/- PrimeSound -/
namespace A355269
theorem smallFactor_spec (n : Nat) (hl : 1 < n) (hb : n ≤ 1255520) :
    (smallFactor n).Prime ∧ smallFactor n ∣ n := by
  rw [smallFactor_eq]
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h2
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h3
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h5
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h7
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h11
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h13
  split
  next hg =>
    refine ⟨?_,dvd_refl n⟩
    by_contra np
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hn : q ∣ n := Nat.minFac_dvd n
    have bound := Nat.minFac_sq_le_self (by omega : 0 < n) np
    change q ^ 2 ≤ n at bound
    have qle : q < 1122 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_left hn 2
      omega
    have modq := Nat.mod_eq_zero_of_dvd hn
    have hd : q ∣ trialDen := trial_covers q (Finset.mem_range.mpr qle) hq
      (fun eq => h2 (eq ▸ modq)) (fun eq => h3 (eq ▸ modq))
      (fun eq => h5 (eq ▸ modq)) (fun eq => h7 (eq ▸ modq))
      (fun eq => h11 (eq ▸ modq)) (fun eq => h13 (eq ▸ modq))
    have hd1 := Nat.dvd_gcd hn hd
    rw [hg] at hd1
    have := Nat.dvd_one.mp hd1
    exact hq.ne_one this
  next hg =>
    apply FactorTree.pick_spec trialTree n trialTree_valid
    simpa [Nat.coprime_iff_gcd_eq_one, trialTree_den] using hg
end A355269

/- CountGeneric -/
namespace A355269

private theorem strip_sound {n p v k x w : Nat} (_hp : 1 < p)
    (he : strip k n p v = (x,w)) (hx : x ≠ 0) :
    n*p^v = x*p^w ∧ ¬p ∣ x ∧ x ≤ n := by
  induction k generalizing n v with
  | zero =>
    have bad : 0=x := congrArg Prod.fst he
    exact False.elim (hx bad.symm)
  | succ k ih =>
    simp only [strip] at he
    split at he
    next hd =>
      obtain ⟨h,hn,hx'⟩ := ih he
      have hv : n/p*p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
      refine ⟨?_,hn,hx'.trans (Nat.div_le_self ..)⟩
      calc
        n*p^v = (n/p*p)*p^v := by rw [hv]
        _ = (n/p)*p^(v+1) := by ring
        _ = x*p^w := h
    next hd =>
      cases he
      exact ⟨rfl,fun h => hd (Nat.mod_eq_zero_of_dvd h),le_rfl⟩

private theorem factor_zero (weight k acc : Nat) : factorWeight weight k 0 acc = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    have z : smallFactor 0 = 2 := rfl
    have str : strip 24 (0/2) 2 1 = (0,0) := by decide +kernel
    change factorWeight weight k (strip 24 (0/2) 2 1).1 _ = 0
    rw [str]
    exact ih _

private theorem prime_power_card {p : Nat} (hp : p.Prime) (k : Nat) :
    (p^k).divisors.card = k+1 := by
  simp [Nat.divisors_prime_pow hp]

theorem factorWeight_sound_of_primes (sf : ∀ n : Nat, 1 < n → n ≤ 1255520 → (smallFactor n).Prime ∧ smallFactor n ∣ n) (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card := by
  induction k generalizing n acc with
  | zero => exact False.elim (hok rfl)
  | succ k ih =>
    by_cases ho : n=1
    · subst n; simp [factorWeight]
    have hsf := sf n (by omega) hb
    let p := smallFactor n
    have hpp : p.Prime := hsf.1
    have hpn : p ∣ n := hsf.2
    by_cases eq : p = n
    · have pr : n.Prime := eq ▸ hpp
      have card := prime_power_card pr weight
      change smallFactor n = n at eq
      simp [factorWeight,ho,eq,card,Nat.mul_comm]
    generalize hs : strip 24 (n/p) p 1 = w
    obtain ⟨x,v⟩ := w
    have hstep : factorWeight weight (k+1) n acc = factorWeight weight k x (acc*(weight*v+1)) := by
      change smallFactor n ≠ n at eq
      simp only [factorWeight, ho, ↓reduceIte, eq]
      change factorWeight weight k (strip 24 (n/p) p 1).1 (acc*(weight*(strip 24 (n/p) p 1).2+1)) = _
      rw [hs]
    rw [hstep] at hok ⊢
    have hx : x ≠ 0 := by
      intro hh
      subst x
      exact hok (factor_zero weight k _)
    obtain ⟨hval,hcop,hx'⟩ := strip_sound hpp.one_lt hs hx
    have fac : n = x*p^v := by simpa [Nat.div_mul_cancel hpn] using hval
    rw [ih x _ (by omega) ((hx'.trans (Nat.div_le_self ..)).trans hb) hok]
    have cop := (hpp.coprime_iff_not_dvd.mpr hcop).symm
    have cp : (x^weight).Coprime (p^(v*weight)) := (cop.pow_left weight).pow_right _
    rw [fac, mul_pow, ← pow_mul, cp.card_divisors_mul, prime_power_card hpp]
    ring
end A355269

/- CountSound -/
namespace A355269
theorem factorWeight_sound (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card :=
  factorWeight_sound_of_primes smallFactor_spec weight k n acc hp hb hok
end A355269

/- FrontSound -/
namespace A355269

private theorem frontBits (x i : Nat) (hi : i < Nat.log2 (x ^^^ (x+1))) :
    x.testBit i = true := by
  induction x using Nat.strong_induction_on generalizing i with
  | h x ih =>
    let q := x/2
    by_cases h : x%2=0
    · have h0 : x = Nat.bit false q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      rw [h1,h0,Nat.xor_bit,Nat.xor_self] at hi
      change i < 0 at hi
      omega
    · have h0 : x = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit false (q+1) := by simp [Nat.bit_val,q]; omega
      have nn : q ^^^ (q+1) ≠ 0 := by
        intro hn
        have hw := congrArg (fun z : Nat => q ^^^ z) hn
        simp at hw
      have logstep : (Nat.bit true (q ^^^ (q+1))).log2 = (q ^^^ (q+1)).log2+1 := by
        rw [Nat.log2_def]
        simp only [Nat.bit_val,Bool.toNat_true]
        rw [if_pos (by omega), show (2*(q ^^^ (q+1))+1)/2 = (q ^^^ (q+1)) by omega]
      rw [h1,h0,Nat.xor_bit] at hi
      change i < (Nat.bit true (q ^^^ (q+1))).log2 at hi
      rw [logstep] at hi
      rw [h0]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        exact ih q (by dsimp [q]; omega) i (by omega)

def usedPosition (front bits j : Nat) : Prop :=
  j < front ∨ bits.testBit (j-front) = true

theorem insertFront_spec (front bits z j : Nat) (hz : front ≤ z) :
    usedPosition (insertFront front bits z).1 (insertFront front bits z).2 j ↔
      usedPosition front bits j ∨ j=z := by
  let b := bits ||| (1 <<< (z-front))
  let a := Nat.log2 (b ^^^ (b+1))
  change (j < front+a ∨ (b >>> a).testBit (j-(front+a))=true) ↔ _
  have marking (hj : front ≤ j) :
      b.testBit (j-front) = true ↔ bits.testBit (j-front) = true ∨ j=z := by
    have eqI : (z-front = j-front) ↔ j=z := by omega
    simp [b,Nat.one_shiftLeft,Nat.testBit_two_pow,eqI]
  by_cases hj : j < front
  · simp [usedPosition,hj,show j < front+a by omega]
  by_cases hl : j < front+a
  · have ok := frontBits b (j-front) (by change j-front < a; omega)
    have result := (marking (by omega)).mp ok
    simp only [hl,true_or,usedPosition,hj,false_or,true_iff]
    exact result
  · simp only [hl,false_or,Nat.testBit_shiftRight]
    rw [show a+(j-(front+a))=j-front by omega,marking (by omega)]
    simp [usedPosition,hj]

end A355269

/- MinSound -/
namespace A355269

def halfValue (normal : Bool) (j : Nat) : Nat :=
  if normal then (3*j-1)/2 else 3*j

theorem firstAvailable_spec (normal : Bool) (d fuel front bits : Nat)
    (ok : firstAvailable normal d fuel front bits ≠ 0) :
    ∃ i, firstAvailable normal d fuel front bits = halfValue normal (front+i) ∧
      bits.testBit i = false ∧ Nat.Coprime d (halfValue normal (front+i)) ∧
      ∀ j < i, bits.testBit j = true ∨ ¬ Nat.Coprime d (halfValue normal (front+j)) := by
  induction fuel generalizing front bits with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    change (if bits%2=0 && Nat.gcd d (halfValue normal front)==1 then
      halfValue normal front else firstAvailable normal d fuel (front+1) (bits/2)) ≠ 0 at ok
    change ∃ i, (if bits%2=0 && Nat.gcd d (halfValue normal front)==1 then _
      else firstAvailable normal d fuel (front+1) (bits/2)) = _ ∧ _
    by_cases hl : bits%2=0 ∧ Nat.gcd d (halfValue normal front)=1
    · have hb : bits.testBit 0 = false := by
        rw [← Bool.not_eq_true]
        rw [← Nat.mod_two_eq_one_iff_testBit_zero]; omega
      refine ⟨0,?_,hb,?_,by omega⟩
      · simp [hl.1,hl.2]; rfl
      · simpa [Nat.coprime_iff_gcd_eq_one] using hl.2
    · have hc : (decide (bits%2=0) && (Nat.gcd d (halfValue normal front)==1)) = false := by
        simpa using hl
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      obtain ⟨i,hi,hbits,hcop,hmin⟩ := ih _ _ ok
      have align (k : Nat) : front+k.succ = front+1+k := by omega
      refine ⟨i+1,?_,?_,?_,?_⟩
      · rw [align i]; exact hi
      · simpa [Nat.testBit_add_one] using hbits
      · rw [align i]; exact hcop
      · rintro (_|j) hj
        · simp only [Nat.add_zero]
          rw [← Nat.mod_two_eq_one_iff_testBit_zero,Nat.coprime_iff_gcd_eq_one]
          omega
        · rw [align j,Nat.testBit_add_one]; exact hmin j (by omega)

end A355269

/- StepSound -/
namespace A355269

def normalHalf (z : Nat) : Bool := z%3 != 0

def halfIndex (b : Bool) (z : Nat) : Nat := if b then z-z/3 else z/3

def State.front (s : State) (b : Bool) : Nat := if b then s.normalFront else s.thirdFront

def State.bits (s : State) (b : Bool) : Nat := if b then s.normalBits else s.thirdBits

def usedHalf (s : State) : Set Nat :=
  {z | 0 < z ∧ usedPosition (s.front (normalHalf z)) (s.bits (normalHalf z))
                              (halfIndex (normalHalf z) z)}

private theorem half_round (z : Nat) (hz : 0 < z) :
    halfValue (normalHalf z) (halfIndex (normalHalf z) z) = z := by
  by_cases h : z%3=0 <;> simp [normalHalf,halfIndex,halfValue,h] <;> omega

private theorem index_round (b : Bool) (j : Nat) (hj : 0 < j) :
    normalHalf (halfValue b j)=b ∧ halfIndex b (halfValue b j)=j ∧ 0 < halfValue b j := by
  cases b <;> simp [normalHalf,halfIndex,halfValue] <;> omega

private theorem half_mono (b : Bool) {i j : Nat} (h : i ≤ j) :
    halfValue b i ≤ halfValue b j := by cases b <;> simp [halfValue] <;> omega

def eligibleHalf (s : State) (d z : Nat) : Prop :=
  0 < z ∧ z ∉ usedHalf s ∧ d.Coprime z

theorem least_in_class (s : State) (d : Nat) (b : Bool)
    (hp : 0 < s.front b) {out : Nat}
    (he : firstAvailable b d 600 (s.front b) (s.bits b) = out) (hn : out ≠ 0) :
    IsLeast {z | eligibleHalf s d z ∧ normalHalf z = b} out := by
  have pos : firstAvailable b d 600 (s.front b) (s.bits b) ≠ 0 := he.trans_ne hn
  obtain ⟨i, hv, hbits, hcop, hmin⟩ := firstAvailable_spec b d 600 (s.front b) (s.bits b) pos
  let j := s.front b+i
  have hj : 0 < j := by dsimp [j]; omega
  have z : out = halfValue b j := he.symm.trans hv
  obtain ⟨hx,hi,hz⟩ := index_round b j hj
  rw [←z] at hx hi hz hcop
  constructor
  · refine ⟨⟨hz,?_,hcop⟩,hx⟩
    intro h
    have hh := h.2
    rw [hx,hi] at hh
    change j < s.front b ∨ (s.bits b).testBit (j-s.front b)=true at hh
    simp [j,hbits] at hh <;> omega
  · intro w hw
    obtain ⟨⟨hw,hu,hc⟩,hb⟩ := hw
    have nh : ¬usedPosition (s.front b) (s.bits b) (halfIndex b w) := by
      intro h
      apply hu
      exact ⟨hw,by simpa [hb] using h⟩
    have cw := half_round w hw
    rw [hb] at cw
    have low : s.front b ≤ halfIndex b w := by
      by_contra! cf
      exact nh (Or.inl cf)
    have upper : j ≤ halfIndex b w := by
      by_contra! cf
      let k := halfIndex b w-s.front b
      have kl : k < i := by dsimp [k,j] at *; omega
      have ha : s.front b+k=halfIndex b w := by dsimp [k]; omega
      rcases hmin k kl with old | no
      · exact nh (Or.inr old)
      · apply no
        rw [ha,cw]
        exact hc
    rw [z,←cw]
    exact half_mono b upper

theorem insert_used (s t : State) (z : Nat) (hz : 0 < z)
    (hzn : halfIndex (normalHalf z) z ≥ s.front (normalHalf z))
    (update : ∀ b, (t.front b,t.bits b) = if b=normalHalf z then
        insertFront (s.front b) (s.bits b) (halfIndex b z) else (s.front b,s.bits b)) :
    usedHalf t = insert z (usedHalf s) := by
  ext w
  by_cases hpos : 0 < w
  · change (_ ∧ _) ↔ w=z ∨ (_ ∧ _)
    simp only [hpos,true_and]
    by_cases hb : normalHalf w=normalHalf z
    · have h := update (normalHalf w)
      rw [if_pos hb] at h
      have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      have hlow : s.front (normalHalf w) ≤ halfIndex (normalHalf w) z := by simpa [hb] using hzn
      apply (insertFront_spec _ _ _ _ hlow).trans
      have eq : halfIndex (normalHalf w) w=halfIndex (normalHalf w) z ↔ w=z := by
        refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
        have hh := congrArg (halfValue (normalHalf w)) he
        rw [half_round w hpos,hb,half_round z hz] at hh
        exact hh
      rw [eq,or_comm]
    · have h := update (normalHalf w)
      rw [if_neg hb] at h
      have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      simp [show w ≠ z from fun he => hb (congrArg normalHalf he)]
  · change (_ ∧ _) ↔ w=z ∨ (_ ∧ _)
    simp [hpos,show w ≠ z by omega]

end A355269

/- StepRaw -/
namespace A355269

def candidate (s : State) (d : Nat) : Option Nat :=
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
    if d%3=0 then some normal else
      let third := firstAvailable false d 600 s.thirdFront s.thirdBits
      if third=0 then none else some (min normal third)

def advance (s : State) (z : Nat) : State :=
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

private def advanceOption (s : State) (z : Nat) : Option State :=
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

private theorem bindAdvance (s : State) (q : Option Nat) :
    q.bind (advanceOption s) = q.map (advance s) := by
  cases q with
  | none => rfl
  | some z =>
    change advanceOption s z = some (advance s z)
    unfold advanceOption advance
    split <;> rfl

theorem step_eq_map (s : State) :
    step s = (candidate s (factorGcd 24 s.root 1)).map (advance s) := by
  simp only [step,candidate]
  split
  · rfl
  · split
    · exact bindAdvance s (some _)
    · split
      · rfl
      · exact bindAdvance s (some _)

private theorem normal_bound (d fuel front bits : Nat) :
    firstAvailable true d fuel front bits ≤ 3*(front+fuel)/2 := by
  induction fuel generalizing front bits with
  | zero => simp [firstAvailable]
  | succ fuel ih =>
    simp only [firstAvailable,↓reduceIte]
    split
    · omega
    · have h := ih (front+1) (bits/2)
      rw [show front+fuel.succ=front+1+fuel by omega]
      exact h

private theorem candidate_bound (s : State) (d z : Nat) (h : candidate s d = some z) :
    z ≤ 3*(s.normalFront+600)/2 := by
  have w := normal_bound d 600 s.normalFront s.normalBits
  simp only [candidate] at h
  split at h
  next => contradiction
  next =>
    split at h
    next => cases h; exact w
    next =>
      split at h
      next => contradiction
      next => cases h; exact (Nat.min_le_left ..).trans w

theorem step_mono {s t : State} (he : step s = some t) :
    s.oddRoot ≤ t.oddRoot ∧ s.normalFront ≤ t.normalFront := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    by_cases o : z%3=0 <;> by_cases p : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,p,insertFront]

theorem step_root_cap {s t : State} (he : step s = some t)
    (ho : t.oddRoot ≤ 1255515) (hn : s.normalFront ≤ 630000) : t.root ≤ 1255520 := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    have hbound := candidate_bound s _ z h
    have zcap : (2*z).sqrt ≤ 1255520 := by
      have sq := Nat.sqrt_le (2*z)
      by_contra! large
      have x := Nat.mul_le_mul large large
      omega
    by_cases o : z%3=0 <;> by_cases p : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,p] at ho ⊢ <;> omega

end A355269

/- StepFinal -/
namespace A355269

private theorem candidate_least (s : State) {d z : Nat} (h1 : 0 < s.normalFront)
    (h2 : 0 < s.thirdFront) (he : candidate s d = some z) :
    d ≠ 0 ∧ IsLeast {w | eligibleHalf s d w} z := by
  let n := firstAvailable true d 600 s.normalFront s.normalBits
  let t := firstAvailable false d 600 s.thirdFront s.thirdBits
  change (if d=0 || n=0 then none else if d%3=0 then some n
    else if t=0 then none else some (min n t)) = some z at he
  by_cases hd : d=0
  · simp [hd] at he
  by_cases hn : n=0
  · simp [hn] at he
  have nL := least_in_class s d true h1 (show firstAvailable true d 600 (s.front true) (s.bits true)=n by rfl) hn
  refine ⟨hd,?_⟩
  simp only [hd, hn, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at he
  by_cases three : d%3=0
  · simp [three] at he
    subst z
    refine ⟨nL.1.1,?_⟩
    intro w hw
    have oddclass : normalHalf w = true := by
      by_contra! h
      have dv : 3 ∣ w := Nat.dvd_of_mod_eq_zero (by simpa [normalHalf] using h)
      have dvc : 3 ∣ d := Nat.dvd_of_mod_eq_zero three
      have bad := Nat.dvd_gcd dvc dv
      rw [hw.2.2.gcd_eq_one] at bad
      omega
    exact nL.2 ⟨hw,oddclass⟩
  · simp only [three,↓reduceIte] at he
    by_cases ht : t=0
    · simp [ht] at he
    simp [ht] at he
    subst z
    have tL := least_in_class s d false h2 (show firstAvailable false d 600 (s.front false) (s.bits false)=t by rfl) ht
    constructor
    · rcases le_total n t with le | le
      · simpa [min_eq_left le] using nL.1.1
      · simpa [min_eq_right le] using tL.1.1
    · intro w hw
      cases hc : normalHalf w
      · exact (Nat.min_le_right ..).trans (tL.2 ⟨hw,hc⟩)
      · exact (Nat.min_le_left ..).trans (nL.2 ⟨hw,hc⟩)

private theorem advance_update (s : State) {z : Nat} (hz : 0 < z) (fresh : z ∉ usedHalf s) :
    usedHalf (advance s z) = insert z (usedHalf s) := by
  apply insert_used s (advance s z) z hz
  · by_contra! h
    exact fresh ⟨hz,Or.inl h⟩
  · intro b
    by_cases h : z%3=0 <;> cases b <;>
      simp [advance,normalHalf,h,State.front,State.bits,halfIndex]

theorem step_sound {s t : State} (he : step s = some t) (h1 : 0 < s.normalFront)
    (h2 : 0 < s.thirdFront) (hr : 0 < s.root) (hb : s.root≤1255520) :
    ∃ z, IsLeast {w : Nat | 0 < w ∧ w ∉ usedHalf s ∧ w.Coprime (s.root^2).divisors.card} z ∧
      usedHalf t = insert z (usedHalf s) ∧
      t.oddRoot = (if (2*z).sqrt*(2*z).sqrt = 2*z then s.oddRoot else s.oddRoot+2) ∧
      t.root = (if (2*z).sqrt*(2*z).sqrt = 2*z then (2*z).sqrt else s.oddRoot+2) ∧
      0 < t.normalFront ∧ 0 < t.thirdFront := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    obtain ⟨hd,least⟩ := candidate_least s h1 h2 h
    let d := (s.root^2).divisors.card
    have dd : factorGcd 24 s.root 1 = d := by
      rw [factorGcd_eq] at hd ⊢
      simpa [d] using factorWeight_sound 2 24 s.root 1 hr hb hd
    have min2 : IsLeast {w : Nat | 0 < w ∧ w ∉ usedHalf s ∧ w.Coprime d} z := by
      simpa [eligibleHalf,dd,Nat.coprime_comm] using least
    refine ⟨z,min2,advance_update s min2.1.1 min2.1.2.1,?_,?_,?_,?_⟩ <;>
      by_cases o : z%3=0 <;> by_cases hsq : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,insertFront,hsq] <;> omega

end A355269

/- DivisorBound -/
namespace A355
open Finset

theorem divisor_count_bound {n B : ℕ} (h : n ≤ B * B) : n.divisors.card ≤ 2*B := by
  let small := Icc 1 B
  have sub : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro x hx
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨k,hk⟩ := hd
    have hx' : 0 < x := Nat.pos_of_mem_divisors hx
    by_cases hh : x ≤ B
    · exact mem_union_left _ (mem_Icc.mpr ⟨hx', hh⟩)
    · have hsmall : k ≤ B := by nlinarith
      have hk' : k ≠ 0 := by rintro rfl; simp_all
      refine mem_union_right _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega,hsmall⟩, ?_⟩)
      rw [hk, Nat.mul_div_cancel _ (by omega)]
  calc
    n.divisors.card ≤ _ := card_le_card sub
    _ ≤ small.card + (small.image (n / ·)).card := card_union_le ..
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = 2*B := by simp [small, Nat.card_Icc]; omega

def oddFactors (n : ℕ) : Finset ℕ := n.primeFactors.erase 2
def smallPrimes : Finset ℕ := {3,5,7,11,13,17}

theorem oddFactors_prime {n p : ℕ} (h : p ∈ oddFactors n) : p.Prime ∧ p ≠ 2 := by
  obtain ⟨hn,hp⟩ := mem_erase.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hp,hn⟩

theorem largeFactor {n p : ℕ} (h : p ∈ oddFactors n) (h' : p ∉ smallPrimes) : 19 ≤ p := by
  obtain ⟨hp,hn⟩ := oddFactors_prime h
  by_contra! hb
  interval_cases p <;> contradiction

theorem count_odd_factors {d : ℕ} (hd : d < 4849845) : (oddFactors d).card ≤ 6 := by
  classical
  by_cases hz : d = 0
  · simp [hz, oddFactors]
  have smallBound : ∀ I ∈ smallPrimes.powerset, 4849845 ≤ (∏ p ∈ I, p) * 19^(7-I.card) := by
    decide +kernel
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eql : I ∪ J = oddFactors d := by ext p; simp [I, J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [←eql,card_union_of_disjoint hIJ]
  by_contra! hc
  have hpow : 19^(7-I.card) ≤ 19^J.card := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 19^J.card ≤ ∏ p ∈ J,p := by
    calc
      _ = ∏ _p ∈ J,19 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have hDv : (∏ p ∈ oddFactors d, p) ∣ d := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)) (Nat.prod_primeFactors_dvd d)
  have leD := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDv
  rw [←eql,prod_union hIJ] at leD
  have hlow := smallBound I (mem_powerset.mpr hI)
  exact (not_le_of_gt hd) (hlow.trans ((Nat.mul_le_mul_left _ (hpow.trans hJ)).trans leD))

theorem count_four_factors {d : ℕ} (hd : d < 15015) : (oddFactors d).card ≤ 4 := by
  classical
  by_cases hz : d = 0
  · simp [hz, oddFactors]
  have smallBound : ∀ I ∈ smallPrimes.powerset, 15015 ≤ (∏ p ∈ I, p) * 19^(5-I.card) := by
    decide +kernel
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eql : I ∪ J = oddFactors d := by ext p; simp [I, J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [←eql,card_union_of_disjoint hIJ]
  by_contra! hc
  have hpow : 19^(5-I.card) ≤ 19^J.card := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 19^J.card ≤ ∏ p ∈ J,p := by
    calc
      _ = ∏ _p ∈ J,19 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have hDv : (∏ p ∈ oddFactors d, p) ∣ d := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)) (Nat.prod_primeFactors_dvd d)
  have leD := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDv
  rw [←eql,prod_union hIJ] at leD
  have hlow := smallBound I (mem_powerset.mpr hI)
  exact (not_le_of_gt hd) (hlow.trans ((Nat.mul_le_mul_left _ (hpow.trans hJ)).trans leD))

end A355

/- DivisorParity -/
namespace A355
open Finset

theorem square_of_odd_count {n : ℕ} (hn : n ≠ 0) (hh : ¬ 2 ∣ n.divisors.card) :
    IsSquare n := by
  rw [Nat.card_divisors hn] at hh
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have h : ¬ 2 ∣ n.factorization p + 1 := fun hx =>
      hh ((Nat.prime_two.prime.dvd_finsetProd_iff _).mpr ⟨p,hp,hx⟩)
    rw [even_iff_two_dvd]
    by_contra hh
    apply h
    omega
  rw [← Nat.prod_factorization_pow_eq_self hn]
  exact Finset.isSquare_prod _ fun p hp => (he p (by simpa using hp)).isSquare_pow _

theorem odd_count_of_square {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) : ¬ 2 ∣ n.divisors.card := by
  obtain ⟨x,rfl⟩ := hs
  have hx : x ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.card_divisors hn, Nat.prime_two.prime.dvd_finsetProd_iff]
  rintro ⟨p,_,hp⟩
  rw [Nat.factorization_mul hx hx, Finsupp.add_apply] at hp
  omega

/-- If no kth prime power divides n, each prime dividing the divisor count is at most k. -/
theorem factor_count_le {n k p : ℕ} (hn : n ≠ 0)
    (h : ∀ q ∈ n.primeFactors, ¬ q^k ∣ n)
    (hp : p ∈ oddFactors n.divisors.card) : p ≤ k := by
  have hprime := (oddFactors_prime hp).1
  obtain ⟨_, hd, _⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
  rw [Nat.card_divisors hn,hprime.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q,hq,hd⟩ := hd
  have hsmall := mt ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn).mpr (h q hq)
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  omega

theorem count_threshold {n k C : ℕ} (hn : n ≠ 0) (hk : (k,C) ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)))
    (h : ∀ q ∈ n.primeFactors, ¬ q^k ∣ n) : (oddFactors n.divisors.card).card ≤ C := by
  have sub : oddFactors n.divisors.card ⊆ (range (k+1)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := factor_count_le hn h hp; omega),oddFactors_prime hp⟩
  have data : ∀ a ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)),
      ((range (a.1+1)).filter (fun p => Nat.Prime p ∧ p ≠ 2)).card ≤ a.2 := by decide +kernel
  exact (card_le_card sub).trans (data _ hk)

end A355

/- Gap355 -/
namespace A355
open Finset

def badIndices (start stride width p : ℕ) : Finset ℕ :=
  (range width).filter fun i => p ∣ start + stride*i

theorem bad_card (start stride width p : ℕ) (cop : p.Coprime stride) :
    (badIndices start stride width p).card ≤ (width-1)/p+1 := by
  have H := card_le_card_of_injOn (s := badIndices start stride width p)
    (t := range ((width-1)/p+1)) (fun i => i/p) ?_ ?_
  · simpa using H
  · intro i hi
    obtain ⟨hi',_⟩ := mem_filter.mp hi
    have hh : i < width := mem_range.mp hi'
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy eq
    obtain ⟨_,dx⟩ := mem_filter.mp hx
    obtain ⟨_,dy⟩ := mem_filter.mp hy
    have H := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
    have rem : x%p=y%p := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' start H)
    change x / p = y / p at eq
    calc x = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
         _ = y%p+p*(y/p) := by rw [rem,eq]
         _ = y := Nat.mod_add_div y p

def profile (N K : ℕ) : Prop := (N,K) ∈ ([(1,0),(2,1),(3,2),(5,3),(9,4),(30,6)] : List (ℕ × ℕ))

private theorem numeric :
    ∀ nk ∈ ([(1,0),(2,1),(3,2),(5,3),(9,4),(30,6)] : List (ℕ × ℕ)),
    ∀ I ∈ smallPrimes.powerset, I.card ≤ nk.2 →
    (∑ p ∈ I, ((nk.1-1)/p+1)) + (nk.2-I.card)*((nk.1-1)/19+1) < nk.1 := by decide +kernel

theorem sum_gap {d N K : ℕ} (prof : profile N K) (bound : (oddFactors d).card ≤ K) :
    ∑ p ∈ oddFactors d, ((N-1)/p+1) < N := by
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eq : I ∪ J = oddFactors d := by ext p; simp [I,J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [← eq,card_union_of_disjoint hIJ]
  have hJ : (∑ p ∈ J, ((N-1)/p+1)) ≤ J.card*((N-1)/19+1) := by
    calc
      _ ≤ ∑ _p ∈ J, ((N-1)/19+1) := sum_le_sum fun p hp => by
        have h19 := largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
        exact Nat.add_le_add_right (Nat.div_le_div_left h19 (by decide)) 1
      _ = _ := by simp
  rw [← eq, sum_union hIJ]
  have hJK : J.card ≤ K-I.card := by omega
  refine lt_of_le_of_lt (Nat.add_le_add_left (hJ.trans (Nat.mul_le_mul_right _ hJK)) _) ?_
  exact numeric (N,K) prof I (mem_powerset.mpr hI) (by omega)

theorem gap {start stride d N K : ℕ} (hd : d ≠ 0) (prof : profile N K)
    (hb : (oddFactors d).card ≤ K)
    (hstride : ∀ p ∈ oddFactors d, p.Coprime stride)
    (hpar : ∀ i < N, ¬ (2 ∣ d ∧ 2 ∣ start+stride*i)) :
    ∃ i < N, (start+stride*i).Coprime d := by
  by_contra! hyp
  let bad := fun p => badIndices start stride N p
  have hcover : range N ⊆ (oddFactors d).biUnion bad := by
    intro i hi
    have hiN := mem_range.mp hi
    obtain ⟨p, hp, hx, hdp⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hyp i hiN)
    have hne : p ≠ 2 := by rintro rfl; exact hpar i hiN ⟨hdp, hx⟩
    refine mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,hdp,hd⟩⟩,?_⟩
    exact mem_filter.mpr ⟨hi,hx⟩
  have hc := (card_le_card hcover).trans card_biUnion_le
  have hh := hc.trans (sum_le_sum (fun p hp => bad_card start stride N p (hstride p hp)))
  simp only [card_range] at hh
  exact (not_le_of_gt (sum_gap prof hb)) hh

end A355

/- Sequence355 -/
namespace A355
noncomputable section
open OMA.S_oeis_a355269 Finset

/- The basic least-unused and injectivity lemmas below are adapted from samyycX, upstream PR 112776. -/
lemma next_spec (l : List ℕ) (h : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ Nat.Coprime (next l) (l.headD 0).divisors.card := by
  let d := (l.headD 0).divisors.card
  have hd : 0 < d := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne'⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l.sum + d + 1)
  have hfree : p ∉ l := by
    intro hpMem
    have := List.le_sum_of_mem hpMem
    omega
  have hc := hprime.coprime_iff_not_dvd.mpr (fun hdiv => by
    have := Nat.le_of_dvd hd hdiv
    omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m d})
    ⟨p, hprime.pos, hfree, hc⟩

lemma s_zero : a 1 = 1 := rfl

lemma s_pos (n : ℕ) : 0 < a (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec (terms n) ih).1

lemma s_novel (n : ℕ) : a (n + 2) ∉ terms n :=
  (next_spec (terms n) (s_pos n)).2.1

lemma mem_terms {n x : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a (i + 1) = x := by
  induction n with
  | zero => simp [terms, s_zero, eq_comm]
  | succ n ih =>
    change x ∈ a (n + 2) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

lemma s_inj : Function.Injective (fun n : ℕ => a (n + 1)) := by
  suffices h : ∀ i j, i < j → a (i + 1) ≠ a (j + 1) by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact (h _ _ hlt he).elim
    · exact heq
    · exact (h _ _ hlt he.symm).elim
  intro i j hi he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact s_novel j (mem_terms.mpr ⟨i, by omega, he⟩)

lemma s_le {n m : ℕ} (hm : 0 < m) (hfree : m ∉ terms n)
    (hc : Nat.Coprime m (a (n + 1)).divisors.card) : a (n + 2) ≤ m :=
  Nat.sInf_le ⟨hm, hfree, hc⟩


abbrev b (n : ℕ) := a (n+1)

def Hyp : Prop :=
  (∀ i, IsSquare (b i) → Even (b (i+1))) ∧
  (∀ i, IsSquare (b i) → IsSquare (b (i+1)) → ¬ (Even (b i) ↔ Even (b (i+1))))

theorem successor_coprime (i : ℕ) : (b (i+1)).Coprime (b i).divisors.card :=
  (next_spec (terms i) (s_pos i)).2.2

theorem needs_square {i : ℕ} (hv : Even (b (i+1))) : IsSquare (b i) := by
  apply square_of_odd_count (s_pos i).ne'
  intro h
  have hd := Nat.dvd_gcd hv.two_dvd h
  rw [(successor_coprime i).gcd_eq_one] at hd
  omega

noncomputable def reserve (x : ℕ) : ℕ := if IsSquare x then if Even x then 1 else 2 else 0
noncomputable def oddSquare (x : ℕ) : ℕ := if ¬ Even x ∧ IsSquare x then 1 else 0
def evenBit (x : ℕ) : ℕ := if Even x then 1 else 0

theorem reserve_step (h : Hyp) (i : ℕ) :
    evenBit (b (i+1)) + reserve (b (i+1)) ≤ 2 * oddSquare (b (i+1)) + reserve (b i) := by
  have h1 := h.1 i
  have h2 := h.2 i
  have h3 := @needs_square i
  by_cases e : Even (b i) <;> by_cases f : Even (b (i+1)) <;>
    by_cases p : IsSquare (b i) <;> by_cases q : IsSquare (b (i+1)) <;>
    simp only [evenBit,reserve,oddSquare,e,f,p,q,if_true,if_false,not_true_eq_false,not_false_eq_true,
      and_true,true_and,and_false,false_and,not_false_eq_true,iff_true,iff_false,true_implies,
      false_implies] at h1 h2 h3 ⊢ <;> first | contradiction | decide

theorem evens_le_squares (h : Hyp) (t : ℕ) :
    (∑ i ∈ range (t+1), evenBit (b i)) + reserve (b t) ≤
      2 * (∑ i ∈ range (t+1), oddSquare (b i)) := by
  induction t with
  | zero =>
    change (∑ i ∈ range 1, evenBit (b i)) + reserve (b 0) ≤ 2 * (∑ i ∈ range 1, oddSquare (b i))
    rw [Finset.sum_range_one,Finset.sum_range_one]
    decide
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i => oddSquare (b i))]
    have := reserve_step h t
    omega

end
end A355

/- Covered355 -/
namespace A355
open OMA.S_oeis_a355269

/- This independent coverage argument is due to samyycX, PR 112776. -/
lemma before_prime {p : ℕ} (hp : p.Prime) (n : ℕ) (hf : p ∉ terms n) : a (n + 1) < p := by
  induction n with
  | zero => exact hp.one_lt
  | succ n ih =>
    have hprev : p ∉ terms n := fun h => hf (by simp [terms, h])
    have hn := ih hprev
    have hd : 0 < (a (n + 1)).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (s_pos n).ne'⟩
    have hc : Nat.Coprime p (a (n + 1)).divisors.card :=
      hp.coprime_iff_not_dvd.mpr (fun hdiv => by
        have := Nat.le_of_dvd hd hdiv
        have := Nat.card_divisors_le_self (a (n + 1))
        omega)
    have hl := s_le hp.pos hprev hc
    have hne : a (n + 2) ≠ p := fun e => hf (mem_terms.mpr ⟨_, le_rfl, e⟩)
    exact lt_of_le_of_ne hl hne

lemma grows (b : ℕ) : ∃ N, ∀ n ≥ N, b < a (n + 1) :=
  Filter.eventually_atTop.mp (s_inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop b))

lemma prime_covered {p : ℕ} (hp : p.Prime) : ∃ n, a (n + 1) = p := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows p
  exact (before_prime hp N (fun h => by
    obtain ⟨n, _, hn⟩ := mem_terms.mp h
    exact habs n hn)).not_gt (hN N le_rfl)

lemma covered_of_triggers {m : ℕ} (hm : 0 < m)
    (triggers : ∀ B, ∃ x > B, (∃ n, a (n + 1) = x) ∧ Nat.Coprime m x.divisors.card) :
    ∃ n, a (n + 1) = m := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows m
  obtain ⟨x, hx, ⟨n, hn⟩, hc⟩ := triggers (terms N).sum
  have hlate : N ≤ n := by
    by_contra! he
    have hxmem := mem_terms.mpr ⟨n, he.le, hn⟩
    exact (List.le_sum_of_mem hxmem).not_gt hx
  have hfree : m ∉ terms n := by
    intro h
    obtain ⟨k, _, hk⟩ := mem_terms.mp h
    exact habs k hk
  have hchoose := s_le hm hfree (hn.symm ▸ hc)
  exact hchoose.not_gt (hN (n+1) (by omega))

lemma odd_covered {m : ℕ} (hm : Odd m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers (show 0 < m from hm.pos)
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨p, by omega, prime_covered hp, ?_⟩
  have hd : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  simpa [hd] using hm.coprime_two_right

lemma covered {m : ℕ} (hm : 0 < m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers hm
  intro B
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (max m B + 1)
  let x := 3 ^ (r - 1)
  have hx : B < x := by
    have hlt : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    have hle : 2 ^ (r - 1) ≤ x := Nat.pow_le_pow_left (by decide) _
    omega
  have hd : x.divisors.card = r := by
    dsimp [x]
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 3)]
    simp only [Finset.card_map, Finset.card_range]
    have := hr.two_le
    omega
  have ho : Odd x := (by decide : Odd (3 : ℕ)).pow
  refine ⟨x, hx, odd_covered ho, ?_⟩
  rw [hd, Nat.coprime_comm, hr.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd hm h
  omega

end A355

/- IntervalBasics -/
namespace A355

def oddBlock (c y : ℕ) := (Finset.Ioc c y).filter (fun n => n%2=1)
def qCount (c y k : ℕ) : ℕ := ((oddBlock c y).filter
  (fun n => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p^k ∣ n)).card
noncomputable def squareCount (c y : ℕ) : ℕ := by
  classical exact ((oddBlock c y).filter IsSquare).card

private theorem mem_oddBlock {c y n : ℕ} :
    n ∈ oddBlock c y ↔ (c < n ∧ n≤y) ∧ n%2=1 := by
  simp [oddBlock]

theorem odd_multiples_le (c y L v : ℕ) (hy : y=c+2*L) (hv : 0 < v) :
    ((oddBlock c y).filter (v ∣ ·)).card ≤ L/v+1 := by
  classical
  let B := (oddBlock c y).filter (v ∣ ·)
  by_cases hn : B.Nonempty
  · let m := B.min' hn
    have hm : m ∈ oddBlock c y ∧ v ∣ m := Finset.mem_filter.mp (B.min'_mem hn)
    have hm' := mem_oddBlock.mp hm.1
    let f := fun n : ℕ => (n-m)/(2*v)
    have recover (n : ℕ) (h : n ∈ B) : n = m + 2*v*f n := by
      have hge : m ≤ n := B.min'_le n h
      obtain ⟨h',b,hb⟩ := Finset.mem_filter.mp h
      obtain ⟨b₀,h₀⟩ := hm.2
      have hnodd := (mem_oddBlock.mp h').2
      have hmod : b%2=1 ∧ b₀%2=1 := by
        rw [hb,Nat.mul_mod] at hnodd
        have hm1 := hm'.2
        rw [h₀,Nat.mul_mod] at hm1
        have hv1 : v%2=0 ∨ v%2=1 := by omega
        rcases hv1 with h₁ | h₁ <;> simp [h₁] at hnodd hm1 <;> omega
      have hbg : b₀ ≤ b := Nat.le_of_mul_le_mul_left (by simpa [h₀,hb] using hge) hv
      have hdvd : 2*v ∣ n-m := by
        refine ⟨(b-b₀)/2,?_⟩
        rw [hb,h₀,←Nat.mul_sub]
        have he : b-b₀=((b-b₀)/2)*2 := by omega
        calc
          v*(b-b₀) = v*(((b-b₀)/2)*2) := congrArg (v*·) he
          _ = _ := by ring
      have hz := Nat.div_mul_cancel hdvd
      dsimp [f]; rw [Nat.mul_comm (2*v),hz]; omega
    have hmap : ∀ n ∈ B, f n ∈ Finset.range (L/v+1) := by
      intro n hn
      have hi := (mem_oddBlock.mp (Finset.mem_filter.mp hn).1).1
      have he := recover n hn
      rw [Finset.mem_range]
      suffices v*f n ≤ L by
        have := (Nat.le_div_iff_mul_le hv).2 (by simpa [Nat.mul_comm] using this : f n * v ≤ L)
        omega
      nlinarith [hm'.1.1,hi.2]
    have hin : Set.InjOn f B := by
      intro n hn z hz he
      have h1 := recover n hn
      have h2 := recover z hz
      rw [he] at h1
      omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmap hin
  · have h : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change B.card ≤ _
    simp [h]

theorem square_interval (c y L s : ℕ) (hy : y=c+2*L) (hs : 0 < s)
    (hlo : (s+2)^2≤y) : squareCount c y ≤ L/s+1 := by
  classical
  let S := (oddBlock c y).filter IsSquare
  let R := y.sqrt
  let f := fun n : ℕ => (R-n.sqrt)/2
  have hR : s ≤ R := Nat.le_sqrt.mpr (by nlinarith)
  have prop (n : ℕ) (hn : n ∈ S) : n.sqrt*n.sqrt=n ∧ n.sqrt%2=1 ∧ n.sqrt≤R := by
    obtain ⟨hh,⟨u,hu⟩⟩ := Finset.mem_filter.mp hn
    have ho := mem_oddBlock.mp hh
    have hrt : n.sqrt=u := by rw [hu,Nat.sqrt_eq]
    have hodd : u%2=1 := by
      have he := ho.2
      rw [hu,Nat.mul_mod] at he
      by_contra h
      have : u%2=0 := by omega
      simp [this] at he
    exact ⟨by rw [hrt,hu],by simpa [hrt] using hodd,Nat.sqrt_le_sqrt ho.1.2⟩
  have hmap : ∀ n ∈ S, f n ∈ Finset.range (L/s+1) := by
    intro n hn
    have h := prop n hn
    have hlo' := (mem_oddBlock.mp (Finset.mem_filter.mp hn).1).1
    have hR₂ : R*R ≤ y := Nat.sqrt_le y
    have hm := Nat.mul_le_mul_right (R-n.sqrt) hR
    have he : R = (R-n.sqrt)+n.sqrt := by omega
    have hd : 2*(f n) ≤ R-n.sqrt := by dsimp [f]; omega
    have hu := Nat.mul_le_mul_left s hd
    have hu' : f n*s ≤ L := by nlinarith [h.1]
    have := (Nat.le_div_iff_mul_le hs).mpr hu'
    simpa only [Finset.mem_range] using Nat.lt_succ_of_le this
  have hin : Set.InjOn f S := by
    intro n hn z hz he
    have hn' := prop n hn
    have hz' := prop z hz
    dsimp [f] at he
    have := show n.sqrt=z.sqrt by omega
    rw [←hn'.1,←hz'.1,this]
  simpa only [Finset.card_range,squareCount] using Finset.card_le_card_of_injOn f hmap hin

end A355

/- IntervalRoots -/
namespace A355

def roots (y k : ℕ) := (Finset.range y).filter (fun i => (2*i+3).Prime ∧ (2*i+3)^k ≤ y)

private theorem root_bound {s y h i : ℕ} (hy : y ≤ (s+3)^2) (hi : i ∈ roots y (2*h)) :
    (2*i+3)^h ≤ s+3 := by
  have hp := (Finset.mem_filter.mp hi).2.2
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [←pow_mul,Nat.mul_comm h 2]
  exact hp.trans hy

theorem roots_two {s y : ℕ} (hy : y ≤ (s+3)^2) : 3*(roots y 2).card ≤ s+6 := by
  let R := roots y 2
  let f := fun i : ℕ => i-i/3
  have hmod (i : ℕ) (hi : i ∈ R) : i=0 ∨ i%3≠0 := by
    by_contra! hh
    have hp := (Finset.mem_filter.mp hi).2.1
    have hd : 3 ∣ 2*i+3 := Nat.dvd_of_mod_eq_zero (by omega)
    have he := (Nat.dvd_prime hp).mp hd
    omega
  have map : Set.MapsTo f R (Finset.range (s/3+2)) := by
    intro i hi
    have h := root_bound (h:=1) hy hi
    rw [pow_one] at h
    change f i ∈ Finset.range _
    rw [Finset.mem_range]
    dsimp [f]; omega
  have inj : Set.InjOn f R := by
    intro i hi j hj he
    have h1 := hmod i hi
    have h2 := hmod j hj
    dsimp [f] at he; omega
  have hh := Finset.card_le_card_of_injOn f map inj
  rw [Finset.card_range] at hh
  change 3*R.card ≤ s+6
  omega

private theorem roots_scaled {s y h C : ℕ} (hy : y ≤ (s+3)^2) (hC : 0 < C)
    (hb : ∀ p : ℕ, p^h ≤ s+3 → C*p ≤ s) : 2*C*(roots y (2*h)).card ≤ s := by
  let K := s/(2*C)
  have hsub : roots y (2*h) ⊆ Finset.range K := by
    intro i hi
    have h := hb (2*i+3) (root_bound hy hi)
    have h' : (i+1)*(2*C) ≤ s := by nlinarith
    have hh := (Nat.le_div_iff_mul_le (show 0<2*C by omega)).mpr h'
    exact Finset.mem_range.mpr (by dsimp [K];omega)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_range] at hh
  have := Nat.mul_le_mul_left (2*C) hh
  exact this.trans (Nat.mul_div_le s (2*C))

theorem roots_four {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    50*(roots y 4).card ≤ s := by
  apply roots_scaled (h:=2) (C:=25) hy (by decide)
  intro p hp
  by_cases h : 40≤p
  · nlinarith [Nat.mul_le_mul_left p h]
  · omega

theorem roots_six {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    160*(roots y 6).card ≤ s := by
  apply roots_scaled (h:=3) (C:=80) hy (by decide)
  intro p hp
  by_cases h : 13≤p
  · have hb : 169 ≤ p^2 := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_ten {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    400*(roots y 10).card ≤ s := by
  apply roots_scaled (h:=5) (C:=200) hy (by decide)
  intro p hp
  by_cases h : 6≤p
  · have hb : 1296 ≤ p^4 := Nat.pow_le_pow_left h 4
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_four_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    30*(roots y 4).card ≤ s := by
  apply roots_scaled (h:=2) (C:=15) hy (by decide)
  intro p hp
  by_cases h : 17≤p
  · nlinarith [Nat.mul_le_mul_left p h]
  · omega

theorem roots_six_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    76*(roots y 6).card ≤ s := by
  apply roots_scaled (h:=3) (C:=38) hy (by decide)
  intro p hp
  by_cases h : 7≤p
  · have hb : 49 ≤ p^2 := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_ten_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    160*(roots y 10).card ≤ s := by
  apply roots_scaled (h:=5) (C:=80) hy (by decide)
  intro p hp
  by_cases h : 4≤p
  · have hb : 256 ≤ p^4 := Nat.pow_le_pow_left h 4
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

end A355

/- IntervalQ -/
namespace A355


private theorem reciprocal_sum (b : ℕ) :
    ∑ i ∈ Finset.range b, (1:ℚ)/((i+1)*(i+2)) = 1-1/(b+1) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem q_bound (c y L e : ℕ) (hy : y=c+2*L) :
    (4*(3:ℚ)^e)*((qCount c y (e+2):ℚ) - (roots y (e+2)).card) ≤ L := by
  classical
  let R := roots y (e+2)
  let F := fun i : ℕ => (oddBlock c y).filter (((2*i+3)^(e+2)) ∣ ·)
  have hsub : (oddBlock c y).filter (fun n => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p^(e+2) ∣ n)
        ⊆ R.biUnion F := by
    intro n hn
    obtain ⟨hb, p, hp, hp2, hdiv⟩ := Finset.mem_filter.mp hn
    have h1 := (Nat.mem_primeFactors.mp hp).1
    have h2 := h1.odd_of_ne_two hp2
    obtain ⟨j,hj⟩ := h2
    have h3 := h1.two_le
    let i := j-1
    have hid : 2*i+3=p := by dsimp [i]; omega
    have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
    have hpow := Nat.le_of_dvd (by omega : 0 < n) hdiv
    have hp' := Nat.le_of_dvd (by omega : 0 < n) (Nat.mem_primeFactors.mp hp).2.1
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [hid]; exact ⟨h1,by omega⟩⟩,
      Finset.mem_filter.mpr ⟨hb,by simpa only [hid] using hdiv⟩⟩
  have hcard : qCount c y (e+2) ≤ ∑ i ∈ R, (L/((2*i+3)^(e+2)) + 1) := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun i _ => odd_multiples_le c y L _ hy (by positivity))
  simp only [Finset.sum_add_distrib,Finset.sum_const, smul_eq_mul, mul_one] at hcard
  let g := fun i : ℕ => L / (2*i+3)^(e+2)
  have hdiv (i : ℕ) : (4*(3:ℚ)^e)*(g i : ℚ) ≤ (L:ℚ)/((i+1)*(i+2)) := by
    have hp : 4*(i+1)*(i+2)*3^e ≤ (2*i+3)^(e+2) := by
      rw [pow_add]
      have hbase : 4*(i+1)*(i+2) ≤ (2*i+3)^2 := by nlinarith
      simpa only [Nat.mul_comm ((2*i+3)^2)] using
        Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by omega : 3≤2*i+3) e)
    have hx := Nat.mul_le_mul_left (g i) hp
    have hle := hx.trans (Nat.div_mul_le_self L _)
    rw [le_div_iff₀ (by positivity)]
    suffices (4*3^e*(g i)*((i+1)*(i+2)) : ℕ) ≤ L by exact_mod_cast this
    calc
      _ = g i * (4*(i+1)*(i+2)*3^e) := by ac_rfl
      _ ≤ L := hle
  have hsum := Finset.sum_le_sum (s:=R) (fun i _ => hdiv i)
  rw [←Finset.mul_sum] at hsum
  have hrange := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ :
      R ⊆ Finset.range y) (f:=fun i : ℕ => (L:ℚ)/((i+1)*(i+2))) (by intros; positivity)
  have hrat : ∑ i ∈ Finset.range y, (L:ℚ)/((i+1)*(i+2)) ≤ L := by
    calc
      _ = (L:ℚ) * (∑ i ∈ Finset.range y, (1:ℚ)/((i+1)*(i+2))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
      _ ≤ _ := by
        rw [reciprocal_sum]
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hh := hsum.trans (hrange.trans hrat)
  have hcard' : (qCount c y (e+2):ℚ) ≤ (∑ i ∈ R, (g i:ℚ)) + R.card := by exact_mod_cast hcard
  change _ * (_ - (R.card:ℚ)) ≤ _
  exact (mul_le_mul_of_nonneg_left (by linarith : (qCount c y (e+2):ℚ)-R.card ≤ ∑ i ∈ R, (g i:ℚ))
    (by positivity)).trans hh

end A355

/- Interval -/
namespace A355

theorem interval_contra {s c y L : ℕ} (hs : 1000 ≤ s) (_hc : c%2=1)
    (hy : y=c+2*L) (hlo : (s+2)^2 ≤ y) (hhi : y ≤ (s+3)^2) (hL : 2*s ≤ L)
    (hcharge : L ≤ 30 + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       25*qCount c y 10 + 30*squareCount c y) : False := by
  have h₂ := q_bound c y L 0 hy
  have h₄ := q_bound c y L 2 hy
  have h₆ := q_bound c y L 4 hy
  have h₁₀ := q_bound c y L 8 hy
  norm_num at h₂ h₄ h₆ h₁₀
  have hr₂ := roots_two hhi
  have hr₄ := roots_four hhi hs
  have hr₆ := roots_six hhi hs
  have hr₁₀ := roots_ten hhi hs
  have hsq := square_interval c y L s hy (by omega) hlo
  have hsq' : 1000*squareCount c y ≤ L+1000 := by
    have h1 := Nat.mul_le_mul_left 1000 hsq
    have h2 := Nat.mul_le_mul_right (L/s) hs
    have h3 := Nat.div_mul_le_self L s
    rw [Nat.mul_comm (L/s) s] at h3
    omega
  have r2 : 3*((roots y 2).card : ℚ) ≤ (s:ℚ)+6 := by exact_mod_cast hr₂
  have r4 : 50*((roots y 4).card : ℚ) ≤ s := by exact_mod_cast hr₄
  have r6 : 160*((roots y 6).card : ℚ) ≤ s := by exact_mod_cast hr₆
  have r10 : 400*((roots y 10).card : ℚ) ≤ s := by exact_mod_cast hr₁₀
  have sq : 1000*(squareCount c y : ℚ) ≤ (L:ℚ)+1000 := by exact_mod_cast hsq'
  have sl : 2*(s:ℚ) ≤ L := by exact_mod_cast hL
  have sb : 1000 ≤ (s:ℚ) := by exact_mod_cast hs
  have ch : (L:ℚ) ≤ 30 + 2*(qCount c y 2:ℚ) + qCount c y 4 + 2*qCount c y 6 +
      25*qCount c y 10 + 30*squareCount c y := by exact_mod_cast hcharge
  linarith only [h₂,h₄,h₆,h₁₀,r2,r4,r6,r10,sq,sl,sb,ch]

theorem interval_contra_small {s c y L : ℕ} (hs : 250 ≤ s) (_hc : c%2=1)
    (hy : y=c+2*L) (hlo : (s+2)^2 ≤ y) (hhi : y ≤ (s+3)^2) (hL : 2*s ≤ L)
    (hcharge : L ≤ 9 + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       4*qCount c y 10 + 9*squareCount c y) : False := by
  have h₂ := q_bound c y L 0 hy
  have h₄ := q_bound c y L 2 hy
  have h₆ := q_bound c y L 4 hy
  have h₁₀ := q_bound c y L 8 hy
  norm_num at h₂ h₄ h₆ h₁₀
  have hr₂ := roots_two hhi
  have hr₄ := roots_four_small hhi hs
  have hr₆ := roots_six_small hhi hs
  have hr₁₀ := roots_ten_small hhi hs
  have hsq := square_interval c y L s hy (by omega) hlo
  have hsq' : 250*squareCount c y ≤ L+250 := by
    have h1 := Nat.mul_le_mul_left 250 hsq
    have h2 := Nat.mul_le_mul_right (L/s) hs
    have h3 := Nat.div_mul_le_self L s
    rw [Nat.mul_comm (L/s) s] at h3
    omega
  have r2 : 3*((roots y 2).card : ℚ) ≤ (s:ℚ)+6 := by exact_mod_cast hr₂
  have r4 : 30*((roots y 4).card : ℚ) ≤ s := by exact_mod_cast hr₄
  have r6 : 76*((roots y 6).card : ℚ) ≤ s := by exact_mod_cast hr₆
  have r10 : 160*((roots y 10).card : ℚ) ≤ s := by exact_mod_cast hr₁₀
  have sq : 250*(squareCount c y : ℚ) ≤ (L:ℚ)+250 := by exact_mod_cast hsq'
  have sl : 2*(s:ℚ) ≤ L := by exact_mod_cast hL
  have sb : 250 ≤ (s:ℚ) := by exact_mod_cast hs
  have ch : (L:ℚ) ≤ 9 + 2*(qCount c y 2:ℚ) + qCount c y 4 + 2*qCount c y 6 +
      4*qCount c y 10 + 9*squareCount c y := by exact_mod_cast hcharge
  linarith only [h₂,h₄,h₆,h₁₀,r2,r4,r6,r10,sq,sl,sb,ch]

end A355

/- Bootstrap355 -/
namespace A355
noncomputable section
open Finset OMA.S_oeis_a355269

def seenEven (t : ℕ) : Finset ℕ := ((range (t+1)).filter (fun i => Even (b i))).image b

theorem seenEven_card (t : ℕ) : (seenEven t).card = ∑ i ∈ range (t+1), evenBit (b i) := by
  rw [seenEven, card_image_of_injective _ s_inj]
  simp [evenBit, sum_boole]

theorem square_root (x : ℕ) (h : IsSquare x) : x.sqrt*x.sqrt=x := by
  obtain ⟨r,rfl⟩ := h
  simp [Nat.sqrt_eq]

theorem even_budget (t s : ℕ) (h : Hyp)
    (bounded : ∀ i ≤ t, ¬ Even (b i) → b i < (s+2)^2) :
    (seenEven t).card ≤ 2*(s+2) := by
  classical
  have hh := evens_le_squares h t
  let I := (range (t+1)).filter (fun i => ¬ Even (b i) ∧ IsSquare (b i))
  have cnt : (∑ i ∈ range (t+1), oddSquare (b i)) = I.card := by simp [I,oddSquare,sum_boole]
  have le := card_le_card_of_injOn (s:=I) (t:=range (s+2)) (fun i => (b i).sqrt) ?_ ?_
  · rw [seenEven_card]
    rw [cnt] at hh
    simp only [card_range] at le
    omega
  · intro i hi
    obtain ⟨hi,ho,hs⟩ := mem_filter.mp hi
    have ht := mem_range.mp hi
    exact mem_range.mpr (Nat.sqrt_lt'.mpr (bounded i (by omega) ho))
  · intro i hi j hj eq
    obtain ⟨_,_,hi⟩ := mem_filter.mp hi
    obtain ⟨_,_,hj⟩ := mem_filter.mp hj
    apply s_inj
    change (b i).sqrt=(b j).sqrt at eq
    calc b i = (b i).sqrt*(b i).sqrt := (square_root _ hi).symm
         _ = (b j).sqrt*(b j).sqrt := by rw [eq]
         _ = b j := square_root _ hj

theorem even_bound (i K N : ℕ) (prof : profile N K) (hb : (oddFactors (b i).divisors.card).card ≤ K)
    (he : Even (b (i+1))) : b (i+1) ≤ 2*N*((seenEven i).card+1) := by
  classical
  have hd : (b i).divisors.card ≠ 0 := (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (s_pos i).ne'⟩).ne'
  have hodd := odd_count_of_square (s_pos i).ne' (needs_square he)
  have found (k : ℕ) : ∃ j < N, (N*k+1+j).Coprime (b i).divisors.card := by
    simpa using gap (start:=N*k+1) (stride:=1) hd prof hb (by simp) (fun _ _ H => hodd H.1)
  choose off ho hc using found
  let E := (seenEven i).card
  by_contra! hlarge
  have hh := card_le_card_of_injOn (s:=range (E+1)) (t:=seenEven i)
    (fun k => 2*(N*k+1+off k)) ?_ ?_
  · simp [E] at hh
  · intro k hk
    have hk' := mem_range.mp hk
    have hU : N*k+1+off k ≤ N*(E+1) := by
      have hh := Nat.mul_le_mul_left N (show k+1 ≤ E+1 by omega)
      have ho' := ho k
      rw [Nat.mul_add] at hh
      omega
    have hdvd : Nat.Coprime 2 (b i).divisors.card := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
    have hcop := (Nat.coprime_mul_iff_left).mpr ⟨hdvd,hc k⟩
    have hm : 2*(N*k+1+off k) ∈ terms i := by
      by_contra unm
      have he' := s_le (by positivity) unm hcop
      change b (i+1) ≤ _ at he'
      dsimp [E] at hU
      nlinarith
    obtain ⟨l,hl,hl'⟩ := mem_terms.mp hm
    change b l = _ at hl'
    apply mem_image.mpr
    exact ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [hl']; exact even_two_mul _⟩,hl'⟩
  · intro k _ l _ eq
    change 2*(N*k+1+off k)=2*(N*l+1+off l) at eq
    have aux (a b : ℕ) (hlt : a < b) : N*a+1+off a < N*b+1+off b := by
      have hb' := Nat.mul_le_mul_left N (show a+1 ≤ b by omega)
      rw [Nat.mul_add] at hb'
      have ho' := ho a
      omega
    rcases lt_trichotomy k l with h | h | h
    · have := aux _ _ h; omega
    · exact h
    · have := aux _ _ h; omega

theorem within_limit (s T : ℕ) (hs : s ≤ 1255515) (h : Hyp)
    (lim : ∀ i ≤ T, ¬ Even (b i) → b i < (s+2)^2) :
    ∀ i ≤ T, b i ≤ 3200000000000 := by
  intro i hi
  induction i with
  | zero => simp [b,s_zero]
  | succ i ih =>
    by_cases he : Even (b (i+1))
    · have hi' := ih (by omega)
      have hdiv := divisor_count_bound (B:=2000000) (n:=b i) (by omega)
      have hK := count_odd_factors (d := (b i).divisors.card) (by omega)
      have hv := even_bound i 6 30 (by unfold profile; decide) hK he
      have hc := even_budget i s h (fun k hk => lim k (by omega))
      omega
    · have hh := lim _ hi he
      have hb := Nat.pow_le_pow_left hs 2
      nlinarith

end
end A355

/- Record355 -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

def oddRank (x : ℕ) : ℕ := if Even x then 0 else (x+1)/2

def record : ℕ → ℕ
  | 0 => 1
  | t+1 => max (record t) (oddRank (b (t+1)))

theorem rank_le {i t : ℕ} (hi : i ≤ t) : oddRank (b i) ≤ record t := by
  induction t with
  | zero =>
    have hz : i=0 := by omega
    subst i
    decide
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hi with h|rfl
    · exact (ih h).trans (le_max_left ..)
    · exact le_max_right ..

def Clean (t : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ record t → ∃ i ≤ t, b i = 2*k-1

theorem first_clean : Clean 0 := by
  intro k hk hl
  change k ≤ 1 at hl
  have : k=1 := by omega
  exact ⟨0,le_rfl, by simp [this,b,s_zero]⟩

theorem dpos (i : ℕ) : (b i).divisors.card ≠ 0 :=
  (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (s_pos i).ne'⟩).ne'

theorem odd_rank_growth (i N K : ℕ) (prof : profile N K)
    (hb : (oddFactors (b i).divisors.card).card ≤ K) :
    record (i+1) ≤ record i + N := by
  let r := record i
  have hc : ∀ p ∈ oddFactors (b i).divisors.card, p.Coprime 2 := by
    intro p hp
    obtain ⟨hp',hn⟩ := oddFactors_prime hp
    exact Nat.coprime_primes hp' Nat.prime_two |>.2 hn
  obtain ⟨u,hu,hg⟩ := gap (start:=2*r+1) (stride:=2) (dpos i) prof hb hc (by omega)
  have hu' : 2*r+1+2*u ∉ terms i := by
    intro h
    obtain ⟨j,hj,hj'⟩ := mem_terms.mp h
    change b j = _ at hj'
    have hR := rank_le hj
    unfold oddRank at hR
    rw [hj',if_neg (by rw [even_iff_two_dvd]; omega)] at hR
    change _ ≤ r at hR
    omega
  have hle := s_le (by positivity) hu' hg
  change b (i+1) ≤ _ at hle
  change max r (oddRank (b (i+1))) ≤ r+N
  simp only [max_le_iff, Nat.le_add_right, true_and,oddRank]
  split <;> omega

theorem still_on_hole (i : ℕ) (hn : ¬Clean i)
    (hb : (oddFactors (b i).divisors.card).card = 0) : record (i+1) = record i := by
  unfold Clean at hn
  push Not at hn
  obtain ⟨k,hk,hR,hm⟩ := hn
  have hfree : 2*k-1 ∉ terms i := by
    rintro hh
    obtain ⟨j,hj,he⟩ := mem_terms.mp hh
    exact hm j hj he
  have hcop : (2*k-1).Coprime (b i).divisors.card := by
    by_contra h
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hne : p≠2 := by rintro rfl; omega
    have hmem : p ∈ oddFactors (b i).divisors.card := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,h2,dpos i⟩⟩
    have hpos := card_pos.mpr ⟨p,hmem⟩
    omega
  have hl := s_le (by omega) hfree hcop
  change b (i+1) ≤ _ at hl
  change max (record i) (oddRank (b (i+1))) = record i
  apply max_eq_left
  unfold oddRank
  split <;> omega

end
end A355

/- Charge355 -/
namespace A355
open Finset OMA.S_oeis_a355269
noncomputable section

def hit (x k : ℕ) : Prop := ∃ p ∈ x.primeFactors, p ≠ 2 ∧ p^k ∣ x

def weight (J x : ℕ) : ℕ := by
  classical exact if Even x then 0 else
    (if hit x 2 then 2 else 0) + (if hit x 4 then 1 else 0) +
    (if hit x 6 then 2 else 0) + (if hit x 10 then J-5 else 0) +
    (if IsSquare x then J else 0)

def debt (J i : ℕ) : ℕ := if Even (b i) then J else 0

theorem hit_down {x k l : ℕ} (h : hit x k) (hk : l ≤ k) : hit x l := by
  obtain ⟨p,hp,hn,hv⟩ := h
  exact ⟨p,hp,hn,(pow_dvd_pow p hk).trans hv⟩

theorem no_power {x k : ℕ} (hx : ¬Even x) (h : ¬hit x k) :
    ∀ p ∈ x.primeFactors, ¬p^k ∣ x := by
  intro p hp hv
  refine h ⟨p,hp,?_,hv⟩
  intro eq
  subst p
  exact hx (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

theorem step_charge (i J K : ℕ) (hJ : 5 ≤ J) (prof : profile J K) (h : Hyp)
    (hu : (oddFactors (b i).divisors.card).card ≤ K) (dirty : ¬ Clean i) :
    record (i+1) + debt J (i+1) ≤ record i + debt J i + weight J (b i) := by
  classical
  have maxStep := odd_rank_growth i J K prof hu
  by_cases next : Even (b (i+1))
  · have eq : record (i+1) = record i := by simp [record,oddRank,next]
    rw [eq]
    have hs := needs_square next
    by_cases cur : Even (b i) <;> simp [debt,weight,next,cur,hs] <;> omega
  · by_cases cur : Even (b i)
    · simpa [debt,next,cur,weight] using maxStep
    have hns : ¬IsSquare (b i) := fun e => next (h.1 i e)
    simp only [debt,if_neg next,if_neg cur,add_zero,weight,if_neg hns]
    have bound {k C : ℕ} (hs : (k,C) ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)))
        (nh : ¬hit (b i) k) : (oddFactors (b i).divisors.card).card ≤ C :=
      count_threshold (s_pos i).ne' hs (no_power cur nh)
    by_cases h10 : hit (b i) 10
    · have h2 := hit_down h10 (by decide : 2 ≤ 10)
      have h4 := hit_down h10 (by decide : 4 ≤ 10)
      have h6 := hit_down h10 (by decide : 6 ≤ 10)
      simp only [if_pos h10,if_pos h2,if_pos h4,if_pos h6]
      omega
    · simp only [if_neg h10,add_zero]
      by_cases h6 : hit (b i) 6
      · have max5 := odd_rank_growth i 5 3 (by unfold profile; decide) (bound (by decide) h10)
        simp [h6,hit_down h6 (by decide : 4 ≤ 6),hit_down h6 (by decide : 2 ≤ 6)]
        omega
      · simp only [if_neg h6,add_zero]
        by_cases h4 : hit (b i) 4
        · have max3 := odd_rank_growth i 3 2 (by unfold profile; decide) (bound (by decide) h6)
          simp [h4,hit_down h4 (by decide : 2 ≤ 4)]
          omega
        · simp only [if_neg h4,add_zero]
          by_cases h2 : hit (b i) 2
          · simpa [h2] using odd_rank_growth i 2 1 (by unfold profile; decide) (bound (by decide) h4)
          · have hz := bound (C:=0) (by decide) h2
            simp [h2,still_on_hole i dirty (by omega)]

end
end A355

/- Window355 -/
open OMA.S_oeis_a355269 Finset

namespace A355
noncomputable section

theorem charge_interval (i t J K : ℕ) (hJ : 5 ≤ J) (prof : profile J K) (h : Hyp) (hit' : i ≤ t)
    (fac : ∀ k, i ≤ k → k < t → (oddFactors (b k).divisors.card).card ≤ K)
    (hc : ∀ k, i ≤ k → k < t → ¬ Clean k) :
    record t + debt J t ≤ record i + debt J i + ∑ k ∈ Ico i t, weight J (b k) := by
  induction t,hit' using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have here := step_charge t J K hJ prof h (fac _ ht (by omega)) (hc _ ht (by omega))
    have before := ih (fun k hk hl => fac k hk (by omega)) (fun k hk hl => hc k hk (by omega))
    rw [sum_Ico_succ_top ht]
    omega

theorem block_weight (J c y : ℕ) :
    ∑ x ∈ oddBlock c y, weight J x =
      2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 + (J-5)*qCount c y 10 + J*squareCount c y := by
  classical
  have hh : ∀ x ∈ oddBlock c y, ¬Even x := by
    intro x hx he
    have hm := (mem_filter.mp hx).2
    change x%2=1 at hm
    have := he.two_dvd
    omega
  have expand : (∑ x ∈ oddBlock c y, weight J x) =
      ∑ x ∈ oddBlock c y, ((if hit x 2 then 2 else 0) + (if hit x 4 then 1 else 0) +
        (if hit x 6 then 2 else 0) + (if hit x 10 then J-5 else 0) + (if IsSquare x then J else 0)) :=
    sum_congr rfl (fun x hx => by simp [weight,hh x hx])
  rw [expand]
  simp only [Finset.sum_add_distrib]
  simp [Finset.sum_boole, Finset.sum_ite, hit, qCount, squareCount, mul_comm]

theorem total_weight_le {i t c y : ℕ} (J : ℕ)
    (hv : ∀ k, i ≤ k → k < t → ¬ Even (b k) → b k ∈ oddBlock c y) :
    ∑ k ∈ Ico i t, weight J (b k) ≤ ∑ x ∈ oddBlock c y, weight J x := by
  classical
  let F := (Ico i t).filter fun k => ¬Even (b k)
  have filt : (∑ k ∈ Ico i t, weight J (b k)) = ∑ k ∈ F, weight J (b k) := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk hn
    have he : Even (b k) := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hk,h⟩)
    simp [weight,he]
  have hi : (F.image b) ⊆ oddBlock c y := by
    rintro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,he⟩ := mem_filter.mp hk
    exact hv k (mem_Ico.mp hr).1 (mem_Ico.mp hr).2 he
  rw [filt, ← sum_image s_inj.injOn]
  exact sum_le_sum_of_subset hi

end
end A355

/- Order355 -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

theorem record_pos (t : ℕ) : 1 ≤ record t := (rank_le (i:=0) (Nat.zero_le t) : _)

theorem record_at (t : ℕ) : ∃ i ≤ t, oddRank (b i) = record t := by
  induction t with
  | zero => exact ⟨0,le_rfl,by decide⟩
  | succ t ih =>
    rcases le_total (record t) (oddRank (b (t+1))) with h|h
    · exact ⟨_,le_rfl,(max_eq_right h).symm⟩
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,he.trans (max_eq_left h).symm⟩

theorem last_clean (t : ℕ) : ∃ g ≤ t, Clean g ∧ ∀ k, g < k → k ≤ t → ¬ Clean k := by
  induction t with
  | zero => exact ⟨0,le_rfl,first_clean,by omega⟩
  | succ t ih =>
    by_cases hh : Clean (t+1)
    · exact ⟨_,le_rfl,hh,by omega⟩
    · obtain ⟨g,hg,hc,hm⟩ := ih
      exact ⟨g,by omega,hc,fun k hk hl => by rcases Nat.le_succ_iff.mp hl with hh'|rfl; exact hm _ hk hh'; exact hh⟩

theorem cannot_overtake {s T J K : ℕ} (hs : 250 ≤ s) (hsodd : Odd s)
    (hJ : 5 ≤ J) (hJ' : J ≤ 30) (prof : profile J K) (h : Hyp)
    (hi : (s+2)^2 ≤ b T) (hoT : ¬Even (b T))
    (hpre : ∀ k < T, ¬Even (b k) → b k < (s+2)^2)
    (hh : ∀ k ≤ T, b k ≠ s^2)
    (fac : ∀ k < T, (oddFactors (b k).divisors.card).card ≤ K)
    (exclude : ∀ c y L : ℕ, c%2=1 → y=c+2*L → (s+2)^2≤y → y≤(s+3)^2 →
       2*s≤L → L ≤ J + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       (J-5)*qCount c y 10 + J*squareCount c y → False) : False := by
  have max_earlier (i : ℕ) (ht : i < T) : 2*record i-1 < (s+2)^2 := by
    obtain ⟨j,hj,hrec⟩ := record_at i
    have hp := record_pos i
    by_cases he : Even (b j)
    · simp [oddRank,he] at hrec; omega
    · simp [oddRank,he] at hrec
      have hodd : ¬2 ∣ b j := fun h => he (even_iff_two_dvd.mpr h)
      have hb := hpre j (by omega) he
      omega
  have htpos : 0 < T := by
    by_contra! hh'
    obtain rfl : T=0 := by omega
    change _ ≤ 1 at hi
    nlinarith
  have heT : 2*record T-1 = b T := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hr := max_earlier m (by omega)
    have hp := record_pos m
    change (s+2)^2 ≤ b (m+1) at hi
    have hodd : (b (m+1))%2=1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hoT)
    rw [record,oddRank,if_neg hoT]
    change 2*max (record m) ((b (m+1)+1)/2)-1 = b (m+1)
    omega
  have hupp : b T ≤ (s+3)^2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hr := max_earlier m (by omega)
    have hg := odd_rank_growth m J K prof (fac m (by omega))
    have hp := record_pos m
    change 2*record (m+1)-1=b (m+1) at heT
    change b (m+1) ≤ (s+3)^2
    have hp' := record_pos (m+1)
    have pre : 2*record m < (s+2)^2+1 := by omega
    have endv : b (m+1)+1=2*record (m+1) := by omega
    have bound : b (m+1) ≤ (s+2)^2 + 2*J := by omega
    nlinarith only [bound,hs,hJ']
  obtain ⟨g,hg,clean,last⟩ := last_clean T
  let c := 2*record g-1
  have cg : c%2=1 := by dsimp [c]; have := record_pos g; omega
  have hsq : ¬Even (s^2) := Nat.not_even_iff_odd.mpr hsodd.pow
  have hsqmod : ¬2 ∣ s^2 := fun h => hsq (even_iff_two_dvd.mpr h)
  have clow : c < s^2 := by
    by_contra! bad
    have hhpos : 0 < s^2 := by positivity
    have hr := record_pos g
    obtain ⟨i,he,hi'⟩ := clean ((s^2+1)/2) (by omega) (by dsimp [c] at bad; omega)
    exact hh i (by omega) (hi'.trans (by omega))
  have glt : g < T := by
    by_contra! bad
    have gt : g=T := by omega
    dsimp [c] at clow
    rw [gt,heT] at clow
    nlinarith
  have dirty := last (g+1) (by omega) (by omega)
  have go : ¬Even (b (g+1)) := by
    intro even
    apply dirty
    intro k hk hr
    simp [record,oddRank,even] at hr
    obtain ⟨i,hi',he⟩ := clean k hk hr
    exact ⟨i,by omega,he⟩
  have inwin : ∀ i, g+1 ≤ i → i < T → ¬Even (b i) → b i ∈ oddBlock c (b T) := by
    intro i hi' hit odd
    have hmod : ¬2 ∣ b i := fun h => odd (even_iff_two_dvd.mpr h)
    have hlt := hpre i hit odd
    have hpos := s_pos i
    change 0 < b i at hpos
    have hgt : c < b i := by
      by_contra! bad
      obtain ⟨k,hk,he⟩ := clean ((b i+1)/2) (by omega) (by dsimp [c] at bad; omega)
      have eq : k=i := s_inj (he.trans (by omega) : b k = b i)
      omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,by omega⟩,by omega⟩
  have acc := charge_interval (g+1) T J K hJ prof h (by omega)
    (fun k _ hk => fac k hk) (fun k hk ht => last k (by omega) (by omega))
  have first := odd_rank_growth g J K prof (fac _ glt)
  have cost := total_weight_le J inwin
  rw [block_weight] at cost
  simp [debt,go,hoT] at acc
  let L := record T - record g
  have hrT := record_pos T
  have hrg := record_pos g
  have xy : b T = c + 2*L := by
    dsimp [L,c]
    dsimp [c] at clow
    have := Nat.pow_le_pow_left (show s ≤ s+2 by omega) 2
    omega
  apply exclude c (b T) L cg xy hi hupp
  · nlinarith
  · dsimp [L]; omega

end
end A355

/- Separate355 -/
namespace A355
open OMA.S_oeis_a355269
noncomputable section

theorem no_first_crossing {s T : ℕ} (hs : 250 ≤ s) (hcap : s ≤ 1255515) (ho : Odd s) (h : Hyp)
    (hi : (s+2)^2 ≤ b T) (hT : ¬ Even (b T))
    (prior : ∀ k < T, ¬ Even (b k) → b k < (s+2)^2)
    (hole : ∀ k ≤ T, b k ≠ s^2) : False := by
  have bnd (i : ℕ) (hti : i < T) : b i ≤ 3200000000000 :=
    within_limit s i hcap h (fun k hk => prior k (by omega)) i le_rfl
  have bigfac (k : ℕ) (hk : k < T) : (oddFactors (b k).divisors.card).card ≤ 6 := by
    have hl := bnd k hk
    have hd := divisor_count_bound (n:=b k) (B:=2000000) (by omega)
    exact count_odd_factors (by omega)
  by_cases large : 1000 ≤ s
  · exact cannot_overtake hs ho (J:=30) (K:=6) (by decide) (by decide) (by unfold profile; decide)
      h hi hT prior hole bigfac (fun _ _ _ => interval_contra large)
  · have smallfac (k : ℕ) (hk : k < T) : (oddFactors (b k).divisors.card).card ≤ 4 := by
      have smallValue : b k ≤ 4000000 := by
        by_cases he : Even (b k)
        · cases k with
          | zero => decide
          | succ k =>
            have he' := even_bound k 6 30 (by unfold profile; decide) (bigfac k (by omega)) he
            have hec := even_budget k s h (fun j hj => prior j (by omega))
            omega
        · have hv := prior k hk he
          have hsq := Nat.pow_le_pow_left (show s+2 ≤ 1002 by omega) 2
          omega
      have hd := divisor_count_bound (n:=b k) (B:=2000) (by omega)
      exact count_four_factors (by omega)
    exact cannot_overtake hs ho (J:=9) (K:=4) (by decide) (by decide) (by unfold profile; decide)
      h hi hT prior hole smallfac (fun _ _ _ => interval_contra_small hs)

theorem large_separated {s r i j : ℕ} (hs : 250 ≤ s) (hcap : s ≤ 1255515)
    (ho : Odd s) (hr : Odd r) (hlt : s < r) (h : Hyp)
    (hi : b i = s^2) (hj : b j = r^2) : i < j := by
  classical
  by_contra! wrong
  have hgap : s+2 ≤ r := by obtain ⟨u,hu⟩:=ho; obtain ⟨v,hv⟩:=hr; omega
  have hsq := Nat.pow_le_pow_left hgap 2
  let P := fun k => ¬ Even (b k) ∧ (s+2)^2 ≤ b k
  have hjP : P j := by
    change ¬Even (b j) ∧ (s+2)^2 ≤ b j
    rw [hj]
    exact ⟨Nat.not_even_iff_odd.mpr hr.pow,hsq⟩
  have existsP : ∃k,P k := ⟨j,hjP⟩
  let T := Nat.find existsP
  have ht : P T := Nat.find_spec existsP
  have htj : T ≤ j := Nat.find_min' existsP hjP
  apply no_first_crossing hs hcap ho h ht.2 ht.1
  · intro k hk hn
    have := Nat.find_min existsP hk
    exact lt_of_not_ge (fun he => this ⟨hn,he⟩)
  · intro k hk he
    have eq : k=i := s_inj (he.trans hi.symm)
    obtain rfl : k=T := by omega
    have hb := ht.2
    rw [he] at hb
    nlinarith

end
end A355

/- EventOrder355 -/
namespace A355
open OMA.S_oeis_a355269
noncomputable section

def covers : Prop := ∀ v : ℕ, 0 < v → ∃ n : ℕ, b n = v

def idx (v : ℕ) : ℕ := by
  classical exact if hv : ∃ n, b n=v then Nat.find hv else 0

theorem at_idx {v : ℕ} (cov : covers) (hp : 0 < v) : b (idx v)=v := by
  classical
  simp only [idx,dif_pos (cov _ hp)]
  exact Nat.find_spec (cov _ hp)

theorem idx_of {i v : ℕ} (e : b i=v) : idx v=i := by
  classical
  have h : ∃ n,b n = v := ⟨i,e⟩
  exact s_inj ((show b (idx v)=v by simp only [idx,dif_pos h]; exact Nat.find_spec h).trans e.symm)

def separated : Prop := ∀ s r i j : ℕ, Odd s → s ≤ 1255515 → Odd r → s < r →
    b i=s^2 → b j=r^2 → i < j

theorem idx_step (so : separated) (cov : covers) {u : ℕ} (hu : Odd u) (cap : u ≤ 1255515) :
    idx (u^2) < idx ((u+2)^2) := by
  have hu' : 0 < u := by obtain ⟨k,hk⟩:=hu; omega
  exact so u (u+2) _ _ hu cap (hu.add_even (by decide)) (by omega)
    (at_idx cov (by positivity)) (at_idx cov (by positivity))

theorem between_sq (so : separated) (cov : covers) {u j : ℕ} (hu : Odd u) (cap : u+2 ≤ 1255515)
    (hl : idx (u^2) < j) (hr : j < idx ((u+2)^2)) (hs : IsSquare (b j)) :
    Even (b j) := by
  by_contra hodd
  obtain ⟨r,hv⟩ := hs
  have hr0 : Odd r := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact hodd (hv ▸ he.mul_right _)
  have hrv : b j = r^2 := by simpa [pow_two] using hv
  have h0 : 0 < u := by obtain ⟨k,hk⟩:=hu; omega
  rcases lt_trichotomy r u with h|he|h
  · have hlt := so r u j _ hr0 (by omega) hu h hrv (at_idx cov (by positivity))
    omega
  · subst r
    have := idx_of hrv
    omega
  · have hle : u+2 ≤ r := by obtain ⟨a,ha⟩:=hu; obtain ⟨c,hc⟩:=hr0; omega
    rcases lt_or_eq_of_le hle with hl'|eq
    · have hlt := so (u+2) r _ j (hu.add_even (by decide)) cap hr0 hl' (at_idx cov (by positivity)) hrv
      omega
    · subst r
      have := idx_of hrv
      omega

theorem after_nonsquare (so : separated) (cov : covers) {u i : ℕ} (hu : Odd u) (cap : u+2 ≤ 1255515)
    (hl : idx (u^2) ≤ i) (hr : i < idx ((u+2)^2)) (he : Even (b (i+1)))
    (hn : ¬ IsSquare (b (i+1))) :
    i+1 < idx ((u+2)^2) ∧ ∀ k, i+1 < k → k ≤ idx ((u+2)^2) → ¬ Even (b k) := by
  have atnext : b (idx ((u+2)^2))=(u+2)^2 := at_idx cov (by positivity)
  have hlt : i+1 < idx ((u+2)^2) := by
    by_contra! hh
    have eq : i+1=idx ((u+2)^2) := by omega
    exact hn ⟨u+2, by rw [eq,atnext,pow_two]⟩
  refine ⟨hlt,?_⟩
  intro k hk hk' even
  have aux : ∀ d, i+1+(d+1) ≤ idx ((u+2)^2) → ¬ Even (b (i+1+(d+1))) := by
    intro d
    induction d with
    | zero => intro _ he'; exact hn (needs_square he')
    | succ d ih =>
      intro hcap he'
      have hs : IsSquare (b (i+1+(d+1))) := needs_square he'
      exact ih (by omega) (between_sq so cov hu cap (by omega) (by omega) hs)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ k by omega)
  apply aux d (by omega)
  rwa [show i+1+(d+1)=k by omega]

end
end A355

/- EventTerms355 -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

def usedAt (n : ℕ) : Set ℕ := {z | 0 < z ∧ ∃ i ≤ n, b i=2*z}

theorem usedAt_zero : usedAt 0 = ∅ := by
  ext z
  simp [usedAt,b,s_zero]
  omega

theorem usedAt_succ {i z : ℕ} (hz : 0 < z) (he : b (i+1)=2*z) : usedAt (i+1)=insert z (usedAt i) := by
  ext x
  simp only [usedAt, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx,k,hk,hk'⟩
    rcases Nat.le_succ_iff.mp hk with h'|rfl
    · exact Or.inr ⟨hx,k,h',hk'⟩
    · left
      have eq : 2*x=2*z := hk'.symm.trans he
      omega
  · rintro (rfl|⟨hx,k,hk,e⟩)
    · exact ⟨hz,i+1,le_rfl,he⟩
    · exact ⟨hx,k,by omega,e⟩

theorem usedAt_between {i j : ℕ} (h : i ≤ j) (none : ∀ k, i < k → k≤j → ¬ Even (b k)) :
    usedAt j = usedAt i := by
  ext z
  constructor
  · rintro ⟨hz,k,hk,he⟩
    refine ⟨hz,k,?_,he⟩
    by_contra! lt
    exact none k lt hk (he ▸ even_two_mul _)
  · rintro ⟨hz,k,hk,he⟩
    exact ⟨hz,k,hk.trans h,he⟩

theorem usedCount_between {i j : ℕ} (h : i ≤ j) (none : ∀ k, i < k → k≤j → ¬ Even (b k)) :
    (seenEven j).card=(seenEven i).card := by
  have eq : (range (j+1)).filter (fun k => Even (b k)) = (range (i+1)).filter (fun k => Even (b k)) := by
    ext k
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h',hk⟩
      refine ⟨?_,hk⟩
      by_contra! bad
      exact none k (by omega) (by omega) hk
    · rintro ⟨hk,he⟩
      exact ⟨by omega,he⟩
  simp only [seenEven,eq]

theorem usedCount_succ (i : ℕ) : (seenEven (i+1)).card ≤ (seenEven i).card+1 := by
  rw [seenEven_card,seenEven_card,sum_range_succ]
  unfold evenBit
  split <;> omega

theorem actual_least_half {i : ℕ} (h : Hyp) (hs : IsSquare (b i)) :
    ∃ z, b (i+1)=2*z ∧ IsLeast {x | 0 < x ∧ x ∉ usedAt i ∧ x.Coprime (b i).divisors.card} z := by
  have he := (h.1 i hs).two_dvd
  obtain ⟨z,hz⟩ := he
  refine ⟨z,hz,?_,?_⟩
  · have hpos := s_pos (i+1)
    change 0 < b (i+1) at hpos
    refine ⟨by omega,?_,?_⟩
    · rintro ⟨_,k,hk,hk'⟩
      have heq : k=i+1 := s_inj (hk'.trans hz.symm)
      omega
    · have hc := successor_coprime i
      rw [hz,Nat.coprime_mul_iff_left] at hc
      exact hc.2
  · intro x hx
    obtain ⟨hx,hm,hc⟩ := hx
    have htwo := Nat.prime_two.coprime_iff_not_dvd.mpr (odd_count_of_square (s_pos i).ne' hs)
    have free : 2*x ∉ terms i := by
      rintro hh
      exact hm ⟨hx,mem_terms.mp hh⟩
    have hle := s_le (m:=2*x) (by positivity) free (Nat.coprime_mul_iff_left.mpr ⟨htwo,hc⟩)
    change b (i+1) ≤ 2*x at hle
    omega

end
end A355

/- Real355 -/
namespace A355
open OMA.S_oeis_a355269

def Rep (u r : ℕ) (U : Set ℕ) : Prop :=
  Odd u ∧ 0 < r ∧ ∃ i, b i=r^2 ∧ idx (u^2) ≤ i ∧ i < idx ((u+2)^2) ∧ usedAt i=U

theorem initial_rep (cov : covers) (so : separated) : Rep 1 1 ∅ := by
  have e : b 0=1^2 := rfl
  refine ⟨by decide,by decide,0,e,(idx_of e).le,?_,usedAt_zero⟩
  have hh := idx_step so cov (u:=1) (by decide) (by decide)
  rwa [idx_of e] at hh

theorem half_value {i r z : ℕ} {U : Set ℕ} (h : Hyp) (hi : b i=r^2) (hu : usedAt i=U)
    (hmin : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z) :
    b (i+1)=2*z := by
  obtain ⟨w,hw,hm⟩ := actual_least_half h (i:=i) ⟨r,hi.trans (pow_two _)⟩
  rw [hi,hu] at hm
  exact hw.trans (congrArg (2*·) (hm.unique hmin))

theorem advance_rep {u r u' r' z : ℕ} {U U' : Set ℕ}
    (cov : covers) (so : separated) (h : Hyp) (re : Rep u r U)
    (limit : u' ≤ 1255515)
    (least : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z)
    (used : U'=insert z U)
    (o : u' = if (2*z).sqrt*(2*z).sqrt=2*z then u else u+2)
    (rval : r' = if (2*z).sqrt*(2*z).sqrt=2*z then (2*z).sqrt else u+2) :
    Rep u' r' U' := by
  obtain ⟨odd,_,i,hi,hl,hr,hU⟩ := re
  have value := half_value h hi hU least
  have hused := usedAt_succ least.1.1 value
  rw [hU,←used] at hused
  have posz := least.1.1
  by_cases square : (2*z).sqrt*(2*z).sqrt=2*z
  · rw [if_pos square] at o rval
    subst u' r'
    have hpos : 0 < (2*z).sqrt := Nat.sqrt_pos.mpr (by omega)
    refine ⟨odd,hpos,i+1,?_,by omega,?_,hused⟩
    · rw [value,pow_two,square]
    · by_contra! bad
      have eq : i+1=idx ((u+2)^2) := by omega
      have hnext : b (i+1)=(u+2)^2 := eq ▸ at_idx cov (by positivity)
      have hodd := (odd.add_even (by decide : Even (2:ℕ))).pow (n:=2)
      have heven : Even (b (i+1)) := value ▸ even_two_mul _
      rw [hnext] at heven
      exact (Nat.not_even_iff_odd.mpr hodd) heven
  · rw [if_neg square] at o rval
    subst u' r'
    have he : Even (b (i+1)) := value ▸ even_two_mul _
    have ns : ¬ IsSquare (b (i+1)) := fun sq => square (by simpa [value] using square_root _ sq)
    obtain ⟨hj,none⟩ := after_nonsquare so cov odd limit hl hr he ns
    have hodd := odd.add_even (by decide : Even (2:ℕ))
    let j := idx ((u+2)^2)
    refine ⟨hodd,by omega,j,at_idx cov (by positivity),le_rfl,idx_step so cov hodd limit,?_⟩
    exact (usedAt_between hj.le none).trans hused

theorem terminal_impossible {U : Set ℕ} {i r z : ℕ} (h : Hyp) (hi : b i=r^2)
    (hu : usedAt i=U) (here : Even r)
    (least : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z)
    (newSquare : IsSquare (2*z)) : False := by
  have val := half_value h hi hu least
  have hbad := h.2 i ⟨r,hi.trans (pow_two _)⟩ (val ▸ newSquare)
  apply hbad
  have h1 : Even (b i) := by
    rw [hi,pow_two]
    exact here.mul_right _
  have h2 : Even (b (i+1)) := val ▸ even_two_mul _
  exact iff_of_true h1 h2

end A355

/- LowOrderCore -/
namespace A355

theorem prefix_square_order {T : ℕ} {f : ℕ → ℕ} (inj : Function.Injective f)
    (ok : ℕ → Bool) (accept : ∀ x : ℕ, Odd x → ok (x^2) = true)
    (cert : ((List.range (T+1)).map f).filter ok = (List.range 126).map (fun j => (2*j+1)^2))
    {r v i j : ℕ} (hr : Odd r) (hv : Odd v) (hrb : r ≤ 251) (hlt : r < v)
    (hi : f i=r^2) (hj : f j=v^2) : i < j := by
  have inside : r^2 ∈ (List.range 126).map (fun j => (2*j+1)^2) := by
    obtain ⟨k,hk⟩ := hr
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),by rw [hk]⟩
  rw [←cert] at inside
  obtain ⟨k,hk,hval⟩ := List.mem_map.mp (List.mem_filter.mp inside).1
  have hki := inj (hval.trans hi.symm)
  have hiT := List.mem_range.mp hk
  have inc : (((List.range (T+1)).map f).filter ok).Pairwise (· < ·) := by
    rw [cert,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} hab => Nat.pow_lt_pow_left (by omega : 2*a+1<2*b+1) (by decide))
  have hp := List.pairwise_map.mp (List.pairwise_filter.mp inc)
  have hpow : r^2 < v^2 := Nat.pow_lt_pow_left hlt (by decide)
  by_contra! hrev
  rcases Nat.lt_or_eq_of_le hrev with hji | hji
  · have lt' := List.pairwise_iff_getElem.mp hp j i (by simp;omega) (by simp;omega) hji
    simp only [List.getElem_range] at lt'
    rw [hi,hj] at lt'
    exact (not_lt_of_ge hpow.le) (lt' (accept _ hv) (accept _ hr))
  · subst j
    omega

end A355

/- OrdCore -/
namespace A355Ord
open A355269

abbrev Band := Nat × Nat

structure Snap where
  last : Nat
  ev : Band
  od : Band
  count : Nat
  deriving DecidableEq

def band (s : Snap) (p : Nat) : Band := if p=0 then s.ev else s.od

def low (d y p : Nat) (b : Band) : Bool :=
  (p == 0 && d%2 == 0) || (List.range ((y+1-p)/2-b.1)).all fun i =>
    b.2.testBit i || Nat.gcd (2*(b.1+i)+p) d != 1

def oddSq (y : Nat) : Bool :=
  y % 2 == 1 && Nat.sqrt y * Nat.sqrt y == y

def update (s : Snap) (y : Nat) : Snap :=
  let b := band s (y%2)
  let b' := insertFront b.1 b.2 (y/2)
  ⟨y,if y%2=0 then b' else s.ev,if y%2=0 then s.od else b',
    if oddSq y then s.count+1 else s.count⟩

def validate (s : Snap) (y : Nat) : Bool :=
  let d := factorWeight 1 24 s.last 1
  let b := band s (y%2)
  s.last > 0 && s.last ≤ 1255520 && d != 0 && y > 0 && b.1 ≤ y/2 &&
    !(b.2.testBit (y/2-b.1)) && Nat.gcd y d == 1 &&
    low d y 0 s.ev && low d y 1 s.od &&
    (y%2 == 0 || y < 253^2) &&
    (!oddSq y || y == (2*s.count+1)^2)

def decode (s : Snap) (c : Nat) : Nat :=
  let p := c%2
  2*((band s p).1+c/2)+p

def replay : Nat → Nat → Snap → Option Snap
  | 0,_,s => some s
  | k+1,z,s =>
    let y := decode s (z%512)
    if validate s y then replay k (z/512) (update s y) else none

end A355Ord

/- OrdSound -/
namespace A355Ord
open A355269

def marked (s : Snap) (x : Nat) : Prop :=
  usedPosition (band s (x%2)).1 (band s (x%2)).2 (x/2)

theorem oddSq_spec (y : Nat) : oddSq y = true ↔ Odd y ∧ IsSquare y := by
  simp only [oddSq,Bool.and_eq_true,beq_iff_eq]
  rw [← Nat.exists_mul_self]
  constructor
  · rintro ⟨hm,r,hr⟩
    exact ⟨Nat.odd_iff.mpr hm,r,hr.symm⟩
  · rintro ⟨ho,r,hr⟩
    exact ⟨Nat.odd_iff.mp ho,r,hr.symm⟩

theorem low_sound {d y p : Nat} {b : Band} (hp : p < 2) (hl : low d y p b = true)
    {j : Nat} (hjy : 2*j+p < y) (hc : Nat.Coprime (2*j+p) d) : usedPosition b.1 b.2 j := by
  by_cases below : j < b.1
  · exact Or.inl below
  apply Or.inr
  simp only [low,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hl
  rcases hl with ⟨rfl,hd⟩ | hl
  · have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
    have g : 2 ∣ Nat.gcd (2*j+0) d := Nat.dvd_gcd (by simp) hd2
    rw [hc.gcd_eq_one] at g
    omega
  · have hh := hl (j-b.1) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hh
    exact hh.resolve_right (by simp [show b.1+(j-b.1)=j by omega,hc.gcd_eq_one])

theorem put_sound (s : Snap) (y x : Nat) (hf : (band s (y%2)).1 ≤ y/2) :
    marked (update s y) x ↔ marked s x ∨ x=y := by
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0
  · have hz : s.ev.1 ≤ y/2 := by simpa [band,hy] using hf
    simp only [marked,band,update,hx,hy,↓reduceIte,insertFront_spec _ _ _ _ hz]
    exact or_congr_right (by omega)
  · have hne : x≠y := by omega
    simp [marked,band,update,hx,hy,hne]
  · have hne : x≠y := by omega
    simp [marked,band,update,hx,hy,hne]
  · have hz : s.od.1 ≤ y/2 := by simpa [band,hy] using hf
    simp only [marked,band,update,hx,hy,↓reduceIte,insertFront_spec _ _ _ _ hz]
    exact or_congr_right (by omega)

structure Valid (s : Snap) (y : Nat) : Prop where
  hpos : 0 < s.last
  bound : s.last≤1255520
  nz : factorWeight 1 24 s.last 1 ≠ 0
  ypos : 0 < y
  front : (band s (y%2)).1≤y/2
  fresh : ¬marked s y
  coprime : Nat.Coprime y (factorWeight 1 24 s.last 1)
  least_occupied : ∀ x < y, Nat.Coprime x (factorWeight 1 24 s.last 1) → marked s x
  odd_bound : ¬Even y → y <253^2
  order : oddSq y = true → y=(2*s.count+1)^2

theorem valid_of_validate (s : Snap) (y : Nat) (h : validate s y = true) : Valid s y := by
  simp only [validate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,Bool.not_eq_true',and_assoc] at h
  obtain ⟨hp,hb,hn,hy,hf,hfr,hg,he,ho,hyb,hs⟩ := h
  refine ⟨hp,hb,hn,hy,hf,?_,hg,?_,?_,?_⟩
  · rintro (hsmall|hbit)
    · omega
    · simp [hfr] at hbit
  · intro x hx hc
    have repr : 2*(x/2)+x%2 = x := by omega
    have hh : low (factorWeight 1 24 s.last 1) y (x%2) (band s (x%2)) = true := by
      by_cases h0 : x%2=0
      · simpa only [h0,band,↓reduceIte] using he
      · have h1 : x%2=1 := by omega
        simpa only [h1,band,Nat.one_ne_zero,↓reduceIte] using ho
    exact low_sound (j:=x/2) (Nat.mod_lt _ (by decide)) hh (by rwa [repr]) (by rwa [repr])
  · intro hno
    exact hyb.resolve_left (fun hz => hno (Nat.even_iff.mpr hz))
  · intro ht
    exact hs.resolve_left (by simp [ht])

end A355Ord

/- OrdCert -/
namespace A355Ord
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch0 : replay 256 0x80402010080c020100804020100804020100804020100804020e008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203050040201008040201008040201008040201008040601008040201008040201008040201008040201008200201008040201008040201008040201008040201008040201008040201008040201008040801008040201008040201008040201008040201008040201008040203008040602008040201008040201008040201008040201008040201008040203000100201008040201008040201008040201008040201008040001008040201008040201008040201008040208008040201008040201008040201020040201008040201008080001008040200 ⟨1,(1,0x0),(1,0x0),1⟩ = some ⟨487,(9,0xb6),(244,0x0),11⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch1 : replay 256 0x80402010080402010080402010080414010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040208008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201000040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201018000201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008042001008040201008040201008040201008040201008040201 ⟨487,(9,0xb6),(244,0x0),11⟩ = some ⟨989,(15,0x36),(495,0x0),16⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch2 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406140080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010800402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008380201008040201018040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201 ⟨989,(15,0x36),(495,0x0),16⟩ = some ⟨1495,(15,0x5b6),(748,0x0),19⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch3 : replay 256 0x80402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010e0040201008040201008040201018040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008680201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040203008580203008040201008040201008040201 ⟨1495,(15,0x5b6),(748,0x0),19⟩ = some ⟨2001,(15,0x6db6),(1001,0x0),22⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch4 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804060100804020100804020100804061a000040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040a030080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080044010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008044001018040201008040201008040201 ⟨2001,(15,0x6db6),(1001,0x0),22⟩ = some ⟨2503,(21,0x2db6),(1252,0x0),25⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch5 : replay 256 0x8040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008800201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008043801008040201008040201008040203008040201008040201008040201008040201008040201008040203008040201008040201008040201 ⟨2503,(21,0x2db6),(1252,0x0),25⟩ = some ⟨3011,(21,0x16db6),(1506,0x0),27⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch6 : replay 256 0x80402010080402010080402010080402010180402280280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402260080402010080402010080402010080402010080406010080402010080402010080402010280c0205018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203110040201008040201 ⟨3011,(21,0x16db6),(1506,0x0),27⟩ = some ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch7 : replay 256 0x80402010080402010080402010080402010080402010080402010080402011700402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080406010080c0201008040201008040201008040201008b002010080402010080406010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201 ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ = some ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch8 : replay 256 0x80402030080402010080402010080402010080402010080468010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080406320080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201 ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ = some ⟨4533,(21,0x6db6db6),(2267,0x0),34⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch9 : replay 256 0x1d00402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008e002010080c0201008040201008040201008040201008040201008040201008040201008040203008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨4533,(21,0x6db6db6),(2267,0x0),34⟩ = some ⟨100,(21,0x36db6db6),(2521,0x0),36⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch10 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080480010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040a030080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020300804023e ⟨100,(21,0x36db6db6),(2521,0x0),36⟩ = some ⟨5549,(21,0x1b6db6db6),(2775,0x0),37⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch11 : replay 256 0x80402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402012200402010080406010180402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201009180201008040201008040201008040201008040201008040201008040601008040201008040201008040201 ⟨5549,(21,0x1b6db6db6),(2775,0x0),37⟩ = some ⟨6057,(21,0xdb6db6db6),(3029,0x0),39⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch12 : replay 256 0x80498010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804064a008040201008040201018040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨6057,(21,0xdb6db6db6),(3029,0x0),39⟩ = some ⟨6565,(21,0x6db6db6db6),(3283,0x0),41⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch13 : replay 256 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008140601008040201008040201008040201008040201009400201008040203008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040601018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨6565,(21,0x6db6db6db6),(3283,0x0),41⟩ = some ⟨7075,(21,0x16db6db6db6),(3538,0x0),42⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch14 : replay 256 0x80402010080402560080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040203290040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040203 ⟨7075,(21,0x16db6db6db6),(3538,0x0),42⟩ = some ⟨7583,(21,0xb6db6db6db6),(3792,0x0),44⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch15 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804060100804020100804020100804020100804020100804020100804020100804b0010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨7583,(21,0xb6db6db6db6),(3792,0x0),44⟩ = some ⟨8093,(21,0x1b6db6db6db6),(4047,0x0),45⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch16 : replay 256 0x80402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201009700201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201 ⟨8093,(21,0x1b6db6db6db6),(4047,0x0),45⟩ = some ⟨8603,(21,0x5b6db6db6db6),(4302,0x0),46⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch17 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406620080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402012f0040201008040201008040201008040201008040201008040201 ⟨8603,(21,0x5b6db6db6db6),(4302,0x0),46⟩ = some ⟨9111,(21,0x2db6db6db6db6),(4556,0x0),48⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch18 : replay 256 0x80402010080402010080402010080402010080406010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c020100804020100804020100804020100804020100804020100804c8010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080c0201008040601008040201008040201008040201008040201008040201 ⟨9111,(21,0x2db6db6db6db6),(4556,0x0),48⟩ = some ⟨9621,(21,0x6db6db6db6db6),(4811,0x0),49⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch19 : replay 256 0x8040201008040201008040201008040201008040201008040201008040203008040201008040201008040203008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201009a00201008040201008040201008040601008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨9621,(21,0x6db6db6db6db6),(4811,0x0),49⟩ = some ⟨10131,(21,0x16db6db6db6db6),(5066,0x0),50⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch20 : replay 256 0x804020100804020100804020100804026e0080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080c02010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040203350040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨10131,(21,0x16db6db6db6db6),(5066,0x0),50⟩ = some ⟨10639,(21,0xb6db6db6db6db6),(5320,0x0),52⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch21 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804e0010080402010080c02010080402010080402010080402010080402030080402010080402010080402010080402010080402010180402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010081406010080402010080402010080402010080402010080402010080406010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c0201008040201008040201008040201008040201 ⟨10639,(21,0xb6db6db6db6db6),(5320,0x0),52⟩ = some ⟨11149,(21,0x1b6db6db6db6db6),(5575,0x0),53⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch22 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080c0201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201009d002010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201018040a03008040201008040201008040201008040601008040201008040201008040201008040201008040201 ⟨11149,(21,0x1b6db6db6db6db6),(5575,0x0),53⟩ = some ⟨11659,(21,0x5b6db6db6db6db6),(5830,0x0),54⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch23 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402033b00402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040601008040201008040201008040201008040201008040201008040201008040201008040201 ⟨11659,(21,0x5b6db6db6db6db6),(5830,0x0),54⟩ = some ⟨12169,(21,0xdb6db6db6db6db6),(6085,0x0),55⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch24 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c02010080402030080402010080402010080402010080402010080c020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804060100804020101804027a008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201 ⟨12169,(21,0xdb6db6db6db6db6),(6085,0x0),55⟩ = some ⟨12679,(21,0x2db6db6db6db6db6),(6340,0x0),56⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch25 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100814060100804020100804020300804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060100804f801008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨12679,(21,0x2db6db6db6db6db6),(6340,0x0),56⟩ = some ⟨13189,(21,0x6db6db6db6db6db6),(6595,0x0),57⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch26 : replay 256 0x80402014100402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020100a000201008040201008040201018040201008040203 ⟨13189,(21,0x6db6db6db6db6db6),(6595,0x0),57⟩ = some ⟨13697,(21,0x36db6db6db6db6db6),(6849,0x0),59⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch27 : replay 256 0x80402010080402010080402010080402010080402010080402860080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040601008040201008040601008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨13697,(21,0x36db6db6db6db6db6),(6849,0x0),59⟩ = some ⟨14207,(21,0xb6db6db6db6db6db6),(7104,0x0),60⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch28 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080400010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨14207,(21,0xb6db6db6db6db6db6),(7104,0x0),60⟩ = some ⟨14717,(24,0x16db6db6db6db6db6),(7359,0x0),61⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch29 : replay 256 0x80402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100a0802010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201 ⟨14717,(24,0x16db6db6db6db6db6),(7359,0x0),61⟩ = some ⟨15227,(24,0x36db6db6db6db6db6),(7614,0x0),62⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch30 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010000402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402030080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040205018040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨15227,(24,0x36db6db6db6db6db6),(7614,0x0),62⟩ = some ⟨15737,(27,0x6db6db6db6db6db6),(7869,0x0),63⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch31 : replay 256 0x80402010080402010080406010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402800080402010080402010080402010080402010080c02010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201 ⟨15737,(27,0x6db6db6db6db6db6),(7869,0x0),63⟩ = some ⟨16247,(27,0x16db6db6db6db6db6),(8124,0x0),64⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch32 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080504010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040203008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨16247,(27,0x16db6db6db6db6db6),(8124,0x0),64⟩ = some ⟨16757,(27,0x36db6db6db6db6db6),(8379,0x0),65⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch33 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101a1802010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201018040201008040601008040201008040201008040201008040201008040201008040201 ⟨16757,(27,0x36db6db6db6db6db6),(8379,0x0),65⟩ = some ⟨17267,(27,0xb6db6db6db6db6db6),(8634,0x0),66⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch34 : replay 256 0x80402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402014400402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080c0201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201 ⟨17267,(27,0xb6db6db6db6db6db6),(8634,0x0),66⟩ = some ⟨17777,(27,0x1b6db6db6db6db6db6),(8889,0x0),67⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch35 : replay 256 0x8040201008240a030080402010080c020100804020100804020100804020100804028c008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201018040a030080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201 ⟨17777,(27,0x1b6db6db6db6db6db6),(8889,0x0),67⟩ = some ⟨18287,(27,0x5b6db6db6db6db6db6),(9144,0x0),68⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch36 : replay 256 0x80402010080402010080c020101a491c010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080c0205018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201 ⟨18287,(27,0x5b6db6db6db6db6db6),(9144,0x0),68⟩ = some ⟨18795,(27,0x2db6db6db6db6db6db6),(9398,0x0),69⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch37 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨18795,(27,0x2db6db6db6db6db6db6),(9398,0x0),69⟩ = some ⟨19307,(27,0x2db6db6db6db6db6db6),(9654,0x0),69⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch38 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080406010080402010080402010080402010080402010080406010080406010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402014a0040201008040201 ⟨19307,(27,0x2db6db6db6db6db6db6),(9654,0x0),69⟩ = some ⟨19817,(27,0x6db6db6db6db6db6db6),(9909,0x0),70⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch39 : replay 256 0x80402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040298008040201008040201008040201018040201008040201008040201008040203008040201 ⟨19817,(27,0x6db6db6db6db6db6db6),(9909,0x0),70⟩ = some ⟨20327,(27,0x16db6db6db6db6db6db6),(10164,0x0),71⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch40 : replay 256 0x8040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008053401008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040a03008040201 ⟨20327,(27,0x16db6db6db6db6db6db6),(10164,0x0),71⟩ = some ⟨20837,(27,0x36db6db6db6db6db6db6),(10419,0x0),72⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch41 : replay 256 0x80402010080402010080406010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020101a780201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨20837,(27,0x36db6db6db6db6db6db6),(10419,0x0),72⟩ = some ⟨21347,(27,0xb6db6db6db6db6db6db6),(10674,0x0),73⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch42 : replay 256 0x80c02010080402010080402010080402010080402010080402010080c02010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402015000402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402030080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨21347,(27,0xb6db6db6db6db6db6db6),(10674,0x0),73⟩ = some ⟨21855,(27,0x1b6db6db6db6db6db6db6),(10929,0x0),74⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch43 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402a40080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010081406010080402010080402010080406010080402010080402010080402010080402010080402010080406010280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080c0201008040201008040201008040201008040201008040201 ⟨21855,(27,0x1b6db6db6db6db6db6db6),(10929,0x0),74⟩ = some ⟨22367,(27,0x5b6db6db6db6db6db6db6),(11184,0x0),75⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch44 : replay 256 0x80402010080402010080402010080402010080402010080406010080c02010080402010080402010080d4c010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402030080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201 ⟨22367,(27,0x5b6db6db6db6db6db6db6),(11184,0x0),75⟩ = some ⟨22877,(27,0xdb6db6db6db6db6db6db6),(11439,0x0),76⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch45 : replay 256 0x80402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040601018040201008040201008040201008040201008040201008040201 ⟨22877,(27,0xdb6db6db6db6db6db6db6),(11439,0x0),76⟩ = some ⟨23389,(27,0xdb6db6db6db6db6db6db6),(11695,0x0),76⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch46 : replay 256 0x80402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020101804020100804020100804020100804020100804020100804020100804020100804020100804020100804020300804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100aa80201008040201008040201 ⟨23389,(27,0xdb6db6db6db6db6db6db6),(11695,0x0),76⟩ = some ⟨23899,(27,0x2db6db6db6db6db6db6db6),(11950,0x0),77⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch47 : replay 256 0x80402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010180402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c0201008040201560040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨23899,(27,0x2db6db6db6db6db6db6db6),(11950,0x0),77⟩ = some ⟨24409,(27,0x6db6db6db6db6db6db6db6),(12205,0x0),78⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch48 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402030080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402b0008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040601008040201008040201008040601008040201008040201008040201008040201008040201 ⟨24409,(27,0x6db6db6db6db6db6db6db6),(12205,0x0),78⟩ = some ⟨24919,(27,0x16db6db6db6db6db6db6db6),(12460,0x0),79⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch49 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402030080402010080402010080402010080402010080402010080402010080564010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201 ⟨24919,(27,0x16db6db6db6db6db6db6db6),(12460,0x0),79⟩ = some ⟨25429,(27,0x36db6db6db6db6db6db6db6),(12715,0x0),80⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch50 : replay 256 0x804020100804020501ad802010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040205018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008240a03008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨25429,(27,0x36db6db6db6db6db6db6db6),(12715,0x0),80⟩ = some ⟨25939,(27,0xb6db6db6db6db6db6db6db6),(12970,0x0),81⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch51 : replay 256 0x80402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402030080402010080402010080402030080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010280c02010080402010080402010080c0201008040201008040201008040201008040a030080402010080402010080402010080402010080c0201008040201008040201008040201008040201 ⟨25939,(27,0xb6db6db6db6db6db6db6db6),(12970,0x0),81⟩ = some ⟨26451,(27,0xb6db6db6db6db6db6db6db6),(13226,0x0),81⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch52 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402015c0040201008040201008040201008040201008040601008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201 ⟨26451,(27,0xb6db6db6db6db6db6db6db6),(13226,0x0),81⟩ = some ⟨26961,(27,0x1b6db6db6db6db6db6db6db6),(13481,0x0),82⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch53 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402bc008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201018040201008040201008040201 ⟨26961,(27,0x1b6db6db6db6db6db6db6db6),(13481,0x0),82⟩ = some ⟨27471,(27,0x5b6db6db6db6db6db6db6db6),(13736,0x0),83⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch54 : replay 256 0x180402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080d7c010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402030080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c0201 ⟨27471,(27,0x5b6db6db6db6db6db6db6db6),(13736,0x0),83⟩ = some ⟨27983,(27,0xdb6db6db6db6db6db6db6db6),(13990,0x2),84⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch55 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080406010280c0201008040201008040201008040201008040201008040201008040201 ⟨27983,(27,0xdb6db6db6db6db6db6db6db6),(13990,0x2),84⟩ = some ⟨28493,(27,0xdb6db6db6db6db6db6db6db6),(14247,0x0),84⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch56 : replay 256 0x80402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080c0201008000201008040201008040201008040201008040203008040601008040201008040201008040201 ⟨28493,(27,0xdb6db6db6db6db6db6db6db6),(14247,0x0),84⟩ = some ⟨29003,(30,0x1b6db6db6db6db6db6db6db6),(14502,0x0),85⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch57 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402015e00402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨29003,(30,0x1b6db6db6db6db6db6db6db6),(14502,0x0),85⟩ = some ⟨29513,(30,0x5b6db6db6db6db6db6db6db6),(14757,0x0),86⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch58 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402be0080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010180402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201 ⟨29513,(30,0x5b6db6db6db6db6db6db6db6),(14757,0x0),86⟩ = some ⟨30023,(30,0xdb6db6db6db6db6db6db6db6),(15012,0x0),87⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch59 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040601 ⟨30023,(30,0xdb6db6db6db6db6db6db6db6),(15012,0x0),87⟩ = some ⟨30535,(30,0xdb6db6db6db6db6db6db6db6),(15268,0x0),87⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch60 : replay 256 0x8040201008040201018040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201048140601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008058401008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201 ⟨30535,(30,0xdb6db6db6db6db6db6db6db6),(15268,0x0),87⟩ = some ⟨31045,(30,0x2db6db6db6db6db6db6db6db6),(15523,0x0),88⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch61 : replay 256 0x80402010080402010080402010080c02010080402010080406010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402016431002010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201018040201008040201008040201008040201 ⟨31045,(30,0x2db6db6db6db6db6db6db6db6),(15523,0x0),88⟩ = some ⟨31553,(30,0x16db6db6db6db6db6db6db6db6),(15777,0x0),89⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch62 : replay 256 0x80402010080402010080402ca008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201 ⟨31553,(30,0x16db6db6db6db6db6db6db6db6),(15777,0x0),89⟩ = some ⟨32063,(30,0x36db6db6db6db6db6db6db6db6),(16032,0x0),90⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch63 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010280c0201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040601 ⟨32063,(30,0x36db6db6db6db6db6db6db6db6),(16032,0x0),90⟩ = some ⟨32575,(30,0x36db6db6db6db6db6db6db6db6),(16288,0x0),90⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch64 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008059c010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080c0201008040201008040201008040601008040201008040201008040201008040201008040203 ⟨32575,(30,0x36db6db6db6db6db6db6db6db6),(16288,0x0),90⟩ = some ⟨33085,(30,0xb6db6db6db6db6db6db6db6db6),(16543,0x0),91⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch65 : replay 256 0x804020100804020100804020100804060100804020100804020100804020100804020100804020100804060100804020100804020100804020100b400201008040201018040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨33085,(30,0xb6db6db6db6db6db6db6db6db6),(16543,0x0),91⟩ = some ⟨33595,(30,0x1b6db6db6db6db6db6db6db6db6),(16798,0x0),92⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch66 : replay 256 0x80402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010280c0201008040201008040201008040201008040201 ⟨33595,(30,0x1b6db6db6db6db6db6db6db6db6),(16798,0x0),92⟩ = some ⟨34107,(30,0x1b6db6db6db6db6db6db6db6db6),(17054,0x0),92⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch67 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080406010080402010080402016a0040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201 ⟨34107,(30,0x1b6db6db6db6db6db6db6db6db6),(17054,0x0),92⟩ = some ⟨34617,(30,0x5b6db6db6db6db6db6db6db6db6),(17309,0x0),93⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch68 : replay 256 0x80402010080402010080402010080402010080402010080402010180406010080402010080402010080402010080402010080c02010080402010080406010080402010080402010080402010080402010080402030080402d60080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080c0201008040201008040201008040201 ⟨34617,(30,0x5b6db6db6db6db6db6db6db6db6),(17309,0x0),93⟩ = some ⟨35127,(30,0xdb6db6db6db6db6db6db6db6db6),(17564,0x0),94⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch69 : replay 256 0x80402010080402030080402010080402010080402010080402010080402010080402030080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201 ⟨35127,(30,0xdb6db6db6db6db6db6db6db6db6),(17564,0x0),94⟩ = some ⟨35639,(30,0xdb6db6db6db6db6db6db6db6db6),(17820,0x0),94⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch70 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020300804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020300805b4010080402010080402010080402030080402010080402010080402010080402010080c0201008040201008040201 ⟨35639,(30,0xdb6db6db6db6db6db6db6db6db6),(17820,0x0),94⟩ = some ⟨36149,(30,0x2db6db6db6db6db6db6db6db6db6),(18075,0x0),95⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch71 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804060100804020101804020100804020100804020100b700201018040201008040201008040201008040201008040201008040201008040a03008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008140601008040201018040201008040201 ⟨36149,(30,0x2db6db6db6db6db6db6db6db6db6),(18075,0x0),95⟩ = some ⟨36659,(30,0x6db6db6db6db6db6db6db6db6db6),(18330,0x0),96⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch72 : replay 256 0x80402010080402010080402030080402010080402010080402010080402010080402010080402010080406010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040201 ⟨36659,(30,0x6db6db6db6db6db6db6db6db6db6),(18330,0x0),96⟩ = some ⟨37171,(30,0x6db6db6db6db6db6db6db6db6db6),(18586,0x0),96⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch73 : replay 256 0x80406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402037000402010080402010080402010180402010080402010080402010080402010080402010080c0201008040201 ⟨37171,(30,0x6db6db6db6db6db6db6db6db6db6),(18586,0x0),96⟩ = some ⟨37681,(30,0x16db6db6db6db6db6db6db6db6db6),(18841,0x0),97⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch74 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402e2008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040a03008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040203 ⟨37681,(30,0x16db6db6db6db6db6db6db6db6db6),(18841,0x0),97⟩ = some ⟨38191,(30,0x36db6db6db6db6db6db6db6db6db6),(19096,0x0),98⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch75 : replay 256 0x180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402030080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨38191,(30,0x36db6db6db6db6db6db6db6db6db6),(19096,0x0),98⟩ = some ⟨38705,(30,0x36db6db6db6db6db6db6db6db6db6),(19351,0x2),98⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch76 : replay 256 0x80402010080402010080402010080402010080406010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100805cc01008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201 ⟨38705,(30,0x36db6db6db6db6db6db6db6db6db6),(19351,0x2),98⟩ = some ⟨39213,(30,0xb6db6db6db6db6db6db6db6db6db6),(19607,0x0),99⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch77 : replay 256 0x804020300804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020501ba00201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨39213,(30,0xb6db6db6db6db6db6db6db6db6db6),(19607,0x0),99⟩ = some ⟨39723,(30,0x1b6db6db6db6db6db6db6db6db6db6),(19862,0x0),100⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch78 : replay 256 0x8040205018040201008040201008040201008040201008040201008040201008040a030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402030080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180406010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040203008040201008040201 ⟨39723,(30,0x1b6db6db6db6db6db6db6db6db6db6),(19862,0x0),100⟩ = some ⟨40235,(30,0x1b6db6db6db6db6db6db6db6db6db6),(20118,0x0),100⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch79 : replay 256 0x18040201008040a030080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402017600402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨40235,(30,0x1b6db6db6db6db6db6db6db6db6db6),(20118,0x0),100⟩ = some ⟨40747,(30,0x5b6db6db6db6db6db6db6db6db6db6),(20372,0x2),101⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch80 : replay 256 0x80402010080402010080402010080402010080402010080402ee008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201 ⟨40747,(30,0x5b6db6db6db6db6db6db6db6db6db6),(20372,0x2),101⟩ = some ⟨41255,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20628,0x0),102⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch81 : replay 256 0x80402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080c02010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010280c02010080402010080402010080402010080402010080402010080c0201008040201008040201 ⟨41255,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20628,0x0),102⟩ = some ⟨41767,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20884,0x0),102⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch82 : replay 256 0x804020100804020100804020100804020100804020100804020300804020100804020100804020100804020100804020100804020100804060100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100805e4010080402010080402010080402010080402010080402010080402010280c0201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040203008040201008040201008040201 ⟨41767,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20884,0x0),102⟩ = some ⟨42277,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21139,0x0),103⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch83 : replay 256 0x80402010080406010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c0201008040201008040201018040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201 ⟨42277,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21139,0x0),103⟩ = some ⟨42789,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21395,0x0),103⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch84 : replay 256 0x8040201008040201008040201008040203008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201018040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040a0300804020100804020100804020100804060100804020100804020100804020100804020100804020100804020100804020100804020100804020100bd00201008040201008040201008040201008040201008040201008040201008040201 ⟨42789,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21395,0x0),103⟩ = some ⟨43299,(30,0x6db6db6db6db6db6db6db6db6db6db6),(21650,0x0),104⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch85 : replay 256 0x80402010080402010080402010080402010081406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402037c00402030080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨43299,(30,0x6db6db6db6db6db6db6db6db6db6db6),(21650,0x0),104⟩ = some ⟨43809,(30,0x16db6db6db6db6db6db6db6db6db6db6),(21905,0x0),105⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch86 : replay 256 0x80402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201018040601008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040203008040201008040201 ⟨43809,(30,0x16db6db6db6db6db6db6db6db6db6db6),(21905,0x0),105⟩ = some ⟨44321,(30,0x16db6db6db6db6db6db6db6db6db6db6),(22161,0x0),105⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch87 : replay 256 0x80402010080402010080402010080402010180406010080406010080402010080402010080402010080402010080402010080406010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402fa0080402010080402010080402010080402010080402010080402010080c0201008040201008040201008140601008040201008040203008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨44321,(30,0x16db6db6db6db6db6db6db6db6db6db6),(22161,0x0),105⟩ = some ⟨44831,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22416,0x0),106⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch88 : replay 256 0x8040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040601008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨44831,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22416,0x0),106⟩ = some ⟨45343,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22672,0x0),106⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch89 : replay 256 0x804060100804020100804020100804020100804020100804020100804060100804020100804020100804060100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020300805fc01008040201008040201008040201 ⟨45343,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22672,0x0),106⟩ = some ⟨45853,(30,0xb6db6db6db6db6db6db6db6db6db6db6),(22927,0x0),107⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch90 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020101c0002010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080c0201008040201008040201008040201008040201008040201008040201018040201 ⟨45853,(30,0xb6db6db6db6db6db6db6db6db6db6db6),(22927,0x0),107⟩ = some ⟨46363,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23182,0x0),108⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch91 : replay 256 0x8040201008040201008040201008040201008040201008040201018040201008040601008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008140601008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨46363,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23182,0x0),108⟩ = some ⟨46875,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23438,0x0),108⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch92 : replay 256 0x180402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080406010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402018200402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨46875,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23438,0x0),108⟩ = some ⟨47387,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23692,0x2),109⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch93 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040205018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201 ⟨47387,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23692,0x2),109⟩ = some ⟨47897,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23949,0x0),109⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch94 : replay 256 0x80402010080402010080402010080402010180402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080406010080402010080402010080402010080402010080402010080402010280c0201008040306008040201008040201008040201008040201008040201008040201008040201008040201 ⟨47897,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23949,0x0),109⟩ = some ⟨48407,(30,0xdb6db6db6db6db6db6db6db6db6db6db6),(24204,0x0),110⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch95 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402030080402010080614010080402010080402010080402010080402010080402010080402010080402010080402030080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨48407,(30,0xdb6db6db6db6db6db6db6db6db6db6db6),(24204,0x0),110⟩ = some ⟨48917,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24459,0x0),111⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch96 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201 ⟨48917,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24459,0x0),111⟩ = some ⟨49429,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24715,0x0),111⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch97 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020101804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100c3002010080402010080402010080402010080402010080402010080402010180402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402030080c02010080402010080402010080402010080402010080402010080c0201008040201 ⟨49429,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24715,0x0),111⟩ = some ⟨49939,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(24970,0x0),112⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch98 : replay 256 0x80402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201 ⟨49939,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(24970,0x0),112⟩ = some ⟨50451,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(25226,0x0),112⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch99 : replay 256 0x80402010080402010080c02010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010300402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201 ⟨50451,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(25226,0x0),112⟩ = some ⟨50961,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25481,0x0),113⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch100 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402030080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201 ⟨50961,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25481,0x0),113⟩ = some ⟨51473,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25737,0x0),113⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch101 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040710008040201008040201008040201008040601008040201008040201008040601 ⟨51473,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25737,0x0),113⟩ = some ⟨51983,(30,0x16db6db6db6db6db6db6db6db6db6db6dbe),(25992,0x0),114⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch102 : replay 256 0x80402010080402010080402010080402010080402010080402010080624010080402010080402010080402010080402010080402010080406010080402010180402010080402010080402010080402010080406010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080c02010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨51983,(30,0x16db6db6db6db6db6db6db6db6db6db6dbe),(25992,0x0),114⟩ = some ⟨52493,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26247,0x0),115⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch103 : replay 256 0x80402010080402010080402010080406010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080406010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201 ⟨52493,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26247,0x0),115⟩ = some ⟨53005,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26503,0x0),115⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch104 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020501804020100804020100804020100804020100804020100804020100804020300804020100c580201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨53005,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26503,0x0),115⟩ = some ⟨53515,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(26758,0x0),116⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch105 : replay 256 0x180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040601008040201008040201008040201008040201008040201 ⟨53515,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(26758,0x0),116⟩ = some ⟨54029,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(27013,0x2),116⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch106 : replay 256 0x80402010080402010080402010180402010080402010080402010180402010080406010080402010080402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010280c02010080402010080402010080402010080402038c00402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨54029,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(27013,0x2),116⟩ = some ⟨54537,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27269,0x0),117⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch107 : replay 256 0x80402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨54537,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27269,0x0),117⟩ = some ⟨55049,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27525,0x0),117⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch108 : replay 256 0x8040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201018040a03008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008140601008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008063801018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201 ⟨55049,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27525,0x0),117⟩ = some ⟨55559,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(27780,0x0),118⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch109 : replay 256 0x80402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010081406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201 ⟨55559,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(27780,0x0),118⟩ = some ⟨56071,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(28036,0x0),118⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch110 : replay 256 0x80406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008063c01008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨56071,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(28036,0x0),118⟩ = some ⟨56581,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28291,0x0),119⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch111 : replay 256 0x80402030080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040203008040201008040201008040203008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨56581,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28291,0x0),119⟩ = some ⟨57093,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28547,0x0),119⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch112 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080406010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c020100804020100804020100804020100804020100804020100804020101c880201008040201008040201008040201 ⟨57093,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28547,0x0),119⟩ = some ⟨57603,(30,0x2db6db6db6db6db6db6db6db6db6db6db6dbe),(28802,0x0),120⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch113 : replay 256 0x80402010080402010080402010080402039200402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040601008040201008040201008040201008040201008040201008040201008040201 ⟨57603,(30,0x2db6db6db6db6db6db6db6db6db6db6db6dbe),(28802,0x0),120⟩ = some ⟨58113,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29057,0x0),121⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch114 : replay 256 0x80c02010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040203008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨58113,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29057,0x0),121⟩ = some ⟨58623,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29313,0x0),121⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch115 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402000080402010080402010080402010080402010080402010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040601008040201008040203008040601008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201 ⟨58623,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29313,0x0),121⟩ = some ⟨59135,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29568,0x0),122⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch116 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080406010080402010080402010080402010080402010080402010080406010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201 ⟨59135,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29568,0x0),122⟩ = some ⟨59647,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29824,0x0),122⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch117 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080e38010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201008040201008040201008040205018040201 ⟨59647,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29824,0x0),122⟩ = some ⟨60157,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30079,0x0),123⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch118 : replay 256 0x8040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040203008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040601008040201008040201 ⟨60157,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30079,0x0),123⟩ = some ⟨60669,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30335,0x0),123⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch119 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020101804020100804020100804020100804020300804020100804020100804020100804020100804020100804020100804020100804020100c780201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040203008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨60669,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30335,0x0),123⟩ = some ⟨61179,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30590,0x0),124⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch120 : replay 256 0x80402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201018040201008040201008040201 ⟨61179,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30590,0x0),124⟩ = some ⟨61691,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30846,0x0),124⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch121 : replay 256 0x80c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402019100402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201018040201008040201008040203008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨61691,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30846,0x0),124⟩ = some ⟨62199,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31101,0x0),125⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch122 : replay 256 0x80402010080402010080402010080402010080402050180402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008140601008040201008040201008040201008040201008040201008040201008040201008040201008040201 ⟨62199,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31101,0x0),125⟩ = some ⟨62713,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31357,0x0),125⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch123 : replay 144 0x80402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040203 ⟨62713,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31357,0x0),125⟩ = some ⟨63001,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31501,0x0),126⟩ := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem prefix_certificate (P : Nat → Snap → Prop)
    (lift : ∀ i k z s s', P i s → replay k z s = some s' → P (i+k) s')
    (h0 : P 0 ⟨1,(1,0x0),(1,0x0),1⟩) : P 31632 ⟨63001,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31501,0x0),126⟩ := by
  have h1 : P 256 ⟨487,(9,0xb6),(244,0x0),11⟩ := lift 0 256 _ _ _ h0 ch0
  have h2 : P 512 ⟨989,(15,0x36),(495,0x0),16⟩ := lift 256 256 _ _ _ h1 ch1
  have h3 : P 768 ⟨1495,(15,0x5b6),(748,0x0),19⟩ := lift 512 256 _ _ _ h2 ch2
  have h4 : P 1024 ⟨2001,(15,0x6db6),(1001,0x0),22⟩ := lift 768 256 _ _ _ h3 ch3
  have h5 : P 1280 ⟨2503,(21,0x2db6),(1252,0x0),25⟩ := lift 1024 256 _ _ _ h4 ch4
  have h6 : P 1536 ⟨3011,(21,0x16db6),(1506,0x0),27⟩ := lift 1280 256 _ _ _ h5 ch5
  have h7 : P 1792 ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ := lift 1536 256 _ _ _ h6 ch6
  have h8 : P 2048 ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ := lift 1792 256 _ _ _ h7 ch7
  have h9 : P 2304 ⟨4533,(21,0x6db6db6),(2267,0x0),34⟩ := lift 2048 256 _ _ _ h8 ch8
  have h10 : P 2560 ⟨100,(21,0x36db6db6),(2521,0x0),36⟩ := lift 2304 256 _ _ _ h9 ch9
  have h11 : P 2816 ⟨5549,(21,0x1b6db6db6),(2775,0x0),37⟩ := lift 2560 256 _ _ _ h10 ch10
  have h12 : P 3072 ⟨6057,(21,0xdb6db6db6),(3029,0x0),39⟩ := lift 2816 256 _ _ _ h11 ch11
  have h13 : P 3328 ⟨6565,(21,0x6db6db6db6),(3283,0x0),41⟩ := lift 3072 256 _ _ _ h12 ch12
  have h14 : P 3584 ⟨7075,(21,0x16db6db6db6),(3538,0x0),42⟩ := lift 3328 256 _ _ _ h13 ch13
  have h15 : P 3840 ⟨7583,(21,0xb6db6db6db6),(3792,0x0),44⟩ := lift 3584 256 _ _ _ h14 ch14
  have h16 : P 4096 ⟨8093,(21,0x1b6db6db6db6),(4047,0x0),45⟩ := lift 3840 256 _ _ _ h15 ch15
  have h17 : P 4352 ⟨8603,(21,0x5b6db6db6db6),(4302,0x0),46⟩ := lift 4096 256 _ _ _ h16 ch16
  have h18 : P 4608 ⟨9111,(21,0x2db6db6db6db6),(4556,0x0),48⟩ := lift 4352 256 _ _ _ h17 ch17
  have h19 : P 4864 ⟨9621,(21,0x6db6db6db6db6),(4811,0x0),49⟩ := lift 4608 256 _ _ _ h18 ch18
  have h20 : P 5120 ⟨10131,(21,0x16db6db6db6db6),(5066,0x0),50⟩ := lift 4864 256 _ _ _ h19 ch19
  have h21 : P 5376 ⟨10639,(21,0xb6db6db6db6db6),(5320,0x0),52⟩ := lift 5120 256 _ _ _ h20 ch20
  have h22 : P 5632 ⟨11149,(21,0x1b6db6db6db6db6),(5575,0x0),53⟩ := lift 5376 256 _ _ _ h21 ch21
  have h23 : P 5888 ⟨11659,(21,0x5b6db6db6db6db6),(5830,0x0),54⟩ := lift 5632 256 _ _ _ h22 ch22
  have h24 : P 6144 ⟨12169,(21,0xdb6db6db6db6db6),(6085,0x0),55⟩ := lift 5888 256 _ _ _ h23 ch23
  have h25 : P 6400 ⟨12679,(21,0x2db6db6db6db6db6),(6340,0x0),56⟩ := lift 6144 256 _ _ _ h24 ch24
  have h26 : P 6656 ⟨13189,(21,0x6db6db6db6db6db6),(6595,0x0),57⟩ := lift 6400 256 _ _ _ h25 ch25
  have h27 : P 6912 ⟨13697,(21,0x36db6db6db6db6db6),(6849,0x0),59⟩ := lift 6656 256 _ _ _ h26 ch26
  have h28 : P 7168 ⟨14207,(21,0xb6db6db6db6db6db6),(7104,0x0),60⟩ := lift 6912 256 _ _ _ h27 ch27
  have h29 : P 7424 ⟨14717,(24,0x16db6db6db6db6db6),(7359,0x0),61⟩ := lift 7168 256 _ _ _ h28 ch28
  have h30 : P 7680 ⟨15227,(24,0x36db6db6db6db6db6),(7614,0x0),62⟩ := lift 7424 256 _ _ _ h29 ch29
  have h31 : P 7936 ⟨15737,(27,0x6db6db6db6db6db6),(7869,0x0),63⟩ := lift 7680 256 _ _ _ h30 ch30
  have h32 : P 8192 ⟨16247,(27,0x16db6db6db6db6db6),(8124,0x0),64⟩ := lift 7936 256 _ _ _ h31 ch31
  have h33 : P 8448 ⟨16757,(27,0x36db6db6db6db6db6),(8379,0x0),65⟩ := lift 8192 256 _ _ _ h32 ch32
  have h34 : P 8704 ⟨17267,(27,0xb6db6db6db6db6db6),(8634,0x0),66⟩ := lift 8448 256 _ _ _ h33 ch33
  have h35 : P 8960 ⟨17777,(27,0x1b6db6db6db6db6db6),(8889,0x0),67⟩ := lift 8704 256 _ _ _ h34 ch34
  have h36 : P 9216 ⟨18287,(27,0x5b6db6db6db6db6db6),(9144,0x0),68⟩ := lift 8960 256 _ _ _ h35 ch35
  have h37 : P 9472 ⟨18795,(27,0x2db6db6db6db6db6db6),(9398,0x0),69⟩ := lift 9216 256 _ _ _ h36 ch36
  have h38 : P 9728 ⟨19307,(27,0x2db6db6db6db6db6db6),(9654,0x0),69⟩ := lift 9472 256 _ _ _ h37 ch37
  have h39 : P 9984 ⟨19817,(27,0x6db6db6db6db6db6db6),(9909,0x0),70⟩ := lift 9728 256 _ _ _ h38 ch38
  have h40 : P 10240 ⟨20327,(27,0x16db6db6db6db6db6db6),(10164,0x0),71⟩ := lift 9984 256 _ _ _ h39 ch39
  have h41 : P 10496 ⟨20837,(27,0x36db6db6db6db6db6db6),(10419,0x0),72⟩ := lift 10240 256 _ _ _ h40 ch40
  have h42 : P 10752 ⟨21347,(27,0xb6db6db6db6db6db6db6),(10674,0x0),73⟩ := lift 10496 256 _ _ _ h41 ch41
  have h43 : P 11008 ⟨21855,(27,0x1b6db6db6db6db6db6db6),(10929,0x0),74⟩ := lift 10752 256 _ _ _ h42 ch42
  have h44 : P 11264 ⟨22367,(27,0x5b6db6db6db6db6db6db6),(11184,0x0),75⟩ := lift 11008 256 _ _ _ h43 ch43
  have h45 : P 11520 ⟨22877,(27,0xdb6db6db6db6db6db6db6),(11439,0x0),76⟩ := lift 11264 256 _ _ _ h44 ch44
  have h46 : P 11776 ⟨23389,(27,0xdb6db6db6db6db6db6db6),(11695,0x0),76⟩ := lift 11520 256 _ _ _ h45 ch45
  have h47 : P 12032 ⟨23899,(27,0x2db6db6db6db6db6db6db6),(11950,0x0),77⟩ := lift 11776 256 _ _ _ h46 ch46
  have h48 : P 12288 ⟨24409,(27,0x6db6db6db6db6db6db6db6),(12205,0x0),78⟩ := lift 12032 256 _ _ _ h47 ch47
  have h49 : P 12544 ⟨24919,(27,0x16db6db6db6db6db6db6db6),(12460,0x0),79⟩ := lift 12288 256 _ _ _ h48 ch48
  have h50 : P 12800 ⟨25429,(27,0x36db6db6db6db6db6db6db6),(12715,0x0),80⟩ := lift 12544 256 _ _ _ h49 ch49
  have h51 : P 13056 ⟨25939,(27,0xb6db6db6db6db6db6db6db6),(12970,0x0),81⟩ := lift 12800 256 _ _ _ h50 ch50
  have h52 : P 13312 ⟨26451,(27,0xb6db6db6db6db6db6db6db6),(13226,0x0),81⟩ := lift 13056 256 _ _ _ h51 ch51
  have h53 : P 13568 ⟨26961,(27,0x1b6db6db6db6db6db6db6db6),(13481,0x0),82⟩ := lift 13312 256 _ _ _ h52 ch52
  have h54 : P 13824 ⟨27471,(27,0x5b6db6db6db6db6db6db6db6),(13736,0x0),83⟩ := lift 13568 256 _ _ _ h53 ch53
  have h55 : P 14080 ⟨27983,(27,0xdb6db6db6db6db6db6db6db6),(13990,0x2),84⟩ := lift 13824 256 _ _ _ h54 ch54
  have h56 : P 14336 ⟨28493,(27,0xdb6db6db6db6db6db6db6db6),(14247,0x0),84⟩ := lift 14080 256 _ _ _ h55 ch55
  have h57 : P 14592 ⟨29003,(30,0x1b6db6db6db6db6db6db6db6),(14502,0x0),85⟩ := lift 14336 256 _ _ _ h56 ch56
  have h58 : P 14848 ⟨29513,(30,0x5b6db6db6db6db6db6db6db6),(14757,0x0),86⟩ := lift 14592 256 _ _ _ h57 ch57
  have h59 : P 15104 ⟨30023,(30,0xdb6db6db6db6db6db6db6db6),(15012,0x0),87⟩ := lift 14848 256 _ _ _ h58 ch58
  have h60 : P 15360 ⟨30535,(30,0xdb6db6db6db6db6db6db6db6),(15268,0x0),87⟩ := lift 15104 256 _ _ _ h59 ch59
  have h61 : P 15616 ⟨31045,(30,0x2db6db6db6db6db6db6db6db6),(15523,0x0),88⟩ := lift 15360 256 _ _ _ h60 ch60
  have h62 : P 15872 ⟨31553,(30,0x16db6db6db6db6db6db6db6db6),(15777,0x0),89⟩ := lift 15616 256 _ _ _ h61 ch61
  have h63 : P 16128 ⟨32063,(30,0x36db6db6db6db6db6db6db6db6),(16032,0x0),90⟩ := lift 15872 256 _ _ _ h62 ch62
  have h64 : P 16384 ⟨32575,(30,0x36db6db6db6db6db6db6db6db6),(16288,0x0),90⟩ := lift 16128 256 _ _ _ h63 ch63
  have h65 : P 16640 ⟨33085,(30,0xb6db6db6db6db6db6db6db6db6),(16543,0x0),91⟩ := lift 16384 256 _ _ _ h64 ch64
  have h66 : P 16896 ⟨33595,(30,0x1b6db6db6db6db6db6db6db6db6),(16798,0x0),92⟩ := lift 16640 256 _ _ _ h65 ch65
  have h67 : P 17152 ⟨34107,(30,0x1b6db6db6db6db6db6db6db6db6),(17054,0x0),92⟩ := lift 16896 256 _ _ _ h66 ch66
  have h68 : P 17408 ⟨34617,(30,0x5b6db6db6db6db6db6db6db6db6),(17309,0x0),93⟩ := lift 17152 256 _ _ _ h67 ch67
  have h69 : P 17664 ⟨35127,(30,0xdb6db6db6db6db6db6db6db6db6),(17564,0x0),94⟩ := lift 17408 256 _ _ _ h68 ch68
  have h70 : P 17920 ⟨35639,(30,0xdb6db6db6db6db6db6db6db6db6),(17820,0x0),94⟩ := lift 17664 256 _ _ _ h69 ch69
  have h71 : P 18176 ⟨36149,(30,0x2db6db6db6db6db6db6db6db6db6),(18075,0x0),95⟩ := lift 17920 256 _ _ _ h70 ch70
  have h72 : P 18432 ⟨36659,(30,0x6db6db6db6db6db6db6db6db6db6),(18330,0x0),96⟩ := lift 18176 256 _ _ _ h71 ch71
  have h73 : P 18688 ⟨37171,(30,0x6db6db6db6db6db6db6db6db6db6),(18586,0x0),96⟩ := lift 18432 256 _ _ _ h72 ch72
  have h74 : P 18944 ⟨37681,(30,0x16db6db6db6db6db6db6db6db6db6),(18841,0x0),97⟩ := lift 18688 256 _ _ _ h73 ch73
  have h75 : P 19200 ⟨38191,(30,0x36db6db6db6db6db6db6db6db6db6),(19096,0x0),98⟩ := lift 18944 256 _ _ _ h74 ch74
  have h76 : P 19456 ⟨38705,(30,0x36db6db6db6db6db6db6db6db6db6),(19351,0x2),98⟩ := lift 19200 256 _ _ _ h75 ch75
  have h77 : P 19712 ⟨39213,(30,0xb6db6db6db6db6db6db6db6db6db6),(19607,0x0),99⟩ := lift 19456 256 _ _ _ h76 ch76
  have h78 : P 19968 ⟨39723,(30,0x1b6db6db6db6db6db6db6db6db6db6),(19862,0x0),100⟩ := lift 19712 256 _ _ _ h77 ch77
  have h79 : P 20224 ⟨40235,(30,0x1b6db6db6db6db6db6db6db6db6db6),(20118,0x0),100⟩ := lift 19968 256 _ _ _ h78 ch78
  have h80 : P 20480 ⟨40747,(30,0x5b6db6db6db6db6db6db6db6db6db6),(20372,0x2),101⟩ := lift 20224 256 _ _ _ h79 ch79
  have h81 : P 20736 ⟨41255,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20628,0x0),102⟩ := lift 20480 256 _ _ _ h80 ch80
  have h82 : P 20992 ⟨41767,(30,0xdb6db6db6db6db6db6db6db6db6db6),(20884,0x0),102⟩ := lift 20736 256 _ _ _ h81 ch81
  have h83 : P 21248 ⟨42277,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21139,0x0),103⟩ := lift 20992 256 _ _ _ h82 ch82
  have h84 : P 21504 ⟨42789,(30,0x2db6db6db6db6db6db6db6db6db6db6),(21395,0x0),103⟩ := lift 21248 256 _ _ _ h83 ch83
  have h85 : P 21760 ⟨43299,(30,0x6db6db6db6db6db6db6db6db6db6db6),(21650,0x0),104⟩ := lift 21504 256 _ _ _ h84 ch84
  have h86 : P 22016 ⟨43809,(30,0x16db6db6db6db6db6db6db6db6db6db6),(21905,0x0),105⟩ := lift 21760 256 _ _ _ h85 ch85
  have h87 : P 22272 ⟨44321,(30,0x16db6db6db6db6db6db6db6db6db6db6),(22161,0x0),105⟩ := lift 22016 256 _ _ _ h86 ch86
  have h88 : P 22528 ⟨44831,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22416,0x0),106⟩ := lift 22272 256 _ _ _ h87 ch87
  have h89 : P 22784 ⟨45343,(30,0x36db6db6db6db6db6db6db6db6db6db6),(22672,0x0),106⟩ := lift 22528 256 _ _ _ h88 ch88
  have h90 : P 23040 ⟨45853,(30,0xb6db6db6db6db6db6db6db6db6db6db6),(22927,0x0),107⟩ := lift 22784 256 _ _ _ h89 ch89
  have h91 : P 23296 ⟨46363,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23182,0x0),108⟩ := lift 23040 256 _ _ _ h90 ch90
  have h92 : P 23552 ⟨46875,(30,0x1b6db6db6db6db6db6db6db6db6db6db6),(23438,0x0),108⟩ := lift 23296 256 _ _ _ h91 ch91
  have h93 : P 23808 ⟨47387,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23692,0x2),109⟩ := lift 23552 256 _ _ _ h92 ch92
  have h94 : P 24064 ⟨47897,(30,0x5b6db6db6db6db6db6db6db6db6db6db6),(23949,0x0),109⟩ := lift 23808 256 _ _ _ h93 ch93
  have h95 : P 24320 ⟨48407,(30,0xdb6db6db6db6db6db6db6db6db6db6db6),(24204,0x0),110⟩ := lift 24064 256 _ _ _ h94 ch94
  have h96 : P 24576 ⟨48917,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24459,0x0),111⟩ := lift 24320 256 _ _ _ h95 ch95
  have h97 : P 24832 ⟨49429,(30,0x2db6db6db6db6db6db6db6db6db6db6db6),(24715,0x0),111⟩ := lift 24576 256 _ _ _ h96 ch96
  have h98 : P 25088 ⟨49939,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(24970,0x0),112⟩ := lift 24832 256 _ _ _ h97 ch97
  have h99 : P 25344 ⟨50451,(30,0x6db6db6db6db6db6db6db6db6db6db6db6),(25226,0x0),112⟩ := lift 25088 256 _ _ _ h98 ch98
  have h100 : P 25600 ⟨50961,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25481,0x0),113⟩ := lift 25344 256 _ _ _ h99 ch99
  have h101 : P 25856 ⟨51473,(30,0x6db6db6db6db6db6db6db6db6db6db6dbe),(25737,0x0),113⟩ := lift 25600 256 _ _ _ h100 ch100
  have h102 : P 26112 ⟨51983,(30,0x16db6db6db6db6db6db6db6db6db6db6dbe),(25992,0x0),114⟩ := lift 25856 256 _ _ _ h101 ch101
  have h103 : P 26368 ⟨52493,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26247,0x0),115⟩ := lift 26112 256 _ _ _ h102 ch102
  have h104 : P 26624 ⟨53005,(30,0x36db6db6db6db6db6db6db6db6db6db6dbe),(26503,0x0),115⟩ := lift 26368 256 _ _ _ h103 ch103
  have h105 : P 26880 ⟨53515,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(26758,0x0),116⟩ := lift 26624 256 _ _ _ h104 ch104
  have h106 : P 27136 ⟨54029,(30,0xb6db6db6db6db6db6db6db6db6db6db6dbe),(27013,0x2),116⟩ := lift 26880 256 _ _ _ h105 ch105
  have h107 : P 27392 ⟨54537,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27269,0x0),117⟩ := lift 27136 256 _ _ _ h106 ch106
  have h108 : P 27648 ⟨55049,(30,0x1b6db6db6db6db6db6db6db6db6db6db6dbe),(27525,0x0),117⟩ := lift 27392 256 _ _ _ h107 ch107
  have h109 : P 27904 ⟨55559,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(27780,0x0),118⟩ := lift 27648 256 _ _ _ h108 ch108
  have h110 : P 28160 ⟨56071,(30,0x5b6db6db6db6db6db6db6db6db6db6db6dbe),(28036,0x0),118⟩ := lift 27904 256 _ _ _ h109 ch109
  have h111 : P 28416 ⟨56581,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28291,0x0),119⟩ := lift 28160 256 _ _ _ h110 ch110
  have h112 : P 28672 ⟨57093,(30,0xdb6db6db6db6db6db6db6db6db6db6db6dbe),(28547,0x0),119⟩ := lift 28416 256 _ _ _ h111 ch111
  have h113 : P 28928 ⟨57603,(30,0x2db6db6db6db6db6db6db6db6db6db6db6dbe),(28802,0x0),120⟩ := lift 28672 256 _ _ _ h112 ch112
  have h114 : P 29184 ⟨58113,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29057,0x0),121⟩ := lift 28928 256 _ _ _ h113 ch113
  have h115 : P 29440 ⟨58623,(30,0x6db6db6db6db6db6db6db6db6db6db6db6dbe),(29313,0x0),121⟩ := lift 29184 256 _ _ _ h114 ch114
  have h116 : P 29696 ⟨59135,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29568,0x0),122⟩ := lift 29440 256 _ _ _ h115 ch115
  have h117 : P 29952 ⟨59647,(36,0x1b6db6db6db6db6db6db6db6db6db6db6db6),(29824,0x0),122⟩ := lift 29696 256 _ _ _ h116 ch116
  have h118 : P 30208 ⟨60157,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30079,0x0),123⟩ := lift 29952 256 _ _ _ h117 ch117
  have h119 : P 30464 ⟨60669,(36,0x5b6db6db6db6db6db6db6db6db6db6db6db6),(30335,0x0),123⟩ := lift 30208 256 _ _ _ h118 ch118
  have h120 : P 30720 ⟨61179,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30590,0x0),124⟩ := lift 30464 256 _ _ _ h119 ch119
  have h121 : P 30976 ⟨61691,(36,0xdb6db6db6db6db6db6db6db6db6db6db6db6),(30846,0x0),124⟩ := lift 30720 256 _ _ _ h120 ch120
  have h122 : P 31232 ⟨62199,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31101,0x0),125⟩ := lift 30976 256 _ _ _ h121 ch121
  have h123 : P 31488 ⟨62713,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31357,0x0),125⟩ := lift 31232 256 _ _ _ h122 ch122
  have h124 : P 31632 ⟨63001,(36,0x2db6db6db6db6db6db6db6db6db6db6db6db6),(31501,0x0),126⟩ := lift 31488 144 _ _ _ h123 ch123
  exact h124
end A355Ord

/- OrdBridgeCore -/
namespace A355Ord
open OMA.S_oeis_a355269 A355Ord A355269
noncomputable section

private abbrev b (i : Nat) := a (i+1)

def OrdinaryCountCorrect : Prop := ∀ n, 0 < n → n≤1255520 → factorWeight 1 24 n 1 ≠ 0 → factorWeight 1 24 n 1 = n.divisors.card

private def LowPrefix (i : ℕ) (s : Snap) : Prop :=
  b i = s.last ∧ (∀ x, marked s x ↔ x=0 ∨ x ∈ terms i) ∧
    (((List.range (i+1)).map b).filter oddSq = (List.range s.count).map (fun j => (2*j+1)^2)) ∧
    (∀ j ≤ i, ¬Even (b j) → b j < 253^2)

private theorem low_init : LowPrefix 0 ⟨1,(1,0),(1,0),1⟩ := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x
    change usedPosition (if x%2=0 then (1,0) else (1,0)).1 (if x%2=0 then (1,0) else (1,0)).2 (x/2) ↔ _
    simp [usedPosition,terms]
    omega
  · rfl
  · rintro j h hn
    have hj : j=0 := by omega
    subst j
    decide

private theorem low_step (countCorrect : OrdinaryCountCorrect) (i : ℕ) (s : Snap) (y : ℕ) (hh : LowPrefix i s) (ok : validate s y = true) :
    LowPrefix (i+1) (update s y) := by
  obtain ⟨hlast,hocc,hsort,hb⟩ := hh
  have h := valid_of_validate s y ok
  have hcount : factorWeight 1 24 s.last 1 = (b i).divisors.card := by
    rw [hlast]; exact countCorrect s.last h.hpos h.bound h.nz
  have hu : y ∉ terms i := fun hy => h.fresh ((hocc y).mpr (Or.inr hy))
  have cop : Nat.Coprime y (b i).divisors.card := hcount ▸ h.coprime
  have hmem : y ∈ {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card} := ⟨h.ypos,hu,cop⟩
  have eq : b (i+1) = y := by
    change sInf {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card} = y
    refine le_antisymm (Nat.sInf_le hmem) ?_
    let x := sInf {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card}
    change y ≤ x
    by_contra! hlt
    obtain ⟨hx,hfree,hcop⟩ := Nat.sInf_mem ⟨y,hmem⟩
    have hm := h.least_occupied x hlt (by rw [hcount]; exact hcop)
    rcases (hocc x).mp hm with hz|hu
    · change 0 < x at hx
      omega
    · exact hfree hu
  refine ⟨eq,?_,?_,?_⟩
  · intro x
    rw [put_sound s y x h.front,hocc]
    change _ ↔ x = 0 ∨ x ∈ b (i+1) :: terms i
    simp only [List.mem_cons,eq]
    tauto
  · rw [List.range_succ,List.map_append,List.filter_append,hsort]
    simp only [List.map_cons,List.map_nil,eq]
    change _ ++ [y].filter oddSq = (List.range (if oddSq y then s.count+1 else s.count)).map _
    by_cases hy : oddSq y=true
    · rw [if_pos hy,List.range_succ,List.map_append]
      simp only [List.filter,hy,List.map_cons,List.map_nil]
      rw [h.order hy]
    · simp [hy]
  · intro j hj hn
    rcases Nat.le_succ_iff.mp hj with hj|rfl
    · exact hb _ hj hn
    · rw [eq] at hn ⊢
      exact h.odd_bound hn

private theorem low_lift (countCorrect : OrdinaryCountCorrect) (i k z : ℕ) (s u : Snap) (h : LowPrefix i s) (hr : replay k z s = some u) :
    LowPrefix (i+k) u := by
  induction k generalizing i z s with
  | zero => simpa [replay] using (show LowPrefix i u from (Option.some.inj hr) ▸ h)
  | succ k ih =>
    simp only [replay] at hr
    split at hr
    next hh =>
      have hn := low_step countCorrect i s _ h hh
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ _ _ hn hr
    next => contradiction

theorem low_squares_of_count (countCorrect : OrdinaryCountCorrect) : ∃ T, b T = 251^2 ∧
    ((List.range (T+1)).map b).filter oddSq = (List.range 126).map (fun j => (2*j+1)^2) ∧
    ∀ i ≤ T, ¬Even (b i) → b i < 253^2 := by
  obtain ⟨h,_,hf,hb⟩ := prefix_certificate LowPrefix (low_lift countCorrect) low_init
  exact ⟨31632,h,hf,hb⟩

end
end A355Ord

/- OrdBridge -/
namespace A355
open A355Ord A355269

theorem low_squares : ∃ T, b T = 251^2 ∧
    ((List.range (T+1)).map b).filter oddSq = (List.range 126).map (fun j => (2*j+1)^2) ∧
    ∀ i ≤ T, ¬Even (b i) → b i < 253^2 := by
  apply low_squares_of_count
  intro n hp hb hn
  simpa using factorWeight_sound 1 24 n 1 hp hb hn

end A355

/- LowOrder -/
namespace A355

theorem small_separated {s u i j : ℕ} (hs : Odd s) (hu : Odd u) (hsmall : s≤251) (hlt : s < u)
    (hi : b i=s^2) (hj : b j=u^2) : i < j := by
  obtain ⟨T,_,hcert,_⟩ := low_squares
  apply prefix_square_order s_inj A355Ord.oddSq _ hcert hs hu hsmall hlt hi hj
  intro x hx
  exact (A355Ord.oddSq_spec _).mpr ⟨hx.pow,⟨x,pow_two _⟩⟩

end A355

/- SupportDefs -/
namespace A355269
def supportCount : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, j, g, rest, value =>
    if g=1 then value*(if rest=1 then 1 else 3) else
    let h := Nat.gcd rest g
    supportCount fuel (j+1) h (rest/h) (if h=g then value else value*(2*j+1))

def supportOfSquare (u : Nat) : Nat :=
  let g := Nat.gcd u 0x5c035b3fc6484c4f357a1cf84703ef9169ce647b4ee420b944f2f66ce6b250bb6bdf3a4d7a1ab4a17ae219013624e712fdd9050029f1e58698fce973462ca2f3e406aa7a7398dd88c463a07d35685ab659372298d523b99e857066cbed71d438ba36f7bbe9464613d14f7db2de42abb99c77587477d8f52ec150674ff5056ad8c6cff4a9eaf77e04c8ba1442c5910eab136b8aeba185c51f5bb7705daee5db223583675ea2378740c2daa1750c2ff1f601d610f3e302e254fb240453523e32ab11a29eeb6
  supportCount 24 1 g (u/g) 1

end A355269

/- SupportLayer -/
namespace A355269

def layer (q j g n : Nat) : Prop :=
  (∃ p, p.Prime ∧ p ∣ g ∧ q ∣ 2*(j+n.factorization p)+1) ∨
  (q=3 ∧ ∃ p, p.Prime ∧ p ∣ n ∧ ¬p ∣ g)

private theorem layer_rec (q j g n : Nat) (sg : Squarefree g) (npos : 0 < n) :
    let h := Nat.gcd n g
    layer q j g n ↔
      (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h) := by
  let h := Nat.gcd n g
  have hg : h ∣ g := Nat.gcd_dvd_right .. 
  have hn : h ∣ n := Nat.gcd_dvd_left ..
  have sh : Squarefree h := sg.squarefree_of_dvd hg
  have quot : n/h ≠ 0 := (Nat.div_pos (Nat.le_of_dvd npos hn) (Nat.pos_of_ne_zero sh.ne_zero)).ne'
  have mulid : n/h*h=n := Nat.div_mul_cancel hn
  have recurring (p : Nat) (pp : p.Prime) (ph : p∣h) :
      n.factorization p = (n/h).factorization p+1 := by
    have he := congrArg (fun k : Nat => k.factorization p) mulid
    simpa [Nat.factorization_mul quot sh.ne_zero,Nat.factorization_eq_one_of_squarefree sh pp ph] using he.symm
  have missing : (h ≠ g) ↔ ∃ p, p.Prime ∧ p ∣ g ∧ ¬p ∣ h := by
    change (¬h=g) ↔ _
    rw [Nat.Squarefree.ext_iff sh sg]
    constructor
    · intro no
      by_contra! hno
      apply no
      exact fun p pp => ⟨fun ph => ph.trans hg, hno p pp⟩
    · rintro ⟨p,pp,pg,notH⟩ eq
      exact notH ((eq p pp).mpr pg)
  have extra (p : Nat) (pp : p.Prime) :
      (p ∣ n ∧ ¬p ∣ g) ↔ (p ∣ n/h ∧ ¬p ∣ h) := by
    constructor
    · rintro ⟨pd,ng⟩
      have nh : ¬p∣h := fun ph => ng (ph.trans hg)
      rw [← mulid,pp.dvd_mul] at pd
      exact ⟨pd.resolve_right nh,nh⟩
    · rintro ⟨pn,nh⟩
      have pd : p ∣ n := by rw [←mulid]; exact pn.trans (dvd_mul_right ..)
      exact ⟨pd,fun pg => nh (Nat.dvd_gcd pd pg)⟩
  change layer q j g n ↔ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h)
  constructor
  · rintro (⟨p,pp,pg,qd⟩ | ⟨rfl,p,pp,pn,ng⟩)
    · by_cases ph : p∣h
      · exact Or.inr (Or.inl ⟨p,pp,ph,by simpa [recurring p pp ph,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using qd⟩)
      · have pno : ¬p∣n := fun x => ph (Nat.dvd_gcd x pg)
        exact Or.inl ⟨missing.mpr ⟨p,pp,pg,ph⟩,by simpa [Nat.factorization_eq_zero_of_not_dvd pno] using qd⟩
    · exact Or.inr (Or.inr ⟨rfl,p,pp,(extra p pp).mp ⟨pn,ng⟩⟩)
  · rintro (⟨neq,dv⟩ | ⟨p,pp,ph,qd⟩ | ⟨rfl,p,pp,pt,nh⟩)
    · obtain ⟨p,pp,pg,ph⟩ := missing.mp neq
      have pno : ¬p∣n := fun x => ph (Nat.dvd_gcd x pg)
      exact Or.inl ⟨p,pp,pg,by simpa [Nat.factorization_eq_zero_of_not_dvd pno] using dv⟩
    · exact Or.inl ⟨p,pp,ph.trans hg,by simpa [recurring p pp ph,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using qd⟩
    · exact Or.inr ⟨rfl,p,pp,(extra p pp).mpr ⟨pt,nh⟩⟩

theorem supportCount_spec (fuel q j g n val : Nat) (qp : q.Prime) (sg : Squarefree g)
    (npos : 0 < n) (ok : supportCount fuel j g n val ≠ 0) :
    q ∣ supportCount fuel j g n val ↔ q ∣ val ∨ layer q j g n := by
  induction fuel generalizing j g n val with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    by_cases g1 : g=1
    · subst g
      by_cases n1 : n=1
      · subst n; simp [supportCount,layer,Nat.not_prime_one]
      · have np := Nat.minFac_prime n1
        have ex : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 1 :=
          ⟨n.minFac,np,Nat.minFac_dvd _,np.ne_one⟩
        simp [supportCount,layer,n1,ex,qp.dvd_mul,Nat.dvd_prime Nat.prime_three,qp.ne_one,Nat.not_prime_one]
    · let h := Nat.gcd n g
      let val' := if h=g then val else val*(2*j+1)
      have sh : Squarefree h := sg.squarefree_of_dvd (Nat.gcd_dvd_right ..)
      have hn : h ∣ n := Nat.gcd_dvd_left ..
      have qt : 0 < n/h := Nat.div_pos (Nat.le_of_dvd npos hn) (Nat.pos_of_ne_zero sh.ne_zero)
      have eq : supportCount (fuel+1) j g n val = supportCount fuel (j+1) h (n/h) val' := by
        simp [supportCount,g1,h,val']
      rw [eq] at ok ⊢
      have lr : layer q j g n ↔ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h) := layer_rec q j g n sg npos
      rw [ih (j+1) h (n/h) val' sh qt ok,lr]
      change (q ∣ val' ∨ layer q (j+1) h (n/h)) ↔ q ∣ val ∨ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h)
      by_cases same : h=g <;> simp [val',same,qp.dvd_mul,or_assoc]

end A355269

/- BigSupport -/
namespace A355269

def bigProduct : Nat := 0x5c035b3fc6484c4f357a1cf84703ef9169ce647b4ee420b944f2f66ce6b250bb6bdf3a4d7a1ab4a17ae219013624e712fdd9050029f1e58698fce973462ca2f3e406aa7a7398dd88c463a07d35685ab659372298d523b99e857066cbed71d438ba36f7bbe9464613d14f7db2de42abb99c77587477d8f52ec150674ff5056ad8c6cff4a9eaf77e04c8ba1442c5910eab136b8aeba185c51f5bb7705daee5db223583675ea2378740c2daa1750c2ff1f601d610f3e302e254fb240453523e32ab11a29eeb6
private theorem split_prod : bigProduct = 30030*trialDen := rfl

def factorCoprime : FactorTree → Bool
  | .leaf _ => true
  | .pair _ l r => (Nat.gcd l.den r.den == 1) && factorCoprime l && factorCoprime r

private theorem squarefree_tr (t : FactorTree) (hv : t.valid=true) (hc : factorCoprime t=true) :
    Squarefree t.den := by
  induction t with
  | leaf p =>
    exact (of_decide_eq_true hv : Nat.Prime p).squarefree
  | pair v l r il ir =>
    simp only [FactorTree.valid,Bool.and_eq_true,beq_iff_eq] at hv
    simp only [factorCoprime,Bool.and_eq_true,beq_iff_eq] at hc
    change Squarefree v
    rw [hv.1.1,Nat.squarefree_mul_iff]
    exact ⟨hc.1.1,il hv.1.2 hc.1.2,ir hv.2 hc.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coprime_tr : factorCoprime trialTree=true := by decide +kernel

theorem big_sqfree : Squarefree bigProduct := by
  rw [split_prod,Nat.squarefree_mul_iff]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [←trialTree_den]
  exact squarefree_tr trialTree trialTree_valid coprime_tr

theorem prime_dvd_big {p : Nat} (hp : p.Prime) (hb : p≤1121) : p∣bigProduct := by
  rw [split_prod,hp.dvd_mul]
  by_cases h : p∣30030
  · exact Or.inl h
  · have neq {k : Nat} (v : k∣30030) : p≠k := fun e => h (e ▸ v)
    exact Or.inr (trial_covers p (Finset.mem_range.mpr (by omega)) hp
      (neq (by decide)) (neq (by decide)) (neq (by decide))
      (neq (by decide)) (neq (by decide)) (neq (by decide)))

end A355269

/- EffectiveCount -/
namespace A355269

private theorem divisors_square {q u : Nat} (qp : q.Prime) (up : 0 < u) :
    q ∣ (u^2).divisors.card ↔ ∃ p, p.Prime ∧ p∣u ∧ q∣2*u.factorization p+1 := by
  rw [Nat.card_divisors (pow_ne_zero _ up.ne'),qp.prime.dvd_finsetProd_iff]
  simp [Nat.primeFactors_pow,Nat.factorization_pow,Nat.mem_primeFactors_of_ne_zero up.ne',
    and_assoc]

private theorem initial_layer {q u : Nat} (qp : q.Prime) (up : 0 < u) (ub : u≤1255520) :
    let g := Nat.gcd u bigProduct
    layer q 1 g (u/g) ↔ ∃ p, p.Prime ∧ p∣u ∧ q∣2*u.factorization p+1 := by
  let g := Nat.gcd u bigProduct
  have gu : g∣u := Nat.gcd_dvd_left ..
  have gP : g∣bigProduct := Nat.gcd_dvd_right ..
  have sq := big_sqfree.squarefree_of_dvd gP
  have qv := Nat.div_pos (Nat.le_of_dvd up gu) (Nat.pos_of_ne_zero sq.ne_zero)
  have mulid : u/g*g=u := Nat.div_mul_cancel gu
  have recu (p : Nat) (pp : p.Prime) (pg : p∣g) :
      u.factorization p = (u/g).factorization p+1 := by
    have he := congrArg (fun k : Nat => k.factorization p) mulid
    simpa [Nat.factorization_mul qv.ne' sq.ne_zero,Nat.factorization_eq_one_of_squarefree sq pp pg] using he.symm
  have outside (p : Nat) (pp : p.Prime) (pu : p∣u) (pg : ¬p∣g) : u.factorization p=1 := by
    have large : 1122 ≤ p := by
      by_contra! sm
      exact pg (Nat.dvd_gcd pu (prime_dvd_big pp (by omega)))
    have low := (pp.dvd_iff_one_le_factorization up.ne').mp pu
    by_contra! hd
    have p2 := (pp.pow_dvd_iff_le_factorization up.ne').mpr (show 2≤u.factorization p by omega)
    have le := Nat.le_of_dvd up p2
    have lim := Nat.pow_le_pow_left large 2
    omega
  change layer q 1 g (u/g) ↔ _
  constructor
  · rintro (⟨p,pp,pg,pd⟩ | ⟨rfl,p,pp,pd,pg⟩)
    · exact ⟨p,pp,pg.trans gu,by simpa [recu p pp pg,Nat.add_comm] using pd⟩
    · have pu : p∣u := by rw [←mulid]; exact pd.trans (dvd_mul_right ..)
      exact ⟨p,pp,pu,by rw [outside p pp pu pg]⟩
  · rintro ⟨p,pp,pu,pd⟩
    by_cases pg : p∣g
    · exact Or.inl ⟨p,pp,pg,by simpa [recu p pp pg,Nat.add_comm] using pd⟩
    · rw [outside p pp pu pg] at pd
      have eq : q=3 := ((Nat.dvd_prime Nat.prime_three).mp pd).resolve_left qp.ne_one
      rw [←mulid,pp.dvd_mul] at pu
      exact Or.inr ⟨eq,p,pp,pu.resolve_right pg,pg⟩

theorem supportOfSquare_spec (u q : Nat) (qp : q.Prime) (up : 0 < u) (ub : u≤1255520)
    (ok : supportOfSquare u≠0) : q∣supportOfSquare u ↔ q∣(u^2).divisors.card := by
  let g := Nat.gcd u bigProduct
  change supportCount 24 1 g (u/g) 1≠0 at ok
  change q∣supportCount 24 1 g (u/g) 1 ↔ _
  have sg : Squarefree g := big_sqfree.squarefree_of_dvd (Nat.gcd_dvd_right ..)
  have ug := Nat.div_pos (Nat.le_of_dvd up (Nat.gcd_dvd_left ..)) (Nat.pos_of_ne_zero sg.ne_zero)
  rw [supportCount_spec _ _ _ _ _ _ qp sg ug ok,divisors_square qp up]
  have h : layer q 1 g (u/g) ↔ _ := initial_layer qp up ub
  simp only [Nat.dvd_one,qp.ne_one,false_or]
  exact h
theorem effective_coprime (u z : Nat) (up : 0 < u) (ub : u≤1255520) (ok : supportOfSquare u≠0) :
    (supportOfSquare u).Coprime z ↔ (u^2).divisors.card.Coprime z := by
  rw [←not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
  constructor <;> rintro ⟨p,pp,hq,hz⟩
  · exact ⟨p,pp,(supportOfSquare_spec u p pp up ub ok).mp hq,hz⟩
  · exact ⟨p,pp,(supportOfSquare_spec u p pp up ub ok).mpr hq,hz⟩
end A355269

/- TotalCount -/
namespace A355269

private theorem half_index {p n k : Nat} (pp : 2≤p) (nn : n < 2^(k+1)) :
    n/p < 2^k := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
  exact nn.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ pp)

private theorem strip_pos (k n p v : Nat) (pp : 2≤p) (np : 0 < n) (cap : n<2^k) :
    0 < (strip k n p v).1 ∧ (strip k n p v).1 ≤ n := by
  induction k generalizing n v with
  | zero => simp at cap; omega
  | succ k ih =>
    simp only [strip]
    split
    next hd =>
      have dv := Nat.dvd_of_mod_eq_zero hd
      have low := Nat.div_pos (Nat.le_of_dvd np dv) (by omega : 0 < p)
      obtain ⟨pos,le⟩ := ih _ (v+1) low (half_index pp cap)
      exact ⟨pos,le.trans (Nat.div_le_self ..)⟩
    next => exact ⟨np,le_rfl⟩

private theorem count_pos (k n acc : Nat) (np : 0 < n) (ub : n≤1255520)
    (cap : n<2^k) (ap : 0 < acc) : 0 < factorGcd k n acc := by
  induction k generalizing n acc with
  | zero => simp at cap; omega
  | succ k ih =>
    by_cases n1 : n=1
    · simp [factorGcd,n1,ap]
    have ⟨pf,pd⟩ := smallFactor_spec n (by omega) ub
    let p := smallFactor n
    have pl : 2 ≤ p := pf.two_le
    by_cases hp : p=n
    · change smallFactor n=n at hp
      simp [factorGcd,n1,hp,ap]
    have dp := Nat.div_pos (Nat.le_of_dvd np pd) (by omega : 0 < p)
    let w := strip 24 (n/p) p 1
    have u24 : n/p<2^24 := (Nat.div_le_self ..).trans_lt (by omega)
    obtain ⟨wp,wl⟩ := strip_pos 24 (n/p) p 1 pl dp u24
    have wk : w.1<2^k := wl.trans_lt (half_index pl cap)
    have wa : 0 < acc*(2*w.2+1) := Nat.mul_pos ap (by omega)
    have uu : w.1≤1255520 := wl.trans ((Nat.div_le_self ..).trans ub)
    change smallFactor n≠n at hp
    simpa only [factorGcd,n1,hp,↓reduceIte] using ih w.1 (acc*(2*w.2+1)) wp uu wk wa

theorem exact_count_pos (n : Nat) (np : 0 < n) (ub : n≤1255520) : 0 < factorGcd 24 n 1 :=
  count_pos 24 n 1 np ub (by omega) (by decide)

end A355269

/- Quick -/
namespace A355269

private theorem find_congr {d e : Nat} (hc : ∀ z, d.Coprime z ↔ e.Coprime z)
    (b : Bool) (fuel front bits : Nat) : firstAvailable b d fuel front bits =
      firstAvailable b e fuel front bits := by
  have gb (z : Nat) : (Nat.gcd d z == 1) = (Nat.gcd e z == 1) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Nat.coprime_iff_gcd_eq_one] using hc z
  induction fuel generalizing front bits with
  | zero => rfl
  | succ k ih =>
    simp only [firstAvailable,gb,ih]

private theorem candidate_congr (s : State) {d e : Nat} (hd : d ≠ 0) (he : e ≠ 0)
    (hc : ∀z, d.Coprime z ↔ e.Coprime z) : candidate s d = candidate s e := by
  have cc := hc 3
  have flip (x : Nat) : x.Coprime 3 ↔ ¬3∣x := Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd
  rw [flip d,flip e] at cc
  have ad : d%3=0 ↔ e%3=0 := by
    constructor
    · intro h
      by_contra hn
      have no : ¬3∣e := fun z => hn (Nat.mod_eq_zero_of_dvd z)
      exact cc.mpr no (Nat.dvd_of_mod_eq_zero h)
    · intro h
      by_contra hn
      have no : ¬3∣d := fun z => hn (Nat.mod_eq_zero_of_dvd z)
      exact cc.mp no (Nat.dvd_of_mod_eq_zero h)
  simp only [candidate,hd,he,decide_false,Bool.false_or,find_congr hc,ad]

def stepQuick (s : State) : Option State :=
  if 0 < s.root && s.root≤1255520 then (candidate s (supportOfSquare s.root)).map (advance s) else none

def runQuick : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match stepQuick s with
    | none => none
    | some t => runQuick k t

private theorem stepQuick_sound {s t : State} (h : stepQuick s = some t) : step s = some t := by
  unfold stepQuick at h
  split at h
  next hb =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨hp,hl⟩ := hb
    have ok : supportOfSquare s.root ≠ 0 := by
      intro he
      simp [candidate,he] at h
    have old := (exact_count_pos s.root hp hl).ne'
    have d : factorGcd 24 s.root 1 = (s.root^2).divisors.card := by
      rw [factorGcd_eq] at old ⊢
      simpa using factorWeight_sound 2 24 s.root 1 hp hl old
    have eq := candidate_congr s ok old (fun z => d ▸ effective_coprime s.root z hp hl ok)
    rw [step_eq_map,←eq]
    exact h
  next => contradiction

theorem runQuick_sound {k : Nat} {s t : State} (h : runQuick k s = some t) :
    run k s = some t := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    cases he : stepQuick s with
    | none => simp [runQuick,he] at h
    | some v =>
      have old := stepQuick_sound he
      simpa only [run,old] using ih (s:=v) (by simpa only [runQuick,he] using h)

end A355269

/- CertQuick628226 -/
namespace A355269

theorem run_add (n m : Nat) (s : State) :
    run (n+m) s = (run n s).bind (run m) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step s with
    | none => rfl
    | some t => exact ih t

theorem mergeRuns {n m : Nat} {s t u : State} (h : run n s = some t)
    (h' : run m t = some u) : run (n+m) s = some u := by
  rw [run_add,h]
  exact h'

def st0 : State := ⟨0x1,0x1,0x1,0x0,0x1,0x0⟩
def st1024 : State := ⟨0x7d9,0x7d9,0x3e2,0x2,0x19,0xde⟩
def st2048 : State := ⟨0xfc9,0xfc9,0x7d6,0x0,0x2c,0x0⟩
def st3072 : State := ⟨0x17bd,0x17bd,0xbcd,0x0,0x32,0xe⟩
def st4096 : State := ⟨0x1fb1,0x6e,0xfc3,0x0,0x3c,0xe⟩
def st5120 : State := ⟨0x27a9,0x27a9,0x13bc,0x0,0x41,0x5e⟩
def st6144 : State := ⟨0x2fa1,0x2fa1,0x17b4,0x0,0x46,0x3de⟩
def st7168 : State := ⟨0x379b,0x379b,0x1bb0,0x0,0x46,0x7bde⟩
def st8192 : State := ⟨0x3f93,0x3f93,0x1fab,0x0,0x4b,0x7bde⟩
def st9216 : State := ⟨0x478d,0x478d,0x23a6,0x0,0x50,0x7bde⟩
def st10240 : State := ⟨0x4f85,0x4f85,0x27a1,0x0,0x55,0x7bde⟩
def st11264 : State := ⟨0x577f,0x577f,0x2b9d,0x0,0x55,0xf7bde⟩
def st12288 : State := ⟨0x5f79,0x5f79,0x2f99,0x0,0x5a,0x77bde⟩
def st13312 : State := ⟨0x6775,0x6775,0x3394,0x0,0x5a,0x1ef7bde⟩
def st14336 : State := ⟨0x6f6f,0x6f6f,0x378f,0x0,0x5a,0x13def7bde⟩
def st15360 : State := ⟨0x776b,0x776b,0x3b8b,0x0,0x64,0xef7bde⟩
def st16384 : State := ⟨0x7f65,0x7f65,0x3f89,0x0,0x64,0x5ef7bde⟩
def st17408 : State := ⟨0x8761,0x8761,0x4384,0x0,0x64,0x1bdef7bde⟩
def st18432 : State := ⟨0x8f5d,0x8f5d,0x477f,0x0,0x69,0x1bdef7bde⟩
def st19456 : State := ⟨0x9759,0x9759,0x4b7c,0x0,0x69,0x17bdef7bde⟩
def st20480 : State := ⟨0x9f55,0x9f55,0x4f79,0x0,0x69,0xf7bdef7bde⟩
def st21504 : State := ⟨0xa751,0xa751,0x5374,0x2,0x69,0x1ef7bdef7bde⟩
def st22528 : State := ⟨0xaf4d,0xaf4d,0x5770,0x0,0x73,0x77bdef7bde⟩
def st23552 : State := ⟨0xb749,0xb749,0x5b6c,0x0,0x73,0xef7bdef7bde⟩
def st24576 : State := ⟨0xbf45,0xbf45,0x5f69,0x0,0x73,0xdef7bdef7bde⟩
def st25600 : State := ⟨0xc741,0xc741,0x6366,0x0,0x78,0x1ef7bdef7bde⟩
def st26624 : State := ⟨0xcf3d,0xcf3d,0x6764,0x0,0x78,0xdef7bdef7bde⟩
def st27648 : State := ⟨0xd739,0xd739,0x6b61,0x0,0x78,0xbdef7bdef7bde⟩
def st28672 : State := ⟨0xdf35,0xdf35,0x6f5d,0x0,0x78,0x17bdef7bdef7bde⟩
def st29696 : State := ⟨0xe733,0xe733,0x735b,0x0,0x78,0x77bdef7bdef7bde⟩
def st30720 : State := ⟨0xef2f,0xef2f,0x7758,0x0,0x7d,0x17bdef7bdef7bde⟩
def st31744 : State := ⟨0xf72d,0xf72d,0x7b55,0x0,0x7d,0xf7bdef7bdef7bde⟩
def st32768 : State := ⟨0xff29,0xff29,0x7f52,0x0,0x7d,0xef7bdef7bdef7bde⟩
def st33792 : State := ⟨0x10725,0x10725,0x834f,0x0,0x7d,0xdef7bdef7bdef7bde⟩
def st34816 : State := ⟨0x10f21,0x10f21,0x874d,0x0,0x82,0xef7bdef7bdef7bde⟩
def st35840 : State := ⟨0x1171f,0x1171f,0x8b4a,0x0,0x82,0xdef7bdef7bdef7bde⟩
def st36864 : State := ⟨0x11f1d,0x11f1d,0x8f48,0x0,0x82,0x3def7bdef7bdef7bde⟩
def st37888 : State := ⟨0x12719,0x12719,0x9347,0x0,0x82,0xbdef7bdef7bdef7bde⟩
def st38912 : State := ⟨0x12f15,0x12f15,0x9744,0x0,0x82,0x7bdef7bdef7bdef7bde⟩
def st39936 : State := ⟨0x13713,0x13713,0x9b42,0x0,0x87,0xbdef7bdef7bdef7bde⟩
def st40960 : State := ⟨0x13f11,0x13f11,0x9f3f,0x0,0x87,0x7bdef7bdef7bdef7bde⟩
def st41984 : State := ⟨0x1470d,0x1470d,0xa33d,0x0,0x8c,0xbdef7bdef7bdef7bde⟩
def st43008 : State := ⟨0x14f09,0x14f09,0xa73b,0x0,0x8c,0x1bdef7bdef7bdef7bfe⟩
def st44032 : State := ⟨0x15705,0x15705,0xab37,0x0,0x8c,0x37bdef7bdef7bdef7bfe⟩
def st45056 : State := ⟨0x15f03,0x15f03,0xaf35,0x0,0x8c,0xf7bdef7bdef7bdef7bfe⟩
def st46080 : State := ⟨0x166fd,0x166fd,0xb332,0x0,0x8c,0x6f7bdef7bdef7bdef7ffe⟩
def st47104 : State := ⟨0x16efb,0x16efb,0xb731,0x0,0x8c,0xef7bdef7bdef7bdef7ffe⟩
def st48128 : State := ⟨0x176f9,0x176f9,0xbb2d,0x2,0x8c,0xdef7bdef7bdef7bdef7ffe⟩
def st49152 : State := ⟨0x17ef5,0x17ef5,0xbf2c,0x0,0x8c,0x3def7bdef7bdef7bdef7ffe⟩
def st50176 : State := ⟨0x186f3,0x186f3,0xc32b,0x0,0x8c,0x13def7bdef7bdef7bdef7ffe⟩
def st51200 : State := ⟨0x18ef1,0x18ef1,0xc728,0x0,0x8c,0x7bdef7bdef7bdef7bdef7ffe⟩
def st52224 : State := ⟨0x196ed,0x196ed,0xcb25,0x0,0x8c,0x37bdef7bdef7bdef7bdeffffe⟩
def st53248 : State := ⟨0x19eeb,0x19eeb,0xcf23,0x0,0x8c,0xf7bdef7bdef7bdef7bdeffffe⟩
def st54272 : State := ⟨0x1a6e9,0x1a6e9,0xd320,0x0,0x8c,0xef7bdef7bdef7bdef7bdeffffe⟩
def st55296 : State := ⟨0x1aee5,0x1aee5,0xd71e,0x0,0x8c,0x5ef7bdef7bdef7bdef7bdeffffe⟩
def st56320 : State := ⟨0x1b6e3,0x1b6e3,0xdb1d,0x0,0x8c,0xdef7bdef7bdef7bdef7bdeffffe⟩
def st57344 : State := ⟨0x1bee1,0x1bee1,0xdf1b,0x0,0x8c,0x3def7bdef7bdef7bdef7bdeffffe⟩
def st58368 : State := ⟨0x1c6df,0x1c6df,0xe319,0x0,0x8c,0x1bdef7bdef7bdef7bdef7bdeffffe⟩
def st59392 : State := ⟨0x1cedd,0x1cedd,0xe718,0x0,0xa0,0x1bdef7bdef7bdef7bdef7bde⟩
def st60416 : State := ⟨0x1d6d9,0x1d6d9,0xeb15,0x0,0xa0,0x17bdef7bdef7bdef7bdef7bde⟩
def st61440 : State := ⟨0x1ded7,0x1ded7,0xef13,0x0,0xa0,0x77bdef7bdef7bdef7bdef7bde⟩
def st62464 : State := ⟨0x1e6d5,0x1e6d5,0xf30f,0x0,0xa0,0xef7bdef7bdef7bdef7bdef7bde⟩
def st63488 : State := ⟨0x1eed3,0x1eed3,0xf70e,0x0,0xa0,0x1ef7bdef7bdef7bdef7bdef7bde⟩
def st64512 : State := ⟨0x1f6d1,0x1f6d1,0xfb0c,0x0,0xa0,0xdef7bdef7bdef7bdef7bdef7bde⟩
def st65536 : State := ⟨0x1fecd,0x1fecd,0xff0b,0x0,0xa0,0x1def7bdef7bdef7bdef7bdef7bde⟩
def st66560 : State := ⟨0x206cb,0x206cb,0x1030a,0x0,0xa5,0xef7bdef7bdef7bdef7bdef7bde⟩
def st67584 : State := ⟨0x20ec9,0x20ec9,0x10708,0x0,0xa5,0x5ef7bdef7bdef7bdef7bdef7bde⟩
def st68608 : State := ⟨0x216c7,0x216c7,0x10b06,0x0,0xa5,0x2def7bdef7bdef7bdef7bdef7bde⟩
def st69632 : State := ⟨0x21ec5,0x21ec5,0x10f05,0x0,0xa5,0x3def7bdef7bdef7bdef7bdef7bde⟩
def st70656 : State := ⟨0x226c3,0x226c3,0x11303,0x0,0xa5,0x1bdef7bdef7bdef7bdef7bdef7bde⟩
def st71680 : State := ⟨0x22ec1,0x22ec1,0x11702,0x0,0xa5,0x3bdef7bdef7bdef7bdef7bdef7bde⟩
def st72704 : State := ⟨0x236bd,0x236bd,0x11b00,0x0,0xa5,0x17bdef7bdef7bdef7bdef7bdef7bde⟩
def st73728 : State := ⟨0x23ebd,0x23ebd,0x11efe,0x0,0xa5,0x77bdef7bdef7bdef7bdef7bdef7bde⟩
def st74752 : State := ⟨0x246b9,0x246b9,0x122fc,0x0,0xaa,0x7bdef7bdef7bdef7bdef7bdef7bde⟩
def st75776 : State := ⟨0x24eb9,0x24eb9,0x126fc,0x0,0xaa,0x7bdef7bdef7bdef7bdef7bdef7bde⟩
def st76800 : State := ⟨0x256b5,0x256b5,0x12af8,0x0,0xaa,0xf7bdef7bdef7bdef7bdef7bdef7bde⟩
def st77824 : State := ⟨0x25eb3,0x25eb3,0x12ef5,0x6,0xaa,0x2f7bdef7bdef7bdef7bdef7bdef7bde⟩
def st78848 : State := ⟨0x266b1,0x266b1,0x132f5,0x0,0xaa,0xef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st79872 : State := ⟨0x26ead,0x26ead,0x136f3,0x0,0xaa,0x5ef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st80896 : State := ⟨0x276ab,0x276ab,0x13af0,0x0,0xaf,0xef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st81920 : State := ⟨0x27ea9,0x27ea9,0x13eef,0x0,0xaf,0x1ef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st82944 : State := ⟨0x286a7,0x286a7,0x142ed,0x0,0xaf,0xdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st83968 : State := ⟨0x28ea5,0x28ea5,0x146e9,0x0,0xaf,0xbdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st84992 : State := ⟨0x296a3,0x296a3,0x14ae7,0x0,0xaf,0x3bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st86016 : State := ⟨0x29ea1,0x29ea1,0x14ee4,0x0,0xaf,0x37bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st87040 : State := ⟨0x2a69f,0x2a69f,0x152e2,0x2,0xaf,0x77bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st88064 : State := ⟨0x2ae9d,0x2ae9d,0x156e0,0x0,0xb9,0xbdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st89088 : State := ⟨0x2b69b,0x2b69b,0x15ade,0x0,0xbe,0xdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st90112 : State := ⟨0x2be99,0x2be99,0x15ede,0x0,0xbe,0xdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st91136 : State := ⟨0x2c697,0x2c697,0x162dd,0x0,0xbe,0x1def7bdef7bdef7bdef7bdef7bdef7bde⟩
def st92160 : State := ⟨0x2ce95,0x2ce95,0x166dc,0x0,0xbe,0x3def7bdef7bdef7bdef7bdef7bdef7bde⟩
def st93184 : State := ⟨0x2d693,0x2d693,0x16ad9,0x0,0xc3,0xdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st94208 : State := ⟨0x2de91,0x2de91,0x16ed7,0x0,0xc3,0x3def7bdef7bdef7bdef7bdef7bdef7bde⟩
def st95232 : State := ⟨0x2e68f,0x2e68f,0x172d6,0x0,0xc3,0xbdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st96256 : State := ⟨0x2ee8d,0x2ee8d,0x176d4,0x0,0xc3,0x3bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st97280 : State := ⟨0x2f68b,0x2f68b,0x17ad3,0x0,0xc3,0x7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st98304 : State := ⟨0x2fe89,0x2fe89,0x17ed2,0x0,0xc3,0x17bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st99328 : State := ⟨0x30687,0x30687,0x182d0,0x0,0xc3,0x77bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st100352 : State := ⟨0x30e87,0x30e87,0x186cf,0x0,0xc3,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st101376 : State := ⟨0x31683,0x31683,0x18ace,0x0,0xc3,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st102400 : State := ⟨0x31e83,0x31e83,0x18ecc,0x0,0xc3,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st103424 : State := ⟨0x3267f,0x3267f,0x192ca,0x0,0xc8,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st104448 : State := ⟨0x32e7f,0x32e7f,0x196c9,0x0,0xc8,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st105472 : State := ⟨0x3367d,0x3367d,0x19ac5,0x6,0xc8,0x16f7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st106496 : State := ⟨0x33e7b,0x33e7b,0x19ec5,0x0,0xc8,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st107520 : State := ⟨0x34679,0x34679,0x1a2c3,0x0,0xc8,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st108544 : State := ⟨0x34e77,0x34e77,0x1a6c2,0x0,0xc8,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st109568 : State := ⟨0x35675,0x35675,0x1aac1,0x0,0xc8,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st110592 : State := ⟨0x35e73,0x35e73,0x1aebf,0x0,0xc8,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st111616 : State := ⟨0x36673,0x36673,0x1b2be,0x0,0xc8,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st112640 : State := ⟨0x36e6f,0x36e6f,0x1b6bc,0x0,0xc8,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st113664 : State := ⟨0x3766f,0x3766f,0x1babb,0x0,0xc8,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st114688 : State := ⟨0x37e6d,0x37e6d,0x1beba,0x0,0xcd,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st115712 : State := ⟨0x3866b,0x3866b,0x1c2b9,0x0,0xcd,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st116736 : State := ⟨0x38e69,0x38e69,0x1c6b6,0x0,0xcd,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st117760 : State := ⟨0x39667,0x39667,0x1cab4,0x0,0xcd,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st118784 : State := ⟨0x39e65,0x39e65,0x1ceb3,0x0,0xcd,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st119808 : State := ⟨0x3a663,0x3a663,0x1d2b1,0x0,0xcd,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st120832 : State := ⟨0x3ae63,0x3ae63,0x1d6af,0x0,0xcd,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st121856 : State := ⟨0x3b661,0x3b661,0x1daae,0x0,0xcd,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st122880 : State := ⟨0x3be5f,0x3be5f,0x1dead,0x0,0xcd,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st123904 : State := ⟨0x3c65d,0x3c65d,0x1e2ac,0x0,0xcd,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st124928 : State := ⟨0x3ce5b,0x3ce5b,0x1e6ab,0x0,0xcd,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st125952 : State := ⟨0x3d65b,0x3d65b,0x1eaa9,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st126976 : State := ⟨0x3de57,0x3de57,0x1eea8,0x0,0xd2,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st128000 : State := ⟨0x3e657,0x3e657,0x1f2a6,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st129024 : State := ⟨0x3ee55,0x3ee55,0x1f6a6,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st130048 : State := ⟨0x3f653,0x3f653,0x1faa5,0x0,0xd2,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st131072 : State := ⟨0x3fe4f,0x3fe4f,0x1fea4,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st132096 : State := ⟨0x4064d,0x4064d,0x202a3,0x0,0xd2,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st133120 : State := ⟨0x40e4d,0x40e4d,0x206a2,0x0,0xd2,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st134144 : State := ⟨0x4164b,0x4164b,0x20aa0,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st135168 : State := ⟨0x41e49,0x41e49,0x20e9e,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st136192 : State := ⟨0x42647,0x42647,0x2129d,0x0,0xd2,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st137216 : State := ⟨0x42e45,0x42e45,0x2169c,0x0,0xd2,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st138240 : State := ⟨0x43645,0x43645,0x21a9a,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st139264 : State := ⟨0x43e43,0x43e43,0x21e98,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st140288 : State := ⟨0x44641,0x44641,0x22298,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st141312 : State := ⟨0x44e3f,0x44e3f,0x22698,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st142336 : State := ⟨0x4563d,0x4563d,0x22a97,0x0,0xd2,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st143360 : State := ⟨0x45e3d,0x45e3d,0x22e96,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st144384 : State := ⟨0x4663b,0x4663b,0x23295,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st145408 : State := ⟨0x46e39,0x46e39,0x23693,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st146432 : State := ⟨0x47639,0x47639,0x23a93,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st147456 : State := ⟨0x47e35,0x47e35,0x23e92,0x0,0xd2,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st148480 : State := ⟨0x48635,0x48635,0x24291,0x0,0xd2,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st149504 : State := ⟨0x48e33,0x48e33,0x2468f,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st150528 : State := ⟨0x49631,0x49631,0x24a8d,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st151552 : State := ⟨0x49e31,0x49e31,0x24e8c,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st152576 : State := ⟨0x4a62f,0x4a62f,0x2528a,0x0,0xd2,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st153600 : State := ⟨0x4ae2d,0x4ae2d,0x25688,0x0,0xd2,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st154624 : State := ⟨0x4b62b,0x4b62b,0x25a87,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st155648 : State := ⟨0x4be29,0x4be29,0x25e85,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st156672 : State := ⟨0x4c629,0x4c629,0x26284,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st157696 : State := ⟨0x4ce27,0x4ce27,0x26683,0x0,0xd2,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st158720 : State := ⟨0x4d625,0x4d625,0x26a83,0x0,0xd2,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st159744 : State := ⟨0x4de25,0x4de25,0x26e82,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st160768 : State := ⟨0x4e623,0x4e623,0x27280,0x0,0xd2,0x57bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st161792 : State := ⟨0x4ee21,0x4ee21,0x2767f,0x0,0xd2,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st162816 : State := ⟨0x4f61f,0x4f61f,0x27a7c,0x0,0xd2,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st163840 : State := ⟨0x4fe1d,0x4fe1d,0x27e7b,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st164864 : State := ⟨0x5061d,0x5061d,0x28279,0x0,0xd2,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st165888 : State := ⟨0x50e1b,0x50e1b,0x28678,0x0,0xd2,0x4ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st166912 : State := ⟨0x51619,0x51619,0x28a76,0x0,0xd2,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st167936 : State := ⟨0x51e19,0x51e19,0x28e75,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st168960 : State := ⟨0x52617,0x52617,0x29274,0x0,0xd2,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st169984 : State := ⟨0x52e15,0x52e15,0x29673,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st171008 : State := ⟨0x53615,0x53615,0x29a71,0x2,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st172032 : State := ⟨0x53e13,0x53e13,0x29e72,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st173056 : State := ⟨0x54611,0x54611,0x2a270,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st174080 : State := ⟨0x54e11,0x54e11,0x2a66f,0x0,0xd2,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st175104 : State := ⟨0x5560f,0x5560f,0x2aa6e,0x0,0xd2,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st176128 : State := ⟨0x55e0d,0x55e0d,0x2ae6c,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st177152 : State := ⟨0x5660b,0x5660b,0x2b26c,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st178176 : State := ⟨0x56e09,0x56e09,0x2b66b,0x0,0xd2,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st179200 : State := ⟨0x57609,0x57609,0x2ba69,0x0,0xd2,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st180224 : State := ⟨0x57e07,0x57e07,0x2be67,0x0,0xd2,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st181248 : State := ⟨0x58605,0x58605,0x2c266,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st182272 : State := ⟨0x58e05,0x58e05,0x2c666,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st183296 : State := ⟨0x59603,0x59603,0x2ca66,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st184320 : State := ⟨0x59e01,0x59e01,0x2ce66,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st185344 : State := ⟨0x5a601,0x5a601,0x2d265,0x0,0xd2,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st186368 : State := ⟨0x5adff,0x5adff,0x2d663,0x0,0xf0,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st187392 : State := ⟨0x5b5fd,0x5b5fd,0x2da61,0x0,0xf0,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st188416 : State := ⟨0x5bdfd,0x5bdfd,0x2de60,0x0,0xf0,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st189440 : State := ⟨0x5c5fb,0x5c5fb,0x2e25e,0x0,0xf0,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st190464 : State := ⟨0x5cdf9,0x5cdf9,0x2e65e,0x0,0xf0,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st191488 : State := ⟨0x5d5f9,0x5d5f9,0x2ea5c,0x0,0xf0,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st192512 : State := ⟨0x5ddf7,0x5ddf7,0x2ee5b,0x0,0xf0,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st193536 : State := ⟨0x5e5f5,0x5e5f5,0x2f258,0x0,0xf0,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st194560 : State := ⟨0x5edf5,0x5edf5,0x2f657,0x0,0xf0,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st195584 : State := ⟨0x5f5f3,0x5f5f3,0x2fa55,0x0,0xfa,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st196608 : State := ⟨0x5fdf1,0x5fdf1,0x2fe55,0x0,0xfa,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st197632 : State := ⟨0x605f1,0x605f1,0x30254,0x0,0xfa,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st198656 : State := ⟨0x60def,0x60def,0x30653,0x0,0xfa,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st199680 : State := ⟨0x615ed,0x615ed,0x30a52,0x0,0xfa,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st200704 : State := ⟨0x61ded,0x61ded,0x30e51,0x0,0xfa,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st201728 : State := ⟨0x625eb,0x625eb,0x31251,0x0,0xfa,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st202752 : State := ⟨0x62de9,0x62de9,0x31650,0x0,0xfa,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st203776 : State := ⟨0x635e9,0x635e9,0x31a4f,0x0,0xfa,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st204800 : State := ⟨0x63de7,0x63de7,0x31e4d,0x0,0xfa,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st205824 : State := ⟨0x645e5,0x645e5,0x3224c,0x0,0xfa,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st206848 : State := ⟨0x64de5,0x64de5,0x3264c,0x0,0xfa,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st207872 : State := ⟨0x655e1,0x655e1,0x32a4b,0x0,0xfa,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st208896 : State := ⟨0x65ddf,0x65ddf,0x32e4a,0x0,0xfa,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st209920 : State := ⟨0x665df,0x665df,0x33249,0x0,0xfa,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st210944 : State := ⟨0x66ddd,0x66ddd,0x33647,0x0,0xfa,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st211968 : State := ⟨0x675db,0x675db,0x33a46,0x0,0xff,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st212992 : State := ⟨0x67ddb,0x67ddb,0x33e45,0x0,0xff,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st214016 : State := ⟨0x685d9,0x685d9,0x34243,0x0,0xff,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st215040 : State := ⟨0x68dd7,0x68dd7,0x34642,0x0,0xff,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st216064 : State := ⟨0x695d7,0x695d7,0x34a42,0x0,0xff,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st217088 : State := ⟨0x69dd5,0x69dd5,0x34e42,0x0,0xff,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st218112 : State := ⟨0x6a5d3,0x6a5d3,0x3523f,0x0,0xff,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st219136 : State := ⟨0x6add3,0x6add3,0x3563e,0x0,0xff,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st220160 : State := ⟨0x6b5d3,0x6b5d3,0x35a3d,0x0,0xff,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st221184 : State := ⟨0x6bdd1,0x6bdd1,0x35e3d,0x0,0xff,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st222208 : State := ⟨0x6c5cf,0x6c5cf,0x3623c,0x0,0xff,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st223232 : State := ⟨0x6cdcf,0x6cdcf,0x3663b,0x0,0xff,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st224256 : State := ⟨0x6d5cd,0x6d5cd,0x36a3a,0x0,0xff,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st225280 : State := ⟨0x6ddcb,0x6ddcb,0x36e39,0x0,0xff,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st226304 : State := ⟨0x6e5cb,0x6e5cb,0x37238,0x0,0xff,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st227328 : State := ⟨0x6edc9,0x6edc9,0x37636,0x0,0x104,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st228352 : State := ⟨0x6f5c7,0x6f5c7,0x37a35,0x0,0x104,0x13def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st229376 : State := ⟨0x6fdc7,0x6fdc7,0x37e34,0x0,0x109,0x9ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st230400 : State := ⟨0x705c5,0x705c5,0x38233,0x0,0x109,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st231424 : State := ⟨0x70dc3,0x70dc3,0x38632,0x0,0x109,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st232448 : State := ⟨0x715c3,0x715c3,0x38a30,0x0,0x109,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st233472 : State := ⟨0x71dc1,0x71dc1,0x38e2f,0x0,0x109,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st234496 : State := ⟨0x725c1,0x725c1,0x3922e,0x0,0x109,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st235520 : State := ⟨0x72dbf,0x72dbf,0x3962c,0x0,0x109,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st236544 : State := ⟨0x735bf,0x735bf,0x39a2a,0x2,0x109,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st237568 : State := ⟨0x73dbd,0x73dbd,0x39e2b,0x0,0x109,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st238592 : State := ⟨0x745bb,0x745bb,0x3a22a,0x0,0x109,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st239616 : State := ⟨0x74dbb,0x74dbb,0x3a628,0x0,0x109,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st240640 : State := ⟨0x755b9,0x755b9,0x3aa27,0x0,0x109,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st241664 : State := ⟨0x75db7,0x75db7,0x3ae27,0x0,0x109,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st242688 : State := ⟨0x765b7,0x765b7,0x3b226,0x0,0x109,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st243712 : State := ⟨0x76db5,0x76db5,0x3b625,0x0,0x109,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st244736 : State := ⟨0x775b3,0x775b3,0x3ba24,0x0,0x109,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st245760 : State := ⟨0x77db3,0x77db3,0x3be24,0x0,0x109,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st246784 : State := ⟨0x785b3,0x785b3,0x3c222,0x0,0x109,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st247808 : State := ⟨0x78db1,0x78db1,0x3c61f,0x0,0x10e,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st248832 : State := ⟨0x795af,0x795af,0x3ca1e,0x0,0x10e,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st249856 : State := ⟨0x79daf,0x79daf,0x3ce1e,0x0,0x10e,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st250880 : State := ⟨0x7a5ad,0x7a5ad,0x3d21d,0x0,0x10e,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st251904 : State := ⟨0x7adab,0x7adab,0x3d61c,0x0,0x10e,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st252928 : State := ⟨0x7b5ab,0x7b5ab,0x3da1c,0x0,0x10e,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st253952 : State := ⟨0x7bda9,0x7bda9,0x3de1b,0x0,0x10e,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st254976 : State := ⟨0x7c5a9,0x7c5a9,0x3e21a,0x0,0x10e,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st256000 : State := ⟨0x7cda7,0x7cda7,0x3e619,0x0,0x10e,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st257024 : State := ⟨0x7d5a7,0x7d5a7,0x3ea19,0x0,0x10e,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st258048 : State := ⟨0x7dda5,0x7dda5,0x3ee18,0x0,0x10e,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st259072 : State := ⟨0x7e5a3,0x7e5a3,0x3f217,0x0,0x10e,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st260096 : State := ⟨0x7eda3,0x7eda3,0x3f617,0x0,0x10e,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st261120 : State := ⟨0x7f5a1,0x7f5a1,0x3fa16,0x0,0x10e,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st262144 : State := ⟨0x7fda1,0x7fda1,0x3fe13,0x0,0x10e,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st263168 : State := ⟨0x8059f,0x8059f,0x40212,0x2,0x10e,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st264192 : State := ⟨0x80d9f,0x80d9f,0x40613,0x0,0x10e,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st265216 : State := ⟨0x8159d,0x8159d,0x40a11,0x0,0x10e,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st266240 : State := ⟨0x81d9b,0x81d9b,0x40e10,0x0,0x10e,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st267264 : State := ⟨0x8259b,0x8259b,0x4120f,0x0,0x113,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st268288 : State := ⟨0x82d99,0x82d99,0x4160e,0x0,0x113,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st269312 : State := ⟨0x83597,0x83597,0x41a0c,0x0,0x113,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st270336 : State := ⟨0x83d97,0x83d97,0x41e0c,0x0,0x113,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st271360 : State := ⟨0x84597,0x84597,0x4220c,0x0,0x113,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st272384 : State := ⟨0x84d95,0x84d95,0x4260b,0x0,0x113,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st273408 : State := ⟨0x85593,0x85593,0x42a0a,0x0,0x113,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st274432 : State := ⟨0x85d93,0x85d93,0x42e0a,0x0,0x113,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st275456 : State := ⟨0x86591,0x86591,0x43209,0x0,0x113,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st276480 : State := ⟨0x86d91,0x86d91,0x43607,0x0,0x113,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st277504 : State := ⟨0x8758f,0x8758f,0x43a07,0x0,0x113,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st278528 : State := ⟨0x87d8f,0x87d8f,0x43e06,0x0,0x113,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st279552 : State := ⟨0x8858d,0x8858d,0x44206,0x0,0x113,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st280576 : State := ⟨0x88d8b,0x88d8b,0x44606,0x0,0x113,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st281600 : State := ⟨0x8958b,0x8958b,0x44a04,0x0,0x113,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st282624 : State := ⟨0x89d8b,0x89d8b,0x44e03,0x0,0x113,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st283648 : State := ⟨0x8a589,0x8a589,0x45203,0x0,0x113,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st284672 : State := ⟨0x8ad87,0x8ad87,0x45601,0x0,0x113,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st285696 : State := ⟨0x8b587,0x8b587,0x459ff,0x0,0x113,0x277bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st286720 : State := ⟨0x8bd85,0x8bd85,0x45dfe,0x0,0x118,0x13bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st287744 : State := ⟨0x8c583,0x8c583,0x461fd,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st288768 : State := ⟨0x8cd83,0x8cd83,0x465fb,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st289792 : State := ⟨0x8d583,0x8d583,0x469fb,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st290816 : State := ⟨0x8dd81,0x8dd81,0x46dfa,0x0,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st291840 : State := ⟨0x8e57f,0x8e57f,0x471f9,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st292864 : State := ⟨0x8ed7f,0x8ed7f,0x475f9,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st293888 : State := ⟨0x8f57d,0x8f57d,0x479f8,0x0,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st294912 : State := ⟨0x8fd7d,0x8fd7d,0x47df7,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st295936 : State := ⟨0x9057b,0x9057b,0x481f6,0x2,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st296960 : State := ⟨0x90d7b,0x90d7b,0x485f6,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st297984 : State := ⟨0x91579,0x91579,0x489f3,0x0,0x118,0x2def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st299008 : State := ⟨0x91d77,0x91d77,0x48df2,0x0,0x118,0xadef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st300032 : State := ⟨0x92577,0x92577,0x491f1,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st301056 : State := ⟨0x92d77,0x92d77,0x495ef,0x2,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st302080 : State := ⟨0x93575,0x93575,0x499f0,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st303104 : State := ⟨0x93d73,0x93d73,0x49def,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st304128 : State := ⟨0x94573,0x94573,0x4a1ee,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st305152 : State := ⟨0x94d73,0x94d73,0x4a5ee,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st306176 : State := ⟨0x95571,0x95571,0x4a9ec,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st307200 : State := ⟨0x95d6f,0x95d6f,0x4adeb,0x0,0x118,0xb7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st308224 : State := ⟨0x9656f,0x9656f,0x4b1e8,0x2,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st309248 : State := ⟨0x96d6d,0x96d6d,0x4b5e8,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st310272 : State := ⟨0x9756d,0x9756d,0x4b9e6,0x2,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st311296 : State := ⟨0x97d6b,0x97d6b,0x4bde6,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st312320 : State := ⟨0x9856b,0x9856b,0x4c1e5,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st313344 : State := ⟨0x98d69,0x98d69,0x4c5e3,0x0,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st314368 : State := ⟨0x99567,0x99567,0x4c9e3,0x0,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st315392 : State := ⟨0x99d67,0x99d67,0x4cde2,0x0,0x118,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st316416 : State := ⟨0x9a567,0x9a567,0x4d1e0,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st317440 : State := ⟨0x9ad65,0x9ad65,0x4d5df,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st318464 : State := ⟨0x9b563,0x9b563,0x4d9dd,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st319488 : State := ⟨0x9bd63,0x9bd63,0x4dddd,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st320512 : State := ⟨0x9c563,0x9c563,0x4e1dc,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st321536 : State := ⟨0x9cd61,0x9cd61,0x4e5dc,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st322560 : State := ⟨0x9d55f,0x9d55f,0x4e9dc,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st323584 : State := ⟨0x9dd5f,0x9dd5f,0x4edda,0x2,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st324608 : State := ⟨0x9e55f,0x9e55f,0x4f1da,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st325632 : State := ⟨0x9ed5d,0x9ed5d,0x4f5d9,0x0,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st326656 : State := ⟨0x9f55b,0x9f55b,0x4f9d8,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st327680 : State := ⟨0x9fd5b,0x9fd5b,0x4fdd7,0x0,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st328704 : State := ⟨0xa0559,0xa0559,0x501d7,0x0,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st329728 : State := ⟨0xa0d59,0xa0d59,0x505d5,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st330752 : State := ⟨0xa1557,0xa1557,0x509d5,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st331776 : State := ⟨0xa1d57,0xa1d57,0x50dd4,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st332800 : State := ⟨0xa2555,0xa2555,0x511d3,0x0,0x118,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st333824 : State := ⟨0xa2d55,0xa2d55,0x515d0,0x2,0x118,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st334848 : State := ⟨0xa3553,0xa3553,0x519cf,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st335872 : State := ⟨0xa3d53,0xa3d53,0x51dcf,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st336896 : State := ⟨0xa4551,0xa4551,0x521cf,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st337920 : State := ⟨0xa4d4f,0xa4d4f,0x525ce,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st338944 : State := ⟨0xa554f,0xa554f,0x529ce,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st339968 : State := ⟨0xa5d4f,0xa5d4f,0x52dcd,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st340992 : State := ⟨0xa654d,0xa654d,0x531cd,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st342016 : State := ⟨0xa6d4b,0xa6d4b,0x535cc,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st343040 : State := ⟨0xa754b,0xa754b,0x539cb,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st344064 : State := ⟨0xa7d4b,0xa7d4b,0x53dca,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st345088 : State := ⟨0xa8549,0xa8549,0x541ca,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st346112 : State := ⟨0xa8d47,0xa8d47,0x545c8,0x2,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st347136 : State := ⟨0xa9547,0xa9547,0x549c9,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st348160 : State := ⟨0xa9d47,0xa9d47,0x54dc9,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st349184 : State := ⟨0xaa545,0xaa545,0x551c8,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st350208 : State := ⟨0xaad43,0xaad43,0x555c8,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st351232 : State := ⟨0xab543,0xab543,0x559c6,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st352256 : State := ⟨0xabd43,0xabd43,0x55dc6,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st353280 : State := ⟨0xac541,0xac541,0x561c3,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st354304 : State := ⟨0xacd3f,0xacd3f,0x565c3,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st355328 : State := ⟨0xad53f,0xad53f,0x569c3,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st356352 : State := ⟨0xadd3f,0xadd3f,0x56dc1,0x2,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st357376 : State := ⟨0xae53d,0xae53d,0x571c2,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st358400 : State := ⟨0xaed3b,0xaed3b,0x575c1,0x0,0x118,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st359424 : State := ⟨0xaf53b,0xaf53b,0x579bf,0x2,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st360448 : State := ⟨0xafd3b,0xafd3b,0x57dc0,0x0,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st361472 : State := ⟨0xb0539,0xb0539,0x581bf,0x0,0x118,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st362496 : State := ⟨0xb0d39,0xb0d39,0x585be,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st363520 : State := ⟨0xb1537,0xb1537,0x589be,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st364544 : State := ⟨0xb1d37,0xb1d37,0x58dbd,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st365568 : State := ⟨0xb2535,0xb2535,0x591bd,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st366592 : State := ⟨0xb2d35,0xb2d35,0x595bd,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st367616 : State := ⟨0xb3533,0xb3533,0x599bc,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st368640 : State := ⟨0xb3d33,0xb3d33,0x59dbb,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st369664 : State := ⟨0xb4531,0xb4531,0x5a1ba,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st370688 : State := ⟨0xb4d31,0xb4d31,0x5a5ba,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st371712 : State := ⟨0xb552f,0xb552f,0x5a9b8,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st372736 : State := ⟨0xb5d2f,0xb5d2f,0x5adb8,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st373760 : State := ⟨0xb652d,0xb652d,0x5b1b6,0x0,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st374784 : State := ⟨0xb6d2d,0xb6d2d,0x5b5b5,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st375808 : State := ⟨0xb752b,0xb752b,0x5b9b5,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st376832 : State := ⟨0xb7d2b,0xb7d2b,0x5bdb5,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st377856 : State := ⟨0xb852b,0xb852b,0x5c1b3,0x0,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st378880 : State := ⟨0xb8d29,0xb8d29,0x5c5b2,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st379904 : State := ⟨0xb9527,0xb9527,0x5c9b0,0x0,0x118,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st380928 : State := ⟨0xb9d27,0xb9d27,0x5cdae,0x2,0x136,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st381952 : State := ⟨0xba527,0xba527,0x5d1af,0x0,0x136,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st382976 : State := ⟨0xbad25,0xbad25,0x5d5af,0x0,0x136,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st384000 : State := ⟨0xbb523,0xbb523,0x5d9ae,0x0,0x136,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st385024 : State := ⟨0xbbd23,0xbbd23,0x5ddad,0x0,0x136,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st386048 : State := ⟨0xbc523,0xbc523,0x5e1ad,0x0,0x136,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st387072 : State := ⟨0xbcd21,0xbcd21,0x5e5ac,0x0,0x136,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st388096 : State := ⟨0xbd51f,0xbd51f,0x5e9ac,0x0,0x136,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st389120 : State := ⟨0xbdd1f,0xbdd1f,0x5edab,0x0,0x136,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st390144 : State := ⟨0xbe51f,0xbe51f,0x5f1ab,0x0,0x136,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st391168 : State := ⟨0xbed1d,0xbed1d,0x5f5a9,0x0,0x136,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st392192 : State := ⟨0xbf51d,0xbf51d,0x5f9a8,0x0,0x136,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st393216 : State := ⟨0xbfd1b,0xbfd1b,0x5fda8,0x0,0x136,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st394240 : State := ⟨0xc051b,0xc051b,0x601a7,0x0,0x136,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st395264 : State := ⟨0xc0d19,0xc0d19,0x605a7,0x0,0x136,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st396288 : State := ⟨0xc1519,0xc1519,0x609a6,0x0,0x136,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st397312 : State := ⟨0xc1d17,0xc1d17,0x60da5,0x0,0x136,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st398336 : State := ⟨0xc2517,0xc2517,0x611a4,0x0,0x136,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st399360 : State := ⟨0xc2d17,0xc2d17,0x615a3,0x0,0x136,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st400384 : State := ⟨0xc3515,0xc3515,0x619a3,0x0,0x136,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st401408 : State := ⟨0xc3d13,0xc3d13,0x61da2,0x0,0x136,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st402432 : State := ⟨0xc4513,0xc4513,0x621a2,0x0,0x136,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st403456 : State := ⟨0xc4d13,0xc4d13,0x625a0,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st404480 : State := ⟨0xc5511,0xc5511,0x6299e,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st405504 : State := ⟨0xc5d0f,0xc5d0f,0x62d9e,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st406528 : State := ⟨0xc650f,0xc650f,0x6319d,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st407552 : State := ⟨0xc6d0f,0xc6d0f,0x6359d,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st408576 : State := ⟨0xc750d,0xc750d,0x6399c,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st409600 : State := ⟨0xc7d0d,0xc7d0d,0x63d9c,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st410624 : State := ⟨0xc850b,0xc850b,0x6419a,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st411648 : State := ⟨0xc8d0b,0xc8d0b,0x6459a,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st412672 : State := ⟨0xc950b,0xc950b,0x64999,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st413696 : State := ⟨0xc9d09,0xc9d09,0x64d99,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st414720 : State := ⟨0xca507,0xca507,0x65199,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st415744 : State := ⟨0xcad07,0xcad07,0x65596,0x0,0x13b,0x2b7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st416768 : State := ⟨0xcb507,0xcb507,0x65996,0x0,0x13b,0x2b7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st417792 : State := ⟨0xcbd05,0xcbd05,0x65d95,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st418816 : State := ⟨0xcc503,0xcc503,0x66195,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st419840 : State := ⟨0xccd03,0xccd03,0x66594,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st420864 : State := ⟨0xcd503,0xcd503,0x66993,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st421888 : State := ⟨0xcdd01,0xcdd01,0x66d93,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st422912 : State := ⟨0xce501,0xce501,0x67192,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st423936 : State := ⟨0xcecff,0xcecff,0x67591,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st424960 : State := ⟨0xcf4ff,0xcf4ff,0x67990,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st425984 : State := ⟨0xcfcff,0xcfcff,0x67d90,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st427008 : State := ⟨0xd04fd,0xd04fd,0x6818f,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st428032 : State := ⟨0xd0cfb,0xd0cfb,0x6858f,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st429056 : State := ⟨0xd14fb,0xd14fb,0x6898f,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st430080 : State := ⟨0xd1cfb,0xd1cfb,0x68d8e,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st431104 : State := ⟨0xd24f9,0xd24f9,0x6918d,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st432128 : State := ⟨0xd2cf9,0xd2cf9,0x6958c,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st433152 : State := ⟨0xd34f7,0xd34f7,0x6998b,0x0,0x13b,0x2bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st434176 : State := ⟨0xd3cf7,0xd3cf7,0x69d8b,0x0,0x13b,0x2bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st435200 : State := ⟨0xd44f7,0xd44f7,0x6a18b,0x0,0x13b,0x2bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st436224 : State := ⟨0xd4cf5,0xd4cf5,0x6a58a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st437248 : State := ⟨0xd54f3,0xd54f3,0x6a98a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st438272 : State := ⟨0xd5cf3,0xd5cf3,0x6ad89,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st439296 : State := ⟨0xd64f3,0xd64f3,0x6b189,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st440320 : State := ⟨0xd6cf1,0xd6cf1,0x6b588,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st441344 : State := ⟨0xd74f1,0xd74f1,0x6b987,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st442368 : State := ⟨0xd7cef,0xd7cef,0x6bd87,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st443392 : State := ⟨0xd84ef,0xd84ef,0x6c185,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st444416 : State := ⟨0xd8cef,0xd8cef,0x6c585,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st445440 : State := ⟨0xd94ed,0xd94ed,0x6c984,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st446464 : State := ⟨0xd9ceb,0xd9ceb,0x6cd83,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st447488 : State := ⟨0xda4eb,0xda4eb,0x6d181,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st448512 : State := ⟨0xdaceb,0xdaceb,0x6d581,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st449536 : State := ⟨0xdb4e9,0xdb4e9,0x6d980,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st450560 : State := ⟨0xdbce9,0xdbce9,0x6dd7f,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st451584 : State := ⟨0xdc4e7,0xdc4e7,0x6e17e,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st452608 : State := ⟨0xdcce5,0xdcce5,0x6e57b,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st453632 : State := ⟨0xdd4e5,0xdd4e5,0x6e97b,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st454656 : State := ⟨0xddce3,0xddce3,0x6ed7a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st455680 : State := ⟨0xde4e1,0xde4e1,0x6f17a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st456704 : State := ⟨0xdece1,0xdece1,0x6f579,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st457728 : State := ⟨0xdf4e1,0xdf4e1,0x6f978,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st458752 : State := ⟨0xdfcdf,0xdfcdf,0x6fd77,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st459776 : State := ⟨0xe04df,0xe04df,0x70177,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st460800 : State := ⟨0xe0cdd,0xe0cdd,0x70576,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st461824 : State := ⟨0xe14dd,0xe14dd,0x70976,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st462848 : State := ⟨0xe1cdd,0xe1cdd,0x70d75,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st463872 : State := ⟨0xe24db,0xe24db,0x71175,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st464896 : State := ⟨0xe2cd9,0xe2cd9,0x71575,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st465920 : State := ⟨0xe34d9,0xe34d9,0x71975,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st466944 : State := ⟨0xe3cd9,0xe3cd9,0x71d74,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st467968 : State := ⟨0xe44d7,0xe44d7,0x72172,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st468992 : State := ⟨0xe4cd7,0xe4cd7,0x72572,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st470016 : State := ⟨0xe54d5,0xe54d5,0x72971,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st471040 : State := ⟨0xe5cd5,0xe5cd5,0x72d71,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st472064 : State := ⟨0xe64d5,0xe64d5,0x73170,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st473088 : State := ⟨0xe6cd3,0xe6cd3,0x7356f,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st474112 : State := ⟨0xe74d3,0xe74d3,0x7396d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st475136 : State := ⟨0xe7cd1,0xe7cd1,0x73d6d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st476160 : State := ⟨0xe84d1,0xe84d1,0x7416d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st477184 : State := ⟨0xe8cd1,0xe8cd1,0x7456d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st478208 : State := ⟨0xe94cf,0xe94cf,0x7496c,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st479232 : State := ⟨0xe9ccd,0xe9ccd,0x74d6c,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st480256 : State := ⟨0xea4cd,0xea4cd,0x7516b,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st481280 : State := ⟨0xeaccd,0xeaccd,0x7556b,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st482304 : State := ⟨0xeb4cb,0xeb4cb,0x7596a,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st483328 : State := ⟨0xebccb,0xebccb,0x75d69,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st484352 : State := ⟨0xec4c9,0xec4c9,0x76167,0x2,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st485376 : State := ⟨0xeccc9,0xeccc9,0x76567,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st486400 : State := ⟨0xed4c9,0xed4c9,0x76965,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st487424 : State := ⟨0xedcc7,0xedcc7,0x76d65,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st488448 : State := ⟨0xee4c7,0xee4c7,0x77163,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st489472 : State := ⟨0xeecc5,0xeecc5,0x77563,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st490496 : State := ⟨0xef4c5,0xef4c5,0x77962,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st491520 : State := ⟨0xefcc5,0xefcc5,0x77d61,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st492544 : State := ⟨0xf04c3,0xf04c3,0x78161,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st493568 : State := ⟨0xf0cc1,0xf0cc1,0x7855f,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st494592 : State := ⟨0xf14c1,0xf14c1,0x7895f,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st495616 : State := ⟨0xf1cc1,0xf1cc1,0x78d5d,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st496640 : State := ⟨0xf24c1,0xf24c1,0x7915d,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st497664 : State := ⟨0xf2cbf,0xf2cbf,0x7955c,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st498688 : State := ⟨0xf34bd,0xf34bd,0x7995c,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st499712 : State := ⟨0xf3cbd,0xf3cbd,0x79d5b,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st500736 : State := ⟨0xf44bd,0xf44bd,0x7a15b,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st501760 : State := ⟨0xf4cbb,0xf4cbb,0x7a55a,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st502784 : State := ⟨0xf54bb,0xf54bb,0x7a95a,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st503808 : State := ⟨0xf5cb9,0xf5cb9,0x7ad57,0x2,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st504832 : State := ⟨0xf64b9,0xf64b9,0x7b158,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st505856 : State := ⟨0xf6cb9,0xf6cb9,0x7b556,0x2,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st506880 : State := ⟨0xf74b7,0xf74b7,0x7b957,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st507904 : State := ⟨0xf7cb7,0xf7cb7,0x7bd56,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st508928 : State := ⟨0xf84b5,0xf84b5,0x7c156,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st509952 : State := ⟨0xf8cb5,0xf8cb5,0x7c555,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st510976 : State := ⟨0xf94b5,0xf94b5,0x7c955,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st512000 : State := ⟨0xf9cb3,0xf9cb3,0x7cd54,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st513024 : State := ⟨0xfa4b3,0xfa4b3,0x7d154,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st514048 : State := ⟨0xfacb1,0xfacb1,0x7d552,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st515072 : State := ⟨0xfb4b1,0xfb4b1,0x7d952,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st516096 : State := ⟨0xfbcb1,0xfbcb1,0x7dd50,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st517120 : State := ⟨0xfc4af,0xfc4af,0x7e150,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st518144 : State := ⟨0xfccaf,0xfccaf,0x7e54f,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st519168 : State := ⟨0xfd4ad,0xfd4ad,0x7e94f,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st520192 : State := ⟨0xfdcad,0xfdcad,0x7ed4d,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st521216 : State := ⟨0xfe4ad,0xfe4ad,0x7f14d,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st522240 : State := ⟨0xfecab,0xfecab,0x7f54b,0x2,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st523264 : State := ⟨0xff4a9,0xff4a9,0x7f94c,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st524288 : State := ⟨0xffca9,0xffca9,0x7fd4b,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st525312 : State := ⟨0x1004a9,0x1004a9,0x8014a,0x0,0x13b,0x9def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st526336 : State := ⟨0x100ca9,0x100ca9,0x8054a,0x0,0x13b,0x9def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st527360 : State := ⟨0x1014a7,0x1014a7,0x8094a,0x0,0x13b,0x9def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st528384 : State := ⟨0x101ca5,0x101ca5,0x80d49,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st529408 : State := ⟨0x1024a5,0x1024a5,0x81149,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st530432 : State := ⟨0x102ca5,0x102ca5,0x81548,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st531456 : State := ⟨0x1034a5,0x1034a5,0x81948,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st532480 : State := ⟨0x103ca3,0x103ca3,0x81d47,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st533504 : State := ⟨0x1044a1,0x1044a1,0x82147,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st534528 : State := ⟨0x104ca1,0x104ca1,0x82546,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st535552 : State := ⟨0x1054a1,0x1054a1,0x82945,0x0,0x13b,0x27bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st536576 : State := ⟨0x105ca1,0x105ca1,0x82d44,0x0,0x13b,0x27bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st537600 : State := ⟨0x10649f,0x10649f,0x83144,0x0,0x13b,0x27bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st538624 : State := ⟨0x106c9d,0x106c9d,0x83543,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st539648 : State := ⟨0x10749d,0x10749d,0x83943,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st540672 : State := ⟨0x107c9d,0x107c9d,0x83d42,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st541696 : State := ⟨0x10849d,0x10849d,0x84141,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st542720 : State := ⟨0x108c9b,0x108c9b,0x84540,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st543744 : State := ⟨0x109499,0x109499,0x84940,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st544768 : State := ⟨0x109c99,0x109c99,0x84d3f,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st545792 : State := ⟨0x10a499,0x10a499,0x8513f,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st546816 : State := ⟨0x10ac99,0x10ac99,0x8553b,0x2,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st547840 : State := ⟨0x10b497,0x10b497,0x8593c,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st548864 : State := ⟨0x10bc95,0x10bc95,0x85d3b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st549888 : State := ⟨0x10c495,0x10c495,0x8613b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st550912 : State := ⟨0x10cc95,0x10cc95,0x8653a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st551936 : State := ⟨0x10d495,0x10d495,0x8693a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st552960 : State := ⟨0x10dc93,0x10dc93,0x86d39,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st553984 : State := ⟨0x10e491,0x10e491,0x87138,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st555008 : State := ⟨0x10ec91,0x10ec91,0x87537,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st556032 : State := ⟨0x10f491,0x10f491,0x87937,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st557056 : State := ⟨0x10fc91,0x10fc91,0x87d35,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st558080 : State := ⟨0x11048f,0x11048f,0x88134,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st559104 : State := ⟨0x110c8d,0x110c8d,0x88533,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st560128 : State := ⟨0x11148d,0x11148d,0x88932,0x0,0x13b,0x57bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st561152 : State := ⟨0x111c8d,0x111c8d,0x88d31,0x0,0x13b,0xd7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st562176 : State := ⟨0x11248d,0x11248d,0x89130,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st563200 : State := ⟨0x112c8b,0x112c8b,0x89530,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st564224 : State := ⟨0x113489,0x113489,0x8992f,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st565248 : State := ⟨0x113c89,0x113c89,0x89d2e,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st566272 : State := ⟨0x114489,0x114489,0x8a12d,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st567296 : State := ⟨0x114c89,0x114c89,0x8a52d,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st568320 : State := ⟨0x115487,0x115487,0x8a92b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st569344 : State := ⟨0x115c85,0x115c85,0x8ad2b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st570368 : State := ⟨0x116485,0x116485,0x8b12a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st571392 : State := ⟨0x116c85,0x116c85,0x8b52a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st572416 : State := ⟨0x117485,0x117485,0x8b929,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st573440 : State := ⟨0x117c83,0x117c83,0x8bd29,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st574464 : State := ⟨0x118483,0x118483,0x8c129,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st575488 : State := ⟨0x118c81,0x118c81,0x8c529,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st576512 : State := ⟨0x119481,0x119481,0x8c928,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st577536 : State := ⟨0x119c81,0x119c81,0x8cd27,0x2,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st578560 : State := ⟨0x11a47f,0x11a47f,0x8d128,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st579584 : State := ⟨0x11ac7f,0x11ac7f,0x8d527,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st580608 : State := ⟨0x11b47d,0x11b47d,0x8d925,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st581632 : State := ⟨0x11bc7d,0x11bc7d,0x8dd24,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st582656 : State := ⟨0x11c47d,0x11c47d,0x8e123,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st583680 : State := ⟨0x11cc7b,0x11cc7b,0x8e523,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st584704 : State := ⟨0x11d47b,0x11d47b,0x8e923,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st585728 : State := ⟨0x11dc79,0x11dc79,0x8ed22,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st586752 : State := ⟨0x11e479,0x11e479,0x8f122,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st587776 : State := ⟨0x11ec79,0x11ec79,0x8f522,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st588800 : State := ⟨0x11f477,0x11f477,0x8f921,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st589824 : State := ⟨0x11fc77,0x11fc77,0x8fd20,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st590848 : State := ⟨0x120475,0x120475,0x9011f,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st591872 : State := ⟨0x120c75,0x120c75,0x9051e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st592896 : State := ⟨0x121475,0x121475,0x9091e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st593920 : State := ⟨0x121c75,0x121c75,0x90d1e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st594944 : State := ⟨0x122473,0x122473,0x9111e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st595968 : State := ⟨0x122c71,0x122c71,0x9151d,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st596992 : State := ⟨0x123471,0x123471,0x9191d,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st598016 : State := ⟨0x123c71,0x123c71,0x91d19,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st599040 : State := ⟨0x124471,0x124471,0x92119,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st600064 : State := ⟨0x124c6f,0x124c6f,0x92518,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st601088 : State := ⟨0x12546d,0x12546d,0x92918,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st602112 : State := ⟨0x125c6d,0x125c6d,0x92d17,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st603136 : State := ⟨0x12646d,0x12646d,0x93116,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st604160 : State := ⟨0x126c6d,0x126c6d,0x93516,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st605184 : State := ⟨0x12746b,0x12746b,0x93915,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st606208 : State := ⟨0x127c6b,0x127c6b,0x93d15,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st607232 : State := ⟨0x128469,0x128469,0x94114,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st608256 : State := ⟨0x128c69,0x128c69,0x94514,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st609280 : State := ⟨0x129469,0x129469,0x94913,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st610304 : State := ⟨0x129c67,0x129c67,0x94d11,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st611328 : State := ⟨0x12a467,0x12a467,0x95110,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st612352 : State := ⟨0x12ac65,0x12ac65,0x95510,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st613376 : State := ⟨0x12b465,0x12b465,0x9590d,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st614400 : State := ⟨0x12bc65,0x12bc65,0x95d0c,0x2,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st615424 : State := ⟨0x12c465,0x12c465,0x9610c,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st616448 : State := ⟨0x12cc63,0x12cc63,0x9650c,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st617472 : State := ⟨0x12d461,0x12d461,0x9690c,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st618496 : State := ⟨0x12dc61,0x12dc61,0x96d0b,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st619520 : State := ⟨0x12e461,0x12e461,0x9710b,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st620544 : State := ⟨0x12ec61,0x12ec61,0x9750a,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st621568 : State := ⟨0x12f45f,0x12f45f,0x9790a,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st622592 : State := ⟨0x12fc5f,0x12fc5f,0x97d09,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st623616 : State := ⟨0x13045d,0x13045d,0x98109,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st624640 : State := ⟨0x130c5d,0x130c5d,0x98507,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st625664 : State := ⟨0x13145d,0x13145d,0x98907,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st626688 : State := ⟨0x131c5b,0x131c5b,0x98d06,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st627712 : State := ⟨0x13245b,0x13245b,0x99106,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st628225 : State := ⟨0x13285b,0x55c,0x99307,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st628226 : State := ⟨0x13285b,0x48,0x99307,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h1024 : run 1024 st0 = some st1024 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h2048 : run 1024 st1024 = some st2048 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h3072 : run 1024 st2048 = some st3072 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4096 : run 1024 st3072 = some st4096 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h5120 : run 1024 st4096 = some st5120 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6144 : run 1024 st5120 = some st6144 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h7168 : run 1024 st6144 = some st7168 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8192 : run 1024 st7168 = some st8192 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h9216 : run 1024 st8192 = some st9216 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h10240 : run 1024 st9216 = some st10240 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h11264 : run 1024 st10240 = some st11264 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h12288 : run 1024 st11264 = some st12288 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h13312 : run 1024 st12288 = some st13312 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h14336 : run 1024 st13312 = some st14336 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h15360 : run 1024 st14336 = some st15360 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h16384 : run 1024 st15360 = some st16384 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h17408 : run 1024 st16384 = some st17408 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h18432 : run 1024 st17408 = some st18432 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h19456 : run 1024 st18432 = some st19456 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h20480 : run 1024 st19456 = some st20480 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h21504 : run 1024 st20480 = some st21504 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h22528 : run 1024 st21504 = some st22528 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h23552 : run 1024 st22528 = some st23552 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h24576 : run 1024 st23552 = some st24576 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h25600 : run 1024 st24576 = some st25600 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h26624 : run 1024 st25600 = some st26624 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h27648 : run 1024 st26624 = some st27648 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h28672 : run 1024 st27648 = some st28672 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h29696 : run 1024 st28672 = some st29696 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h30720 : run 1024 st29696 = some st30720 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h31744 : run 1024 st30720 = some st31744 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h32768 : run 1024 st31744 = some st32768 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h33792 : run 1024 st32768 = some st33792 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h34816 : run 1024 st33792 = some st34816 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h35840 : run 1024 st34816 = some st35840 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h36864 : run 1024 st35840 = some st36864 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h37888 : run 1024 st36864 = some st37888 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h38912 : run 1024 st37888 = some st38912 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h39936 : run 1024 st38912 = some st39936 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h40960 : run 1024 st39936 = some st40960 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h41984 : run 1024 st40960 = some st41984 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h43008 : run 1024 st41984 = some st43008 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h44032 : run 1024 st43008 = some st44032 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h45056 : run 1024 st44032 = some st45056 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h46080 : run 1024 st45056 = some st46080 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h47104 : run 1024 st46080 = some st47104 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h48128 : run 1024 st47104 = some st48128 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h49152 : run 1024 st48128 = some st49152 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h50176 : run 1024 st49152 = some st50176 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h51200 : run 1024 st50176 = some st51200 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h52224 : run 1024 st51200 = some st52224 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h53248 : run 1024 st52224 = some st53248 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h54272 : run 1024 st53248 = some st54272 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h55296 : run 1024 st54272 = some st55296 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h56320 : run 1024 st55296 = some st56320 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h57344 : run 1024 st56320 = some st57344 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h58368 : run 1024 st57344 = some st58368 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h59392 : run 1024 st58368 = some st59392 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h60416 : run 1024 st59392 = some st60416 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h61440 : run 1024 st60416 = some st61440 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h62464 : run 1024 st61440 = some st62464 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h63488 : run 1024 st62464 = some st63488 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h64512 : run 1024 st63488 = some st64512 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h65536 : run 1024 st64512 = some st65536 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h66560 : run 1024 st65536 = some st66560 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h67584 : run 1024 st66560 = some st67584 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h68608 : run 1024 st67584 = some st68608 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h69632 : run 1024 st68608 = some st69632 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h70656 : run 1024 st69632 = some st70656 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h71680 : run 1024 st70656 = some st71680 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h72704 : run 1024 st71680 = some st72704 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h73728 : run 1024 st72704 = some st73728 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h74752 : run 1024 st73728 = some st74752 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h75776 : run 1024 st74752 = some st75776 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h76800 : run 1024 st75776 = some st76800 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h77824 : run 1024 st76800 = some st77824 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h78848 : run 1024 st77824 = some st78848 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h79872 : run 1024 st78848 = some st79872 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h80896 : run 1024 st79872 = some st80896 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h81920 : run 1024 st80896 = some st81920 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h82944 : run 1024 st81920 = some st82944 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h83968 : run 1024 st82944 = some st83968 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h84992 : run 1024 st83968 = some st84992 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h86016 : run 1024 st84992 = some st86016 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h87040 : run 1024 st86016 = some st87040 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h88064 : run 1024 st87040 = some st88064 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h89088 : run 1024 st88064 = some st89088 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h90112 : run 1024 st89088 = some st90112 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h91136 : run 1024 st90112 = some st91136 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h92160 : run 1024 st91136 = some st92160 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h93184 : run 1024 st92160 = some st93184 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h94208 : run 1024 st93184 = some st94208 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h95232 : run 1024 st94208 = some st95232 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h96256 : run 1024 st95232 = some st96256 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h97280 : run 1024 st96256 = some st97280 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h98304 : run 1024 st97280 = some st98304 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h99328 : run 1024 st98304 = some st99328 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h100352 : run 1024 st99328 = some st100352 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h101376 : run 1024 st100352 = some st101376 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h102400 : run 1024 st101376 = some st102400 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h103424 : run 1024 st102400 = some st103424 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h104448 : run 1024 st103424 = some st104448 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h105472 : run 1024 st104448 = some st105472 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h106496 : run 1024 st105472 = some st106496 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h107520 : run 1024 st106496 = some st107520 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h108544 : run 1024 st107520 = some st108544 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h109568 : run 1024 st108544 = some st109568 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h110592 : run 1024 st109568 = some st110592 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h111616 : run 1024 st110592 = some st111616 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h112640 : run 1024 st111616 = some st112640 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h113664 : run 1024 st112640 = some st113664 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h114688 : run 1024 st113664 = some st114688 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h115712 : run 1024 st114688 = some st115712 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h116736 : run 1024 st115712 = some st116736 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h117760 : run 1024 st116736 = some st117760 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h118784 : run 1024 st117760 = some st118784 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h119808 : run 1024 st118784 = some st119808 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h120832 : run 1024 st119808 = some st120832 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h121856 : run 1024 st120832 = some st121856 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h122880 : run 1024 st121856 = some st122880 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h123904 : run 1024 st122880 = some st123904 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h124928 : run 1024 st123904 = some st124928 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h125952 : run 1024 st124928 = some st125952 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h126976 : run 1024 st125952 = some st126976 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h128000 : run 1024 st126976 = some st128000 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h129024 : run 1024 st128000 = some st129024 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h130048 : run 1024 st129024 = some st130048 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h131072 : run 1024 st130048 = some st131072 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h132096 : run 1024 st131072 = some st132096 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h133120 : run 1024 st132096 = some st133120 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h134144 : run 1024 st133120 = some st134144 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h135168 : run 1024 st134144 = some st135168 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h136192 : run 1024 st135168 = some st136192 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h137216 : run 1024 st136192 = some st137216 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h138240 : run 1024 st137216 = some st138240 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h139264 : run 1024 st138240 = some st139264 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h140288 : run 1024 st139264 = some st140288 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h141312 : run 1024 st140288 = some st141312 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h142336 : run 1024 st141312 = some st142336 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h143360 : run 1024 st142336 = some st143360 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h144384 : run 1024 st143360 = some st144384 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h145408 : run 1024 st144384 = some st145408 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h146432 : run 1024 st145408 = some st146432 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h147456 : run 1024 st146432 = some st147456 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h148480 : run 1024 st147456 = some st148480 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h149504 : run 1024 st148480 = some st149504 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h150528 : run 1024 st149504 = some st150528 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h151552 : run 1024 st150528 = some st151552 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h152576 : run 1024 st151552 = some st152576 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h153600 : run 1024 st152576 = some st153600 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h154624 : run 1024 st153600 = some st154624 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h155648 : run 1024 st154624 = some st155648 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h156672 : run 1024 st155648 = some st156672 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h157696 : run 1024 st156672 = some st157696 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h158720 : run 1024 st157696 = some st158720 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h159744 : run 1024 st158720 = some st159744 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h160768 : run 1024 st159744 = some st160768 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h161792 : run 1024 st160768 = some st161792 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h162816 : run 1024 st161792 = some st162816 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h163840 : run 1024 st162816 = some st163840 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h164864 : run 1024 st163840 = some st164864 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h165888 : run 1024 st164864 = some st165888 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h166912 : run 1024 st165888 = some st166912 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h167936 : run 1024 st166912 = some st167936 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h168960 : run 1024 st167936 = some st168960 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h169984 : run 1024 st168960 = some st169984 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h171008 : run 1024 st169984 = some st171008 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h172032 : run 1024 st171008 = some st172032 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h173056 : run 1024 st172032 = some st173056 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h174080 : run 1024 st173056 = some st174080 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h175104 : run 1024 st174080 = some st175104 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h176128 : run 1024 st175104 = some st176128 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h177152 : run 1024 st176128 = some st177152 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h178176 : run 1024 st177152 = some st178176 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h179200 : run 1024 st178176 = some st179200 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h180224 : run 1024 st179200 = some st180224 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h181248 : run 1024 st180224 = some st181248 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h182272 : run 1024 st181248 = some st182272 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h183296 : run 1024 st182272 = some st183296 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h184320 : run 1024 st183296 = some st184320 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h185344 : run 1024 st184320 = some st185344 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h186368 : run 1024 st185344 = some st186368 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h187392 : run 1024 st186368 = some st187392 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h188416 : run 1024 st187392 = some st188416 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h189440 : run 1024 st188416 = some st189440 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h190464 : run 1024 st189440 = some st190464 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h191488 : run 1024 st190464 = some st191488 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h192512 : run 1024 st191488 = some st192512 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h193536 : run 1024 st192512 = some st193536 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h194560 : run 1024 st193536 = some st194560 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h195584 : run 1024 st194560 = some st195584 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h196608 : run 1024 st195584 = some st196608 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h197632 : run 1024 st196608 = some st197632 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h198656 : run 1024 st197632 = some st198656 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h199680 : run 1024 st198656 = some st199680 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h200704 : run 1024 st199680 = some st200704 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h201728 : run 1024 st200704 = some st201728 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h202752 : run 1024 st201728 = some st202752 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h203776 : run 1024 st202752 = some st203776 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h204800 : run 1024 st203776 = some st204800 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h205824 : run 1024 st204800 = some st205824 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h206848 : run 1024 st205824 = some st206848 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h207872 : run 1024 st206848 = some st207872 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h208896 : run 1024 st207872 = some st208896 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h209920 : run 1024 st208896 = some st209920 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h210944 : run 1024 st209920 = some st210944 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h211968 : run 1024 st210944 = some st211968 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h212992 : run 1024 st211968 = some st212992 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h214016 : run 1024 st212992 = some st214016 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h215040 : run 1024 st214016 = some st215040 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h216064 : run 1024 st215040 = some st216064 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h217088 : run 1024 st216064 = some st217088 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h218112 : run 1024 st217088 = some st218112 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h219136 : run 1024 st218112 = some st219136 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h220160 : run 1024 st219136 = some st220160 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h221184 : run 1024 st220160 = some st221184 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h222208 : run 1024 st221184 = some st222208 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h223232 : run 1024 st222208 = some st223232 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h224256 : run 1024 st223232 = some st224256 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h225280 : run 1024 st224256 = some st225280 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h226304 : run 1024 st225280 = some st226304 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h227328 : run 1024 st226304 = some st227328 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h228352 : run 1024 st227328 = some st228352 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h229376 : run 1024 st228352 = some st229376 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h230400 : run 1024 st229376 = some st230400 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h231424 : run 1024 st230400 = some st231424 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h232448 : run 1024 st231424 = some st232448 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h233472 : run 1024 st232448 = some st233472 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h234496 : run 1024 st233472 = some st234496 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h235520 : run 1024 st234496 = some st235520 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h236544 : run 1024 st235520 = some st236544 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h237568 : run 1024 st236544 = some st237568 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h238592 : run 1024 st237568 = some st238592 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h239616 : run 1024 st238592 = some st239616 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h240640 : run 1024 st239616 = some st240640 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h241664 : run 1024 st240640 = some st241664 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h242688 : run 1024 st241664 = some st242688 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h243712 : run 1024 st242688 = some st243712 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h244736 : run 1024 st243712 = some st244736 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h245760 : run 1024 st244736 = some st245760 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h246784 : run 1024 st245760 = some st246784 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h247808 : run 1024 st246784 = some st247808 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h248832 : run 1024 st247808 = some st248832 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h249856 : run 1024 st248832 = some st249856 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h250880 : run 1024 st249856 = some st250880 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h251904 : run 1024 st250880 = some st251904 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h252928 : run 1024 st251904 = some st252928 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h253952 : run 1024 st252928 = some st253952 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h254976 : run 1024 st253952 = some st254976 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h256000 : run 1024 st254976 = some st256000 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h257024 : run 1024 st256000 = some st257024 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h258048 : run 1024 st257024 = some st258048 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h259072 : run 1024 st258048 = some st259072 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h260096 : run 1024 st259072 = some st260096 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h261120 : run 1024 st260096 = some st261120 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h262144 : run 1024 st261120 = some st262144 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h263168 : run 1024 st262144 = some st263168 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h264192 : run 1024 st263168 = some st264192 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h265216 : run 1024 st264192 = some st265216 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h266240 : run 1024 st265216 = some st266240 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h267264 : run 1024 st266240 = some st267264 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h268288 : run 1024 st267264 = some st268288 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h269312 : run 1024 st268288 = some st269312 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h270336 : run 1024 st269312 = some st270336 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h271360 : run 1024 st270336 = some st271360 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h272384 : run 1024 st271360 = some st272384 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h273408 : run 1024 st272384 = some st273408 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h274432 : run 1024 st273408 = some st274432 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h275456 : run 1024 st274432 = some st275456 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h276480 : run 1024 st275456 = some st276480 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h277504 : run 1024 st276480 = some st277504 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h278528 : run 1024 st277504 = some st278528 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h279552 : run 1024 st278528 = some st279552 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h280576 : run 1024 st279552 = some st280576 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h281600 : run 1024 st280576 = some st281600 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h282624 : run 1024 st281600 = some st282624 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h283648 : run 1024 st282624 = some st283648 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h284672 : run 1024 st283648 = some st284672 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h285696 : run 1024 st284672 = some st285696 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h286720 : run 1024 st285696 = some st286720 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h287744 : run 1024 st286720 = some st287744 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h288768 : run 1024 st287744 = some st288768 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h289792 : run 1024 st288768 = some st289792 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h290816 : run 1024 st289792 = some st290816 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h291840 : run 1024 st290816 = some st291840 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h292864 : run 1024 st291840 = some st292864 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h293888 : run 1024 st292864 = some st293888 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h294912 : run 1024 st293888 = some st294912 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h295936 : run 1024 st294912 = some st295936 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h296960 : run 1024 st295936 = some st296960 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h297984 : run 1024 st296960 = some st297984 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h299008 : run 1024 st297984 = some st299008 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h300032 : run 1024 st299008 = some st300032 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h301056 : run 1024 st300032 = some st301056 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h302080 : run 1024 st301056 = some st302080 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h303104 : run 1024 st302080 = some st303104 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h304128 : run 1024 st303104 = some st304128 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h305152 : run 1024 st304128 = some st305152 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h306176 : run 1024 st305152 = some st306176 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h307200 : run 1024 st306176 = some st307200 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h308224 : run 1024 st307200 = some st308224 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h309248 : run 1024 st308224 = some st309248 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h310272 : run 1024 st309248 = some st310272 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h311296 : run 1024 st310272 = some st311296 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h312320 : run 1024 st311296 = some st312320 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h313344 : run 1024 st312320 = some st313344 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h314368 : run 1024 st313344 = some st314368 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h315392 : run 1024 st314368 = some st315392 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h316416 : run 1024 st315392 = some st316416 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h317440 : run 1024 st316416 = some st317440 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h318464 : run 1024 st317440 = some st318464 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h319488 : run 1024 st318464 = some st319488 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h320512 : run 1024 st319488 = some st320512 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h321536 : run 1024 st320512 = some st321536 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h322560 : run 1024 st321536 = some st322560 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h323584 : run 1024 st322560 = some st323584 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h324608 : run 1024 st323584 = some st324608 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h325632 : run 1024 st324608 = some st325632 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h326656 : run 1024 st325632 = some st326656 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h327680 : run 1024 st326656 = some st327680 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h328704 : run 1024 st327680 = some st328704 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h329728 : run 1024 st328704 = some st329728 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h330752 : run 1024 st329728 = some st330752 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h331776 : run 1024 st330752 = some st331776 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h332800 : run 1024 st331776 = some st332800 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h333824 : run 1024 st332800 = some st333824 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h334848 : run 1024 st333824 = some st334848 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h335872 : run 1024 st334848 = some st335872 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h336896 : run 1024 st335872 = some st336896 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h337920 : run 1024 st336896 = some st337920 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h338944 : run 1024 st337920 = some st338944 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h339968 : run 1024 st338944 = some st339968 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h340992 : run 1024 st339968 = some st340992 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h342016 : run 1024 st340992 = some st342016 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h343040 : run 1024 st342016 = some st343040 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h344064 : run 1024 st343040 = some st344064 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h345088 : run 1024 st344064 = some st345088 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h346112 : run 1024 st345088 = some st346112 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h347136 : run 1024 st346112 = some st347136 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h348160 : run 1024 st347136 = some st348160 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h349184 : run 1024 st348160 = some st349184 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h350208 : run 1024 st349184 = some st350208 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h351232 : run 1024 st350208 = some st351232 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h352256 : run 1024 st351232 = some st352256 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h353280 : run 1024 st352256 = some st353280 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h354304 : run 1024 st353280 = some st354304 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h355328 : run 1024 st354304 = some st355328 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h356352 : run 1024 st355328 = some st356352 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h357376 : run 1024 st356352 = some st357376 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h358400 : run 1024 st357376 = some st358400 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h359424 : run 1024 st358400 = some st359424 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h360448 : run 1024 st359424 = some st360448 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h361472 : run 1024 st360448 = some st361472 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h362496 : run 1024 st361472 = some st362496 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h363520 : run 1024 st362496 = some st363520 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h364544 : run 1024 st363520 = some st364544 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h365568 : run 1024 st364544 = some st365568 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h366592 : run 1024 st365568 = some st366592 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h367616 : run 1024 st366592 = some st367616 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h368640 : run 1024 st367616 = some st368640 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h369664 : run 1024 st368640 = some st369664 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h370688 : run 1024 st369664 = some st370688 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h371712 : run 1024 st370688 = some st371712 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h372736 : run 1024 st371712 = some st372736 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h373760 : run 1024 st372736 = some st373760 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h374784 : run 1024 st373760 = some st374784 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h375808 : run 1024 st374784 = some st375808 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h376832 : run 1024 st375808 = some st376832 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h377856 : run 1024 st376832 = some st377856 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h378880 : run 1024 st377856 = some st378880 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h379904 : run 1024 st378880 = some st379904 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h380928 : run 1024 st379904 = some st380928 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h381952 : run 1024 st380928 = some st381952 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h382976 : run 1024 st381952 = some st382976 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h384000 : run 1024 st382976 = some st384000 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h385024 : run 1024 st384000 = some st385024 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h386048 : run 1024 st385024 = some st386048 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h387072 : run 1024 st386048 = some st387072 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h388096 : run 1024 st387072 = some st388096 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h389120 : run 1024 st388096 = some st389120 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h390144 : run 1024 st389120 = some st390144 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h391168 : run 1024 st390144 = some st391168 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h392192 : run 1024 st391168 = some st392192 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h393216 : run 1024 st392192 = some st393216 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h394240 : run 1024 st393216 = some st394240 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h395264 : run 1024 st394240 = some st395264 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h396288 : run 1024 st395264 = some st396288 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h397312 : run 1024 st396288 = some st397312 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h398336 : run 1024 st397312 = some st398336 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h399360 : run 1024 st398336 = some st399360 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h400384 : run 1024 st399360 = some st400384 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h401408 : run 1024 st400384 = some st401408 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h402432 : run 1024 st401408 = some st402432 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h403456 : run 1024 st402432 = some st403456 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h404480 : run 1024 st403456 = some st404480 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h405504 : run 1024 st404480 = some st405504 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h406528 : run 1024 st405504 = some st406528 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h407552 : run 1024 st406528 = some st407552 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h408576 : run 1024 st407552 = some st408576 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h409600 : run 1024 st408576 = some st409600 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h410624 : run 1024 st409600 = some st410624 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h411648 : run 1024 st410624 = some st411648 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h412672 : run 1024 st411648 = some st412672 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h413696 : run 1024 st412672 = some st413696 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h414720 : run 1024 st413696 = some st414720 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h415744 : run 1024 st414720 = some st415744 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h416768 : run 1024 st415744 = some st416768 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h417792 : run 1024 st416768 = some st417792 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h418816 : run 1024 st417792 = some st418816 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h419840 : run 1024 st418816 = some st419840 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h420864 : run 1024 st419840 = some st420864 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h421888 : run 1024 st420864 = some st421888 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h422912 : run 1024 st421888 = some st422912 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h423936 : run 1024 st422912 = some st423936 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h424960 : run 1024 st423936 = some st424960 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h425984 : run 1024 st424960 = some st425984 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h427008 : run 1024 st425984 = some st427008 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h428032 : run 1024 st427008 = some st428032 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h429056 : run 1024 st428032 = some st429056 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h430080 : run 1024 st429056 = some st430080 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h431104 : run 1024 st430080 = some st431104 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h432128 : run 1024 st431104 = some st432128 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h433152 : run 1024 st432128 = some st433152 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h434176 : run 1024 st433152 = some st434176 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h435200 : run 1024 st434176 = some st435200 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h436224 : run 1024 st435200 = some st436224 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h437248 : run 1024 st436224 = some st437248 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h438272 : run 1024 st437248 = some st438272 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h439296 : run 1024 st438272 = some st439296 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h440320 : run 1024 st439296 = some st440320 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h441344 : run 1024 st440320 = some st441344 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h442368 : run 1024 st441344 = some st442368 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h443392 : run 1024 st442368 = some st443392 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h444416 : run 1024 st443392 = some st444416 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h445440 : run 1024 st444416 = some st445440 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h446464 : run 1024 st445440 = some st446464 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h447488 : run 1024 st446464 = some st447488 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h448512 : run 1024 st447488 = some st448512 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h449536 : run 1024 st448512 = some st449536 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h450560 : run 1024 st449536 = some st450560 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h451584 : run 1024 st450560 = some st451584 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h452608 : run 1024 st451584 = some st452608 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h453632 : run 1024 st452608 = some st453632 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h454656 : run 1024 st453632 = some st454656 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h455680 : run 1024 st454656 = some st455680 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h456704 : run 1024 st455680 = some st456704 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h457728 : run 1024 st456704 = some st457728 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h458752 : run 1024 st457728 = some st458752 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h459776 : run 1024 st458752 = some st459776 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h460800 : run 1024 st459776 = some st460800 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h461824 : run 1024 st460800 = some st461824 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h462848 : run 1024 st461824 = some st462848 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h463872 : run 1024 st462848 = some st463872 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h464896 : run 1024 st463872 = some st464896 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h465920 : run 1024 st464896 = some st465920 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h466944 : run 1024 st465920 = some st466944 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h467968 : run 1024 st466944 = some st467968 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h468992 : run 1024 st467968 = some st468992 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h470016 : run 1024 st468992 = some st470016 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h471040 : run 1024 st470016 = some st471040 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h472064 : run 1024 st471040 = some st472064 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h473088 : run 1024 st472064 = some st473088 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h474112 : run 1024 st473088 = some st474112 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h475136 : run 1024 st474112 = some st475136 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h476160 : run 1024 st475136 = some st476160 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h477184 : run 1024 st476160 = some st477184 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h478208 : run 1024 st477184 = some st478208 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h479232 : run 1024 st478208 = some st479232 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h480256 : run 1024 st479232 = some st480256 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h481280 : run 1024 st480256 = some st481280 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h482304 : run 1024 st481280 = some st482304 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h483328 : run 1024 st482304 = some st483328 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h484352 : run 1024 st483328 = some st484352 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h485376 : run 1024 st484352 = some st485376 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h486400 : run 1024 st485376 = some st486400 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h487424 : run 1024 st486400 = some st487424 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h488448 : run 1024 st487424 = some st488448 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h489472 : run 1024 st488448 = some st489472 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h490496 : run 1024 st489472 = some st490496 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h491520 : run 1024 st490496 = some st491520 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h492544 : run 1024 st491520 = some st492544 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h493568 : run 1024 st492544 = some st493568 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h494592 : run 1024 st493568 = some st494592 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h495616 : run 1024 st494592 = some st495616 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h496640 : run 1024 st495616 = some st496640 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h497664 : run 1024 st496640 = some st497664 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h498688 : run 1024 st497664 = some st498688 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h499712 : run 1024 st498688 = some st499712 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h500736 : run 1024 st499712 = some st500736 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h501760 : run 1024 st500736 = some st501760 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h502784 : run 1024 st501760 = some st502784 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h503808 : run 1024 st502784 = some st503808 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h504832 : run 1024 st503808 = some st504832 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h505856 : run 1024 st504832 = some st505856 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h506880 : run 1024 st505856 = some st506880 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h507904 : run 1024 st506880 = some st507904 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h508928 : run 1024 st507904 = some st508928 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h509952 : run 1024 st508928 = some st509952 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h510976 : run 1024 st509952 = some st510976 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h512000 : run 1024 st510976 = some st512000 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h513024 : run 1024 st512000 = some st513024 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h514048 : run 1024 st513024 = some st514048 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h515072 : run 1024 st514048 = some st515072 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h516096 : run 1024 st515072 = some st516096 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h517120 : run 1024 st516096 = some st517120 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h518144 : run 1024 st517120 = some st518144 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h519168 : run 1024 st518144 = some st519168 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h520192 : run 1024 st519168 = some st520192 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h521216 : run 1024 st520192 = some st521216 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h522240 : run 1024 st521216 = some st522240 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h523264 : run 1024 st522240 = some st523264 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h524288 : run 1024 st523264 = some st524288 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h525312 : run 1024 st524288 = some st525312 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h526336 : run 1024 st525312 = some st526336 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h527360 : run 1024 st526336 = some st527360 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h528384 : run 1024 st527360 = some st528384 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h529408 : run 1024 st528384 = some st529408 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h530432 : run 1024 st529408 = some st530432 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h531456 : run 1024 st530432 = some st531456 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h532480 : run 1024 st531456 = some st532480 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h533504 : run 1024 st532480 = some st533504 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h534528 : run 1024 st533504 = some st534528 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h535552 : run 1024 st534528 = some st535552 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h536576 : run 1024 st535552 = some st536576 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h537600 : run 1024 st536576 = some st537600 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h538624 : run 1024 st537600 = some st538624 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h539648 : run 1024 st538624 = some st539648 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h540672 : run 1024 st539648 = some st540672 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h541696 : run 1024 st540672 = some st541696 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h542720 : run 1024 st541696 = some st542720 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h543744 : run 1024 st542720 = some st543744 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h544768 : run 1024 st543744 = some st544768 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h545792 : run 1024 st544768 = some st545792 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h546816 : run 1024 st545792 = some st546816 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h547840 : run 1024 st546816 = some st547840 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h548864 : run 1024 st547840 = some st548864 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h549888 : run 1024 st548864 = some st549888 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h550912 : run 1024 st549888 = some st550912 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h551936 : run 1024 st550912 = some st551936 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h552960 : run 1024 st551936 = some st552960 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h553984 : run 1024 st552960 = some st553984 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h555008 : run 1024 st553984 = some st555008 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h556032 : run 1024 st555008 = some st556032 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h557056 : run 1024 st556032 = some st557056 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h558080 : run 1024 st557056 = some st558080 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h559104 : run 1024 st558080 = some st559104 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h560128 : run 1024 st559104 = some st560128 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h561152 : run 1024 st560128 = some st561152 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h562176 : run 1024 st561152 = some st562176 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h563200 : run 1024 st562176 = some st563200 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h564224 : run 1024 st563200 = some st564224 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h565248 : run 1024 st564224 = some st565248 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h566272 : run 1024 st565248 = some st566272 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h567296 : run 1024 st566272 = some st567296 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h568320 : run 1024 st567296 = some st568320 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h569344 : run 1024 st568320 = some st569344 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h570368 : run 1024 st569344 = some st570368 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h571392 : run 1024 st570368 = some st571392 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h572416 : run 1024 st571392 = some st572416 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h573440 : run 1024 st572416 = some st573440 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h574464 : run 1024 st573440 = some st574464 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h575488 : run 1024 st574464 = some st575488 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h576512 : run 1024 st575488 = some st576512 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h577536 : run 1024 st576512 = some st577536 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h578560 : run 1024 st577536 = some st578560 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h579584 : run 1024 st578560 = some st579584 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h580608 : run 1024 st579584 = some st580608 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h581632 : run 1024 st580608 = some st581632 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h582656 : run 1024 st581632 = some st582656 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h583680 : run 1024 st582656 = some st583680 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h584704 : run 1024 st583680 = some st584704 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h585728 : run 1024 st584704 = some st585728 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h586752 : run 1024 st585728 = some st586752 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h587776 : run 1024 st586752 = some st587776 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h588800 : run 1024 st587776 = some st588800 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h589824 : run 1024 st588800 = some st589824 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h590848 : run 1024 st589824 = some st590848 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h591872 : run 1024 st590848 = some st591872 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h592896 : run 1024 st591872 = some st592896 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h593920 : run 1024 st592896 = some st593920 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h594944 : run 1024 st593920 = some st594944 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h595968 : run 1024 st594944 = some st595968 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h596992 : run 1024 st595968 = some st596992 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h598016 : run 1024 st596992 = some st598016 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h599040 : run 1024 st598016 = some st599040 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h600064 : run 1024 st599040 = some st600064 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h601088 : run 1024 st600064 = some st601088 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h602112 : run 1024 st601088 = some st602112 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h603136 : run 1024 st602112 = some st603136 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h604160 : run 1024 st603136 = some st604160 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h605184 : run 1024 st604160 = some st605184 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h606208 : run 1024 st605184 = some st606208 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h607232 : run 1024 st606208 = some st607232 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h608256 : run 1024 st607232 = some st608256 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h609280 : run 1024 st608256 = some st609280 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h610304 : run 1024 st609280 = some st610304 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h611328 : run 1024 st610304 = some st611328 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h612352 : run 1024 st611328 = some st612352 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h613376 : run 1024 st612352 = some st613376 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h614400 : run 1024 st613376 = some st614400 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h615424 : run 1024 st614400 = some st615424 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h616448 : run 1024 st615424 = some st616448 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h617472 : run 1024 st616448 = some st617472 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h618496 : run 1024 st617472 = some st618496 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h619520 : run 1024 st618496 = some st619520 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h620544 : run 1024 st619520 = some st620544 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h621568 : run 1024 st620544 = some st621568 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h622592 : run 1024 st621568 = some st622592 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h623616 : run 1024 st622592 = some st623616 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h624640 : run 1024 st623616 = some st624640 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h625664 : run 1024 st624640 = some st625664 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h626688 : run 1024 st625664 = some st626688 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h627712 : run 1024 st626688 = some st627712 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h628225 : run 513 st627712 = some st628225 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h628226 : run 1 st628225 = some st628226 := runQuick_sound (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exactReplay : run 628226 st0 = some st628226 := (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h1024 h2048) (mergeRuns h3072 h4096)) (mergeRuns (mergeRuns h5120 h6144) (mergeRuns h7168 (mergeRuns h8192 h9216)))) (mergeRuns (mergeRuns (mergeRuns h10240 h11264) (mergeRuns h12288 (mergeRuns h13312 h14336))) (mergeRuns (mergeRuns h15360 h16384) (mergeRuns h17408 (mergeRuns h18432 h19456))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h20480 h21504) (mergeRuns h22528 h23552)) (mergeRuns (mergeRuns h24576 h25600) (mergeRuns h26624 (mergeRuns h27648 h28672)))) (mergeRuns (mergeRuns (mergeRuns h29696 h30720) (mergeRuns h31744 (mergeRuns h32768 h33792))) (mergeRuns (mergeRuns h34816 h35840) (mergeRuns h36864 (mergeRuns h37888 h38912)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h39936 h40960) (mergeRuns h41984 h43008)) (mergeRuns (mergeRuns h44032 h45056) (mergeRuns h46080 (mergeRuns h47104 h48128)))) (mergeRuns (mergeRuns (mergeRuns h49152 h50176) (mergeRuns h51200 (mergeRuns h52224 h53248))) (mergeRuns (mergeRuns h54272 h55296) (mergeRuns h56320 (mergeRuns h57344 h58368))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h59392 h60416) (mergeRuns h61440 h62464)) (mergeRuns (mergeRuns h63488 h64512) (mergeRuns h65536 (mergeRuns h66560 h67584)))) (mergeRuns (mergeRuns (mergeRuns h68608 h69632) (mergeRuns h70656 (mergeRuns h71680 h72704))) (mergeRuns (mergeRuns h73728 h74752) (mergeRuns h75776 (mergeRuns h76800 h77824))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h78848 h79872) (mergeRuns h80896 h81920)) (mergeRuns (mergeRuns h82944 h83968) (mergeRuns h84992 (mergeRuns h86016 h87040)))) (mergeRuns (mergeRuns (mergeRuns h88064 h89088) (mergeRuns h90112 (mergeRuns h91136 h92160))) (mergeRuns (mergeRuns h93184 h94208) (mergeRuns h95232 (mergeRuns h96256 h97280))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h98304 h99328) (mergeRuns h100352 h101376)) (mergeRuns (mergeRuns h102400 h103424) (mergeRuns h104448 (mergeRuns h105472 h106496)))) (mergeRuns (mergeRuns (mergeRuns h107520 h108544) (mergeRuns h109568 (mergeRuns h110592 h111616))) (mergeRuns (mergeRuns h112640 h113664) (mergeRuns h114688 (mergeRuns h115712 h116736)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h117760 h118784) (mergeRuns h119808 h120832)) (mergeRuns (mergeRuns h121856 h122880) (mergeRuns h123904 (mergeRuns h124928 h125952)))) (mergeRuns (mergeRuns (mergeRuns h126976 h128000) (mergeRuns h129024 (mergeRuns h130048 h131072))) (mergeRuns (mergeRuns h132096 h133120) (mergeRuns h134144 (mergeRuns h135168 h136192))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h137216 h138240) (mergeRuns h139264 (mergeRuns h140288 h141312))) (mergeRuns (mergeRuns h142336 h143360) (mergeRuns h144384 (mergeRuns h145408 h146432)))) (mergeRuns (mergeRuns (mergeRuns h147456 h148480) (mergeRuns h149504 (mergeRuns h150528 h151552))) (mergeRuns (mergeRuns h152576 h153600) (mergeRuns h154624 (mergeRuns h155648 h156672)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h157696 h158720) (mergeRuns h159744 h160768)) (mergeRuns (mergeRuns h161792 h162816) (mergeRuns h163840 (mergeRuns h164864 h165888)))) (mergeRuns (mergeRuns (mergeRuns h166912 h167936) (mergeRuns h168960 (mergeRuns h169984 h171008))) (mergeRuns (mergeRuns h172032 h173056) (mergeRuns h174080 (mergeRuns h175104 h176128))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h177152 h178176) (mergeRuns h179200 h180224)) (mergeRuns (mergeRuns h181248 h182272) (mergeRuns h183296 (mergeRuns h184320 h185344)))) (mergeRuns (mergeRuns (mergeRuns h186368 h187392) (mergeRuns h188416 (mergeRuns h189440 h190464))) (mergeRuns (mergeRuns h191488 h192512) (mergeRuns h193536 (mergeRuns h194560 h195584)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h196608 h197632) (mergeRuns h198656 h199680)) (mergeRuns (mergeRuns h200704 h201728) (mergeRuns h202752 (mergeRuns h203776 h204800)))) (mergeRuns (mergeRuns (mergeRuns h205824 h206848) (mergeRuns h207872 (mergeRuns h208896 h209920))) (mergeRuns (mergeRuns h210944 h211968) (mergeRuns h212992 (mergeRuns h214016 h215040))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h216064 h217088) (mergeRuns h218112 (mergeRuns h219136 h220160))) (mergeRuns (mergeRuns h221184 h222208) (mergeRuns h223232 (mergeRuns h224256 h225280)))) (mergeRuns (mergeRuns (mergeRuns h226304 h227328) (mergeRuns h228352 (mergeRuns h229376 h230400))) (mergeRuns (mergeRuns h231424 h232448) (mergeRuns h233472 (mergeRuns h234496 h235520))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h236544 h237568) (mergeRuns h238592 h239616)) (mergeRuns (mergeRuns h240640 h241664) (mergeRuns h242688 (mergeRuns h243712 h244736)))) (mergeRuns (mergeRuns (mergeRuns h245760 h246784) (mergeRuns h247808 (mergeRuns h248832 h249856))) (mergeRuns (mergeRuns h250880 h251904) (mergeRuns h252928 (mergeRuns h253952 h254976))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h256000 h257024) (mergeRuns h258048 h259072)) (mergeRuns (mergeRuns h260096 h261120) (mergeRuns h262144 (mergeRuns h263168 h264192)))) (mergeRuns (mergeRuns (mergeRuns h265216 h266240) (mergeRuns h267264 (mergeRuns h268288 h269312))) (mergeRuns (mergeRuns h270336 h271360) (mergeRuns h272384 (mergeRuns h273408 h274432)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h275456 h276480) (mergeRuns h277504 h278528)) (mergeRuns (mergeRuns h279552 h280576) (mergeRuns h281600 (mergeRuns h282624 h283648)))) (mergeRuns (mergeRuns (mergeRuns h284672 h285696) (mergeRuns h286720 (mergeRuns h287744 h288768))) (mergeRuns (mergeRuns h289792 h290816) (mergeRuns h291840 (mergeRuns h292864 h293888))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h294912 h295936) (mergeRuns h296960 (mergeRuns h297984 h299008))) (mergeRuns (mergeRuns h300032 h301056) (mergeRuns h302080 (mergeRuns h303104 h304128)))) (mergeRuns (mergeRuns (mergeRuns h305152 h306176) (mergeRuns h307200 (mergeRuns h308224 h309248))) (mergeRuns (mergeRuns h310272 h311296) (mergeRuns h312320 (mergeRuns h313344 h314368))))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h315392 h316416) (mergeRuns h317440 h318464)) (mergeRuns (mergeRuns h319488 h320512) (mergeRuns h321536 (mergeRuns h322560 h323584)))) (mergeRuns (mergeRuns (mergeRuns h324608 h325632) (mergeRuns h326656 (mergeRuns h327680 h328704))) (mergeRuns (mergeRuns h329728 h330752) (mergeRuns h331776 (mergeRuns h332800 h333824))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h334848 h335872) (mergeRuns h336896 h337920)) (mergeRuns (mergeRuns h338944 h339968) (mergeRuns h340992 (mergeRuns h342016 h343040)))) (mergeRuns (mergeRuns (mergeRuns h344064 h345088) (mergeRuns h346112 (mergeRuns h347136 h348160))) (mergeRuns (mergeRuns h349184 h350208) (mergeRuns h351232 (mergeRuns h352256 h353280)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h354304 h355328) (mergeRuns h356352 h357376)) (mergeRuns (mergeRuns h358400 h359424) (mergeRuns h360448 (mergeRuns h361472 h362496)))) (mergeRuns (mergeRuns (mergeRuns h363520 h364544) (mergeRuns h365568 (mergeRuns h366592 h367616))) (mergeRuns (mergeRuns h368640 h369664) (mergeRuns h370688 (mergeRuns h371712 h372736))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h373760 h374784) (mergeRuns h375808 (mergeRuns h376832 h377856))) (mergeRuns (mergeRuns h378880 h379904) (mergeRuns h380928 (mergeRuns h381952 h382976)))) (mergeRuns (mergeRuns (mergeRuns h384000 h385024) (mergeRuns h386048 (mergeRuns h387072 h388096))) (mergeRuns (mergeRuns h389120 h390144) (mergeRuns h391168 (mergeRuns h392192 h393216))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h394240 h395264) (mergeRuns h396288 h397312)) (mergeRuns (mergeRuns h398336 h399360) (mergeRuns h400384 (mergeRuns h401408 h402432)))) (mergeRuns (mergeRuns (mergeRuns h403456 h404480) (mergeRuns h405504 (mergeRuns h406528 h407552))) (mergeRuns (mergeRuns h408576 h409600) (mergeRuns h410624 (mergeRuns h411648 h412672))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h413696 h414720) (mergeRuns h415744 h416768)) (mergeRuns (mergeRuns h417792 h418816) (mergeRuns h419840 (mergeRuns h420864 h421888)))) (mergeRuns (mergeRuns (mergeRuns h422912 h423936) (mergeRuns h424960 (mergeRuns h425984 h427008))) (mergeRuns (mergeRuns h428032 h429056) (mergeRuns h430080 (mergeRuns h431104 h432128)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h433152 h434176) (mergeRuns h435200 h436224)) (mergeRuns (mergeRuns h437248 h438272) (mergeRuns h439296 (mergeRuns h440320 h441344)))) (mergeRuns (mergeRuns (mergeRuns h442368 h443392) (mergeRuns h444416 (mergeRuns h445440 h446464))) (mergeRuns (mergeRuns h447488 h448512) (mergeRuns h449536 (mergeRuns h450560 h451584))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h452608 h453632) (mergeRuns h454656 (mergeRuns h455680 h456704))) (mergeRuns (mergeRuns h457728 h458752) (mergeRuns h459776 (mergeRuns h460800 h461824)))) (mergeRuns (mergeRuns (mergeRuns h462848 h463872) (mergeRuns h464896 (mergeRuns h465920 h466944))) (mergeRuns (mergeRuns h467968 h468992) (mergeRuns h470016 (mergeRuns h471040 h472064)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h473088 h474112) (mergeRuns h475136 h476160)) (mergeRuns (mergeRuns h477184 h478208) (mergeRuns h479232 (mergeRuns h480256 h481280)))) (mergeRuns (mergeRuns (mergeRuns h482304 h483328) (mergeRuns h484352 (mergeRuns h485376 h486400))) (mergeRuns (mergeRuns h487424 h488448) (mergeRuns h489472 (mergeRuns h490496 h491520))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h492544 h493568) (mergeRuns h494592 h495616)) (mergeRuns (mergeRuns h496640 h497664) (mergeRuns h498688 (mergeRuns h499712 h500736)))) (mergeRuns (mergeRuns (mergeRuns h501760 h502784) (mergeRuns h503808 (mergeRuns h504832 h505856))) (mergeRuns (mergeRuns h506880 h507904) (mergeRuns h508928 (mergeRuns h509952 h510976)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h512000 h513024) (mergeRuns h514048 h515072)) (mergeRuns (mergeRuns h516096 h517120) (mergeRuns h518144 (mergeRuns h519168 h520192)))) (mergeRuns (mergeRuns (mergeRuns h521216 h522240) (mergeRuns h523264 (mergeRuns h524288 h525312))) (mergeRuns (mergeRuns h526336 h527360) (mergeRuns h528384 (mergeRuns h529408 h530432))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h531456 h532480) (mergeRuns h533504 (mergeRuns h534528 h535552))) (mergeRuns (mergeRuns h536576 h537600) (mergeRuns h538624 (mergeRuns h539648 h540672)))) (mergeRuns (mergeRuns (mergeRuns h541696 h542720) (mergeRuns h543744 (mergeRuns h544768 h545792))) (mergeRuns (mergeRuns h546816 h547840) (mergeRuns h548864 (mergeRuns h549888 h550912))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h551936 h552960) (mergeRuns h553984 h555008)) (mergeRuns (mergeRuns h556032 h557056) (mergeRuns h558080 (mergeRuns h559104 h560128)))) (mergeRuns (mergeRuns (mergeRuns h561152 h562176) (mergeRuns h563200 (mergeRuns h564224 h565248))) (mergeRuns (mergeRuns h566272 h567296) (mergeRuns h568320 (mergeRuns h569344 h570368))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h571392 h572416) (mergeRuns h573440 h574464)) (mergeRuns (mergeRuns h575488 h576512) (mergeRuns h577536 (mergeRuns h578560 h579584)))) (mergeRuns (mergeRuns (mergeRuns h580608 h581632) (mergeRuns h582656 (mergeRuns h583680 h584704))) (mergeRuns (mergeRuns h585728 h586752) (mergeRuns h587776 (mergeRuns h588800 h589824)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h590848 h591872) (mergeRuns h592896 h593920)) (mergeRuns (mergeRuns h594944 h595968) (mergeRuns h596992 (mergeRuns h598016 h599040)))) (mergeRuns (mergeRuns (mergeRuns h600064 h601088) (mergeRuns h602112 (mergeRuns h603136 h604160))) (mergeRuns (mergeRuns h605184 h606208) (mergeRuns h607232 (mergeRuns h608256 h609280))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h610304 h611328) (mergeRuns h612352 (mergeRuns h613376 h614400))) (mergeRuns (mergeRuns h615424 h616448) (mergeRuns h617472 (mergeRuns h618496 h619520)))) (mergeRuns (mergeRuns (mergeRuns h620544 h621568) (mergeRuns h622592 (mergeRuns h623616 h624640))) (mergeRuns (mergeRuns h625664 h626688) (mergeRuns h627712 (mergeRuns h628225 h628226))))))))))
end A355269

/- ExactPrefix -/
namespace A355269
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exactPrefix : run 628225 st0 = some st628225 := (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h1024 h2048) (mergeRuns h3072 h4096)) (mergeRuns (mergeRuns h5120 h6144) (mergeRuns h7168 (mergeRuns h8192 h9216)))) (mergeRuns (mergeRuns (mergeRuns h10240 h11264) (mergeRuns h12288 (mergeRuns h13312 h14336))) (mergeRuns (mergeRuns h15360 h16384) (mergeRuns h17408 (mergeRuns h18432 h19456))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h20480 h21504) (mergeRuns h22528 h23552)) (mergeRuns (mergeRuns h24576 h25600) (mergeRuns h26624 (mergeRuns h27648 h28672)))) (mergeRuns (mergeRuns (mergeRuns h29696 h30720) (mergeRuns h31744 (mergeRuns h32768 h33792))) (mergeRuns (mergeRuns h34816 h35840) (mergeRuns h36864 (mergeRuns h37888 h38912)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h39936 h40960) (mergeRuns h41984 h43008)) (mergeRuns (mergeRuns h44032 h45056) (mergeRuns h46080 (mergeRuns h47104 h48128)))) (mergeRuns (mergeRuns (mergeRuns h49152 h50176) (mergeRuns h51200 (mergeRuns h52224 h53248))) (mergeRuns (mergeRuns h54272 h55296) (mergeRuns h56320 (mergeRuns h57344 h58368))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h59392 h60416) (mergeRuns h61440 h62464)) (mergeRuns (mergeRuns h63488 h64512) (mergeRuns h65536 (mergeRuns h66560 h67584)))) (mergeRuns (mergeRuns (mergeRuns h68608 h69632) (mergeRuns h70656 (mergeRuns h71680 h72704))) (mergeRuns (mergeRuns h73728 h74752) (mergeRuns h75776 (mergeRuns h76800 h77824))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h78848 h79872) (mergeRuns h80896 h81920)) (mergeRuns (mergeRuns h82944 h83968) (mergeRuns h84992 (mergeRuns h86016 h87040)))) (mergeRuns (mergeRuns (mergeRuns h88064 h89088) (mergeRuns h90112 (mergeRuns h91136 h92160))) (mergeRuns (mergeRuns h93184 h94208) (mergeRuns h95232 (mergeRuns h96256 h97280))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h98304 h99328) (mergeRuns h100352 h101376)) (mergeRuns (mergeRuns h102400 h103424) (mergeRuns h104448 (mergeRuns h105472 h106496)))) (mergeRuns (mergeRuns (mergeRuns h107520 h108544) (mergeRuns h109568 (mergeRuns h110592 h111616))) (mergeRuns (mergeRuns h112640 h113664) (mergeRuns h114688 (mergeRuns h115712 h116736)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h117760 h118784) (mergeRuns h119808 h120832)) (mergeRuns (mergeRuns h121856 h122880) (mergeRuns h123904 (mergeRuns h124928 h125952)))) (mergeRuns (mergeRuns (mergeRuns h126976 h128000) (mergeRuns h129024 (mergeRuns h130048 h131072))) (mergeRuns (mergeRuns h132096 h133120) (mergeRuns h134144 (mergeRuns h135168 h136192))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h137216 h138240) (mergeRuns h139264 (mergeRuns h140288 h141312))) (mergeRuns (mergeRuns h142336 h143360) (mergeRuns h144384 (mergeRuns h145408 h146432)))) (mergeRuns (mergeRuns (mergeRuns h147456 h148480) (mergeRuns h149504 (mergeRuns h150528 h151552))) (mergeRuns (mergeRuns h152576 h153600) (mergeRuns h154624 (mergeRuns h155648 h156672)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h157696 h158720) (mergeRuns h159744 h160768)) (mergeRuns (mergeRuns h161792 h162816) (mergeRuns h163840 (mergeRuns h164864 h165888)))) (mergeRuns (mergeRuns (mergeRuns h166912 h167936) (mergeRuns h168960 (mergeRuns h169984 h171008))) (mergeRuns (mergeRuns h172032 h173056) (mergeRuns h174080 (mergeRuns h175104 h176128))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h177152 h178176) (mergeRuns h179200 h180224)) (mergeRuns (mergeRuns h181248 h182272) (mergeRuns h183296 (mergeRuns h184320 h185344)))) (mergeRuns (mergeRuns (mergeRuns h186368 h187392) (mergeRuns h188416 (mergeRuns h189440 h190464))) (mergeRuns (mergeRuns h191488 h192512) (mergeRuns h193536 (mergeRuns h194560 h195584)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h196608 h197632) (mergeRuns h198656 h199680)) (mergeRuns (mergeRuns h200704 h201728) (mergeRuns h202752 (mergeRuns h203776 h204800)))) (mergeRuns (mergeRuns (mergeRuns h205824 h206848) (mergeRuns h207872 (mergeRuns h208896 h209920))) (mergeRuns (mergeRuns h210944 h211968) (mergeRuns h212992 (mergeRuns h214016 h215040))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h216064 h217088) (mergeRuns h218112 (mergeRuns h219136 h220160))) (mergeRuns (mergeRuns h221184 h222208) (mergeRuns h223232 (mergeRuns h224256 h225280)))) (mergeRuns (mergeRuns (mergeRuns h226304 h227328) (mergeRuns h228352 (mergeRuns h229376 h230400))) (mergeRuns (mergeRuns h231424 h232448) (mergeRuns h233472 (mergeRuns h234496 h235520))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h236544 h237568) (mergeRuns h238592 h239616)) (mergeRuns (mergeRuns h240640 h241664) (mergeRuns h242688 (mergeRuns h243712 h244736)))) (mergeRuns (mergeRuns (mergeRuns h245760 h246784) (mergeRuns h247808 (mergeRuns h248832 h249856))) (mergeRuns (mergeRuns h250880 h251904) (mergeRuns h252928 (mergeRuns h253952 h254976))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h256000 h257024) (mergeRuns h258048 h259072)) (mergeRuns (mergeRuns h260096 h261120) (mergeRuns h262144 (mergeRuns h263168 h264192)))) (mergeRuns (mergeRuns (mergeRuns h265216 h266240) (mergeRuns h267264 (mergeRuns h268288 h269312))) (mergeRuns (mergeRuns h270336 h271360) (mergeRuns h272384 (mergeRuns h273408 h274432)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h275456 h276480) (mergeRuns h277504 h278528)) (mergeRuns (mergeRuns h279552 h280576) (mergeRuns h281600 (mergeRuns h282624 h283648)))) (mergeRuns (mergeRuns (mergeRuns h284672 h285696) (mergeRuns h286720 (mergeRuns h287744 h288768))) (mergeRuns (mergeRuns h289792 h290816) (mergeRuns h291840 (mergeRuns h292864 h293888))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h294912 h295936) (mergeRuns h296960 (mergeRuns h297984 h299008))) (mergeRuns (mergeRuns h300032 h301056) (mergeRuns h302080 (mergeRuns h303104 h304128)))) (mergeRuns (mergeRuns (mergeRuns h305152 h306176) (mergeRuns h307200 (mergeRuns h308224 h309248))) (mergeRuns (mergeRuns h310272 h311296) (mergeRuns h312320 (mergeRuns h313344 h314368))))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h315392 h316416) (mergeRuns h317440 h318464)) (mergeRuns (mergeRuns h319488 h320512) (mergeRuns h321536 (mergeRuns h322560 h323584)))) (mergeRuns (mergeRuns (mergeRuns h324608 h325632) (mergeRuns h326656 (mergeRuns h327680 h328704))) (mergeRuns (mergeRuns h329728 h330752) (mergeRuns h331776 (mergeRuns h332800 h333824))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h334848 h335872) (mergeRuns h336896 h337920)) (mergeRuns (mergeRuns h338944 h339968) (mergeRuns h340992 (mergeRuns h342016 h343040)))) (mergeRuns (mergeRuns (mergeRuns h344064 h345088) (mergeRuns h346112 (mergeRuns h347136 h348160))) (mergeRuns (mergeRuns h349184 h350208) (mergeRuns h351232 (mergeRuns h352256 h353280)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h354304 h355328) (mergeRuns h356352 h357376)) (mergeRuns (mergeRuns h358400 h359424) (mergeRuns h360448 (mergeRuns h361472 h362496)))) (mergeRuns (mergeRuns (mergeRuns h363520 h364544) (mergeRuns h365568 (mergeRuns h366592 h367616))) (mergeRuns (mergeRuns h368640 h369664) (mergeRuns h370688 (mergeRuns h371712 h372736))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h373760 h374784) (mergeRuns h375808 h376832)) (mergeRuns (mergeRuns h377856 h378880) (mergeRuns h379904 (mergeRuns h380928 h381952)))) (mergeRuns (mergeRuns (mergeRuns h382976 h384000) (mergeRuns h385024 (mergeRuns h386048 h387072))) (mergeRuns (mergeRuns h388096 h389120) (mergeRuns h390144 (mergeRuns h391168 h392192))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h393216 h394240) (mergeRuns h395264 h396288)) (mergeRuns (mergeRuns h397312 h398336) (mergeRuns h399360 (mergeRuns h400384 h401408)))) (mergeRuns (mergeRuns (mergeRuns h402432 h403456) (mergeRuns h404480 (mergeRuns h405504 h406528))) (mergeRuns (mergeRuns h407552 h408576) (mergeRuns h409600 (mergeRuns h410624 h411648))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h412672 h413696) (mergeRuns h414720 h415744)) (mergeRuns (mergeRuns h416768 h417792) (mergeRuns h418816 (mergeRuns h419840 h420864)))) (mergeRuns (mergeRuns (mergeRuns h421888 h422912) (mergeRuns h423936 (mergeRuns h424960 h425984))) (mergeRuns (mergeRuns h427008 h428032) (mergeRuns h429056 (mergeRuns h430080 h431104)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h432128 h433152) (mergeRuns h434176 h435200)) (mergeRuns (mergeRuns h436224 h437248) (mergeRuns h438272 (mergeRuns h439296 h440320)))) (mergeRuns (mergeRuns (mergeRuns h441344 h442368) (mergeRuns h443392 (mergeRuns h444416 h445440))) (mergeRuns (mergeRuns h446464 h447488) (mergeRuns h448512 (mergeRuns h449536 h450560))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h451584 h452608) (mergeRuns h453632 (mergeRuns h454656 h455680))) (mergeRuns (mergeRuns h456704 h457728) (mergeRuns h458752 (mergeRuns h459776 h460800)))) (mergeRuns (mergeRuns (mergeRuns h461824 h462848) (mergeRuns h463872 (mergeRuns h464896 h465920))) (mergeRuns (mergeRuns h466944 h467968) (mergeRuns h468992 (mergeRuns h470016 h471040)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h472064 h473088) (mergeRuns h474112 h475136)) (mergeRuns (mergeRuns h476160 h477184) (mergeRuns h478208 (mergeRuns h479232 h480256)))) (mergeRuns (mergeRuns (mergeRuns h481280 h482304) (mergeRuns h483328 (mergeRuns h484352 h485376))) (mergeRuns (mergeRuns h486400 h487424) (mergeRuns h488448 (mergeRuns h489472 h490496))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h491520 h492544) (mergeRuns h493568 h494592)) (mergeRuns (mergeRuns h495616 h496640) (mergeRuns h497664 (mergeRuns h498688 h499712)))) (mergeRuns (mergeRuns (mergeRuns h500736 h501760) (mergeRuns h502784 (mergeRuns h503808 h504832))) (mergeRuns (mergeRuns h505856 h506880) (mergeRuns h507904 (mergeRuns h508928 h509952)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h510976 h512000) (mergeRuns h513024 h514048)) (mergeRuns (mergeRuns h515072 h516096) (mergeRuns h517120 (mergeRuns h518144 h519168)))) (mergeRuns (mergeRuns (mergeRuns h520192 h521216) (mergeRuns h522240 (mergeRuns h523264 h524288))) (mergeRuns (mergeRuns h525312 h526336) (mergeRuns h527360 (mergeRuns h528384 h529408))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h530432 h531456) (mergeRuns h532480 (mergeRuns h533504 h534528))) (mergeRuns (mergeRuns h535552 h536576) (mergeRuns h537600 (mergeRuns h538624 h539648)))) (mergeRuns (mergeRuns (mergeRuns h540672 h541696) (mergeRuns h542720 (mergeRuns h543744 h544768))) (mergeRuns (mergeRuns h545792 h546816) (mergeRuns h547840 (mergeRuns h548864 h549888))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h550912 h551936) (mergeRuns h552960 h553984)) (mergeRuns (mergeRuns h555008 h556032) (mergeRuns h557056 (mergeRuns h558080 h559104)))) (mergeRuns (mergeRuns (mergeRuns h560128 h561152) (mergeRuns h562176 (mergeRuns h563200 h564224))) (mergeRuns (mergeRuns h565248 h566272) (mergeRuns h567296 (mergeRuns h568320 h569344))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h570368 h571392) (mergeRuns h572416 h573440)) (mergeRuns (mergeRuns h574464 h575488) (mergeRuns h576512 (mergeRuns h577536 h578560)))) (mergeRuns (mergeRuns (mergeRuns h579584 h580608) (mergeRuns h581632 (mergeRuns h582656 h583680))) (mergeRuns (mergeRuns h584704 h585728) (mergeRuns h586752 (mergeRuns h587776 h588800)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h589824 h590848) (mergeRuns h591872 h592896)) (mergeRuns (mergeRuns h593920 h594944) (mergeRuns h595968 (mergeRuns h596992 h598016)))) (mergeRuns (mergeRuns (mergeRuns h599040 h600064) (mergeRuns h601088 (mergeRuns h602112 h603136))) (mergeRuns (mergeRuns h604160 h605184) (mergeRuns h606208 (mergeRuns h607232 h608256))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h609280 h610304) (mergeRuns h611328 (mergeRuns h612352 h613376))) (mergeRuns (mergeRuns h614400 h615424) (mergeRuns h616448 (mergeRuns h617472 h618496)))) (mergeRuns (mergeRuns (mergeRuns h619520 h620544) (mergeRuns h621568 (mergeRuns h622592 h623616))) (mergeRuns (mergeRuns h624640 h625664) (mergeRuns h626688 (mergeRuns h627712 h628225))))))))))
end A355269

/- Endpoints355 -/
namespace A355269

theorem initial_unused : usedHalf st0 = ∅ := by
  ext z
  by_cases h : z%3=0 <;>
    simp [usedHalf,st0,normalHalf,State.front,State.bits,usedPosition,halfIndex,h] <;> omega

theorem final_step : step st628225 = some st628226 := by
  have h := h628226
  cases he : step st628225 with
  | none => simp [run,he] at h
  | some t => simpa [run,he] using h

theorem last_square (z : Nat)
    (h : st628226.oddRoot = (if (2*z).sqrt*(2*z).sqrt=2*z then st628225.oddRoot else st628225.oddRoot+2)) :
    IsSquare (2*z) := by
  by_cases hs : (2*z).sqrt*(2*z).sqrt=2*z
  · exact ⟨(2*z).sqrt,hs.symm⟩
  · have diff : st628226.oddRoot ≠ st628225.oddRoot+2 := by decide +kernel
    exact False.elim (diff (by simpa [hs] using h))

end A355269

/- RunCore355 -/
namespace A355
open A355269

theorem run_mono {k : ℕ} {s t : State} (r : run k s=some t) :
    s.oddRoot ≤ t.oddRoot ∧ s.normalFront ≤ t.normalFront := by
  induction k generalizing s with
  | zero => simp [run] at r; subst t; exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    cases hst : step s with
    | none => simp [run,hst] at r
    | some v =>
      have rem : run k v=some t := by simpa [run,hst] using r
      obtain ⟨h1,h2⟩ := step_mono hst
      obtain ⟨g1,g2⟩ := ih rem
      exact ⟨h1.trans g1,h2.trans g2⟩

theorem run_closed (P : State → Prop)
    (single : ∀ s t, step s=some t → t.oddRoot≤1255515 → s.normalFront≤630000 → P s → P t)
    {k : ℕ} {s t : State} (r : run k s=some t) (start : P s)
    (oddCap : t.oddRoot≤1255515) (frontCap : t.normalFront≤630000) : P t := by
  induction k generalizing s with
  | zero => simp [run] at r; subst t; exact start
  | succ k ih =>
    cases hst : step s with
    | none => simp [run,hst] at r
    | some v =>
      have rem : run k v=some t := by simpa [run,hst] using r
      exact ih rem (single s v hst ((run_mono rem).1.trans oddCap) ((run_mono r).2.trans frontCap) start)

end A355

/- Run355 -/
namespace A355
open A355269

def Live (s : State) : Prop :=
  Rep s.oddRoot s.root (usedHalf s) ∧ 0 < s.normalFront ∧ 0 < s.thirdFront ∧ s.root≤1255520

theorem run_live (cov : covers) (so : separated) (hyp : Hyp) {k : ℕ} {s t : State}
    (r : run k s=some t) (start : Live s) (oddCap : t.oddRoot≤1255515)
    (frontCap : t.normalFront≤630000) : Live t := by
  apply run_closed Live ?_ r start oddCap frontCap
  intro s v hst oc fc hstart
  obtain ⟨rep,fn,ft,rc⟩ := hstart
  obtain ⟨z,least,used,os,rs,fn',ft'⟩ := step_sound hst fn ft rep.2.1 rc
  exact ⟨advance_rep cov so hyp rep oc least used os rs,fn',ft',step_root_cap hst oc fc⟩

end A355

/- Finish355 -/
namespace A355
open OMA.S_oeis_a355269 A355269

theorem impossible (h : Hyp) (cov : covers) : False := by
  have so : separated := by
    intro s r i j hs hcap hr hlt hi hj
    by_cases small : s ≤ 251
    · exact small_separated hs hr small hlt hi hj
    · exact large_separated (by omega) hcap hs hr hlt h hi hj
  have start : Live st0 := by
    refine ⟨?_,by decide,by decide,by decide⟩
    rw [initial_unused]
    exact initial_rep cov so
  have live := run_live cov so h exactPrefix start (by decide) (by decide)
  obtain ⟨rep,fn,ft,rc⟩ := live
  obtain ⟨z,least,_,os,_,_,_⟩ := step_sound (s:=st628225) (t:=st628226) final_step fn ft rep.2.1 rc
  obtain ⟨_,_,i,hi,_,_,hU⟩ := rep
  exact terminal_impossible h hi hU (by decide : Even st628225.root) least (last_square z os)

theorem square_conjectures_fail : ¬ Hyp := fun h => impossible h (fun _ hm => covered hm)

end A355

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a355269.main) := by
  intro ⟨h1,h2,_,_⟩
  apply A355.square_conjectures_fail
  exact ⟨fun n h => h1 (n+1) (by omega) h,fun n h h' => h2 (n+1) (by omega) h h'⟩
