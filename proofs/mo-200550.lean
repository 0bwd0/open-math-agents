import OMAStatements.S_mo_200550
import Mathlib
open OMA.S_mo_200550
private def pack (v : V) : Row := (v 0,v 1,v 2)
private theorem unpack (v : V) : vec (pack v) = v := by funext i; fin_cases i <;> rfl
private def rows (a : M) : Rows := (pack (a 0),pack (a 1),pack (a 2))
private theorem unrows (a : M) : mat (rows a) = a := by funext i; fin_cases i <;> apply unpack
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  rintro s ⟨v,a,b,ws,h⟩
  constructor
  · let c : Code := (pack v,rows a,rows b,ws)
    have hc : Encodable.decode (α := Code) (Encodable.encode c) = some c := Encodable.encodek c
    have good : outputs (vec c.1) (mat c.2.1) (mat c.2.2.1) c.2.2.2 = s := by
      change outputs (vec (pack v)) (mat (rows a)) (mat (rows b)) ws = s
      simpa only [unpack, unrows] using h
    exact ⟨Encodable.encode c,c,by simp [trial,hc,good]⟩
  · intro n c hc
    cases he : Encodable.decode (α := Code) n with
    | none => simp [trial,he] at hc
    | some d =>
      by_cases hd : outputs (vec d.1) (mat d.2.1) (mat d.2.2.1) d.2.2.2 = s
      · simp [trial,he,hd] at hc
        exact hc ▸ hd
      · simp [trial,he,hd] at hc
