import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1
import Mathlib

/-! Each `t ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R1.H1 := by
  intro t h0 h1 hN
  interval_cases t
  · refine ⟨5, 11, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 13, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 23, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 19, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 31, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 37, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 37, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 47, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 43, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 61, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 61, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 59, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 67, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 71, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 73, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 79, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 83, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 79, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 79, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 97, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 103, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 103, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 107, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 131, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 151, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 149, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 157, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 157, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 191, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 199, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 211, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 197, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 211, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 211, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 227, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 233, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 233, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 239, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 241, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 241, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 239, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 241, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 241, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 263, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 263, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 241, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 277, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 277, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 281, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 281, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 277, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 307, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 337, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 337, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 337, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 337, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 349, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 349, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 353, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 349, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 379, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 383, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 383, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 379, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 397, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 397, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 401, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 401, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 397, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 401, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 401, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 419, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 421, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 421, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 419, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 421, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 421, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 431, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 431, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 443, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 443, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 457, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 457, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 479, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 479, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 457, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 479, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 487, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 487, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 487, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 509, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 509, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 509, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 487, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 541, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 541, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨47, 509, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 563, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 563, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 541, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 569, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 569, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 587, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 587, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 599, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 601, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 601, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 599, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 607, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 599, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 641, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 647, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 647, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 653, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 653, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 661, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 661, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 661, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 727, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 743, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 743, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 743, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 751, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 743, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 757, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 757, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 761, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 757, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 761, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 773, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 809, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 809, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 821, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 827, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 829, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 829, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 829, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 829, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 859, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 859, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 883, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 883, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 883, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 883, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 911, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 911, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 911, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 937, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 937, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 941, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 941, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 937, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 937, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 937, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 977, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 983, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 983, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨73, 919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 983, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 991, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 983, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 997, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 997, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 997, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 997, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 983, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1009, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1009, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1013, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1009, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1021, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1021, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1021, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1021, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1031, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1033, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1033, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1031, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1049, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1049, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1063, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1063, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 1061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 1061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1087, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1091, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1093, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1093, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1097, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1097, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1093, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1103, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1103, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1093, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1087, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1117, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1117, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1123, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1123, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨41, 1103, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 1109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1151, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1151, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1171, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1171, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1171, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1171, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1171, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1187, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1187, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1201, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1201, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1201, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 1193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1217, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1217, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1223, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1231, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 1229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1279, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1283, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1279, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1291, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1291, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1289, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1303, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1303, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1307, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1307, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1303, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 1307, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1321, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1321, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1321, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 1319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 1321, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1361, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1327, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨73, 1303, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 1367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1409, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1427, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1429, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1429, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1429, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1429, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1451, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1453, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1453, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1451, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1451, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1451, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1471, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 1451, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1471, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1471, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1483, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1483, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1487, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1493, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1493, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1511, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1511, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 1511, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1489, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1543, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1543, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 1523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1553, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1553, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1567, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1567, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 1583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1597, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1597, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1601, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1601, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1597, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1607, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1609, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1609, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1619, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1657, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1657, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 1637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1667, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1667, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1667, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 1667, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1693, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1693, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1693, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1723, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1723, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1721, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1723, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1723, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1723, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1741, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1741, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1747, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨47, 1721, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨47, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 1733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1783, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1783, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1787, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 1811, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨67, 1789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 1847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1867, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1871, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1873, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1873, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1873, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 1901, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 1867, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1949, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1949, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 1933, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1973, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1973, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 1979, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1979, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 1951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1979, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1987, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 1979, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1993, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1993, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1997, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1999, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1999, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2003, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2003, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 1999, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2003, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2011, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2003, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2027, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 2017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2063, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2063, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2081, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2083, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2083, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2087, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2099, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2099, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2099, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2099, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2083, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2111, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2111, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2131, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2141, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2143, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2143, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2141, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2143, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2143, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2143, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨47, 2141, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨47, 2153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 2161, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2207, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2207, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 2213, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2237, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2239, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2239, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2267, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2269, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2281, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2281, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2287, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2287, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2309, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2309, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2309, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 2293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2333, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2333, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2339, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2341, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2341, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2339, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2351, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2351, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2357, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2357, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2357, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2341, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2371, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2371, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2357, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2377, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2377, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2383, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2383, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2381, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2393, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2393, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2383, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2411, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2411, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2417, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2417, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 2389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 2423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 2377, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2423, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2437, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2437, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2441, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2437, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2437, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 2447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2437, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 2459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2503, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨47, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 2477, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2521, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2543, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2543, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2551, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2549, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2579, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2591, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2591, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2609, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2609, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2621, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2647, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2647, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2647, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2657, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2671, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2671, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2687, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2689, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2689, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2693, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2693, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2689, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2689, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2707, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2707, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2711, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2713, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2713, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2711, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2729, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2741, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2741, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2749, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2749, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2749, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2753, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2777, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 2749, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2791, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2789, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2801, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2819, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2819, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2819, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2819, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2819, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2837, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2837, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2843, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2843, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2851, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2843, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, 2861, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2851, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2879, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2887, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2897, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2903, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2903, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 2851, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2909, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2909, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2909, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2909, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2927, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2927, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2927, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2927, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2939, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2939, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2939, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2939, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 2917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 2939, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 2957, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2963, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 2963, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 2969, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2969, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 2953, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 2999, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3001, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3001, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 2999, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3001, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3001, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3011, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3011, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3001, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3019, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3037, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3037, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3037, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3049, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3049, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3049, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3061, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3067, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3067, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 3023, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3067, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3067, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 3041, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3079, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3083, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3083, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3079, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3067, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨19, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3079, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3119, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3119, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3119, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 3137, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 3121, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3169, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3169, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3169, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3169, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3167, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3187, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3191, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3191, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3187, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 3191, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3187, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3203, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3181, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3209, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3209, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3217, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3217, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3217, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 3221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3253, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3253, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 3251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3259, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 3257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3299, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3301, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3301, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3299, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3307, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3299, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3299, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3323, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3323, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3319, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3329, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3329, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3343, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3343, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3343, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3343, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3361, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3361, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3359, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3361, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3361, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3371, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3371, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3371, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3407, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3407, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 3373, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3413, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨41, 3407, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨67, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3457, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3457, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3469, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3499, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3511, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 3491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3517, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3517, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨59, 3467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3517, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3517, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3527, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3529, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3529, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3533, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3533, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3529, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3541, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3541, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3559, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 3557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3581, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3581, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3583, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3607, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3607, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3623, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3623, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3613, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3623, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3631, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3623, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3623, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 3617, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3637, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3659, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3643, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3671, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3691, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3677, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3701, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3727, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨17, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨41, 3719, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3761, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3761, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3767, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3779, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3779, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3779, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3779, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 3733, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3779, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3793, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3793, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3797, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3793, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3793, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 3803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨79, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3793, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3821, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3823, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨79, 3769, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3833, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3851, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31, 3847, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3863, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3881, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3881, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3877, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3881, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨23, 3881, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 3881, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3911, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3911, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3907, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3923, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3923, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨5, 3943, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3943, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3943, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨13, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3943, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 3967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨29, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 3967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 3929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 3967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨41, 3947, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 3967, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨61, 3931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨7, 3989, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h1
  · refine ⟨11, 3989, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
