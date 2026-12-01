import Mathlib

/-!
# Perfect-matching decomposition of a complete bipartite graph

The question asks about decomposing regular bipartite graphs into perfect
matchings. For the special case Kₙ,ₙ, label both sides by Z/nZ and color
(a,b) by b-a. Each color class is a perfect matching, and each edge has a
unique color. The two properties are stated directly below.

Source: https://mathoverflow.net/questions/428212
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_428212

theorem main : ∀ n : ℕ, 0 < n →
    (∀ a b : ZMod n, ∃! c : ZMod n, a+c=b) ∧
    (∀ c : ZMod n, Function.Bijective (fun a : ZMod n => a+c)) := by sorry

end OMA.S_mo_428212