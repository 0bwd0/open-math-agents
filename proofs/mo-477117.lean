import OMAStatements.S_mo_477117
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_477117.main := by
  intro S hclosed hnull hunc ⟨D, hD, _, _, f, hf, heq⟩
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.not_subsingleton_iff.mp (fun h : S.Subsingleton => hunc h.countable)).exists_lt
  obtain ⟨t, ht, hnot⟩ : ∃ t ∈ Ioo a b, t ∉ S := by
    by_contra! h
    have hle := measure_mono (μ := volume) (show Ioo a b ⊆ S from fun x hx => h x hx)
    rw [hnull, Real.volume_Ioo] at hle
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).not_ge hle
  let L := S ∩ Iic t
  let R := S ∩ Ici t
  have hL : L.Nonempty := ⟨a, ha, ht.1.le⟩
  have hR : R.Nonempty := ⟨b, hb, ht.2.le⟩
  have bl : BddAbove L := ⟨t, fun _ hx => hx.2⟩
  have br : BddBelow R := ⟨t, fun _ hx => hx.2⟩
  have hl : sSup L ∈ L := (hclosed.inter isClosed_Iic).csSup_mem hL bl
  have hr : sInf R ∈ R := (hclosed.inter isClosed_Ici).csInf_mem hR br
  have hlt : sSup L < sInf R := lt_of_lt_of_le (lt_of_le_of_ne hl.2 (fun e => hnot (e ▸ hl.1))) hr.2
  obtain ⟨x, hx⟩ : sSup L ∈ range f := heq.symm ▸ hl.1
  obtain ⟨y, hy⟩ : sInf R ∈ range f := heq.symm ▸ hr.1
  have hxy : x < y := hf.lt_iff_lt.mp (by simpa only [hx, hy] using hlt : f x < f y)
  obtain ⟨z, hxz, hzy⟩ := exists_between (show (x : ℝ) < y from hxy)
  let w : D := ⟨z, hD.out x.property y.property ⟨hxz.le, hzy.le⟩⟩
  have h1 : sSup L < f w := hx ▸ hf (show x < w from hxz)
  have h2 : f w < sInf R := hy ▸ hf (show w < y from hzy)
  have hw : f w ∈ S := heq ▸ mem_range_self w
  rcases le_total (f w) t with h | h
  · exact h1.not_ge (le_csSup bl (show f w ∈ L from ⟨hw,h⟩))
  · exact h2.not_ge (csInf_le br (show f w ∈ R from ⟨hw,h⟩))
