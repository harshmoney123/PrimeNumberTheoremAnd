/-
Ported from the Lean 4 proof of the Riemann Hypothesis released by Levent Alpöge on 2026-11-20
(https://alpo.ge), file `lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsFactorOrder.lean`.
The mathematics and the proofs are Levent Alpöge's. The release carries no licence statement.
See `README.md` in this folder for the source, the changes made in porting, and how to check for updates.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

/-!
# Dividing a zero out of an analytic function

`GlobalTheory.FactorOrderExistence.exists_factor_order`: if `g` is analytic on a neighbourhood of every point of `U`
and does not vanish identically near `w ∈ U`, then `g z = (z - w) ^ n * h z` on all of `ℂ`, with `n` the order of
vanishing of `g` at `w`, `h` analytic on `U`, and `h w ≠ 0`.
-/

@[expose] public section

namespace GlobalTheory.FactorOrderExistence

open Filter Topology

theorem exists_factor_order {U : Set ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) {w : ℂ}
    (hw : w ∈ U) (hord : analyticOrderAt g w ≠ ⊤) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
      (∀ z : ℂ, g z = (z - w) ^ analyticOrderNatAt g w * h z) ∧ h w ≠ (0 : ℂ) := by
  classical
  obtain ⟨h0, h0a, h0ne, hev⟩ := ((hg w hw).analyticOrderAt_ne_top).1 hord
  set n := analyticOrderNatAt g w with hn
  refine ⟨fun z => if z = w then h0 w else g z / (z - w) ^ n, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzw : z = w
    · subst hzw
      refine h0a.congr ?_
      filter_upwards [hev] with y hy
      by_cases hyz : y = z
      · simp [hyz]
      · have hne : (y - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hyz)
        simp only [hyz, ite_false]
        rw [hy, smul_eq_mul, mul_div_cancel_left₀ _ hne]
    · have ha : AnalyticAt ℂ (fun y => g y / (y - w) ^ n) z :=
        (hg z hz).div ((analyticAt_id.sub analyticAt_const).pow n)
          (pow_ne_zero _ (sub_ne_zero.2 hzw))
      refine ha.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hzw] with y hy
      simp [hy]
  · intro z
    by_cases hzw : z = w
    · subst hzw
      have := hev.self_of_nhds
      simpa using this
    · have hne : (z - w) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hzw)
      simp only [hzw, ite_false]
      field_simp
  · simpa using h0ne

end GlobalTheory.FactorOrderExistence
