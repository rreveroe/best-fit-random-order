import BFAsymptotic.NodePilotData
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.Pilot
open TierKey Bellman

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

private theorem all_indices : (List.finRange 131).all (jumpOK graph types 3) = true := by decide +kernel

private theorem mass_one : (∑ a, probability a) = 1 := by
  rw [← List.sum_ofFn]; decide +kernel

private theorem digit_prob : (List.finRange 6).all (fun a => decide
    (probability a = (cert.weights a : ℚ)/cert.weightSum)) = true := by decide +kernel

abbrev boundary := finish (fastSettlement Archive.lowLookup) ∘ remember

private theorem all_terminal : (List.finRange 131).all (fun j => decide
    (boundary (graph.stock j) = (cert.terminal j : ℚ)/cert.denom)) = true := by decide +kernel

private theorem all_paid : (List.finRange 131).all (fun j => stopNode 3 (graph.stock j) ||
    (List.finRange 6).all fun a => decide
      (payNode rate (graph.stock j) (types a) = (cert.paid j a : ℚ)/cert.denom)) = true := by decide +kernel

private def good (n : ℕ) : Bool := (List.finRange 131).all (checkRecurrence graph cert 3 n)

private theorem check_0 : good 0 = true := by decide +kernel
private theorem check_1 : good 1 = true := by decide +kernel
private theorem check_2 : good 2 = true := by decide +kernel
private theorem check_3 : good 3 = true := by decide +kernel
private theorem check_4 : good 4 = true := by decide +kernel
private theorem check_5 : good 5 = true := by decide +kernel
private theorem check_6 : good 6 = true := by decide +kernel
private theorem check_7 : good 7 = true := by decide +kernel
private theorem check_8 : good 8 = true := by decide +kernel
private theorem check_9 : good 9 = true := by decide +kernel
private theorem check_10 : good 10 = true := by decide +kernel
private theorem check_11 : good 11 = true := by decide +kernel
private theorem check_12 : good 12 = true := by decide +kernel
private theorem check_13 : good 13 = true := by decide +kernel
private theorem check_14 : good 14 = true := by decide +kernel
private theorem check_15 : good 15 = true := by decide +kernel
private theorem check_16 : good 16 = true := by decide +kernel
private theorem check_17 : good 17 = true := by decide +kernel
private theorem check_18 : good 18 = true := by decide +kernel
private theorem check_19 : good 19 = true := by decide +kernel
private theorem check_20 : good 20 = true := by decide +kernel
private theorem check_21 : good 21 = true := by decide +kernel
private theorem check_22 : good 22 = true := by decide +kernel

private theorem certified (n : ℕ) (hn : n ≤ 22) : good n = true := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22

def netArchive : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 0
  A-rate*L+C

private theorem replay_exact : (cert.vals 22 (0 : Fin 131) : ℚ)/((cert.denom : ℚ)*(cert.weightSum : ℚ)^22) = netArchive := by
  decide +kernel

/-- The first stored interpolation value is the signed finite-horizon BF
mean for the common, rational archived low dictionary. -/
theorem first_node (p : LayerScale) : nodeAverage 22 3 1 p (fastSettlement Archive.lowLookup) rate = netArchive := by
  have hs := integer_table_sound graph cert types 3 22 probability rate boundary (by decide) (by decide) mass_one
    (fun a => of_decide_eq_true (List.all_eq_true.mp digit_prob a (by simp)))
    (fun j => List.all_eq_true.mp all_indices j (by simp))
    (fun j => of_decide_eq_true (List.all_eq_true.mp all_terminal j (by simp)))
    (fun j h a => of_decide_eq_true (List.all_eq_true.mp
      ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp all_paid j (by simp))).resolve_left h) a (by simp)))
    (fun n hn j => List.all_eq_true.mp (certified n hn) j (by simp)) (0 : Fin 131)
  have hstart : graph.stock 0 = ([],false) := by decide +kernel
  rw [hstart] at hs
  rw [indexed_node_average (codedAlphabet 1)]
  exact hs.symm.trans replay_exact

end BFAsymptotic.ExactNode.Pilot
