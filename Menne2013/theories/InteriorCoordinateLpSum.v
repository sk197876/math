(** Menne (2013), Lemma 3.6, p. 725. Sum the scalar
    coordinate seminorms for vector and Hessian estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality finmap reals constructive_ereal ereal.
From Federer Require Import MeasureUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ScalarLpFiniteSums LinfinitySequenceEnvelope.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorCoordinateLpSum.
Variables (R : realType) (T : choiceType) (J : finType).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation len := (total_scalar_lp_norm mu p%:E).

Lemma menne_3_6_interior_coordinate_lp_sum (f : J -> T -> R) :
  1 <= p -> (forall j, L (f j)) ->
  L (fun x => \sum_j f j x) /\ N (fun x => \sum_j f j x) <= \sum_j N (f j).
Proof.
move=> hp hf.
pose S := fset_set (@setT J).
have hFin : finite_set (@setT J) := @finite_finset J _.
have hS j : j \in S.
  rewrite /S (in_fset_set hFin).
  exact: mem_set Logic.I.
have hPerm : perm_eq (S : seq J) (enum J).
  apply: uniq_perm; [exact: fset_uniq|exact: enum_uniq|].
  by move=> j; rewrite mem_enum hS.
have eR (g : J -> R) : (\sum_(j <- S) g j) = \sum_j g j.
  rewrite -big_enum; exact: perm_big hPerm.
have eE (g : J -> \bar R) : (\sum_(j <- S) g j)%E = (\sum_j g j)%E.
  rewrite -big_enum; exact: perm_big hPerm.
have eF : (fun x : T => \sum_(j <- S) f j x) = (fun x : T => \sum_j f j x).
  by apply: funext=> x; rewrite eR.
have hP : (1 <= p%:E)%E by rewrite lee_fin.
have [hL hN] := @scalar_lp_finite_sum_bound R T J mu hm p%:E S f hP (fun j _ => hf j).
rewrite eF eE in hN.
rewrite eF in hL.
split; first exact hL.
have eN g : L g -> len g=(N g)%:E.
  move=> hg; symmetry; exact: (@finite_total_scalar_lp_norm_exact R T mu hm p%:E g hg).
rewrite (eN _ hL) in hN.
have eSum : (\sum_j len (f j))%E = (\sum_j N (f j))%:E.
  rewrite -sumEFin; apply: eq_bigr=> j _.
  exact: eN _ (hf j).
by rewrite eSum lee_fin in hN.
Qed.

Lemma menne_3_6_interior_coordinate_abs_sum (f : J -> T -> R) :
  1 <= p -> (forall j, L (f j)) ->
  L (fun x => \sum_j `|f j x|) /\ N (fun x => \sum_j `|f j x|) <= \sum_j N (f j).
Proof.
move=> hp hf.
have hAbs j := @total_scalar_lp_absolute R T mu hm p%:E (f j) (hf j).
have [hSum hN] := @menne_3_6_interior_coordinate_lp_sum (fun j x => `|f j x|) hp hAbs.
split; first exact hSum.
apply: le_trans hN _.
apply: ler_sum=> j _.
apply: (@finite_total_scalar_lp_norm_order R T mu hm p%:E _ _ (hAbs j) (hf j)).
by move=> x; rewrite normr_id.
Qed.
End InteriorCoordinateLpSum.
