(** Giusti (2003), Theorem 3.9, p. 94. The reverse triangle
    inequality passes the norms in the inequalities for the
    approximating functions to the limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import MeasureUP TotalScalarLpUP TotalScalarLpLattice
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealErrorOrderLimit ExtendedRealOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLpNormContinuity.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation hNorm := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).

Lemma giusti_3_9_lp_norm_difference (f g : X -> R) :
  L f -> L g -> `|N f-N g| <= N (err f g).
Proof.
move=> hf hg.
have hFG := @total_scalar_lp_subtract R X mu hm p%:E f g hf hg.
have hGF := @total_scalar_lp_subtract R X mu hm p%:E g f hg hf.
have eF : (fun x => err f g x+g x)=f by apply: funext=> x; rewrite subrK.
have eG : (fun x => err g f x+f x)=g by apply: funext=> x; rewrite subrK.
have e : err g f = (fun x => (-1)*err f g x).
  by apply: funext=> x; rewrite mulN1r opprB.
have eN : N (err g f)=N (err f g).
  by rewrite e (function_seminorm_scale hNorm _ hFG) normrN normr1 mul1r.
have h1 := function_seminorm_triangle hNorm hFG hg.
have h2 := function_seminorm_triangle hNorm hGF hf.
rewrite eF in h1; rewrite eG eN in h2.
rewrite ler_norml; apply/andP; split; lra.
Qed.

Theorem giusti_3_9_lp_norm_continuous (f : nat -> X -> R) (u : X -> R) :
  L u -> (forall j, L (f j)) ->
  extended_order_limit (fun j => (N (err (f j) u))%:E) 0 ->
  extended_order_limit (fun j => (N (f j))%:E) (N u)%:E.
Proof.
move=> hu hf hL.
exact: (@real_integral_error_comparison_limit R (fun j => N (f j)) (fun j => N (err (f j) u))
  (N u) (fun j => @giusti_3_9_lp_norm_difference (f j) u (hf j) hu) hL).
Qed.
End SobolevLpNormContinuity.
