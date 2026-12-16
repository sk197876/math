(** OpenAI (2026), Lemma 7.1. The common weight in the tilt and first moment estimates *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPlaneWeight.
Variables (R : realType) (m l : nat).
Variables (s chi a e : R).
Hypotheses (sp : 0 <= s) (cp : 0 <= chi <= 1) (ap : 0 <= a) (ep : 0 <= e).
Local Notation M := (m%:R : R).
Local Notation T := ((m+l)%:R : R).
Local Notation weight := (s*chi^+2).
Local Notation gap := (chi*e).


(** Source for [aer_fit_cut_weight]: blueprint eq:ce:moment.
    The energy test contains two factors of the cut-off.
    For the first power of the tilt we retain only one. *)
Lemma aer_fit_cut_weight : 0 <= weight <= s*chi /\ weight <= s.
Proof.
have [lo hi] := andP cp.
have bd : weight <= s*chi.
  apply: (ler_wpM2l sp); rewrite expr2.
  by apply: le_trans (ler_wpM2l lo hi) _; rewrite mulr1.
split.
- by rewrite bd (mulr_ge0 sp (sqr_ge0 _)).
by apply: le_trans bd _; apply: le_trans (ler_wpM2l sp hi) _; rewrite mulr1.
Qed.

(** Source for [aer_fit_cut_first]: blueprint eq:ce:moment.
    The normal component has the additional factor due
    to the slope of the graph. *)
Lemma aer_fit_cut_first b c :
  b <= e -> c <= (1+M*a)*e ->
  weight*b <= s*gap /\ weight*c <= s*(1+M*a)*gap.
Proof.
move=> bc cc.
have [wp wc] := andP aer_fit_cut_weight.1.
split.
- apply: le_trans (ler_wpM2l wp bc) _.
  by rewrite mulrA; exact (ler_wpM2r ep wc).
have lp : 0 <= (1+M*a)*e
  := mulr_ge0 (addr_ge0 ler01 (mulr_ge0 (ler0n R m) ap)) ep.
apply: le_trans (ler_wpM2l wp cc) _.
apply: le_trans (ler_wpM2r lp wc) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_fit_cut_second]: blueprint eq:ce:moment.
    Both factors occur in the quadratic error after
    cancellation of the linear term in the plane. *)
Lemma aer_fit_cut_second b :
  b <= M*(M*(a*(T*(e*e)))) ->
  weight*b <= s*(M*(M*(a*T)))*gap^+2.
Proof.
move=> bd.
have wp := (andP aer_fit_cut_weight.1).1.
apply: le_trans (ler_wpM2l wp bd) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FitPlaneWeight.
