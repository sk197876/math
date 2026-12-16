(** OpenAI (2026), Section 5.4. Every entry lies close to a well. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSupport
  RadonMeasureUP RadonSupport SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals IntegralCauchy.

From Federer Require Import StieltjesDistributionFunction.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology.
From OpenAI2026aer Require Import ExcessWells ExcessWellsMerge FluxAverage.
From Federer Require Import InnerNormInequalities.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessCoverage.
Variable R : realType.

Local Lemma excess_coverage_cost (h P b J v H a M m : R) :
    0 < P -> 1 <= b -> 0 < J -> 0 < v -> 0 < H -> 0 <= m -> 0 <= M ->
    8*P* m < H*(h/2)^+2 -> H <= v*a ->
    a*M <= 8*P*b*J/v -> m*M < (b*h*Num.sqrt J/2)^+2.
Proof.
move=> pp one jp vp hp mn0 mn big vol paid.
have bp := lt_le_trans ltr01 one.
rewrite ler_pdivlMr // in paid.
have bound := le_trans (ler_wpM2r mn vol)
  (ltac:(by rewrite -mulrA mulrC; exact paid) :
    v*a*M <= 8*P*b*J).
have root : (b*h*Num.sqrt J/2)^+2 = b^+2*(h/2)^+2*J.
  by rewrite !exprMn sqr_sqrtr ?(ltW jp) //; ring.
rewrite root -(ltr_pM2l hp) [H*(m*M)]mulrCA.
apply: (le_lt_trans (ler_wpM2l mn0 bound)).
have strict := (ltac:(by rewrite (ltr_pM2r jp) (ltr_pM2r bp)) :
  8*P* m*b*J < H*(h/2)^+2*b*J).
have top : H*(h/2)^+2*b*J <= H*(h/2)^+2*b^+2*J.
  apply: (ler_wpM2r (ltW jp)); apply: (ler_wpM2l (mulr_ge0 (ltW hp) (sqr_ge0 _))).
  by rewrite expr2; exact (ler_peMr (ltW bp) one).
apply: (le_lt_trans _ (lt_le_trans strict (le_trans top _))).
- by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Variables (n q : nat) (X : choiceType) (mu : set X -> \bar R).
Local Notation hZ := (@euclidean_inner_productP R n).
Local Notation Z := (inner_metric_space hZ).
Local Notation V := (R_n R n).
Local Notation N := (inner_norm hZ).
Variables (s l : R) (g : X -> R) (z : X -> Z) (A : set X)
  (u : 'I_q -> Z) (e delta v H P h b J U : R) (W : seq V).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation M := (@aer_excess_moment R n s W).
Local Notation a := (fun x => l^-1 *: z x).
Local Notation f := (fun x => g x*M (a x)).
Local Notation tol := (b*h*Num.sqrt J).
Local Notation mult := ((size W).+1%:R:R).

(** Source for [aer_excess_coverage]: blueprint ex:barrier
    and eq:ex:rough-height. Choose a point of the matched
    fibre set with small moment. The clipped distance is
    below the cut-off, so a well must be close. *)
Theorem aer_excess_coverage :
    is_measure mu -> 0 < s -> 0 < l -> 0 < P -> 1 <= b -> 0 < J ->
    0 < v -> 0 < H -> 0 < h -> 8*P* mult < H*(h/2)^+2 ->
    e <= l*(tol/2) -> tol/2 <= s ->
    (forall x, 0 <= g x) -> (forall x, A x -> H <= v*g x) ->
    (forall i, ((v/2/P)%:E <= mu [set x | A x /\ (N (u i-z x) <= e)%R])%E) ->
    uniq W -> int f U -> U <= 2*b*J ->
    forall i, exists y, y \in W /\ mdist (l^-1 *: u i : Z) y <= tol.
Proof.
move=> mm sp lp pp one jp vp hp hp0 big tight room gn low fibres uq iu high i.
have bp := lt_le_trans ltr01 one.
have cost := mulr_gt0 (mulr_gt0 (mulr_gt0 (ltr0n R 8) pp) bp) jp.
have large : U < 8*P*b*J/v*(v/2/P).
  apply: (le_lt_trans high).
  have eqn : 8*P*b*J/v*(v/2/P) = 4*(b*J) by field; rewrite !gt_eqF.
  by rewrite eqn -mulrA; have := mulr_gt0 bp jp; lra.
have fn x : 0 <= f x :=
  mulr_ge0 (gn _) (@aer_excess_moment_nonnegative R n s W _).
have [x [[ax near0] paid]] := aer_flux_average mm (divr_gt0 cost vp) (fibres i) iu fn large.
have mn := @aer_excess_moment_nonnegative R n s W (a x).
have bound := @excess_coverage_cost h P b J v H (g x) _ mult
  pp one jp vp hp (ler0n R _) mn big (low _ ax) paid.
have len : mdist (l^-1 *: u i : Z) (a x) <= tol/2.
  rewrite inner_metric_distanceE -scalerBr inner_normZ normfV (gtr0_norm lp)
    mulrC ler_pdivrMr // [tol/2* l]mulrC.
  exact (le_trans near0 tight).
have dn := le_trans (mdist_ge0 _ _) len.
apply: contrapT=> out.
move: bound; rewrite ltNge=> /negP bad; apply: bad.
apply: (@aer_excess_well_lower R n s sp W (a x) _ uq
  (lerXn2r 2 dn (ltW sp) room)).
move=> y wy; rewrite -inner_metric_distanceE; apply: (lerXn2r 2 dn (mdist_ge0 _ _)).
have large0 : tol < mdist (l^-1 *: u i : Z) y.
  by rewrite ltNge; apply/negP=> ok; apply: out; exists y.
by have := metric_triangle (l^-1 *: u i : Z) (a x) y; lra.
Qed.
End ExcessCoverage.
