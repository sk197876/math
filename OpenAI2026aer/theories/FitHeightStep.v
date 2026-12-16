(** OpenAI (2026), Lemma 7.1. From acceptance to the height on the next cylinder *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitInductive FitAcceptance FitFamily GluedInitial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitHeightStep.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (r s M : R) (j0 : nat).
Local Notation cylinder := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation fn := (E m -> E l).
Local Notation ball u := (@metric_open_ball R (X n) a u).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation height f z := (N l (vertical z-f (horizontal z))).
Local Notation threshold d := (M*(radius d)^+j0).

Variable Q : nat.
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation accept := (@aer_fit_accept R m l p q a U V r s (M/s^+j0.-1) j0).
Variable D : R.
Local Notation b ell := (M*(ell/s)^+j0.-1).


(** Source for [aer_fit_height_factor]: blueprint ce:fit.
    One factor covers the initial cylinder and the
    change of height between consecutive dyadic radii. *)
Definition aer_fit_height_factor := (512+2^+j0:R).
Local Notation beta := aer_fit_height_factor.

(** Source for [aer_fit_height_factor_positive]: blueprint ce:fit. *)
Lemma aer_fit_height_factor_positive : 0 < beta.
Proof.
apply: lt_le_trans (ltac:(by rewrite ltr0n) : 0 < (512:R)) _.
by rewrite lerDl exprn_ge0.
Qed.

Hypotheses (mp : 0 < M) (sp : 0 < s) (large : 1 <= D).

(** Source for [aer_fit_height_initial]: blueprint eq:ce:accept.
    At the first scale use the tangent plane and the
    conical height bound on the initial cylinder. *)
Lemma aer_fit_height_initial :
  r = 512*s -> start ->
  forall x, measure_support mu x -> cylinder x ->
    height (fun _ => 0) x <= beta*b s*(D*s).
Proof.
move=> rs [_ bounds _ _] x sx cx.
have size := cx.1.
have start0 := le_trans (bounds x sx cx).2 (ler_wpM2l (ltW mp) size).
rewrite subr0 divff ?gt_eqF // expr1n mulr1.
rewrite rs in start0.
have le : 512 <= beta by rewrite lerDl exprn_ge0.
have one : s <= D*s by rewrite -[leLHS]mul1r ler_pM2r.
apply: le_trans start0 _.
rewrite [M*(512*s)]mulrA [M*512]mulrC.
exact (ler_pM (mulr_ge0 (ler0n R 512) (ltW mp)) (ltW sp)
  (ler_wpM2r (ltW mp) le) one).
Qed.

(** Source for [aer_fit_height_next]: blueprint eq:ce:accept.
    The preceding acceptance controls the larger testing
    window at the next radius because twice sixty-four
    exceeds one hundred and twenty. *)
Theorem aer_fit_height_next n0 y f :
  (0 < j0)%N -> accept n0 y f ->
  forall x, measure_support mu x -> cylinder x ->
    N m (horizontal x-y) <= 120*radius n0.+1 ->
    height f x <= beta*b (radius n0.+1)*(D*radius n0.+1).
Proof.
move=> jp yes x sx cx near.
have ep := (andP (@aer_fit_radius R s sp n0.+1)).1.
have step : radius n0 = 2*radius n0.+1.
  by rewrite aer_scale_radius_step [2*(_/2)]mulrCA mulfV // mulr1.
have inside : B y (64*radius n0) (horizontal x).
  rewrite /metric_open_ball /mkset (metric_sym (y:X m)) inner_metric_distanceE step mulrA.
  apply: le_lt_trans near _; by rewrite ltr_pM2r // -natrM ltr_nat.
have hit := yes x sx cx inside.
rewrite step (exprMn j0 2) mulrCA -(@aer_fit_tolerance R M s (radius n0.+1) j0 jp) in hit.
have le : (2:R)^+j0 <= beta by rewrite lerDr ler0n.
have one : radius n0.+1 <= D*radius n0.+1 by rewrite -[leLHS]mul1r ler_pM2r.
have bn : 0 <= b (radius n0.+1) by rewrite mulr_ge0 ?exprn_ge0 ?divr_ge0 ?ltW.
apply: le_trans hit _; rewrite [leLHS]mulrA.
exact (ler_pM (mulr_ge0 (exprn_ge0 j0 (ler0n R 2)) bn) (ltW ep)
  (ler_wpM2r bn le) one).
Qed.
End FitHeightStep.
