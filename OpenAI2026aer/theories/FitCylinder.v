(** OpenAI (2026), Lemma 7.1. The restricted cylinder and the annulus for testing stationarity *)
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
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import InnerNormInequalities TopologicalBorel.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import FailureWindow.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCylinder.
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

Variable frame : mk2_8_2_projections T p q.
Local Notation cyl := (@aer_cylinder R m l a p q).
Local Notation window y := (@aer_failure_window R m l p q (p a+y) (q a)).
Local Notation piece y := (@aer_failure_carrier R m l p q (p a+y) (q a)).


(** Source for [aer_fit_cylinder_open]: blueprint ce:fit.
    Only the horizontal centre is translated. *)
Lemma aer_fit_cylinder_open (y : E m) r h (x : E n) :
  window y r h x <-> N m (horizontal x-y) < r /\ N l (vertical x) < h.
Proof.
by rewrite aer_failure_windowE ![_(x-a)](linB (hom_linear _)) opprD addrA.
Qed.

(** Source for [aer_fit_cylinder_closed]: blueprint ce:fit.
    The closed cylinder retains the full vertical interval. *)
Lemma aer_fit_cylinder_closed (y : E m) r h (x : E n) :
  piece y r h x <-> N m (horizontal x-y) <= r /\ N l (vertical x) <= h.
Proof.
by rewrite aer_failure_carrierE ![_(x-a)](linB (hom_linear _)) opprD addrA.
Qed.

(** Source for [aer_fit_initial_measurable]: blueprint ce:fit.
    The initial cylinder is compact. *)
Lemma aer_fit_initial_measurable r :
  allard_local_varifold V -> measure_measurable mu (cyl r).
Proof.
move=> var.
have eqn : cyl r = piece 0 r r.
  apply/seteqP; split=> x hx.
  - by apply/aer_fit_cylinder_closed; rewrite subr0.
  by move: hx; rewrite aer_fit_cylinder_closed subr0.
rewrite eqn; apply: (allard_local_weight_borel_measurable var).
exact (closed_borel_set (compact_closed (@metric_hausdorff R (X n))
  (@aer_failure_carrier_compact R m l T p q frame _ _ _ _))).
Qed.

Variables (r s ell : R) (y : E m).
Local Notation O := (window y (120*ell) r).
Local Notation D := (piece y (120*ell) r).
Local Notation K := (piece y (118*ell) (r/2)).
Hypotheses (ep : 0 < ell) (es : ell <= s) (rs : r = 512*s) (ys : N m y <= s).

(** Source for [aer_fit_cylinder_inclusion]: blueprint ce:fit.
    The translated cylinder fits in the initial cylinder
    even at the first fitting scale. *)
Lemma aer_fit_cylinder_inclusion : D `<=` cyl r.
Proof.
move=> x /aer_fit_cylinder_closed [le hx]; split=> //.
have tri := inner_norm_triangle (IP m) (horizontal x-y) y.
rewrite subrK in tri.
apply: le_trans tri _; apply: le_trans (lerD le ys) _.
have p120 : 0 <= (120:R) by [].
apply: le_trans (lerD (ler_wpM2l p120 es) (le_refl s)) _.
rewrite rs -[s in _+s]mul1r -mulrDl.
have sp := lt_le_trans ep es.
by rewrite ler_pM2r // natr1 ler_nat.
Qed.

(** Source for [aer_fit_cylinder_domain]: blueprint ce:fit.
    Each test is supported in a compact subset of an
    open cylinder on the support of the weight measure. *)
Theorem aer_fit_cylinder_domain :
  [ /\ open O, O `<=` D, compact D, compact K & K `<=` O ].
Proof.
split.
- exact (@aer_failure_window_open R m l p q _ _ _ _).
- move=> x /aer_fit_cylinder_open [h v]; apply/aer_fit_cylinder_closed.
  exact (conj (ltW h) (ltW v)).
- exact (@aer_failure_carrier_compact R m l T p q frame _ _ _ _).
- exact (@aer_failure_carrier_compact R m l T p q frame _ _ _ _).
move=> x /aer_fit_cylinder_closed [h v]; apply/aer_fit_cylinder_open.
split.
- apply: le_lt_trans h _; by rewrite ltr_pM2r // ltr_nat.
apply: le_lt_trans v _.
have sp := lt_le_trans ep es.
have five : 0 < (512:R) by rewrite ltr0n.
have rp : 0 < r by rewrite rs; exact (mulr_gt0 five sp).
by lra.
Qed.

(** Source for [aer_fit_cylinder_annulus]: blueprint ce:fit.
    On the support of the weight the only part omitted
    from the compact subset lies in an outer annulus. *)
Lemma aer_fit_cylinder_annulus :
  (forall z, measure_support mu z -> cyl r z -> N l (vertical z) <= r/2) ->
  forall x, measure_support mu x -> D x -> ~ K x ->
    118*ell < N m (horizontal x-y) <= 120*ell.
Proof.
move=> bound x sx dx nk.
apply/andP; split; last exact ((aer_fit_cylinder_closed _ _ _ _).1 dx).1.
case: (leP (N m (horizontal x-y)) (118*ell))=> // hit.
case: nk; apply/aer_fit_cylinder_closed.
exact (conj hit (bound x sx (@aer_fit_cylinder_inclusion x dx))).
Qed.
End FitCylinder.
