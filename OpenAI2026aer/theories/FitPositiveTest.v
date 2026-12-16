(** OpenAI (2026), Lemma 7.1. A fixed positive test for the projected mass *)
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
From Federer Require Import MeasureIntegralUniqueness.
From OpenAI2026aer Require Import FitPatchData.
From OpenAI2026aer Require Import GluedJetEvaluation FailureCountBump.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPositiveTest.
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
Local Notation fn := (E m -> E l).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation scalar := (@aer_glued_jet R (E m) R^o (N m) abs (GN m) ga).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variable Q : nat.

Variables (r ell : R) (y : E m).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation test := (@aer_fit_test R m 1%N).
Local Notation half := (1/2:R).


(** Source for [aer_fit_positive_test]: blueprint eq:ce:moment.
    A nonnegative test with support in the unit ball
    detects the mass at the centre of every cell. *)
Definition aer_fit_positive_test (c : R) (u : E m -> R) :=
  [ /\ 0 < c, test u, (forall v, 0 <= u v <= 1),
    (forall v, 1 <= N m v -> u v = 0) &
    forall J, int HT u J -> c <= J ].

(** Source for [aer_fit_positive_test_exists]: blueprint eq:ce:moment.
    Choose the radius once in the family of tests used
    for the horizontal counting estimate. *)
Lemma aer_fit_positive_test_exists : exists c u, aer_fit_positive_test c u.
Proof.
have small : 0 < (1/4:R) <= 1/4 by rewrite lexx andbT divr_gt0.
have [c [cp avail]] := @aer_failure_count_bump R m (1/4) small.
have lo : N m 0 <= 66 by rewrite inner_norm0.
have [u [tu high off _ size]] := avail 0 lo.
exists c,u; split=> //.
- move=> v; apply/andP; split=> //.
  exact (le_trans (ler_norm _) (aer_glued_jet_value tu.1 I)).
move=> v far; apply: off; rewrite subr0.
exact (le_trans (ltac:(by lra) : (1/4:R)/4 <= 1) far).
Qed.

(** Source for [aer_fit_positive_mass]: blueprint eq:ce:moment.
    The integer multiplicity is positive. Hence a small
    mass error leaves at least half the fixed integral
    after rescaling. *)
Theorem aer_fit_positive_mass (D c I0 : R) (u : E m -> R) :
  (0 < Q)%N -> 0 < ell -> D <= c/2 ->
  aer_fit_positive_test c u -> mass ell y D ->
  int (cut r) (fun z => u (coord y ell z)) I0 ->
  c/2*ell^+m <= I0.
Proof.
move=> qp ep dc [cp test0 _ _ lower] prior i0.
have [I [J [iv jv bound]]] := prior u test0.
have same := EFin_inj (measure_integral_unique iv i0); subst I.
have cj := lower _ jv.
have one : 1 <= (Q%:R:R) by rewrite ler1n.
have le : c <= Q%:R*J.
  apply: le_trans cj _; rewrite -[J in J <= _]mul1r.
  exact (ler_wpM2r (le_trans (ltW cp) (lower _ jv)) one).
have en := exprn_ge0 m (ltW ep).
have hi := ler_wpM2r en dc.
have lo := ler_wpM2l en le.
rewrite ler_norml in bound.
have lb := (andP bound).1.
rewrite [ell^+m*c]mulrC in lo.
have eqn : c/2*ell^+m = c*ell^+m/2 by rewrite mulrAC.
by rewrite eqn in hi *; lra.
Qed.
End FitPositiveTest.
