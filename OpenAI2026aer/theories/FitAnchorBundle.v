(** OpenAI (2026), Lemma 7.1. A positive test in the restricted cylinder *)
From mathcomp Require Import all_boot all_order all_algebra finmap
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
From Federer Require Import TensorUP Hom.
From OpenAI2026aer Require Import FitBundleIntegral FitMassSuccessor.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus.
From OpenAI2026aer Require Import FitCharacter FitWiener FitAlgebra FitMeasure FitIntegratedSeries
  FitEnergyCarrier FitAnchorIntegral FitPositiveTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitAnchorBundle.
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
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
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
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).
Variable D : set (X n).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation h2 := (fun z => coord y (ell/2) z).
Hypotheses (var : allard_local_varifold V) (dw : D `<=` cylinder r)
  (md : measure_measurable mu D) (mw : measure_measurable mu (cylinder r))
  (off : forall z, cylinder r z -> ~ D z -> 74 <= N m (coord y ell z)).
Variables (c delta : R) (u : E m -> R) (I0 : R).
Local Notation carrier := [set x : L | measure_support mu (pos x) /\ D (pos x)].
Local Notation f := (fun x : L => u (coord y ell (pos x))).
Hypotheses (qp : (0 < Q)%N) (ep : 0 < ell) (dc : delta <= c/2)
  (test0 : @aer_fit_positive_test R m c u)
  (prior : mass ell y delta) (iv : int bundle f I0).


(** Source for [aer_fit_anchor_bundle]: blueprint eq:ce:moment.
    The integral over the original cylinder gives the
    lower bound for the unnormalised bundle integral. *)
Lemma aer_fit_anchor_bundle : c/2*ell^+m <= I0.
Proof.
have [_ tu _ _ _] := test0.
have nil z (cz : cylinder r z) (dz : ~ D z) :=
  tu.2 _ (@off z cz dz).
have local := @aer_fit_bundle_extend R n m U V var D (cylinder r) dw md mw
  (fun z => u (coord y ell z)) I0 nil iv.
exact (@aer_fit_positive_mass R m l p q a U V Q r ell y delta c I0 u qp ep dc test0 prior local).
Qed.

(** Source for [aer_fit_anchor_support]: blueprint eq:ce:overlap.
    The fixed test supplies a point over the central unit
    ball for comparing the intercepts of two graphs. *)
Lemma aer_fit_anchor_support :
  exists z, [ /\ measure_support mu z, D z & N m (horizontal z-y) < ell ].
Proof.
have full := @aer_fit_support_carrier R m l U V D var.
have hm := measure_restrict_is_measure var.1 (pos @^-1` D).
have [cp tu hi empty _] := test0.
have pos0 : 0 < I0 := lt_le_trans (mulr_gt0 (divr_gt0 cp (ltac:(by []) : 0 < (2:R))) (exprn_gt0 m ep))
  aer_fit_anchor_bundle.
have [x [[sx dx] hit]] := @aer_fit_anchor_point R L bundle carrier hm full f I0 iv pos0.
exists (pos x); split=> //.
case: (ltP (N m (horizontal (pos x)-y)) ell)=> // le.
have inv : 0 <= ell^-1 by rewrite invr_ge0 ltW.
have far : 1 <= N m (coord y ell (pos x)).
  by rewrite inner_normZ (ger0_norm inv) mulrC ler_pdivlMr // mul1r.
by move: hit; rewrite /f (empty _ far) eqxx.
Qed.

Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation mag := (@complex_modulus R).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation ev := (@aer_fit_function R m).

Local Notation W := (@aer_fit_wiener R m).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action).
Variables (h : L -> E m) (w : L -> R) (A z : coeff) (B scale : R).
Hypotheses (sp : 0 <= scale)
  (source : integrated h (fun x => emb (w x)) A)
  (zc : W (m+2)%:Z z B)
  (pc : forall t, exists q0, 0 <= q0 /\ ev z t = emb q0)
  (positive : forall x, carrier x -> 0 <= w x)
  (plateau : forall x, carrier x -> N m (coord y ell (pos x)) < 1 ->
    w x = scale /\ ev z (h x) = 1).

(** Source for [aer_fit_anchor_frequency]: blueprint eq:ce:moment.
    Localisation in the period cube preserves the lower
    bound after multiplication by the normalising factor. *)
Theorem aer_fit_anchor_frequency :
  scale*(c/2*ell^+m) <= mag (mul z A 0).
Proof.
have full := @aer_fit_support_carrier R m l U V D var.
have hm := measure_restrict_is_measure var.1 (pos @^-1` D).
have [_ _ high empty _] := test0.
have hi x (_ : carrier x) := (andP (high (coord y ell (pos x)))).2.
have one x (cx : carrier x) (hit : f x != 0) : w x = scale /\ ev z (h x) = 1.
  apply: (@plateau x cx).
  case: (ltP (N m (coord y ell (pos x))) 1)=> // le.
  by move: hit; rewrite /f (empty _ le) eqxx.
apply: le_trans (ler_wpM2l sp aer_fit_anchor_bundle) _.
exact (@aer_fit_anchor_integral R L m bundle carrier hm full f I0 iv h w A z B scale
  sp source zc pc positive hi one).
Qed.
End FitAnchorBundle.
